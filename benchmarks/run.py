#!/usr/bin/env python3
"""Runtime benchmarks: each Iona program against its Python twin.

Usage: python3 benchmarks/run.py [--runs N] [--only NAME ...]
       python3 benchmarks/run.py --record --comment TEXT [--runs N] [--only NAME ...]

For every benchmarks/programs/NAME.iona with a NAME.py beside it, the script:

1. checks that both print the same value;
2. runs each several times and takes the median wall time (the whole process, interpreter or
   driver start-up included);
3. samples the peak resident set size of each process (VmHWM in /proc, every millisecond);
4. takes Iona's allocation counters from `iona run --stats`;
5. takes Python's peak traced allocation from a separate run under tracemalloc, which slows
   the program, so it is never the timed run.

It builds `iona` in release first, writes the table to standard output, and writes the table and
a description of the machine to benchmarks/RESULTS.md. It uses the standard library only.

With --record, it also runs the compiler stage benchmarks (benches/surface.rs in iona-bench), and
appends the run to the performance history, benchmarks/history.sqlite, with the commit, the
machine, the build settings and the comment. Nothing is recorded without --record. See
benchmarks/README.md.
"""

import argparse
import getpass
import glob
import hashlib
import json
import os
import platform
import re
import shutil
import socket
import statistics
import subprocess
import sys
import time
import tomllib
from datetime import datetime, timezone

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import history  # noqa: E402  (the schema and its connection, shared with the history queries)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROGRAMS = os.path.join(ROOT, "benchmarks", "programs")
IONA = os.path.join(ROOT, "target", "release", "iona")
RESULTS = os.path.join(ROOT, "benchmarks", "RESULTS.md")

# The optimizer passes the compiler runs. The compiler has none yet; a pass that lands must be
# added here, so that the history says which optimizations a run measured.
IONA_OPTIMIZATIONS = "none"

# Runs the program under tracemalloc and reports its peak traced size on standard error.
TRACE_HARNESS = (
    "import runpy, sys, tracemalloc\n"
    "tracemalloc.start()\n"
    "runpy.run_path(sys.argv[1], run_name='__main__')\n"
    "print(tracemalloc.get_traced_memory()[1], file=sys.stderr)\n"
)


def run_measured(argv):
    """Runs a command and returns (wall seconds, peak RSS bytes, status, stdout, stderr).

    The peak RSS is the command's own high-water mark of resident memory, VmHWM in its
    /proc/PID/status, read every millisecond while it runs. It is read rather than taken from
    getrusage(RUSAGE_CHILDREN) or wait4, because on Linux a child's ru_maxrss starts from the
    high-water mark of the process that spawned it: the benchmark runner's, about 13 MiB of
    interpreter, which would hide any smaller command. Once the child has exec'd the target
    program, its VmHWM counts only that program. A peak that rises and falls within one
    millisecond is missed, which at these run lengths is not measurable.
    """
    target = os.path.realpath(shutil.which(argv[0]) or argv[0])
    start = time.perf_counter()
    proc = subprocess.Popen(
        argv, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE
    )
    peak = 0
    while proc.poll() is None:
        try:
            if os.readlink(f"/proc/{proc.pid}/exe") != target:
                time.sleep(0.001)
                continue
            with open(f"/proc/{proc.pid}/status", encoding="ascii") as f:
                for line in f:
                    if line.startswith("VmHWM:"):
                        peak = max(peak, int(line.split()[1]) * 1024)
                        break
        except OSError:
            # The child has exited between the poll and the read.
            pass
        time.sleep(0.001)
    wall = time.perf_counter() - start
    out = proc.stdout.read().decode("utf-8", "replace")
    err = proc.stderr.read().decode("utf-8", "replace")
    return wall, peak, proc.returncode, out, err


def parse_stats(err):
    """Parses the line `iona run --stats` writes to standard error."""
    for line in err.splitlines():
        if line.startswith("stats: "):
            words = line.replace(",", "").split()
            # stats: allocations N (B bytes allocated); peak live objects P, peak live bytes Q
            allocations = int(words[2])
            peak_objects = int(line.split("peak live objects ")[1].split(",")[0])
            peak_bytes = int(line.split("peak live bytes ")[1])
            return allocations, peak_objects, peak_bytes
    raise RuntimeError(f"no stats line in: {err!r}")


def median(values):
    return statistics.median(values)


def machine_facts():
    """The machine's facts that identify it, without its host name or user name."""
    model = "unknown"
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("model name"):
                    model = line.split(":", 1)[1].strip()
                    break
    except OSError:
        pass
    memory_gib = 0.0
    try:
        with open("/proc/meminfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("MemTotal"):
                    memory_gib = round(int(line.split()[1]) / 1024 / 1024, 1)
                    break
    except OSError:
        pass
    cores = os.cpu_count() or 0
    machine_id = "m-" + hashlib.sha256(f"{model}|{cores}|{memory_gib}".encode()).hexdigest()[:12]
    return {
        "machine_id": machine_id,
        "cpu_model": model,
        "cores": cores,
        "memory_gib": memory_gib,
        "os": f"{platform.system()} {platform.release()} ({platform.machine()})",
        "python": platform.python_version(),
        "rustc": subprocess.run(["rustc", "--version"], capture_output=True, text=True)
        .stdout.strip(),
    }


def machine():
    facts = machine_facts()
    return "\n".join(
        [
            f"- OS: {facts['os']}",
            f"- CPU: {facts['cpu_model']}, {facts['cores']} logical cores",
            f"- Memory: {facts['memory_gib']:.1f} GiB",
            f"- Python: {facts['python']} ({platform.python_implementation()})",
            f"- Rust: {facts['rustc']}",
        ]
    )


def build_settings():
    """The release profile as Cargo builds it: the root manifest's [profile.release] over Cargo's
    defaults, then the CARGO_PROFILE_RELEASE_* environment overrides. The flags are RUSTFLAGS, or
    else build.rustflags of the repository's .cargo/config.toml."""
    with open(os.path.join(ROOT, "Cargo.toml"), "rb") as f:
        profile = dict(tomllib.load(f).get("profile", {}).get("release", {}))
    # Cargo's defaults for the release profile.
    settings = {"opt-level": 3, "lto": False, "codegen-units": 16}
    for key in settings:
        if key in profile:
            settings[key] = profile[key]
        env = os.environ.get("CARGO_PROFILE_RELEASE_" + key.upper().replace("-", "_"))
        if env is not None:
            settings[key] = env
    flags = os.environ.get("RUSTFLAGS")
    if flags is None:
        flags = ""
        config = os.path.join(ROOT, ".cargo", "config.toml")
        if os.path.exists(config):
            with open(config, "rb") as f:
                configured = tomllib.load(f).get("build", {}).get("rustflags", [])
            flags = " ".join(configured) if isinstance(configured, list) else str(configured)
    return {
        "build_profile": "release",
        "opt_level": str(settings["opt-level"]),
        "lto": str(settings["lto"]).lower(),
        "codegen_units": int(settings["codegen-units"]),
        "rustflags": flags,
    }


def git_state():
    """The commit checked out, and whether the tree has uncommitted changes."""
    commit = subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True
    ).stdout.strip()
    status = subprocess.run(
        ["git", "status", "--porcelain"], cwd=ROOT, capture_output=True, text=True
    ).stdout.strip()
    return commit, bool(status)


def stage_timings():
    """Runs the compiler stage benchmarks and reads Criterion's estimates. Returns one row per
    benchmark: the group, the stage, the source size in functions and bytes, and the mean in
    nanoseconds."""
    target = os.environ.get("CARGO_TARGET_DIR") or os.path.join(ROOT, "target")
    criterion = os.path.join(target, "criterion")
    groups = ("stage", "run")
    for group in groups:
        # Criterion keeps old estimates; only this run's may be read.
        shutil.rmtree(os.path.join(criterion, group), ignore_errors=True)
    bench = subprocess.run(
        ["cargo", "bench", "-p", "iona-bench", "--features", "bench", "--bench", "surface"],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    if bench.returncode != 0:
        sys.stderr.write(bench.stderr)
        raise SystemExit("the stage benchmarks failed")
    rows = []
    for group in groups:
        pattern = os.path.join(criterion, group, "*", "*", "new", "estimates.json")
        for estimates in sorted(glob.glob(pattern)):
            new = os.path.dirname(estimates)
            stage, size = os.path.relpath(os.path.dirname(new), criterion).split(os.sep)[1:]
            with open(estimates, encoding="utf-8") as f:
                mean_ns = json.load(f)["mean"]["point_estimate"]
            with open(os.path.join(new, "benchmark.json"), encoding="utf-8") as f:
                source_bytes = json.load(f)["throughput"]["Bytes"]
            rows.append(
                {
                    "benchmark": group,
                    "stage": stage,
                    "functions": int(size),
                    "source_bytes": int(source_bytes),
                    "mean_ns": mean_ns,
                }
            )
    if not rows:
        raise SystemExit(f"no stage estimates under {criterion}")
    return rows


def check_private(texts):
    """Refuses a record that would name a user, a host or a home directory."""
    private = {os.path.expanduser("~"), getpass.getuser(), socket.gethostname()}
    for text in texts:
        for name in private:
            if len(name) >= 3 and name in text:
                raise SystemExit(
                    f"not recording: a field would contain `{name}`, a user, host or home name"
                )


def record(path, comment, runtime_rows, stage_rows):
    """Appends one run: its row in `runs`, then its measurements. One transaction."""
    commit, dirty = git_state()
    facts = machine_facts()
    settings = build_settings()
    run_row = {
        "utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
        "commit_sha": commit,
        "dirty": int(dirty),
        "iona_optimizations": IONA_OPTIMIZATIONS,
        "comment": comment,
        **facts,
        **settings,
    }
    check_private(
        [str(v) for v in run_row.values()]
        + [str(v) for row in runtime_rows for v in row.values()]
        + [str(v) for row in stage_rows for v in row.values()]
    )
    conn = history.connect(path)
    try:
        conn.execute("BEGIN")
        try:
            columns = ", ".join(run_row)
            marks = ", ".join("?" for _ in run_row)
            cursor = conn.execute(
                f"INSERT INTO runs ({columns}) VALUES ({marks})", tuple(run_row.values())
            )
            run_id = cursor.lastrowid
            conn.executemany(
                "INSERT INTO runtime (run_id, program, implementation, result, time_s,"
                " peak_rss_bytes, allocations, peak_live_objects, peak_live_bytes,"
                " peak_traced_bytes) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
                [
                    (
                        run_id,
                        r["program"],
                        r["implementation"],
                        r["result"],
                        r["time_s"],
                        r["peak_rss_bytes"],
                        r.get("allocations"),
                        r.get("peak_live_objects"),
                        r.get("peak_live_bytes"),
                        r.get("peak_traced_bytes"),
                    )
                    for r in runtime_rows
                ],
            )
            conn.executemany(
                "INSERT INTO stage_timings (run_id, benchmark, stage, functions, source_bytes,"
                " mean_ns) VALUES (?, ?, ?, ?, ?, ?)",
                [
                    (
                        run_id,
                        r["benchmark"],
                        r["stage"],
                        r["functions"],
                        r["source_bytes"],
                        r["mean_ns"],
                    )
                    for r in stage_rows
                ],
            )
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
    finally:
        conn.close()
    return run_id


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--runs", type=int, default=5, help="timed runs per program (median)")
    parser.add_argument("--only", nargs="*", default=None, help="program names to run")
    parser.add_argument(
        "--record",
        action="store_true",
        help="append this run, with the compiler stage timings, to benchmarks/history.sqlite",
    )
    parser.add_argument("--comment", default=None, help="a note on the run, kept with it")
    args = parser.parse_args()
    if args.record and not (args.comment or "").strip():
        parser.error("--record needs --comment TEXT")

    build = subprocess.run(
        ["cargo", "build", "--release", "-p", "iona"], cwd=ROOT, capture_output=True, text=True
    )
    if build.returncode != 0:
        sys.stderr.write(build.stderr)
        return 1

    names = sorted(
        os.path.splitext(os.path.basename(p))[0]
        for p in glob.glob(os.path.join(PROGRAMS, "*.iona"))
    )
    if args.only:
        names = [n for n in names if n in args.only]

    rows = []
    for name in names:
        iona_src = os.path.join(PROGRAMS, name + ".iona")
        py_src = os.path.join(PROGRAMS, name + ".py")
        if not os.path.exists(py_src):
            print(f"skipping {name}: no Python twin", file=sys.stderr)
            continue

        # Correctness first: both must print the same single Int.
        _, _, iona_status, iona_out, iona_err = run_measured([IONA, "run", "--stats", iona_src])
        _, _, py_status, py_out, py_err = run_measured([sys.executable, "-I", py_src])
        iona_value = iona_out.strip()
        py_value = py_out.strip()
        if iona_status != 0 or py_status != 0 or iona_value != py_value:
            print(
                f"{name}: MISMATCH iona={iona_value!r} (status {iona_status}: {iona_err.strip()})"
                f" python={py_value!r} (status {py_status}: {py_err.strip()})",
                file=sys.stderr,
            )
            return 1
        allocations, peak_objects, peak_bytes = parse_stats(iona_err)

        iona_times, iona_rss, py_times, py_rss = [], [], [], []
        for _ in range(args.runs):
            wall, rss, status, out, err = run_measured([IONA, "run", iona_src])
            assert status == 0 and out.strip() == iona_value, err
            iona_times.append(wall)
            iona_rss.append(rss)
            wall, rss, status, out, err = run_measured([sys.executable, "-I", py_src])
            assert status == 0 and out.strip() == py_value, err
            py_times.append(wall)
            py_rss.append(rss)

        _, _, status, _, err = run_measured([sys.executable, "-I", "-c", TRACE_HARNESS, py_src])
        assert status == 0, err
        py_traced = int(err.strip().splitlines()[-1])

        rows.append(
            {
                "name": name,
                "value": iona_value,
                "iona_time": median(iona_times),
                "py_time": median(py_times),
                "iona_rss": median(iona_rss),
                "py_rss": median(py_rss),
                "allocations": allocations,
                "peak_objects": peak_objects,
                "peak_bytes": peak_bytes,
                "py_traced": py_traced,
            }
        )
        print(f"{name}: done", file=sys.stderr)

    runtime_rows = []
    for r in rows:
        runtime_rows.append(
            {
                "program": r["name"],
                "implementation": "iona",
                "result": r["value"],
                "time_s": r["iona_time"],
                "peak_rss_bytes": int(r["iona_rss"]),
                "allocations": r["allocations"],
                "peak_live_objects": r["peak_objects"],
                "peak_live_bytes": r["peak_bytes"],
                "peak_traced_bytes": None,
            }
        )
        runtime_rows.append(
            {
                "program": r["name"],
                "implementation": "python",
                "result": r["value"],
                "time_s": r["py_time"],
                "peak_rss_bytes": int(r["py_rss"]),
                "allocations": None,
                "peak_live_objects": None,
                "peak_live_bytes": None,
                "peak_traced_bytes": r["py_traced"],
            }
        )

    if args.record:
        stage_rows = stage_timings()
        run_id = record(history.DB_PATH, args.comment.strip(), runtime_rows, stage_rows)
        print(f"recorded run {run_id} in {os.path.relpath(history.DB_PATH, ROOT)}", file=sys.stderr)

    header = (
        "| program | result | Iona time | Python time | Iona/Python | Iona peak RSS | Python peak RSS "
        "| RSS ratio | Iona allocations | Iona peak live objects | Iona peak live bytes "
        "| Python peak traced bytes |"
    )
    sep = "|" + "---|" * 12
    lines = [header, sep]
    for r in rows:
        lines.append(
            f"| {r['name']} | {r['value']} | {r['iona_time']:.3f} s | {r['py_time']:.3f} s "
            f"| {r['iona_time'] / r['py_time']:.1f}x | {r['iona_rss'] / 2**20:.1f} MiB "
            f"| {r['py_rss'] / 2**20:.1f} MiB | {r['iona_rss'] / r['py_rss']:.2f}x "
            f"| {r['allocations']:,} | {r['peak_objects']:,} | {r['peak_bytes']:,} "
            f"| {r['py_traced']:,} |"
        )
    table = "\n".join(lines)
    print(table)

    text = (
        "# Runtime benchmarks: Iona VM against Python\n\n"
        "Generated by `python3 benchmarks/run.py`. Each row is the median of "
        f"{args.runs} runs of the whole process. The `iona` binary is the release build of this "
        "branch.\n\n"
        "Times include process start-up and, for Iona, the driver's load and compile. Peak RSS is "
        "the process's peak resident set (VmHWM), sampled every millisecond while it runs, so a "
        "peak that lasts under a millisecond is not seen. Iona's allocation columns come from "
        "`iona run --stats`. Python's peak traced bytes come from `tracemalloc` in a separate run, "
        "which is slower, so it is never timed.\n\n"
        "Machine:\n\n"
        f"{machine()}\n\n"
        "Results:\n\n"
        f"{table}\n"
    )
    with open(RESULTS, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"wrote {os.path.relpath(RESULTS, ROOT)}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
