#!/usr/bin/env python3
"""Runtime benchmarks: each Iona program against its Python twin.

Usage: python3 benchmarks/run.py [--runs N] [--only NAME ...]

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
"""

import argparse
import glob
import os
import platform
import shutil
import statistics
import subprocess
import sys
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PROGRAMS = os.path.join(ROOT, "benchmarks", "programs")
IONA = os.path.join(ROOT, "target", "release", "iona")
RESULTS = os.path.join(ROOT, "benchmarks", "RESULTS.md")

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


def machine():
    lines = []
    lines.append(f"- OS: {platform.system()} {platform.release()} ({platform.machine()})")
    model = "unknown"
    try:
        with open("/proc/cpuinfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("model name"):
                    model = line.split(":", 1)[1].strip()
                    break
    except OSError:
        pass
    lines.append(f"- CPU: {model}, {os.cpu_count()} logical cores")
    try:
        with open("/proc/meminfo", encoding="utf-8") as f:
            for line in f:
                if line.startswith("MemTotal"):
                    kib = int(line.split()[1])
                    lines.append(f"- Memory: {kib / 1024 / 1024:.1f} GiB")
                    break
    except OSError:
        pass
    lines.append(f"- Python: {platform.python_version()} ({platform.python_implementation()})")
    rustc = subprocess.run(["rustc", "--version"], capture_output=True, text=True).stdout.strip()
    lines.append(f"- Rust: {rustc}")
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--runs", type=int, default=5, help="timed runs per program (median)")
    parser.add_argument("--only", nargs="*", default=None, help="program names to run")
    args = parser.parse_args()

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
