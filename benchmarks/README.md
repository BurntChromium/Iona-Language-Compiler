# Benchmarks

Two kinds of measurement live here.

- **Runtime** (`run.py`): each program in `programs/` run by Iona's VM and by its Python twin.
  The table is written to `RESULTS.md`, which is regenerated on every run.
- **Compiler stages** (`iona-bench`, `benches/surface.rs`): each stage of the surface pipeline
  timed alone at 200 and 2000 functions, with Criterion. `run.py --record` runs them.

Both are recorded in the performance history, `history.sqlite`.

## The history

`history.sqlite` is a committed SQLite database. It is the source of truth: there is no CSV
copy. It is binary, so two branches that both record a run conflict when merged. Only one
branch should record at a time, and the others should take its file rather than merge it.

Tables:

- `runs`: one row per recorded run. The UTC time, the commit and whether the tree was dirty, a
  `machine_id` (a hash of the CPU model, the cores and the memory, never a host name), the OS,
  rustc and Python versions, the release profile as Cargo builds it (`opt_level`, `lto`,
  `codegen_units`, `rustflags`), `iona_optimizations` (`none` until the compiler has a pass),
  and the free-text `comment`.
- `runtime`: one row per run, program and implementation (`iona` or `python`), with the time,
  the peak resident set and the implementation's own counters.
- `stage_timings`: one row per run, Criterion benchmark, stage and source size (functions and
  bytes), with the mean time in nanoseconds.

Views, for the common questions:

- `runtime_metrics`: every runtime metric as one row, with its commit and machine.
- `iona_python_ratio`: Iona over Python per program, commit and machine.
- `stage_over_commits`: the stage timings per commit and machine.

The schema is defined once, in `history.py`, as numbered migrations. `PRAGMA user_version` holds
the version a database has reached. A migration only adds tables, columns and views, so an older
database keeps all its rows. Rows are only appended.

## Recording a run

```sh
python3 benchmarks/run.py --record --comment "what changed, in a sentence"
```

`--comment` is required. The run is refused if a field would contain a user name, a host name or
a home directory. The commit is recorded with a dirty flag, so commit before recording to get a
clean run.

Without `--record` the script measures and rewrites `RESULTS.md`, and leaves the history alone.

## Querying

```sh
python3 benchmarks/history.py                     # schema version, row counts, views
python3 benchmarks/history.py --query "SELECT utc, commit_sha, program, time_s
  FROM runtime JOIN runs USING (run_id)
  WHERE implementation = 'iona' AND program = 'fib' ORDER BY utc"
python3 benchmarks/history.py --query "SELECT commit_sha, program, ROUND(time_ratio, 2)
  FROM iona_python_ratio WHERE machine_id = 'm-...' ORDER BY utc"
```

`--query` prints tab-separated rows with a header. The queries use only the standard library's
`sqlite3`, so any `sqlite3` client can open the file too.
