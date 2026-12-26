#!/usr/bin/env python3
"""The performance history: benchmarks/history.sqlite, a committed SQLite database.

Usage:
  python3 benchmarks/history.py                 show the schema version, the row counts and the views
  python3 benchmarks/history.py --query SQL     run SQL against the history and print the rows

The database is the source of truth. This module owns its schema: one definition, applied by
versioned migrations recorded in `PRAGMA user_version`. A migration only adds tables, columns and
views, so a database older than the code keeps all its rows. Rows are only ever appended; nothing
here updates or deletes one. `run.py --record --comment TEXT` appends a run, and it imports
`connect` from here so that both agree on the schema.

The file is binary: two branches that both record a run conflict in it, so only one branch
should record at a time. Standard library only.
"""

import argparse
import os
import sqlite3
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
DB_PATH = os.path.join(HERE, "history.sqlite")

# Each migration is applied once, in order, to a database whose user_version is below its number.
MIGRATIONS = {
    1: [
        # One row per recorded run: when, which code, which machine, which build settings.
        """CREATE TABLE runs (
            run_id INTEGER PRIMARY KEY,
            utc TEXT NOT NULL,
            commit_sha TEXT NOT NULL,
            dirty INTEGER NOT NULL CHECK (dirty IN (0, 1)),
            machine_id TEXT NOT NULL,
            cpu_model TEXT NOT NULL,
            cores INTEGER NOT NULL,
            memory_gib REAL NOT NULL,
            os TEXT NOT NULL,
            rustc TEXT NOT NULL,
            python TEXT NOT NULL,
            build_profile TEXT NOT NULL,
            opt_level TEXT NOT NULL,
            lto TEXT NOT NULL,
            codegen_units INTEGER NOT NULL,
            rustflags TEXT NOT NULL,
            iona_optimizations TEXT NOT NULL,
            comment TEXT NOT NULL
        )""",
        # Runtime results: one row per program and implementation. The Iona columns are empty for
        # Python and the traced column is empty for Iona.
        """CREATE TABLE runtime (
            run_id INTEGER NOT NULL REFERENCES runs (run_id),
            program TEXT NOT NULL,
            implementation TEXT NOT NULL CHECK (implementation IN ('iona', 'python')),
            result TEXT NOT NULL,
            time_s REAL NOT NULL,
            peak_rss_bytes INTEGER NOT NULL,
            allocations INTEGER,
            peak_live_objects INTEGER,
            peak_live_bytes INTEGER,
            peak_traced_bytes INTEGER,
            PRIMARY KEY (run_id, program, implementation)
        )""",
        # Compiler stage timings: one row per benchmark group, stage and source size.
        """CREATE TABLE stage_timings (
            run_id INTEGER NOT NULL REFERENCES runs (run_id),
            benchmark TEXT NOT NULL,
            stage TEXT NOT NULL,
            functions INTEGER NOT NULL,
            source_bytes INTEGER NOT NULL,
            mean_ns REAL NOT NULL,
            PRIMARY KEY (run_id, benchmark, stage, functions)
        )""",
        # Every runtime metric as one row: a metric over commits, per machine. Empty values are
        # the metrics the implementation does not record.
        """CREATE VIEW runtime_metrics AS
                   SELECT r.machine_id, r.commit_sha, r.dirty, r.utc, t.run_id, t.program, t.implementation,
                          'time_s' AS metric, t.time_s AS value
                   FROM runtime AS t JOIN runs AS r USING (run_id)
                   UNION ALL SELECT r.machine_id, r.commit_sha, r.dirty, r.utc, t.run_id, t.program, t.implementation,
                          'peak_rss_bytes' AS metric, t.peak_rss_bytes AS value
                   FROM runtime AS t JOIN runs AS r USING (run_id)
                   UNION ALL SELECT r.machine_id, r.commit_sha, r.dirty, r.utc, t.run_id, t.program, t.implementation,
                          'allocations' AS metric, t.allocations AS value
                   FROM runtime AS t JOIN runs AS r USING (run_id)
                   UNION ALL SELECT r.machine_id, r.commit_sha, r.dirty, r.utc, t.run_id, t.program, t.implementation,
                          'peak_live_objects' AS metric, t.peak_live_objects AS value
                   FROM runtime AS t JOIN runs AS r USING (run_id)
                   UNION ALL SELECT r.machine_id, r.commit_sha, r.dirty, r.utc, t.run_id, t.program, t.implementation,
                          'peak_live_bytes' AS metric, t.peak_live_bytes AS value
                   FROM runtime AS t JOIN runs AS r USING (run_id)
                   UNION ALL SELECT r.machine_id, r.commit_sha, r.dirty, r.utc, t.run_id, t.program, t.implementation,
                          'peak_traced_bytes' AS metric, t.peak_traced_bytes AS value
                   FROM runtime AS t JOIN runs AS r USING (run_id)""",
        # Iona over Python, per program, machine and commit: the ratio of each metric both sides
        # recorded.
        """CREATE VIEW iona_python_ratio AS
            SELECT r.machine_id, r.commit_sha, r.dirty, r.utc, i.program,
                   i.time_s / p.time_s AS time_ratio,
                   CAST(i.peak_rss_bytes AS REAL) / p.peak_rss_bytes AS rss_ratio
            FROM runtime AS i
            JOIN runtime AS p
              ON p.run_id = i.run_id AND p.program = i.program AND p.implementation = 'python'
            JOIN runs AS r ON r.run_id = i.run_id
            WHERE i.implementation = 'iona'""",
        # Compiler stage timings over commits, per machine.
        """CREATE VIEW stage_over_commits AS
            SELECT r.machine_id, r.commit_sha, r.dirty, r.utc, s.benchmark, s.stage,
                   s.functions, s.mean_ns
            FROM stage_timings AS s
            JOIN runs AS r USING (run_id)""",
    ],
}

SCHEMA_VERSION = max(MIGRATIONS)

# The views are recreated by a migration that changes them, never edited in place.


def connect(path=DB_PATH):
    """Opens the history, applies any migration it lacks, and returns the connection.

    Each migration runs in its own transaction together with the version it sets, so an
    interrupted migration leaves the database at the version before it.
    """
    conn = sqlite3.connect(path, isolation_level=None)
    conn.execute("PRAGMA foreign_keys = ON")
    current = conn.execute("PRAGMA user_version").fetchone()[0]
    if current > SCHEMA_VERSION:
        raise SystemExit(
            f"{path} is at schema version {current}, newer than this code ({SCHEMA_VERSION})"
        )
    for version in sorted(MIGRATIONS):
        if version <= current:
            continue
        conn.execute("BEGIN")
        try:
            for statement in MIGRATIONS[version]:
                conn.execute(statement)
            conn.execute(f"PRAGMA user_version = {int(version)}")
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise
    return conn


def show(conn):
    print(f"schema version {conn.execute('PRAGMA user_version').fetchone()[0]}")
    tables = [
        row[0]
        for row in conn.execute(
            "SELECT name FROM sqlite_master WHERE type = 'table' ORDER BY name"
        )
    ]
    for table in tables:
        count = conn.execute(f'SELECT COUNT(*) FROM "{table}"').fetchone()[0]
        print(f"table {table}: {count} rows")
    views = [
        row[0]
        for row in conn.execute(
            "SELECT name FROM sqlite_master WHERE type = 'view' ORDER BY name"
        )
    ]
    for view in views:
        print(f"view {view}")


def query(conn, sql):
    cursor = conn.execute(sql)
    if cursor.description is None:
        return
    print("\t".join(column[0] for column in cursor.description))
    for row in cursor:
        print("\t".join("" if value is None else str(value) for value in row))


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--db", default=DB_PATH, help="the history database")
    parser.add_argument("--query", metavar="SQL", help="run SQL and print its rows")
    args = parser.parse_args()
    conn = connect(args.db)
    try:
        if args.query is not None:
            query(conn, args.query)
        else:
            show(conn)
    except sqlite3.Error as error:
        print(f"history: {error}", file=sys.stderr)
        return 1
    finally:
        conn.close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
