# Iona Examples

Each example lives in its own subdirectory under `examples/` so multi-file
programs and per-example `manifest.iona` files stay cleanly grouped.

## Running an example

Build the compiler once from the repository root:

```sh
cargo build -p iona
```

Then run any example with `iona run` (optionally passing `--manifest` to
enforce its ROI capability grants):

```sh
./target/debug/iona run --manifest examples/hello-world/manifest.iona examples/hello-world/hello.iona
./target/debug/iona run --manifest examples/read-file/manifest.iona examples/read-file/read_file.iona
```

## Examples

| Directory | Entry file | Manifest | Description |
| --- | --- | --- | --- |
| `hello-world/` | `hello.iona` | `manifest.iona` | Prints `"Hello, World!"` via `console.write_line` |
| `fizzbuzz/` | `fizzbuzz.iona` | `manifest.iona` | FizzBuzz for `1..=30` |
| `read-file/` | `read_file.iona` | `manifest.iona` | Reads `hello.txt` via `file.read` and prints it |
| `two-sum/` | `two_sum.iona` | — | LeetCode #1 using `std.containers.map.HashMap` |
| `valid-parentheses/` | `valid_parens.iona` | — | LeetCode #20 using `std.vec.Vec` as a byte stack |
| `n-queens/` | `n_queens.iona` | — | Counts solutions to N-Queens (`N = 8` → `92`) |
| `sudoku-solver/` | `sudoku.iona` | — | Backtracking 9×9 Sudoku solver with formatted output |

## Current notes

- **Default host effects:** `iona run` wires all standard host resources
  (`console`, `file`, `env`, and `rand`) to the default host backend. Dynamic
  `with <resource> = ...` overrides always take precedence and need no OS grants.
- **Manifests (`manifest.iona`):** `grants {build,test,run,audit} { ... }`
  blocks are read statically as literal data (never executed). Unindexed dynamic
  paths are checked at runtime against the active grant set, returning
  `Err PermissionDenied` on mismatch.
