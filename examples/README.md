# Iona Examples

Each example lives in its own subdirectory under `examples/` so multi-file
programs and future per-example manifests can stay cleanly grouped.

## Running an example

Build the compiler once from the repository root:

```sh
cargo build -p iona
```

Then run any example with `iona run`:

```sh
./target/debug/iona run examples/hello-world/hello.iona
```

## Examples

| Directory | Entry file | Description |
| --- | --- | --- |
| `hello-world/` | `hello.iona` | Prints `"Hello, World!"` via `console.write_line` |
| `fizzbuzz/` | `fizzbuzz.iona` | FizzBuzz for `1..=30` |
| `two-sum/` | `two_sum.iona` | LeetCode #1 using `std.containers.map.HashMap` |
| `valid-parentheses/` | `valid_parens.iona` | LeetCode #20 using `std.vec.Vec` as a byte stack |
| `n-queens/` | `n_queens.iona` | Counts solutions to N-Queens (`N = 8` → `92`) |
| `sudoku-solver/` | `sudoku.iona` | Backtracking 9×9 Sudoku solver with formatted output |

## Current limitations

- **Default host effects:** `iona run` wires all standard host resources
  (`console`, `file`, `env`, and `rand`) to the default host backend via
  generic constructor marshaling. Dynamic `with <resource> = ...` overrides
  still take precedence.
- **Manifests:** Per-package manifests (for capability grants and dependencies)
  are still on the roadmap and are not yet read by the compiler.
