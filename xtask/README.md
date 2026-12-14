# xtask

`xtask` is the workspace's developer task runner. It holds the CI lanes, the
conformance and example gates, the qualification and parity runs, workspace
structure checks and the release gates, as `cargo xtask` commands.

Use it to run the same gates CI runs and to find the focused tests for a
change. `arch-lint` holds the static source rules. The
[crate map](../README.md#crates) lists every workspace crate and its role.

## Usage

Run a command from the repository root:

```sh
cargo run --locked --package xtask -- conformance
```

To list the focused test commands for a set of changed files:

```sh
cargo run --locked --package xtask -- merge-gate-recipe --workspace . fsl-eval/src/lib.rs
```

Run it with no command to print the usage text.

## Commands

| Command | What it does |
| --- | --- |
| `ci`, `conformance`, `examples-check` | CI lanes, the conformance corpus and the examples gate |
| `test-suites <lane>` | Runs `cargo test` and fails when a suite runs no tests |
| `seam-probe` | Builds the seam crates under the seam-probe configuration |
| `facade-tests`, `consumer-facades` | Checks each consumer fact has a facade path and a test |
| `typed-identifiers`, `pin-check` | Identifier typing and git dependency pins |
| `refinement versioning`, `refinement layering` | Refinement gates over a corpus |
| `qualify`, `parity`, `backend-agreement` | Product qualification and backend agreement |
| `proofs` | Runs the workspace's Kani harnesses |
| `merge-gate-recipe` | Prints the focused test commands for changed paths |
| `clean-clone-check`, `release-check`, `tag-release` | Release gates |

Most commands have a Make target of the same name, such as `make conformance`
and `make examples-check`.

## Testing

```sh
cargo test --locked -p xtask
```
