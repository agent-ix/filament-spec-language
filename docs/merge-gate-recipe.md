---
type: how-to
---

# Find the focused tests for a change

`cargo xtask merge-gate-recipe` prints the focused test commands for a change.
It maps each changed path to the tests that cover it and prints them. It does
not run them.

## Print the recipe

Commit the change, then run the command from the repository checkout. Name the
checkout with `--workspace` and pass every changed path relative to it:

```sh
cargo xtask merge-gate-recipe --workspace <path> <changed-path>...
```

The changed paths must be exactly the files the branch changes since its
merge-base with `origin/main`. The command fetches `origin/main` to compute
that set. It refuses a list with missing or extra paths and names them.

The command also refuses in these cases:

- `Cargo.toml`, `Cargo.lock`, `.cargo/`, `rust-toolchain.toml` or the xtask
  sources have uncommitted changes.
- `origin/main` changed a path the recipe depends on since the merge-base. The
  output then ends with `VERDICT: MERGE REQUIRED` and the overlapping paths.

## Read the output

The first line names the PR head, `origin/main` and the merge-base. The next
lines are `OVERLAP: none` and `VERDICT: ACCEPT`. Each later line is one command,
in this order:

1. `cargo test ... --no-run` commands that compile each selected test target.
2. Test commands, each with a named module or test filter.
3. The static checks:

   ```sh
   cargo fmt --all -- --check
   cargo run --locked -p arch-lint -- string-edge --fsl .
   cargo run --locked -p arch-lint -- canonical-types --fsl .
   ```

4. `NOTE:` lines, for example a module filter that selects no named tests.
5. `cargo check --locked --workspace --all-targets`.

For a change under `spec/` only, the verdict is followed by
`NO CARGO: spec-only change.` and no commands.

## Run the printed commands

Run the printed commands in order. Run only these focused tests: no
whole-crate or workspace test suite, and no aggregate gate per PR.

Path non-overlap does not prove that the change and `main` agree in meaning.
The tests that run on `main` after the merge cover that case.
