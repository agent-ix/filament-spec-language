# arch-lint

`arch-lint` is the static architecture checker for this workspace. Each
subcommand reads the workspace source and manifests, compares them with rule
data in `spec/architecture/` or beside its own source, and exits non-zero on a
finding.

Use it to check dependency layers, public API surface, the certificate
checkers' allowed dependencies, size and panic ratchets, and source rules before a
change merges. The [crate map](../../README.md#crates) lists every workspace
crate and its role.

## Usage

Run a check from the repository root through Cargo:

```sh
cargo run --locked -p arch-lint -- layering --fsl .
```

Run `cargo run -p arch-lint` with no arguments to print every subcommand and
its flags.

`guards` and `guards-slow` split the checks into fast and slow sets and print
each rule's result as soon as it finishes. `--rules static` selects only rules
that run without starting Cargo; `--rules all` selects every rule in that set,
including Cargo metadata checks. A comma-separated list selects named rules.
The independent-library compile is not part of either guard batch. Run it
explicitly with `default-feature-lib`; `-j` is passed to every package check
and the inherited `CARGO_TARGET_DIR` is used unchanged. `--base <revision>`
adds the changed-file check against that revision.

```sh
arch-lint guards --fsl . --rules static
arch-lint default-feature-lib --fsl . -j 4
make arch-lint-guards
make arch-lint-guards-slow
```

`make arch-lint-guards` keeps the `default-feature-lib` check as a separate
named prerequisite, then runs the fast rule batch. The slow batch remains
available separately.

## Make targets

The Makefile runs the common subcommands:

| Target | Subcommand | Checks |
| --- | --- | --- |
| `arch-lint-layering` | `layering` | Workspace dependency edges against the layering policy |
| `arch-lint-api-surface-fsl` | `api-surface --fsl-only` | Public API rules over this repository |
| `arch-lint-qualified-core` | `qualified-core` | Core crates depend on nothing above the core |
| `arch-lint-trusted-base` | `trusted-base` | Certificate checkers share no code with producers |
| `arch-lint-crate-split` | `crate-split` | Module ownership against a split plan file |
| `arch-lint-default-feature-lib` | `default-feature-lib` | Each workspace library compiled alone with default features |
| `arch-lint-direction` | `direction` | Backend dependency direction across repositories |
| `recursion-scan` | `recursion-scan` | Recursion outside the allowlist |
| `function-size` | `size-ratchet`, `test-binary-size` | Function, file and test-binary size limits |

`make arch-lint` runs the API-surface, qualified-core and trusted-base targets.
`arch-lint-direction` needs `IR_CLONE`, `RT_CLONE` and `CG_CLONE` set to local
checkouts of those repositories.

## Testing

```sh
cargo test --locked -p arch-lint
```
