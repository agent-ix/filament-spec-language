---
type: how-to
---

# Inspect requirement traceability

Find the tests and production functions that claim a requirement, then compute
the repository's coverage matrix. Run these commands from the repository root
with the installed Quire CLI.

## Prepare the modules

Check the CLI and install the default schema modules:

```sh
quire --version
quoin module ensure-defaults
```

Quire discovers the installed modules when `--module` is omitted.
`--scope` names the repository: its `spec/` directory supplies documents,
and the remaining source tree supplies trace tags.

An explicit `--module` names a schema-module directory containing
`manifest.yaml`. The repository's `spec/` directory holds documents;
use `--scope .` to select them.

## Find code and tests

Inspect one source file:

```sh
make trace TRACE_ARGS='--file fsl-foundation/src/bound.rs --json'
```

Inspect one criterion:

```sh
make trace TRACE_ARGS='--id FR-097-AC-1 --json'
```

The `claims.verifies` array lists test claims.
The `claims.implements` array lists production-code claims.
Citations are mentions and provide no test evidence.

## Compute the matrix

```sh
make matrix MATRIX_FORMAT=json
```

This invokes `quire matrix --scope <repository> --format json` directly.
Its output contains `coverage_matrix.entries` and
`coverage_matrix.errors`. Each entry contains the declared criteria and
their binders. A binder identifies a tagged symbol; it does not establish
that a test passed.

For an acceptance gate, request strict coverage explicitly:

```sh
quire matrix --scope . --strict --format json
```

Strict mode returns failure for gaps in the computed matrix.

