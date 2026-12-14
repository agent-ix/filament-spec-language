# Contributing

Thanks for your interest in contributing to this project.

## Before you open a pull request: sign the CLA

Every contribution requires a signed Contributor License Agreement. Read it
at [`CLA.md`](CLA.md) in this repo before you start writing code.

When you open your first pull request, the CLA Assistant bot will comment
with instructions to sign electronically. Sign once and it's recorded for
future contributions across the org.

## Changes

- Write code, tests, tools and checks in Rust. Do not add Python or shell
  scripts that carry logic.
- Run the tests for the crates and modules you changed. Print them with
  `cargo xtask merge-gate-recipe --workspace . <changed-path>...` (see the
  [merge gate recipe](docs/merge-gate-recipe.md)). Do not run whole suites or
  `make ci` as a pull request check.
- Tag each new test with the acceptance criterion it checks:
  `#[trace("FR-n-AC-m")]`. Name the criterion, not only the requirement.
- Tag a function that implements a criterion with the bare
  `#[implements("FR-n-AC-m")]` after `use ix_trace_rs::implements;`. The
  trace tools do not read a path-qualified attribute.
- Each pull request gets one independent review, scoped to the change.

## Questions

Open an issue, or find us on [Discord](https://discord.gg/k8DVhuYBR2).
