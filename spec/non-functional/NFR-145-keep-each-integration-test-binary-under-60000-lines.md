---
id: NFR-145
org: agent-ix
title: "Keep each integration test binary under 60,000 lines and give each root test module a reason"
type: NFR
quality_attribute: maintainability
relationships: []
---
# NFR-145: Keep each integration test binary under 60,000 lines and give each root test module a reason

## Statement

The repository SHALL hold every integration test binary of every workspace
crate to at most 60,000 lines, counting every distinct `.rs` file in the
binary's module tree, and SHALL list, with a reason, each test module of the
root crate.

## Scope

The limit has no exceptions. A binary is every `test` target that
`cargo metadata` reports for a workspace member. Its module tree is the
crate-root file plus each file that a `mod name;` declaration or a
`#[path = "..."]` attribute reaches, whatever `cfg` gates the declaration, so
the count is the upper bound over every feature set. A file reached through
two paths counts once.

The root crate is the workspace package at the repository root. A root test
module is a module declared directly in the crate root of one of its test
binaries whose files hold a `#[test]`. Its reason names one of five
categories: `root-surface`, `repo-wide`, `cross-crate`, `dev-cycle` or
`feature-gated`. `feature-gated` applies to the binary that only builds with
the `checked-handoff` feature.

## Rationale

One edit to a test file rebuilds and relinks the whole binary that holds it.
A binary of several hundred thousand lines makes a focused test run slow and
hides which tests belong to which engine. A reason per root test module keeps
tests in the crate that owns the behaviour unless a named property keeps them
at the root.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Integration test binaries over 60,000 lines | 0 | 0 | unit-testing |
| Root test modules without a reason, or reasons without a module | 0 | 0 | unit-testing |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-145-AC-1 | `arch-lint test-binary-size` reads the test targets from `cargo metadata`, walks `mod` declarations and `#[path]` attributes with `syn`, and fails and names the binary and its line count when the distinct files of its module tree total more than 60,000 lines. A binary of exactly 60,000 lines passes. | unit-testing |
| NFR-145-AC-2 | The same command fails when a root test module has no line in `tools/arch-lint/root-test-modules.txt`, when a line names no root test module, when a line has no category or reason, or when `feature-gated` is claimed by a module outside the `it_handoff` binary. | unit-testing |

## Verification

Unit tests build synthetic workspaces. An oversized binary and a missing or
stale reason each fail the check, and a binary at the limit passes. The check
runs over the real workspace as `make function-size`, which `make ci` runs.
