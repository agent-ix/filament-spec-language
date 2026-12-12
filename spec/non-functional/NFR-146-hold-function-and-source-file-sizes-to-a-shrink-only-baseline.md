---
id: NFR-146
org: agent-ix
title: "Hold function and source-file sizes to a shrink-only baseline"
type: NFR
quality_attribute: maintainability
relationships: []
---
# NFR-146: Hold function and source-file sizes to a shrink-only baseline

## Statement

The repository SHALL provide a size ratchet that holds each non-test function
of a workspace to at most 300 lines and each source file to at most 3,000
lines, apart from the entries of a baseline that can only shrink, and that
other repositories can run with a baseline of their own.

## Scope

The ratchet reads the `src` tree of every workspace member. The baseline has an
`origin` inventory and an active `baseline` section. Active rows remain within
their matching origin rows and shrink-only limits.

## Rationale

A repository that adopts the limits cannot split every large item at once, and
an allowance that can grow is no limit. A repository that may not depend on
this one as a library still needs the same check.

## Measurement and Evaluation

| Metric | Target | Threshold | Method |
| --- | --- | --- | --- |
| Functions or files over the limit and outside the baseline rows | 0 | 0 | unit-testing |

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| NFR-146-AC-1 | `arch-lint size-ratchet --root <path> --baseline <file>` checks the workspace at `<path>` against the origin and active baseline rows in `<file>`. It exits 0 when every measured item is within its active allowance and all active rows remain within the origin inventory and shrink-only limits. It exits 1 when an item exceeds its allowance, an active row is absent from the origin inventory, an active allowance rises above its origin row, or a stale row remains. | unit-testing |
| NFR-146-AC-2 | A function in the `src` tree of a workspace member, member globs expanded, is measured from its signature to its closing brace. One of 300 lines passes; one of 301 lines or more that no baseline row names fails. Functions marked `#[test]`, items under `#[cfg(test)]` and the files named `tests` or `*_tests` are not measured as functions. | unit-testing |
| NFR-146-AC-3 | A `.rs` file in the `src` tree of a workspace member, test files included, of 3,000 lines passes; one of 3,001 lines or more that no baseline row names fails. | unit-testing |
| NFR-146-AC-4 | The active baseline can only shrink relative to its `origin` inventory. The ratchet fails when an active row is absent from `origin` or exceeds its `origin` maximum, when an item exceeds its active row, when an item over the limit has an `origin` row but no active row, and when an active row names a missing item or one now within the limit. | unit-testing |

## Verification

Tests run the built binary over a synthetic workspace with its own baseline,
and the library over synthetic workspaces at and past each limit.
