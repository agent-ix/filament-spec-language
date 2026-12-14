---
id: TC-157
title: "Report pending, passing and failing T-12 API-surface rules"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-060
    type: verifies
---
# TC-157: Report pending, passing and failing T-12 API-surface rules

## Description

Verify that `arch-lint api-surface` reports a rule whose required path is
absent as `pending` without scanning for call sites, reports a rule with no
disallowed call site as `passing`, reports a rule with a disallowed call site
as `failing` with file, line and module named, respects `::`-segment module
matching (a textual prefix that is not a segment boundary, such as
`model_query` under a `model` allow-list, is not treated as allowed), and
reproduces the real, current pending/failing/passing state of
the live rules against FSL's own head. T12-B, T12-C, T12-D and T12-F are
RETIRED (the constructors they guarded no longer exist). Scope: FR-060-AC-1 through FR-060-AC-4.
The checker wire-type check (FR-060-AC-13) is verified over seeded trees and the repository's own source.
The same test case also verifies FR-060-AC-11 and FR-060-AC-12: the separate
public-surface ratchet and per-crate `unreachable_pub` lint.

## Test Procedure

1. Run the check with a rule whose required file path does not exist in the
   scanned tree.
2. Construct a small source tree where a rule's required path exists and every
   call to its protected constructor is inside the rule's allowed caller
   module(s). Run the check.
3. Construct a source tree where a rule's required path exists and one call to
   its protected constructor is outside the rule's allowed caller module(s),
   at a known file and line. Run the check.
4. Construct a source tree with a module literally named `model_query`
   containing a call to a protected constructor, under a rule whose
   allowed caller is `model`. Run the check.
5. Run `arch-lint api-surface` against FSL's real source tree at head.
6. Build a fixture workspace with a provider library and a dependent library.
   Use one public item from the dependent crate and leave a sibling item
   unreferenced; run the public-surface checker against the fixture.
7. Add a new unreferenced public item and a new baseline row without changing
   the pinned baseline fingerprint; run the checker.
8. Reference an item only from the dependent crate's integration tests. Run
   once with the item ungated and once with it gated by `test-support`.
9. Build a fixture crate whose public item sits below a private module while
   `unreachable_pub` is denied.
10. For an authorized external-boundary registration in the root crate's
    `complete` module, inspect the named origin rows against the coordinator
    ruling and one consumer-shaped lifecycle test. Check every registered
    item against that test, remove retired active rows, and run the real
    public-surface checker. Record exact before/after row inventories without
    claiming the test is a production editor host.

## Expected Results

- Step 1: the rule reports `pending`, naming the missing required path; no
  call-site scan is attempted or reported for that rule.
- Step 2: the rule reports `passing`.
- Step 3: the rule reports `failing`, naming the call site's exact file, line
  and enclosing module.
- Step 4: the call inside `model_query` is reported as a violation (not
  treated as inside `model`), because segment matching requires a `::`
  boundary, not a textual prefix.
- Step 5: T12-A reports `pending` or not evaluated (no `--cg` checkout is given); the live rules report their real findings. This output is captured for the PR body as real, not synthetic, evidence -- the check is not tuned to exclude any finding.
- Step 6: the externally referenced item passes and the unreferenced sibling
  fails with its crate and item path.
- Step 7: the new item and attempted baseline addition both fail.
- Step 8: an ungated test-only user remains a finding; the same test reference
  satisfies the checker only when the item is gated by `test-support`.
- Step 9: compilation fails with `unreachable_pub` naming the item.
- Step 10: only the named complete-module boundary items are registered;
  each is driven by the lifecycle test and the real guard accepts the
  resulting origin/active inventories. Other additions retain the existing
  shrink-only rule.

## Metadata

- Priority: P1
- Target Integration: `tools/arch-lint/api_surface.rs`, `tools/arch-lint/public_surface.rs`
- Automation: Automated Rust unit tests (steps 1-4) plus one manual real-data run (step 5)

## Dependencies

**Upstream:** [FR-060](../functional/FR-060-check-fsl-api-surface-boundary.md).
**Downstream:** none.
