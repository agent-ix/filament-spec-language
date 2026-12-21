---
id: TC-174
title: "Checking and evaluation produce identical results before and after the split"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-068
    type: verifies
---
# TC-174: Checking and evaluation produce identical results before and after the split

## Description

Verify that moving checking to `check` and rewiring evaluation over `check`'s
accessors changes no observable behavior: the same domain package, the same
arguments, object environment and caller bounds produce the same `CheckedPackage` (or
the same refusal set) from checking, and the same `Evaluation` (or the same
`InputRefusal`) from evaluation, before and after the move. This test catches
a split whose module-shape criteria (TC-170 through TC-173) all pass but
whose accessor plumbing is wrong — for example, `check`'s accessor for a
function's `slots` accidentally returning a different function's `slots`,
or `CheckedPackage::call`'s admission step validating against the wrong
parameter list after the type's fields became accessor calls instead of
direct field reads. A shape-only review of the split would not catch this;
running the same fixture through both the pre-move and post-move code is
what does. Critically, this class of bug is unobservable with a
single-function package, or with functions of identical shape: an accessor
that returns function B's `slots` for function A produces no visible
difference unless the two functions actually differ in parameter count,
slot count or dispatch-table membership, per FR-068-AC-5's own named
discriminating-fixture requirement. The successful-package fixture this
test selects MUST therefore include at least one pair of functions
differing from each other in shape, not merely one function repeated;
a fixture drawn only from a single-function or identically-shaped-functions
case is green on the exact bug this test exists to catch and does not
satisfy this test's intent even if it otherwise runs both pre- and post-move
code. Scope: FR-068-AC-5.

## Test Procedure

1. Select the existing checking and evaluation fixtures already used by
   `value::expression`'s own tests (the function-application and dispatch
   fixtures FR-065/FR-062's tests exercise), covering: a package that
   checks and evaluates successfully, chosen or constructed to contain at
   least one pair of functions differing from each other in parameter
   count, slot count and dispatch-table membership (a single-function
   fixture, or one whose functions are all the same shape, does not satisfy
   this step — see Description); a package `PackageDeclarations::check`
   refuses (at least one case per `CheckCause` variant already covered by an
   existing test); a `CheckedPackage::call`/`evaluate` invocation refused by
   `InputRefusal` (unknown function, arity mismatch, wrong value kind,
   dangling reference).
2. Run each fixture against the pre-move code (the commit immediately
   before this requirement's implementation) and record its full result:
   the `CheckedPackage` construction outcome (success, or the exact
   `SemanticCheckRefusal` set); for a successfully checked package, each called
   function's own `slots` count as `check`'s accessor reports it,
   recorded directly and separately from the `Evaluation` result (not
   inferred from whether `Evaluation` happens to expose it); and the
   `CheckedPackage::call`/`evaluate` result (the exact `Evaluation` or the
   exact `InputRefusal`).
3. Run the identical fixtures against the post-move code and record the
   same fields, including each called function's `slots` count recorded
   directly in the same way.
4. Compare the pre-move and post-move results field for field for every
   fixture.

## Expected Results

- Step 4: every fixture's pre-move and post-move results are identical,
  field for field — the same checked/refused outcome from checking, each
  called function's own `slots` count recorded directly, and the same
  evaluated/refused outcome from evaluation; any fixture whose post-move
  result differs from its pre-move result, in any field (including a
  `slots` count that matches the wrong function even if `Evaluation`
  itself is otherwise unaffected), fails this test and names the fixture
  and the differing field.

**Amendment (implementation, PR #282 review F1): steps 2-3, as landed.**
`fsl-eval/src/value/expression/mod.rs`'s own `#[cfg(test)] mod tests` (not an
external `tests/` file: `check`'s `slots` accessor is `pub(crate)`, and
`check` itself must import nothing from `value::expression` even in test
code per FR-068-AC-3/TC-172, so `value::expression` — the legitimate
consumer direction — is this test's one correct home) runs the fixture
against the current tree only, not literally against a checked-out pre-move
commit's binary: this crate's test harness has no mechanism to run two
different commits' code from within one `cargo test` invocation. In its
place, `function_slots_are_stable_across_declaration_order` asserts the
exact invariant a working accessor must hold — each function's own `slots`
count, read directly, is unaffected by the other function's presence or by
declaration order — against a fixture built specifically to discriminate
the named bug class (two functions differing in parameter count and body
shape); `call_resolves_by_name_regardless_of_declaration_order` does the
same for `CheckedPackage::call`'s result. Both would fail on exactly the
accessor-mixup bug this test case's Description names. What this does not
do is establish that today's values match some independently-recorded
pre-move baseline byte for byte — there is no such recorded baseline for
this fixture — so a regression that shifted *both* functions' slot counts
identically, in a way that happened to preserve their relative difference,
is not something this amendment's tests could catch; only a per-function
mismatch (the bug class actually named) is.
