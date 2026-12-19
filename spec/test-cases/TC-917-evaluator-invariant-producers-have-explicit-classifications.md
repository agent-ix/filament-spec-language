---
id: TC-917
org: agent-ix
title: "Evaluator invariant producers have explicit FSL classifications"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-090
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-397
    type: verifies
---
# TC-917: Evaluator invariant producers have explicit FSL classifications

## Description

Verify every production evaluator detecting site in FR-090's producer
table. Scope: FR-090-AC-15, FR-090-AC-16, FR-090-AC-17, FR-090-AC-18,
FR-090-AC-20, FR-090-AC-22, FR-096-AC-15 and FR-397-AC-9 (the
`ieee-profile-unresolved` producer row).
Fixtures are private malformed checked-state probes, not public unchecked
authority. A test of `InternalFault::new` alone does not exercise a producer.
`record-present-value-missing` uses its existing local source-inspection
proof. Every other table row requires a real detecting site and malformed-state
controls; the locally unreachable Record condition is the sole inspection-only
producer proof.

## Test Procedure

1. Maintain a fixture inventory keyed by FR-090's producer condition and
   detecting site. Cover stack finalization and extraction; frame/local/task
   scheduling; reaches and conversions; IEEE and quantity construction;
   field/attribute/Option projection; local/imported/dispatch resolution;
   tuple/record construction; flatten and population-query checked shapes;
   edge traversal; ordered comparison; iteration, fold, sum and stop reporting.
   Where a row names several detecting sites, exercise each site (including
   both return-frame consumers, all callable-resolution consumers, both sum
   accumulator checks, and iteration start/resume/finish). For every fixture,
   mutate only the prerequisite needed to reach the stated condition and
   assert the table's exact identifier at the actual producer, except for
   `record-present-value-missing`. For the Record row, inspect the Record path
   and `pop_many` in `fsl-eval/src/value/expression/evaluate.rs`: `present`
   counts all Present slots; `pop_many(present)` either stops with stack
   underflow or returns exactly `present` values; the zip with declared
   fields visits a prefix of slots and consumes one value only for each
   Present slot. Thus `values.next()` cannot return None at a Present slot,
   even with a shorter declaration or a malformed value stack. Record this
   proof against FR-090-AC-18 and inspect the defensive branch's table
   classification. Do not replace producer logic or inject a preconstructed
   fault to simulate execution of that branch. Include a state predicate
   whose attribute receiver is a reference to an object removed from the
   current state; drive it through public evaluate (and public call where the
   fixture admits a call) rather than only a private malformed-state probe.
2. Include direct S6a `not x`, `x: Boolean`, with an Integer argument bypassing
   admission. Pair it with a valid Boolean argument and with the same Integer
   supplied through each public package API's normal admission.
3. Give each malformed run caller bounds sufficient to reach the detecting
   site and pair it with a valid run sharing the executed prefix. Include
   producers reached both early and late in evaluation. Exercise finite-bound
   stops and direct cancellation separately at their defined observation
   points; neither mechanism changes producer classification or depends on a
   charge cadence.
4. Drive an actual FSL producer fault through each public call/evaluate fault
   propagation seam and replay fault mapping. Retain its original identifier.
5. Exercise negative controls: absent Option payload remains NoneValue;
   absent/null optional edge gives no targets; false dispatch precondition
   remains family undefined; absent-key and cardinality remain family
   outcomes; sum out-of-domain remains undefined; unresolved replay reference
   retains ReferenceUnresolved; witnessed reads keep their existing behavior.
   Include independently named quantity-unit, population-resolution and
   occurrence-provenance faults, and ordinary kernel operation outcomes.
   Execute actual IEEE-to-rational finite in-domain, negative-zero loss,
   NaN/infinity undefined and out-of-domain refusal controls; retain their
   ordinary Outcome discriminants and loss provenance. Exercise bounded stop
   behavior independently through the common stop record.
   Exercise request cancellation through FSL's own polling/stop boundary,
   not an invented kernel Outcome cancellation variant.
6. Inspect that the production caller uses the Rational-domain IEEE
   conversion API directly, with no shared evaluator meter parameter, outer-
   error arm or `ieee-conversion-rejected` producer row.
   Reconcile the inventory with actual remaining producers; retain the Record
   proof and every other detecting-site fixture under FR-090-AC-20.

## Expected Results

Every execution fixture in step 1 returns an S6a InternalFault with the exact
FR-090 identifier, category internal failure and code `runtime_invariant`,
with no manufactured CheckedInvariantCause, kernel refusal, family refusal or
Evaluation. The inventory exposes missing sites rather than treating a shared
helper test as coverage for its callers. Compile-only seam probes are excluded.
The Record inspection-only row establishes the count/iterator proof and retains
the specified `record-present-value-missing` classification without claiming
an executed fault. The Rational-only API inspection establishes that the
retired outer-error producer no longer exists. The Record proof grants no
exception to any other row, especially the publicly admission-reachable empty
object identity.

Step 2 returns `boolean-value-expected` directly, completes for Boolean, and
returns `CallFailure::Input` at public admission for Integer. Step 3 retains
each producer's exact fault classification, with no retry or later retention.
Earlier finite-bound stops retain their common stop records; direct
cancellation is observed at its defined polling point. Step 4 retains
stage and invariant as `CallFailure::Fault` or a replay Failed terminal with
internal-failure diagnostic and unavailable basis, not Input or Inconclusive.
Step 5 keeps each existing outcome or independently named fault and does not
route it through a default table classification. Ordinary IEEE outcomes and
FSL-owned cancellation retain their actual channels and loss provenance; this
inspection exception does not weaken their execution tests.
For the removed-object attribute case, the exact fault is
`attribute-slot-unresolved` at S6a and crosses the public seam as
`CallFailure::Fault`, without a panic or a manufactured semantic outcome.
