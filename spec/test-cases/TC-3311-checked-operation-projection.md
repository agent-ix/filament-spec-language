---
id: TC-3311
title: "Checked operations retain their meaning after package admission"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-096
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-940
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-390
    type: verifies
---
# TC-3311: Checked operations retain their meaning after package admission

## Description

Exercise FR-940-AC-86 at execution. An admitted operation identity alone
cannot establish that the reader projected the right operands or law.

## Test Procedure

Check each unit once, emit it, strictly admit the bytes and supply the
original identities and equality decisions. Use the same arguments on the
source and package routes. Compare completed values against the independent
expectations below and compare ordered charges for scalar calls.

Compare the expression identities in the writer catalog and admitted examples
with the reader's live dispatch list in both directions
(`writer_operations_have_reader_projections`). Exclude declarations, claims,
temporal, protocol and state control operators handled outside expression
frames. Exclude `filament.op.collection.index` only while IR-1491 prevents
admission. Remove a dispatch table and keep a sibling call that reaches an
equality only in its guard or body. Try absent, foreign and missing-row
equality supplies on each reader path, then select a clause that reaches only
the missing table.

1. Compare Text with the literal `é` using both equality and inequality.
   Supply composed `é`, decomposed `e` followed by U+0301, then `e`. Use
   `nfc` and `binary-utf8` separately. Compare the first two as String.
2. Prepare closed protocol captures that call those Text functions on
   the ordinary and caller-funded paths. Give each owner exactly the
   retained bytes and work it consumes, then shorten one bound at a time
   by one. Cancel before preparation by request and by deadline.
3. Construct a set, bag and ordered set from 2, 1, 2. Fold and reduce
   the sequence 2, 3 with step `a * 10 + x` and fold identity 1. Flat map
   the same sequence through a function that repeats each digit twice.
4. Test the sole member's phase in a one-member population using `only`.
   Apply both presence quantifiers to the empty clock sequence and to
   two elements with only the first present, as in TC-2663. Inspect
   the admitted selector set's original place, owner and element type.
   This case covers `filament.op.option.slots` as the domain of
   `forall` and `exists`. QSL-4833 covers standalone clock collection size.
5. Read a relationship in both directions, follow a field edge, upcast
   an object reference and call the overridden and base operations on
   their respective receivers. For relationship and field walks, supply
   N then N + 1 members for a linked maximum N. Include a skipped branch,
   pre and post observations, two exceeded bounds with labels ordered
   opposite to their population keys and an unbounded walk.
   Exercise ordinary, funded and diagnostic paths. On a single dispatch
   table, run a receiver with a usable body and one with missing foreign
   term locations. Repeat with a false guard before that unavailable body,
   then with a guard whose own locations are missing. Reach that guard in
   a temporal `holds` atom. Read the refinement history field for the
   selected concrete object at the row boundary.
6. Convert both String and Text to integer, rational, decimal, float
   and quantity values. Check Text length, decimal rounding, rational
   narrowing, quantity negation and scaling in both directions. Compare
   a binary32 and a binary64 fused multiply-add against the exact residual
   of `(1 + ε)(1 − ε) − 1` and convert a finite float to a rational.

## Expected Results

The sets of expression identities coincide with no duplicate dispatch entry.
Omitting a dispatch table yields `MissingOperationProjection` naming the call.
The reached equality takes precedence with `MissingEqualityWitness`,
`ForeignEqualityWitness` or `UnknownEqualityWitness` respectively. The unrelated
clause keeps the table refusal. A denied charge retains the first budget stop.

1. Both equality applications select the Text profile law and the declared
   mode. Equality yields true, true, false for NFC and true, false, false
   for binary UTF-8. Inequality inverts each result. String equality is
   false for the two distinct scalar sequences.
2. At exact funding both projections yield the expected Boolean. A short
   grant returns the original first denied charge. Cancellation preserves
   its cause and consumes no work or retained bytes. No refused product
   escapes.
3. The set and bag have sizes 2 and 3. The ordered set is 2, 1. Fold
   returns 123 and reduce returns 23. Flat map returns 2, 2, 3, 3.
4. The sole phase equals 0 and differs from 1. Forall and exists yield
   true and false on the empty sequence, false and true on the mixed one.
   The checked quantifier uses the original place, its receiver and
   `Set<Integer>[0, 2]`.
5. Navigation and reachability follow the declared end and field.
   Both routes check each linked population once per clause in ascending
   `DeclarationKey` order, checking current, pre, then post. N passes, N + 1 gives
   the same first set cardinality refusal with bound [0, N] and actual count
   before any charge, even in a skipped branch. Unbounded walks are unchanged.
   The public control `a_context_population_bound_is_preserved_without_reachability`
   checks a context-only bound on both routes. TC-1054 checks its exact
   claim link, member type and `Type` occurrence without a linked walk.
   Upcasting retains the bound reference. The override returns 7 and the
   base operation returns 1. A literal foreign body remains callable.
   When foreign terms require missing locations, only entry to the selected
   guard or body raises `DispatchRefusal` (QSL-4832). Selection and preceding
   charges remain, with zero charges for that function's terms. A false guard
   leaves its unavailable body unentered. The call keeps its locus. The
   `unknown_required_feature` / `unsupported-feature` fields are exactly
   `feature` (`filament.op.model.dispatch_call`), `package` and `node`
   (canonical full function key). The temporal clause stops at position zero
   with `ConditionRefused` and the original evaluation.
   History projects the selected concrete type `M::ConfigVersion` and field
   `last`. The admitted whole-refinement view names the original declaration
   and contains one history row.
6. Conversions retain their declared targets. Rounding −1.35 to one
   decimal place with nearest-even gives −1.4. Narrowing 3/2 retains
   3/2. Negating 6 m, scaling by 3/2 and dividing by 3/2 give −6 m,
   9 m and 4 m respectively. Each fused operation retains −ε².
