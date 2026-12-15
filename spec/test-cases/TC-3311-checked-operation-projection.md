---
id: TC-3311
title: "Checked operations retain their meaning after package admission"
type: TC
relationships:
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
   their respective receivers. Include a dispatch whose foreign model
   locations are unavailable. Read the refinement history field for the
   selected concrete object at the row boundary.
6. Convert both String and Text to integer, rational, decimal, float
   and quantity values. Check Text length, decimal rounding, rational
   narrowing, quantity negation and scaling in both directions. Compare
   a binary32 and a binary64 fused multiply-add against the exact residual
   of `(1 + ε)(1 − ε) − 1` and convert a finite float to a rational.

## Expected Results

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
   Upcasting retains the bound reference. The override returns 7 and the
   base operation returns 1. A literal foreign body remains callable.
   When foreign terms require missing locations, package projection returns
   `Unsupported` at the linked function with `MissingOperationProjection`
   naming `filament.op.model.dispatch_call` (QSL-4832).
   History projects the selected concrete
   object type and field `last`. Enclosing execution refuses the history
   form (QSL-4826).
6. Conversions retain their declared targets. Rounding −1.35 to one
   decimal place with nearest-even gives −1.4. Narrowing 3/2 retains
   3/2. Negating 6 m, scaling by 3/2 and dividing by 3/2 give −6 m,
   9 m and 4 m respectively. Each fused operation retains −ε².
