---
id: TC-904
title: "Scalar-parity claims replay to diverged, agrees, refused and faulted outcomes, and never to Refuted"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-357
    type: verifies
---
# TC-904: Scalar-parity claims replay to diverged, agrees, refused and faulted outcomes, and never to Refuted

## Description

Verify `fsl_replay::replay_operator_parity` and
`fsl_replay::replay_value_parity` settle each outcome of FR-357, and that the
predicate arm of `replay` still refuses a non-`Boolean` function.

Scope: FR-357-AC-1 to FR-357-AC-11, FR-357-AC-13, FR-357-AC-19 to FR-357-AC-21.

## Test Procedure

Function level, over `inc(x: Int[0, 9]): Integer { x + 1 }`,
`inv(x: Int[1, 9]): Rational[0, 1; 1, 9] { 1 / x }` and the
predicate `small`, each request built from the `call_site` `FunctionSite`
of the function it selects, so it carries that function's `declaration`
occurrence and its `value_parity.obligation_identity` (FR-484) and passes
the occurrence check before the argument join (step 4's
assignment naming `inv`'s parameter node therefore reaches the join and
refuses `UnknownParameter`; step 5's `small` has no `value_parity` and its
request carries `inc`'s identity, refusing `NotAValueFunction` first):

1. Replay `inc(3)` against generated 5, `inc(3)` against out-of-range and
   `inv(2)` against generated 1/3.
2. Replay `inc(3)` against 4 and `inv(2)` against 1/2.
3. Replay `inc` and `inv` with `x = 12` and with a Boolean binding.
4. Replay `inc` with `inv`'s parameter node, and with no binding.
5. Replay `small` as a value-parity claim; replay `inc` as a predicate.
6. Replay `inc(3)` with a zero work budget.

Operator level, through `replay_operator_parity` and the call site of each
operator's own function (`inc` `+`, `dec` `-`, `dbl` `*`, `neg` unary `-`),
over operands drawn from `[0, 100]` with result range `[-200, 200]`:

7. `Completed`, `RefusedOutOfRange` and `Undefined`, matching and not
   matching the exact outcome, for each operator.
8. Native `Incomplete` and `ExecutionFault`, with the exact limits starved;
   exact limits starved with a matching native value.
9. An operand of 101; a literal operand with its singleton range.
10. The terminal value of an agreement and of a divergence.
11. An `add` claim with a node the package does not
    hold, a `mul` node under `inc`, a `mul` claim on the `+` node, an
    occurrence key the node does not have, and an undeclared enclosing
    function.

Claim identity, at both levels:

12. Replay a diverging, an agreeing, a refused-input, a starved, a refused and
    an undecodable request, and at the operator level a generated fault and an
    unknown node; compare `claim()` with the claim sent. Compare claims that
    differ in one member.
13. (Retired with FR-357-AC-14.)
14. Build the obligation identity of a parity claim with `parity_obligation`
    and compare it with the structural triple of the claim's node, no model
    and its occurrence ordinal (FR-357-AC-19).
15. (Retired with FR-357-AC-16.)
16. (Retired with FR-357-AC-17.)
17. (Retired with FR-357-AC-18.)
18. Order and refuse harness bounds.
19. Replay a function request and an operator request with the replay
    target replaced by `frame_operation` (`Config::ConfigVersion`,
    `attemptUpdate`), and by `state_clause` (`VersionAdvances`).
20. Replay admitted integer `div` and `rem` applications under their authored
    laws, and lawless `mod`. Distinguish completed values, the selected
    member outside the result range, and a zero divisor. Substitute a
    different checked law or operation at the same claim node. For a native
    domain refusal, vary its kind, member and either endpoint independently
    and omit the structured payload. Replay a missing or changed refusal
    payload with an out-of-range draw. Replay completed quotients under
    Euclidean, Floor and Truncating.
21. Replay a division whose original compilation selected its law outside
    the source header. Vary the retained lock by removing the law, placing it
    under another selection role, changing its owner, or adding a conflicting
    law. Supply an explicit source header that conflicts with the lock.

Read an envelope carrying a `ScalarAgrees` cause, and one whose cause is over
the encoded-size bound.

## Expected Results

- Steps 1 to 3: `Diverged`, `Agrees`, `RefusedInput`.
- Steps 4 and 5: `UnknownParameter`, `UnboundParameter`,
  `NotAValueFunction`, `NotAPredicate`.
- Step 6: `Incomplete`, settling `Incomplete`.
- Step 7: agreement only on the proof-projection matches; the rest diverge;
  `Undefined` always diverges.
- Step 8: `GeneratedFault`, settling `Failed`; `Incomplete` for the starved
  exact evaluation.
- Step 9: `RefusedInput` for 101, an agreement for the literal at its own
  value and a refusal at any other.
- Step 10: `Inconclusive(ScalarAgrees)` and `Failed`; no result settles
  `Refuted`. The envelope round-trips the agreement and refuses the oversized
  one.
- Step 11: `ScalarIdentity`
  (`invalid-request`) with cause `Node`, `Function`, `Operator` and `Occurrence`;
  `UnknownFunction` (`missing-name`); each carries the obligation identity.

- Step 12: `claim()` equals the claim sent on every outcome; a claim differing
  in any member is not equal; an agreement's claim is the report's.
- Step 13: none; retired.
- Step 14: the built identity equals `ObligationIdentity::new(node, None, ordinal)`.
- Step 15: none; retired.
- Step 16: none; retired.
- Step 17: none; retired.
- Step 18: bounds ordered `[0, 0]` before `[0]`, `[10]` before `[2]`; a repeat refuses.
- Step 19: `invalid_runtime_input`/`unknown-member` at `/replay/frame_operation` and `/replay/state_clause`, naming the entry and `function`, before the recompile; the function claim holds no `function` (FR-357-AC-20).
- Step 20: Matching observations agree. A changed value or treating a zero
  divisor as completion diverges. A different operation or law refuses before
  arithmetic. With admitted operands, a missing or mismatched native refusal
  payload settles as `GeneratedFault(ExecutionFault)`. An out-of-range draw
  settles as `RefusedInput` even when the refusal payload is invalid.
- Step 21: The original authority and identity reproduce the admitted law.
  Missing, wrongly scoped, foreign and conflicting selections refuse before
  arithmetic.
