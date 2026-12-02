---
id: TC-1330
title: "Native composition carries and checks premises"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-530
    type: verifies
---
# TC-1330: Native composition carries and checks premises

## Description

Verify FSL's compile and read-back of FSpec FR-491's `composition-decl` and
its settlement from FSpec FR-492's request over real native `Producer` and
`Consumer` packages and independently produced premise results.

## Test Procedure

Compile `Producer` and `Consumer` (FSpec TC-983) as real native packages, and
the composing unit of FSpec TC-985 case 1 importing them. Produce each
component guarantee's result by running its own item (the in-process model
checker where it routes, a plugin result entry where the case says so), and
build the settlement request from those results. Then:

1. Run FSpec TC-985's cases through compile and read-back, including source
   composition-profile selection and its exact checked-body/lock binding, and
   replace the slots with a Boolean flag (FR-530-AC-1, FR-530-AC-11).
2. Settle the positive request (FR-530-AC-3).
3. Supply, one per run, the dependency's guarantee over `Consumer`, a weaker
   `Producer` clause, a safety guarantee, and a same-named `Sends` from a
   third package (FR-530-AC-2).
4. Add the mutual dependency under each of the four rules without a matching
   selected composition profile, with and without a registered provider. Keep
   the analyze-routed cases profile-free and exercise their separate
   FR-1044/FR-348 path (FR-530-AC-4; AC-5 is withdrawn).
5. Run FSpec TC-983 case 5 (FR-530-AC-6).
6. Add a discharge record naming no pool entry, one whose pool entry is over
   another subject, and one naming an `inconclusive` result (FR-530-AC-7).
7. Add a forged slot, then a premise result for another slot's identity
   (FR-530-AC-8), then one for the same guarantee under other assumptions or
   none (FR-530-AC-10).
8. Declare a `rely` on a peer clause no `guarantee` covers; a peer guarantee
   conditional on a fairness constraint nothing supplied implies; a `weaker` at
   slot 3 with an `absent` at slot 4; two `absent` slots; and, with the
   interface declared and not weaker, a peer result absent, `tested`,
   `inconclusive`, of another subject and of another clause (FR-530-AC-9).
9. Compile a selected two-guarantee assume-guarantee cycle and settle it
   through native `fsl-replay::planner`. Supply each candidate result through
   the existing component-guarantee result family, beginning with an empty
   prior set; assert that a peer proved in a round is available only in the
   next round, each result key carries its exact prior-round assumption
   subset, only `proved` guarantees enter the next set, and the complete set
   plus equality round settles `proved` with the exact
   `discharge.composition_profile` and `{round, assumptions, results}` entries
   (FR-530-AC-12, FR-530-AC-13).
10. Change a round result to name a foreign guarantee, an undeclared peer, or
    a declared peer absent from the prior round; change an ordinary acyclic
    result to use a subset or superset instead of its exact source-derived
    assumptions; and change the profile reference or a recorded component
    identity. Each invalid key or record is refused, and the unrelated clause
    remains unchanged (FR-530-AC-11, FR-530-AC-12).
11. Make a selected cycle stabilize at a proper subset with only valid
    nonterminal results, then repeat it with a valid refutation, typed
    `unsupported`/`incomplete` result, cancellation, malformed evidence and
    `planner.max_work` exhaustion. The stable subset is `unsupported`; the
    other cases preserve their typed outcome, and growth rounds do not exceed
    the guarantee count (FR-530-AC-13).

Compile an unrelated supported clause in the composing package and settle it
in every run. The TL-9 algorithm, FR-348 negotiation and FR-380 transfer are
exercised only through the results they produce; each mismatch and cycle case
must fail against a planner that accepts a referenced result as proof. Tag
the tests `#[trace("TC-1330", "<AC id>")]` and `#[trace("FSpec-TC-983")]` or
`#[trace("FSpec-TC-985")]` for each FSpec case they run.

## Expected Results

1. FSpec TC-985's results; the flag refused `invalid_runtime_input`/
   `wrong-value-kind`.
2. `proved`, `decisive-witness`, with the discharge record.
3. Each `inconclusive`, `premise-unproved` naming the liveness-dependency
   slot.
4. Each item `unsupported`, `unsupported-requested-capability`, kind
   `composition`, form `fixed-point`, both guarantees in edge order, with no slot
   read, no provider called and no `fixed-point` slot.
5. FSpec TC-983 case 5's five distinct outcomes.
6. The first two refused `invalid_runtime_input`/`invalid-value` at the
   record; the third discharges nothing.
7. Each refused `invalid_runtime_input`/`invalid-value`.
8. `refuted`, `decisive-counterexample`, `mismatch` naming the peer, the clause,
   the slot and `absent`/`weaker`, with the complete slot list when the work
   limit suffices and `incomplete` naming `max_work` when it does not; the slot 4
   `absent` for the mixed case and the lower slot for two `absent`; each
   not-weaker case `inconclusive`, `premise-unproved`, never `refuted`.
9. The selected exact DefinitionRef in the body and one matching locked
   `composition_profile` selection; absent profile references stay null and do
   not authorize cycles. The completed fixed point's composition `discharge`
   carries that DefinitionRef and its `iterations`: round 0 with empty
   assumptions, each round's sorted prior-round proved slot indices and one
   exact component request/result per slot in declaration order, and the final
   equality round. The checker derives each next set from the results. No result
   from a round is used as a same-round assumption.
10. The foreign, undeclared, or not-yet-available assumption and the changed
    ordinary acyclic key or recorded identity are each refused. The unrelated
    clause settles unchanged.
11. A valid stable proper subset is `unsupported`; valid `refuted`, typed
    `unsupported` and `incomplete`, cancellation, malformed evidence and
    `planner.max_work` exhaustion retain their own specified precedence. The
    growth-round count is bounded by the number of guarantees.

The unrelated clause settles unchanged in every run.
