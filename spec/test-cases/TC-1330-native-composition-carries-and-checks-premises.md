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

Compile `Producer` and `Consumer` (FSpec TC-983) as real native packages that
select one shared model package and add no operation contract, and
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
   (FR-530-AC-8), then a `proved` result for the same guarantee made under no
   assumptions for a slot keyed with one, and one whose `assumptions_used`
   names a peer outside the key, and a `refuted` and an `inconclusive` result
   with no `assumptions_used` for that slot (FR-530-AC-10).
8. Declare a `rely` on a peer clause no `guarantee` covers; a peer guarantee
   conditional on a fairness constraint nothing supplied implies; a `weaker` at
   slot 3 with an `absent` at slot 4; two `absent` slots; and, with the
   interface declared and not weaker, a peer result absent, `tested`,
   `inconclusive`, of another subject and of another clause (FR-530-AC-9).
9. Compile a selected assume-guarantee graph with two cyclic SCCs, the second
   depending on the first, plus a downstream acyclic singleton. Settle it
   through native `fsl-replay::planner`, supplying only exact values through
   the existing component-guarantee result family. Assert dependency-first
   group order, exact `scc` markers, kinds, slot vectors, local round numbers,
   and result slots. For the second SCC, verify exact provider request keys
   retain proved first-SCC peers while local assumptions contain only the
   second SCC's preceding-round proved slots. Verify the acyclic singleton has
   one round, empty local assumptions, and its full source-derived key. The
   completed groups carry the exact `discharge.composition_profile` and
   settle `proved` (FR-530-AC-12).
10. Build two independent cyclic SCCs and supply results in reversed and
    canonical pool order; assert the same dependency-ready lexicographic
    group order. Change a result's SCC marker, slot, foreign guarantee,
    undeclared peer or peer absent from the prior local round; change an
    ordinary acyclic result to use a subset or superset instead of its exact
    source-derived assumptions; and change the profile reference or recorded
    component identity. Each invalid key or record is refused at its first
    differing entry, and the unrelated clause remains unchanged
    (FR-530-AC-11, FR-530-AC-12).
11. Make a cyclic group stabilize at a proper subset with only valid
    nonterminal results. Then provide a terminal round with multiple valid
    refutations whose counterexamples are real (reachable safety violations
    on the shared subject) and an `unsupported` result, verifying the lowest refuted
    slot wins and carries its exact counterexample; provide another round with
    `proved`, `incomplete`/cancelled and `unsupported`, verifying the first
    typed non-refutation result by slot wins. Make an acyclic singleton before
    a later SCC settle as `tested`, `refuted`, `inconclusive`, `absent`,
    `unsupported` and `incomplete`/cancelled. Verify typed outcomes, the
    `inconclusive` mapping for other non-proved values, stopping before later
    groups, malformed evidence refusal and `planner.max_steps` exhaustion
    (FR-530-AC-13).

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
7. The forged slot and the other slot's result refused
   `invalid_runtime_input`/`invalid-value`; the unassumed `proved` result
   fills the slot with used set `[]`; the outside peer refused at
   `assumptions_used`; the `refuted` and `inconclusive` results never make the
   slot `proved` and stay its outcome.
8. `refuted`, `decisive-counterexample`, `mismatch` naming the peer, the clause,
   the slot and `absent`/`weaker`, with the complete slot list when the step
   limit suffices and `incomplete` naming `max_steps` when it does not; the slot 4
   `absent` for the mixed case and the lower slot for two `absent`; each
   not-weaker case `inconclusive`, `premise-unproved`, never `refuted`.
9. The selected exact DefinitionRef in the body and one matching locked
   `composition_profile` selection; absent profile references stay null and do
   not authorize cycles. The composition `discharge` carries one
   dependency-first group per SCC, including the acyclic singleton, and each
   exact marker, kind and slot vector. Cyclic groups carry their own local
   rounds and equality round. Every result carries its group marker, slot and
   exact request/result; predecessor proofs remain in later component request
   keys but not in the later SCC's local assumptions. The acyclic singleton
   keeps the full source-derived key.
10. Reversed and canonical guarantee-pool order produce identical SCC group
    order. A changed marker, slot, foreign/undeclared/not-yet-proved
    assumption, ordinary acyclic key or recorded identity is refused at the
    first difference. The unrelated clause settles unchanged.
11. A stable proper subset is `unsupported`. In a terminal cyclic round, a
    valid refutation wins and the lowest refuted slot's exact counterexample
    is retained; absent refutation, the first typed unsupported/incomplete
    result by slot supplies the outcome. An acyclic singleton proceeds only
    when proved; typed unsupported/incomplete and cancellation are preserved,
    and other non-proved labels settle inconclusive at that slot. Terminal
    outcomes stop later groups. Malformed evidence and `planner.max_steps`
    exhaustion retain their specified precedence.

The unrelated clause settles unchanged in every run.
