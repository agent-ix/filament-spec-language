---
id: TC-1160
title: "A temporal clause run travels the clause-run request and result wires"
type: TC
relationships:
  - target: ix://agent-ix/filament-spec-language/FR-312
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-266
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-327
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-330
    type: verifies
  - target: ix://agent-ix/filament-spec-language/FR-285
    type: verifies
---
# TC-1160: A temporal clause run travels the clause-run request and result wires

## Description

Verify that a temporal clause is selected by the FR-312 request wire, that
every FR-330 temporal disposition is written and read as
`native-run-result/2` under FR-267's temporal disposition wire with FR-266's
basis, and that a refused `holds` condition settles as a refusal at its
position.

Scope: FR-312-AC-7, FR-312-AC-8, FR-312-AC-18, FR-267-AC-13, FR-267-AC-14, FR-267-AC-15, FR-267-AC-16, FR-267-AC-18, FR-267-AC-24, FR-266-AC-4,
FR-327-AC-6, FR-330-AC-7, FR-330-AC-21, FR-267-AC-30, FR-267-AC-31 and FR-267-AC-32.

## Test Procedure

Use TC-840's `Counter` unit (clauses `Bounded` and `Reaches`), TC-848's
clause `Fair`, TC-847's undefined and `GuardUndefined` clauses, FR-328-AC-1's
`always holds(c.value <= 1)` and snapshots with `c.value` 0, 1, 2.

1. Through `run`, send FR-312-AC-7's temporal request over the lasso with
   loop `s0`, `s1`, then over loop `s0`, `s1`, `s2`; build the same
   `ClauseRunRequest` in process and compare. Send each malformed request
   of FR-312-AC-7, and send a request whose `trace` is `{"timestamped": {}}`
   (FR-312-AC-8).
2. Write FR-330-AC-2's lasso violation report; check its bytes against
   FR-267-AC-13 and their RFC 8785 re-encoding; wrap its `counterexample`
   in an FR-070 envelope naming `Reaches` and replay it through FR-331.
   Write FR-330-AC-1's `Bounded` violation and read its `interval`.
3. Write and read back each report FR-267-AC-14 and FR-267-AC-15 list
   (the insufficient-data, window-limit and `absent-key` reports are
   constructed, not run),
   checking each `basis` against FR-266-AC-4; apply each edit those ACs
   list to the documents and read them.
4. Evaluate FR-327-AC-6's clause with a stub `holds` atom over the finite
   trace, the infinite-trace prefix and the lasso.
5. Compile FR-330-AC-7's `InUnitAny` unit with `check_mode` `kernel` and run
   the checked package's clause over `c.value` 0, 0 and then 0, 2. Run its
   `holds(InUnit(c.value))` unit from source over `c.value` 0, 2.
6. Apply each edit FR-267-AC-16 lists and read the documents.
7. Write and read back each finite-window report FR-267-AC-18 lists
   (constructed reports, not runs), check the `indeterminate` report's exit,
   and apply each edit that AC lists.
8. Write and read back FR-267-AC-24's `window-limit-reached` and
   `progress-limit-reached` rows, then read each with `value` a JSON number
   and with `value` `"02"`.

9. Write TC-840 step 7's model reports from both routes, read each through
   the native strict reader and compare the typed payloads and RFC 8785
   re-encoded bytes. Include the later failing activation and initially
   terminal case. Write TC-840 step 8's model undefined reports, read and
   re-encode each one's finite prefix and state-key envelope
   (FR-330-AC-21), and read each with its `counterexample` removed and
   `null`. Keep step 2 and
   FR-330-AC-18's sample witness as observed-arm controls.
10. Independently apply each malformed edit of FR-267-AC-31 to step 9's
    model documents and the observed control; strictly read every edited
    document. Test document and sample steps in both prefix and loop, mixed
    step members, null and mistyped initial indexes and bindings, malformed
    state keys and transition members, misplaced undefined identity members,
    changed `trace_position`, and omission of a violated or undefined row's witness.
    Keep well-shaped but semantically foreign keys and bindings for TC-523's
    replay checks rather than treating structural read as subject validation.
11. Retain the actual producer's model references in step 9's reports. Assert
    the explicit native shape at `over_binding`, transition receivers and
    reference arguments, including references inside existing recursive
    typed-value containers: exactly `type`, `universe`, `object_type` and
    `identity`, with `type` `reference`, the actual universe `NodeId`, native
    `EffectiveId` object type and identity UTF-8 text. Use the admitted
    `test/counters` model from `fsl-eval/tests/it/model_simulation.rs` for this
    reference control. Its Counter object `a` has `object_type` exactly
    `{"owner_effective_type":null,"original":{"package":"test/counters","node":"ix://test/counters/Counter"}}`
    and `identity` exactly `"a"`. Read and re-encode the produced documents.
    Independently apply the missing/extra member, wrong-kind universe,
    backend-node object type, malformed effective identity, non-text identity
    and FR-650 wrapper mutations of FR-267-AC-32 at each reference position.
    Preserve all other model-arm members in each mutation. Use independent
    literal expectations for these fields, never a call to the producer as
    the expected-value oracle.

Tag the tests `#[trace("TC-1160", "<criterion>")]` with the criterion each
step asserts.

## Expected Results

- Step 1: exit 10 then exit 0, result document byte-identical to the in-process
  report's document; each malformed request refuses `invalid-request` at
  stage `request`, exit 20, no result document, naming `trace` or the member; the
  empty `finite` array reports stage `evaluate`, `refusal`; the
  `timestamped` trace refuses `invalid-request` at stage `request`, exit 20,
  naming `trace`, with no result document.
- Step 2: the document of FR-267-AC-13, whose counterexample
  `trace_position` is the JSON integer `0`; the replay settles
  `reproduced-with-evaluated-witness`; `interval` is
  `{"lower": "0", "upper": "1"}`.
- Step 3: each report reads back to an equal typed verdict or trace
  refusal (an `incomplete` report to its row only) with its table
  row's members, `outcome` and `basis`; the empty-loop and empty `Finite`
  reports are FR-645 refusal records (`empty-lasso-loop`,
  `empty-finite-trace`) with no `temporal` member, each reading back to an
  equal refusal; no temporal-row document has a `refusal` member; each
  edited document refuses with a located diagnostic naming the member.
- Step 4: the refused condition at position 1 with
  `integer_out_of_domain`/`outside-domain`; `Completed(false)` at position 0
  when position 0 is false; the refused condition carrying
  `CheckedInvariant`, not a `TemporalRefusal::Fault`.
- Step 5: over 0, 0, success, exit 0, `truth` true. Over 0, 2, stage
  `evaluate`, `refusal`, exit 20, position 1, `outcome` `refused` with
  `integer_out_of_domain`/`outside-domain`, `expected` `Int[0, 1]` and the
  locus of `x` in `InUnit(x)`; no `truth`, no `internal_fault`. The source
  run: stage `compile`, `undefined_expression`/`unproved-range` at the
  argument `c.value` of `InUnit(c.value)`, exit 20.
- Step 6: each edited document refuses with a located diagnostic naming
  the member.
- Step 7: each report reads back to its row with the label `pending` or
  `indeterminate` and the reason intact; the `indeterminate` report exits
  11; each edited document refuses naming the member.
- Step 8: both rows read back equal with `value` `"2"` and `"4"`; each
  edited row refuses naming `disposition.temporal.value`.
- Step 9: equal typed model payloads and canonical bytes retain the actual
  initial index, binding, fairness, taken transitions, post-state keys,
  prefix/loop boundary, interval and report position. No-witness model
  undefined retains its reason and position; a carried witness retains the
  actual finite prefix and state-key envelope. The observed controls retain
  their existing closed observed shapes.
- Step 10: every malformed document refuses with a located diagnostic naming
  the offending member. Removing a violated row's counterexample refuses;
  accepting the existing model undefined omission does not make that witness
  optional. Semantic replay controls remain separately asserted by TC-523.
- Step 11: the actual native reference form strictly reads and round-trips
  equal typed payloads and canonical bytes; each malformed reference refuses
  at its offending member. These are native reader assertions. The current
  native reference is not a backend `TypedValue.reference` conformance
  fixture and SHALL NOT be submitted to the backend schema and reported as
  passing it. QSL-2726's remaining package-bound canonical reference conversion
  and replay restoration cover projection, outcome counterexamples and
  task-product wires separately. Step 9's model invariants and TC-523's
  semantic replay authentication remain required.
