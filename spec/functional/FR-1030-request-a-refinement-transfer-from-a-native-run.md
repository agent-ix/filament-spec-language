---
id: FR-1030
title: "Request a refinement transfer from a native run"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-029
    type: implements
  - target: ix://agent-ix/filament-specification/FR-380
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-820
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-1020
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-144
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-312
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-529
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-338
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-267
    type: depends_on
---
# FR-1030: Request a refinement transfer from a native run

## Description

FSL SHALL read a `native-run/1` request's `refinement_transfer` member,
which names a model refinement declaration, its abstract and concrete model
selections with their initial snapshots, and the infinite-trace clauses over
the abstract model to transfer. For each clause FSL SHALL settle one FSpec
FR-380 transfer item through FSpec FR-820's transfer request, deciding
FR-1020's step-for-step condition from the refinement's step rows, and SHALL
write the FSpec FR-820 planner results as the run outcome's
`refinement_transfer` member. The concrete subject is never explored for a
transfer; only the refinement premise explores it (FR-144).

## Inputs

The `refinement_transfer` member is a closed object, read with FR-100's
closed-envelope rules (unknown and duplicate members refuse):

```json
"refinement_transfer": {
  "refinement": "ThirdRefinesSpec",
  "abstract": {"model": "Spec", "initial": ["spec-0"]},
  "concrete": {"model": "Third", "initial": ["third-0"]},
  "clauses": ["PrevSafe", "SoonTwo"],
  "observations": {"spec-0": "spec-0.json", "third-0": "third-0.json"},
  "premises": {"refinement": {}, "claims": {"PrevSafe": {}}},
  "limits": {"max_steps": 100000},
  "observation_limits": {}
}
```

- `refinement` — required: the name of a refinement declaration of the
  program (FR-135).
- `abstract`, `concrete` — required: `model`, the alias of a `model`
  selection of the unit, which SHALL be the refinement's declared abstract
  and concrete subject; `initial`, a non-empty list of `observations` keys
  naming that model's initialization snapshots (`filament.state.snapshot/v1`,
  FR-106). Together they are FR-144's concrete subject and abstract initial
  snapshots.
- `clauses` — required, non-empty, no name twice: names of `temporal`
  declarations under the infinite-trace profile whose `over` parameter is
  typed in the abstract model. Each is one transfer item, in list order.
- `observations` — required: FR-312's map from key to snapshot file.
- `premises` — optional. `refinement` is an FSpec FR-492 premise result for
  the refinement item; `claims` maps a clause name of `clauses` to the
  premise result of its abstract claim. A premise present here is read and
  admitted under FSpec FR-820, never settled again; a premise absent here is
  settled by FSL in the same run: the refinement item by FR-144, and the
  abstract claim item over the abstract subject under the clause's fairness
  set, over its stutter closure when the clause is a liveness clause
  (FR-529's `stutter_closure`). In-process premises keep their own
  certification (FSpec FR-492).
- `limits` — optional: `max_steps`, FSpec FR-492's planner budget, setting
  `planner.max_steps`. Premise items settled in the run use their engines'
  published default limits.
- `observation_limits` — optional: FR-106's `ObservationLimits` overrides.

The request's `models`, `libraries` and `program` are FR-100's.
`refinement_transfer` is a selection member: a request carries exactly one
of `call`, `clause` (FR-312), `items` (FR-651), `synthesis` (FR-1010),
`export` (FR-1015), `export_evidence` (FR-1022), `tl_lowering` (FR-931),
`model_based_test`, `verification_plan` (FR-1038), a selected
`package` and `refinement_transfer`.

## Outputs

The `native-refinement-transfer-result/1` document (ADR-037): `format` and the
one member `refinement_transfer`, declared once as
`fsl_command::command::RefinementTransferDocument`. A refused request writes
the `native-run-result/2` command error (FR-267) instead. The strict reader
`fsl_command::command::read_refinement_transfer_result` returns either form,
the record or the command error.

The `refinement_transfer` member:

```json
"refinement_transfer": {
  "refinement": {"name": "ThirdRefinesSpec", "node": "<NodeId>",
                 "step_for_step": {"holds": true}},
  "transfers": [
    {"clause": "PrevSafe", "result": {"format": "filament.planner-result/v1"}}
  ]
}
```

- `refinement.step_for_step` — FSpec FR-820's `step_for_step` fact,
  decided once from the refinement node's step rows (FR-1020), declared once
  as `fsl_replay::planner::StepForStep`; each transfer's `result` carries it
  again in its `transfer` record.
- `transfers` — one entry per clause, in `clauses` order; `result` is the
  item's FSpec FR-820 planner result, with its `transfer` record, every
  value in FR-650's run value form.
- The exit code is FR-285's: `0` when every transfer is `proved`, `22` when
  any is `inconclusive` or `incomplete`. A transfer is never `refuted`, so
  this member never exits `10`. One function decides it from the settled
  values, never from the written document.

## Behavior

- FSL SHALL compile the program through the spine (FR-100) before reading
  the member's names, and SHALL resolve `refinement`, both `model` aliases
  and every clause in the compiled package.
- For each clause FSL SHALL build one FSpec FR-820 request: `item.node` the
  refinement node, `item.clause` the clause node, `item.subject` the
  concrete model and its `initial` snapshots, slot 0 the refinement premise
  and slot 1 the abstract-claim premise, and SHALL settle it through
  `planner::settle` (FR-529). The refinement premise is settled at most
  once and shared by every clause of the request.
- FSL SHALL settle each item by FSpec FR-820's rule order, so a clause in
  FSpec FR-380's stutter-invariant fragment transfers through any proved
  refinement, and a clause using previous (`once[1,1]`) or an interval
  operator transfers exactly when FR-1020 finds the refinement
  step-for-step.
- A refinement that is not step-for-step is not a refusal: each
  position-counting clause settles `inconclusive`, `unsettled`,
  `transfer-not-preserving{reason: fragment}` naming its first such
  operator, and each fragment clause settles as any other transfer.
- Settling one transfer SHALL leave every other transfer of the request
  unchanged.
- Transfer settlement SHALL derive its step, fragment, fairness and liveness
  facts from the checked package. An in-process premise SHALL retain the
  checked obligation and subject its settlement decided, including the
  abstract premise's actual stutter-closure selection. Caller-written facts,
  slot verdicts and certification labels SHALL confer no settlement authority.
  FSL SHALL retain the actual source graph or opaque package admission,
  initial documents, exact ordered universe selector references and admitted
  population universes. A native proved record at any certification SHALL
  require that original custody. FSL SHALL derive the transfer's output
  subject from the retained original selection of its concrete premise. When FSL reads
  supplied premise bytes, FSL SHALL cap certification irreversibly through
  terminal-record projections. Only strict complete request/result pair
  admission, including equal request index and kind, SHALL create the opaque
  supplied origin; its actual key and record SHALL remain immutable.
  Supplied premise bytes retain AC-3's trust contract.
- An abstract premise whose proof FR-127 cannot settle `proved` is a typed
  unproved slot 1, never `proved`. A past or interval (TP-3) clause over an
  ordinary model subject, `on origin` or `on each (q: T)` with or without a
  `when` condition, settles its premise `proved`, `Certified` only when the
  core checker accepts its FR-338 certificate (a clause the engine decides
  `Holds` is not `proved` by that alone), and
  `inconclusive`, `CertificateRejected` when it rejects it. A check that stops
  on a limit or a cancel settles `incomplete`, and a `CertificateRejected` or an `incomplete` premise makes the
  transfer `inconclusive`, `premise-unproved` naming slot 1 with that result.
  `on each` here is the temporal clause's activation (FR-126, FR-337), not the
  `activation on each` of a protocol (FR-209).
- A TP-3 clause over a protocol subject is a claim FR-338 certifies, through the
  protocol subject's own item path ("TP-3 clause over a protocol subject").
  A transfer through a protocol subject is not claimed by this requirement and
  remains open under QSL-2751. A request whose `refinement` declares a protocol
  abstract subject (`abstract <A>::<protocol>`, FR-135) is refused at stage
  `select`, `invalid_runtime_input`/`invalid-value` at
  `/refinement_transfer/abstract/model`, by FR-1031's row for a `model` that is
  not the refinement's declared abstract subject: a model alias alone is not
  that subject, so the premise is never settled as an ordinary model subject
  (FR-1031-AC-5). Three owning rules decide that: `abstract` and
  `concrete` select `{model, initial}` and no protocol (above); a protocol
  refinement's step-for-step meaning and certification are FR-144,
  FR-148-AC-2 (an abstract-protocol refinement proves `Uncertified`) and FR-149;
  and FR-1031 keeps `package` and `refinement_transfer` exclusive.
- A liveness clause's abstract premise is settled over the abstract stutter
  closure (FR-529's `stutter_closure`). A violating loop that is the closure's
  own self-loop at a nonterminal abstract state is a closure-only lasso. It is
  written and replayed by FR-128's closure-stutter rule, and slot 1 settles
  `refuted` through that replay only; it is never `unsupported`
  (`ClosureStutterLoop`). The transfer then settles `inconclusive`,
  `premise-unproved` naming slot 1 with `result` `refuted`, since a transfer
  is never `refuted`, and the exit code is `22`. The abstract claim's
  selected `stutter_closure`, which FSL reads from the admitted item's
  obligation identity and not from the slot key FSpec FR-820 matches without
  it, is the authority for that replay. A fair clause such as `EventuallyTwo`
  still proves, and a terminal-stutter refutation such as `PrevStutter`'s
  still replays unchanged. No empty certificate or engine verdict settles a
  premise `proved`.

- A `native-run/1` request MAY carry `require_certified`, a JSON boolean beside
  `refinement_transfer`, absent meaning `false`, which settles the premises
  and the transfer result under [FR-1052](FR-1052-settle-a-proof-that-is-not-certified-inconclusive-when-the-request-requires-certified-proofs.md).

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-1030-AC-1 | A `refinement_transfer` request over the step-for-step `ThirdRefinesSpec` for `PrevSafe` (`always (holds(c.value = 1) implies once[1,1] holds(c.value = 0))`) and `SoonTwo` (`always (holds(c.value = 1) implies eventually[0,2] holds(c.value = 2))`), with no `premises`, settles the refinement and both abstract claims in the run and writes `step_for_step.holds` `true` and two transfers, each `proved`, `decisive-witness`, with both premise identities in its `transfer` record; exit `0`. | Test (TC-2920) |
| FR-1030-AC-2 | The same clauses through `CasRefinesCounter` write `step_for_step.holds` `false` with `row` naming `Impl::Counter::beginA`, `stutter`, and each transfer `inconclusive`, `unsettled`, `transfer-not-preserving{reason: fragment}` naming `once[1,1]` and `eventually[0,2]`; `always holds(c.value <= 2)` in the same request transfers `proved`; exit `22`. | Test (TC-2920) |
| FR-1030-AC-3 | With `premises.refinement` and `premises.claims.PrevSafe` supplied as complete proved FSpec FR-492 premise results marked `certified`, FSL settles neither premise again and the transfer is `proved`, `uncertified`; with the supplied claim premise `refuted`, the transfer settles `inconclusive`, `premise-unproved` naming slot 1 and `refuted`. The strict first-party pair admission requires result `request_index` and `kind` to match the parsed request before capping or extracting a record. Either single mismatch refuses at stage `admit`, writing no transfer. Only that complete admission may create the opaque supplied-premise origin, bound to its actual immutable parsed key and record; it accepts no unchecked record, context, key or origin flag. | Test (TC-2920) |
| FR-1030-AC-4 | FSpec FR-380-AC-8's liveness clause, with no `premises`, is settled over the abstract stutter closure and transfers through `CasRefinesCounter` `proved`. | Test (TC-2920) |
| FR-1030-AC-5 | A transfer premise reads its model with the same semantics as any model-subject claim, so the terminal state repeats under stutter extension: the clause `PrevStutter`, `always (holds(c.value = 2) implies once[1,1] holds(c.value = 1))`, is not proved at the repeated terminal state 2 (the state one step back is 2), and its transfer through the step-for-step `ThirdRefinesSpec` settles `inconclusive`, `premise-unproved` naming slot 1 with `result` `refuted`, the slot's own record showing `refuted`; exit `22`. | Test (TC-2920) |
| FR-1030-AC-6 | Through `CasRefinesCounter`, the liveness clause `StuckTwo` (`always eventually holds(c.value = 2)`, no fairness) has an abstract premise violated by the closure stutter at value 0 and at value 1, so EN-1 writes one closure-only lasso, whose stem is whichever EN-1's discovery order yields. The run writes slot 1 `refuted`, which settles only when the production replay gate reproduced the lasso. The transfer outcome carries no lasso; the lossless equality of a written and read closure lasso and its post-read replay over the source and package routes are asserted by the FR-128-AC-14 and FR-128-AC-15 tests over the same closure-stutter mechanism. The transfer is `inconclusive`, `premise-unproved` naming slot 1 with `result` `refuted`, exit `22`, and never `unsupported`. | Test (TC-2920) |
| FR-1030-AC-7 | The proposed clause `PendingTwo`, declared in `TRANSFER_DECLARATIONS` with `temporal PendingTwo using inf over (c: Spec::Counter) clock "model-steps" on origin { always (holds(c.value = 1) implies eventually holds(c.value = 2)) }` (the template of `StuckTwo`, no fairness), has the closure stutter at value 1 as its only violating loop, since the stutter at value 0 and the terminal stutter at value 2 satisfy it. Through `CasRefinesCounter` slot 1 is `refuted` through the replay gate over a closure-only lasso with a one-step real prefix (the written and read lasso of that shape is asserted by the FR-128-AC-14 test), and the transfer is `inconclusive`, `premise-unproved` naming slot 1, `result` `refuted`, exit `22`. | Test (TC-2920) |
| FR-1030-AC-8 | `PrevSafeEach`, declared in `TRANSFER_DECLARATIONS` with `temporal PrevSafeEach using inf over (c: Spec::Counter) clock "model-steps" on each (q: Spec::Counter) { holds(c.value = 1) implies once[1,1] holds(c.value = 0) }`, `SoonTwoEach`, the same with the body `holds(c.value = 1) implies eventually[0,2] holds(c.value = 2)`, and `PrevSafeWhen`, `PrevSafeEach` with `when (c.value >= 1)` after the parameter, whose activation at position 1 reads position 0 as its previous position, transferred through the step-for-step `ThirdRefinesSpec` with no `premises`, settle slot 1 `proved`, `Certified` by the core checker's acceptance of the `ClosureCertificate` (FR-338-AC-30), and each transfer `proved`, `decisive-witness`, with both premise identities; exit `0`. None settles `failed` or `premise-unproved`. | Test (TC-2920) |
| FR-1030-AC-9 | `PrevJumpEach`, the template of `PrevSafeEach` with the body `holds(c.value = 2) implies once[1,1] holds(c.value = 0)`, is violated at position 2, whose previous position holds 1, so slot 1 settles `refuted` through its replay, and `PrevStutterEach`, with the body `holds(c.value = 2) implies once[1,1] holds(c.value = 1)`, is violated at the repeated terminal state as AC-5 reads it, and `OlderDebtEach`, with the body `holds(c.value <= 1) implies eventually[0,1] holds(c.value = 2)`, is violated by the position-0 activation, whose earlier deadline passes at position 1 although the position-1 activation is satisfied at position 2. Through `ThirdRefinesSpec` each transfer settles `inconclusive`, `premise-unproved` naming slot 1 with `result` `refuted`; exit `22`; none is `proved`. | Test (TC-2920) |
| FR-1030-AC-10 | The broken mapping: `PrevSafeEach` through `ThirdRefinesSpec` with `abstract.initial` naming a snapshot whose `value` is 1 settles the refinement premise `refuted` with `InitialNotAbstract` (FR-144-AC-5), not `transfer-not-preserving`, which is the outcome of a refinement that is not step-for-step (AC-2), so the transfer settles `inconclusive`, `premise-unproved` naming slot 0 with `result` `refuted`, `step_for_step.holds` `true`; exit `22`. | Test (TC-2920) |
| FR-1030-AC-11 | The checked package S4 emits for the unit carries `PrevSafeEach`'s `temporal_clause` node with its `on each` activation (FR-337). Its abstract claim item, settled from that package and not from source, has the value, `Certified` certification and accepted `ClosureCertificate` that AC-8 reads from source. The checked-record `settle_transfer` entry, given that original package-read claim, the source-checked refinement and its original `Certified` terminal record, and the sealed admission of that same source emission, writes the same `proved`, `Certified` transfer using the original nonempty universe selectors; its provenance is mixed (a refinement premise settled from package bytes is QSL-2767). An unrelated admission or independently checked same-name graph cannot bind those records. A clause root the recompiled package does not hold settles `failed` (FR-126). FR-1031's exclusivity of `package` and `refinement_transfer` is unchanged. | Test (TC-2920) |
| FR-1030-AC-12 | AC-1's request (two transfers, `step_for_step` `{"holds": true}`, exit `0`) and AC-2's request (`step_for_step` `{"holds": false, "row": {"operation": "Impl::Counter::beginA", "arm": "stutter"}}`, exit `22`), each written as a result and strictly read by `read_refinement_transfer_result`, return the record form with label `native-refinement-transfer-result/1`, a value equal to the one written and the same canonical bytes when written again. The reader returns the command-error form for a request that refuses at stage `select`, refuses a `native-run-result/2` clause-run document, and `read_native_run_result` refuses the label as an unsupported format naming `native-refinement-transfer-result/1`. It refuses a record member given as a JSON array (`refinement` as `[name, node, step_for_step]`), an unknown member and a transfer whose `result` has a `format` other than `filament.planner-result/v1` (`filament.planner-result/v2`), naming `refinement_transfer.transfers[0].result`. | Test (TC-2920) |
| FR-1030-AC-13 | Transfer fact fields and the constructor accepting settled facts are crate-private. The checked-record entry derives transfer facts from the checked package, refinement and clause, and reads the two terminal records. A clause with unimplied fairness settles `inconclusive`, `transfer-not-preserving{reason: fairness}` despite proved premises. Native proved records at every certification require original custody: context-free `Trusted` and `Uncertified` replacements are refused under `AdmitAny`, as are records for another obligation, package owner, initial subject or population universe, carrying substituted slot qualifiers or extent, or whose unproved decision was promoted to proved or whose certification was raised after settlement or byte-read capping. AC-3's strictly admitted opaque supplied pairs remain accepted and capped. The original ordered universe selector references are retained and funded from source/package subject admission through native settlement. Duplicate selectors, equal-population substitutions and extra incomplete snapshots cannot replace or extend that selection, even when population binding yields the same key sets. Genuine refinement and abstract-clause records still transfer with their actual stutter-closure selection and nonempty universe selectors. The output concrete subject is derived from the retained original selection; callers cannot substitute it. | Test |

## Rationale

The `PrevSafe` fixture clause is a bounded-past premise that holds under
terminal stutter. Its earlier form, `PrevStutter`, was ruled not to hold
(architecture ruling of 2026-11-20 on QSL-2247): a transfer premise has no
special case for a step-for-step refinement, and at the repeated terminal
state the state one step back is the terminal state itself. FR-1030-AC-5 pins
that reading.

## Dependencies

- FSpec FR-380 (the transfer rule) and FSpec FR-820 (its request, settlement
  and record); FR-1020 (the step-for-step decision); FR-144 (the refinement
  premise); FR-100 and FR-312 (the request envelope and observations);
  FR-529 (`planner::settle` and the planner-only causes).
