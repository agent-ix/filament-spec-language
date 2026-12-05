---
id: FR-128
title: "Replay a model counterexample through ModelSystem"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-015
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-014
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-070
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-071
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-120
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-338
    type: references
  - target: ix://agent-ix/filament-spec-language/FR-124
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-125
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-158
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-249
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-237
    type: references
  - target: ix://agent-ix/filament-specification/FR-364
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-181
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-362
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-368
    type: depends_on
---
# FR-128: Replay a model counterexample through ModelSystem

## Description

FSL SHALL replay a model counterexample (FR-126) through the layer-6 replay
facade (FR-098) at ADR-011 E9: `fsl_replay::replay_model_trace` takes
FR-098's request with the subject's inputs and a
`WitnessEnvelope<TemporalCounterexample>` whose source is
`ReplaySource::ModelTrace`. It recompiles the package, re-admits the subject,
re-executes each step through FR-120's `ModelSystem` with FR-101 `replay`,
checks the lasso against the fairness set, and evaluates the formula over
the replayed trace by FR-125, or for a deadlock counterexample checks the
final state (ADR-018 CX-3, DL-5). It settles an FR-072 replay result.
Replay needs no model checker and no solver. A sampled-witness counterexample
over a package that S4 does not emit (FR-185) takes the checked subject
instead of a package: FR-193's `replay_sampled_witness` applies these same
re-execution, fairness and evaluation steps to that subject, recompiles
nothing.

Replay SHALL derive the clause's atom and activation readings from its own
admitted checked package, or its retained checked source declaration on the
source-backed route. A producer's letters or opened system SHALL NOT supply
the replay's judgement (FR-1051, "No producer objects").

For a model-derived temporal counterexample, FSL SHALL replay against the
selected model subject through a typed `ModelSubject` target. The target is
resolved with FR-098's request and the `ModelTraceSubject` inputs; the
`WitnessEnvelope<TemporalCounterexample>` retains the actual model-derived
item's FR-070 `ObligationIdentity` and occurrence key, including its model
identity. This route SHALL NOT require an invocation or
represent the model item as a function or state clause. It returns the same
FR-072 `ModelTrace` result arm as other FR-128 replays and does not add a
result variant or an FSpec FR-323 wire target. FSL constructs and dispatches
this route through its typed internal request API; it does not decode or
round-trip a serialized FR-323 request. The external request decoder's
existing target requirements remain unchanged.

For FR-621's automatic replay inside source analysis, an untimed EN-1
counterexample whose declaration is available in the complete retained
emission graph MAY instead take the already checked source subject. The
entry SHALL validate the exact temporal declaration and claim occurrence
against that retained identity, reconstruct the same bounded witness
envelope, and re-admit a fresh model system from the same immutable checked
source and subject inputs. It SHALL apply the ordinary identity, fairness,
step re-execution and formula checks with the same evaluation limits and
selected stutter-closure policy. This reading is available only when the
emitter retained its full graph because another configured temporal
selection is absent; it SHALL supply no fictitious package request or bytes.
Ordinary external replay and actual byte-package admission remain strict.

For a timed task automaton (FR-249), the same `ReplaySource::ModelTrace`
entry SHALL rebuild the FSL task-derived timed subject, then replay source
operations and FSpec FR-364's derived scheduler steps through the timed
replay contract (FR-237). It SHALL keep FR-072's existing ModelTrace result
arm and value; it defines no new replay-result sum arm or task trace wire.
FSL owns product construction and replay execution, while FSpec FR-364 owns
the derived-step wire identities and continuation witnesses.

## Use case

A verification operator receives a `refuted` liveness claim with a lasso.
They, or an auditor with only the source and the documents, replay it: the
replay rebuilds the model from source, re-runs each step, confirms the loop
closes and is fair, and evaluates the claim false on it. A lasso edited by
hand, or produced by an engine that disagrees with the evaluator, does not
count as a refutation.

## Semantic authority and boundary

FSpec FR-364 owns the counterexample wire and the replay rules for a model
counterexample, and FSpec owns the request's subject members (ADR-018 QS-8,
QS-9, QS-12; References). This requirement specifies FSL's replay entry,
its obligations, its refusal order and its results; it defines no wire
member of its own.

## Inputs

- FR-098's request: package reference, byte provision and limits. The byte
  provision holds the subject's initial-state snapshots by
  document identity; the request names the subject's universes.
- A `WitnessEnvelope<TemporalCounterexample>` (FR-070). Its payload is
  FSpec FR-364's counterexample, read by FR-364's member names: `trace`
  (`"model"` here; this entry refuses the `"observed"` arm), `kind`
  (formula, deadlock or the undefined-evaluation envelope), `initial_state`,
  `prefix`, `loop` (whose steps are transition identities with post-state
  keys, FR-364's `terminal-stutter` step, or, for an item that selects
  `stutter_closure`, FR-364's `closure-stutter` step), `over_binding`,
  `fairness`, `interval` and `trace_position` (ADR-018 CX-2). The envelope
  names an authored clause or model-derived claim by its actual node and
  occurrence key (FR-070). For a model-subject target, these identify the
  selected model claim; they are not a synthetic `state_clause` target.
  The envelope's remaining identity members, and the request's, are fixed
  for an authored clause as follows (EN-1, FR-281): `replay_target` is the
  `state_clause` member naming the clause by its declared name, as one
  identifier segment; `obligation_identity` is the clause node's with no
  model identity and ordinal 0; `occurrence_key` is the clause node and its
  `claim` occurrence; `backend` is EN-1's identity; and `source` is the
  witness transcript `<<<assertion|model_check|clause|>>>`, which carries no
  values because the payload is the lasso. The replay reads none of these
  but the clause node, the occurrence key and the fairness set; the selected
  `stutter_closure` comes from the admitted item, as the next input says, and
  not from the envelope.
- The item's selected `stutter_closure` (FSpec FR-368), read from the admitted
  item's obligation identity. It is a Rust replay input threaded through the
  existing `ModelTraceSubject`, and through every other existing entry that
  replays a model trace; it is not a request, envelope or payload member, so
  FSpec FR-364's wire and the pins are unchanged.
- `TemporalCounterexample` implements `FamilyPayload` (FR-070-AC-5).
- For a task-derived `model` trace, the recompiled task-set inputs and release
  declarations; the derived-step identity shape remains FSpec FR-364's.

- The original caller's borrowed `Cancel`. It is an in-process resource input,
  not a member of the request wire, checked subject or witness. Automatic
  readmission SHALL forward the analysis invocation's same handle through
  source and package replay factories; standalone callers supply their own.

## Outputs

- An FR-072 replay result on the `ModelTrace` arm, holding the evaluated
  value and the `trace_position`, or a typed `ReplayRefusal` with no
  partial result. Where this requirement settles a replay `inconclusive`,
  `ReplayParity`, the FR-072 result carries its `Verdicts` or `NoValue`
  cause and the item settles cause `ReplayParity`, written
  `replay-parity` (FR-127, FSpec FR-364). The arm's value is `ModelTraceValue::{Truth(bool),
  Undefined(UndefinedEvaluation)}`: `Truth` for a `Formula` or `Deadlock`
  counterexample, `Undefined` for an `UndefinedEvaluation` one. FR-072's
  no-value rule reads this arm so: an undefined letter reproduced at
  `where` with the payload's cause is a completed `Undefined` value; an
  evaluation that completes no value (refused, incomplete, or undefined at
  a position of a `Formula` counterexample) is FR-072's no-value case and
  settles `inconclusive`, `NoValue`.
- A model-derived temporal counterexample uses the same `ModelTrace` result
  arm and the evaluated result of replaying the actual model-subject item;
  it SHALL NOT require or fabricate a function invocation, function target or
  state-clause target.

## Behavior

- Before admission, throughout replayed-position and endpoint traversal, and
  before returning a reproduced result, replay SHALL poll that original
  cancellation handle. An already observed denial SHALL preserve its first
  cause without another poll. Requested and deadline cancellation SHALL return
  the existing typed `ReplayRefusal::Cancelled` with that cause and no partial
  result. The cause returned SHALL be the original handle's first observed
  cause, never one of a handle replay created. Replay SHALL NOT convert
  cancellation to `NoValue`, `ReplayParity`, a graph fault or a reproduced
  witness. Existing semantic refusal order otherwise remains unchanged.

- The executor SHALL recompile and check the package by FR-098's rules, in
  FR-098's order.
- The executor SHALL resolve the clause by its `clause_node` and
  `occurrence_key`.
- When the typed target is `ModelSubject`, the executor SHALL use the
  supplied model-subject inputs and the envelope's actual claim identity;
  it SHALL NOT resolve a state-clause declaration or require a function
  invocation for that model-derived claim.
- The executor SHALL read the fairness set from the recompiled clause.
- A payload whose `trace` is `"observed"` SHALL refuse
  `invalid_runtime_input`/`invalid-value` before recompiling. Its replay,
  which FSpec FR-364-AC-9 settles, is the observed-trace replay entry of
  the infinite-trace profile requirements (References: Linear QSL-384).
- The executor SHALL build the subject's `ModelSystem` by FR-120 from the
  byte provision and the request's universes, and refuse with FR-106's
  record when admission fails. An `initial_state` outside the subject's
  initial states SHALL refuse `invalid_runtime_input`/`invalid-value`.
- A payload whose `over_binding` is no instance of the clause (FR-125
  Instancing), a universe key no initial state admits included, SHALL refuse
  `invalid_runtime_input`/`invalid-value` before any step is re-executed.
- When the request selects a task-derived timed subject from a recompiled
  package with FR-249 task releases, the executor SHALL rebuild that product
  and use FR-237 for timed source and derived-step replay while preserving the
  existing `model` selector and FR-072 ModelTrace result arm, and SHALL NOT
  create a parallel result type or task-trace wire.
- The executor SHALL re-execute the prefix, then the loop,
  from the indexed initial state with FR-101 `replay`:
  - if a step's transition is not enabled at its pre-state, then the
    executor SHALL refuse `invalid_runtime_input`/`invalid-value`, naming
    the step;
  - the executor SHALL take as a step's post-state the successor of its
    transition identity whose `filament.simulation.state-key/v1` state key equals
    the step's recorded state key, since one transition identity can have
    several post-states (FR-120, FR-101-AC-5);
  - if the loop does not end at its entry state, then the executor SHALL
    refuse `invalid_runtime_input`/`invalid-value`;
  - if the loop is the `terminal-stutter` step and its state is not
    terminal (FR-124), then the executor SHALL refuse
    `invalid_runtime_input`/`invalid-value`, naming the `terminal-stutter`
    step.
- Where the item selects `stutter_closure`, the executor SHALL accept
  FSpec FR-364's `{"type":"closure-stutter"}` step ("Closure stutter") as the
  sole step of the `loop` of a `kind: Formula` lasso over an ordinary untimed
  model subject, and nowhere else. The selected flag is the only authority:
  - FSL owns the Rust representation (`ProductTransition::StutterClosure` in
    the engine, and the `Lasso` and `ModelStep` forms of the counterexample);
    the implementation selects the exact internal form, and no upstream API,
    pin, request member or envelope member changes.
  - Before any step is re-executed, steps in wire order (prefix, then loop) and
    the first failing step refused, the executor SHALL run FSpec FR-364's
    checks in its order and refuse `invalid_runtime_input`/`invalid-value` at
    its pointers: alphabet and selected identity, then placement (prefix, or a
    loop of more than one step), then kind, each at the step's
    `/transition/type`; then a present `delay` member, zero included, at the
    step's own `/delay`. The ordinary wire-shape checks come first.
  - When re-execution ends at a terminal loop state, the executor SHALL refuse
    at `/loop/0/transition`.
  - When re-execution ends with a `post_state` key other than the entry
    state's, the executor SHALL refuse at `/loop/0/post_state`.
  - The executor SHALL allow an empty prefix, whose entry is the initial state.
  - The `terminal-stutter` step keeps every rule above and is unchanged,
    including for an item that selects `stutter_closure`; a closure step is
    never accepted at a terminal state, and an absent or empty loop is never
    read as either stutter.
  - The closure step is a synthetic step of the product, not an operation of
    the model. The routes that read a user trace as observed model steps SHALL
    keep refusing it, so the observed `ModelStepWire` does not gain the
    alternative.
  - The reference-literal source route, which bypasses `ModelTraceSubject`
    through `replay_checked_source_model_trace`, SHALL require the same
    selected identity, so that it cannot accept a closure step for an item
    that does not select the flag.
  - Both the source clause route and the package route of a bounded ordinary
    untimed model clause SHALL read the item's existing
    `temporal.stutter_closure` and replay a closure lasso with the semantics above.
    The package route SHALL do so through its existing
    `PackageClauseSubject` adapter, which stops refusing the flag for this
    subject and constructs its `ModelTraceSubject` with it, with no new
    package form, IR or compiler path (FR-128-AC-15). A refusal-only package
    route does not meet this requirement; if the existing representation
    cannot carry the flag without an upstream API or pin change, the
    implementer SHALL report that exact blocker and not invent a substitute.
  - The timed, task-derived, hybrid, protocol, invariant, state-graph,
    derived and refinement subjects SHALL NOT gain the alternative.
- For `kind: Formula` the executor SHALL check the lasso against the
  fairness set, reading enabledness from `ModelSystem` at every loop state,
  and refuse an unfair lasso with `ReplayRefusal::UnfairLasso{constraint}`,
  naming the first failing constraint (FR-131), whose catalog code is
  `invalid_runtime_input`/`invalid-value` (ADR-014 A-4). It SHALL then evaluate the formula over the replayed trace
  by FR-125 under the `over` binding.
  - For a closure-stutter loop the enabledness read is the actual enabledness
    of the model at its nonterminal state, and the step takes no transition and
    satisfies no constraint (FSpec FR-362). A weak or strong constraint, `each`
    or whole, enabled there is an unfair lasso naming the first failing
    constraint; the terminal-stutter rule that no transition is enabled SHALL
    NOT be applied to it. With no constraint enabled the loop is fair and the
    formula is evaluated over the trace that repeats the loop's state.
  - For a clause whose `on each` activation has a `when` condition, the
    executor SHALL read the condition through FR-125's letter seam at every
    activation position of the replayed trace (every position other than a
    terminal false-extension position, an infinite-trace stutter position
    included; FR-338 "Guarded `on each` activation"), and the evaluated
    value SHALL be `false` exactly when the formula is false from some
    activation position whose condition reads true. A position whose
    condition reads false contributes nothing, so a lasso on which the
    condition reads true at no position evaluates `true`. A condition
    undefined at a replayed position follows the undefined-letter rules
    below.
  - `false` SHALL settle `reproduced-with-evaluated-witness`; for a closure
    lasso this is the only route to an item `refuted`, never the engine's
    verdict.
  - When the first false activation is after the origin, the `trace_position`
    of the FR-072 replay result SHALL be that activation position, never the
    origin; the counterexample record keeps the lasso origin as its
    `trace_position`, and the two are not compared.
  - `true`, or no value, SHALL settle `inconclusive`, `ReplayParity` or
    `NoValue` (FR-072).
  - Named limit (FSpec FR-364): an engine lasso that mixes closure stutters
    with model steps is written without its closure stutters, with
    `trace_position` re-indexed past each dropped one that precedes it. Replay
    evaluates the lasso it is given, and a stutter-sensitive clause whose truth
    differs settles `inconclusive`, `ReplayParity`, never `refuted`.
- For `kind: UndefinedEvaluation{where, cause}` the executor SHALL
  evaluate the letters of the replayed positions in order by FR-125, and
  check no fairness (ADR-018 UE-3, UE-5). For the deadlock-freedom item a
  letter at a terminal state holds the `terminal when`
  predicate `P` declared for the state model (FR-124, FR-125), so an undefined `P` there reproduces as
  an undefined letter. At each replayed state the executor SHALL also
  recompute the contract conjunctions of the expansion, and an undefined
  one (an undefined precondition guard included, FR-120
  `ContractUndetermined` with an `Undefined` evaluation) reproduces as an
  undefined evaluation at that state (ADR-018 UE-6).
  - At one replayed position the executor SHALL read the expressions in
    the order the engine reads them (FR-126, ADR-018 UE-4): for a formula
    item, the letter (a guarded activation's `when` condition, then the
    clause's captures at an activation, FR-337 "Capture observation", then
    its atoms in clause-node order, UE-2), then, when the request's
    item is an authored clause with a state constraint at that locus, the state
    constraint, which the engine reads only where the letter is defined, then the
    contract conjunctions of the position's expansion in the order the
    expansion records them; for the deadlock-freedom item, the contract
    conjunctions, then `P` at a terminal state, since only the expansion
    shows that the state is terminal. The first expression in this order
    that evaluates undefined is the position's undefined evaluation, and
    the expressions after it are not read.
  - When the first position with an undefined evaluation is
    `where.position`, that evaluation is at the expression `where.locus`
    names (and, for a guard, the transition `where.transition` names),
    with an undefined cause equal to `cause`, the executor SHALL settle
    `reproduced-with-evaluated-witness`, with the `UndefinedEvaluation` as
    the arm's value: the reproduced undefined value is the reproduced
    witness, not FR-072's `NoValue` case.
  - A defined letter at `where.position`, an undefined letter before it, a
    `where.position` past the replayed positions, a first undefined
    evaluation at `where.position` at another expression than
    `where.locus`, or a different cause SHALL
    settle
    `inconclusive`, `ReplayParity`.
- When the payload's `kind` is `UndefinedEvaluation{where, cause}` and
  `where.locus` names a state constraint (in process
  `UndefinedLocus::Constraint`, by the constraint clause's declared name; on
  the wire FSpec FR-364's `where.locus`, naming that clause's
  `state`/`state_clause` node of clause `constraint` and its `claim`
  occurrence), the executor SHALL read the constraint from the locus and
  never from the request, so the replay request selects no reduction:
  - it SHALL resolve the locus in the recompiled package;
  - it SHALL re-execute the prefix and evaluate the constraint at every
    replayed state in order by FR-158's truth rule, and check no fairness
    and, for the deadlock-freedom item, no formula; for an authored clause it
    reads the clause's letter first at each position, so a position at which
    the letter is undefined is the position's undefined evaluation and the
    constraint is not read there;
  - when the first replayed state where the constraint is `Undefined` is the
    last one, at `where.position`, with an undefined cause equal to `cause`,
    and the constraint holds at every earlier replayed state, then the
    executor SHALL settle `reproduced-with-evaluated-witness` with the
    `UndefinedEvaluation` as the arm's value;
  - a constraint that is defined at the last state, `Undefined` at an earlier
    state, or false at an earlier state (a boundary state, which the engine
    never expands), or a different cause, SHALL settle `inconclusive`,
    `ReplayParity`.
  A protocol counterexample whose `where.locus` names a state constraint
  replays by this rule through `ProtocolSystem` (FR-217), the constraint
  read over each replayed state's model state as FR-158 "Protocol subjects"
  reads it (FR-227).
- For `kind: Deadlock` the executor SHALL enumerate the transition
  identities enabled at the last replayed state through `ModelSystem`, and
  evaluate the `terminal when` predicate declared for the state model
  there when it has one. No enabled identity and the predicate `false` or absent SHALL settle
  `reproduced-with-evaluated-witness`. The predicate undefined SHALL settle
  `reproduced-with-evaluated-witness` with value
  `Undefined(UndefinedEvaluation{where, cause})` at that state, so the item
  settles `refuted` with cause `UndefinedEvaluation` (ADR-018 UE-6, DL-5).
  An enabled identity, or the predicate `true`, SHALL settle
  `inconclusive`, `ReplayParity`.
- When the envelope's clause node is an `invariant` state clause (an
  invariant item, FR-625, FR-951), the executor SHALL replay its
  state-clause counterexample as a reachable-state safety violation. The
  envelope's identity members are those of an authored clause above:
  `replay_target` is the `state_clause` member naming the invariant,
  `occurrence_key` its `state_clause` node and `claim` occurrence, and
  `backend` EN-1's identity. The payload is FSpec FR-364's finite prefix
  for a reachable-state invariant, with an empty `loop`, `over_binding`
  `null` and `fairness` `[]` (FSpec FR-364-AC-2). The executor SHALL check no fairness, since a safety
  violation is a finite prefix. At every replayed state, in order, it SHALL
  evaluate the invariant's letter as FR-338 "Canonical translation state"
  defines it for an invariant root: the checked body for every object of
  the state whose most-specific type conforms to the context type, in
  ascending reference-key order, with FR-107's `evaluate_clause`.
  - For `kind: Formula`, when the letter is true at every replayed state
    before the last and false at the last one, the executor SHALL settle
    `reproduced-with-evaluated-witness` with value `Truth(false)` and
    `trace_position` the last state's position. A letter that is false at
    an earlier state, true at the last state, or with no value SHALL settle
    `inconclusive`, `ReplayParity` or `NoValue` (FR-072).
  - For `kind: UndefinedEvaluation{where, cause}`, `where.locus` names the
    invariant's `state_clause` node and `claim` occurrence. When the letter
    is true at every earlier replayed state and first undefined at
    `where.position`, the last state, with an undefined cause equal to
    `cause`, the executor SHALL settle `reproduced-with-evaluated-witness`
    with the `UndefinedEvaluation` as the arm's value. Any other first
    undefined position, locus or cause SHALL settle `inconclusive`,
    `ReplayParity`.
  - A non-empty `loop`, or a payload `kind` of `Deadlock`, over an
    invariant clause SHALL refuse `invalid_runtime_input`/`invalid-value`
    before any step is replayed.
- An internal fault SHALL refuse with an `InternalFault` and settle no
  result.
- The counterexample writer SHALL write a closure-only engine lasso as the
  sole-loop form with the entry state's key, with an empty prefix when the
  entry is the initial state; the existing limit that no terminal stutter has
  a last step to copy does not apply to it. The reader SHALL read it back for
  the model alphabet only, and the reader's closed-shape errors stay distinct
  from the ordered runtime refusals above.
- Replay SHALL read no path, environment variable, clock or search
  location, and SHALL give the same result for the same request and
  envelope.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-128-AC-1 | FR-126-AC-1's lasso under the weak constraint with no granularity replays to `reproduced-with-evaluated-witness` with `trace_position` 0. FR-126-AC-2's bounded prefix and FR-126-AC-3's stutter lasso each reproduce. Over the `Branch` subject (one object `x`, field `v: Int[0, 2]`, initial 0, and operation `step` with no precondition and postcondition `self.v != pre(self.v)`, so `step` from 0 has the two post-states 1 and 2 under one transition identity), for the clause `always holds(x.v != 2)`, a prefix whose one step records the state key of `v = 2` replays through that successor and reproduces with `trace_position` 1. | Test (TC-523) |
| FR-128-AC-2 | FR-126-AC-3's deadlock counterexample reproduces. The same payload, in an envelope carrying the `package_id` and the deadlock-freedom item's `clause_node` and `occurrence_key` of the `Counter` unit whose `When` member covers value 3, settles `inconclusive`, `ReplayParity`. The original payload truncated to end at value 2 settles `inconclusive`, `ReplayParity`, since `inc` is enabled there. | Test (TC-523) |
| FR-128-AC-3 | Refusals settle no result: AC-1's lasso with its last step removed (the loop does not close); the same lasso in an envelope for the clause with the weak `each` constraint, carrying that clause's identities and fairness set (unfair); a step `upd(a)` replaced by `attemptUpdate` with receiver `z`, outside the universe (not enabled); an `initial_state` of 1 over a one-snapshot subject; a `terminal-stutter` loop on a non-terminal state (naming the `terminal-stutter` step); AC-1's payload with `trace: "observed"` (refused before recompiling). | Test (TC-523) |
| FR-128-AC-4 | A lasso of `upd(a)` steps for `c = a` over ADR-018 §6's subject, which visits `a.versionNumber = 2`, settles `inconclusive`, `ReplayParity`. Replaying one envelope twice gives equal results. | Test (TC-523) |
| FR-128-AC-5 | FR-126-AC-9's undefined-evaluation counterexample replays to `reproduced-with-evaluated-witness` with `trace_position` 2 and the `UndefinedEvaluation{where: position 2, cause: division-by-zero}` value. The payload with `where` set to 1, or truncated to end at value 1, settles `inconclusive`, `ReplayParity`, and so does the payload with `where.locus` naming another expression of the clause. | Test (TC-539) |
| FR-128-AC-6 | FR-126-AC-9's deadlock-freedom counterexample under `terminal when q(3 - self.value) = 0` (`q` FR-126-AC-9's `Kernel`-checked function), the prefix to value 3 with `kind: UndefinedEvaluation{where: position 3, cause: division-by-zero}`, replays to `reproduced-with-evaluated-witness` with `trace_position` 3: the letter at the terminal state 3 holds the undefined `P`. The same prefix with `kind: Deadlock` also settles `reproduced-with-evaluated-witness` with value `Undefined(UndefinedEvaluation{where: position 3, cause: division-by-zero})`, and the item settles `refuted`. Over the `Counter` subject with `pre CanInc { q(2 - self.value) >= 0 }` from value 2, FR-126-AC-6's empty-prefix counterexample of the authored clause `always holds(true)` at value 2, with `kind: UndefinedEvaluation{where: position 0, locus: CanInc with the inc transition, cause: division-by-zero}`, replays to `reproduced-with-evaluated-witness` with `trace_position` 0: the letter is defined, and the undefined `pre CanInc` of the expansion is the position's first undefined evaluation. The same payload with `where.locus` naming the clause's atom settles `inconclusive`, `ReplayParity`. | Test (TC-539) |
| FR-128-AC-7 | Over FR-128-AC-6's deadlock-freedom subject under `terminal when q(3 - self.value) = 0` with the added `pre CanInc { q(3 - self.value) >= 0 }` on `inc`, which has no value at value 3, the prefix to value 3 with `kind: UndefinedEvaluation{where: position 3, locus: CanInc with the inc transition, cause: division-by-zero}` replays to `reproduced-with-evaluated-witness` with `trace_position` 3. The same prefix with `where.locus` naming the `terminal when` predicate settles `inconclusive`, `ReplayParity`: the contract conjunction is read first, and its undefined value leaves the expansion undetermined, so value 3 is not shown terminal and `P` is not read. | Test (TC-539) |
| FR-128-AC-8 | Over ADR-021 §7.3's subject (FR-158) with `constraint Odd using v on M::Counter at current { odd_value(self.v) }`, where `function odd_value using v(n: Int[0, 3]): Boolean pure { 6 mod (2 - n) >= 0 }` has its body checked under `CheckMode::Kernel` and the Linked constraint calls it (FR-495-AC-3, FR-952), selected and the claim `always holds(x.v <= 3)`, the run's `Violated` counterexample with cause `UndefinedEvaluation`, ending at the first reached state with a counter at 2, replays through a request that selects no reduction to `reproduced-with-evaluated-witness` with the `UndefinedEvaluation{where, cause: division-by-zero}` value, `where.locus` naming `Odd`. The same payload with its last step removed, and with `cause` changed to another reason, each settle `inconclusive`, `ReplayParity`. | Test (TC-539) |
| FR-128-AC-9 | A task-automaton counterexample with FSpec FR-364 derived scheduler steps uses the same `ReplaySource::ModelTrace` request and settles on FR-072's existing ModelTrace result arm. The replay rebuilds the FR-249 task product; an accepted FSpec FR-364 witness settles reproduced, and a rejected witness does not reproduce. No new replay-result arm or FSL task-trace wire is constructed. | Test (TC-704) |
| FR-128-AC-10 | Over the `Counter` subject of `fsl-analyze/tests/it/lasso_replay.rs` over `document(false)` (`inc` to value 3, value 3 terminal), with the item selecting `stutter_closure` and no fairness, and every counterexample written by hand rather than found, since EN-1 may find another violating lasso; replay reads the atoms of the checked clause itself. Empty stem: for `FORMULA` (`always eventually holds(c.value = 3)`), the lasso with an empty prefix and the one `closure-stutter` loop step whose `post_state` is the initial state's key (value 0) reproduces to `reproduced-with-evaluated-witness` with `Truth(false)` and `trace_position` 0. Non-empty stem: for the single-atom clause `always eventually holds(c.value = 0)`, the prefix of one `inc` step to value 1 and the loop of one closure step with the key of value 1 reproduces with `Truth(false)` and `trace_position` 0. The same payloads for an item that does not select the flag refuse `invalid_runtime_input`/`invalid-value` at `/loop/0/transition/type`. | Test (TC-523) |
| FR-128-AC-11 | Over the fixtures of AC-10 with the flag selected, each refusal is `invalid_runtime_input`/`invalid-value` at FSpec FR-364's pointer, with no result: a closure step in the prefix (`/prefix/0/transition/type`); a loop of two steps with a closure step as its first (`/loop/0/transition/type`); an `UndefinedEvaluation` counterexample whose loop is the sole closure step (`/loop/0/transition/type`); the sole loop closure step with a `delay` of `0` present (`/loop/0/delay`); the sole closure loop at value 3, which is terminal (`/loop/0/transition`); and the sole closure loop with the key of value 2 after a prefix to value 1 (`/loop/0/post_state`). The order is shown by a closure step in the prefix with a `delay` member, refused at `/prefix/0/transition/type` and not at its `/delay`, and by a prefix closure step and a later failing loop step, where the prefix step is the one refused. Each refusal is also made through the reference-literal source route. A refinement item never selects the flag, so a closure step in its `refinement_failure` prefix refuses at `/prefix/<i>/transition/type`. Cases for a timed and a protocol subject (built on the existing FR-237 and FR-217 replay fixtures, through the entries that carry the request's flag, with it selected) refuse at `/transition/type`; the task-derived case runs the public typed task-product entry, which takes no flag and refuses a listed closure step categorically, before the product expands. A hybrid subject has no replay entry that accepts a temporal counterexample, so there is no such refusal to test. The schema-only vectors of FSpec FR-364-AC-26 are not evidence of these. | Test (TC-523) |
| FR-128-AC-12 | Over `document_with_ranged_parameter()` (`setTo(n)` makes value 3 non-terminal, while `inc` is disabled there) with the item selecting `stutter_closure`, clause `always eventually holds(c.value = 0)` and `fair weak M::Counter::inc;`: a hand-written lasso of three `inc` steps to value 3 and the closure loop at value 3 is fair, since `inc` is disabled there, and reproduces with `Truth(false)` and `trace_position` 0. The prefix of one `inc` and the closure loop at value 1 refuses `UnfairLasso` naming `fair weak M::Counter::inc`, since `inc` is enabled and the closure step takes nothing. The same two lassos give the same outcomes for `fair strong M::Counter::inc;`, and, for the `each` granularity, `fair weak each M::Counter::inc;` and `fair strong each M::Counter::inc;` (the forms of the existing fairness fixtures). The `terminal-stutter` lasso at value 3 over `document(false)` replays as before whether or not the item selects the flag. | Test (TC-523) |
| FR-128-AC-13 | A closure lasso whose authored clause is true at every replayed position (with its atoms read from the checked package) settles `inconclusive`, `ReplayParity` by `Verdicts`; one whose authored atom is undefined when read from the checked package settles `inconclusive` with `NoValue` and the item cause `ReplayParity`. Named limit, over `document_with_ranged_parameter()` with the item selecting the flag and no fairness, for the proposed liveness-form clause `(always (holds(c.value = 1) implies not once[1,1] holds(c.value = 1))) and (always eventually holds(c.value = 2))`, with each atom read from the checked clause, since its atoms differ: a constructed engine lasso (not one EN-1 found, since the safety conjunct alone is not a liveness item) is given to the writer and to replay, with the prefix of one `inc` and the loop closure at value 1, `inc` to 2, `setTo(1)` back to 1, which is false at position 0 because value 1 follows value 1. The lasso written without the closure stutter, 0, 1, 2, 1, 2, ..., with the prefix of one `inc` and the loop `inc` to 2 and `setTo(1)`, is true there, so replay settles `inconclusive`, `ReplayParity` by `Verdicts`, never `reproduced` or `refuted`. | Test (TC-523) |
| FR-128-AC-14 | At the writer and reader (`fsl-replay/src/outcome/counterexample.rs`): a closure-only engine lasso with an empty prefix and one with a prefix of one `inc` each write the sole closure loop step with the entry key, and the reader reads each back to the same lasso for the model alphabet only. Over a constructed engine lasso with a closure stutter at product position 1 and a position 3, the writer drops the stutter and writes position 2 (re-indexed by the one dropped stutter that precedes it). The observed `ModelStepWire` refuses a `closure-stutter` step as a user-supplied trace. | Test (TC-523) |
| FR-128-AC-15 | Positive closure replay on both routes of a bounded ordinary untimed model clause, over the Counter world of `fsl-analyze/tests/it/clause_item.rs` and the lasso of AC-10's empty-stem case, with an item whose `temporal.stutter_closure` is true: the source route (`ClauseSubject`, replay through `ReplayInputs`) and the package route (`PackageClauseSubject::new` over `over_package_route`'s emitted package, as the existing both-routes parity test does) each settle `reproduced-with-evaluated-witness` with `Truth(false)` and `trace_position` 0, and equal results. For the same item without the flag, both routes refuse the closure step at `/loop/0/transition/type`. The package case is a required positive case and is not satisfied by a refusal. | Test (TC-523) |
| FR-128-AC-16 | Over FR-205-AC-10's `Echo` with `scheduling adversarial`, the clause `on each (q: M::Cell)` with `holds(k.v = 0) implies eventually[1,2] holds(k.v = 0)` is false only from the activation after the counted `send`, since the `send` discharges the origin's debt. The engine's lasso, prefix `send` and loop `duplicate`, `lose`, replays to `reproduced-with-evaluated-witness` with `Truth(false)` and `trace_position` 1, not 0. The counterexample record of that lasso keeps `trace_position` 0. | Test (TC-523) |
| FR-128-AC-17 | Over FR-125-AC-14's subject, a lasso envelope for `always holds(x.value = 0)` whose `over_binding` names `z`, a universe key no initial state admits, refuses `invalid_runtime_input`/`invalid-value` before any step is re-executed; the same envelope naming `c` is not refused for its binding. | Test (TC-3219) |
| FR-128-AC-18 | A verification plan selects EN-1 for two untimed temporal clauses over a closed initial-state ConfigVersion subject: `Never` is `always holds(false)` and `Ready` is `always holds(true)`. Its `safe` step is `refuted` with reproduced witness, its independent `ready` step is `proved`, and `timely`, which requires `safe`, is `blocked`. An unused event-position clause over a separate record lacks its configured clock selection. The plan with that selection absent has exactly the same step dispositions and process exit as with the explicit selection; no step becomes an internal failure or loses its proof or replay. | Test |
| FR-128-AC-19 | FSL constructs and dispatches the model-derived deadlock counterexample of a `Counter` model whose `inc` transition reaches terminal value 3 through its typed internal API, without external FR-323 JSON decode or round trip. Replay uses the subject's initial state, universe and expansion bound. The envelope retains the actual deadlock item's FR-070 `ObligationIdentity` and occurrence key, including its model identity, and uses `ReplaySource::ModelTrace`; no invocation, function target or state-clause target is present. The counterexample reproduces through `ModelSystem` as FR-072's existing `ModelTrace` result; the same payload with an enabled transition at its terminal state settles `inconclusive`, `ReplayParity`. | Test (TC-523) |
| FR-128-AC-20 | Source, admitted-package and retained-source model replay receive the caller’s same Cancel. Requested and deadline cancellation before entry return the original typed cancellation and no result; a cancellation observed while replaying positions or timed endpoint components likewise returns that cause. Automatic item replay forwards the invocation handle. Uncancelled honest and forged-step controls retain their original outcomes. | Test |

## Dependencies

- ADR-018 §1 UE-5, §5 CX-2 to CX-4, §10 DL-4 and DL-5; ADR-014 §3 TR-1, TR-2 and §5
  A-4; ADR-013 O-25 to O-27.
- [FR-098](FR-098-execute-a-replay-request.md) (facade and refusal order),
  [FR-070](FR-070-implement-typed-counterexample-witness-envelope.md),
  [FR-072](FR-072-implement-typed-replay-result.md),
  [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
  (`replay`), [FR-120](FR-120-simulate-a-checked-package-s-state-family.md)
  (`ModelSystem`), [FR-124](FR-124-declare-intended-terminal-states-and-derive-deadlock-freedom.md),
  [FR-125](FR-125-read-a-model-subject-s-behaviours-as-temporal-traces.md).

## References

- Linear QSL-384: the infinite-trace profile requirements, which specify
  the observed-arm replay entry.
- FSpec FR-364 (temporal counterexample replay), FR-368 (negotiating
  temporal model-check items) and FR-366 (deadlock freedom): the FSpec half
  of ADR-018 QS-8, QS-9 and QS-12 (Linear STD-131).
