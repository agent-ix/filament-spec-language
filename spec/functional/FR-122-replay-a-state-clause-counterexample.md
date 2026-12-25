---
id: FR-122
title: "Replay a state-clause counterexample through the replay facade"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-013
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-017
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-070
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-100
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-104
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-105
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-106
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-107
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-109
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-323
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-108
    type: traces_to
---
# FR-122: Replay a state-clause counterexample through the replay facade

## Description

A state-clause counterexample is an observation under which a state clause
(an invariant, a precondition or a postcondition, FR-104) evaluates to
`false`. FSL SHALL replay one through the layer-6 replay facade (FR-098):
`fsl_replay::replay_state_clause` takes FR-098's request and a
`WitnessEnvelope<StateClauseCounterexample>`, recompiles the package, checks
the envelope's clause identities against the recompile before any
admission, admits
the observation by FR-106, evaluates the clause once by FR-107 (the
evaluation `spine::run_clause` runs for a `Clause` selection, FR-109), and
settles an FR-072 replay result (ADR-013 O-25 to O-27).

The state-clause counterexample is the state-clause family's own payload on
the FR-070 envelope: `StateClauseCounterexample`, which implements
`FamilyPayload` (FR-070-AC-5).

## Inputs

- FR-098's request, whose replay target is `state_clause` (FSpec FR-323):
  the state clause's declared name, as FR-106's `ClauseSelection` names it.
  It is the one carrier of the clause's selection: the payload names no
  clause. A state-clause request carries no `arguments` and no occurrence
  key (FSpec FR-323 decode rule 1).
- A `WitnessEnvelope<StateClauseCounterexample>` (FR-070) whose payload
  holds:
  - `observation`: exactly one of FR-106's selection inputs, by the
    clause's kind:
    - `PreCall { snapshot, self, parameters }` for a precondition: the
      `DocumentRef` of a `filament.state.snapshot/v1` document whose
      `observation` is `pre`, the operation's pre state; the self object
      (`{population, key}`); and each declared parameter's value in the
      snapshot value form. A violated precondition means the operation
      never ran, so the observation holds no post state;
    - `Invocation { invocation }` for a postcondition: the `DocumentRef`
      (FR-106) of a `filament.state.invocation/v1` document. It names the self
      object, the parameters and result, and a `pre` and a `post` snapshot,
      each by identity;
    - `Current { snapshot, anchor, self }` for an invariant: the
      `DocumentRef` of a `filament.state.snapshot/v1` document whose
      `observation` is `current`, the initialization or handler anchor
      (`{kind, name}`) it was taken at, and the self object
      (`{population, key}`);
  - `witness`: the clause's FSpec FR-351 record, present exactly when the
    producing run's basis was decisive (FR-268).
- The envelope's members for a state-clause packet, which carry the
  clause's identity: its `clause_node` is the checked node identity
  (`WireNodeId`) of the clause's `state`/`state_clause` node (FR-105), its
  `occurrence_key` is the clause declaration's `claim` occurrence (FR-104,
  FR-105), which tells apart two declarations that share one node, and its
  `obligation_identity` is the O-09 obligation identity of that clause's
  `operation-contract` record (FR-104 "Requirements"), which CG mints.
- Of the envelope, the executor reads the `package_id`, `clause_node`,
  `occurrence_key`, its replay target (the packet's copy of the request's,
  FR-070) and the `ReplaySource` variant, which selects the result's arm. Every value the clause reads (`self`, the operation's
  parameters and its result, and the objects of each observation) comes
  from the payload's admitted observation, so the `ReplaySource`'s transcript or
  `Input` assignments bind nothing. The envelope's `obligation_identity` is
  CG's member; the executor does not read it and the result does not carry
  it.
- FR-098's package reference, byte provision and bounds: caller value,
  search, live-frame and storage bounds constrain evaluation as FR-100 states,
  and stage limits bound the recompile as FR-098 states. Every document the
  observation names (the invocation and both its snapshots, or the one
  snapshot of `PreCall` or `Current`) is an entry of the byte
  provision keyed by its identity. Each object in a snapshot carries every declared field
  (FR-106 check 6). A population marked `complete` holds every object of
  that population (FR-106 check 7).

## Outputs

- An FR-072 replay result on the envelope's arm, or a typed `ReplayRefusal`
  with no partial result. A result retains the source identity,
  the `package_id`, the request's `state_clause`, the envelope's `clause_node` and
  `occurrence_key`,
  the identity of every document admission read, for a
  `PreCall` observation its self object and parameter values, the
  evaluated value when there is one, the post-state range violations when
  there are any, and the common `StopRecord` when a caller bound stops
  evaluation.
- A result that reproduces (`false`) carries the FSpec FR-351 record FR-268
  re-derives exactly when the clause's settlement basis is decisive
  (FR-265), and no record otherwise. A result that settles `inconclusive`
  carries no FSpec FR-351 record (FR-072, FR-269). A result with no value
  carries neither a value nor a record (FR-072).

## Behavior

- The executor SHALL apply the two envelope checks below after the request
  decodes by FR-071 (FSpec FR-323 decode rule 1, then the byte-provision
  rule) and before it recompiles, in the order listed, refusing with the
  first that applies:
  1. If the request's replay target is not `state_clause`, then the
     executor SHALL refuse `invalid_runtime_input`/`unknown-member` at that
     member's `/replay/<member>` pointer, naming the target, the entry
     `replay_state_clause` and the member it reads (`state_clause`): a
     function or a frame target selects no state clause, and no target is
     recovered from the payload. The code and pointer tell it apart from
     FSpec FR-323's refusal of a request carrying two targets
     (`invalid-value`).
  2. If the envelope's replay target differs from the request's, then the
     executor SHALL refuse `invalid-request`, naming
     both targets.
- The executor SHALL recompile and check the package by FR-098's rules, in
  FR-098's order, before it resolves the request's `state_clause`.
- The executor SHALL resolve `state_clause` in the recompiled package's one
  name table of state clauses and functions (FR-109). If it names no state
  clause, a function's name included, then the executor SHALL refuse
  `missing_declaration`/`missing-name` naming the target (FSpec
  FR-323-AC-21).
- If the observation's form does not match the resolved clause's kind
  (`PreCall` for a precondition, `Invocation` for a postcondition,
  `Current` for an invariant), then the executor SHALL refuse
  `wrong_snapshot`/`wrong-observation` before any admission, naming the
  clause kind and the observation form.
- The executor SHALL admit the observation by FR-106 with the selection
  (`state_clause`, `observation`), reading every document only from the byte
  provision by its identity, under FR-106's default
  `ObservationLimits` with post-state witnessing selected
  (`post_state: Witness`). For an `Invocation` observation, admission runs
  FR-106's frame and delta check (check 11) over the pre and post
  snapshots; a `PreCall` observation has no post snapshot and admission
  runs no frame check.
- If admission fails, refused or incomplete, then the executor SHALL refuse
  with a `ReplayRefusal` holding FR-106's record, and SHALL evaluate
  nothing. An observation whose required population is not marked
  `complete` is FR-106's `Incomplete` (`incomplete_population`/
  `incomplete-scope`, check 7), so it refuses this way with that record and
  settles no result.
- The executor SHALL evaluate the admitted clause once by FR-107 under the
  request's caller bounds and compare verdicts as FR-072 does. A stopped
  evaluation carries the common stop record. The counterexample refuted the clause, so the
  proved verdict is `violation`.
  - If the post snapshot holds no range violation, the evaluation completes
    `false` and FR-268's witness comparison and
    separation check pass, then the executor SHALL settle the
    agreement of the envelope's arm: `reproduced-with-evaluated-witness` on
    the `Witness` arm, `reproduced-without-witness` on the `Input` arm. The
    agreement is between the proved verdict and the clause's evaluation
    over the admitted documents.
  - If the post snapshot of an `Invocation` observation holds an integer
    outside its field's declared range (FR-106 check 6.5's post-state
    rule), then the executor SHALL settle the agreement of the envelope's
    arm, `Violation`, on that alone: the range violation is the witness
    of a violation, and it takes precedence over each of the verdict
    bullets below. The clause still runs over the exact value, never a
    coerced or clamped one, and its own outcome is reported alongside:
    the evaluated boolean when it completes one, no value when it
    refuses, runs out of budget or faults. The result SHALL name each
    range violation (object, field, declared range, observed value) in
    `range_violations`, and carries no FSpec FR-351 record. Pre-state
    values and arguments out of range are still refused by admission.
  - If the post snapshot holds no range violation and the evaluation completes
    `true`, then the executor SHALL settle
    `inconclusive` with cause `Verdicts` (`violation` proved, `success`
    replayed), never repaired (FR-072).
  - If the post snapshot holds no range violation and the evaluation completes no value (a `refused`, `incomplete` or
    `undefined` S6a outcome, or a family result), then the executor SHALL
    settle `inconclusive` with cause `NoValue` (FR-072). An exhausted
    caller value/storage bound is an `incomplete` outcome carrying FR-277's
    common `StopRecord` and settles this way.
  - If the post snapshot holds no range violation and the evaluation ends in an
    outcome FR-100 handles as an internal
    failure (the kernel `Refusal::CheckedInvariant`, or
    `CallFailure::Fault`), then the executor SHALL refuse with the
    `InternalFault` and settle no result.
  - If FR-107 returns `CallFailure::Input` (`UnknownClause` or
    `ObservationsMismatch`), which name lookup and admission for the same
    clause rule out, then the executor SHALL refuse with an
    `InternalFault` and settle no result.
- Replay SHALL read no path, environment variable, clock or search location,
  and SHALL give the same result for the same request and envelope.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-122-AC-1 | Over FR-108's ConfigVersion unit, an envelope for `VersionAdvances` whose observation is the changed-version invocation settles `reproduced-with-evaluated-witness`, and the same payload on an `Input`-arm envelope settles `reproduced-without-witness`. An envelope for `ParentOrder` whose observation is violating-parent's current snapshot (anchor `handler validate`, self `child`) settles `reproduced-with-evaluated-witness`. Each result holds the source identity, the `package_id`, the request's `state_clause`, the envelope's `clause_node` and `occurrence_key`, and the identity of every document admission read: the invocation and both snapshots, or the one current snapshot. Each clause's decision path ends at an authored comparison (FR-265), so each payload carries FR-266-AC-2's comparison record (`VersionAdvances`'s first `=`, `ParentOrder`'s `<`) with basis `decisive-counterexample`, each `Witness`-arm result holds that record, and each result holds the evaluated `false`. | Test (TC-517) |
| FR-122-AC-2 | The `VersionAdvances` envelope over the unchanged-version invocation, and the `ParentOrder` envelope over healthy-parent's snapshot, each settle `inconclusive`, `Verdicts`, holding `violation` and `success` and the evaluated `true`; the witness comparison runs only on agreeing verdicts (FR-268), so no record is compared and the result carries none. The `ParentOrder` violating-parent envelope with caller bounds that stop before evaluation settles `inconclusive`, `NoValue` with the common stop record. | Test (TC-517) |
| FR-122-AC-3 | Missing name: a `state_clause` naming `Absent`, and one naming the function `sameIdentity`, each refuse `missing_declaration`/`missing-name` naming the target. | Test (TC-517) |
| FR-122-AC-4 | Precondition: over TC-466 step 3's `probe` unit (precondition `ReachesTarget`, `reaches(self, target, parent)`, over the chain `a -> b -> c`), an envelope whose observation is `PreCall` over the chain's pre snapshot with `self` `a` and `target` `a` settles `reproduced-with-evaluated-witness`, holding that one snapshot's identity and no post snapshot; with `target` `c` it settles `inconclusive`, `Verdicts`. The result holds `self` `a` and `target` `a` as the values it reproduced. Form mismatches refuse `wrong_snapshot`/`wrong-observation` with no admission (the observation's documents absent from the byte provision change none of these refusals): `ReachesTarget` with an `Invocation` observation over the `probe` invocation, `VersionAdvances` with a `PreCall` observation, and `VersionAdvances` with a `Current` observation over healthy-parent's snapshot. | Test (TC-517) |
| FR-122-AC-5 | Admission refusals settle no result: the `VersionAdvances` envelope over the forbidden-parent-change invocation refuses with FR-106's `frame_violation`/`unauthorized-change` record naming `child` and `parent`; the changed-version envelope with its pre snapshot absent from the byte provision refuses with FR-106's `unavailable_observation` record; the `ParentOrder` envelope over incomplete-population's snapshot (`complete: false`) refuses with FR-106's `Incomplete` `incomplete_population`/`incomplete-scope` record. | Test (TC-517) |
| FR-122-AC-6 | Replaying one envelope twice gives equal results. `StateClauseCounterexample` implements `FamilyPayload`, the envelope carries it as its generic parameter with no string-keyed field, and its `observation` is a sum of the `PreCall`, `Invocation` and `Current` inputs, so a payload holds exactly one. The payload has no member naming the clause. | Test (TC-517) |
| FR-122-AC-7 | Over FR-108's ConfigVersion unit (`versionNumber` is `Int[0, 1000]`), `VersionAdvances` over an invocation taking `child.versionNumber` from 0 to a native post-state of -1 with result `true` settles `reproduced-with-evaluated-witness`, holding the evaluated `false` (the clause ran over the exact -1; clamped to 0 it would hold) and one range violation naming `child`, `versionNumber`, `[0, 1000]` and -1. Over an invocation taking `root.versionNumber` from 1000 to 1001 with `child` unchanged and result `false` it settles `reproduced-with-evaluated-witness` holding the evaluated `true` and one range violation naming `root`, `[0, 1000]` and 1001. An invocation whose pre-state holds `child.versionNumber` 1001 still refuses `invalid_runtime_input`/`invalid-value` naming `child` and `versionNumber`. Replayed (on both arms) with a request value limit that admits the observations and stops the clause's evaluation, the wrapping debit still settles reproduced, holding no evaluated value, the stop's record and the one range violation. An in-range post-state reports no range violation and settles as FR-122-AC-1 and FR-122-AC-2 say. | Test (TC-517) |
| FR-122-AC-8 | Replay target, over the changed-version `VersionAdvances` envelope whose own target is `state_clause` `VersionAdvances`: with the request's target `function` `sameIdentity` it refuses `invalid_runtime_input`/`unknown-member` at `/replay/function`, and with `frame_operation` `{Config::ConfigVersion, attemptUpdate}` at `/replay/frame_operation`, each naming the target, `replay_state_clause` and `state_clause` (check 1 precedes check 2, though each target also differs from the envelope's). With the request's `state_clause` `VersionAdvances` and the envelope's `ParentOrder` it refuses `invalid-request` naming both targets. Each of the three refusals is unchanged when the request's source does not compile, and each becomes the byte-provision refusal (`missing_import`/`missing-selection`) when the source's byte-provision entry is removed, which decode applies first. | Test (TC-517) |

## Dependencies

- [FR-070](FR-070-implement-typed-counterexample-witness-envelope.md)
  (envelope, its replay target and `FamilyPayload`),
  [FR-072](FR-072-implement-typed-replay-result.md) (replay result),
  [FR-098](FR-098-execute-a-replay-request.md) (replay facade, recompile and
  refusal order), [FR-104](FR-104-check-state-clauses.md) and
  [FR-105](FR-105-emit-state-nodes.md) (clause node, `claim` occurrence and
  `operation-contract` record),
  [FR-106](FR-106-admit-snapshots-and-invocations.md) (documents and
  admission), [FR-107](FR-107-evaluate-state-clauses-at-s6a.md) (evaluation),
  [FR-109](FR-109-run-a-state-clause-through-the-spine.md) (the clause run
  whose name lookup and evaluation replay shares),
  [FR-108](FR-108-run-the-configversion-spine-corpus.md) (the ConfigVersion
  corpus the criteria use).
- ADR-013 O-25 to O-27 and OQ-H (FSL owns the payload and the replay entry;
  CG builds the envelope); ADR-017 PF-4 and G-2 (one carrier per identity:
  the envelope carries the clause's, and the payload does not repeat it).
- FR-107-AC-3's `probe` unit
  (TC-466 step 3) is the precondition fixture.
- [FR-268](FR-268-check-a-state-clause-witness-on-replay.md) (the
  payload's `witness`, its re-derivation and separation check).
- FSpec FR-323 (the `state_clause` replay target, its decode refusals and
  its resolution, FR-323-AC-18, FR-323-AC-19, FR-323-AC-21).
- The analogue for a frame counterexample is
  [FR-116](FR-116-replay-a-frame-counterexample.md).
