---
id: FR-145
title: "Replay a refinement counterexample"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-018
    type: implements
  - target: ix://agent-ix/filament-spec-language/US-010
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-015
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-020
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-072
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-141
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-148
    type: references
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
---
# FR-145: Replay a refinement counterexample

## Description

FSL SHALL replay a refinement counterexample (FR-142, FR-143) through the
layer-6 replay facade at ADR-011 E9 (ADR-020 RC-2, RC-3). The
`ReplaySource::ModelTrace` arm, entered through
`fsl_replay::replay_model_trace` (FR-128), recompiles the concrete package
and the abstract subject's package, re-executes the concrete steps,
recomputes history values, mapped states and candidate sets along the
trace, and reruns `check_step` (FR-141) at the failing position, or for a
lasso checks it fair under `F_C` and evaluates the violated `F_A`
constraint over its loop. Replay needs no model checker.

The existing checked-package replay entries SHALL resolve the refinement
from the retained checked package's native claim-and-subject record and
open their own concrete and abstract systems. The checked owner and its
admitted dependency closure determine the abstract declaration; a caller's
opened system or mapping evaluator SHALL NOT determine either subject's
meaning (FR-1051). These entries SHALL retain the original replay search
limits and, when supplied, the original item's storage-owner limits. Each
retained replay value reserves its owner's bytes before growth and releases
them when dropped.
This checked-package path does not replace the byte-provision arm's
recompilation and identity checks.

## Use case

A verification operator, or an auditor with only the source and the
documents, receives a refuted refinement. Replay rebuilds both models,
re-runs the concrete steps, recomputes what the abstract model saw, and
reaches the same failure at the same position. A counterexample edited by
hand, or produced by an engine that disagrees with `check_step`, does not
count.

## Inputs

- FR-128's inputs, with these additions: the byte provision also holds the
  abstract subject's initial snapshots, and, when the abstract model is a
  dependency's, that dependency's identity-addressed source (ADR-015).
- A `WitnessEnvelope<TemporalCounterexample>` whose source is
  `ReplaySource::ModelTrace` naming the refinement node, and whose payload's
  `refinement` member holds the recorded `RefinementFailure`; or, for
  FR-148's assumption-relation non-proof, a
  `WitnessEnvelope<ProtocolAssumptionWitness>` whose source is
  `ReplaySource::ProtocolAssumption` naming the same checked refinement. The
  latter holds the typed reason and `AssumptionIdentity` values and either
  the paired concrete/abstract prefixes and loops for `strengthened`, or the
  paired finite prefixes and typed `ContractUndetermined` locus for
  `relation-undetermined`. It is not an FSpec `TemporalCounterexample` and
  has no `RefinementFailure` member.

- The original caller's borrowed `Cancel`, retained by the native refinement
  replay request and forwarded unchanged by automatic readmission.

## Outputs

- An FR-072 replay result on the `ModelTrace` arm whose arm result names
  the `RefinementFailure` it reproduced, or on the `ProtocolAssumption` arm
  the distinct typed `ProtocolAssumption` result that names the
  `ProtocolAssumptionNotEstablished` outcome it reproduced, or a typed
  `ReplayRefusal` with no partial result.

## Behavior

- Replay SHALL poll the original cancellation handle before subject admission,
  during replay and timed endpoint/component traversal, and before returning
  evidence. It SHALL preserve an already observed first cause without polling
  again. Requested or deadline cancellation returns the existing typed
  `ReplayRefusal::Cancelled` and no mapped trace, reproduced witness or partial
  result. A stop returned by the handoff carries the cause of the original
  handle and the first value, storage or search stop under the original
  request, preserving FR-126's stop shape and the common `StopRecord` where
  applicable. Existing non-cancellation refusals keep their
  order.

- The executor SHALL recompile and check the concrete package by FR-098's
  rules and the abstract subject's package with it (the same package, or
  the dependency by ADR-015).
- It SHALL resolve the refinement node by the envelope's identity and read
  `F_C` and `F_A` from the recompiled node.
- It SHALL re-admit both subjects, the abstract one with the derived
  universes (ADR-020 RM-2), and re-execute the concrete prefix and loop by
  FR-128's rules, with FR-128's refusals for a step not enabled, an `initial` index out of
  range and a loop that does not close.
- While the concrete side is a protocol subject, the executor SHALL
  re-execute through `ProtocolSystem` with ADR-027 PX-2's refusals.
- Along the trace the executor SHALL recompute history values (FR-138),
  mapped states (FR-140) and candidate sets by `check_initial` and
  `check_step` (FR-141).
- **Systems.** Replay SHALL build the concrete `ModelSystem` and the abstract system from the counterexample's subjects and pass both to `check_initial` and `check_step` (FR-141).
- **Prefix.** For a safety failure it SHALL run `check_step` (or
  `check_initial` for `InitialNotAbstract`) at each position and stop at
  the first failure. An equal failure and matching witness SHALL settle
  `reproduced-with-evaluated-witness`. A different failure SHALL settle
  `inconclusive`, `ReplayParity`, with FR-072's `Failure` pair. Comparing
  undefined evaluations includes the row or clause, position, state key,
  locus, guarded transition, time and catalogued reason. A replay that
  finds no failure keeps `Verdicts` with replayed success. An equal
  failure with a different witness keeps `Verdicts` with replayed violation.
  For protocol relations, any qualifying recorded label and either
  recorded relation kind that holds first suffice. Otherwise replay
  reports the first actual failure in FSpec FR-379 order.
- **Lasso.** For `Divergence` or `AbstractUnfair` it SHALL recompute history
  values and candidate sets over the prefix and one pass of the loop, and
  refuse `invalid_runtime_input`/`invalid-value` when those at the loop's
  last position differ from those at its entry. Before applying fairness,
  it SHALL check FR-148 observable divergence over an abstract protocol.
  On an all-stutter loop, each position must have a visible class enabled
  by every candidate there. Replay SHALL name the least such class at
  entry and no constraint, independently of the recorded failure.
  For liveness it SHALL check the loop
  fair under `F_C`, reading enabledness from the concrete system at every
  loop state (over a protocol subject, ADR-027 PA-1's classes with the
  scheduler constraints), refusing an unfair loop with
  `invalid_runtime_input`/`invalid-value`. It SHALL then recompute the
  violations of `F_A` even when the recorded constraint is absent.
  For an ordinary mapped model a violated class is taken by no loop
  step and enabled at every mapped loop state for weak fairness or at
  some mapped loop state for strong fairness. Among violations it SHALL
  prefer the recorded constraint if present, otherwise the first in
  declaration order. For either strength it SHALL classify a violation
  as `Divergence` when every loop step is `Taken::Stutter` and
  `AbstractUnfair` otherwise. FR-899 governs candidate graphs.
  Agreement with the recorded failure SHALL settle
  `reproduced-with-evaluated-witness`; disagreement SHALL settle
  `inconclusive`, `ReplayParity`.
- **Protocol assumption relation.** For `ReplaySource::ProtocolAssumption`,
  replay SHALL re-admit both subjects and reconstruct the paired paths from
  their typed step identities. For reason `strengthened`, it SHALL verify
  loop closure in both subjects and the paired product, recompute that every
  specification constraint in `S` holds and that the named implementation
  constraint in `I` fails, and verify the recorded typed identities. For
  `relation-undetermined`, it SHALL re-evaluate the final paired state and
  reproduce the same `ContractUndetermined` fairness predicate at the
  recorded locus, with no violating paired lasso. Agreement settles the replay
  as `reproduced-with-evaluated-witness` but leaves the refinement item
  `inconclusive`; it never converts this outcome to `refuted`. A different
  reason, identity, path, predicate result or established relation settles
  `inconclusive`, `ReplayParity`. This arm does not apply FSpec FR-379's
  concrete-`F_C` fairness requirement to a strengthening witness, because
  that witness necessarily violates the named member of `I`.
- **Undefined mapping.** For `RefinementFailure::Undefined{position, row}`
  it SHALL run `check_initial` and `check_step` along the prefix and stop at
  the first `Undefined`. One at `position`, for `row`, at `where`, with an undefined cause equal to the
  payload's, SHALL settle `reproduced-with-evaluated-witness` (ADR-020
  RC-2, ADR-018 UE-5); any other result SHALL settle `inconclusive`,
  `ReplayParity`.
- A `MappingUndetermined` or `UndecidedSuccessor` during replay SHALL
  settle `inconclusive`, `ReplayParity`. A reached value or storage bound
  during replay SHALL settle V-7 with the common `StopRecord`; a reached
  search bound SHALL preserve FR-126's `ReachedLimit`. Neither becomes
  `ReplayParity`.
- An internal fault SHALL refuse with an `InternalFault`. Replay SHALL read
  no path, environment variable, clock or search location, and SHALL give
  the same result for the same request and envelope.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-145-AC-1 | FR-142-AC-2's lost-update counterexample replays, recomputing mapped values 0, 0, 0, 1, 1, to `reproduced-with-evaluated-witness` naming `AbstractStepRejected{position: 4, transition: inc(c), cause: Postcondition}`. FR-142-AC-3's `InitialNotAbstract` and `StutterChanged` counterexamples, FR-142-AC-4's broken history update and FR-142-AC-5's `Coin` frame failure each reproduce. | Test (TC-550) |
| FR-145-AC-2 | FR-143-AC-1's divergence lasso reproduces `Divergence{constraint: inc}`; FR-143-AC-2's terminal-stutter lasso reproduces `Divergence`; FR-143-AC-3's lasso reproduces `AbstractUnfair{constraint: flipB}`. | Test (TC-550) |
| FR-145-AC-3 | The lost-update counterexample with its recorded failure changed to position 3 settles `inconclusive`, `ReplayParity`; the divergence lasso with its recorded failure changed to `AbstractUnfair` settles `inconclusive`, `ReplayParity`; the divergence lasso replayed against the `CasRefinesCounter` envelope's fairness, carrying that refinement's node identity and `F_C`, refuses as unfair, since `beginA` is enabled and never taken at `(0, 0, f, 0, f)`. | Test (TC-550) |
| FR-145-AC-4 | Refusals settle no result: a lasso over `RegisterHistory` with `ensure fair weak Spec::Register::write`, stem `write(r, 1)` and loop `write(r, 1)`, whose loop returns to its entry concrete state (`value` 1) with `last` 0 at entry and 1 at its end (`invalid_runtime_input`/`invalid-value`). Replaying one envelope twice gives equal results. | Test (TC-550) |
| FR-145-AC-5 | FR-142-AC-8's counterexample replays to `reproduced-with-evaluated-witness`; the same payload with its cause changed to `precondition-false` settles `inconclusive`, `ReplayParity`. | Test (TC-554) |
| FR-145-AC-6 | Replaying a hand-built payload (a recorded `AbstractStepRejected` over `HeavyEnq`'s `put(1)` step) with `value.integer_bits=8` reaches the same value bound in the abstract operation and settles V-7 with the common `StopRecord` naming `value.integer_bits` and bound 8: execution `resource-incomplete`, never `inconclusive`/`ReplayParity`. | Test (TC-550) |
| FR-145-AC-7 | FR-148's strengthened-assumption paired lasso reproduces `ProtocolAssumptionNotEstablished{reason: strengthened}` only when both paths close in the paired product, every specification assumption holds and the named implementation assumption fails; replay keeps the item inconclusive. A `relation-undetermined` result with no violating paired lasso reproduces only when the exact identities, finite paired prefixes and `ContractUndetermined` fairness-predicate locus agree. A changed identity, path, reason or locus settles `inconclusive`, `ReplayParity`. | Test (TC-553) |
| FR-145-AC-8 | A replayed `Undefined` result reproduces only when its recorded position, row, locus and cause all equal the evaluator's first matching undefined result; changing any one of those fields settles `inconclusive` with `ReplayParity`. | Test |
| FR-145-AC-9 | Ordinary, timed and free-delay refinement requests borrow the original caller Cancel. Pre-cancellation and cancellation during replay or endpoint components preserve Requested/Deadline as the typed replay refusal with no mapped evidence; automatic readmission uses the invocation handle. The corresponding uncancelled honest and forged witnesses retain their previous results. | Test |
| FR-145-AC-10 | A timed or untimed replay that finds a different failure records both failures, including a changed position, rejection cause, undefined site, violated fairness constraint, lasso kind or an earlier failing step. Equal failures never form a pair. No failure, no value, cancellation and a reached limit keep their respective verdict disagreement, no-value cause, refusal and stop. | Test |
| FR-145-AC-11 | A strong stuttering loop and a terminal stutter reproduce divergence, and a taking loop reproduces abstract unfairness. Switching each kind retains the exact pair. A claim naming undeclared flipA on the flipA cycle retains the actual flipB violation, while the flipB cycle reports replayed success. Changing the visible class or adding a constraint to Twice::a1 retains the unedited observable failure. Observable divergence reproduces even on a concrete protocol cycle starving a default scheduler branch, while an ordinary unfair liveness lasso is refused. | Test |
| FR-145-AC-12 | Replay of the two-protocol TickForever lasso with its declared concrete and abstract bindings reproduces the failure. Exchanging these bindings refuses the subject before comparing evidence. | Test |

## Dependencies

- ADR-020 §6 RC-1 to RC-3; ADR-018 §5 CX-3; ADR-015; ADR-027 PX-1 and
  PX-2.
- [FR-072](FR-072-implement-typed-replay-result.md),
  [FR-098](FR-098-execute-a-replay-request.md),
  [FR-128](FR-128-replay-a-model-counterexample.md) (the `ModelTrace` arm
  and its refusals),
  [FR-141](FR-141-decide-one-concrete-step-against-the-abstract-model.md).
- FR-144 settles the item from the replay result.

## References

- The FSpec half (the `RefinementFailure` wire and replay rules): FSpec FR-379 (Linear STD-133).
