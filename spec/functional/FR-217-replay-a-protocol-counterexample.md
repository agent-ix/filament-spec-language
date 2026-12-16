---
id: FR-217
title: "Carry and replay a protocol counterexample"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-024
    type: implements
  - target: ix://agent-ix/filament-spec-language/ADR-027
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/ADR-018
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-098
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-101
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-126
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-128
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-211
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-212
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-215
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-158
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-331
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-433
    type: depends_on
---
# FR-217: Carry and replay a protocol counterexample

## Description

A counterexample over a protocol subject SHALL be ADR-018's
`TemporalCounterexample` naming the protocol subject, with each step as its
protocol transition identity and its post-state's state key, each
`send` step also carrying its `send_record`, each `finish` step carrying its
`recovery_summary`, and, for
a deadlock, FR-211's blocked threads (ADR-027 PX-1). `fsl_replay::
replay_model_trace` SHALL replay it by FR-128's rules through
`ProtocolSystem`, check a lasso against the fairness set over FR-212's
classes, and for a deadlock check that no protocol step is enabled at the
last state, that some protocol instance is live, and that the blocked threads
recompute equal (ADR-027 PX-2).

## Use case

A verification operator receives a deadlock report for a protocol and hands
it to an auditor who has only the source and the documents. The auditor
replays it: the protocol is rebuilt from source, each fork and attempt is
re-run, the last state is confirmed stuck with the same waiting threads and
causes, and the report counts as a refutation only then.

## Inputs

- FR-128's request, with the subject's protocol, `over` binding, role
  bindings and universes.
- A `WitnessEnvelope<TemporalCounterexample>` whose source is
  `ReplaySource::ModelTrace` and whose subject is a protocol subject: the
  initial-state index, `prefix` and `loop` as `Vec<ProtocolStep{transition:
  ProtocolTransition, post_state: StateKey}>`, the stutter marker, the
  `over` binding, the fairness set with each constraint's origin, `kind`,
  and for `kind: Deadlock`, `blocked`.

- For a subject with an `on each` protocol, the subject's instance bound
  `max_live_instances: Option<u64>`, the value the run used, `None` meaning
  3 (ADR-027 AE-4).

## Outputs

- An FR-072 replay result on the `ModelTrace` arm, or a typed
  `ReplayRefusal` with no partial result.

## Behavior

- The executor SHALL recompile the package (FR-098), resolve the protocol
  clause and the claim, re-admit the initial state, universes and bindings,
  build `ProtocolSystem` with the subject's memory models, and re-execute
  each step with FR-101 `replay`.
- The executor SHALL re-execute each `activate` step under the subject's
  `max_live_instances`, as the run did (FR-209). At a pre-state that already
  holds that many live instances, `activate` is enabled but left unexpanded
  by the bound, so no run under the bound takes it: the executor SHALL
  refuse a step that takes it with `invalid_runtime_input`/`invalid-value`,
  naming the step. The executor SHALL NOT otherwise compare the bound with
  the run's.
- The executor SHALL read such an `activate` as enabled wherever it reads
  enabledness, the lasso fairness check included, as FR-209 reads it
  (ADR-018 FA-2).
- The executor SHALL, before it runs a step, admit the subject's capacity
  bindings (FSpec FR-785) and apply FR-215's requires-bound pre-check over the
  roots of the model and the protocol, by one rule for a replay from source and
  from package bytes.
- The executor SHALL read the fairness set, scheduler constraints included,
  from the recompiled clause.
- Every `finish` wrapper SHALL carry `recovery_summary` beside `transition` and
  `post_state` (FSpec FR-433). It records the finished instance's FR-893
  summary immediately before the step. The reader SHALL reject a missing
  summary, a summary on another step or a summary inside the transition
  identity. Replay SHALL compare it against the native successor's summary.
- The executor SHALL refuse a `send` step without a `send_record`, and any
  other step with one, before replay, with `invalid_runtime_input`/
  `invalid-value` as a wire-shape defect of the counterexample (FR-183-AC-6).
- For a typed counterexample, the supplied actor's role and object SHALL
  agree with the enabled native step. The canonical transition identity
  carries the actor object reference. Wire replay SHALL recover the role
  from the matched native step.
- When a step is not enabled at its pre-state, or a loop's last state is not
  its entry, the executor SHALL refuse `invalid_runtime_input`/
  `invalid-value`, naming the step. Each step's post-state key is compared
  as the concrete `ProtocolKey`; the loop's last state is its entry when the
  two have equal cycle keys for the recompiled claim (FR-205, "Cycle key"),
  so a loop of `duplicate` and `lose` steps on a channel the claim reads no
  delivery index of closes although its concrete indices grow, and the same
  loop on a channel whose delivery index the claim reads does not close.
  The executor SHALL make these enabledness and closure checks before the
  fairness check below, so a lasso that does not close is refused naming
  the step, never as unfair.
- For `kind: Formula`, the executor SHALL check the lasso against the
  fairness set over FR-212's classes, reading enabledness from
  `ProtocolSystem` at every loop state, and refuse an unfair lasso with
  `invalid_runtime_input`/`invalid-value`; it SHALL then evaluate the
  formula by FR-125 with FR-213's positions and distances.
- When the clause is under a bounded profile and the lasso is fair but its
  loop has a counted step, the executor SHALL settle `inconclusive` with cause
  `NoValue`, because the evaluator reads no such lasso (FR-329); an unfair
  lasso of that kind SHALL refuse `invalid_runtime_input`/`invalid-value` as
  unfair, as above.
- For `kind: UndefinedEvaluation` whose `where.locus` names a letter of the
  claim, the executor SHALL evaluate the claim's letters along the replayed
  prefix and settle by ADR-018 UE-5 (ADR-027 PB-5).
- For `kind: UndefinedEvaluation` whose `where.locus` names a state
  constraint (FR-158), the executor SHALL replay by FR-128's
  constraint-locus rule: it SHALL read the constraint from the locus and
  never from the request, re-execute the prefix through `ProtocolSystem`, and evaluate the
  constraint at every replayed state in order over that state's model state
  as FR-158 "Protocol subjects" reads it, checking no fairness and no
  formula. The first replayed state where the constraint is `Undefined`
  being the last one, at `where.position`, with an undefined cause equal to
  `cause`, and the constraint holding at every earlier replayed state, SHALL
  settle `reproduced-with-evaluated-witness` with the `UndefinedEvaluation`
  as the arm's value; a constraint defined at the last state, `Undefined` or
  false at an earlier state, or a different cause SHALL settle
  `inconclusive`, `ReplayParity`.
- For `kind: Deadlock`, the executor SHALL enumerate `ProtocolSystem`'s
  steps at the last replayed state, check that none is enabled and that the
  some protocol instance is live, evaluate the protocol's `terminal when`
  predicate there when it has one, and recompute the blocked threads. No
  enabled step, a live instance, the predicate false or absent, and
  equal blocked threads SHALL settle `reproduced-with-evaluated-witness`;
  an enabled step, a state with no live instance or a different blocked
  list SHALL
  settle `inconclusive`, `ReplayParity`.
- Replay SHALL read no path, environment variable, clock or search
  location, and SHALL give the same result for the same request and
  envelope.

## Acceptance Criteria

| ID | Criteria | Verification |
|----|----------|--------------|
| FR-217-AC-1 | The deadlock counterexample of ADR-027 §7 (`fork(Both)`, `attempt(A)`) replays: both post-state keys match, no step is enabled at s2, its instance is live, the recomputed blocked threads equal FR-211-AC-2's, and the result is `reproduced-with-evaluated-witness`. The envelope's steps serialize with protocol transition identities and the blocked list. | Test (TC-662) |
| FR-217-AC-2 | Replacing the second step with `join(Both)` refuses `invalid_runtime_input`/`invalid-value`. | Test (TC-662) |
| FR-217-AC-3 | A deadlock envelope whose blocked list drops `right` settles `inconclusive`, `ReplayParity`. An envelope whose prefix runs on to s6, which holds no live instance, with `kind: Deadlock` settles `inconclusive`, `ReplayParity`. | Test (TC-662) |
| FR-217-AC-4 | The adversarial lasso of FR-212-AC-2 replays against the adversarial `Chatter` package and settles `reproduced-with-evaluated-witness`. The same lasso with the scheduler constraints added to its fairness set, replayed against the default `Chatter` package, refuses `invalid_runtime_input`/`invalid-value` as unfair: `s` is enabled at every loop state and takes no step. | Test (TC-662) |
| FR-217-AC-5 | A counterexample whose prefix holds a `send` step of FR-206-AC-7's `overflow loss head` channel carries that step's `send_record` `{channel, payload, outcome, displaced}`, and no other step carries one; it replays, and the state key and the transition identity hold no send record. | Test (TC-662) |
| FR-217-AC-6 | The same counterexample with the `send` step's `send_record` removed, and with a `send_record` added to an `attempt` step, each refuses `invalid_runtime_input`/`invalid-value` before replay as a wire-shape defect and runs no step. | Test (TC-662) |
| FR-217-AC-7 | Under a bounded profile, a fair protocol lasso whose loop has one counted step replays to `inconclusive` with cause `NoValue`, and the same lasso made unfair for a scheduler constraint refuses `invalid_runtime_input`/`invalid-value` as unfair. | Test (TC-662) |
| FR-217-AC-8 | FR-209-AC-6's lasso, which holds one live instance at a time, replays to `reproduced-with-evaluated-witness` with `max_live_instances` 1 and with it unset (3). A hand-built prefix over FR-209-AC-1's protocol holding two `activate(Tick)` steps before any `finish` re-executes with `max_live_instances` 2, and with 1 refuses `invalid_runtime_input`/`invalid-value` at the second `activate`. FR-209-AC-7's lasso, whose loop is the `attempt(set)` self-loop at the instance-limited state after `activate(Tick)`, with `activate` enabled at every loop state and never taken, replays to `reproduced-with-evaluated-witness` under `max_live_instances` 1. Replay reads that `activate` as enabled, and it is in no fairness class (FR-212), so the loop is fair and is not refused as unfair. | Test (TC-1230) |
| FR-217-AC-9 | Over ADR-025 §10's `SB` under `sc`, with `constraint Edge using v on M::Cell at current { edge_value(self.v) }`, where `function edge_value using v(n: Integer): Boolean pure { 6 mod (1 - n) >= 0 }` has its body checked under `CheckMode::Kernel` and the Linked constraint calls it (FR-495-AC-3, FR-952), named by the request and §10's claim, the run settles `Violated` with cause `UndefinedEvaluation`: `Edge` holds at the initial state (both cells at 0) and is undefined at the first reached state with a cell at 1, so the counterexample is one store step (`Sx` or `Sy`) with `where.locus` naming `Edge` and cause `division-by-zero`. It replays through a request that selects no reduction to `reproduced-with-evaluated-witness` with that `UndefinedEvaluation` value. The same payload with its store removed, which ends at the initial state where `Edge` holds, and with `cause` changed to another reason, each settle `inconclusive`, `ReplayParity`. | Test (TC-662) |
| FR-217-AC-10 | A protocol counterexample replayed over a subject with an unbounded root refuses with the `requires-bound` refusal of FR-215's pre-check and runs no step, from source and from package bytes. | Test (TC-662) |
| FR-217-AC-11 | `read_protocol_counterexample` reads FSpec FR-433's protocol arm of the `formula` and `deadlock` kinds, returning the document as written with its subject (protocol, `over` reference, roles, capacities, `max_live_instances`), and refuses a member of another shape at its pointer (another kind at `/kind`, a transition of another alphabet at `<step>/transition/type`). `replay_protocol_wire` replays that wire over the checked item's own protocol subject: each step is found among the subject's own successors by its written transition, send record and post-state key, and the re-established trace, written back as the document, equals the supplied one. A protocol deadlock refutation of a subject with roles replays to the settlement `replay_protocol_trace_with_temporal_selections` gives the typed counterexample; a step whose post-state or transition differs refuses `invalid_runtime_input`/`invalid-value` at `/prefix/<i>/post_state` or `/prefix/<i>/transition`. | Test (TC-662) |
| FR-217-AC-12 | A finish step carries its pre-state instance summary as `recovery_summary` on the wrapper. The transition identity omits it. Reading a missing or misplaced summary fails at its member. The native prefix and counterexample replay require the supplied value to match the original pre-state. | Test |
| FR-217-AC-13 | A genuine protocol deadlock after a replicated-role attempt replays from source and from package bytes. Replacing only the typed attempt actor's role, or replacing its object with another admitted object without a live instance at that prefix, refuses `invalid_runtime_input`/`invalid-value` at the attempt on both routes. The role-only change gives the same rendered counterexample as the genuine witness. | Test |

## Dependencies

- ADR-027 §4.1 PX-1 and PX-2, §3.2 PD-4; ADR-018 §5 CX-2 and CX-3, §10
  DL-5.
- [FR-128](FR-128-replay-a-model-counterexample.md) (the replay rules this
  extends), [FR-098](FR-098-execute-a-replay-request.md),
  [FR-101](FR-101-explore-finite-models-with-canonical-order-and-the-fspec-sampler.md)
  (`replay`), [FR-126](FR-126-check-a-temporal-clause-over-every-behaviour-of-a-model.md)
  (the counterexample), FR-211, FR-212, FR-213, FR-215.
- FSpec owns the counterexample wire for protocol steps and blocked threads
  and their replay (ADR-027 QS-8): FSpec FR-433, over FR-331.

## References

- Owning ticket: Linear QSL-396. FSpec half: FSpec FR-433 (Linear STD-140).
