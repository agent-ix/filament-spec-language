---
id: FR-991
title: "Publish in-process replay of a global-conformance counterexample"
type: FR
relationships:
  - target: ix://agent-ix/filament-spec-language/US-024
    type: implements
  - target: ix://agent-ix/filament-spec-language/FR-896
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-895
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-217
    type: depends_on
  - target: ix://agent-ix/filament-spec-language/FR-990
    type: depends_on
  - target: ix://agent-ix/filament-specification/FR-433
    type: implements
  - target: ix://agent-ix/filament-specification/FR-059
    type: depends_on
---
# FR-991: Publish in-process replay of a global-conformance counterexample

## Description

With the explicit `test-support` feature, `fsl-analyze` SHALL expose in
`fsl_analyze::protocol_analysis::conformance` a diagnostic function that replays the
counterexample of a refuted `global-conformance` result (FR-990) in
process. The function starts from the original checked selection a library
already holds, and needs no source text and no `ReplayRequestWire`. It is the same
replay the engine runs before it settles `refuted`, so a library that
carries FSL's result can confirm the refutation without recompiling the
unit.

`replay_counterexample` and `ConformanceReplaySelection` SHALL be absent
from the ordinary default library interface. Same-crate tests may use the
same diagnostic entry under `cfg(test)`. The evidence and observation
carriers `ConformanceCounterexample`, `ConformanceReplay` and
`ConformanceReplayRefusal` retain their existing public visibility.

```rust
pub fn replay_counterexample(
    selection: ConformanceReplaySelection<'_, '_, '_>,
    counterexample: &ConformanceCounterexample,
) -> Result<ConformanceReplay, ConformanceReplayRefusal>;

pub enum ConformanceReplaySelection<'a, 'p, 'r> {
    /// The existing independent checker's original global claim and resources.
    Protocol(&'a fsl_replay::GlobalConformanceRequest<'p, 'r>),
    /// The existing native recording selection and original resources.
    Recording {
        subject: &'a fsl_eval::model_subject::ProtocolSubject<'p>,
        limits: fsl_replay::ReplayLimits,
        cancel: &'a fsl_replay::Cancel,
        selected_execution_instance: Option<&'a fsl_foundation::WorkflowInstanceKey>,
        selected_workflow_bindings: Option<&'a
            fsl_analyze::protocol_analysis::recording_workflow_bindings::RecordingWorkflowBindings>,
    },
}

pub enum ConformanceCounterexample {
    /// Over every behaviour: FSpec FR-433's protocol counterexample.
    Protocol(Box<fsl_replay::TemporalCounterexample<fsl_eval::simulation::protocol::ProtocolTransition>>),
    /// Over a recording: the retained FSpec FR-737 recording document's bytes
    /// and the deciding observation's index in its observations array.
    /// None applies only to FR-895's eligible closed-absence decision.
    /// The deciding node is the actual checked obligated target.
    Recording {
        recording: Vec<u8>,
        trace_position: Option<usize>,
        deciding_node: filament_exact::NodeKey,
    },
}

pub enum ConformanceReplay {
    /// `reproduced-with-evaluated-witness`.
    Reproduced,
    /// `inconclusive`, cause `replay-parity`, naming what differed.
    ReplayParity { detail: String },
}

pub struct ConformanceReplayRefusal { /* private fields */ }
impl ConformanceReplayRefusal {
    /// The FSpec catalog code, e.g. `invalid_runtime_input`.
    pub fn code(&self) -> filament_semantic_value::catalog::CatalogCode;
    /// The catalog cause, e.g. `invalid-value` or `missing-name`.
    pub fn cause(&self) -> &str;
    /// The step or observation index the refusal names, when it names one.
    pub fn position(&self) -> Option<usize>;
}
```

For recording replay, `subject` is the subject `protocol_subject` (FR-205)
builds from the package. For a checked handoff, that package is `CompiledHandoff::checked()`
and `CompiledHandoff::packages()` (FR-992), together with the item's role
bindings, memory selection, initial states and universes. `limits` are the
replay run's limits, and `cancel` stops it.

For protocol replay, the existing checker-owned `GlobalConformanceRequest`
is the sole authority for the checked owner, actual global claim, role and
capacity bindings, ordered initial scope, memory selection, bounds,
identity and reference resources, and cancellation. The former producer
`ProtocolSubject` plus byte limit did not carry that complete selection.
The public data signature therefore changes to the closed selection sum;
it supplies no default, replacement ledger, callback or source-text fallback.
The recording alternative retains its existing selection, semantics and
resource handling. A selection for the other evidence form is refused.

### Contract

- **Over every behaviour.** The function builds the subject's protocol
  system under the counterexample's resolved memory models and
  `max_live_instances`, and re-executes the counterexample by FSpec FR-433's
  replay rules 1 to 6, through the re-execution FR-217 uses. Agreement
  returns `Reproduced`. For the separately admitted global-conformance
  selection, pending-at-Finish evidence is a `Deadlock` carrier with no lasso,
  no final delay and an empty blocked list. After independently re-executing
  its prefix, the checker must find an exactly-once-premise delivery still
  pending and an enabled Finish at that endpoint. This global pending rule
  precedes the ordinary deadlock terminal comparison; it does not classify
  that enabled-Finish state as deadlocked. A nonempty blocked list for that
  pending endpoint returns `ReplayParity`.

  Every other deadlock carrier follows the ordinary rule: an enabled step at
  its last state, an
  intended state, a different blocked list, or a formula that holds at
  `trace_position` returns `ReplayParity`. A step that is not enabled, a loop
  that does not close, an unfair lasso, or a wire-shape defect is a refusal,
  as FR-433 states. An ordinary deadlock selection cannot enter the global
  pending rule. A malformed send record or an untimed prefix delay retains
  its actual step index in the refusal; an untimed final delay retains no
  step index.
- **Over a recording.** The function admits the recording against the
  subject's protocol as FR-895 admits it. It then assesses the observations
  in the supplied retained causal scope by FR-895's obligations. The required
  `deciding_node` is compared structurally with the actual checked deciding
  target while the original checked protocol remains available; it is never
  inferred from a result label or an absent position. A different target
  returns `ReplayParity`, for both observation-decided and eligible
  closed-absence decisions. The native producer retains the actual deciding
  key through its original funded owner before constructing this carrier;
  a caller-supplied key establishes no original native authority. With
  `trace_position: Some(i)`, `i` is the deciding observation's array index
  in that supplied recording, not its causal rank or an index into another
  recording. The replay returns `Reproduced` when that prefix violates an
  obligation at that actual deciding observation and no earlier observation
  does, and `ReplayParity` otherwise. Projected local-order, correlation,
  lifecycle and any supplied existing selection/workflow observation indices
  all use the same compact array scope; checked and native transition
  identities remain unchanged, as FR-895-AC-61 and FSpec FR-351-AC-12 state.

  With `trace_position: None`, replay returns `Reproduced` only for FR-895's
  actual eligible closed-absence decision with no deciding observation: it
  checks the declared missing obligation, its `missing` cause, empty witness,
  actual checked obligated target and the closing evidence required by that
  obligation. Missing Finish retains its declared target and complete closure
  scope; missing window-clock evidence follows its own closed-recording rule
  without importing the Finish prerequisite. An open absence remains pending,
  and an actual evaluated reading or observation-decided violation retains
  its real `Some(i)`. A `refuted` label plus `None` alone never establishes
  agreement. A valid admitted recording with different decisive evidence
  returns `ReplayParity`; an admission defect is a refusal with FR-895's
  code and cause.

  Public raw replay reads only the supplied recording's index scope and
  acquires no original-source authority from supplied metadata. The original
  assessment's positions and published obligation witness/attempt indices stay
  in the original recording's scope; only the original contextual reader
  verifies their translation using its actual privately retained kept-index
  association. No public index-map field, sparse array, whole-recording
  fallback, default position, invented root or partial witness supplies a
  missing association or decisive component.
- **The refusal carries its code.** Every refusal of the protocol system's
  build, of admission, and of replay is a `ConformanceReplayRefusal` with
  the FSpec catalog code and cause that the `analyze` item of the same
  failure reports. Its `position` is the index that the failure names. A
  library therefore maps an engine refusal to its own disposition by code,
  never by message text.
- **Determinism and isolation.** The function reads no engine state and no
  file. Two counterexamples that differ but are both valid for one item
  both return `Reproduced`. Replaying the same inputs twice gives equal
  results.
- **Agreement with the engine.** The `replay` member of a refuted
  `global-conformance` item is this function's result over that item's
  counterexample and subject.

### Decision: replay from the subject, not from source

A library that consumes FSL's protocol analysis holds the checked package
and the subject built from it, and not the request wire with source text
that `replay_protocol_trace_with_temporal_selections` recompiles from. Without an in-process entry,
such a library cannot confirm a `refuted` result. It has to either trust the
label or redo FSL's replay itself. Realizability already replays from its
subject in process. Global conformance uses the same shape, with one enum
for its two counterexample forms, because FR-896 gives the claim one
meaning and two evidence sources. Publishing the refusal's catalog code
makes FSL's refusal readable outside the crate in the form the `analyze`
item reports it.

## Acceptance Criteria

| ID | Criteria | Verification |
| --- | --- | --- |
| FR-991-AC-1 | With `test-support`, `fsl_analyze::protocol_analysis::conformance` exposes `replay_counterexample` and `ConformanceReplaySelection` with the signatures above; a default external client cannot name either. `ConformanceCounterexample`, `ConformanceReplay` and `ConformanceReplayRefusal` retain their public visibility, including the boxed Protocol evidence. | Test (TC-2802) + API contract |
| FR-991-AC-2 | The deadlock counterexample of the order fixture without its `receive` (FR-896-AC-2) replays to `Reproduced` over the subject built from that fixture's checked package, with no source text supplied. The item's `replay` member reports the same result. | Test (TC-2802) |
| FR-991-AC-3 | The same counterexample with its last step's transition identity changed is refused, `code()` `invalid_runtime_input`, `cause()` `invalid-value` and `position()` that step's index. With an extra step appended that is enabled at the deadlock state, it returns `ReplayParity`. | Test (TC-2802) |
| FR-991-AC-4 | FR-895-AC-5's recording, supplied by the caller as the retained recording (assessment declines it and publishes no counterexample), with `trace_position: Some(i)` at the unexpected `Tell` send's actual array index, returns `Reproduced`. With `Some(i)` one earlier it returns `ReplayParity`. FR-895-AC-61's compact/permuted recording controls reproduce at compact array positions 1 and 0 respectively, rejecting original-index or causal-rank substitutions without acquiring original authority from caller metadata. FR-895-AC-60's eligible closed-absence controls reproduce with None only after checking the actual declared missing obligation, checked target and its own closing prerequisites; open absence or refuted-plus-None with different decisive evidence does not reproduce, and actual evaluated readings retain Some(i). Replacing the required deciding_node with a different admitted checked node returns ReplayParity for both Some(i) and eligible None, including same-refuted-label controls; labels and position absence do not substitute for this identity check. A recording naming the undeclared role `Courier` is refused `invalid_runtime_input`, cause `missing-name`. | Test (TC-2803) |
| FR-991-AC-5 | Protocol replay accepts only the existing independent checker's global-conformance request data, binds its actual checked owner, claim, ordered initial scope and original resources, and reproduces genuine source-owner and admitted-package global counterexamples without source text. Foreign owner, claim, instance or evidence-form selections cannot reproduce. Original cancellation and typed native ceiling/ledger denials remain available without becoming parity; recording AC-4 controls retain their original resources and behavior. | Test + API contract |

The every-behaviour replay SHALL be performed by the independent checker
against this checked subject and the actual global-conformance obligation,
including FR-896's pending exactly-once delivery at Finish. The public
entry uses the concrete selection sum above and requires no source text. An ordinary
deadlock selection cannot acquire the global-conformance rule by sharing
the protocol occurrence. Cancellation and native refusal code, cause and
position remain those of the original invocation.

## Dependencies

- [FR-896](FR-896-decide-a-global-conformance-claim-over-the-protocol-system-or-a-recording.md)
  and [FR-990](FR-990-report-per-obligation-and-global-conformance-results.md):
  the claim and the result whose counterexample this replays.
- [FR-895](FR-895-assess-a-recorded-protocol-execution-against-its-obligations.md):
  admission and obligations over a recording.
- [FR-217](FR-217-replay-a-protocol-counterexample.md): counterexample
  re-execution.
- [FR-992](FR-992-publish-the-source-provision-of-a-compiled-handoff.md):
  the package a handoff library builds the subject from.
- FSpec FR-433 and FR-059.
