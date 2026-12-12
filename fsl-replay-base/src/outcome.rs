// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared outcome data, independent of document assembly and settlement.

pub mod accounting;
pub mod attempt_outcome;
pub mod call_record;
pub mod call_site_refusal;
pub mod counterexample;
pub mod diagnostic;
pub mod engine;
pub mod front_end_refusal;
pub mod front_end_values;
pub mod hint;
pub mod label;
pub mod locus;
pub mod recording;
pub mod recording_header;
pub mod recording_vocabulary;
pub mod schema;
pub mod spine_stage;
pub mod statistical_wire;
pub mod unspelled;
pub mod wire_values;

pub use attempt_outcome::ConformanceAttemptOutcomeOutput;
pub(crate) use counterexample::ProtocolWireKind;
pub use counterexample::{
    read_protocol_step, read_protocol_step_owned, read_protocol_step_owned_with_budget,
    CounterexampleWireError, ProtocolWireStep, TemporalCounterexampleReadRefusal,
};
pub use diagnostic::{OutcomeDiagnostic, RecordingDiagnostic, RecordingDocumentDiagnostics, native_allocation_details};
pub(crate) use counterexample::{task_source_transition_wire, binding_wire};
pub use label::{undefined_reason, ItemLabel, ResultLimit, Stop, OUTCOME_SCHEMA_1};
pub use locus::{OutcomeLocus, WireLocus};
pub use recording::read_recording_result_entry;
pub use recording_vocabulary::{
    ConformanceClosureOutput, ConformanceGlobalOutput, ConformanceInstanceRecoveryOutput,
    ConformanceMessageBoundOutput, ConformanceObligationOutput, ConformanceProjectionOutput,
    ConformanceRecordingIdentity, ConformanceRecoveryOutcome, ConformanceReplayOutput, NoPrefix,
    OutcomeReadError, ProtocolConformanceFrame, PublishedGlobal, PublishedPrefix,
    PublishedRecording, RecordingConformanceOutput, RecordingResultCause,
};
pub use statistical_wire::statistical_verdict_wire;
pub use unspelled::UnspelledMember;
pub use wire_values::{StateGraphInstance, TaskTransitionWire};

#[cfg(test)]
mod selection_pair_tests {
    use super::diagnostic::OutcomeDiagnostic;
    use super::hint;
    use ix_trace_rs::trace;

    include!("outcome_selection_pair_test.rs");
}
