// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared outcome data, independent of document assembly and settlement.

pub mod accounting;
mod attempt_outcome;
pub(crate) mod call_record;
pub(crate) mod call_site_refusal;
pub(crate) mod counterexample;
pub(crate) mod diagnostic;
pub mod engine;
pub(crate) mod front_end_refusal;
pub(crate) mod front_end_values;
pub mod hint;
pub(crate) mod label;
pub(crate) mod locus;
mod recording;
mod recording_header;
pub(crate) mod recording_vocabulary;
mod schema;
pub(crate) mod spine_stage;
pub(crate) mod statistical_wire;
mod unspelled;
pub(crate) mod wire_values;

pub use attempt_outcome::ConformanceAttemptOutcomeOutput;
pub(crate) use counterexample::ProtocolWireKind;
pub use counterexample::{
    read_protocol_step, read_protocol_step_owned, read_protocol_step_owned_with_budget,
    CounterexampleWireError, ProtocolWireStep, TemporalCounterexampleReadRefusal,
};
pub use diagnostic::OutcomeDiagnostic;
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
