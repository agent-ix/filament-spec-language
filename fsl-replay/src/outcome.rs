// SPDX-License-Identifier: AGPL-3.0-or-later
//! The established outcome paths of the replay facade.

pub mod accounting {
    pub use fsl_replay_base::outcome::accounting::{
        AccountingCompositionReadError, AccountingCount, AccountingDiagnostics, AccountingError,
        AccountingMethod, AccountingReadError, AccountingRecord, AccountingSeed,
        AccountingSettlement, AccountingWithDiagnostics, BackendTool, EmptyToolMember,
        FingerprintAccounting, ItemAccounting,
    };
}

pub mod recording_accounting {
    pub use fsl_replay_settle::recording_accounting::{
        RecordedRecordingAccounting, RecordingAccountingStorage,
    };
}

pub use fsl_replay_base::outcome::{engine, hint};
pub use fsl_replay_base::outcome::diagnostic::{
    native_allocation_details, ItemDiagnostic, OutcomeDiagnostic, RecordingDiagnostic,
    RecordingDocumentDiagnostics,
};
pub use fsl_replay_base::outcome::label::{
    undefined_reason, ItemLabel, Operation, ResultLimit, Stop, OUTCOME_FORMAT, OUTCOME_SCHEMA_1,
};
pub(crate) use fsl_replay_base::outcome::locus;
pub use self::locus::{DocumentObjectLocus, OutcomeLocus, WireLocus, WireNode};
use fsl_replay_base::outcome::locus::hex_bytes;
pub(crate) use locus::snapshot_admission_locus;
pub(crate) use fsl_replay_base::statistical::wire as statistical_wire;
pub use self::statistical_wire::statistical_verdict_wire;
pub(crate) use fsl_replay_base::outcome::wire_values;
pub use self::wire_values::{StateGraphInstance, TaskTransitionWire};

use filament_semantic_value::catalog::CatalogCoded;
use fsl_replay_base::outcome::attempt_outcome;
pub use attempt_outcome::ConformanceAttemptOutcomeOutput;
use fsl_replay_base::outcome::recording;
pub(crate) use fsl_replay_base::outcome::recording_vocabulary;
pub use recording_vocabulary::{
    ConformanceClosureOutput, ConformanceGlobalOutput, ConformanceInstanceRecoveryOutput,
    ConformanceMessageBoundOutput, ConformanceObligationOutput, ConformanceProjectionOutput,
    ConformanceRecordingIdentity, ConformanceRecoveryOutcome, ConformanceReplayOutput, NoPrefix,
    OutcomeReadError, ProtocolConformanceFrame, PublishedGlobal, PublishedPrefix,
    PublishedRecording, RecordingConformanceOutput, RecordingResultCause,
};
pub use fsl_replay_base::outcome::recording::read_recording_result_entry;
pub use fsl_replay_base::outcome::unspelled::UnspelledMember;
pub use fsl_replay_base::outcome::counterexample::{
    assignments_wire, assignments_wire_with_enum_members, graph_evidence_wire,
    graph_evidence_wire_for_parameters, graph_undefined_occurrence, hyper_counterexample_wire,
    package_graph_undefined_occurrence, probabilistic_undefined_wire, probabilistic_wire,
    protocol_temporal_wire, read_model_counterexample_wire, read_protocol_counterexample,
    read_protocol_step, read_protocol_step_owned, read_task_temporal_counterexample,
    read_task_temporal_document, read_temporal_counterexample, read_temporal_counterexample_in,
    replay_model_trace_document, state_key_wire,
    task_product_transition_wire, task_source_transition_wire, task_temporal_wire,
    task_temporal_wire_with_queue_growth, task_transition_wire, temporal_wire,
    temporal_wire_from_initial, test_trace_wire, CounterexampleWireError, ModelCounterexampleWire,
    ProbabilisticValueSchema, ProtocolCounterexampleWire, ProtocolSubjectRead, ProtocolWire,
    ProtocolWireStep, ReadCounterexample, TaskProductCounterexampleDocument,
    TemporalCounterexampleReadRefusal, TraceAlphabet,
};
pub use fsl_replay_base::statistical::wire::{
    sampled_witness_wire, SampledSpelling, WitnessDeclarations,
};
pub use fsl_replay_base::proof_result::RecordingObservationStorage;
pub use fsl_replay_certificate_check::certificate::task_product::{
    replay_task_product_trace, TaskProductTraceReplayRefusal,
};
pub use fsl_replay_spine::spine::{read_outcome_diagnostics, OutcomeDiagnosticRead};
pub use fsl_replay_outcome::outcome::{
    certificate_identity_wire, claim_locus_wire, move_load_buffering_diagnostics_to_outcome,
    omitted_witnesses, read_outcome_document, read_outcome_document_bounded,
    read_outcome_document_owned, read_outcome_document_with_diagnostics,
    CertificateIdentityWireError, ClauseRunNotAnItem, ConformancePrefixOutput, ExecuteResult,
    FormatOutcomeRefusal, GenerateArtifact, GenerateArtifactData, GenerateItemRecord,
    GenerateItemResult, GenerateOutcomeItem, GenerateSourceMapEntry, GenerateTarget,
    HybridDisagreementType, ItemCause, OmittedWitness, OutcomeDocument, OutcomeDocumentRead,
    OutcomeItem, OutcomeItemError, OutcomeStage, ParityReason, ProjectedDiagnosticEncoding,
    ProtocolConformanceOutput, RecordingDiagnosticStorage, RecordingDocumentDiagnosticLocation,
    RecordingDocumentDiagnosticStorage, RecordingFailureStorage, RecordingHeaderStorage,
    RefinementReplayOutput, RefinementReplayTarget, ResultValue, SharedConformancePrefixOutput,
    SharedRecordingOutput, WithholdConformanceProofs,
};
