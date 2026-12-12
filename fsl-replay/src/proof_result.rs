// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof adapters that depend on replay execution.
pub(crate) mod cross_check;
pub(crate) mod plugin;
pub(crate) use fsl_replay_certificate_check::proof_result::plugin_read;
pub(crate) mod plugin_replay;
pub(crate) mod settlement;
use certificate_locus::CertificateLocus;
use certificate_rule::CertificateRule;
pub use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
pub(crate) use fsl_replay_base::proof_result::{
    assumption_witness, axes, bound_dimension, certificate_locus, certificate_refusals,
    certificate_rule, child, claim_forms, closed_form_outcome, cross_check_vocabulary, failed_step,
    first_undefined, name_order, native_prefix_refusal, plugin_refusal, proof_certificate,
    protocol_causes, protocol_evidence, protocol_key, refinement_values, scalar_agreement,
    serialize_bounded_solver, settling, shared_storage_bytes, solver_basis, state_graph_record,
    verdict_label, vocabulary, warning_retention, CrossCheck, CrossCheckVerdict, RecordWarning,
    PROOF_NOT_CERTIFIED_KIND,
};
pub use fsl_replay_base::proof_result::{
    read_backend_provider_envelope, read_backend_provider_envelope_with_diagnostics,
    read_plugin_cause_kind, BackendProviderSource, BoundsExploration, BoundsMethod, Certification,
    CertificationPolicy, CrossCheckRefused, DeclineCode, EnvelopeSourceRefusal, ExactBound,
    ExactEntry, ExactOrBounds, Extremum, FslOnlyCause, InconclusiveCause, InstanceBound,
    MemoryBound, MemoryBoundMember, NotStochasticState, PluginInconclusiveRefused,
    PluginResultRefusal, PremiseOutcome, ProofBasis, ProofRefusalCause, ProofResultEnvelope,
    ProofResultRefusal, RecordWarnings, RecordedWarning, RecordedWarningView,
    RecordingObservationStorage, ReportedInconclusiveCause, RetainedLoadBufferingWarning,
    RetainedUncertifiedProof, RetainedWarningSource, SettlementBasis, SharedCertificateLocus,
    SpillStorageFailure, StaleIdentity, StatedInstanceBound, StatedMemoryBound,
    StatisticalRequestRefusal, SymmetryBrokenCause, SymmetryRefusal, TerminalRecord,
    TerminalRecordParts, TerminalRecordRefusal, TerminalValue, ToolFailure, TransferReason,
    UnavailabilityCause, ValueCheckUnsupported, ValueFault, WeakAccessFailure,
};
pub use fsl_replay_base::result::terminal_data::{
    ExactRational, IncompleteCause, RetainedClauseSemanticIncomplete,
};

#[cfg(test)]
use crate::{ModelCheckLimit, SolverHorizon, SolverMethod};
#[cfg(test)]
use filament_exact::{CancelCause, NodeKey};
#[cfg(test)]
use filament_semantic_value::fairness::PropertyForm;
#[cfg(test)]
use fsl_foundation::{BackendId, ReductionKind, RequestIndex};
#[cfg(test)]
pub(crate) use fsl_replay_base::proof_result::{
    diagnostic_transport_tests, measured_encoded_bytes, read_proof_cap_fixtures, tests,
    warning_retention_fixtures, CrossCheckRun,
};

#[cfg(test)]
#[path = "../../fsl-replay-base/src/proof_result/retention/retention_fixtures.rs"]
pub(crate) mod retention_fixtures;
