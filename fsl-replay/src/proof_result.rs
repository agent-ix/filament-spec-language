// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof adapters that depend on replay execution.
pub(crate) use fsl_replay_certificate_check::proof_result::plugin_read;
pub use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
pub use fsl_replay_base::result::terminal_data::{
    ExactRational, IncompleteCause, RetainedClauseSemanticIncomplete,
};
pub use fsl_replay_base::proof_result::{BoundsExploration, BoundsMethod, Certification, CertificationPolicy, DeclineCode, EnvelopeSourceRefusal, ExactBound, ExactEntry, ExactOrBounds, Extremum, FslOnlyCause, InconclusiveCause, InstanceBound, MemoryBound, MemoryBoundMember, NotStochasticState, PluginInconclusiveRefused, PluginResultRefusal, PremiseOutcome, ProofBasis, ProofRefusalCause, ProofResultRefusal, RecordWarnings, RecordedWarning, RecordedWarningView, RecordingObservationStorage, ReportedInconclusiveCause, RetainedLoadBufferingWarning, RetainedUncertifiedProof, RetainedWarningSource, SettlementBasis, SharedCertificateLocus, SpillStorageFailure, StaleIdentity, StatedInstanceBound, StatedMemoryBound, StatisticalRequestRefusal, SymmetryBrokenCause, SymmetryRefusal, TerminalRecordRefusal, TerminalValue, ToolFailure, TransferReason, UnavailabilityCause, ValueCheckUnsupported, ValueFault, WeakAccessFailure, read_backend_provider_envelope, read_backend_provider_envelope_with_diagnostics, read_plugin_cause_kind};
pub(crate) use fsl_replay_base::proof_result::{
assumption_witness, axes, bound_dimension, certificate_locus, certificate_refusals, certificate_rule, claim_forms, closed_form_outcome, cross_check_vocabulary, failed_step, native_prefix_refusal, plugin_refusal, proof_certificate, protocol_causes, protocol_evidence, protocol_key, refinement_values, scalar_agreement, settling, solver_basis, state_graph_record, verdict_label, vocabulary, warning_retention,
RecordWarning, child, first_undefined, name_order, CrossCheck, CrossCheckVerdict, PROOF_NOT_CERTIFIED_KIND, serialize_bounded_solver, shared_storage_bytes};
use certificate_locus::CertificateLocus;
use certificate_rule::CertificateRule;

#[cfg(test)]
pub(crate) use fsl_replay_base::proof_result::{
    tests, diagnostic_transport_tests, measured_encoded_bytes, read_proof_cap_fixtures,
    warning_retention_fixtures, CrossCheckRun,
};
#[cfg(test)]
use fsl_foundation::{BackendId, RequestIndex, ReductionKind};
#[cfg(test)]
use filament_exact::{CancelCause, NodeKey};
#[cfg(test)]
use filament_semantic_value::fairness::PropertyForm;
#[cfg(test)]
use crate::{ModelCheckLimit, SolverMethod, SolverHorizon};

#[cfg(test)]
#[path = "../../fsl-replay-base/src/proof_result/retention/retention_fixtures.rs"]
pub(crate) mod retention_fixtures;
pub use fsl_replay_settle::{BackendProviderSource, CrossCheckRefused, ProofResultEnvelope, TerminalRecord, TerminalRecordParts};
