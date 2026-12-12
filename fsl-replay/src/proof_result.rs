// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof adapters that depend on replay execution.
pub(crate) mod cross_check;
pub(crate) mod plugin;
pub(crate) use fsl_replay_certificate_check::proof_result::plugin_read;
pub(crate) mod plugin_replay;
pub(crate) mod settlement;
pub use fsl_replay_base::proof_result::{AppliedReduction, BackendProviderSource, BoundsExploration, BoundsMethod, Certification, CertificationPolicy, CrossCheckRefused, DeclineCode, EnvelopeSourceRefusal, ExactBound, ExactEntry, ExactOrBounds, ExactRational, Extremum, FslOnlyCause, IncompleteCause, InconclusiveCause, InstanceBound, MemoryBound, MemoryBoundMember, NotStochasticState, PluginInconclusiveRefused, PluginResultRefusal, PremiseOutcome, ProofBasis, ProofRefusalCause, ProofResultEnvelope, ProofResultRefusal, Proviso, RecordWarnings, RecordedWarning, RecordedWarningView, RecordingObservationStorage, ReportedInconclusiveCause, RetainedClauseSemanticIncomplete, RetainedLoadBufferingWarning, RetainedUncertifiedProof, RetainedWarningSource, SettlementBasis, SharedCertificateLocus, SpillStorageFailure, StaleIdentity, StatedInstanceBound, StatedMemoryBound, StatisticalRequestRefusal, SymmetryBrokenCause, SymmetryRefusal, TerminalRecord, TerminalRecordParts, TerminalRecordRefusal, TerminalValue, ToolFailure, TransferReason, UnavailabilityCause, ValueCheckUnsupported, ValueFault, WeakAccessFailure, read_backend_provider_envelope, read_backend_provider_envelope_with_diagnostics, read_plugin_cause_kind};
pub(crate) use fsl_replay_base::proof_result::{
assumption_witness, axes, bound_dimension, certificate_locus, certificate_refusals, certificate_rule, claim_forms, closed_form_outcome, cross_check_vocabulary, failed_step, graph_replay_values, native_prefix_refusal, plugin_refusal, proof_certificate, protocol_causes, protocol_evidence, protocol_key, refinement_values, scalar_agreement, settling, solver_basis, state_graph_certificate, state_graph_record, verdict_label, vocabulary, warning_retention,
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
