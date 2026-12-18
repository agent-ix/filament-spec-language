// SPDX-License-Identifier: AGPL-3.0-or-later
//! Proof adapters that depend on replay execution.
pub use fsl_replay_base::model_check::outcome::{AppliedReduction, Proviso};
pub(crate) use fsl_replay_base::proof_result::{
    axes, bound_dimension, certificate_locus, certificate_refusals, claim_forms,
    closed_form_outcome, cross_check_vocabulary, native_prefix_refusal, proof_certificate,
    refinement_values, scalar_agreement, solver_basis, verdict_label, warning_retention,
};
pub use fsl_replay_base::proof_result::{
    read_backend_provider_envelope, read_backend_provider_envelope_with_diagnostics,
    read_plugin_cause_kind, BoundsExploration, BoundsMethod, Certification, CertificationPolicy,
    DeclineCode, EnvelopeSourceRefusal, ExactBound, ExactEntry, ExactOrBounds, Extremum,
    FslOnlyCause, InconclusiveCause, InstanceBound, MemoryBound, MemoryBoundMember,
    NotStochasticState, PluginInconclusiveRefused, PluginResultRefusal, PremiseOutcome, ProofBasis,
    ProofRefusalCause, ProofResultRefusal, RecordWarnings, RecordedWarning, RecordedWarningView,
    ReportedInconclusiveCause, RetainedUncertifiedProof, RetainedWarningSource, SettlementBasis,
    SharedCertificateLocus, SpillStorageFailure, StaleIdentity, StatedInstanceBound,
    StatedMemoryBound, StatisticalRequestRefusal, SymmetryBrokenCause, SymmetryRefusal,
    TerminalRecordRefusal, TerminalValue, ToolFailure, TransferReason, UnavailabilityCause,
    ValueCheckUnsupported, ValueFault, WeakAccessFailure,
};
pub use fsl_replay_base::result::terminal_data::{ExactRational, IncompleteCause};
pub(crate) use fsl_replay_certificate_check::proof_result::plugin_read;

pub use fsl_replay_settle::{
    BackendProviderSource, CrossCheckRefused, ProofResultEnvelope, TerminalRecord,
    TerminalRecordParts,
};
