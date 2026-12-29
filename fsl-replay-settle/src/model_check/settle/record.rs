// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stored model-check records. Settlement decisions remain in the parent.

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::SubjectTransition;
use fsl_foundation::budget::VerdictCancellation;
use ix_trace_rs::implements;

use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_base::model_check::outcome::RunStats;
use fsl_replay_base::proof_result::verdict_label::{
    CertificateChecker, Execution, ResultLabel, Truth,
};
use fsl_replay_base::proof_result::{
    InconclusiveCause, RecordWarnings, SettlementBasis, StatedInstanceBound, StatedMemoryBound,
    TerminalValue,
};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_base::result::wire::fairness::StrongFairnessHint;
use fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream;

/// One EN-1 item's terminal record (FR-127 Outputs). Only the settlement maps
/// of this crate construct one. `refuted` retains either the independently
/// reproduced counterexample or the native unchecked finding.
///
/// ```compile_fail,E0616
/// use fsl_replay_settle::model_check::settle::record::ModelCheckRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn relabel(mut record: ModelCheckRecord) { record.value = TerminalValue::Refuted; }
/// ```
///
/// ```compile_fail,E0616
/// use fsl_replay_settle::model_check::settle::record::ModelCheckRecord;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn substitute(mut record: ModelCheckRecord) { record.counterexample = None; }
/// ```
///
/// ```
/// use fsl_replay_settle::model_check::settle::record::ModelCheckRecord;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observe(record: &ModelCheckRecord) {
///     let _ = (record.value(), record.counterexample(), record.label());
/// }
/// ```
#[derive(Debug)]
#[non_exhaustive]
#[implements("FR-289-AC-3")]
pub struct ModelCheckRecord<T: SubjectTransition = ModelTransition, D = RecordedDiagnosticStream> {
    pub(crate) retained_metadata: Option<filament_exact::StorageLease>,
    /// Checked request and original decision, written only by settlement.
    pub(crate) transfer_context: Option<std::sync::Arc<crate::settling::TransferContext>>,
    /// Structured canonical refusal from the independent certificate checker.
    pub(crate) canonical_refusal: Option<fsl_foundation::diagnostic::EncodingRefusal>,
    /// The terminal value.
    pub(crate) value: TerminalValue,
    /// Its FSpec FR-360 label.
    pub(crate) label: ResultLabel,
    /// Its FSpec FR-243 basis.
    pub(crate) basis: SettlementBasis,
    /// The execution status.
    pub(crate) execution: Execution,
    /// The truth.
    pub(crate) truth: Truth,
    /// Producer display annotation, optionally naming its selected constraint.
    /// Checkers never read this annotation as claim or verdict evidence.
    pub method: String,
    /// The search horizon a V-5 record states.
    pub(crate) depth: Option<u64>,
    /// Each limit of the run with the value it used.
    pub(crate) limits: [(ModelCheckLimit, u64); 3],
    /// The counterexample a `refuted` record carries.
    pub(crate) counterexample: Option<Box<TemporalCounterexample<T>>>,
    /// The engine's concrete finding when independent replay was disabled.
    pub(crate) finding: Option<Box<TemporalCounterexample<T>>>,
    /// The strong constraints that would exclude a `refuted` liveness
    /// lasso (FR-133), each a warning diagnostic beside the counterexample.
    /// They are outside it, its replay identity and the obligation
    /// identity, and change no verdict.
    pub(crate) hints: Vec<StrongFairnessHint>,
    /// The warnings EN-1's pre-check raised (FR-226): each beside the
    /// value, outside the counterexample, its replay identity and the
    /// obligation identity, and changing no verdict.
    pub(crate) warnings: RecordWarnings,
    /// The independently owned diagnostic stream, when generated.
    /// Absence establishes neither completion nor route applicability.
    pub(crate) load_buffering_diagnostics: Option<D>,
    /// The native verdict-phase cancellation snapshot, before diagnostics.
    pub(crate) verdict_cancellation: Option<VerdictCancellation>,
    /// The memory bound the run used and whether it was reached (ADR-025
    /// MB-2, FR-225); `None` for a subject whose memory model has no bound,
    /// such as one under `sc`.
    pub(crate) memory_bound: Option<StatedMemoryBound>,
    /// The instance bound the run used and whether it was reached (ADR-027
    /// AE-4, FR-209); `None` for a protocol that does not activate `on each`
    /// and for a model subject.
    pub(crate) instance_bound: Option<StatedInstanceBound>,
    /// The run's exploration counts (FR-621 `exploration`); `None` for a
    /// record no explicit-state run produced.
    pub(crate) exploration: Option<RunStats>,
    /// The qualified-core checker that accepted the proof's certificate
    /// (FR-282), present exactly on a `proved` record whose certificate a
    /// core checker accepted.
    pub(crate) checker: Option<CertificateChecker>,
}

impl<T: SubjectTransition, D> ModelCheckRecord<T, D> {
    /// Move this report into its caller-reserved metadata allocation.
    #[doc(hidden)]
    pub fn into_retained_box(mut self, lease: filament_exact::StorageLease) -> Box<Self> {
        self.retained_metadata = Some(lease);
        Box::new(self)
    }

    /// Move only the diagnostic link, retaining this exact record's verdict,
    /// evidence and identity. Returning the previous field allocates nothing.
    #[implements("FR-226-AC-6", "FR-226-AC-16")]
    pub fn replace_diagnostics(&mut self, replacement: Option<D>) -> Option<D> {
        std::mem::replace(&mut self.load_buffering_diagnostics, replacement)
    }
    /// Consume the original canonical failure instead of cloning its native
    /// fields or giving a caller mutable access to this record.
    #[implements("FR-289-AC-3")]
    pub fn into_canonical(mut self) -> Result<Self, fsl_foundation::diagnostic::EncodingRefusal> {
        match self.canonical_refusal.take() {
            Some(original) => Err(original),
            None => Ok(self),
        }
    }
    /// Consume this owner into its original reproduced counterexample.
    /// The emptied record cannot subsequently be reused for terminal promotion.
    #[implements("FR-289-AC-3")]
    pub fn into_counterexample(self) -> Option<Box<TemporalCounterexample<T>>> {
        self.counterexample
    }
    /// Original canonical refusal, unchanged by output projection.
    pub fn canonical_refusal(&self) -> Option<&fsl_foundation::diagnostic::EncodingRefusal> {
        self.canonical_refusal.as_ref()
    }
    /// Borrow the native terminal value without exposing replacement.
    #[implements("FR-289-AC-3")]
    pub fn value(&self) -> &TerminalValue {
        &self.value
    }
    /// Stored result label.
    pub fn label(&self) -> ResultLabel {
        self.label
    }
    /// Stored settlement basis.
    pub fn basis(&self) -> SettlementBasis {
        self.basis
    }
    /// Stored execution status.
    pub fn execution(&self) -> Execution {
        self.execution
    }
    /// Stored truth.
    pub fn truth(&self) -> Truth {
        self.truth
    }
    /// Original method spelling.
    pub fn method(&self) -> &str {
        &self.method
    }
    /// Original search horizon.
    pub fn depth(&self) -> Option<u64> {
        self.depth
    }
    /// Original effective run ceilings.
    pub fn limits(&self) -> [(ModelCheckLimit, u64); 3] {
        self.limits
    }
    /// The independently reproduced candidate, without mutable evidence access.
    #[implements("FR-289-AC-3")]
    pub fn counterexample(&self) -> Option<&TemporalCounterexample<T>> {
        self.counterexample.as_deref()
    }
    /// The original typed finding from a run without independent replay.
    pub fn finding(&self) -> Option<&TemporalCounterexample<T>> {
        self.finding.as_deref()
    }
    /// Consume the original concrete result, whether the verifier replayed
    /// it or the producer supplied it as a native finding.
    pub fn into_counterexample_or_finding(self) -> Option<Box<TemporalCounterexample<T>>> {
        self.counterexample.or(self.finding)
    }
    /// Whether the independent checker or replay returned a decision.
    pub fn evidence_checked(&self) -> bool {
        self.checker.is_some()
            || self.counterexample.is_some()
            || matches!(
                self.value.native_value(),
                TerminalValue::Inconclusive(
                    InconclusiveCause::CertificateRejected { .. }
                        | InconclusiveCause::ReplayParity(_)
                )
            )
    }

    pub(super) fn with_finding(mut self, finding: Option<Box<TemporalCounterexample<T>>>) -> Self {
        self.finding = finding;
        self
    }
    /// Original strong fairness hints.
    pub fn hints(&self) -> &[StrongFairnessHint] {
        &self.hints
    }
    /// Original retained warning owner.
    pub fn warnings(&self) -> &RecordWarnings {
        &self.warnings
    }
    /// Original diagnostic stream, without taking its value from this owner.
    pub fn load_buffering_diagnostics(&self) -> Option<&D> {
        self.load_buffering_diagnostics.as_ref()
    }
    /// Original stated memory bound.
    pub fn memory_bound(&self) -> Option<StatedMemoryBound> {
        self.memory_bound
    }
    /// Original stated instance bound.
    pub fn instance_bound(&self) -> Option<StatedInstanceBound> {
        self.instance_bound
    }
    /// Original exploration counters.
    pub fn exploration(&self) -> Option<RunStats> {
        self.exploration
    }
    /// The checker that actually accepted the retained proof.
    pub fn checker(&self) -> Option<CertificateChecker> {
        self.checker
    }
}

/// Internal operations on [`ModelCheckRecord`] used by higher replay layers.
pub(crate) trait ModelCheckRecordExt<T: SubjectTransition, D>: Sized {
    /// Consume a settlement when only its terminal value remains relevant.
    fn into_value(self) -> TerminalValue;
}

impl<T: SubjectTransition, D> ModelCheckRecordExt<T, D> for ModelCheckRecord<T, D> {
    fn into_value(self) -> TerminalValue {
        self.value
    }
}

impl<T: SubjectTransition> ModelCheckRecord<T> {
    /// The request cancellation captured before late diagnostic work, when
    /// this settlement has a separate diagnostic phase.
    #[implements("FR-226-AC-13")]
    pub fn verdict_cancellation(&self) -> Option<VerdictCancellation> {
        self.verdict_cancellation
    }
}

/// Store the already decided settlement fields without deriving any member.
#[allow(
    clippy::too_many_arguments,
    reason = "Store the original record fields without a second parts representation"
)]
pub(crate) fn model_record_from_parts<T: SubjectTransition, D>(
    retained_metadata: Option<filament_exact::StorageLease>,
    canonical_refusal: Option<fsl_foundation::diagnostic::EncodingRefusal>,
    value: TerminalValue,
    label: ResultLabel,
    basis: SettlementBasis,
    execution: Execution,
    truth: Truth,
    method: String,
    depth: Option<u64>,
    limits: [(ModelCheckLimit, u64); 3],
    counterexample: Option<Box<TemporalCounterexample<T>>>,
    hints: Vec<StrongFairnessHint>,
    warnings: RecordWarnings,
    load_buffering_diagnostics: Option<D>,
    verdict_cancellation: Option<VerdictCancellation>,
    memory_bound: Option<StatedMemoryBound>,
    instance_bound: Option<StatedInstanceBound>,
    exploration: Option<RunStats>,
    checker: Option<CertificateChecker>,
    transfer_context: Option<std::sync::Arc<crate::settling::TransferContext>>,
) -> ModelCheckRecord<T, D> {
    ModelCheckRecord {
        retained_metadata,
        transfer_context,
        canonical_refusal,
        value,
        label,
        basis,
        execution,
        truth,
        method,
        depth,
        limits,
        counterexample,
        finding: None,
        hints,
        warnings,
        load_buffering_diagnostics,
        verdict_cancellation,
        memory_bound,
        instance_bound,
        exploration,
        checker,
    }
}

/// Read the stored snapshot without observing cancellation again.
pub(crate) fn model_record_cancellation<T: SubjectTransition, D>(
    record: &ModelCheckRecord<T, D>,
) -> Option<VerdictCancellation> {
    record.verdict_cancellation
}

/// Store the snapshot captured by the upper verdict boundary.
#[implements("FR-226-AC-13")]
pub(crate) fn store_model_record_cancellation<T: SubjectTransition, D>(
    record: &mut ModelCheckRecord<T, D>,
    snapshot: Option<VerdictCancellation>,
) {
    record.verdict_cancellation = snapshot;
}
