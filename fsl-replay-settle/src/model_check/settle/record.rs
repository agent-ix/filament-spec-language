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
    RecordWarnings, SettlementBasis, StatedInstanceBound, StatedMemoryBound, TerminalValue,
};
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};
use fsl_replay_base::result::wire::fairness::StrongFairnessHint;
use fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream;

/// One EN-1 item's terminal record (FR-127 Outputs). Only the settlement maps
/// of this crate construct one, so a `refuted` record always came from a
/// reproduced replay.
#[derive(Debug)]
#[non_exhaustive]
pub struct ModelCheckRecord<T: SubjectTransition = ModelTransition, D = RecordedDiagnosticStream> {
    /// Checked request and original decision, written only by settlement.
    pub(crate) transfer_context: Option<
        std::sync::Arc<
            fsl_replay_base::proof_result::transfer_context::TransferContext<
                crate::settling::Authority,
            >,
        >,
    >,
    /// Structured canonical refusal from the independent certificate checker.
    pub canonical_refusal: Option<fsl_foundation::diagnostic::EncodingRefusal>,
    /// The terminal value.
    pub value: TerminalValue,
    /// Its FSpec FR-360 label.
    pub label: ResultLabel,
    /// Its FSpec FR-243 basis.
    pub basis: SettlementBasis,
    /// The execution status.
    pub execution: Execution,
    /// The truth.
    pub truth: Truth,
    /// The settlement method, optionally naming the selected state constraint.
    pub method: String,
    /// The search horizon a V-5 record states.
    pub depth: Option<u64>,
    /// Each limit of the run with the value it used.
    pub limits: [(ModelCheckLimit, u64); 3],
    /// The limit the run reached, when one stopped it.
    pub limit_reached: Option<ReachedLimit>,
    /// The counterexample a `refuted` record carries.
    pub counterexample: Option<Box<TemporalCounterexample<T>>>,
    /// The strong constraints that would exclude a `refuted` liveness
    /// lasso (FR-133), each a warning diagnostic beside the counterexample.
    /// They are outside it, its replay identity and the obligation
    /// identity, and change no verdict.
    pub hints: Vec<StrongFairnessHint>,
    /// The warnings EN-1's pre-check raised (FR-226): each beside the
    /// value, outside the counterexample, its replay identity and the
    /// obligation identity, and changing no verdict.
    pub warnings: RecordWarnings,
    /// The independently owned diagnostic stream, when generated.
    /// Absence establishes neither completion nor route applicability.
    pub load_buffering_diagnostics: Option<D>,
    /// The native verdict-phase cancellation snapshot, before diagnostics.
    pub(crate) verdict_cancellation: Option<VerdictCancellation>,
    /// The memory bound the run used and whether it was reached (ADR-025
    /// MB-2, FR-225); `None` for a subject whose memory model has no bound,
    /// such as one under `sc`.
    pub memory_bound: Option<StatedMemoryBound>,
    /// The instance bound the run used and whether it was reached (ADR-027
    /// AE-4, FR-209); `None` for a protocol that does not activate `on each`
    /// and for a model subject.
    pub instance_bound: Option<StatedInstanceBound>,
    /// The run's exploration counts (FR-621 `exploration`); `None` for a
    /// record no explicit-state run produced.
    pub exploration: Option<RunStats>,
    /// The qualified-core checker that accepted the proof's certificate
    /// (FR-282), present exactly on a `proved` record whose certificate a
    /// core checker accepted.
    pub checker: Option<CertificateChecker>,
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
    canonical_refusal: Option<fsl_foundation::diagnostic::EncodingRefusal>,
    value: TerminalValue,
    label: ResultLabel,
    basis: SettlementBasis,
    execution: Execution,
    truth: Truth,
    method: String,
    depth: Option<u64>,
    limits: [(ModelCheckLimit, u64); 3],
    limit_reached: Option<ReachedLimit>,
    counterexample: Option<Box<TemporalCounterexample<T>>>,
    hints: Vec<StrongFairnessHint>,
    warnings: RecordWarnings,
    load_buffering_diagnostics: Option<D>,
    verdict_cancellation: Option<VerdictCancellation>,
    memory_bound: Option<StatedMemoryBound>,
    instance_bound: Option<StatedInstanceBound>,
    exploration: Option<RunStats>,
    checker: Option<CertificateChecker>,
    transfer_context: Option<
        std::sync::Arc<
            fsl_replay_base::proof_result::transfer_context::TransferContext<
                crate::settling::Authority,
            >,
        >,
    >,
) -> ModelCheckRecord<T, D> {
    ModelCheckRecord {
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
        limit_reached,
        counterexample,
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
