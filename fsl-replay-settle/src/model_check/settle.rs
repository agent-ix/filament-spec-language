// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-127 (ADR-018 V-1, V-4 to V-7, LA-3): the one settlement map from an
//! EN-1 outcome to an FSpec FR-331 terminal record.
//!
//! A `Violated` outcome settles `refuted` only when the independent replay
//! (ADR-018 SM-7) reproduces it against the original checked request.
//! The caller supplies replay acquisition data. A `Holds` outcome settles only through the core's own checker of
//! its closure or component certificate, [`check_closure`] or
//! [`check_components`], which the map runs itself on the outcome's
//! certificate (ADR-018 PC-3, PC-4): accepted is
//! `Proved{basis, Certified}`, unchecked proof steps are
//! `Proved{basis, Uncertified}`, rejected is
//! `Inconclusive(CertificateRejected{rule, at})`, and a stopped check is
//! `Incomplete` with its exact limit or cancellation source.
//! An SMT temporal proof settles through [`settle_smt_proof`], which invokes
//! FR-314's [`check_smt_proof`] only when the outcome carries a certificate.

use fsl_replay_base::model_check::outcome::UndecidedCauseExt as _;
pub use fsl_replay_base::proof_result::verdict_label::Truth;
pub(crate) use fsl_replay_base::proof_result::verdict_label::{
    CertificateChecker, Execution, ResultLabel,
};
use fsl_replay_certificate_check::execute::refusal::ReplayAllocation as _;
pub mod record;
use self::record::{
    model_record_cancellation, model_record_from_parts, store_model_record_cancellation,
    ModelCheckRecord,
};
use fsl_foundation::{
    budget::{OutputAdmission, OutputAdmissionFailure},
    BackendId, RequestIndex,
};
use fsl_replay_base::model_check::settle::vocabulary;
use ix_trace_rs::implements;
pub(super) use vocabulary::Row;

use filament_exact::Cancel;

use crate::settling::attach_warnings;
use crate::settling::{
    record_provenance, refuted_record, settled_record, RetainedProvenance, SettledEvidence,
};
use crate::TerminalRecord;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::protocol::{
    live_instance_bound, ProtocolTransition, SubjectMemory, WeakAccessShape,
};
use fsl_eval::simulation::{ExpansionStop, SubjectTransition};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_base::model_check::outcome::{
    MemoryCause, ModelCheckOutcome, ReductionCause, RunStats,
};
use fsl_replay_base::proof_result::proof_certificate::ProofCertificate;
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, InstanceBound, MemoryBound, MemoryBoundMember, ProofBasis,
    SettlementBasis, SharedCertificateLocus, StaleIdentity, StatedInstanceBound,
    StatedMemoryBound, TerminalRecordRefusal, TerminalValue, UnavailabilityCause,
    WeakAccessFailure,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;
#[cfg(test)]
use fsl_replay_base::proof_result::RecordWarning;
use fsl_replay_base::result::terminal_data::{ModelCheckLimit, ReachedLimit};
use fsl_replay_certificate_check::certificate::closure::{
    check_closure, check_components, check_components_over_stutter_closure, check_protocol_closure,
    check_protocol_components, CertificateRejection, CertificateRequest, ClosureRefusal,
    ProtocolCertificateRequest, TemporalCertificateCheck,
};
use fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError;
use fsl_replay_certificate_check::certificate::smt::{
    check_smt_proof, validate_smt_proof_basis, SmtProofCheck, SmtProofOutcome,
};
use fsl_replay_certificate_check::model_check::replay::{
    ModelTraceObservation, ModelTraceRefusal, ModelTraceReplayResult,
};
pub use fsl_replay_engine::settlement_replay::{
    ModelTraceReplaySelection, TraceReplayData, TraceReplayRoute,
};

/// The sole checked selection for a model proof and its independent replay.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::model_check::settle::ModelSettlementRequest;
/// use fsl_replay_certificate_check::{execute::refusal::ReplayRefusal, model_check::replay::ModelTraceReplayResult};
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(request: &mut ModelSettlementRequest<'_, '_>, replay: fn() -> Result<ModelTraceReplayResult, ReplayRefusal>) {
///     request.replay = replay;
/// }
/// ```
pub struct ModelSettlementRequest<'r, 'p> {
    /// Original checked item, owner and subject binding.
    pub certificate: &'r CertificateRequest<'p>,
    /// Original effective exploration and identity bounds.
    pub limits: &'r ModelCheckLimits,
    /// Original invocation cancellation handle.
    pub cancel: &'r Cancel,
    /// Original item-scoped native clock selection.
    pub clocks: fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    /// Original native dense or digital reading, with its original ceiling.
    pub reading: Option<fsl_replay_base::certificate::subject::vocabulary::TimedReplay>,
    /// Transport data; it supplies no second subject or replay verdict.
    pub replay: Result<TraceReplayData<'r>, ReplayRefusal>,
}

/// The sole checked selection for a protocol proof and its replay.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::model_check::settle::ProtocolSettlementRequest;
/// use fsl_replay_certificate_check::{execute::refusal::ReplayRefusal, model_check::replay::ModelTraceReplayResult};
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(request: &mut ProtocolSettlementRequest<'_, '_>, replay: fn() -> Result<ModelTraceReplayResult, ReplayRefusal>) {
///     request.replay = replay;
/// }
/// ```
pub struct ProtocolSettlementRequest<'r, 'p> {
    /// Original checked protocol item, owner and bindings.
    pub certificate: &'r ProtocolCertificateRequest<'p>,
    /// Original effective bounds.
    pub limits: &'r ModelCheckLimits,
    /// Original invocation cancellation handle.
    pub cancel: &'r Cancel,
    /// Original item-scoped native clock selection.
    pub clocks: fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    /// Original transport data, without a replay result or semantic callback.
    pub replay: Result<TraceReplayData<'r>, ReplayRefusal>,
}

pub use fsl_replay_certificate_check::model_check::replay::global_conformance::GlobalConformanceRequest;

/// Settle the actual global-conformance obligation, including its independent
/// pending-delivery join on every holding or bounded candidate.
///
/// ```compile_fail,E0308
/// use fsl_foundation::budget::OutputAdmission;
/// use fsl_replay_settle::model_check::settle::settle_global_conformance;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(owner: &mut OutputAdmission) {
///     let _ = settle_global_conformance(todo!(), &|| unreachable!(), owner);
/// }
/// ```
///
/// # Errors
/// Returns original native checker refusals and request-owner denials.
#[implements(
    "FR-1051-AC-42",
    "FR-1051-AC-43",
    "FR-896-AC-13",
    "FR-896-AC-14",
    "FR-896-AC-15"
)]
pub fn settle_global_conformance(
    mut outcome: ModelCheckOutcome<ProtocolTransition>,
    request: &GlobalConformanceRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    use fsl_replay_certificate_check::model_check::replay::global_conformance::{
        check_global_conformance_pending, global_conformance_has_unchecked_premises,
        replay_global_conformance, GlobalConformanceScan,
    };
    let holding = matches!(
        &outcome,
        ModelCheckOutcome::Holds { .. }
            | ModelCheckOutcome::HoldsReduced { .. }
            | ModelCheckOutcome::FingerprintComplete { .. }
            | ModelCheckOutcome::BoundReached { .. }
    );
    if holding {
        let stats = outcome.stats();
        match check_global_conformance_pending(request, output_owner)
            .map_err(|error| ModelCheckSettlementError::ReplayMaterialization(Box::new(error)))?
        {
            GlobalConformanceScan::Absent => {}
            GlobalConformanceScan::Pending(counterexample) => {
                outcome = ModelCheckOutcome::Violated {
                    counterexample,
                    stats,
                }
            }
            GlobalConformanceScan::Stopped { cause, limit } => {
                outcome = ModelCheckOutcome::Stopped {
                    cause,
                    limit,
                    stats,
                }
            }
        }
    }
    let certificate = ProtocolCertificateRequest {
        subject: request.subject.clone(),
        package_provision: Ok(None),
        temporal_clock_selections: &[],
        item: fsl_replay_base::model_check::item::OwnedCheckItem::DeadlockFreedom,
        max_store_buffer: request.max_store_buffer,
        max_messages: request.max_messages,
        max_live_instances: request.max_live_instances,
    };
    // Choose certification before retention can share the terminal value.
    let certification = if matches!(
        &outcome,
        ModelCheckOutcome::Holds { .. } | ModelCheckOutcome::HoldsReduced { .. }
    ) {
        match global_conformance_has_unchecked_premises(request) {
            Ok(true) => Certification::Uncertified,
            Ok(false) => Certification::Certified,
            Err(ReplayRefusal::Cancelled(source)) => {
                outcome = ModelCheckOutcome::Stopped {
                    stats: outcome.stats(),
                    cause: IncompleteCause::Cancelled { source },
                    limit: None,
                };
                Certification::Certified
            }
            Err(error) => {
                return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                    error,
                )))
            }
        }
    } else {
        Certification::Certified
    };
    settle_protocol_check_product(
        outcome,
        ProtocolSettlementEvidence {
            limits: request.limits,
            certificate: &certificate,
            clocks: None,
        },
        output_owner,
        request.cancel,
        |payload, _| replay_global_conformance(request, payload),
        true,
        certification,
    )
    .map_err(|failure| failure.1)
    .map(SettlementProduct::into_record)
}
use fsl_replay_certificate_check::settlement_diagnostics as diagnostics;
use fsl_replay_engine::execute::ReplayRefusal;

/// The settlement method every EN-1 record states (FR-127).
pub const EXPLICIT_STATE: &str = "explicit-state";

/// The settlement method of an EN-3 induction record (FR-182).
pub const K_INDUCTION: &str = "k-induction";

/// A borrowed view of the original model-check outcome retained by a
/// [`SettledModelCheck`].
#[cfg(feature = "test-support")]
#[derive(Debug)]
pub enum ModelCheckOutcomeView<'a, T: SubjectTransition = ModelTransition> {
    /// The original proof certificate and run counts.
    Holds {
        /// The certificate checked during settlement.
        certificate: &'a ProofCertificate,
        /// The original run counts.
        stats: &'a RunStats,
    },
    /// The original violated witness and run counts.
    Violated {
        /// The original counterexample.
        counterexample: &'a TemporalCounterexample<T>,
        /// The original run counts.
        stats: &'a RunStats,
    },
}

/// The record and source custody for a retained model-check settlement.
///
/// The source stays in one owner: a reproduced counterexample is held by the
/// record, while a non-reproduced counterexample and a proof certificate stay
/// in the source slot. [`into_source`](Self::into_source) restores the original
/// outcome by moving its native fields without cloning or allocating. Outcomes
/// other than `Holds` and `Violated` do not have a retained source.
#[cfg(feature = "test-support")]
#[must_use = "the holder retains the original model-check source"]
#[derive(Debug)]
pub struct SettledModelCheck<
    T: SubjectTransition = ModelTransition,
    D = fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream,
> {
    inner: SettlementProduct<T, D>,
}

#[cfg(feature = "test-support")]
impl<T: SubjectTransition, D> SettledModelCheck<T, D> {
    /// Borrow the settled record.
    pub fn record(&self) -> &ModelCheckRecord<T, D> {
        &self.inner.record
    }

    /// Borrow the complete original source fields from their current owner.
    pub fn original_view(&self) -> Option<ModelCheckOutcomeView<'_, T>> {
        match &self.inner.source {
            RetainedModelCheckSource::Holds { certificate, stats } => {
                Some(ModelCheckOutcomeView::Holds { certificate, stats })
            }
            RetainedModelCheckSource::ViolatedInRecord { stats } => self
                .inner
                .record
                .counterexample
                .as_deref()
                .map(|counterexample| ModelCheckOutcomeView::Violated {
                    counterexample,
                    stats,
                }),
            RetainedModelCheckSource::ViolatedInSource {
                counterexample,
                stats,
            } => Some(ModelCheckOutcomeView::Violated {
                counterexample,
                stats,
            }),
            RetainedModelCheckSource::Unavailable => None,
        }
    }

    /// Consume the holder and restore the original Holds or Violated outcome.
    pub fn into_source(self) -> Option<ModelCheckOutcome<T>> {
        let SettlementProduct { mut record, source } = self.inner;
        match source {
            RetainedModelCheckSource::Holds { certificate, stats } => {
                Some(ModelCheckOutcome::Holds { certificate, stats })
            }
            RetainedModelCheckSource::ViolatedInRecord { stats } => record
                .counterexample
                .take()
                .map(|counterexample| ModelCheckOutcome::Violated {
                    counterexample,
                    stats,
                }),
            RetainedModelCheckSource::ViolatedInSource {
                counterexample,
                stats,
            } => Some(ModelCheckOutcome::Violated {
                counterexample,
                stats,
            }),
            RetainedModelCheckSource::Unavailable => None,
        }
    }
}

#[derive(Debug)]
struct SettlementProduct<
    T: SubjectTransition,
    D = fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream,
> {
    record: ModelCheckRecord<T, D>,
    source: RetainedModelCheckSource<T>,
}

#[derive(Debug)]
enum RetainedModelCheckSource<T: SubjectTransition> {
    #[cfg_attr(
        not(feature = "test-support"),
        expect(
            dead_code,
            reason = "Original source fields are read by the existing test-support SettledModelCheck::original_view/into_source; preserve their custody, drop order and derived Debug in every role."
        )
    )]
    Holds {
        certificate: ProofCertificate,
        stats: RunStats,
    },
    ViolatedInRecord {
        stats: RunStats,
    },
    #[cfg_attr(
        not(feature = "test-support"),
        expect(
            dead_code,
            reason = "Original source fields are read by the existing test-support SettledModelCheck::original_view/into_source; preserve their custody, drop order and derived Debug in every role."
        )
    )]
    ViolatedInSource {
        counterexample: Box<TemporalCounterexample<T>>,
        stats: RunStats,
    },
    Unavailable,
}

impl<T: SubjectTransition, D> SettlementProduct<T, D> {
    fn into_record(self) -> ModelCheckRecord<T, D> {
        self.record
    }

    fn clear_counterexample(&mut self) {
        let source = std::mem::replace(&mut self.source, RetainedModelCheckSource::Unavailable);
        self.source = match source {
            RetainedModelCheckSource::ViolatedInRecord { stats } => {
                self.record.counterexample.take().map_or(
                    RetainedModelCheckSource::Unavailable,
                    |counterexample| RetainedModelCheckSource::ViolatedInSource {
                        counterexample,
                        stats,
                    },
                )
            }
            source => {
                self.record.counterexample = None;
                source
            }
        };
    }
}

/// The record of `value`. A `refuted` value comes only from a record whose
/// counterexample the replay reproduced; the callers hold that gate.
fn record_of_value(
    request_index: RequestIndex,
    backend: BackendId,
    value: TerminalValue,
) -> TerminalRecord {
    if matches!(value.native_value(), TerminalValue::Refuted) {
        refuted_record(request_index, backend, None)
    } else {
        settled_record(request_index, backend, value, SettledEvidence::default())
    }
}

/// Move this diagnostic field into an already prepared terminal record.
/// Return this model record with the field absent, the target owning the
/// original field, and the target's previous field. All verdict and evidence
/// fields stay in their original holders. This move allocates nothing and
/// does not establish that the two supplied records describe the same run.
/// The caller prepares the terminal record through the ordinary settlement
/// route before diagnostic production can stop.
#[implements("FR-226-AC-6", "FR-226-AC-16")]
#[must_use]
pub fn move_model_diagnostics_to_terminal<T: SubjectTransition, D, E>(
    record: ModelCheckRecord<T, D>,
    terminal: crate::TerminalRecord<E>,
) -> (ModelCheckRecord<T>, crate::TerminalRecord<D>, Option<E>) {
    let mut diagnostic = None;
    let model = match try_map_model_diagnostics(record, |original| {
        diagnostic = original;
        Ok::<_, (Option<D>, core::convert::Infallible)>(
            None::<fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream>,
        )
    }) {
        Ok(model) => model,
        Err((_, never)) => match never {},
    };
    let mut previous = None;
    let terminal = match terminal.try_map_load_buffering_diagnostics(|original| {
        previous = original;
        Ok::<_, (Option<E>, core::convert::Infallible)>(diagnostic)
    }) {
        Ok(terminal) => terminal,
        Err((_, never)) => match never {},
    };
    (model, terminal, previous)
}

/// Convert the independently owned diagnostic field while moving all verdict
/// and evidence fields unchanged. On refusal, return this original holder
/// and the converter's original failure; no pair, point or cause is copied.
/// The converter retains its own admission policy. This transfer allocates
/// nothing and supplies no diagnostic completion or provenance authority.
///
/// # Errors
/// The converter returns the original diagnostic field and failure by move.
#[implements("FR-226-AC-6", "FR-226-AC-16")]
#[allow(
    clippy::result_large_err,
    reason = "Return the original native holder by move without allocating after a diagnostic denial"
)]
#[implements("FR-1030-AC-13")]
pub fn try_map_model_diagnostics<T: SubjectTransition, D, E, F>(
    record: ModelCheckRecord<T, D>,
    convert: impl FnOnce(Option<D>) -> Result<Option<E>, (Option<D>, F)>,
) -> Result<ModelCheckRecord<T, E>, (ModelCheckRecord<T, D>, F)> {
    let verdict_cancellation = model_record_cancellation(&record);
    let ModelCheckRecord {
        canonical_refusal,
        transfer_context,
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
        memory_bound,
        instance_bound,
        exploration,
        checker,
        ..
    } = record;
    match convert(load_buffering_diagnostics) {
        Ok(load_buffering_diagnostics) => Ok(model_record_from_parts(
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
            transfer_context,
        )),
        Err((load_buffering_diagnostics, original)) => Err((
            model_record_from_parts(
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
                transfer_context,
            ),
            original,
        )),
    }
}
/// A model record could not be split into its terminal and native views.
#[derive(Debug)]
pub enum ModelCheckTerminalRetentionError<T: SubjectTransition> {
    /// The original record's refuted result has no reproduced counterexample.
    Terminal {
        /// The unchanged record that failed validation.
        original: ModelCheckRecord<T>,
        /// The typed terminal-record refusal.
        refusal: TerminalRecordRefusal,
    },
    /// The request owner refused the value's shared-storage materialization.
    OutputAdmission {
        /// The original record restored with its original value.
        original: ModelCheckRecord<T>,
        /// The original typed output-admission failure.
        failure: OutputAdmissionFailure,
    },
}

/// Enforce genuine verdict-phase cancellation while moving its independent
/// diagnostics. This performs no replay, point projection or pair copy.
#[implements("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
pub fn cancelled_model_terminal<T: SubjectTransition>(
    record: ModelCheckRecord<T>,
    request_index: RequestIndex,
    backend: BackendId,
    source: filament_exact::CancelCause,
) -> TerminalRecord {
    let terminal = TerminalRecord::incomplete(
        request_index,
        backend,
        IncompleteCause::Cancelled { source },
    );
    record_provenance(
        terminal,
        RetainedProvenance {
            warnings: None,
            verdict_cancellation: model_record_cancellation(&record),
            load_buffering_diagnostics: record.load_buffering_diagnostics,
        },
    )
}

/// Split the terminal's value from this source record under `output_owner`.
/// The terminal receives one admitted value handle; the returned native
/// record keeps its metadata and the sibling handle. Its diagnostics name
/// the terminal through `diagnostic_link`, while the original diagnostic
/// stream moves only to the terminal. Load-buffering warnings share one
/// source admitted with the terminal value; other warnings keep their
/// existing owned projection.
///
/// # Errors
/// Returns the original record and typed failure if its refuted value
/// lacks reproduced evidence or the request owner refuses shared storage.
#[implements("FR-226-AC-6", "FR-226-AC-13", "FSpec-FR-331-AC-87")]
#[allow(
    clippy::result_large_err,
    reason = "Return the original model record unchanged on validation or output admission failure"
)]
#[implements("FR-1030-AC-13")]
pub fn retain_model_terminal<T: SubjectTransition, DLink>(
    record: ModelCheckRecord<T>,
    request_index: RequestIndex,
    backend: BackendId,
    output_owner: &mut OutputAdmission,
    diagnostic_link: impl FnOnce(
        Option<&fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream>,
    ) -> Option<DLink>,
) -> Result<(TerminalRecord, ModelCheckRecord<T, DLink>), ModelCheckTerminalRetentionError<T>> {
    if matches!(record.value.native_value(), TerminalValue::Refuted)
        && record.counterexample.is_none()
    {
        return Err(ModelCheckTerminalRetentionError::Terminal {
            original: record,
            refusal: TerminalRecordRefusal::RefutedWithoutCounterexample,
        });
    }

    let verdict_cancellation = model_record_cancellation(&record);
    let ModelCheckRecord {
        canonical_refusal,
        transfer_context,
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
        memory_bound,
        instance_bound,
        exploration,
        checker,
        ..
    } = record;
    let (warnings, value, terminal_value, retained_warnings) =
        match warnings.try_split_with_value(value, output_owner) {
            Ok(parts) => parts,
            Err((warnings, value, failure)) => {
                return Err(ModelCheckTerminalRetentionError::OutputAdmission {
                    original: model_record_from_parts(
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
                        transfer_context,
                    ),
                    failure,
                });
            }
        };
    let diagnostic_link = diagnostic_link(load_buffering_diagnostics.as_ref());

    let terminal = record_of_value(request_index, backend, terminal_value);
    let terminal = crate::settling::retain_transfer_context(terminal, transfer_context.clone());
    let terminal = record_provenance(
        terminal,
        RetainedProvenance {
            warnings: retained_warnings,
            verdict_cancellation,
            load_buffering_diagnostics,
        },
    );

    Ok((
        terminal,
        model_record_from_parts(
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
            diagnostic_link,
            verdict_cancellation,
            memory_bound,
            instance_bound,
            exploration,
            checker,
            transfer_context,
        ),
    ))
}

/// This record as the FR-331 terminal record of the item at
/// `request_index`, produced by `backend` (FR-280, FR-281). Its
/// counterexample stays on this record: the terminal record carries the
/// value alone.
///
/// # Errors
///
/// [`TerminalRecordRefusal::RefutedWithoutCounterexample`] for a
/// `refuted` value with no counterexample: the settlement keeps one only
/// when replay reproduced it.
#[implements("FR-226-AC-6")]
#[implements("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
#[implements("FR-1030-AC-13")]
pub fn model_terminal<T: SubjectTransition>(
    record: ModelCheckRecord<T>,
    request_index: RequestIndex,
    backend: BackendId,
) -> Result<TerminalRecord, TerminalRecordRefusal> {
    let verdict_cancellation = model_record_cancellation(&record);
    let ModelCheckRecord {
        value,
        transfer_context,
        counterexample,
        load_buffering_diagnostics,
        warnings,
        ..
    } = record;
    let terminal = TerminalRecord::of_model_settlement(
        request_index,
        backend,
        value,
        counterexample.as_deref(),
    )?;
    let terminal = attach_warnings(warnings, terminal);
    let terminal = crate::settling::retain_transfer_context(terminal, transfer_context);
    Ok(record_provenance(
        terminal,
        RetainedProvenance {
            warnings: None,
            verdict_cancellation,
            load_buffering_diagnostics,
        },
    ))
}
/// Split this record's terminal value under the request owner and return
/// the admitted handle for its terminal row. The native record keeps the
/// sibling handle and all of its replay evidence.
///
/// # Errors
/// Returns the original owner refusal without changing this record.
#[implements("FR-1030-AC-13")]
pub fn model_terminal_with_owner<T: SubjectTransition, D>(
    record: &mut ModelCheckRecord<T, D>,
    request_index: RequestIndex,
    backend: BackendId,
    output_owner: &mut OutputAdmission,
) -> Result<TerminalRecord, OutputAdmissionFailure> {
    let original = std::mem::replace(&mut record.value, TerminalValue::Failed);
    let (terminal_value, record_value) = match original.try_split_for_retention(output_owner) {
        Ok(values) => values,
        Err((value, failure)) => {
            record.value = value;
            return Err(failure);
        }
    };
    record.value = record_value;
    let terminal = record_of_value(request_index, backend, terminal_value);
    let terminal =
        crate::settling::retain_transfer_context(terminal, record.transfer_context.clone());
    Ok(record_provenance(
        terminal,
        RetainedProvenance {
            warnings: None,
            verdict_cancellation: model_record_cancellation(record),
            load_buffering_diagnostics: None,
        },
    ))
}
/// FR-127: settle `outcome`, a run under `limits`, as one terminal record. A
/// `Holds` outcome settles only after its certificate is checked for `certificate` under `limits` and `cancel`:
/// a closure by [`check_closure`], a component certificate (a liveness proof)
/// by [`check_components`], and a closure offered for a TP-4 clause is
/// refused, which settles `failed`; a refused check settles
/// `inconclusive` by `NoInstance` or `NoInitialState` and `failed`
/// otherwise, `clause-root-unresolved` among the causes. A `Violated` outcome's
/// counterexample is handed to `replay` (FR-128) and settles by its result:
/// reproduced is `Refuted`; a disagreement is `Inconclusive(ReplayParity)`; a refusal is
/// `Inconclusive(ReplayRefused)`, except an internal fault, which is
/// `Failed`.
///
/// [`replay_model_trace`]: fsl_replay_certificate_check::model_check::replay::replay_model_trace
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed locus and output-owner denial before publishing a terminal record; a
/// configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_model_check(
    outcome: ModelCheckOutcome,
    request: ModelSettlementRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    settle_model_check_product(
        outcome,
        request.limits,
        request.certificate,
        &request.clocks,
        output_owner,
        request.cancel,
        |payload, owner| {
            request.replay.and_then(|data| {
                data.model(
                    ModelTraceReplaySelection {
                        selected: request.certificate,
                        identity: request.limits.identity,
                        clocks: &request.clocks,
                        reading: request.reading.as_ref(),
                    },
                    payload,
                    false,
                    owner,
                    request.cancel,
                )
            })
        },
    )
    .map_err(|failure| failure.1)
    .map(SettlementProduct::into_record)
}

/// Settle a model outcome while retaining its original Holds or Violated
/// source for inspection and a later settlement.
///
/// This uses the same checker and row machine as [`settle_model_check`]. The
/// holder returns the original proof certificate or witness after the caller
/// inspects the record. On failure, the error pair contains the untouched
/// outcome and the original typed settlement error.
///
/// # Errors
///
/// Returns the original outcome with the typed settlement error when checking,
/// replay, or request-owned output admission fails.
#[cfg(feature = "test-support")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_model_check_with_source(
    outcome: ModelCheckOutcome,
    request: ModelSettlementRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
) -> Result<SettledModelCheck, Box<(ModelCheckOutcome, ModelCheckSettlementError)>> {
    settle_model_check_product(
        outcome,
        request.limits,
        request.certificate,
        &request.clocks,
        output_owner,
        request.cancel,
        |payload, owner| {
            request.replay.and_then(|data| {
                data.model(
                    ModelTraceReplaySelection {
                        selected: request.certificate,
                        identity: request.limits.identity,
                        clocks: &request.clocks,
                        reading: request.reading.as_ref(),
                    },
                    payload,
                    false,
                    owner,
                    request.cancel,
                )
            })
        },
    )
    .map(|inner| SettledModelCheck { inner })
}

#[implements("FR-1030-AC-13")]
fn settle_model_check_product(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    certificate: &CertificateRequest<'_>,
    clocks: &fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<SettlementProduct<ModelTransition>, Box<(ModelCheckOutcome, ModelCheckSettlementError)>>
{
    if let Err(failure) = admit_temporal_transfer_context(certificate, output_owner) {
        return Err(Box::new((outcome, failure)));
    }
    let mut settled = settle_with_source(
        outcome,
        limits,
        output_owner,
        |proof, output_owner| {
            let prepared = prepare_model_certificate(certificate, clocks, cancel)?;
            let certificate = prepared.as_ref().unwrap_or(certificate);
            match proof {
                ProofCertificate::Closure(closure) => row_of_check(
                    check_closure(certificate, closure, limits, cancel),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    output_owner,
                ),
                ProofCertificate::Component(components) => row_of_check(
                    check_components(certificate, components, limits, cancel),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    output_owner,
                ),
            }
        },
        replay,
    )?;
    retain_temporal_transfer_context(&mut settled.record, certificate, false);
    Ok(settled)
}

fn prepare_model_certificate<'r, 'p: 'r>(
    request: &'r CertificateRequest<'p>,
    clocks: &fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    cancel: &Cancel,
) -> Result<Option<CertificateRequest<'r>>, ModelCheckSettlementError> {
    let package_provision = match (
        &request.package_provision,
        request.subject.package,
        request.item,
    ) {
        (
            Ok(None),
            fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Source {
                package,
                ..
            },
            fsl_replay_base::model_check::item::CheckItem::Clause { .. },
        ) => Some(
            fsl_package::provide_package(
                package,
                request.temporal_clock_selections,
                request.subject.limits.emit,
                cancel,
            )
            .map(Some),
        ),
        _ => None,
    };
    let provision = package_provision
        .as_ref()
        .unwrap_or(&request.package_provision);
    if !provision_refused(provision) {
        fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
            &request.subject,
            request.item,
            request.temporal_clock_selections,
            clocks,
        )
        .map_err(|error| ModelCheckSettlementError::ReplayMaterialization(Box::new(error)))?;
    }
    Ok(
        package_provision.map(|package_provision| CertificateRequest {
            subject: request.subject.clone(),
            item: request.item,
            temporal_clock_selections: request.temporal_clock_selections,
            smt_encoding: request.smt_encoding,
            package_provision,
        }),
    )
}

/// A native acquisition denial remains the checker's original refusal.
pub(crate) fn provision_refused(
    provision: &Result<Option<fsl_package_base::PackageProvision>, fsl_package::ImportViewRefusal>,
) -> bool {
    matches!(
        provision,
        Err(_)
            | Ok(Some(fsl_package_base::PackageProvision {
                emission: fsl_package_base::AnalysisEmission::Refused(_),
                ..
            }))
    )
}

fn prepare_protocol_certificate<'r, 'p: 'r>(
    request: &'r ProtocolCertificateRequest<'p>,
    clocks: Option<&fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection>,
    cancel: &Cancel,
) -> Result<Option<ProtocolCertificateRequest<'r>>, ModelCheckSettlementError> {
    let package_provision = match (
        &request.package_provision,
        request.subject.model.package,
        request.item.as_ref(),
    ) {
        (
            Ok(None),
            fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Source {
                package,
                ..
            },
            fsl_replay_base::model_check::item::CheckItem::Clause { .. },
        ) => Some(
            fsl_package::provide_package(
                package,
                request.temporal_clock_selections,
                request.subject.model.limits.emit,
                cancel,
            )
            .map(Some),
        ),
        _ => None,
    };
    let provision = package_provision
        .as_ref()
        .unwrap_or(&request.package_provision);
    if let Some(clocks) = clocks.filter(|_| !provision_refused(provision)) {
        fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
            &request.subject.model,
            request.item.as_ref(),
            request.temporal_clock_selections,
            clocks,
        )
        .map_err(|error| ModelCheckSettlementError::ReplayMaterialization(Box::new(error)))?;
    }
    Ok(
        package_provision.map(|package_provision| ProtocolCertificateRequest {
            subject: request.subject.clone(),
            item: request.item.clone(),
            temporal_clock_selections: request.temporal_clock_selections,
            package_provision,
            max_store_buffer: request.max_store_buffer,
            max_messages: request.max_messages,
            max_live_instances: request.max_live_instances,
        }),
    )
}

#[implements("FR-1030-AC-13")]
fn admit_temporal_transfer_context(
    request: &CertificateRequest<'_>,
    owner: &mut OutputAdmission,
) -> Result<(), ModelCheckSettlementError> {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    use fsl_replay_base::model_check::item::CheckItem;
    if request.subject.proof_bounds.is_empty() {
        if let CheckItem::Clause { claim } = request.item {
            let package = match request.subject.package {
                SubjectPackage::Source { package, .. } => package.checked().package_name(),
                SubjectPackage::Package(input) => input.package().package().name(),
            };
            crate::settling::admit_transfer_context(
                package,
                claim,
                &request.subject.binding,
                None,
                owner,
            )
            .map_err(|failure| ModelCheckSettlementError::RunEndAdmission { failure })?;
        }
    }
    Ok(())
}

#[implements("FR-1030-AC-13")]
fn retain_temporal_transfer_context(
    record: &mut ModelCheckRecord,
    request: &CertificateRequest<'_>,
    stutter_closure: bool,
) {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    use fsl_replay_base::model_check::item::CheckItem;
    if !request.subject.proof_bounds.is_empty() {
        return;
    }
    if let CheckItem::Clause { claim } = request.item {
        use fsl_replay_base::proof_result::transfer_context::TransferOwner;
        let package = match request.subject.package {
            SubjectPackage::Source { package, .. } => TransferOwner::Source(package.shared_graph()),
            SubjectPackage::Package(input) => TransferOwner::Admitted {
                binding: input.package().package().admission_binding(),
                package: input.package().package().name().to_owned(),
            },
        };
        record.transfer_context = Some(crate::settling::transfer_context(
            package,
            claim,
            &request.subject.binding,
            None,
            stutter_closure,
            &record.value,
        ));
    }
}

/// Settle an SMT backend's temporal proof through FR-314. A missing
/// certificate still requires an admissible bounded-complete horizon, then
/// settles Uncertified without invoking the checker or spending its limits.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed locus and output-owner denial before publishing a terminal record; a
/// configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
pub fn settle_smt_proof(
    request: &CertificateRequest<'_>,
    outcome: &SmtProofOutcome,
    limits: &fsl_replay_base::limits::CertificateCheckLimits,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<TerminalValue, ModelCheckSettlementError> {
    settle_smt_proof_with_evidence(request, outcome, None, limits, output_owner, cancel)
        .map(|settlement| settlement.value)
}

/// The terminal result and FR-621 checker evidence of an SMT proof settlement.
///
/// `checker` is present only when FR-314 verified the supplied certificate.
#[must_use = "the settlement carries the FR-621 checker evidence"]
#[derive(Debug)]
pub struct SmtProofSettlement {
    /// The FR-331 terminal result.
    value: TerminalValue,
    /// The qualified-core checker that accepted the certificate, if any.
    checker: Option<CertificateChecker>,
    /// The domain-separated digests of the canonical queries FR-314 checked.
    query_digests: Option<Vec<[u8; 32]>>,
    /// The SMT backend's cross-check run CG handed beside the outcome
    /// (FR-290-AC-16); `None` when CG handed none.
    cross_check: Option<fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheckRun>,
}

type SmtProofParts = (
    TerminalValue,
    Option<CertificateChecker>,
    Option<Vec<[u8; 32]>>,
    Option<fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheckRun>,
);

impl SmtProofSettlement {
    /// Consume the settlement into its terminal result and retained proof evidence.
    #[implements("FR-290-AC-16", "FR-290-AC-17")]
    #[must_use]
    pub fn into_parts(
        self,
    ) -> SmtProofParts {
        (
            self.value,
            self.checker,
            self.query_digests,
            self.cross_check,
        )
    }

    /// The cross-check run CG handed beside the outcome, for FR-290's table.
    #[must_use]
    pub fn cross_check(
        &self,
    ) -> Option<&fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheckRun> {
        self.cross_check.as_ref()
    }

    /// The native FR-331 terminal result, borrowing through any shared storage.
    #[must_use]
    pub fn value(&self) -> &TerminalValue {
        self.value.native_value()
    }

    /// The qualified-core checker that accepted the certificate, if any.
    #[must_use]
    pub const fn checker(&self) -> Option<CertificateChecker> {
        self.checker
    }

    /// The query digests accepted by FR-314, in certificate order.
    #[must_use]
    pub fn query_digests(&self) -> Option<&[[u8; 32]]> {
        self.query_digests.as_deref()
    }
}

/// SHA-256 digest for a canonical FR-315 query, domain-separated from other
/// uses of the digest type.
#[must_use]
pub fn smt_query_digest(query: &[u8]) -> [u8; 32] {
    use sha2::Digest;

    let mut digest = sha2::Sha256::new();
    digest.update(b"FSL-FR315-SMT-QUERY\0");
    digest.update(query);
    digest.finalize().into()
}

/// Settle an SMT proof and retain the FR-621 checker evidence for its writer.
///
/// This is the production entry point for callers that write an FR-621 item:
/// it runs FR-314 once, keeping CG's `cross_check` run for FR-290's table and returning the settled terminal and the checker identity
/// only when that check accepted the certificate.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record; a configured limit keeps its existing settlement rule.
#[implements("FR-290-AC-16")]
#[implements("FR-259-AC-7")]
#[implements("FR-1051-AC-43")]
pub fn settle_smt_proof_with_evidence(
    request: &CertificateRequest<'_>,
    outcome: &SmtProofOutcome,
    cross_check: Option<fsl_replay_base::proof_result::cross_check_vocabulary::CrossCheckRun>,
    limits: &fsl_replay_base::limits::CertificateCheckLimits,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
) -> Result<SmtProofSettlement, ModelCheckSettlementError> {
    let basis = outcome.basis.proof_basis();
    if let Err(rejection) = validate_smt_proof_basis(request, &outcome.basis) {
        return Ok(SmtProofSettlement {
            value: row_of_smt_check(Err(rejection), basis, output_owner)?.value,
            checker: None,
            query_digests: None,
            cross_check,
        });
    }
    let Some(certificate) = &outcome.certificate else {
        return Ok(SmtProofSettlement {
            value: TerminalValue::Proved {
                basis,
                certification: Certification::Uncertified,
            },
            checker: None,
            query_digests: None,
            cross_check,
        });
    };
    let check = check_smt_proof(request, &outcome.basis, certificate, limits, cancel);
    let checker =
        matches!(&check, Ok(SmtProofCheck::Verified)).then_some(CertificateChecker::SmtProof);
    let query_digests = checker.map(|_| match certificate {
        fsl_replay_certificate_check::certificate::smt::SmtProofCertificate::BoundedComplete {
            unrolling,
            ..
        } => {
            vec![crate::model_check::settle::smt_query_digest(
                &unrolling.query,
            )]
        }
        fsl_replay_certificate_check::certificate::smt::SmtProofCertificate::Inductive {
            base,
            step,
            ..
        } => vec![
            crate::model_check::settle::smt_query_digest(&base.query),
            crate::model_check::settle::smt_query_digest(&step.query),
        ],
    });
    Ok(SmtProofSettlement {
        value: row_of_smt_check(check, basis, output_owner)?.value,
        checker,
        query_digests,
        cross_check,
    })
}

/// [`settle_model_check`] for an outcome of EN-1's run over the item's
/// stutter closure (FSpec FR-380): a liveness proof's component certificate is
/// checked over the same closure the run explored, so a `certified` proof is
/// one the core checked for the claimed property.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record; a configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
#[implements("FR-1030-AC-13")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_model_check_over_stutter_closure(
    outcome: ModelCheckOutcome,
    request: ModelSettlementRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    let limits = request.limits;
    let certificate = request.certificate;
    let cancel = request.cancel;
    admit_temporal_transfer_context(certificate, output_owner)?;
    let mut record = settle(
        outcome,
        limits,
        output_owner,
        |proof, output_owner| {
            fsl_replay_certificate_check::certificate::clock_selection::validate_stutter_reading(
                &certificate.subject,
                certificate.item,
                request.reading.is_some(),
            )
            .map_err(|error| ModelCheckSettlementError::ReplayMaterialization(Box::new(error)))?;
            let prepared = prepare_model_certificate(certificate, &request.clocks, cancel)?;
            let certificate = prepared.as_ref().unwrap_or(certificate);
            match proof {
                ProofCertificate::Closure(closure) => row_of_check(
                    check_closure(certificate, closure, limits, cancel),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    output_owner,
                ),
                ProofCertificate::Component(components) => row_of_check(
                    check_components_over_stutter_closure(certificate, components, limits, cancel),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    output_owner,
                ),
            }
        },
        |payload, owner| {
            request.replay.and_then(|data| {
                data.model(
                    ModelTraceReplaySelection {
                        selected: certificate,
                        identity: limits.identity,
                        clocks: &request.clocks,
                        reading: request.reading.as_ref(),
                    },
                    payload,
                    true,
                    owner,
                    cancel,
                )
            })
        },
    )?;
    retain_temporal_transfer_context(&mut record, certificate, true);
    Ok(record)
}

/// FR-215 and FR-217 (ADR-027 TS-6, PX-1): [`settle_model_check`]'s one
/// settlement map over an outcome of a protocol subject. A `Holds` outcome's
/// certificate is checked over `certificate` by [`check_protocol_closure`] (a
/// closure) or [`check_protocol_components`] (a component certificate, the
/// only proof of a TP-4 clause);
/// a `Violated` outcome's counterexample is handed to `replay` (in
/// production [`replay_protocol_trace_with_temporal_selections`]).
///
/// [`replay_protocol_trace_with_temporal_selections`]: fsl_replay_certificate_check::model_check::replay::replay_protocol_trace_with_temporal_selections
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record; a configured limit keeps its existing settlement rule.
#[implements("FR-226-AC-13")]
#[implements("FR-1048-AC-5")]
#[implements("FR-226-AC-9")]
#[implements("FR-259-AC-7")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_protocol_check(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    request: ProtocolSettlementRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_using(
        outcome,
        ProtocolSettlementEvidence {
            limits: request.limits,
            certificate: request.certificate,
            clocks: Some(&request.clocks),
        },
        output_owner,
        request.cancel,
        |payload, owner| {
            request.replay.and_then(|data| {
                data.protocol(
                    request.certificate,
                    request.limits,
                    &request.clocks,
                    payload,
                    owner,
                    request.cancel,
                )
            })
        },
        true,
    )
}

/// Settle a protocol outcome while retaining its original Holds or Violated
/// source for inspection and a later settlement.
///
/// This uses the same protocol checks, row mapper, diagnostic policy, output
/// owner, cancellation token, and replay callback as [`settle_protocol_check`].
/// On failure, the error pair returns the untouched protocol outcome and the
/// original typed settlement error.
///
/// # Errors
///
/// Returns the original protocol outcome with the typed settlement error when
/// checking, replay, or request-owned output admission fails.
#[cfg(feature = "test-support")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_protocol_check_with_source(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    request: ProtocolSettlementRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
) -> Result<
    SettledModelCheck<ProtocolTransition>,
    Box<(
        ModelCheckOutcome<ProtocolTransition>,
        ModelCheckSettlementError,
    )>,
> {
    settle_protocol_check_product(
        outcome,
        ProtocolSettlementEvidence {
            limits: request.limits,
            certificate: request.certificate,
            clocks: Some(&request.clocks),
        },
        output_owner,
        request.cancel,
        |payload, owner| {
            request.replay.and_then(|data| {
                data.protocol(
                    request.certificate,
                    request.limits,
                    &request.clocks,
                    payload,
                    owner,
                    request.cancel,
                )
            })
        },
        true,
        Certification::Certified,
    )
    .map(|inner| SettledModelCheck { inner })
}

/// Settle the original semantic verdict before the actual native diagnostic
/// producer consumes its retained protocol system. This shares the ordinary
/// settlement core but does not reconstruct a second model to collect warnings.
/// The caller must run the real producer and retain its Complete/Incomplete
/// stream; an absent field here is pending production, not completion evidence.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
#[implements("FR-259-AC-7")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_protocol_verdict_before_diagnostics(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    request: ProtocolSettlementRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_using(
        outcome,
        ProtocolSettlementEvidence {
            limits: request.limits,
            certificate: request.certificate,
            clocks: Some(&request.clocks),
        },
        output_owner,
        request.cancel,
        |payload, owner| {
            request.replay.and_then(|data| {
                data.protocol(
                    request.certificate,
                    request.limits,
                    &request.clocks,
                    payload,
                    owner,
                    request.cancel,
                )
            })
        },
        false,
    )
}

struct ProtocolSettlementEvidence<'limits, 'certificate, 'package, 'clocks> {
    limits: &'limits ModelCheckLimits,
    certificate: &'certificate ProtocolCertificateRequest<'package>,
    clocks: Option<
        &'clocks fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    >,
}

#[implements("FR-226-AC-13")]
fn settle_protocol_check_using(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    evidence: ProtocolSettlementEvidence<'_, '_, '_, '_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
    legacy_warnings: bool,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_product(
        outcome,
        evidence,
        output_owner,
        cancel,
        replay,
        legacy_warnings,
        Certification::Certified,
    )
    .map_err(|failure| failure.1)
    .map(SettlementProduct::into_record)
}

fn settle_protocol_check_product(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    evidence: ProtocolSettlementEvidence<'_, '_, '_, '_>,
    output_owner: &mut OutputAdmission,
    cancel: &Cancel,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
    legacy_warnings: bool,
    certification: Certification,
) -> Result<
    SettlementProduct<ProtocolTransition>,
    Box<(
        ModelCheckOutcome<ProtocolTransition>,
        ModelCheckSettlementError,
    )>,
> {
    let ProtocolSettlementEvidence {
        limits,
        certificate,
        clocks,
    } = evidence;
    let stopped = matches!(
        &outcome,
        ModelCheckOutcome::Stopped { .. } | ModelCheckOutcome::StoppedShared { .. }
    );
    let stats = outcome.stats();
    let mut product = settle_with_source(
        outcome,
        limits,
        output_owner,
        |proof, output_owner| {
            let prepared = prepare_protocol_certificate(certificate, clocks, cancel)?;
            let certificate = prepared.as_ref().unwrap_or(certificate);
            match proof {
                ProofCertificate::Closure(closure) => row_of_check(
                    check_protocol_closure(certificate, closure, limits, cancel),
                    || {
                        Ok(row_proof(
                            ProofBasis::Exhaustive,
                            certification,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    output_owner,
                ),
                ProofCertificate::Component(components) => row_of_check(
                    check_protocol_components(certificate, components, limits, cancel),
                    || {
                        Ok(row_proof(
                            ProofBasis::Exhaustive,
                            certification,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    output_owner,
                ),
            }
        },
        replay,
    )?;
    store_model_record_cancellation(
        &mut product.record,
        Some(fsl_foundation::budget::VerdictCancellation::capture(cancel)),
    );
    let bound = match SubjectMemory::of(
        &certificate.subject.memory,
        certificate.max_store_buffer,
        certificate.max_messages,
    ) {
        SubjectMemory::Sc => {
            diagnostics::has_channels(&certificate.subject).then_some(MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value: certificate
                    .max_messages
                    .unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND),
            })
        }
        SubjectMemory::Tso(tso) => Some(MemoryBound {
            member: MemoryBoundMember::MaxStoreBuffer,
            value: tso.max_store_buffer(),
        }),
        SubjectMemory::Ra(ra) => Some(MemoryBound {
            member: MemoryBoundMember::MaxMessages,
            value: ra.max_messages(),
        }),
    };
    if legacy_warnings {
        match diagnostics::load_buffering_warnings(&certificate.subject) {
            Ok(warnings) => product.record.warnings = warnings.into(),
            // FR-220, FR-126: the pre-check stopped on the budget the run's own
            // construction stopped on, before any state was explored. It decided
            // no shared location, so FR-226 has no shape to warn of, and the
            // record is the run's `Stopped`.
            Err(Some(_)) if stopped => {}
            Err(_) => {
                // The pre-check could not classify a subject the run explored:
                // an internal fault, so the item fails rather than settle
                // without the warnings it owes.
                let failed = row_failed();
                product.clear_counterexample();
                product.record.value = failed.value;
                product.record.label = failed.label;
                product.record.basis = failed.basis;
                product.record.execution = failed.execution;
                product.record.truth = failed.truth;
                product.record.limit_reached = failed.limit_reached;
                product.record.hints = Vec::new();
            }
        }
    }
    product.record.memory_bound = bound.map(|bound| StatedMemoryBound {
        bound,
        // Reached whenever a memory-bound step was cut. `max_messages` also
        // records channel cuts separately from RA message cuts.
        reached: stats.bound_limited > 0
            || (bound.member == MemoryBoundMember::MaxMessages && stats.message_bound_limited > 0)
            || matches!(
                product.record.value.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached { .. })
            ),
    });
    // ADR-027 AE-4: every verdict over an `on each` protocol states the
    // instance bound it ran under and whether a state of the run reached it,
    // by the engine's run, whatever it settled, or by the closure checker's
    // re-expansion.
    let on_each = diagnostics::activates_on_each(&certificate.subject);
    product.record.instance_bound = on_each.then(|| StatedInstanceBound {
        bound: InstanceBound {
            value: live_instance_bound(certificate.max_live_instances),
        },
        reached: stats.instance_limited > 0
            || matches!(
                product.record.value.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::InstanceBoundReached { .. })
            ),
    });
    Ok(product)
}

/// FR-439's `weak-access-shape` cause of `shape`: its site, its
/// transition's and its shape's canonical texts; `None` when either has no
/// canonical text.
fn weak_access_shape(shape: &WeakAccessShape) -> Option<UnavailabilityCause> {
    let limits = filament_canonical::Limits::new(u64::MAX);
    let failures = shape
        .failures
        .iter()
        .map(|failure| {
            let transition = match &failure.transition {
                Some(transition) => Some(
                    filament_canonical::to_vec(transition, limits)
                        .ok()
                        .and_then(|bytes| String::from_utf8(bytes).ok())?,
                ),
                None => None,
            };
            Some(WeakAccessFailure {
                site: failure.site.clone(),
                transition,
                shape: failure.shape_text().ok()?,
            })
        })
        .collect::<Option<Vec<_>>>()?;
    Some(UnavailabilityCause::WeakAccessShape { failures })
}

#[implements("FR-159-AC-3", "FR-159-AC-4")]
#[implements("FR-259-AC-7")]
#[implements("FSpec-FR-331-AC-81")]
#[implements("FR-169-AC-8")]
fn settle<T: SubjectTransition>(
    outcome: ModelCheckOutcome<T>,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    check: impl FnOnce(
        &ProofCertificate,
        &mut OutputAdmission,
    ) -> Result<Row, ModelCheckSettlementError>,
    replay: impl FnOnce(
        &TemporalCounterexample<T>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelCheckRecord<T>, ModelCheckSettlementError> {
    settle_with_source(outcome, limits, output_owner, check, replay)
        .map_err(|failure| failure.1)
        .map(SettlementProduct::into_record)
}

type NativeSettlementResult<R, O> = Result<R, Box<(O, ModelCheckSettlementError)>>;

fn settle_with_source<T: SubjectTransition>(
    outcome: ModelCheckOutcome<T>,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    check: impl FnOnce(
        &ProofCertificate,
        &mut OutputAdmission,
    ) -> Result<Row, ModelCheckSettlementError>,
    replay: impl FnOnce(
        &TemporalCounterexample<T>,
        &mut OutputAdmission,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> NativeSettlementResult<
    SettlementProduct<T, fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream>,
    ModelCheckOutcome<T>,
> {
    let stats = outcome.stats();
    let has_exploration = !matches!(
        &outcome,
        ModelCheckOutcome::Reduction {
            cause: ReductionCause::NotPreserving { .. } | ReductionCause::Unsupported { .. },
            ..
        }
    );
    let outcome = match outcome {
        ModelCheckOutcome::Stopped { cause, limit, .. } => {
            return Ok(SettlementProduct {
                record: stopped_record(
                    row_stopped_run(cause, limit),
                    limits,
                    has_exploration.then_some(stats),
                ),
                source: RetainedModelCheckSource::Unavailable,
            });
        }
        ModelCheckOutcome::StoppedShared { cause, limit, .. } => {
            return Ok(SettlementProduct {
                record: stopped_record(
                    row_stopped_shared_run(&cause, limit),
                    limits,
                    has_exploration.then_some(stats),
                ),
                source: RetainedModelCheckSource::Unavailable,
            });
        }
        outcome => outcome,
    };
    let mut counterexample_reproduced = false;
    let mut hints = Vec::new();
    let mut depth = None;
    let row_result = (|| -> Result<Row, ModelCheckSettlementError> {
        Ok(match &outcome {
            ModelCheckOutcome::Holds { certificate, .. } => check(certificate, output_owner)?,
            // ADR-021 RV-1: a reduced proof is its own technique, and a
            // constraint-only proof explored the subject without a certificate.
            ModelCheckOutcome::HoldsReduced { reductions, .. } => row_proof(
                if reductions.is_empty() {
                    ProofBasis::Exhaustive
                } else {
                    ProofBasis::Reduced {
                        reductions: reductions.clone(),
                    }
                },
                Certification::Uncertified,
                SettlementBasis::ClosedScope,
            ),
            ModelCheckOutcome::FingerprintComplete {
                fingerprint_bits,
                fingerprint_seed,
                fingerprint_key_inputs,
                ..
            } => row_inconclusive(InconclusiveCause::FingerprintCollisionBound {
                fingerprint_bits: *fingerprint_bits,
                fingerprint_seed: *fingerprint_seed,
                fingerprint_key_inputs: *fingerprint_key_inputs,
            }),
            ModelCheckOutcome::Reduction { cause, .. } => match cause {
                ReductionCause::Unsupported { reduction } => {
                    row_unsupported(UnavailabilityCause::UnsupportedReduction {
                        reduction: *reduction,
                    })
                }
                ReductionCause::NotPreserving { reduction, form } => {
                    row_inconclusive(InconclusiveCause::ReductionNotPreserving {
                        reduction: *reduction,
                        form: *form,
                    })
                }
                ReductionCause::SymmetryBroken { population, cause } => {
                    row_inconclusive(InconclusiveCause::SymmetryBroken {
                        population: population.clone(),
                        cause: cause.clone(),
                    })
                }
                ReductionCause::ConstraintReached { boundary_states } => {
                    row_inconclusive(InconclusiveCause::ConstraintReached {
                        boundary_states: *boundary_states,
                    })
                }
                ReductionCause::Horizon { max_depth } => {
                    row_inconclusive(InconclusiveCause::ReductionHorizon {
                        max_depth: *max_depth,
                    })
                }
            },
            ModelCheckOutcome::Memory { cause, .. } => match cause {
                // A transition or shape with no canonical text is a broken
                // invariant: the item fails rather than settle a degraded cause.
                MemoryCause::WeakAccessShape(shape) => match weak_access_shape(shape) {
                    Some(cause) => Row {
                        value: TerminalValue::Unsupported(cause),
                        label: ResultLabel::Unsupported,
                        basis: SettlementBasis::Unavailable,
                        execution: Execution::Completed,
                        truth: Truth::Unavailable,
                        limit_reached: None,
                        canonical_refusal: None,
                    },
                    None => row_failed(),
                },
                MemoryCause::BoundReached { bound, states } => {
                    row_inconclusive(InconclusiveCause::MemoryBoundReached {
                        bound: *bound,
                        states: *states,
                    })
                }
                MemoryCause::ChannelBoundReached { bound, .. } => {
                    let limit = ModelCheckLimit::ProtocolMaxMessages;
                    row_incomplete(
                        IncompleteCause::LimitReached {
                            limit,
                            value: bound.value,
                            required: None,
                        },
                        Some(ReachedLimit {
                            limit,
                            value: bound.value,
                        }),
                    )
                }
            },
            ModelCheckOutcome::RecoveryView { predicate, .. } => {
                row_unsupported(UnavailabilityCause::RecoveryView {
                    predicate: predicate.clone(),
                })
            }
            ModelCheckOutcome::BoundReached { depth: reached, .. } => {
                depth = Some(*reached);
                row_inconclusive(InconclusiveCause::BoundReached { depth: *reached })
            }
            ModelCheckOutcome::Undecided { cause, .. } => row_inconclusive(cause.inconclusive()),
            ModelCheckOutcome::RefutedIgnoringConstraints { .. } => {
                row_inconclusive(InconclusiveCause::RefutedIgnoringConstraints)
            }
            ModelCheckOutcome::Stopped { .. } | ModelCheckOutcome::StoppedShared { .. } => {
                unreachable!("stopped outcomes are moved above")
            }
            ModelCheckOutcome::Violated {
                counterexample: payload,
                ..
            } => match replay(payload, output_owner).map(ModelTraceReplayResult::into_observations)
            {
                Ok((observation, replayed_hints, _)) => {
                    if matches!(observation, ModelTraceObservation::Reproduced { .. }) {
                        hints = replayed_hints;
                        counterexample_reproduced = true;
                    }
                    replay_observation_row(observation)
                }
                // EN-1 builds only fair lassos (ADR-019 FS-7), so replay's refusal
                // of one as unfair is a disagreement between the two (SV-4).
                Err(ReplayRefusal::UnfairLasso { .. }) => row_without_replay_value(),
                Err(ReplayRefusal::ModelTrace(refusal))
                    if matches!(*refusal, ModelTraceRefusal::UnfairProtocolLasso { .. }) =>
                {
                    row_without_replay_value()
                }
                Err(refusal) => row_refused(refusal)?,
            },
        })
    })();
    let row = match row_result {
        Ok(row) => row,
        Err(error) => return Err(Box::new((outcome, error))),
    };
    let checker = match (&outcome, &row.value) {
        (
            ModelCheckOutcome::Holds { certificate, .. },
            TerminalValue::Proved {
                certification: Certification::Certified,
                ..
            },
        ) => match certificate {
            ProofCertificate::Closure(_) => Some(CertificateChecker::Closure),
            ProofCertificate::Component(_) => Some(CertificateChecker::Component),
        },
        _ => None,
    };
    let mut record = model_record_from_parts(
        row.canonical_refusal,
        row.value,
        row.label,
        row.basis,
        row.execution,
        row.truth,
        EXPLICIT_STATE.to_owned(),
        depth,
        limits.used(),
        row.limit_reached,
        None,
        hints,
        Vec::new().into(),
        None,
        None,
        None,
        None,
        has_exploration.then_some(stats),
        checker,
        None,
    );
    let source = match outcome {
        ModelCheckOutcome::Holds { certificate, stats } => {
            RetainedModelCheckSource::Holds { certificate, stats }
        }
        ModelCheckOutcome::Violated {
            counterexample,
            stats,
        } if counterexample_reproduced => {
            record.counterexample = Some(counterexample);
            RetainedModelCheckSource::ViolatedInRecord { stats }
        }
        ModelCheckOutcome::Violated {
            counterexample,
            stats,
        } => RetainedModelCheckSource::ViolatedInSource {
            counterexample,
            stats,
        },
        _ => RetainedModelCheckSource::Unavailable,
    };
    Ok(SettlementProduct { record, source })
}

fn stopped_record<T: SubjectTransition>(
    row: Row,
    limits: &ModelCheckLimits,
    exploration: Option<RunStats>,
) -> ModelCheckRecord<T> {
    model_record_from_parts(
        row.canonical_refusal,
        row.value,
        row.label,
        row.basis,
        row.execution,
        row.truth,
        EXPLICIT_STATE.to_owned(),
        None,
        limits.used(),
        row.limit_reached,
        None,
        Vec::new(),
        Vec::new().into(),
        None,
        None,
        None,
        None,
        exploration,
        None,
        None,
    )
}

fn replay_observation_row(observation: ModelTraceObservation) -> Row {
    match observation {
        ModelTraceObservation::Reproduced { .. } => {
            row_refuted(SettlementBasis::DecisiveCounterexample)
        }
        ModelTraceObservation::Inconclusive(cause) => {
            row_inconclusive(InconclusiveCause::ReplayParity(cause))
        }
        ModelTraceObservation::FamilyIncomplete(cause) => row_stopped_run(
            IncompleteCause::FamilySemanticIncomplete(Box::new(cause)),
            None,
        ),
        ModelTraceObservation::FamilyIncompleteShared(cause) => {
            row_stopped_run(IncompleteCause::SharedFamilySemanticIncomplete(cause), None)
        }
        ModelTraceObservation::Stopped { reached, .. } => {
            row_stopped_run(IncompleteCause::ResourceExhausted, Some(reached))
        }
    }
}

#[cfg(test)]
mod replay_observation_rows {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-522", "FR-127-AC-1")]
    fn checker_replay_stop_keeps_its_limit_without_a_refutation() {
        for limit in [ModelCheckLimit::MaxStates, ModelCheckLimit::MaxWitnessSet] {
            let reached = ReachedLimit { limit, value: 2 };
            let row = replay_observation_row(ModelTraceObservation::Stopped {
                reached,
                count: None,
            });
            assert!(
                matches!(row.value.native_value(), TerminalValue::Incomplete(IncompleteCause::LimitReached {
                limit: actual, value: 2, required: None,
            }) if *actual == limit)
            );
            assert_eq!(row.execution, Execution::ResourceIncomplete);
            assert_eq!(row.truth, Truth::Unavailable);
            assert_eq!(row.limit_reached, Some(reached));
        }
    }
}

/// `proved` on `basis`, `Certified`: a core check stands behind it.
#[implements("FR-127-AC-1")]
pub(super) fn row_proved(basis: ProofBasis, settlement: SettlementBasis) -> Row {
    row_proof(basis, Certification::Certified, settlement)
}

/// `proved` on `basis` with `certification`.
#[implements("FR-127-AC-1")]
pub(super) fn row_proof(
    basis: ProofBasis,
    certification: Certification,
    settlement: SettlementBasis,
) -> Row {
    Row {
        value: TerminalValue::Proved {
            basis,
            certification,
        },
        label: ResultLabel::Proved,
        basis: settlement,
        execution: Execution::Completed,
        truth: Truth::Satisfied,
        limit_reached: None,
        canonical_refusal: None,
    }
}

/// `refuted` on `basis`.
#[implements("FR-127-AC-1")]
pub(super) fn row_refuted(basis: SettlementBasis) -> Row {
    Row {
        value: TerminalValue::Refuted,
        label: ResultLabel::Refuted,
        basis,
        execution: Execution::Completed,
        truth: Truth::Violated,
        limit_reached: None,
        canonical_refusal: None,
    }
}

/// `unsupported`, `unavailable`, for `cause`.
pub(super) fn row_unsupported(cause: UnavailabilityCause) -> Row {
    Row {
        value: TerminalValue::Unsupported(cause),
        label: ResultLabel::Unsupported,
        basis: SettlementBasis::Unavailable,
        execution: Execution::Completed,
        truth: Truth::Unavailable,
        limit_reached: None,
        canonical_refusal: None,
    }
}

/// `inconclusive`, `unsettled`, for `cause`.
#[implements("FR-127-AC-1")]
pub(super) fn row_inconclusive(cause: InconclusiveCause) -> Row {
    Row {
        value: TerminalValue::Inconclusive(cause),
        label: ResultLabel::Inconclusive,
        basis: SettlementBasis::Unsettled,
        execution: Execution::Completed,
        truth: Truth::Pending,
        limit_reached: None,
        canonical_refusal: None,
    }
}

/// `failed`, `resource-incomplete`, for `cause`, naming the limit
/// reached.
#[implements("FR-127-AC-1")]
pub(super) fn row_incomplete(cause: IncompleteCause, limit_reached: Option<ReachedLimit>) -> Row {
    Row {
        value: TerminalValue::Incomplete(cause),
        label: ResultLabel::Failed,
        basis: SettlementBasis::Unavailable,
        execution: Execution::ResourceIncomplete,
        truth: Truth::Unavailable,
        limit_reached,
        canonical_refusal: None,
    }
}

/// `failed`: the tool itself failed.
#[implements("FR-127-AC-3")]
pub(super) fn row_failed() -> Row {
    Row {
        value: TerminalValue::Failed,
        label: ResultLabel::Failed,
        basis: SettlementBasis::Unavailable,
        execution: Execution::Failed,
        truth: Truth::Unavailable,
        limit_reached: None,
        canonical_refusal: None,
    }
}

/// A refinement certificate names another refinement than its request.
pub(super) fn row_stale_refinement(requested: String, recompiled: String) -> Row {
    row_inconclusive(InconclusiveCause::StaleDependency {
        requested: StaleIdentity::Refinement(requested),
        recompiled: StaleIdentity::Refinement(recompiled),
    })
}

/// A refused replay: `ReplayRefused` with its code, or `failed` for a
/// fault. Cancellation keeps its original cause in the existing stopped row.
#[implements("FR-127-AC-3")]
#[implements("FR-1051-AC-43", "FR-128-AC-20")]
#[implements("FR-255-AC-1")]
pub(super) fn row_refused(refusal: ReplayRefusal) -> Result<Row, ModelCheckSettlementError> {
    let refusal = match refusal {
        original @ ReplayRefusal::Admission(_)
            if original.native_allocation_requested().is_some() =>
        {
            return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                original,
            )));
        }
        original @ (ReplayRefusal::NativeClause(_)
        | ReplayRefusal::NativeProtocolKey(_)
        | ReplayRefusal::InitialMapping(_)
        | ReplayRefusal::Provision(_)) => {
            return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                original,
            )))
        }
        ReplayRefusal::NativeExpansion(stop) if stop.allocation_requested.is_some() => {
            return Err(ModelCheckSettlementError::NativeConstruction(stop))
        }
        ReplayRefusal::NativeExpansion(stop) => {
            return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                ReplayRefusal::NativeExpansion(stop),
            )))
        }
        other => other,
    };
    if refusal.output_admission_failure().is_some()
        || matches!(
            &refusal,
            ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
                | ReplayRefusal::ReplayMaterializationReservationSizeOverflow
        )
    {
        return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
            refusal,
        )));
    }
    if let Some(requested) = refusal.native_allocation_requested() {
        return Err(ModelCheckSettlementError::NativeConstruction(
            ExpansionStop::allocation(requested),
        ));
    }
    Ok(match &refusal {
        ReplayRefusal::Fault(_) => row_failed(),
        ReplayRefusal::Cancelled(source) => {
            row_stopped_run(IncompleteCause::Cancelled { source: *source }, None)
        }
        refusal => row_inconclusive(InconclusiveCause::from(refusal)),
    })
}

/// A run that `cause` stopped at `limit`: a limit stop names it as
/// `LimitReached`, any other stop keeps its cause.
#[implements("FR-127-AC-1")]
pub(super) fn row_stopped_run(cause: IncompleteCause, limit: Option<ReachedLimit>) -> Row {
    let cause = match (cause, limit) {
        (IncompleteCause::ResourceExhausted, Some(reached)) => IncompleteCause::LimitReached {
            limit: reached.limit,
            value: reached.value,
            required: None,
        },
        (cause, _) => cause,
    };
    row_incomplete(cause, limit)
}

/// Forward a retained run-end cause, projecting only an ordinary named
/// resource stop into its terminal limit row.
#[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
pub(super) fn row_stopped_shared_run(
    cause: &std::sync::Arc<IncompleteCause>,
    limit: Option<ReachedLimit>,
) -> Row {
    if matches!(cause.as_ref(), IncompleteCause::ResourceExhausted) && limit.is_some() {
        return row_stopped_run(IncompleteCause::ResourceExhausted, limit);
    }
    Row {
        value: TerminalValue::IncompleteShared(std::sync::Arc::clone(cause)),
        label: ResultLabel::Failed,
        basis: SettlementBasis::Unavailable,
        execution: Execution::ResourceIncomplete,
        truth: Truth::Unavailable,
        limit_reached: limit,
        canonical_refusal: None,
    }
}

/// The row of a certificate check: `accepted`'s when the core accepts
/// the certificate, `CertificateRejected{rule, at}` when it rejects it,
/// an `Incomplete` row naming the limit when a limit or cancellation
/// stops it; a refused check settles `NoInstance` or `NoInitialState`,
/// and `failed` otherwise.
#[implements("FR-090-AC-27")]
#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub(super) fn row_of_check(
    check: Result<TemporalCertificateCheck, ClosureRefusal>,
    accepted: impl FnOnce() -> Result<Row, ExpansionStop>,
    output_owner: &mut OutputAdmission,
) -> Result<Row, ModelCheckSettlementError> {
    if let Err(ClosureRefusal::Admission(failure)) = &check {
        if let Some(requested) = failure.allocation_requested() {
            return Err(ModelCheckSettlementError::NativeConstruction(
                ExpansionStop::allocation(requested),
            ));
        }
    }
    if let Err(ClosureRefusal::NotSimulated(refusal)) = &check {
        if let Some(requested) = refusal.allocation_requested() {
            return Err(ModelCheckSettlementError::NativeConstruction(
                ExpansionStop::allocation(requested),
            ));
        }
    }
    Ok(match check {
        Err(ClosureRefusal::NativeClause(original)) => {
            return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                ReplayRefusal::NativeClause(original),
            )))
        }
        Ok(TemporalCertificateCheck::Accepted) => {
            return accepted().map_err(ModelCheckSettlementError::NativeConstruction)
        }
        Ok(TemporalCertificateCheck::Rejected(rejection)) => {
            let CertificateRejection { rule, at } = rejection;
            let at = match SharedCertificateLocus::try_new(at, output_owner) {
                Ok(at) => at,
                Err((at, failure)) => {
                    return Err(ModelCheckSettlementError::OutputAdmission {
                        rejection: CertificateRejection { rule, at },
                        failure,
                    });
                }
            };
            row_inconclusive(InconclusiveCause::CertificateRejected { rule, at })
        }
        Ok(TemporalCertificateCheck::Stopped(cause)) => {
            let limit_reached = match cause {
                IncompleteCause::LimitReached { limit, value, .. } => {
                    Some(ReachedLimit { limit, value })
                }
                IncompleteCause::TimedOut
                | IncompleteCause::Cancelled { .. }
                | IncompleteCause::ResourceExhausted
                | IncompleteCause::UnresolvedDynamics
                | IncompleteCause::CertificateUnchecked
                | IncompleteCause::RouteUnavailableRegionMdp
                | IncompleteCause::PrecisionBudget { .. }
                | IncompleteCause::IdleTailUndecided(_) => None,
                IncompleteCause::FamilySemanticIncomplete(_)
                | IncompleteCause::SharedFamilySemanticIncomplete(_)
                | IncompleteCause::RetainedFamilySemanticIncomplete(_) => None,
            };
            row_incomplete(cause, limit_reached)
        }
        Ok(TemporalCertificateCheck::FamilyIncomplete(cause)) => {
            row_incomplete(IncompleteCause::FamilySemanticIncomplete(cause), None)
        }
        Ok(TemporalCertificateCheck::MemoryBoundReached { bound, states }) => {
            row_inconclusive(InconclusiveCause::MemoryBoundReached { bound, states })
        }
        Ok(TemporalCertificateCheck::InstanceBoundReached { bound, states }) => {
            row_inconclusive(InconclusiveCause::InstanceBoundReached { bound, states })
        }
        Err(ClosureRefusal::Canonical(error))
        | Err(ClosureRefusal::Key(fsl_eval::automaton::KeyRefusal::Canonical(error)))
        | Err(ClosureRefusal::Item(
            fsl_replay_base::model_check::item::ItemRefusal::Translation(
                fsl_eval::automaton::TranslationRefusal::Key(
                    fsl_eval::automaton::KeyRefusal::Canonical(error),
                ),
            ),
        )) => {
            let mut row = match &error {
                fsl_foundation::diagnostic::EncodingRefusal::Limit(limit) => row_incomplete(
                    IncompleteCause::LimitReached {
                        limit: ModelCheckLimit::IdentityInputBytes,
                        value: limit.configured_bound(),
                        required: None,
                    },
                    Some(ReachedLimit {
                        limit: ModelCheckLimit::IdentityInputBytes,
                        value: limit.configured_bound(),
                    }),
                ),
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested } => {
                    return Err(ModelCheckSettlementError::NativeConstruction(
                        ExpansionStop::allocation(*requested),
                    ));
                }
                fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(_) => row_failed(),
            };
            row.canonical_refusal = Some(error);
            row
        }
        Err(ClosureRefusal::NoInstance) => row_inconclusive(InconclusiveCause::NoInstance),
        Err(ClosureRefusal::NoInitialState) => row_inconclusive(InconclusiveCause::NoInitialState),
        Err(_) => row_failed(),
    })
}

/// FR-127's FR-314 settlement map for an SMT proof check.
#[implements("FR-127-AC-14")]
pub(super) fn row_of_smt_check(
    check: Result<SmtProofCheck, CertificateRejection>,
    basis: ProofBasis,
    output_owner: &mut OutputAdmission,
) -> Result<Row, ModelCheckSettlementError> {
    Ok(match check {
        Ok(SmtProofCheck::NativeConstruction(stop)) => {
            return Err(ModelCheckSettlementError::NativeConstruction(stop))
        }
        Ok(SmtProofCheck::Verified) => row_proved(basis, SettlementBasis::ClosedScope),
        Ok(SmtProofCheck::Unverifiable { .. } | SmtProofCheck::Unencodable { .. }) => row_proof(
            basis,
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        ),
        Ok(SmtProofCheck::Stopped(cause)) => {
            let limit = match &cause {
                IncompleteCause::LimitReached { limit, value, .. } => Some(ReachedLimit {
                    limit: *limit,
                    value: *value,
                }),
                _ => None,
            };
            row_incomplete(cause, limit)
        }
        Ok(SmtProofCheck::Fault(_)) => row_failed(),
        Err(rejection) => {
            let CertificateRejection { rule, at } = rejection;
            let at = match SharedCertificateLocus::try_new(at, output_owner) {
                Ok(at) => at,
                Err((at, failure)) => {
                    return Err(ModelCheckSettlementError::OutputAdmission {
                        rejection: CertificateRejection { rule, at },
                        failure,
                    });
                }
            };
            row_inconclusive(InconclusiveCause::CertificateRejected { rule, at })
        }
    })
}

#[cfg(test)]
fn unlimited_test_output_owner() -> OutputAdmission {
    OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: u64::MAX,
        output_bytes: u64::MAX,
    })
}

#[cfg(test)]
mod replay_materialization_settlement_tests {
    use super::{row_refused, ModelCheckSettlementError, ReplayRefusal};
    use fsl_foundation::budget::OutputAdmissionFailure;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-259-AC-7")]
    fn replay_materialization_refusals_remain_typed_settlement_errors() {
        let failure = OutputAdmissionFailure::OutputBytes {
            limit: 12,
            consumed: 8,
            requested: 5,
        };
        let Err(ModelCheckSettlementError::ReplayMaterialization(refusal)) =
            row_refused(ReplayRefusal::OutputAdmission(failure))
        else {
            panic!("output admission must retain the original replay refusal")
        };
        let ReplayRefusal::OutputAdmission(actual) = *refusal else {
            panic!("output admission must retain the original replay refusal")
        };
        assert_eq!(actual, failure);

        assert!(matches!(
            row_refused(ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                requested: 4096,
            }),
            Err(ModelCheckSettlementError::ReplayMaterialization(refusal)) if matches!(
                refusal.as_ref(),
                ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: 4096 }
            )
        ));
        assert!(matches!(
            row_refused(ReplayRefusal::ReplayMaterializationReservationSizeOverflow),
            Err(ModelCheckSettlementError::ReplayMaterialization(refusal))
                if matches!(
                    refusal.as_ref(),
                    ReplayRefusal::ReplayMaterializationReservationSizeOverflow
                )
        ));
    }
}

#[cfg(test)]
mod family_incomplete_settlement_tests {
    use super::{
        row_of_check, ClosureRefusal, Execution, ModelCheckSettlementError, SharedCertificateLocus,
    };
    use fsl_foundation::semantic_incomplete::SemanticIncomplete;
    use fsl_replay_base::certificate::closure::vocabulary::CertificateRejection;
    use fsl_replay_base::proof_result::{SettlementBasis, TerminalValue};
    use fsl_replay_base::result::terminal_data::IncompleteCause;
    use fsl_replay_certificate_check::certificate::closure::TemporalCertificateCheck;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    fn output_owner() -> fsl_foundation::budget::OutputAdmission {
        fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: u64::MAX,
                output_bytes: u64::MAX,
            },
        )
    }

    #[test]
    #[trace("FR-090-AC-27", "FR-259-AC-7")]
    fn rejected_locus_denial_keeps_rule_locus_and_typed_owner_failure() {
        use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
        use fsl_replay_base::proof_result::certificate_locus::CertificateLocus;
        use fsl_replay_base::proof_result::certificate_rule::CertificateRule;
        use fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError;

        let locus = "/proof/rejected".to_owned();
        let original_ptr = locus.as_ptr();
        let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let result = row_of_check(
            Ok(TemporalCertificateCheck::Rejected(CertificateRejection {
                rule: CertificateRule::ShapeMismatch,
                at: CertificateLocus::CertificatePointer(locus),
            })),
            || panic!("a rejected certificate cannot be accepted"),
            &mut owner,
        );
        let Err(ModelCheckSettlementError::OutputAdmission { rejection, failure }) = result else {
            panic!("the original output-owner denial must remain typed")
        };
        assert_eq!(rejection.rule, CertificateRule::ShapeMismatch);
        let CertificateLocus::CertificatePointer(locus) = rejection.at else {
            panic!("the original native locus kind must be retained")
        };
        assert_eq!(locus, "/proof/rejected");
        assert_eq!(locus.as_ptr(), original_ptr);
        assert_eq!(
            failure,
            OutputAdmissionFailure::OutputBytes {
                limit: 0,
                consumed: 0,
                requested: u64::try_from(SharedCertificateLocus::fixture_retained_bytes()).unwrap(),
            }
        );
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn temporal_settlement_preserves_family_cause_without_a_meter_limit() {
        let cause = SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        };
        let code_ptr = cause.code.as_ptr();
        let mut owner = output_owner();
        let row = row_of_check(
            Ok(TemporalCertificateCheck::FamilyIncomplete(Box::new(cause))),
            || panic!("an incomplete certificate is not accepted"),
            &mut owner,
        )
        .expect("a semantic incomplete report needs no native construction");

        assert_eq!(row.basis, SettlementBasis::Unavailable);
        assert_eq!(row.limit_reached, None);
        let TerminalValue::Incomplete(IncompleteCause::FamilySemanticIncomplete(actual)) =
            &row.value
        else {
            panic!("the original semantic incomplete remains the terminal cause");
        };
        assert_eq!(actual.code, "unavailable_observation");
        assert_eq!(actual.code.as_ptr(), code_ptr);
        assert_eq!(actual.cause, "missing-required-valuation");
        assert!(matches!(
            &actual.fields,
            fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None)
        ));
        assert_eq!(actual.occurrence_index, Some(2));
        assert!(actual.value_path.is_none());
        assert!(actual.source.is_none());
    }
    #[trace("FR-259-AC-7", "FR-259-AC-8")]
    #[test]
    fn checker_identity_resources_never_settle_certified_or_failed() {
        use fsl_eval::automaton::{KeyRefusal, TranslationRefusal};
        use fsl_foundation::diagnostic::EncodingRefusal;
        for error in [
            EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                1000,
                1001,
            )),
            EncodingRefusal::Allocation { requested: 4096 },
        ] {
            for refusal in [
                ClosureRefusal::Canonical(error.clone()),
                ClosureRefusal::Key(KeyRefusal::Canonical(error.clone())),
                ClosureRefusal::Item(
                    fsl_replay_base::model_check::item::ItemRefusal::Translation(
                        TranslationRefusal::Key(KeyRefusal::Canonical(error.clone())),
                    ),
                ),
            ] {
                let mut owner = output_owner();
                let settled = row_of_check(
                    Err(refusal),
                    || panic!("a resource stop cannot accept"),
                    &mut owner,
                );
                if let EncodingRefusal::Allocation { requested } = &error {
                    let Err(ModelCheckSettlementError::NativeConstruction(stop)) = settled else {
                        panic!("a physical allocator failure publishes no record");
                    };
                    assert_eq!(stop.allocation_requested, Some(*requested));
                    assert_eq!(stop.cause, fsl_foundation::diagnostic::ALLOCATION_FAILED);
                    assert_eq!(stop.limit, None);
                    continue;
                }
                let row = settled.expect("canonical byte limits retain their structured cause");
                assert!(matches!(row.value, TerminalValue::Incomplete(_)));
                assert_eq!(row.execution, Execution::ResourceIncomplete);
                assert_eq!(row.canonical_refusal, Some(error.clone()));
            }
        }
    }
}

#[cfg(test)]
mod diagnostic_handoff_tests {
    use super::*;
    use filament_exact::{CancelCause, Charge, ChargePoint, Integer, ScalarLimits};
    use fsl_foundation::budget::{
        BudgetStop, DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticWarningStream,
        VerdictCancellation,
    };
    use ix_trace_rs::trace;

    #[trace("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
    #[test]
    fn native_model_terminal_handoff_keeps_stream_storage_and_verdict_phase() {
        let outcome = ModelCheckOutcome::<ModelTransition>::BoundReached {
            depth: 0,
            stats: RunStats::default(),
        };
        let mut request_owner = unlimited_test_output_owner();
        let mut record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("a bound-reached verdict has no certificate to check"),
            |_, _| panic!("a bound-reached verdict has no counterexample to replay"),
        )
        .expect("bound-reached outcome settles");
        let caller = Cancel::new();
        let _counting = caller.count_charges();
        let snapshot = VerdictCancellation::capture(&caller);
        store_model_record_cancellation(&mut record, Some(snapshot));
        let limits = filament_canonical::Limits::new(1024);
        let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
            .expect("canonical native transition");
        let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
            .expect("canonical native transition");
        record.warnings = vec![RecordWarning::LoadBufferingShape {
            load: load.clone(),
            store: store.clone(),
        }]
        .into();
        let pair_bytes = u64::try_from(
            std::mem::size_of::<RecordWarning>() + load.retained_bytes() + store.retained_bytes(),
        )
        .expect("finite fixture payload");
        let retained_bytes =
            fsl_replay_base::shared_wire::diagnostic::DiagnosticStreamReservation::retained_bytes()
                + pair_bytes;
        let grant = DiagnosticGrant {
            retained_bytes,
            scalar_limits: ScalarLimits {
                integer_bits: 0,
                decimal_digits: 0,
                scale_expansion: 0,
                text_input_bytes: 0,
                text_scalars: 0,
                normalized_scalars: 0,
                unit_edges: 0,
                value_occurrences: 0,
                work_units: 0,
                result_units: 0,
                projection_bytes: 0,
            },
            max_candidates: 0,
        };
        let owner = grant.budget(&caller);
        let reservation =
            fsl_replay_base::shared_wire::diagnostic::DiagnosticStreamReservation::new(&owner)
                .expect("admit the shared envelope before diagnostic work");
        owner
            .retain(pair_bytes)
            .expect("admit pair storage before retaining it");
        let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
        let pair_storage = warnings.as_ptr();
        let stop = owner
            .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
            .expect_err("the actual diagnostic work grant denies its first charge");
        assert!(matches!(&stop, BudgetStop::Accounting(denied)
            if denied.limit == 0 && denied.consumed == 0));
        let cause = DiagnosticCause::from_native(DiagnosticStop::Budget(stop), None, &grant)
            .expect("preserve the actual native denial by move");
        record.load_buffering_diagnostics =
            Some(reservation.finish(DiagnosticWarningStream::Incomplete {
                warnings,
                cause,
                usage: owner.usage(),
            }));
        owner.cancel(CancelCause::Deadline);
        assert!(matches!(
            owner.charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one())),
            Err(BudgetStop::Cancelled(CancelCause::Deadline))
        ));
        let usage_before = owner.usage();
        let terminal = model_terminal(record, RequestIndex::new(7), BackendId::new("en-1"))
            .expect("actual native record projects to its terminal record");
        assert!(matches!(
            terminal.value(),
            TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 0 })
        ));
        assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
        assert_eq!(
            terminal
                .verdict_cancellation()
                .expect("phase authority")
                .cause(),
            None
        );
        assert_eq!(
            terminal.warnings().count(),
            1,
            "stream pairs are not duplicated into legacy warnings"
        );
        assert!(matches!(
            terminal.warnings().next(),
            Some(fsl_replay_base::proof_result::RecordedWarningView::LoadBufferingShape { .. })
        ));
        let stream = terminal
            .load_buffering_diagnostics()
            .expect("original stream");
        let DiagnosticWarningStream::Incomplete {
            warnings,
            cause,
            usage,
        } = stream.native()
        else {
            panic!("an incomplete prefix cannot become complete");
        };
        assert_eq!(
            warnings.as_ptr(),
            pair_storage,
            "terminal projection does not clone the pair vector"
        );
        assert!(
            matches!(cause.native_stop(), Some(DiagnosticStop::Budget(BudgetStop::Accounting(denied)))
            if denied.limit == 0 && denied.consumed == 0)
        );
        assert_eq!(*usage, usage_before);
        assert_eq!(
            owner.usage(),
            usage_before,
            "projection consumes no new diagnostic allowance"
        );
        assert_eq!(usage.retained_bytes, retained_bytes);
        assert_eq!(caller.tripped(), None);
        assert_eq!(caller.charges(), 0);
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
    #[test]
    fn native_model_terminal_handoff_moves_zero_grant_stream_on_genuine_cancellation() {
        let caller = Cancel::new();
        let limits = ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        };
        let grant = DiagnosticGrant {
            retained_bytes: 0,
            scalar_limits: limits,
            max_candidates: 0,
        };
        let owner = grant.budget(&caller);
        caller.cancel(CancelCause::Requested);
        let mut verdict_meter = filament_exact::Meter::new(limits).with_cancel(caller.clone());
        verdict_meter
            .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
            .expect_err("actual verdict work polls its cancelled caller");
        let source = caller.tripped().expect("actual verdict cancellation");
        let snapshot = VerdictCancellation::capture(&caller);
        let outcome = ModelCheckOutcome::<ModelTransition>::Stopped {
            cause: IncompleteCause::Cancelled { source },
            limit: None,
            stats: RunStats::default(),
        };
        let mut request_owner = unlimited_test_output_owner();
        let mut record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("cancelled work has no proof"),
            |_, _| panic!("cancelled work has no counterexample"),
        )
        .expect("cancelled outcome settles");
        store_model_record_cancellation(&mut record, Some(snapshot));
        let diagnostic_stop = owner
            .retain(1)
            .expect_err("diagnostics observe the actual request cancellation without polling it");
        let cause =
            DiagnosticCause::from_native(DiagnosticStop::Budget(diagnostic_stop), None, &grant)
                .expect("move the original fixed native cause");
        let usage = owner.usage();
        record.load_buffering_diagnostics = Some(
            fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream::from_inline(
                DiagnosticWarningStream::Incomplete {
                    warnings: vec![],
                    cause,
                    usage,
                },
            )
            .expect("zero-grant cancellation needs no shared allocation"),
        );
        let terminal =
            cancelled_model_terminal(record, RequestIndex::new(4), BackendId::new("en-1"), source);
        assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
        assert!(matches!(
            terminal.value(),
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            })
        ));
        let stream = terminal
            .load_buffering_diagnostics()
            .expect("cancellation cannot drop the stream");
        let DiagnosticWarningStream::Incomplete {
            warnings,
            cause,
            usage: actual,
        } = stream.native()
        else {
            panic!("a denied diagnostic charge cannot become complete");
        };
        assert!(warnings.is_empty());
        assert!(matches!(
            cause.native_stop(),
            Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
                CancelCause::Requested
            )))
        ));
        assert_eq!(*actual, usage);
        assert_eq!(owner.usage(), usage);
        assert_eq!(usage.retained_bytes, 0);
    }

    #[trace("FR-226-AC-13", "FR-276-AC-4")]
    #[test]
    fn native_model_terminal_handoff_keeps_genuine_verdict_cancellation() {
        let caller = Cancel::new();
        caller.cancel(CancelCause::Requested);
        let mut meter = filament_exact::Meter::new(ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        })
        .with_cancel(caller.clone());
        meter
            .charge(Charge::new(ChargePoint::CollectionVisit).work(Integer::one()))
            .expect_err("the genuine verdict charge polls its cancelled caller");
        let source = caller.tripped().expect("original verdict-phase denial");
        let outcome = ModelCheckOutcome::<ModelTransition>::Stopped {
            cause: IncompleteCause::Cancelled { source },
            limit: None,
            stats: RunStats::default(),
        };
        let mut request_owner = unlimited_test_output_owner();
        let mut record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("cancelled work produced no proof"),
            |_, _| panic!("cancelled work produced no counterexample"),
        )
        .expect("cancelled outcome settles");
        let snapshot = VerdictCancellation::capture(&caller);
        store_model_record_cancellation(&mut record, Some(snapshot));
        let terminal = model_terminal(record, RequestIndex::new(2), BackendId::new("en-1"))
            .expect("cancelled native settlement projects unchanged");
        assert!(matches!(
            terminal.value(),
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            })
        ));
        assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
        assert_eq!(
            terminal
                .verdict_cancellation()
                .expect("actual snapshot")
                .cause(),
            Some(CancelCause::Requested)
        );
        assert!(
            terminal.load_buffering_diagnostics().is_none(),
            "the model-only settlement has no protocol diagnostic producer"
        );
    }
}

#[cfg(test)]
mod shared_stop_outcome_tests {
    use super::*;
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    #[trace("FR-126-AC-26", "FR-169-AC-8", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_stop_outcome_updates_stats_and_forwards_original_cause_handle() {
        let cause = std::sync::Arc::new(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        });
        let stats = RunStats {
            product_states: 3,
            ..RunStats::default()
        };
        let outcome = ModelCheckOutcome::<ModelTransition>::StoppedShared {
            cause: std::sync::Arc::clone(&cause),
            limit: None,
            stats: RunStats::default(),
        }
        .with_stats(stats);
        assert_eq!(outcome.stats(), stats);

        let mut request_owner = unlimited_test_output_owner();
        let record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("a stopped run has no certificate to check"),
            |_, _| panic!("a stopped run has no counterexample to replay"),
        )
        .expect("sharing an already admitted stop cannot fail settlement");
        assert_eq!(record.exploration, Some(stats));
        let TerminalValue::IncompleteShared(retained) = record.value else {
            panic!("a non-limit shared cause remains shared in the terminal row");
        };
        assert!(std::sync::Arc::ptr_eq(&cause, &retained));
    }
}

#[cfg(test)]
mod retained_terminal_tests {
    use super::*;
    use filament_exact::{CancelCause, Integer, Rational};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_replay_base::proof_result::settling::storage_value;
    use fsl_replay_base::result::terminal_data::ExactRational;
    use ix_trace_rs::trace;

    fn record_with(value: TerminalValue) -> ModelCheckRecord {
        let mut request_owner = unlimited_test_output_owner();
        let mut record = settle(
            ModelCheckOutcome::<ModelTransition>::BoundReached {
                depth: 1,
                stats: RunStats::default(),
            },
            &ModelCheckLimits::default(),
            &mut request_owner,
            |_, _| panic!("a bound-reached run has no certificate"),
            |_, _| panic!("a bound-reached run has no counterexample"),
        )
        .expect("bound-reached settlement");
        record.value = value;
        record
    }

    fn dynamically_retained_cause() -> IncompleteCause {
        IncompleteCause::PrecisionBudget {
            lower: Box::new(ExactRational::new(Rational::from_integer(Integer::from(
                0_i64,
            )))),
            upper: Box::new(ExactRational::new(Rational::from_integer(Integer::from(
                1_i64,
            )))),
        }
    }

    #[trace("FR-226-AC-6")]
    #[test]
    fn model_terminal_retention_splits_value_and_returns_original_on_denial() {
        let cause = dynamically_retained_cause();
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        });
        let (terminal, native) = retain_model_terminal(
            record_with(TerminalValue::Incomplete(cause)),
            RequestIndex::new(3),
            BackendId::new("en-1"),
            &mut owner,
            |_| None::<()>,
        )
        .expect("the owner admits one shared source");
        let fsl_replay_base::proof_result::TerminalValue::IncompleteShared(terminal_cause) =
            storage_value(&terminal)
        else {
            panic!("the terminal keeps its funded shared native cause")
        };
        let fsl_replay_base::proof_result::TerminalValue::IncompleteShared(native_cause) =
            native.value.native_value()
        else {
            panic!("the model view keeps the sibling handle")
        };
        assert!(std::sync::Arc::ptr_eq(terminal_cause, native_cause));

        let mut denied_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: 0,
        });
        let denied_cause = dynamically_retained_cause();
        let denied_lower = match &denied_cause {
            IncompleteCause::PrecisionBudget { lower, .. } => lower.as_ref() as *const _,
            _ => unreachable!("the dynamic retention fixture has a precision source"),
        };
        let error = retain_model_terminal(
            record_with(TerminalValue::Incomplete(denied_cause)),
            RequestIndex::new(3),
            BackendId::new("en-1"),
            &mut denied_owner,
            |_| None::<()>,
        )
        .expect_err("the owner refuses an unfunded source");
        let ModelCheckTerminalRetentionError::OutputAdmission { original, failure } = error else {
            panic!("the owner denial retains the source record")
        };
        assert!(matches!(
            &original.value,
            TerminalValue::Incomplete(IncompleteCause::PrecisionBudget { .. })
        ));
        let TerminalValue::Incomplete(IncompleteCause::PrecisionBudget { lower, .. }) =
            &original.value
        else {
            unreachable!("the denied source remains the original precision cause")
        };
        assert!(std::ptr::eq(denied_lower, lower.as_ref()));
        assert!(matches!(
            failure,
            OutputAdmissionFailure::OutputBytes { limit: 0, .. }
        ));
        assert_eq!(denied_owner.output_bytes(), 0);

        let mut invalid_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        });
        let error = retain_model_terminal(
            record_with(TerminalValue::Refuted),
            RequestIndex::new(3),
            BackendId::new("en-1"),
            &mut invalid_owner,
            |_| None::<()>,
        )
        .expect_err("a refuted value needs reproduced evidence before splitting");
        assert!(matches!(
            error,
            ModelCheckTerminalRetentionError::Terminal {
                refusal: TerminalRecordRefusal::RefutedWithoutCounterexample,
                ..
            }
        ));
        assert_eq!(invalid_owner.output_bytes(), 0);
    }

    #[trace("FR-226-AC-6", "FR-226-AC-13")]
    #[test]
    fn model_terminal_retention_shares_original_warnings_and_restores_them_on_denial() {
        let limits = filament_canonical::Limits::new(1024);
        let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
            .expect("canonical load transition");
        let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
            .expect("canonical store transition");
        let load_operation = load.operation().as_ptr();
        let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
        let warnings_storage = warnings.as_ptr();
        let mut record = record_with(TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }));
        record.warnings = warnings.into();

        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        });
        let (terminal, native) = retain_model_terminal(
            record,
            RequestIndex::new(3),
            BackendId::new("en-1"),
            &mut owner,
            |_| None::<()>,
        )
        .expect("the original warning list and value share one admitted source transaction");
        assert_eq!(native.warnings.as_ptr(), warnings_storage);
        let [RecordWarning::LoadBufferingShape { load, .. }] = &native.warnings[..] else {
            panic!("the native record retains its original warning");
        };
        assert_eq!(load.operation().as_ptr(), load_operation);
        assert_eq!(terminal.warnings().count(), 1);

        let mut value_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: u64::MAX,
        });
        retain_model_terminal(
            record_with(TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested,
            })),
            RequestIndex::new(3),
            BackendId::new("en-1"),
            &mut value_owner,
            |_| None::<()>,
        )
        .expect("the value-only baseline is admitted");
        let value_only_bytes = value_owner.output_bytes();

        let limits = filament_canonical::Limits::new(1024);
        let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
            .expect("canonical load transition");
        let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
            .expect("canonical store transition");
        let load_operation = load.operation().as_ptr();
        let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
        let warnings_storage = warnings.as_ptr();
        let mut record = record_with(TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }));
        record.warnings = warnings.into();
        let mut denied_owner = OutputAdmission::new(OutputAdmissionLimits {
            work_units: 0,
            output_bytes: value_only_bytes,
        });
        let error = retain_model_terminal(
            record,
            RequestIndex::new(3),
            BackendId::new("en-1"),
            &mut denied_owner,
            |_| None::<()>,
        )
        .expect_err("the same owner must admit the extra warning source too");
        let ModelCheckTerminalRetentionError::OutputAdmission { original, failure } = error else {
            panic!("the denial returns the original full native record");
        };
        assert_eq!(denied_owner.output_bytes(), 0);
        assert!(matches!(
            failure,
            OutputAdmissionFailure::OutputBytes { .. }
        ));
        assert_eq!(original.warnings.as_ptr(), warnings_storage);
        let [RecordWarning::LoadBufferingShape { load, .. }] = &original.warnings[..] else {
            panic!("warning denial keeps the original warning");
        };
        assert_eq!(load.operation().as_ptr(), load_operation);
        assert!(matches!(
            original.value,
            TerminalValue::Incomplete(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            })
        ));
    }
}

/// A failed counterexample replay produced no terminal value.
fn row_without_replay_value() -> Row {
    use filament_semantic_value::catalog::Category;
    use fsl_replay_base::result::{DisagreementCause, ReplayResultVerdict};
    row_inconclusive(InconclusiveCause::ReplayParity(
        DisagreementCause::NoValue {
            proved: ReplayResultVerdict::from_category(Category::Violation),
            replayed: ReplayResultVerdict::from_category(Category::Incomplete),
        },
    ))
}

#[cfg(test)]
mod replay_identity_settlement_tests {
    use super::{row_refused, ModelCheckSettlementError, ModelTraceRefusal, ReplayRefusal};
    use fsl_foundation::diagnostic::{EncodingRefusal, LimitExceeded};
    use fsl_foundation::Setting;
    use fsl_replay_base::proof_result::{InconclusiveCause, TerminalValue};
    use ix_trace_rs::trace;

    fn replay(error: EncodingRefusal) -> ReplayRefusal {
        ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::Identity(error)))
    }

    /// FR-255-AC-1: a replay identity limit settles `inconclusive` carrying the
    /// limit, an allocation failure takes the native allocation path, and a
    /// missing encoding stays an ordinary refused replay.
    #[test]
    #[trace("FR-255-AC-1")]
    fn a_replay_identity_refusal_settles_by_its_kind() {
        let limit = LimitExceeded::new(Setting::IdentityInputBytes, 7, 9);
        let row = row_refused(replay(EncodingRefusal::Limit(limit.clone())))
            .expect("a limit settles a row");
        assert!(matches!(
            row.value,
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefusedAtLimit { limit: carried, .. })
                if *carried == limit
        ));
        assert!(matches!(
            row_refused(replay(EncodingRefusal::Allocation { requested: 64 })),
            Err(ModelCheckSettlementError::NativeConstruction(stop))
                if stop.allocation_requested == Some(64)
        ));
        let row = row_refused(replay(EncodingRefusal::NoEncoding("x".to_owned())))
            .expect("a missing encoding settles a row");
        assert!(matches!(
            row.value,
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(_))
        ));
    }
}
