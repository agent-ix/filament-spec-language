// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-127 (ADR-018 V-1, V-4 to V-7, LA-3): the one settlement map from an
//! EN-1 outcome to an FSpec FR-331 terminal record.
//!
//! Ordinary settlement uses the exact method result and concrete witness.
//! When independent checking is selected the caller supplies replay data
//! for the original request. A checked `Holds` outcome uses the core's checker of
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

/// The C6 boundary consumes one original method result. The caller binds the
/// subject, output owner and verification services in the settlement context.
pub trait RuntimeSettlement<T: SubjectTransition = ModelTransition> {
    /// Only this engine's opaque checked result may enter this settlement.
    type BoundOutcome: fsl_replay_base::model_check::outcome::BoundRuntimeOutcome<T>;
    /// Record consumed by the analyzer for this subject.
    type Record;
    /// Original typed settlement failure, including requested verification.
    type Error: std::error::Error;

    /// Verify the original subject and claim owners before consuming the result.
    /// Preserve the exact ordinary outcome and perform only selected work.
    ///
    /// # Errors
    /// Propagate a failed settlement or evidence operation without retry.
    #[implements("FR-127-AC-22")]
    fn settle(
        &mut self,
        outcome: Self::BoundOutcome,
        mode: fsl_foundation::evidence::EvidenceMode,
    ) -> Result<Self::Record, Self::Error>;
}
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

use fsl_eval::context::EvalContext;

use crate::settling::attach_warnings;
use crate::settling::{record_provenance, settled_record, RetainedProvenance, SettledEvidence};
use crate::TerminalRecord;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::model::ProtocolDefinition;
use fsl_eval::simulation::protocol::{
    live_instance_bound, ProtocolTransition, ResolvedMemory, SubjectMemory, WeakAccessShape,
};
use fsl_eval::simulation::{ExpansionFailure, SubjectTransition};
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_base::model_check::outcome::{
    MemoryCause, ModelCheckOutcome, ReductionCause, RunStats,
};
use fsl_replay_base::proof_result::proof_certificate::ProofCertificate;
#[cfg(test)]
use fsl_replay_base::proof_result::RecordWarning;
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, InstanceBound, MemoryBound, MemoryBoundMember, ProofBasis,
    SettlementBasis, SharedCertificateLocus, StaleIdentity, StatedInstanceBound, StatedMemoryBound,
    TerminalRecordRefusal, TerminalValue, UnavailabilityCause, WeakAccessFailure,
};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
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
    ctx: &mut EvalContext<'_>,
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
        match check_global_conformance_pending(request, output_owner, ctx)
            .map_err(|error| ModelCheckSettlementError::ReplayMaterialization(Box::new(error)))?
        {
            GlobalConformanceScan::Absent => {}
            GlobalConformanceScan::Pending(counterexample) => {
                outcome = ModelCheckOutcome::Violated {
                    counterexample,
                    stats,
                }
            }
            GlobalConformanceScan::Stopped(stop) => {
                outcome = ModelCheckOutcome::Stopped { stop, stats }
            }
        }
    }
    let certificate = ProtocolCertificateRequest {
        subject: crate::settling::copy_protocol_subject(request.subject, ctx)
            .map_err(|stop| settlement_stop(ctx, stop))?,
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
        match global_conformance_has_unchecked_premises(request, ctx) {
            Ok(true) => Certification::Uncertified,
            Ok(false) => Certification::Certified,
            Err(ReplayRefusal::Stopped(stop)) => {
                outcome = ModelCheckOutcome::Stopped {
                    stats: outcome.stats(),
                    stop: *stop,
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
        ctx,
        |payload, _, ctx| replay_global_conformance(request, payload, ctx),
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

/// Method for source-derived finite induction over the checked model.
pub const FINITE_INDUCTION: &str = "finite-induction";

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
        self.inner.into_source()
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

    fn into_source(mut self) -> Option<ModelCheckOutcome<T>> {
        match self.source {
            RetainedModelCheckSource::Holds { certificate, stats } => {
                Some(ModelCheckOutcome::Holds { certificate, stats })
            }
            RetainedModelCheckSource::ViolatedInRecord { stats } => {
                self.record.counterexample.take().map(|counterexample| {
                    ModelCheckOutcome::Violated {
                        counterexample,
                        stats,
                    }
                })
            }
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

    fn has_source(&self) -> bool {
        matches!(
            &self.source,
            RetainedModelCheckSource::Holds { .. }
                | RetainedModelCheckSource::ViolatedInRecord { .. }
                | RetainedModelCheckSource::ViolatedInSource { .. }
        )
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

/// The record of `value`. The callers retain the native finding or enforce
/// the independently reproduced counterexample gate for a refutation.
#[implements("FR-289-AC-3")]
fn record_of_value<T: SubjectTransition>(
    request_index: RequestIndex,
    backend: BackendId,
    value: TerminalValue,
    finding: Option<&TemporalCounterexample<T>>,
) -> TerminalRecord {
    if matches!(value.native_value(), TerminalValue::Refuted) {
        match finding {
            Some(finding) => crate::settling::engine_finding_record_value(
                request_index, backend, finding, value,
            ),
            None => crate::settling::checked_record_value(request_index, backend, value),
        }
    } else {
        settled_record(request_index, backend, value, SettledEvidence::default())
    }
}

/// Convert the independently owned diagnostic field without a fallible result.
/// All verdict and evidence fields move unchanged, and the converter retains
/// its own admission policy. This transfer allocates nothing and supplies no
/// diagnostic completion or provenance authority.
#[implements("FR-226-AC-6", "FR-226-AC-16", "FR-1030-AC-13")]
fn map_model_diagnostics<T: SubjectTransition, D, E>(
    record: ModelCheckRecord<T, D>,
    convert: impl FnOnce(Option<D>) -> Option<E>,
) -> ModelCheckRecord<T, E> {
    match try_map_model_diagnostics(record, |original| {
        Ok::<_, (Option<D>, core::convert::Infallible)>(convert(original))
    }) {
        Ok(record) => record,
        Err((_, never)) => match never {},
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
    let model = map_model_diagnostics(record, |original| {
        diagnostic = original;
        None::<fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream>
    });
    let mut previous = None;
    let terminal = terminal.map_load_buffering_diagnostics(|original| {
        previous = original;
        diagnostic
    });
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
        retained_metadata,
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
        counterexample,
        finding,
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
            retained_metadata,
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
            hints,
            warnings,
            load_buffering_diagnostics,
            verdict_cancellation,
            memory_bound,
            instance_bound,
            exploration,
            checker,
            transfer_context,
        )
        .with_finding(finding)),
        Err((load_buffering_diagnostics, original)) => Err((
            model_record_from_parts(
                retained_metadata,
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
                hints,
                warnings,
                load_buffering_diagnostics,
                verdict_cancellation,
                memory_bound,
                instance_bound,
                exploration,
                checker,
                transfer_context,
            )
            .with_finding(finding),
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
        failure: filament_exact::Stop,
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
        IncompleteCause::Stopped {
            stop: Box::new(crate::settling::cancellation_stop(source)),
        },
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
/// Returns the original record and typed failure if its refuted value lacks
/// both a reproduced counterexample and a native unchecked finding, or the
/// request owner refuses shared storage.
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
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    diagnostic_link: impl FnOnce(
        Option<&fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream>,
    ) -> Option<DLink>,
) -> Result<(TerminalRecord, ModelCheckRecord<T, DLink>), ModelCheckTerminalRetentionError<T>> {
    if matches!(record.value.native_value(), TerminalValue::Refuted)
        && record.counterexample.is_none()
        && record.finding.is_none()
    {
        return Err(ModelCheckTerminalRetentionError::Terminal {
            original: record,
            refusal: TerminalRecordRefusal::RefutedWithoutCounterexample,
        });
    }

    let verdict_cancellation = model_record_cancellation(&record);
    let ModelCheckRecord {
        retained_metadata,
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
        counterexample,
        finding,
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
        match warnings.try_split_with_value(value, bounds, storage) {
            Ok(parts) => parts,
            Err((warnings, value, failure)) => {
                return Err(ModelCheckTerminalRetentionError::OutputAdmission {
                    original: model_record_from_parts(
                        retained_metadata,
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
                        hints,
                        warnings,
                        load_buffering_diagnostics,
                        verdict_cancellation,
                        memory_bound,
                        instance_bound,
                        exploration,
                        checker,
                        transfer_context,
                    )
                    .with_finding(finding),
                    failure,
                });
            }
        };
    let diagnostic_link = diagnostic_link(load_buffering_diagnostics.as_ref());

    let terminal = record_of_value(request_index, backend, terminal_value, finding.as_deref());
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
            retained_metadata,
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
            hints,
            warnings,
            diagnostic_link,
            verdict_cancellation,
            memory_bound,
            instance_bound,
            exploration,
            checker,
            transfer_context,
        )
        .with_finding(finding),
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
/// `refuted` value with neither a reproduced counterexample nor a native
/// unchecked finding.
#[implements("FR-226-AC-6")]
#[implements("FR-226-AC-13", "FSpec-FR-331-AC-82")]
#[implements("FR-1030-AC-13")]
#[implements("FR-289-AC-3")]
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
        finding,
        load_buffering_diagnostics,
        warnings,
        ..
    } = record;
    if matches!(value.native_value(), TerminalValue::Refuted)
        && counterexample.is_none()
        && finding.is_none()
    {
        return Err(TerminalRecordRefusal::RefutedWithoutCounterexample);
    }
    let terminal = record_of_value(request_index, backend, value, finding.as_deref());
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
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<TerminalRecord, filament_exact::Stop> {
    let original = std::mem::replace(&mut record.value, TerminalValue::Failed);
    let (terminal_value, record_value) = match original.try_split_for_retention(bounds, storage) {
        Ok(values) => values,
        Err((value, failure)) => {
            record.value = value;
            return Err(failure);
        }
    };
    record.value = record_value;
    let terminal = record_of_value(request_index, backend, terminal_value, record.finding());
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
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    settle_model_check_observing(outcome, request, output_owner, ctx, None)
}

/// Settle an ordinary EN-1 run without preparing a certificate subject or
/// opening a replay route. The producer supplies the concrete finding for
/// a refutation and skips proof evidence construction.
///
/// # Errors
/// Preserves typed native settlement failures and refuses checked-route
/// outcomes that would require a verifier.
#[implements("FR-127-AC-1")]
pub fn settle_model_check_unchecked(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    settle_without_checker(outcome, limits, output_owner, ctx)
}

/// Settle an ordinary exact refutation from its concrete counterexample.
///
/// The witness is retained as the decisive result without opening an
/// independent replay route. Other outcomes use the ordinary unchecked
/// settlement path.
#[implements("FR-127-AC-21")]
pub fn settle_model_check_ordinary(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    match outcome {
        ModelCheckOutcome::Violated {
            counterexample,
            stats,
        } => {
            let mut record = settle_without_checker(
                ModelCheckOutcome::ViolatedUnchecked {
                    counterexample,
                    stats,
                },
                limits,
                output_owner,
                ctx,
            )?;
            record.basis = SettlementBasis::DecisiveCounterexample;
            record.counterexample = record.finding.take();
            Ok(record)
        }
        outcome => settle_without_checker(outcome, limits, output_owner, ctx),
    }
}

/// Settle finite induction without adding exploration counts or running a
/// checker that the method did not provide.
#[implements("FR-127-AC-21", "FR-127-AC-22")]
pub fn settle_model_check_induction(
    depth: std::num::NonZeroU64,
    limits: &ModelCheckLimits,
) -> ModelCheckRecord {
    settle_induction_result(
        ProofBasis::finite_induction(depth),
        EXPLICIT_STATE,
        Some(depth.get()),
        limits,
    )
}

/// Project an ordinary completed native finite-induction result to C6.
#[implements("FR-127-AC-22", "FSpec-FR-520-AC-28")]
pub fn settle_model_check_native_induction(limits: &ModelCheckLimits) -> ModelCheckRecord {
    settle_induction_result(ProofBasis::FiniteInduction, FINITE_INDUCTION, None, limits)
}

fn settle_induction_result(
    basis: ProofBasis,
    method: &str,
    depth: Option<u64>,
    limits: &ModelCheckLimits,
) -> ModelCheckRecord {
    model_record_from_parts(
        None,
        None,
        TerminalValue::Proved {
            basis,
            certification: Certification::Uncertified,
        },
        ResultLabel::Proved,
        SettlementBasis::ClosedScope,
        Execution::Completed,
        Truth::Satisfied,
        method.to_owned(),
        depth,
        limits.used(),
        None,
        Vec::new(),
        Vec::new().into(),
        None,
        None,
        None,
        None,
        None,
        None,
        None,
    )
}

fn settle_without_checker<T: SubjectTransition>(
    outcome: ModelCheckOutcome<T>,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord<T>, ModelCheckSettlementError> {
    let unexpected_check = || {
        ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
            "model-check",
            "unchecked-settlement-has-no-verifier",
        ))
    };
    settle(
        outcome,
        limits,
        output_owner,
        ctx,
        |_, _, _| {
            Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                unexpected_check(),
            )))
        },
        |_, _, _| Err(unexpected_check()),
    )
}

/// Settle a model-check outcome while observing actual independent checker calls.
///
/// The observer receives only the elapsed intervals of reached closure,
/// component or witness checks and must leave execution controls unchanged.
///
/// # Errors
/// Preserves the original settlement error.
pub fn settle_model_check_observing(
    outcome: ModelCheckOutcome,
    request: ModelSettlementRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    observe: Option<&dyn Fn(std::time::Duration)>,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    settle_model_check_product(
        outcome,
        request.limits,
        Some(request.certificate),
        &request.clocks,
        output_owner,
        ctx,
        observe,
        true,
        |payload, owner, ctx| {
            request.replay.and_then(|data| {
                observe_check(observe, || {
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
                        ctx,
                    )
                })
            })
        },
    )
    .map_err(|failure| failure.1)
    .map(SettlementProduct::into_record)
}

/// Settle the exact explorer result without independent certificate checking
/// or counterexample replay. The explorer's exact witness remains in the
/// result record; proof rows are explicitly uncertified.
pub fn settle_model_check_without_independent_evidence(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    clocks: &fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    settle_model_check_product(
        outcome.with_evidence_mode(fsl_foundation::evidence::EvidenceMode::Off),
        limits,
        None,
        clocks,
        output_owner,
        ctx,
        None,
        false,
        |_payload, _owner, _ctx| {
            Err(ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-check-settlement",
                    "independent-evidence-disabled",
                ),
            ))
        },
    )
    .map_err(|failure| failure.1)
    .map(SettlementProduct::into_record)
}

fn observe_check<T>(observe: Option<&dyn Fn(std::time::Duration)>, check: impl FnOnce() -> T) -> T {
    let Some(observe) = observe else {
        return check();
    };
    let start = std::time::Instant::now();
    let result = check();
    observe(start.elapsed());
    result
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
    ctx: &mut EvalContext<'_>,
) -> Result<SettledModelCheck, Box<(ModelCheckOutcome, ModelCheckSettlementError)>> {
    settle_model_check_product(
        outcome,
        request.limits,
        Some(request.certificate),
        &request.clocks,
        output_owner,
        ctx,
        None,
        true,
        |payload, owner, ctx| {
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
                    ctx,
                )
            })
        },
    )
    .map(|inner| SettledModelCheck { inner })
}

#[implements("FR-1030-AC-13")]
#[allow(
    clippy::too_many_arguments,
    reason = "the optional observer adds no authority to the original settlement inputs"
)]
fn settle_model_check_product(
    outcome: ModelCheckOutcome,
    limits: &ModelCheckLimits,
    certificate: Option<&CertificateRequest<'_>>,
    clocks: &fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    observe: Option<&dyn Fn(std::time::Duration)>,
    independent_evidence: bool,
    replay: impl FnOnce(
        &TemporalCounterexample,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<SettlementProduct<ModelTransition>, Box<(ModelCheckOutcome, ModelCheckSettlementError)>>
{
    let retain_transfer = independent_evidence
        && !matches!(
            &outcome,
            ModelCheckOutcome::HoldsUnchecked { .. } | ModelCheckOutcome::ViolatedUnchecked { .. }
        );
    let transfer_storage = if retain_transfer {
        match reserve_temporal_transfer_context(
            certificate.expect("independent evidence requires a certificate request"),
            ctx,
        ) {
            Ok(storage) => storage,
            Err(failure) => return Err(Box::new((outcome, failure))),
        }
    } else {
        None
    };
    let mut settled = settle_with_source(
        outcome,
        limits,
        output_owner,
        ctx,
        |proof, output_owner, ctx| {
            if !independent_evidence {
                return Ok(row_proof(
                    ProofBasis::Exhaustive,
                    Certification::Uncertified,
                    SettlementBasis::ClosedScope,
                ));
            }
            let certificate =
                certificate.expect("independent evidence requires a certificate request");
            let prepared = prepare_model_certificate(certificate, clocks, ctx)?;
            let certificate = prepared.as_ref().unwrap_or(certificate);
            match proof {
                ProofCertificate::Closure(closure) => row_of_check(
                    observe_check(observe, || check_closure(certificate, closure, limits, ctx)),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    ctx,
                ),
                ProofCertificate::Component(components) => row_of_check(
                    observe_check(observe, || {
                        check_components(certificate, components, limits, ctx)
                    }),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    ctx,
                ),
            }
        },
        replay,
    )?;
    if retain_transfer {
        retain_temporal_transfer_context(
            &mut settled.record,
            certificate.expect("independent evidence requires a certificate request"),
            false,
            transfer_storage,
        );
    }
    Ok(settled)
}

#[implements("FR-338-AC-8", "FR-1030-AC-11")]
fn prepare_model_certificate<'r, 'p: 'r>(
    request: &'r CertificateRequest<'p>,
    clocks: &fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    ctx: &EvalContext<'_>,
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
                ctx.bounds().cancel(),
            )
            .map(Some),
        ),
        _ => None,
    };
    let provision = package_provision
        .as_ref()
        .unwrap_or(&request.package_provision);
    if !provision_refused(provision) {
        match fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
            &request.subject,
            request.item,
            request.temporal_clock_selections,
            clocks,
            ctx,
        ) {
            Ok(()) => {}
            Err(error) if missing_source_root(request, &error) => {}
            Err(error) => {
                return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                    error,
                )))
            }
        }
    }
    let Some(package_provision) = package_provision else {
        return Ok(None);
    };
    Ok(Some(CertificateRequest {
        subject: crate::settling::copy_subject(&request.subject, ctx)
            .map_err(|stop| settlement_stop(ctx, stop))?,
        item: request.item,
        temporal_clock_selections: request.temporal_clock_selections,
        smt_encoding: request.smt_encoding,
        package_provision,
    }))
}

/// The clock reader reports the same refusal for an absent declaration and
/// a bad clock on a present declaration. Only the former belongs to the
/// certificate checker's own unlisted-clause refusal (FR-338).
#[implements("FR-338-AC-8", "FR-1030-AC-11")]
fn missing_source_root(request: &CertificateRequest<'_>, error: &ReplayRefusal) -> bool {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    use fsl_replay_base::model_check::item::CheckItem;

    let (
        SubjectPackage::Source { package, .. },
        CheckItem::Clause { claim },
        ReplayRefusal::ModelTrace(trace),
    ) = (request.subject.package, request.item, error)
    else {
        return false;
    };
    matches!(trace.as_ref(), ModelTraceRefusal::ClockSelection(root) if &root.root == claim)
        && !package
            .checked()
            .temporal_clauses()
            .iter()
            .any(|node| node.identity() == claim.node() && node.claim() == claim.origin())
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
    ctx: &EvalContext<'_>,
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
                ctx.bounds().cancel(),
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
            ctx,
        )
        .map_err(|error| ModelCheckSettlementError::ReplayMaterialization(Box::new(error)))?;
    }
    let Some(package_provision) = package_provision else {
        return Ok(None);
    };
    Ok(Some(ProtocolCertificateRequest {
        subject: crate::settling::copy_protocol_subject(&request.subject, ctx)
            .map_err(|stop| settlement_stop(ctx, stop))?,
        item: request.item.clone(),
        temporal_clock_selections: request.temporal_clock_selections,
        package_provision,
        max_store_buffer: request.max_store_buffer,
        max_messages: request.max_messages,
        max_live_instances: request.max_live_instances,
    }))
}

#[implements("FR-1030-AC-13")]
fn reserve_temporal_transfer_context(
    request: &CertificateRequest<'_>,
    ctx: &EvalContext<'_>,
) -> Result<Option<filament_exact::StorageLease>, ModelCheckSettlementError> {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    use fsl_replay_base::model_check::item::CheckItem;
    if request.subject.proof_bounds.is_empty() {
        if let CheckItem::Clause { claim } = request.item {
            let package = match request.subject.package {
                SubjectPackage::Source { package, .. } => package.checked().package_name(),
                SubjectPackage::Package(input) => input.package().package().name(),
            };
            return crate::settling::reserve_transfer_context(
                package,
                claim,
                &request.subject.binding,
                None,
                ctx.builder(),
            )
            .map(Some)
            .map_err(|failure| ModelCheckSettlementError::RunEndAdmission { failure });
        }
    }
    Ok(None)
}

#[implements("FR-1030-AC-13")]
fn retain_temporal_transfer_context(
    record: &mut ModelCheckRecord,
    request: &CertificateRequest<'_>,
    stutter_closure: bool,
    storage: Option<filament_exact::StorageLease>,
) {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    use fsl_replay_base::model_check::item::CheckItem;
    let Some(storage) = storage else { return };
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
            crate::settling::TransferSubject {
                claim,
                binding: &request.subject.binding,
                abstract_initial: None,
                stutter_closure,
            },
            &record.value,
            filament_checked::model::capability::Capability::TemporalSatisfaction,
            None,
            None,
            storage,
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
    ctx: &mut EvalContext<'_>,
) -> Result<TerminalValue, ModelCheckSettlementError> {
    settle_smt_proof_with_evidence(request, outcome, None, limits, output_owner, ctx)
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
    pub fn into_parts(self) -> SmtProofParts {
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
    ctx: &mut EvalContext<'_>,
) -> Result<SmtProofSettlement, ModelCheckSettlementError> {
    let basis = outcome.basis.proof_basis();
    let validated = match validate_smt_proof_basis(request, &outcome.basis, ctx) {
        Ok(validated) => validated,
        Err(stop) => {
            return Ok(SmtProofSettlement {
                value: row_stopped_run(
                    IncompleteCause::Stopped {
                        stop: Box::new(stop),
                    },
                    None,
                )
                .value,
                checker: None,
                query_digests: None,
                cross_check,
            })
        }
    };
    if let Err(rejection) = validated {
        return Ok(SmtProofSettlement {
            value: row_of_smt_check(Err(rejection), basis, ctx)?.value,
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
    let check = check_smt_proof(request, &outcome.basis, certificate, limits, ctx);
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
        value: row_of_smt_check(check, basis, ctx)?.value,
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
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord, ModelCheckSettlementError> {
    let limits = request.limits;
    let certificate = request.certificate;
    let transfer_storage = match &outcome {
        ModelCheckOutcome::HoldsUnchecked { .. } | ModelCheckOutcome::ViolatedUnchecked { .. } => {
            None
        }
        _ => reserve_temporal_transfer_context(certificate, ctx)?,
    };
    let mut record = settle(
        outcome,
        limits,
        output_owner,
        ctx,
        |proof, output_owner, ctx| {
            fsl_replay_certificate_check::certificate::clock_selection::validate_stutter_reading(
                &certificate.subject,
                certificate.item,
                request.reading.is_some(),
                ctx,
            )
            .map_err(|error| ModelCheckSettlementError::ReplayMaterialization(Box::new(error)))?;
            let prepared = prepare_model_certificate(certificate, &request.clocks, ctx)?;
            let certificate = prepared.as_ref().unwrap_or(certificate);
            match proof {
                ProofCertificate::Closure(closure) => row_of_check(
                    check_closure(certificate, closure, limits, ctx),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    ctx,
                ),
                ProofCertificate::Component(components) => row_of_check(
                    check_components_over_stutter_closure(certificate, components, limits, ctx),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    ctx,
                ),
            }
        },
        |payload, owner, ctx| {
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
                    ctx,
                )
            })
        },
    )?;
    retain_temporal_transfer_context(&mut record, certificate, true, transfer_storage);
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
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_using(
        outcome,
        ProtocolSettlementEvidence {
            limits: request.limits,
            certificate: request.certificate,
            clocks: Some(&request.clocks),
        },
        output_owner,
        ctx,
        |payload, owner, ctx| {
            request.replay.and_then(|data| {
                data.protocol(
                    request.certificate,
                    request.limits,
                    &request.clocks,
                    payload,
                    owner,
                    ctx,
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
    ctx: &mut EvalContext<'_>,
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
        ctx,
        |payload, owner, ctx| {
            request.replay.and_then(|data| {
                data.protocol(
                    request.certificate,
                    request.limits,
                    &request.clocks,
                    payload,
                    owner,
                    ctx,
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
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_using(
        outcome,
        ProtocolSettlementEvidence {
            limits: request.limits,
            certificate: request.certificate,
            clocks: Some(&request.clocks),
        },
        output_owner,
        ctx,
        |payload, owner, ctx| {
            request.replay.and_then(|data| {
                data.protocol(
                    request.certificate,
                    request.limits,
                    &request.clocks,
                    payload,
                    owner,
                    ctx,
                )
            })
        },
        false,
    )
}

/// Resolve the memory bound stated by a native protocol result over its original subject.
pub fn native_protocol_memory_bound(
    subject: &ProtocolSubject<'_>,
    max_store_buffer: Option<u64>,
    max_messages: Option<u64>,
) -> Option<MemoryBound> {
    protocol_memory_bound(&subject.memory, max_store_buffer, max_messages, || {
        subject
            .model
            .simulation
            .input
            .protocol_definition(&subject.protocol)
            .is_some_and(|definition| match definition {
                ProtocolDefinition::Source(protocol) => !protocol.channels().is_empty(),
                ProtocolDefinition::Package(form) => !form.channels.is_empty(),
            })
    })
}

/// Settle the original native protocol verdict without preparing a verifier or replay.
/// The caller obtains diagnostics from the native protocol system.
///
/// # Errors
/// Preserves the original settlement error.
pub fn settle_protocol_check_unchecked(
    outcome: ModelCheckOutcome<ProtocolTransition>,
    limits: &ModelCheckLimits,
    memory_bound: Option<MemoryBound>,
    instance_bound: Option<u64>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    let stats = outcome.stats();
    let mut record = settle_without_checker(outcome, limits, output_owner, ctx)?;
    store_model_record_cancellation(
        &mut record,
        Some(fsl_foundation::budget::VerdictCancellation::capture(ctx.bounds().cancel())),
    );
    state_protocol_bounds(&mut record, stats, memory_bound, instance_bound);
    Ok(record)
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
    ctx: &mut EvalContext<'_>,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
    legacy_warnings: bool,
) -> Result<ModelCheckRecord<ProtocolTransition>, ModelCheckSettlementError> {
    settle_protocol_check_product(
        outcome,
        evidence,
        output_owner,
        ctx,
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
    ctx: &mut EvalContext<'_>,
    replay: impl FnOnce(
        &TemporalCounterexample<ProtocolTransition>,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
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
        ctx,
        |proof, output_owner, ctx| {
            let prepared = prepare_protocol_certificate(certificate, clocks, ctx)?;
            let certificate = prepared.as_ref().unwrap_or(certificate);
            match proof {
                ProofCertificate::Closure(closure) => row_of_check(
                    check_protocol_closure(certificate, closure, limits, ctx),
                    || {
                        Ok(row_proof(
                            ProofBasis::Exhaustive,
                            certification,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    ctx,
                ),
                ProofCertificate::Component(components) => row_of_check(
                    check_protocol_components(certificate, components, limits, ctx),
                    || {
                        Ok(row_proof(
                            ProofBasis::Exhaustive,
                            certification,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    ctx,
                ),
            }
        },
        replay,
    )?;
    store_model_record_cancellation(
        &mut product.record,
        Some(fsl_foundation::budget::VerdictCancellation::capture(
            ctx.bounds().cancel(),
        )),
    );
    let bound = protocol_memory_bound(
        &certificate.subject.memory,
        certificate.max_store_buffer,
        certificate.max_messages,
        || diagnostics::has_channels(&certificate.subject),
    );
    if legacy_warnings {
        match diagnostics::load_buffering_warnings(&certificate.subject, ctx) {
            Ok(warnings) => product.record.warnings = warnings.into(),
            // FR-220, FR-126: the pre-check stopped on the budget the run's own
            // construction stopped on, before any state was explored. It decided
            // no shared location, so FR-226 has no shape to warn of, and the
            // record is the run's `Stopped`.
            Err(Some(_)) if stopped => {}
            Err(Some(stop)) => {
                if product.has_source() {
                    let error = match stop {
                        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                            ModelCheckSettlementError::ReplayMaterialization(Box::new(
                                ReplayRefusal::Stopped(ctx.adopt_record(record)),
                            ))
                        }
                        stop => ModelCheckSettlementError::NativeConstruction(stop),
                    };
                    let outcome = product
                        .into_source()
                        .expect("a retained settlement source restores its original outcome");
                    return Err(Box::new((outcome, error)));
                }
                let row = match stop {
                    fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                        row_incomplete(IncompleteCause::Stopped {
                            stop: ctx.adopt_record(record),
                        })
                    }
                    fsl_eval::simulation::ExpansionFailure::Allocation { .. } => {
                        row_incomplete(IncompleteCause::ResourceExhausted)
                    }
                    fsl_eval::simulation::ExpansionFailure::Fault(code)
                        if fsl_foundation::diagnostic::category_of(&code)
                            == Some(
                                filament_semantic_value::catalog::Category::InternalFailure,
                            ) =>
                    {
                        row_failed()
                    }
                    fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_) => {
                        row_failed()
                    }
                    fsl_eval::simulation::ExpansionFailure::Fault(_) => {
                        row_incomplete(IncompleteCause::ResourceExhausted)
                    }
                };
                product.record.value = row.value;
                product.record.label = row.label;
                product.record.basis = row.basis;
                product.record.execution = row.execution;
                product.record.truth = row.truth;
            }
            Err(None) => {
                // The pre-check could not classify a subject the run explored:
                // an internal fault, so the item fails rather than settle
                // without the warnings it owes.
                let failed = row_failed();
                product.clear_counterexample();
                product.record.finding = None;
                product.record.value = failed.value;
                product.record.label = failed.label;
                product.record.basis = failed.basis;
                product.record.execution = failed.execution;
                product.record.truth = failed.truth;
                product.record.hints = Vec::new();
            }
        }
    }
    let instance_bound = diagnostics::activates_on_each(&certificate.subject)
        .then(|| live_instance_bound(certificate.max_live_instances));
    state_protocol_bounds(&mut product.record, stats, bound, instance_bound);
    Ok(product)
}

fn protocol_memory_bound(
    memory: &ResolvedMemory,
    max_store_buffer: Option<u64>,
    max_messages: Option<u64>,
    has_channels: impl FnOnce() -> bool,
) -> Option<MemoryBound> {
    match SubjectMemory::of(memory, max_store_buffer, max_messages) {
        SubjectMemory::Sc => has_channels().then_some(MemoryBound {
            member: MemoryBoundMember::MaxMessages,
            value: max_messages.unwrap_or(fsl_eval::simulation::protocol::DEFAULT_MEMORY_BOUND),
        }),
        SubjectMemory::Tso(tso) => Some(MemoryBound {
            member: MemoryBoundMember::MaxStoreBuffer,
            value: tso.max_store_buffer(),
        }),
        SubjectMemory::Ra(ra) => Some(MemoryBound {
            member: MemoryBoundMember::MaxMessages,
            value: ra.max_messages(),
        }),
    }
}

fn state_protocol_bounds(
    record: &mut ModelCheckRecord<ProtocolTransition>,
    stats: RunStats,
    memory: Option<MemoryBound>,
    instance: Option<u64>,
) {
    record.memory_bound = memory.map(|bound| StatedMemoryBound {
        bound,
        // Reached whenever a memory-bound step was cut. `max_messages` also
        // records channel cuts separately from RA message cuts.
        reached: stats.bound_limited > 0
            || (bound.member == MemoryBoundMember::MaxMessages && stats.message_bound_limited > 0)
            || matches!(
                record.value.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::MemoryBoundReached { .. })
            ),
    });
    // ADR-027 AE-4: every verdict over an `on each` protocol states the
    // instance bound it ran under and whether a state of the run reached it,
    // by the engine's run, whatever it settled, or by the closure checker's
    // re-expansion.
    record.instance_bound = instance.map(|value| StatedInstanceBound {
        bound: InstanceBound { value },
        reached: stats.instance_limited > 0
            || matches!(
                record.value.native_value(),
                TerminalValue::Inconclusive(InconclusiveCause::InstanceBoundReached { .. })
            ),
    });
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
    ctx: &mut EvalContext<'_>,
    check: impl FnOnce(
        &ProofCertificate,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<Row, ModelCheckSettlementError>,
    replay: impl FnOnce(
        &TemporalCounterexample<T>,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal>,
) -> Result<ModelCheckRecord<T>, ModelCheckSettlementError> {
    settle_with_source(outcome, limits, output_owner, ctx, check, replay)
        .map_err(|failure| failure.1)
        .map(SettlementProduct::into_record)
}

type NativeSettlementResult<R, O> = Result<R, Box<(O, ModelCheckSettlementError)>>;

fn settle_with_source<T: SubjectTransition>(
    outcome: ModelCheckOutcome<T>,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    check: impl FnOnce(
        &ProofCertificate,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<Row, ModelCheckSettlementError>,
    replay: impl FnOnce(
        &TemporalCounterexample<T>,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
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
        ModelCheckOutcome::Stopped { stop, .. } => {
            return Ok(SettlementProduct {
                record: stopped_record(
                    row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop)),
                    limits,
                    has_exploration.then_some(stats),
                ),
                source: RetainedModelCheckSource::Unavailable,
            });
        }
        ModelCheckOutcome::StoppedShared { stop, .. } => {
            return Ok(SettlementProduct {
                record: stopped_record(
                    row_stopped_run(
                        IncompleteCause::ResourceExhausted,
                        Some(stop.as_ref().as_ref().clone()),
                    ),
                    limits,
                    has_exploration.then_some(stats),
                ),
                source: RetainedModelCheckSource::Unavailable,
            });
        }
        ModelCheckOutcome::Incomplete { cause, stats } => {
            match share_incomplete_cause(cause, ctx) {
                Ok(cause) => ModelCheckOutcome::Incomplete { cause, stats },
                Err((cause, stop)) => {
                    return Err(Box::new((
                        ModelCheckOutcome::Incomplete { cause, stats },
                        settlement_stop(ctx, stop),
                    )))
                }
            }
        }
        outcome => outcome,
    };
    let mut counterexample_retained = false;
    let mut hints = Vec::new();
    let mut depth = None;
    let row_result = (|| -> Result<Row, ModelCheckSettlementError> {
        Ok(match &outcome {
            ModelCheckOutcome::Holds { certificate, .. } => check(certificate, output_owner, ctx)?,
            ModelCheckOutcome::HoldsUnchecked { .. } => row_proof(
                ProofBasis::Exhaustive,
                Certification::Uncertified,
                SettlementBasis::ClosedScope,
            ),
            ModelCheckOutcome::Incomplete { cause, .. } => copied_incomplete_row(cause),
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
                    let stop = limit.stop_record(bound.value, None);
                    row_incomplete(IncompleteCause::Stopped {
                        stop: Box::new(stop.clone()),
                    })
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
            ModelCheckOutcome::ViolatedUnchecked { .. } => {
                row_refuted(SettlementBasis::EngineFinding)
            }
            ModelCheckOutcome::Stopped { .. } | ModelCheckOutcome::StoppedShared { .. } => {
                unreachable!("stopped outcomes are moved above")
            }
            ModelCheckOutcome::Violated {
                counterexample: payload,
                ..
            } => match replay(payload, output_owner, ctx)
                .map(ModelTraceReplayResult::into_observations)
            {
                Ok((observation, replayed_hints, _)) => {
                    if matches!(observation, ModelTraceObservation::Reproduced { .. }) {
                        hints = replayed_hints;
                        counterexample_retained = true;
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
        None,
        row.canonical_refusal,
        row.value,
        row.label,
        row.basis,
        row.execution,
        row.truth,
        EXPLICIT_STATE.to_owned(),
        depth,
        limits.used(),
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
        } if counterexample_retained => {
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
        ModelCheckOutcome::ViolatedUnchecked { counterexample, .. } => {
            record.finding = Some(counterexample);
            RetainedModelCheckSource::Unavailable
        }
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
        None,
        row.canonical_refusal,
        row.value,
        row.label,
        row.basis,
        row.execution,
        row.truth,
        EXPLICIT_STATE.to_owned(),
        None,
        limits.used(),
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
        ModelTraceObservation::Stopped { stop, .. } => {
            row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop))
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
            let reached = limit.stop_record(2, None);
            let row = replay_observation_row(ModelTraceObservation::Stopped {
                stop: reached,
                count: None,
            });
            assert!(
                matches!(row.value.native_value(), TerminalValue::Incomplete(IncompleteCause::Stopped {
                stop,
            }) if stop.setting == Some(limit.setting()) && stop.bound == Some(2))
            );
            assert_eq!(row.execution, Execution::ResourceIncomplete);
            assert_eq!(row.truth, Truth::Unavailable);
            assert!(matches!(
                &row.value,
                TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                    if stop.setting == Some(limit.setting()) && stop.bound == Some(2)
            ));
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
        canonical_refusal: None,
    }
}

/// `failed`, `resource-incomplete`, for `cause`, naming the limit
/// reached.
#[implements("FR-127-AC-1")]
/// A kernel stop raised preparing a settlement under `ctx`, carried as the
/// replay refusal of its portable record; a semantic or physical stop keeps
/// its kernel stop as a native construction stop.
pub(super) fn settlement_stop(
    ctx: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> ModelCheckSettlementError {
    match ctx.portable_stop(stop, None) {
        Ok(record) => ModelCheckSettlementError::ReplayMaterialization(Box::new(
            ReplayRefusal::Stopped(record),
        )),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
            ModelCheckSettlementError::NativeConstruction(ExpansionFailure::from_stop(stop))
        }
    }
}

/// The row of a kernel stop raised under `ctx`: `incomplete` with its
/// carried cause, or `failed` for a semantic stop, which is no route stop.
pub(super) fn stop_row(
    ctx: &fsl_eval::context::EvalContext<'_>,
    stop: filament_exact::Stop,
) -> Row {
    match crate::settling::ctx_stop_cause(ctx, stop) {
        Some(cause) => row_incomplete(cause),
        None => row_failed(),
    }
}

fn smt_stop_row(
    ctx: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> Result<Row, ModelCheckSettlementError> {
    use filament_exact::{PhysicalStop, Stop};

    match stop {
        Stop::Semantic(_)
        | Stop::Physical(PhysicalStop::Allocation { .. } | PhysicalStop::Capacity { .. }) => {
            Err(settlement_stop(ctx, stop))
        }
        stop => Ok(stop_row(ctx, stop)),
    }
}

pub(super) fn row_incomplete(cause: IncompleteCause) -> Row {
    Row {
        value: TerminalValue::Incomplete(cause),
        label: ResultLabel::Failed,
        basis: SettlementBasis::Unavailable,
        execution: Execution::ResourceIncomplete,
        truth: Truth::Unavailable,
        canonical_refusal: None,
    }
}

pub(super) fn copy_incomplete_cause(cause: &IncompleteCause) -> Option<IncompleteCause> {
    Some(match cause {
        IncompleteCause::Stopped { stop } => IncompleteCause::Stopped {
            stop: Box::new((**stop).clone()),
        },
        IncompleteCause::StoppedAtProducer {
            stop,
            producer_locus,
        } => IncompleteCause::StoppedAtProducer {
            stop: Box::new((**stop).clone()),
            producer_locus: *producer_locus,
        },
        IncompleteCause::KernelStopped(stop) => IncompleteCause::KernelStopped(stop.clone()),
        IncompleteCause::RetainedFamilySemanticIncomplete(retained) => {
            IncompleteCause::RetainedFamilySemanticIncomplete(retained.clone())
        }
        IncompleteCause::SharedFamilySemanticIncomplete(cause) => {
            IncompleteCause::SharedFamilySemanticIncomplete(std::sync::Arc::clone(cause))
        }
        IncompleteCause::ResourceExhausted => IncompleteCause::ResourceExhausted,
        IncompleteCause::TimedOut => IncompleteCause::TimedOut,
        IncompleteCause::UnresolvedDynamics => IncompleteCause::UnresolvedDynamics,
        IncompleteCause::CertificateUnchecked => IncompleteCause::CertificateUnchecked,
        IncompleteCause::RouteUnavailableRegionMdp => IncompleteCause::RouteUnavailableRegionMdp,
        IncompleteCause::IdleTailUndecided(undecided) => {
            IncompleteCause::IdleTailUndecided(undecided.clone())
        }
        // Owned payloads with no copy. A settler shares an owned family cause
        // before it borrows the outcome, and no model check ends on a
        // precision budget.
        IncompleteCause::FamilySemanticIncomplete(_) | IncompleteCause::PrecisionBudget { .. } => {
            return None
        }
    })
}

/// The row of an incomplete run end that is only borrowed: its own cause, or
/// `failed` when the cause cannot be carried.
pub(super) fn copied_incomplete_row(cause: &IncompleteCause) -> Row {
    copy_incomplete_cause(cause).map_or_else(row_failed, row_incomplete)
}

/// Share an owned family cause under `ctx`, so a settler that borrows the
/// outcome can copy it. A refused admission returns the cause unchanged.
pub(super) fn share_incomplete_cause(
    cause: IncompleteCause,
    ctx: &EvalContext<'_>,
) -> Result<IncompleteCause, (IncompleteCause, filament_exact::Stop)> {
    match cause {
        IncompleteCause::FamilySemanticIncomplete(cause) => {
            fsl_foundation::semantic_incomplete::RetainedSemanticIncomplete::admit(
                cause,
                ctx.bounds(),
                ctx.builder(),
            )
            .map(IncompleteCause::SharedFamilySemanticIncomplete)
            .map_err(|(cause, stop)| (IncompleteCause::FamilySemanticIncomplete(cause), stop))
        }
        cause => Ok(cause),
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
    use fsl_eval::simulation::NotSimulated;
    use fsl_semantics::model::observation::AdmissionFailure;

    let refusal = match refusal {
        ReplayRefusal::Admission(AdmissionFailure::Recorded(record)) => {
            return row_replay_record(record)
        }
        ReplayRefusal::Admission(AdmissionFailure::Stopped(stop)) => return row_replay_stop(stop),
        ReplayRefusal::ModelTrace(trace) => match *trace {
            ModelTraceRefusal::NotSimulated(refusal) => match *refusal {
                NotSimulated::Stopped(stop) => return row_replay_record(stop),
                _ => ReplayRefusal::ModelTrace(Box::new(ModelTraceRefusal::NotSimulated(refusal))),
            },
            _ => ReplayRefusal::ModelTrace(trace),
        },
        original @ ReplayRefusal::Admission(_)
            if original.native_allocation_requested().is_some() =>
        {
            return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                original,
            )));
        }
        original @ (ReplayRefusal::NativeClause(_)
        | ReplayRefusal::NativeClausePreparation(_)
        | ReplayRefusal::NativeProtocolKey(_)
        | ReplayRefusal::InitialMapping(_)
        | ReplayRefusal::ValueMaterialization(_)
        | ReplayRefusal::Provision(_)) => {
            return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                original,
            )))
        }
        ReplayRefusal::ConsumingUse { failure } if failure.stop().is_some() => {
            return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                ReplayRefusal::ConsumingUse { failure },
            )));
        }
        ReplayRefusal::NativeExpansion(
            stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. },
        ) => return Err(ModelCheckSettlementError::NativeConstruction(stop)),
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
            ExpansionFailure::allocation(requested),
        ));
    }
    Ok(match refusal {
        ReplayRefusal::Fault(_) => row_failed(),
        ReplayRefusal::Stopped(stop) => row_stopped_run(IncompleteCause::Stopped { stop }, None),
        refusal => row_inconclusive(InconclusiveCause::from(&refusal)),
    })
}

fn row_replay_stop(stop: filament_exact::Stop) -> Result<Row, ModelCheckSettlementError> {
    match stop {
        filament_exact::Stop::Cancelled { cause } => Ok(row_stopped_run(
            IncompleteCause::ResourceExhausted,
            Some(crate::settling::cancellation_stop(cause)),
        )),
        stop => Err(ModelCheckSettlementError::NativeConstruction(
            ExpansionFailure::from_stop(stop),
        )),
    }
}

/// [`row_replay_stop`] for a stop its producer already carries as a record.
fn row_replay_record(record: StopRecord) -> Result<Row, ModelCheckSettlementError> {
    match record.cause {
        StopCause::Cancelled | StopCause::Deadline => Ok(row_stopped_run(
            IncompleteCause::ResourceExhausted,
            Some(record),
        )),
        _ => Err(ModelCheckSettlementError::NativeConstruction(
            ExpansionFailure::Stopped(record),
        )),
    }
}

/// [`settlement_stop`] for a stop its producer already carries as a record.
fn settlement_record(ctx: &EvalContext<'_>, record: StopRecord) -> ModelCheckSettlementError {
    ModelCheckSettlementError::ReplayMaterialization(Box::new(ReplayRefusal::Stopped(
        ctx.adopt_record(record),
    )))
}

/// A run that stopped: a named bound keeps its common stop record end to end.
#[implements("FR-127-AC-1")]
pub(super) fn row_stopped_run(cause: IncompleteCause, limit: Option<StopRecord>) -> Row {
    let cause = match (cause, limit) {
        (IncompleteCause::ResourceExhausted, Some(stop)) => IncompleteCause::Stopped {
            stop: Box::new(stop),
        },
        (cause, _) => cause,
    };
    row_incomplete(cause)
}

/// Forward a retained run-end cause, projecting only an ordinary named
/// resource stop into its terminal limit row.
#[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
pub(super) fn row_stopped_shared_run(
    cause: &fsl_replay_base::proof_result::SharedOutput<IncompleteCause>,
    limit: Option<StopRecord>,
) -> Row {
    if matches!(cause.as_ref().as_ref(), IncompleteCause::ResourceExhausted) && limit.is_some() {
        return row_stopped_run(IncompleteCause::ResourceExhausted, limit);
    }
    Row {
        value: TerminalValue::IncompleteShared(std::sync::Arc::clone(cause)),
        label: ResultLabel::Failed,
        basis: SettlementBasis::Unavailable,
        execution: Execution::ResourceIncomplete,
        truth: Truth::Unavailable,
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
    accepted: impl FnOnce() -> Result<Row, ExpansionFailure>,
    ctx: &EvalContext<'_>,
) -> Result<Row, ModelCheckSettlementError> {
    use fsl_eval::simulation::{model::ModelKeyError, NotSimulated};
    use fsl_semantics::model::observation::AdmissionFailure;

    Ok(match check {
        Err(ClosureRefusal::Admission(failure)) => match *failure {
            AdmissionFailure::Stopped(stop) => {
                return Err(settlement_stop(ctx, stop));
            }
            AdmissionFailure::Recorded(record) => {
                return Err(settlement_record(ctx, record));
            }
            failure => {
                if let Some(requested) = failure.allocation_requested() {
                    return Err(ModelCheckSettlementError::NativeConstruction(
                        ExpansionFailure::allocation(requested),
                    ));
                }
                row_failed()
            }
        },
        Err(ClosureRefusal::NotSimulated(refusal)) => match *refusal {
            NotSimulated::Stopped(stop) => {
                return Err(settlement_record(ctx, stop));
            }
            refusal => {
                if let Some(requested) = refusal.allocation_requested() {
                    return Err(ModelCheckSettlementError::NativeConstruction(
                        ExpansionFailure::allocation(requested),
                    ));
                }
                row_failed()
            }
        },
        Err(ClosureRefusal::KeyConstruction(ModelKeyError::Stopped(stop))) => {
            return Err(settlement_record(ctx, stop));
        }
        Err(ClosureRefusal::Item(fsl_replay_base::model_check::item::ItemRefusal::Stopped(
            stop,
        ))) => {
            return Err(settlement_record(ctx, stop));
        }
        Err(ClosureRefusal::Item(
            fsl_replay_base::model_check::item::ItemRefusal::Allocation { requested_bytes },
        )) => {
            return Err(ModelCheckSettlementError::NativeConstruction(
                ExpansionFailure::allocation(requested_bytes),
            ));
        }
        Err(ClosureRefusal::Item(
            fsl_replay_base::model_check::item::ItemRefusal::KernelFault(code),
        )) => {
            return Err(ModelCheckSettlementError::NativeConstruction(
                ExpansionFailure::Fault(code),
            ));
        }
        Err(ClosureRefusal::NativeClause(original)) => {
            return Err(ModelCheckSettlementError::ReplayMaterialization(Box::new(
                ReplayRefusal::NativeClause(original),
            )))
        }
        Err(ClosureRefusal::RefinementPreparation(original)) => {
            use fsl_eval::simulation::model::PendingPackageForm;
            use fsl_replay_base::refinement::vocabulary::ProtocolSystemsRefusal;
            return match PendingPackageForm::Preparation(original).into_stop() {
                Ok(stop) => Err(settlement_record(ctx, stop)),
                Err(refusal) => row_refused(ReplayRefusal::RefinementSubject(Box::new(
                    ProtocolSystemsRefusal::Package(Box::new(refusal)),
                ))),
            };
        }
        Ok(TemporalCertificateCheck::Accepted) => {
            return accepted().map_err(ModelCheckSettlementError::NativeConstruction)
        }
        Ok(TemporalCertificateCheck::Rejected(rejection)) => {
            let CertificateRejection { rule, at } = rejection;
            let at = match SharedCertificateLocus::try_new(at, ctx.bounds(), ctx.builder()) {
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
        Ok(TemporalCertificateCheck::Stopped(cause)) => row_incomplete(cause),
        Ok(TemporalCertificateCheck::FamilyIncomplete(cause)) => {
            row_incomplete(IncompleteCause::FamilySemanticIncomplete(cause))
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
                fsl_foundation::diagnostic::EncodingRefusal::Limit(limit) => {
                    row_incomplete(IncompleteCause::Stopped {
                        stop: Box::new(ModelCheckLimit::IdentityInputBytes.stop_record(
                            limit.configured_bound(),
                            Some(fsl_foundation::stop_record::StopNeeded {
                                amount: filament_exact::Needed::Exact(
                                    u64::try_from(limit.actual()).unwrap_or(u64::MAX),
                                ),
                                unit: fsl_foundation::stop_record::StopUnit::Bytes,
                            }),
                        )),
                    })
                }
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested } => {
                    return Err(ModelCheckSettlementError::NativeConstruction(
                        ExpansionFailure::allocation(*requested),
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
    ctx: &EvalContext<'_>,
) -> Result<Row, ModelCheckSettlementError> {
    Ok(match check {
        Ok(SmtProofCheck::Kernel(stop)) => smt_stop_row(ctx, stop)?,
        Ok(SmtProofCheck::NativeConstruction(stop)) => {
            return Err(ModelCheckSettlementError::NativeConstruction(stop))
        }
        Ok(SmtProofCheck::Verified) => row_proved(basis, SettlementBasis::ClosedScope),
        Ok(SmtProofCheck::Unverifiable { .. } | SmtProofCheck::Unencodable { .. }) => row_proof(
            basis,
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        ),
        Ok(SmtProofCheck::Stopped(cause)) => row_incomplete(cause),
        Ok(SmtProofCheck::Fault(_)) => row_failed(),
        Err(rejection) => {
            let CertificateRejection { rule, at } = rejection;
            let at = match SharedCertificateLocus::try_new(at, ctx.bounds(), ctx.builder()) {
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
        projected_nodes: u64::MAX,
    })
}

#[cfg(test)]
mod native_induction_settlement_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-127-AC-22", "FSpec-FR-520-AC-28")]
    fn ordinary_native_finite_induction_settles_only_its_closed_proof() {
        let record = settle_model_check_native_induction(&ModelCheckLimits::default());
        assert!(matches!(
            record.value(),
            TerminalValue::Proved {
                basis: ProofBasis::FiniteInduction,
                certification: Certification::Uncertified,
            }
        ));
        assert_eq!(record.basis(), SettlementBasis::ClosedScope);
        assert_eq!(record.method(), FINITE_INDUCTION);
        assert!(record.depth().is_none());
        assert!(record.exploration().is_none());
        assert!(!record.evidence_checked());
    }
}

#[cfg(test)]
mod replay_materialization_settlement_tests {
    use super::{row_refused, ModelCheckSettlementError, ReplayRefusal};
    use fsl_foundation::budget::OutputAdmissionFailure;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-259-AC-7")]
    fn replay_materialization_refusals_remain_typed_settlement_errors() {
        let failure = OutputAdmissionFailure::ProjectedNodes {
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
        row_of_check, ClosureRefusal, EvalContext, Execution, ModelCheckSettlementError,
        SharedCertificateLocus,
    };
    use filament_eval::StorageLimits;
    use filament_exact::{Needed, PhysicalStop, Stop, StorageClass};
    use fsl_eval::context::StorageSettings;
    use fsl_foundation::semantic_incomplete::SemanticIncomplete;
    use fsl_replay_base::certificate::closure::vocabulary::CertificateRejection;
    use fsl_replay_base::proof_result::{SettlementBasis, TerminalValue};
    use fsl_replay_base::result::terminal_data::IncompleteCause;
    use fsl_replay_base::test_support::fixture_bounds;
    use fsl_replay_certificate_check::certificate::closure::TemporalCertificateCheck;
    use ix_trace_rs::trace;
    fn context(builder_bytes: u64) -> EvalContext<'static> {
        EvalContext::route_root(
            fixture_bounds(),
            StorageLimits {
                builder_bytes,
                ..StorageLimits::default()
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        )
    }

    #[test]
    #[trace("FR-090-AC-27", "FR-259-AC-7")]
    fn certificate_setup_keeps_portable_and_native_stops() {
        use super::ReplayRefusal;
        use filament_exact::CancelCause;
        use fsl_eval::simulation::{model::ModelKeyError, NotSimulated};
        use fsl_foundation::stop_record::{StopCause, StopRecord};
        use fsl_semantics::model::observation::AdmissionFailure;

        let context = context(0);
        let wrap: [fn(StopRecord) -> ClosureRefusal; 3] = [
            |stop| ClosureRefusal::Admission(Box::new(AdmissionFailure::Recorded(stop))),
            |stop| ClosureRefusal::NotSimulated(Box::new(NotSimulated::Stopped(stop))),
            |stop| ClosureRefusal::KeyConstruction(ModelKeyError::Stopped(stop)),
        ];
        for wrap in wrap {
            let deadline = crate::settling::cancellation_stop(CancelCause::Deadline);
            let stopped = row_of_check(
                Err(wrap(deadline)),
                || panic!("a stopped check cannot accept a certificate"),
                &context,
            );
            assert!(matches!(
                stopped,
                Err(ModelCheckSettlementError::ReplayMaterialization(refusal))
                    if matches!(refusal.as_ref(), ReplayRefusal::Stopped(record)
                        if record.cause == StopCause::Deadline)
            ));

            let stopped = row_of_check(
                Err(ClosureRefusal::Canonical(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: 64 },
                )),
                || panic!("a stopped check cannot accept a certificate"),
                &context,
            );
            let Err(ModelCheckSettlementError::NativeConstruction(native)) = stopped else {
                panic!("the original allocation stop must remain typed");
            };
            assert_eq!(
                native,
                fsl_eval::simulation::ExpansionFailure::allocation(64)
            );
        }
    }

    #[test]
    #[trace("FR-127-AC-14", "FR-259-AC-7")]
    fn smt_check_preserves_the_original_native_stop() {
        use super::{row_of_smt_check, ProofBasis, SmtProofCheck};

        let stop = fsl_eval::simulation::ExpansionFailure::allocation(64);
        let result = row_of_smt_check(
            Ok(SmtProofCheck::NativeConstruction(stop.clone())),
            ProofBasis::BoundedComplete { depth: 3 },
            &context(0),
        );
        let Err(ModelCheckSettlementError::NativeConstruction(original)) = result else {
            panic!("the SMT check must return the original native construction failure");
        };
        assert_eq!(original, stop);
    }

    #[test]
    #[trace("FR-090-AC-27", "FR-259-AC-7")]
    fn rejected_locus_denial_keeps_rule_locus_and_typed_owner_failure() {
        use fsl_replay_base::proof_result::certificate_locus::CertificateLocus;
        use fsl_replay_base::proof_result::certificate_rule::CertificateRule;
        use fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError;

        let locus = "/proof/rejected".to_owned();
        let original_ptr = locus.as_ptr();
        let context = context(0);
        let result = row_of_check(
            Ok(TemporalCertificateCheck::Rejected(CertificateRejection {
                rule: CertificateRule::ShapeMismatch,
                at: CertificateLocus::CertificatePointer(locus),
            })),
            || panic!("a rejected certificate cannot be accepted"),
            &context,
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
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Builder,
                bound: 0,
                requested: Needed::Exact(
                    u64::try_from(SharedCertificateLocus::fixture_retained_bytes()).unwrap()
                ),
            })
        );
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn temporal_settlement_preserves_the_original_family_cause() {
        let cause = SemanticIncomplete {
            code: "unavailable_observation".to_owned(),
            cause: "missing-required-valuation".to_owned(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        };
        let code_ptr = cause.code.as_ptr();
        let context = context(0);
        let row = row_of_check(
            Ok(TemporalCertificateCheck::FamilyIncomplete(Box::new(cause))),
            || panic!("an incomplete certificate is not accepted"),
            &context,
        )
        .expect("a semantic incomplete report needs no native construction");

        assert_eq!(row.basis, SettlementBasis::Unavailable);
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

    #[test]
    #[trace("FR-090-AC-27")]
    fn kernel_stopped_certificate_is_incomplete_without_a_limit_row() {
        let stop = Stop::Physical(PhysicalStop::WorkspaceLimit {
            class: StorageClass::Workspace,
            bound: 4,
            requested: Needed::Exact(5),
        });
        let context = context(0);
        let row = row_of_check(
            Ok(TemporalCertificateCheck::Stopped(
                IncompleteCause::KernelStopped(stop.clone()),
            )),
            || panic!("a kernel-stopped certificate cannot be accepted"),
            &context,
        )
        .expect("a stopped certificate needs no further native construction");

        assert_eq!(row.execution, Execution::ResourceIncomplete);
        assert!(matches!(
            row.value,
            TerminalValue::Incomplete(IncompleteCause::KernelStopped(actual)) if actual == stop
        ));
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
                let context = context(0);
                let settled = row_of_check(
                    Err(refusal),
                    || panic!("a resource stop cannot accept"),
                    &context,
                );
                if let EncodingRefusal::Allocation { requested } = &error {
                    let Err(ModelCheckSettlementError::NativeConstruction(stop)) = settled else {
                        panic!("a physical allocator failure publishes no record");
                    };
                    assert_eq!(
                        stop,
                        fsl_eval::simulation::ExpansionFailure::allocation(*requested)
                    );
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
mod diagnostic_handoff_tests;

#[cfg(test)]
mod shared_stop_outcome_tests {
    use super::*;
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    #[trace("FR-126-AC-26", "FR-169-AC-8", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_stop_outcome_updates_stats_and_forwards_original_cause_handle() {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let original = crate::settling::cancellation_stop(CancelCause::Requested);
        let stop = fsl_replay_base::proof_result::RetainedOutput::admit(
            original.clone(),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the stop cause is retained before settlement");
        let stats = RunStats {
            product_states: 3,
            ..RunStats::default()
        };
        let outcome = ModelCheckOutcome::<ModelTransition>::StoppedShared {
            stop,
            stats: RunStats::default(),
        }
        .with_stats(stats);
        assert_eq!(outcome.stats(), stats);

        let mut request_owner = unlimited_test_output_owner();
        let mut context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let record = settle(
            outcome,
            &ModelCheckLimits::default(),
            &mut request_owner,
            &mut context,
            |_, _, _| panic!("a stopped run has no certificate to check"),
            |_, _, _| panic!("a stopped run has no counterexample to replay"),
        )
        .expect("sharing an already admitted stop cannot fail settlement");
        assert_eq!(record.exploration, Some(stats));
        assert!(matches!(
            &record.value,
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) if **stop == original
        ));
    }
}

#[cfg(test)]
mod retained_terminal_tests {
    use super::*;
    use filament_exact::{CancelCause, Needed, PhysicalStop, Stop, StorageBudget, StorageClass};
    use fsl_replay_base::proof_result::settling::storage_value;
    use fsl_replay_base::result::terminal_data::ExactRational;
    use fsl_replay_base::test_support::fixture_bounds;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-127-AC-1")]
    fn unchecked_outcomes_settle_without_a_checker_or_replay() {
        use fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection;
        use fsl_replay_base::model_check::counterexample::CounterexampleKind;

        let bounds = fixture_bounds();
        let mut context = fsl_eval::context::EvalContext::route_root(
            bounds,
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let mut settle_unchecked = |outcome: ModelCheckOutcome<ModelTransition>| {
            settle(
                outcome,
                &ModelCheckLimits::default(),
                &mut unlimited_test_output_owner(),
                &mut context,
                |_, _, _| panic!("unchecked settlement does not call the checker"),
                |_, _, _| panic!("unchecked settlement does not call replay"),
            )
            .expect("unchecked settlement")
        };
        let proved = settle_unchecked(ModelCheckOutcome::HoldsUnchecked {
            stats: RunStats::default(),
        });
        assert!(matches!(
            proved.value().native_value(),
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            }
        ));
        assert!(!proved.evidence_checked());

        let deadlock = || {
            Box::new(TemporalCounterexample {
                initial_state: 0,
                prefix: Vec::new(),
                fairness: Vec::new(),
                kind: CounterexampleKind::Deadlock,
                over_binding: None,
                lasso: None,
                blocked: Vec::new(),
                refinement: None,
                final_delay: None,
                closure_stutters: Vec::new(),
            })
        };
        let refuted = settle_unchecked(ModelCheckOutcome::ViolatedUnchecked {
            counterexample: deadlock(),
            stats: RunStats::default(),
        });
        assert_eq!(refuted.basis(), SettlementBasis::EngineFinding);
        assert_eq!(refuted.finding().unwrap().kind, CounterexampleKind::Deadlock);
        assert!(refuted.counterexample().is_none());
        assert!(!refuted.evidence_checked());
        let terminal = model_terminal(refuted, RequestIndex::new(0), BackendId::new("en-1"))
            .expect("the native finding may settle its refutation");
        assert!(matches!(terminal.value().native_value(), TerminalValue::Refuted));

        let explicit_no_evidence = settle_model_check_without_independent_evidence(
            ModelCheckOutcome::Violated {
                counterexample: deadlock(),
                stats: RunStats::default(),
            },
            &ModelCheckLimits::default(),
            &SettlementClockSelection::RetainedNative,
            &mut unlimited_test_output_owner(),
            &mut context,
        )
        .expect("explicit no-evidence settlement retains the native finding");
        assert_eq!(explicit_no_evidence.basis(), SettlementBasis::EngineFinding);
        assert!(explicit_no_evidence.finding().is_some());
        assert!(explicit_no_evidence.counterexample().is_none());
        assert!(!explicit_no_evidence.evidence_checked());
    }

    #[test]
    #[trace("FR-127-AC-21")]
    fn ordinary_exact_refutation_keeps_its_decisive_counterexample_without_replay() {
        use fsl_replay_base::model_check::counterexample::CounterexampleKind;

        let mut context = fsl_eval::context::EvalContext::route_root(
            fixture_bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let counterexample = Box::new(TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            fairness: Vec::new(),
            kind: CounterexampleKind::Deadlock,
            over_binding: None,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        });
        let record = settle_model_check_ordinary(
            ModelCheckOutcome::Violated {
                counterexample,
                stats: RunStats::default(),
            },
            &ModelCheckLimits::default(),
            &mut unlimited_test_output_owner(),
            &mut context,
        )
        .expect("ordinary exact refutation settles without replay");
        assert_eq!(record.basis(), SettlementBasis::DecisiveCounterexample);
        assert_eq!(record.counterexample().unwrap().kind, CounterexampleKind::Deadlock);
        assert!(record.finding().is_none());
        assert!(!record.evidence_checked());
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn a_checked_family_incomplete_outcome_keeps_its_cause() {
        let mut context = fsl_eval::context::EvalContext::route_root(
            fixture_bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let record = settle(
            ModelCheckOutcome::<ModelTransition>::Incomplete {
                cause: IncompleteCause::FamilySemanticIncomplete(Box::new(
                    fsl_foundation::semantic_incomplete::SemanticIncomplete {
                        code: "unavailable_observation".to_owned(),
                        cause: "missing-required-valuation".to_owned(),
                        fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(
                            None,
                        ),
                        occurrence_index: Some(2),
                        value_path: None,
                        source: None,
                    },
                )),
                stats: RunStats::default(),
            },
            &ModelCheckLimits::default(),
            &mut unlimited_test_output_owner(),
            &mut context,
            |_, _, _| panic!("an incomplete run has no certificate"),
            |_, _, _| panic!("an incomplete run has no counterexample"),
        )
        .expect("an incomplete outcome settles");
        let cause = match &record.value {
            TerminalValue::Incomplete(cause) => cause.semantic_cause(),
            _ => None,
        };
        assert_eq!(
            cause.map(|cause| cause.cause.as_str()),
            Some("missing-required-valuation"),
            "{:?}",
            record.value
        );
    }

    #[test]
    #[trace("FR-127-AC-3")]
    fn a_copied_incomplete_cause_stays_that_cause() {
        for cause in [
            IncompleteCause::UnresolvedDynamics,
            IncompleteCause::CertificateUnchecked,
            IncompleteCause::RouteUnavailableRegionMdp,
        ] {
            let copy = copy_incomplete_cause(&cause).expect("the cause has a copy");
            assert_eq!(
                std::mem::discriminant(&copy),
                std::mem::discriminant(&cause),
                "{cause:?}"
            );
        }
    }

    fn record_with(value: TerminalValue) -> ModelCheckRecord {
        let mut request_owner = unlimited_test_output_owner();
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let mut context = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let mut record = settle(
            ModelCheckOutcome::<ModelTransition>::BoundReached {
                depth: 1,
                stats: RunStats::default(),
            },
            &ModelCheckLimits::default(),
            &mut request_owner,
            &mut context,
            |_, _, _| panic!("a bound-reached run has no certificate"),
            |_, _, _| panic!("a bound-reached run has no counterexample"),
        )
        .expect("bound-reached settlement");
        record.value = value;
        record
    }

    fn dynamically_retained_cause() -> IncompleteCause {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        IncompleteCause::PrecisionBudget {
            lower: Box::new(
                ExactRational::new(
                    fsl_replay_base::test_support::fixture_rational(0_i64, 1_i64),
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("fixture rational is admissible"),
            ),
            upper: Box::new(
                ExactRational::new(
                    fsl_replay_base::test_support::fixture_rational(1_i64, 1_i64),
                    fixture.bounds(),
                    fixture.storage(),
                )
                .expect("fixture rational is admissible"),
            ),
        }
    }

    #[trace("FR-226-AC-6")]
    #[test]
    fn model_terminal_retention_splits_value_and_returns_original_on_denial() {
        let cause = dynamically_retained_cause();
        let bounds = fixture_bounds();
        let owner = StorageBudget::new(StorageClass::Retained, u64::MAX);
        let (terminal, native) = retain_model_terminal(
            record_with(TerminalValue::Incomplete(cause)),
            RequestIndex::new(3),
            BackendId::new("en-1"),
            bounds,
            &owner,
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

        let denied_owner = StorageBudget::new(StorageClass::Retained, 0);
        let denied_cause = dynamically_retained_cause();
        let denied_lower = match &denied_cause {
            IncompleteCause::PrecisionBudget { lower, .. } => lower.as_ref() as *const _,
            _ => unreachable!("the dynamic retention fixture has a precision source"),
        };
        let error = retain_model_terminal(
            record_with(TerminalValue::Incomplete(denied_cause)),
            RequestIndex::new(3),
            BackendId::new("en-1"),
            bounds,
            &denied_owner,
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
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Retained,
                bound: 0,
                ..
            })
        ));
        assert_eq!(denied_owner.live(), 0);

        let invalid_owner = StorageBudget::new(StorageClass::Retained, u64::MAX);
        let error = retain_model_terminal(
            record_with(TerminalValue::Refuted),
            RequestIndex::new(3),
            BackendId::new("en-1"),
            bounds,
            &invalid_owner,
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
        assert_eq!(invalid_owner.live(), 0);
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
        let mut record = record_with(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(crate::settling::cancellation_stop(CancelCause::Requested)),
        }));
        record.warnings = warnings.into();

        let bounds = fixture_bounds();
        let owner = StorageBudget::new(StorageClass::Retained, u64::MAX);
        let (terminal, native) = retain_model_terminal(
            record,
            RequestIndex::new(3),
            BackendId::new("en-1"),
            bounds,
            &owner,
            |_| None::<()>,
        )
        .expect("the original warning list and value share one admitted source transaction");
        assert_eq!(native.warnings.as_ptr(), warnings_storage);
        let [RecordWarning::LoadBufferingShape { load, .. }] = &native.warnings[..] else {
            panic!("the native record retains its original warning");
        };
        assert_eq!(load.operation().as_ptr(), load_operation);
        assert_eq!(terminal.warnings().count(), 1);

        let value_owner = StorageBudget::new(StorageClass::Retained, u64::MAX);
        let value_only = retain_model_terminal(
            record_with(TerminalValue::Incomplete(IncompleteCause::Stopped {
                stop: Box::new(crate::settling::cancellation_stop(CancelCause::Requested)),
            })),
            RequestIndex::new(3),
            BackendId::new("en-1"),
            bounds,
            &value_owner,
            |_| None::<()>,
        )
        .expect("the value-only baseline is admitted");
        let value_only_bytes = value_owner.live();
        drop(value_only);

        let limits = filament_canonical::Limits::new(1024);
        let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
            .expect("canonical load transition");
        let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
            .expect("canonical store transition");
        let load_operation = load.operation().as_ptr();
        let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
        let warnings_storage = warnings.as_ptr();
        let mut record = record_with(TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: Box::new(crate::settling::cancellation_stop(CancelCause::Requested)),
        }));
        record.warnings = warnings.into();
        let denied_owner = StorageBudget::new(StorageClass::Retained, value_only_bytes);
        let error = retain_model_terminal(
            record,
            RequestIndex::new(3),
            BackendId::new("en-1"),
            bounds,
            &denied_owner,
            |_| None::<()>,
        )
        .expect_err("the same owner must admit the extra warning source too");
        let ModelCheckTerminalRetentionError::OutputAdmission { original, failure } = error else {
            panic!("the denial returns the original full native record");
        };
        assert_eq!(denied_owner.live(), 0);
        assert!(matches!(
            failure,
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Retained,
                bound,
                requested: Needed::Exact(requested),
            }) if bound == value_only_bytes && requested > bound
        ));
        assert_eq!(original.warnings.as_ptr(), warnings_storage);
        let [RecordWarning::LoadBufferingShape { load, .. }] = &original.warnings[..] else {
            panic!("warning denial keeps the original warning");
        };
        assert_eq!(load.operation().as_ptr(), load_operation);
        assert!(matches!(
            original.value,
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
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
                if stop.allocation_requested() == Some(64)
        ));
        let row = row_refused(replay(EncodingRefusal::NoEncoding("x".to_owned())))
            .expect("a missing encoding settles a row");
        assert!(matches!(
            row.value,
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(_))
        ));
    }
}
