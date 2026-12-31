// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-235 (ADR-026 TV-1, CF-4, OV-14): the one settlement map from an EN-6
//! outcome to an FSpec FR-331 terminal record.
//!
//! A `Holds` outcome settles `proved` only after the core's checker of its
//! zone certificate (FR-245) accepts it, and a `Violated` outcome settles
//! `refuted` only through its replay (FR-237) against the package the run
//! checked. The caller provides the original subject and replay request data.
//! Settlement alone submits the stored proof to the certificate checker.

use crate::model_check::refinement_settle::undetermined_cause;
use filament_exact::{Cancel, Stop};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelKeyError, TaskProductPlanRefusal, TimedSubjectRefusal};
use fsl_eval::simulation::NotSimulated;
use fsl_foundation::budget::OutputAdmission;
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::stop_record::StopRecord;
use fsl_package::ImportViewRefusal;
use fsl_package_base::EmitRefusal;
use fsl_replay_base::limits::CertificateCheckLimits;
use fsl_replay_base::model_check::counterexample::{CounterexampleKind, TemporalCounterexample};
use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
use fsl_replay_base::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis, TerminalValue,
    UnavailabilityCause,
};
use fsl_replay_base::refinement::vocabulary::ProtocolSystemsRefusal;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_certificate_check::certificate::closure::CertificateRejection;
use fsl_replay_certificate_check::certificate::zone_certificate::{
    check_zone_certificate, read_stored_certificate, StoredZoneCertificate, ZoneCertificateRequest,
};
use fsl_replay_certificate_check::certificate::zone_certificate::{
    NonZeno, ZoneCertificate, ZoneCertificateRefusal, ZoneCertificateVerdict,
};
use fsl_replay_certificate_check::execute::refusal::ReplayAllocation as _;
use fsl_replay_certificate_check::model_check::replay::ModelTraceObservation;
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_route::deadlock::ItemObligation;
use fsl_semantics::family::UnsupportedItem;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use fsl_replay_base::outcome::engine::zone::{
    TimedLivenessHalf, TimedLivenessOutcome, TimedRefinementOutcome, TimedRefinementStop,
    TimedRefinementUndecided, TimedSafetyOutcome, ZoneCheckLimit, ZoneCheckOutcome,
    ZoneCheckRefusal, ZoneReduction, ZoneStop, ZoneUndecided,
};

/// Why settling an EN-6 outcome refuses: the engine's own refusal, or a
/// refusal of the settlement's replay or certificate retention.
#[derive(Debug, thiserror::Error)]
pub enum ZoneSettleRefusal {
    /// The engine's refusal, carried through.
    #[error(transparent)]
    Check(#[from] ZoneCheckRefusal),
    /// Replay materialization stopped with its original native output or reservation refusal.
    #[error(transparent)]
    ReplayMaterialization(Box<ReplayRefusal>),
    /// The request owner refused retaining the original rejected certificate locus.
    #[error("zone certificate rejection retention refused: {failure:?}")]
    CertificateRetention {
        /// The original rule and typed locus, returned unchanged on admission denial.
        rejection: CertificateRejection,
        /// The cumulative request owner's original denial.
        failure: filament_exact::Stop,
    },
}

/// The settlement method of an EN-6 record (FR-235).
pub(crate) const ZONE_CERTIFIED: &str = "zone-certified";

/// What FR-235 settles for one item over a timed subject: the request
/// writer's disposition of an item it routed to no engine, or EN-6's
/// outcome.
#[derive(Clone, Copy, Debug)]
pub enum ZoneItem<'o> {
    /// V-8: the request writer disposed the item `Unsupported`, and it ran
    /// on no engine.
    Unsupported(&'o UnsupportedItem),
    /// EN-6's outcome.
    Outcome(&'o ZoneCheckOutcome<serde_json::Value>),
}

/// One EN-6 item's terminal record (FR-235 Outputs).
#[derive(Debug)]
#[non_exhaustive]
pub struct ZoneCheckRecord {
    value: TerminalValue,
    label: ResultLabel,
    basis: SettlementBasis,
    execution: Execution,
    truth: Truth,
    non_zeno: Option<NonZeno>,
    method: &'static str,
    counterexample: Option<TemporalCounterexample>,
    certificate_checked: bool,
    replay_checked: bool,
}

impl ZoneCheckRecord {
    /// Whether the independent certificate checker read the stored proof.
    pub fn certificate_checked(&self) -> bool {
        self.certificate_checked
    }
    /// Whether independent replay reproduced the native concrete finding.
    pub fn replay_checked(&self) -> bool {
        self.replay_checked
    }
    /// The terminal value.
    pub fn value(&self) -> &TerminalValue {
        &self.value
    }

    /// Its FSpec FR-360 label.
    pub fn label(&self) -> ResultLabel {
        self.label
    }

    /// Its FSpec FR-243 basis.
    pub fn basis(&self) -> SettlementBasis {
        self.basis
    }

    /// The execution status.
    pub fn execution(&self) -> Execution {
        self.execution
    }

    /// The truth.
    pub fn truth(&self) -> Truth {
        self.truth
    }

    /// FR-235's non-Zeno premise for a liveness-product result; absent for
    /// other items and results that did not establish the premise.
    pub fn non_zeno(&self) -> Option<NonZeno> {
        self.non_zeno
    }

    /// The settlement method: [`ZONE_CERTIFIED`].
    pub fn method(&self) -> &'static str {
        self.method
    }

    /// The common stop record for a stopped result.
    pub fn stop(&self) -> Option<&StopRecord> {
        match &self.value {
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) => Some(stop),
            _ => None,
        }
    }

    /// The counterexample a `refuted` record carries, which replay
    /// reproduced.
    pub fn counterexample(&self) -> Option<&TemporalCounterexample> {
        self.counterexample.as_ref()
    }

    /// Consume the native record when transferring a reproduced counterexample.
    pub fn into_counterexample(self) -> Option<TemporalCounterexample> {
        self.counterexample
    }

    /// Retain the terminal under this checked record's own settlement owner.
    /// A terminal value extracted by a caller is not accepted as evidence.
    #[implements("FSpec-FR-331-AC-87")]
    #[implements("FR-289-AC-3")]
    pub fn retain_terminal(
        mut self: Box<Self>,
        request_index: fsl_foundation::RequestIndex,
        backend: fsl_foundation::BackendId,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<(Box<Self>, crate::TerminalRecord), (Box<Self>, filament_exact::Stop)> {
        match self.value.try_split_for_retention(bounds, storage) {
            Ok((native, terminal)) => {
                self.value = native;
                let terminal = if matches!(terminal.native_value(), TerminalValue::Refuted)
                    && self.counterexample.is_none()
                {
                    crate::TerminalRecord::failed(request_index, backend)
                } else if matches!(terminal.native_value(), TerminalValue::Refuted) {
                    crate::settling::checked_record_value(request_index, backend, terminal)
                } else {
                    crate::settling::settled_record(
                        request_index,
                        backend,
                        terminal,
                        crate::settling::SettledEvidence::default(),
                    )
                };
                Ok((self, terminal))
            }
            Err((original, failure)) => {
                self.value = original;
                Err((self, failure))
            }
        }
    }

    fn row(
        value: TerminalValue,
        label: ResultLabel,
        basis: SettlementBasis,
        execution: Execution,
        truth: Truth,
    ) -> Self {
        Self {
            value,
            label,
            basis,
            execution,
            truth,
            non_zeno: None,
            method: ZONE_CERTIFIED,
            counterexample: None,
            certificate_checked: false,
            replay_checked: false,
        }
    }

    fn inconclusive(cause: InconclusiveCause) -> Self {
        Self::row(
            TerminalValue::Inconclusive(cause),
            ResultLabel::Inconclusive,
            SettlementBasis::Unsettled,
            Execution::Completed,
            Truth::Pending,
        )
    }

    fn incomplete(cause: IncompleteCause) -> Self {
        Self::row(
            TerminalValue::Incomplete(cause),
            ResultLabel::Failed,
            SettlementBasis::Unavailable,
            Execution::ResourceIncomplete,
            Truth::Unavailable,
        )
    }

    fn failed() -> Self {
        Self::row(
            TerminalValue::Failed,
            ResultLabel::Failed,
            SettlementBasis::Unavailable,
            Execution::Failed,
            Truth::Unavailable,
        )
    }
}

/// Original subject, obligation and checker limits, supplied lazily for a proof.
/// Only settlement selects the certificate and invokes the checker.
type CheckInputs<'a> = Result<
    (
        ZoneCertificateRequest<'a>,
        Vec<fsl_package_base::TemporalClockSelection>,
        ItemObligation<serde_json::Value>,
        CertificateCheckLimits,
    ),
    ZoneCertificateRefusal<ItemObligation<serde_json::Value>>,
>;

/// The original zone item, resources and replay transport. Settlement owns
/// proof provision and calls the independent checker itself.
pub struct ZoneSettlementRequest<'a> {
    /// One authoritative checked subject, timed reading and item.
    pub certificate: ZoneCertificateRequest<'a>,
    /// The run's original item identity.
    pub obligation: ItemObligation<serde_json::Value>,
    /// The original checker ceilings.
    pub limits: CertificateCheckLimits,
    /// Original item-scoped native clock authority.
    pub clocks: fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
    /// Original finite endpoint exploration ceiling.
    pub exploration: fsl_eval::simulation::ExplorationLimits,
    /// Replay acquisition data, consulted only for a violation.
    pub replay: Result<fsl_replay_engine::settlement_replay::TraceReplayData<'a>, ReplayRefusal>,
}

/// Acquisition data beside the one native timed-refinement selection.
pub struct TimedRefinementProofData {
    /// The original live-clock ceiling of the timed run.
    pub max_clocks: std::num::NonZeroU64,
    /// Original package-wide emission acquisition, separate from native clocks.
    #[cfg(feature = "test-support")]
    pub emission_selections: Result<
        Vec<fsl_package_base::TemporalClockSelection>,
        Box<fsl_replay_base::outcome::front_end_refusal::CompileRefusal>,
    >,
    #[cfg(not(feature = "test-support"))]
    pub(crate) emission_selections: Result<
        Vec<fsl_package_base::TemporalClockSelection>,
        Box<fsl_replay_base::outcome::front_end_refusal::CompileRefusal>,
    >,
    /// Original abstract package bytes and reader join evidence.
    #[cfg(feature = "test-support")]
    pub abstract_package: Result<
        fsl_replay_certificate_check::certificate::zone_certificate::AbstractPackageProvision,
        fsl_package::EmitRefusal,
    >,
    #[cfg(not(feature = "test-support"))]
    pub(crate) abstract_package: Result<
        fsl_replay_certificate_check::certificate::zone_certificate::AbstractPackageProvision,
        fsl_package::EmitRefusal,
    >,
}

/// One authoritative refinement request shared by proof and trace checking.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::settle::zone_check::TimedRefinementSettlementRequest;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(request: &mut TimedRefinementSettlementRequest<'_, '_, '_>, replay: fn()) {
///     request.replay = replay;
/// }
/// ```
pub struct TimedRefinementSettlementRequest<'a, 'p, 'r> {
    /// Existing native refinement selection and original resources.
    pub replay:
        &'a fsl_replay_certificate_check::model_check::refinement_replay::RefinementReplayRequest<
            'p,
            'r,
        >,
    /// Original proof acquisition data.
    pub proof: TimedRefinementProofData,
    /// Original symbolic item identity.
    pub obligation: ItemObligation<serde_json::Value>,
    /// Original certificate checker ceilings.
    pub limits: CertificateCheckLimits,
    /// The same item-scoped native clock authority for both subjects.
    pub clocks: fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection,
}

fn refinement_inputs<'a>(
    request: TimedRefinementSettlementRequest<'a, 'a, '_>,
    ctx: &EvalContext<'_>,
) -> Result<CheckInputs<'a>, ReplayRefusal> {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    use fsl_replay_certificate_check::certificate::zone_certificate::CertifiedItem;
    let native = &request.replay.subject;
    let SubjectPackage::Source { package, .. } = native.concrete.package else {
        return Ok(Err(ZoneCertificateRefusal::UnsupportedItem));
    };
    let graph = package.checker_record();
    let Some(refinement) = graph
        .checked()
        .refinements()
        .iter()
        .zip(graph.refinement_facts())
        .find(|(refinement, _)| refinement.name() == native.refinement)
        .map(|(refinement, facts)| fsl_semantics::source::SourceRefinement::new(refinement, facts))
    else {
        return Ok(Err(ZoneCertificateRefusal::UnsupportedItem));
    };
    let abstract_initial = match &native.abstract_initial {
        fsl_replay_base::refinement::vocabulary::AbstractInitial::Snapshots(initial) => {
            initial.as_slice()
        }
        fsl_replay_base::refinement::vocabulary::AbstractInitial::Mapped => &[],
    };
    let model = refinement.refinement().concrete_model();
    if !matches!(
        request.clocks,
        fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection::RetainedNative
    ) {
        return Err(ReplayRefusal::Request(
            fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
        ));
    }
    let certificate = ZoneCertificateRequest {
        identity: request.replay.limits.identity,
        subject: crate::settling::copy_subject(&native.concrete, ctx)
            .map_err(|stop| replay_stop(ctx, stop))?,
        package_provision: Ok(None),
        model,
        max_clocks: request.proof.max_clocks,
        item: CertifiedItem::Refinement {
            refinement,
            abstract_package: request.proof.abstract_package.map(Box::new),
            abstract_initial,
        },
    };
    let selections =
        request
            .proof
            .emission_selections
            .map_err(|refusal| ReplayRefusal::Recompile {
                refusal,
                pointer: None,
            })?;
    Ok(Ok((
        certificate,
        selections,
        request.obligation,
        request.limits,
    )))
}

/// The package provision a source-route `request` with no provision reads,
/// produced from `clocks` under the invocation's cancellation; `None` when
/// the request holds its provision or reads the package route.
fn provide(
    request: &ZoneCertificateRequest<'_>,
    clocks: &[fsl_package_base::TemporalClockSelection],
    ctx: &EvalContext<'_>,
) -> Option<Result<fsl_package_base::PackageProvision, fsl_package::ImportViewRefusal>> {
    match (&request.package_provision, request.subject.package) {
        (
            Ok(None),
            fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Source {
                package,
                ..
            },
        ) => Some(fsl_package::provide_package(
            package,
            clocks,
            request.subject.limits.emit,
            ctx.bounds().cancel(),
        )),
        _ => None,
    }
}

/// `request` reading the provision [`provide`] produced, if any.
fn provided<'a>(
    mut request: ZoneCertificateRequest<'a>,
    provision: &'a Option<
        Result<fsl_package_base::PackageProvision, fsl_package::ImportViewRefusal>,
    >,
) -> ZoneCertificateRequest<'a> {
    if let Some(provision) = provision {
        request.package_provision = provision.as_ref().map(Some);
    }
    request
}

/// A kernel stop raised settling under `ctx`, carried as the replay refusal of
/// its portable record, or as the native construction stop it is when it is
/// no route stop.
fn replay_stop(ctx: &EvalContext<'_>, stop: filament_exact::Stop) -> ReplayRefusal {
    match ctx.portable_stop(stop, None) {
        Ok(record) => ReplayRefusal::Stopped(record),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
            ReplayRefusal::NativeExpansion(fsl_eval::simulation::ExpansionFailure::from_stop(stop))
        }
    }
}

/// Settle a portable kernel stop or return the original native refusal.
fn stop_record(ctx: &EvalContext<'_>, stop: Stop) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    match stop {
        Stop::Cancelled { cause } => Ok(ZoneCheckRecord::incomplete(IncompleteCause::Stopped {
            stop: Box::new(crate::settling::cancellation_stop(cause)),
        })),
        other => match ctx.portable_stop(other, None) {
            Ok(stop) => Ok(ZoneCheckRecord::incomplete(IncompleteCause::Stopped {
                stop,
            })),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => Err(native_replay_refusal(
                fsl_eval::simulation::ExpansionFailure::from_stop(stop),
            )),
        },
    }
}

fn stopped_record(stop: fsl_foundation::stop_record::StopRecord) -> ZoneCheckRecord {
    ZoneCheckRecord::incomplete(IncompleteCause::Stopped {
        stop: Box::new(stop),
    })
}

fn native_replay_refusal(stop: fsl_eval::simulation::ExpansionFailure) -> ZoneSettleRefusal {
    match stop {
        stop @ fsl_eval::simulation::ExpansionFailure::Allocation { .. } => {
            ZoneCheckRefusal::NativeConstruction(stop).into()
        }
        stop @ (fsl_eval::simulation::ExpansionFailure::Stopped(_)
        | fsl_eval::simulation::ExpansionFailure::Fault(_)
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
            ZoneSettleRefusal::ReplayMaterialization(Box::new(ReplayRefusal::NativeExpansion(stop)))
        }
    }
}

/// Read the stored shape before requesting the provision, preserving refusal order.
#[implements("FR-235-AC-2", "FR-430-AC-8")]
fn settle_certificate<'a>(
    stored: &StoredZoneCertificate<ItemObligation<serde_json::Value>>,
    inputs: impl FnOnce(&EvalContext<'_>) -> Result<CheckInputs<'a>, ReplayRefusal>,
    non_zeno: Option<NonZeno>,
    ctx: &mut EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    let proof = checked_form(stored, ctx)?;
    let inputs = match inputs(ctx) {
        Ok(inputs) => inputs,
        Err(refusal) => return replay_refusal(refusal, ctx),
    };
    let verdict = match inputs {
        Ok((request, selections, item, limits)) => {
            let provision = provide(&request, &selections, ctx);
            check_zone_certificate(provided(request, &provision), &item, &proof, limits, ctx)
        }
        Err(refusal) => Err(refusal),
    };
    certified(verdict, non_zeno, ctx)
}

/// FR-235: settle `item` as one terminal record. The map is exhaustive with
/// no `_` arm:
///
/// - V-1: `Holds` whose certificate the core accepts is
///   `Proved{ZoneCertified, Certified}`, `closed-scope`;
/// - V-6: a rejected certificate is `Inconclusive(CertificateRejected)`,
///   and one the checker refuses as naming another item or identity is
///   `Inconclusive(ReplayRefused(stale_dependency))`, as FR-127's row for a
///   certificate of another package; any other checker refusal is `Failed`;
///   `Undecided` is `Inconclusive` with the cause FR-127 or FR-235 names
///   (a deadlock only after a delay as `LassoNotConcretized`, a window
///   short of data as `UndecidedSuccessor`, both spec gap STD-493); a
///   replay that settles
///   `inconclusive` is `ReplayParity`, and one that refuses is
///   `ReplayRefused` (a fault is `Failed`);
/// - V-4: `Violated` whose replay reproduces is `Refuted`,
///   `decisive-counterexample`, an undefined evaluation's carrying its
///   cause on the counterexample;
/// - V-10: a reproduced time-lock is `Refuted`, `closed-scope`;
/// - V-7: `Stopped`, or a certificate check or replay a budget stopped, is
///   `Incomplete` naming the limit and its value, or `Cancelled` with
///   `cancel`'s cause;
/// - V-8: an `Unsupported` disposition is `Unsupported` with its cause,
///   and a reduction EN-6 does not apply is `UnsupportedReduction`;
/// - FR-160: a symmetry-reduced `Holds` is `Proved{Reduced, Uncertified}`,
///   and `SymmetryBroken` is `Inconclusive`.
///
/// A caller supplies the original inputs and cannot substitute a verdict.
///
/// ```compile_fail,E0308
/// use fsl_replay_certificate_check::certificate::zone_certificate::ZoneCertificateVerdict;
/// use fsl_replay_settle::settle::zone_check::ZoneSettlementRequest;
/// use ix_trace_rs::trace;
/// #[trace("FR-235-AC-2", "FR-1051-AC-42")]
/// fn substitute(request: &mut ZoneSettlementRequest<'_>, replay: fn() -> ZoneCertificateVerdict) {
///     request.replay = replay;
/// }
/// ```
///
/// Settlement scopes are concrete data even when a caller's type implements
/// `Clone` and `Eq`.
///
/// ```compile_fail,E0308
/// use fsl_route::deadlock::ItemObligation;
/// use fsl_replay_settle::settle::zone_check::ZoneSettlementRequest;
/// use ix_trace_rs::trace;
/// struct Scope { callback: fn() }
/// impl Clone for Scope {
///     fn clone(&self) -> Self { (self.callback)(); Self { callback: self.callback } }
/// }
/// impl PartialEq for Scope {
///     fn eq(&self, _: &Self) -> bool { (self.callback)(); true }
/// }
/// impl Eq for Scope {}
/// #[trace("FR-1051-AC-42")]
/// fn custom_scope(request: &mut ZoneSettlementRequest<'_>, scope: ItemObligation<Scope>) {
///     request.obligation = scope;
/// }
/// ```
///
/// ```compile_fail,E0308
/// use fsl_route::deadlock::ItemObligation;
/// use fsl_replay_settle::settle::zone_check::TimedRefinementSettlementRequest;
/// use ix_trace_rs::trace;
/// struct Scope { callback: fn() }
/// impl Clone for Scope {
///     fn clone(&self) -> Self { (self.callback)(); Self { callback: self.callback } }
/// }
/// impl PartialEq for Scope {
///     fn eq(&self, _: &Self) -> bool { (self.callback)(); true }
/// }
/// impl Eq for Scope {}
/// #[trace("FR-1051-AC-42")]
/// fn custom_scope(request: &mut TimedRefinementSettlementRequest<'_, '_, '_>, scope: ItemObligation<Scope>) {
///     request.obligation = scope;
/// }
/// ```
#[implements("FR-235-AC-1", "FR-235-AC-2", "FR-235-AC-3")]
#[implements("FR-235-AC-10")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_zone_check<'a>(
    item: ZoneItem<'_>,
    request: ZoneSettlementRequest<'a>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    let ZoneSettlementRequest {
        certificate,
        obligation,
        limits,
        clocks,
        exploration,
        replay,
    } = request;
    let outcome = match item {
        ZoneItem::Unsupported(disposed) => {
            return Ok(ZoneCheckRecord::row(
                TerminalValue::Unsupported(UnavailabilityCause::from(disposed)),
                ResultLabel::Unsupported,
                SettlementBasis::Unavailable,
                Execution::Completed,
                Truth::Unavailable,
            ))
        }
        ZoneItem::Outcome(outcome) => outcome,
    };
    Ok(match outcome {
        ZoneCheckOutcome::Holds {
            certificate: stored,
            ..
        } => {
            let proof = checked_form(stored, ctx)?;
            let provision = provide(&certificate, clocks.rows(), ctx);
            let certificate = provided(certificate, &provision);
            let item = match &certificate.item {
                fsl_replay_certificate_check::certificate::zone_certificate::CertifiedItem::Clause { claim } =>
                    Some(fsl_replay_base::model_check::item::CheckItem::Clause { claim }),
                _ => None,
            };
            if let Some(item) = item.filter(|_| {
                !matches!(
                    certificate.package_provision,
                    Err(_)
                        | Ok(Some(fsl_package_base::PackageProvision {
                            emission: fsl_package_base::AnalysisEmission::Refused(_),
                            ..
                        }))
                )
            }) {
                fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
                    &certificate.subject, item, clocks.rows(), &clocks, ctx,
                ).map_err(|error| ZoneSettleRefusal::ReplayMaterialization(Box::new(error)))?;
            }
            let verdict = check_zone_certificate(certificate, &obligation, &proof, limits, ctx);
            certified(verdict, stored.non_zeno, ctx)?
        }
        ZoneCheckOutcome::HoldsUnchecked { non_zeno, .. } => {
            let mut record = ZoneCheckRecord::row(
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Uncertified,
                },
                ResultLabel::Proved,
                SettlementBasis::ClosedScope,
                Execution::Completed,
                Truth::Satisfied,
            );
            record.non_zeno = *non_zeno;
            record
        }
        // FR-160 (FSpec FR-430): a symmetry-reduced proof, which no core
        // checker reads. FR-235's map has no reduced row (spec gap
        // STD-493); FR-160's is used.
        ZoneCheckOutcome::HoldsReduced { reductions, .. } => ZoneCheckRecord::row(
            TerminalValue::Proved {
                basis: ProofBasis::Reduced {
                    reductions: reductions.clone(),
                },
                certification: Certification::Uncertified,
            },
            ResultLabel::Proved,
            SettlementBasis::ClosedScope,
            Execution::Completed,
            Truth::Satisfied,
        ),
        ZoneCheckOutcome::Reduction { cause, .. } => match cause {
            // V-8 (FSpec FR-430): a reduction EN-6 does not apply.
            ZoneReduction::Unsupported { reduction } => ZoneCheckRecord::row(
                TerminalValue::Unsupported(UnavailabilityCause::UnsupportedReduction {
                    reduction: *reduction,
                }),
                ResultLabel::Unsupported,
                SettlementBasis::Unavailable,
                Execution::Completed,
                Truth::Unavailable,
            ),
            // FR-160's V-6 row.
            ZoneReduction::SymmetryBroken { population, cause } => {
                ZoneCheckRecord::inconclusive(InconclusiveCause::SymmetryBroken {
                    population: population.clone(),
                    cause: cause.clone(),
                })
            }
        },
        ZoneCheckOutcome::Undecided {
            cause, non_zeno, ..
        } => {
            let mut record = ZoneCheckRecord::inconclusive(undecided_cause(cause));
            record.non_zeno = *non_zeno;
            record
        }
        ZoneCheckOutcome::Stopped { cause, .. } => stopped(cause.clone(), ctx),
        ZoneCheckOutcome::Violated {
            counterexample,
            non_zeno,
            ..
        } => match replay
            .and_then(|data| {
                data.zone(
                    &certificate,
                    &clocks,
                    exploration,
                    counterexample,
                    output_owner,
                    ctx,
                )
            })
            .map(|result| result.into_observations().0)
        {
            Ok(observation) => {
                replay_observation_record(observation, counterexample, *non_zeno, ctx)?
            }
            // A fault stays a tool failure (ADR-013 C-09).
            Err(refusal) => return replay_refusal(refusal, ctx),
        },
    })
}

/// Settle an EN-6 native result with no certificate construction or replay.
///
/// A native refutation keeps the concrete finding the search already
/// observed, but is explicitly marked as not replay-checked.
pub fn settle_zone_check_unchecked(
    item: ZoneItem<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    let outcome = match item {
        ZoneItem::Unsupported(disposed) => {
            return Ok(ZoneCheckRecord::row(
                TerminalValue::Unsupported(UnavailabilityCause::from(disposed)),
                ResultLabel::Unsupported,
                SettlementBasis::Unavailable,
                Execution::Completed,
                Truth::Unavailable,
            ));
        }
        ZoneItem::Outcome(outcome) => outcome,
    };
    Ok(match outcome {
        ZoneCheckOutcome::Holds { .. } => {
            ZoneCheckRecord::row(
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Uncertified,
                },
                ResultLabel::Proved,
                SettlementBasis::ClosedScope,
                Execution::Completed,
                Truth::Satisfied,
            )
        }
        ZoneCheckOutcome::HoldsUnchecked { non_zeno, .. } => {
            let mut record = ZoneCheckRecord::row(
                TerminalValue::Proved {
                    basis: ProofBasis::Exhaustive,
                    certification: Certification::Uncertified,
                },
                ResultLabel::Proved,
                SettlementBasis::ClosedScope,
                Execution::Completed,
                Truth::Satisfied,
            );
            record.non_zeno = *non_zeno;
            record
        }
        ZoneCheckOutcome::HoldsReduced { reductions, .. } => ZoneCheckRecord::row(
            TerminalValue::Proved {
                basis: ProofBasis::Reduced {
                    reductions: reductions.clone(),
                },
                certification: Certification::Uncertified,
            },
            ResultLabel::Proved,
            SettlementBasis::ClosedScope,
            Execution::Completed,
            Truth::Satisfied,
        ),
        ZoneCheckOutcome::Violated {
            counterexample,
            non_zeno,
            ..
        } => {
            let counterexample = match counterexample.copy_within(ctx.bounds(), ctx.builder()) {
                Ok(counterexample) => counterexample,
                Err(stop) => return stop_record(ctx, stop),
            };
            let basis = match counterexample.kind {
                CounterexampleKind::TimeLock => SettlementBasis::ClosedScope,
                CounterexampleKind::Formula
                | CounterexampleKind::Deadlock
                | CounterexampleKind::Race(_)
                | CounterexampleKind::UndefinedEvaluation(_)
                | CounterexampleKind::LoopProof(_) => SettlementBasis::DecisiveCounterexample,
            };
            ZoneCheckRecord {
                counterexample: Some(counterexample),
                non_zeno: *non_zeno,
                ..ZoneCheckRecord::row(
                    TerminalValue::Refuted,
                    ResultLabel::Refuted,
                    basis,
                    Execution::Completed,
                    Truth::Violated,
                )
            }
        }
        ZoneCheckOutcome::Undecided {
            cause, non_zeno, ..
        } => {
            let mut record = ZoneCheckRecord::inconclusive(undecided_cause(cause));
            record.non_zeno = *non_zeno;
            record
        }
        ZoneCheckOutcome::Reduction { cause, .. } => match cause {
            ZoneReduction::Unsupported { reduction } => ZoneCheckRecord::row(
                TerminalValue::Unsupported(UnavailabilityCause::UnsupportedReduction {
                    reduction: *reduction,
                }),
                ResultLabel::Unsupported,
                SettlementBasis::Unavailable,
                Execution::Completed,
                Truth::Unavailable,
            ),
            ZoneReduction::SymmetryBroken { population, cause } => {
                ZoneCheckRecord::inconclusive(InconclusiveCause::SymmetryBroken {
                    population: population.clone(),
                    cause: cause.clone(),
                })
            }
        },
        ZoneCheckOutcome::Stopped { cause, .. } => stopped(cause.clone(), ctx),
    })
}

/// Map observations produced by the checker after the request was bound.
fn replay_observation_record(
    observation: ModelTraceObservation,
    counterexample: &TemporalCounterexample,
    non_zeno: Option<NonZeno>,
    ctx: &EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    Ok(match observation {
        ModelTraceObservation::Reproduced { .. } => {
            let counterexample = match counterexample.copy_within(ctx.bounds(), ctx.builder()) {
                Ok(counterexample) => counterexample,
                Err(stop) => return stop_record(ctx, stop),
            };
            let basis = match counterexample.kind {
                CounterexampleKind::TimeLock => SettlementBasis::ClosedScope,
                CounterexampleKind::Formula
                | CounterexampleKind::Deadlock
                | CounterexampleKind::Race(_)
                | CounterexampleKind::UndefinedEvaluation(_)
                | CounterexampleKind::LoopProof(_) => SettlementBasis::DecisiveCounterexample,
            };
            ZoneCheckRecord {
                counterexample: Some(counterexample),
                non_zeno,
                replay_checked: true,
                ..ZoneCheckRecord::row(
                    TerminalValue::Refuted,
                    ResultLabel::Refuted,
                    basis,
                    Execution::Completed,
                    Truth::Violated,
                )
            }
        }
        ModelTraceObservation::Inconclusive(cause) => {
            ZoneCheckRecord::inconclusive(InconclusiveCause::ReplayParity(cause))
        }
        ModelTraceObservation::Stopped { stop, .. } => {
            ZoneCheckRecord::incomplete(IncompleteCause::Stopped {
                stop: Box::new(stop),
            })
        }
        ModelTraceObservation::FamilyIncomplete(cause) => {
            ZoneCheckRecord::incomplete(IncompleteCause::FamilySemanticIncomplete(Box::new(cause)))
        }
        ModelTraceObservation::FamilyIncompleteShared(cause) => {
            ZoneCheckRecord::incomplete(IncompleteCause::SharedFamilySemanticIncomplete(cause))
        }
    })
}

/// The V-6 cause of an undecided EN-6 run.
#[cfg(test)]
mod replay_rows {
    use super::*;
    use filament_semantic_value::catalog::Category;
    use fsl_replay_base::model_check::replay::vocabulary::ModelTraceValue;
    use fsl_replay_base::result::{DisagreementCause, ReplayResultVerdict};
    use ix_trace_rs::trace;

    fn payload(kind: CounterexampleKind) -> TemporalCounterexample {
        TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: None,
            fairness: Vec::new(),
            kind,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        }
    }

    #[trace("TC-690", "FR-235-AC-1")]
    #[test]
    fn checker_observation_rows_preserve_parity_and_native_stop() {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let mut eval = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let violation = payload(CounterexampleKind::Formula);
        let proved = ReplayResultVerdict::from_category(Category::Violation);
        let replayed = ReplayResultVerdict::from_category(Category::Incomplete);
        let record = replay_observation_record(
            ModelTraceObservation::Inconclusive(DisagreementCause::NoValue { proved, replayed }),
            &violation,
            None,
            &eval,
        )
        .expect("inconclusive observation settles");
        assert!(
            matches!(record.value().native_value(), TerminalValue::Inconclusive(
            InconclusiveCause::ReplayParity(DisagreementCause::NoValue { proved: actual_proved, replayed: actual_replayed })) if *actual_proved == proved && *actual_replayed == replayed)
        );
        assert!(record.counterexample().is_none());
        let record = replay_observation_record(
            ModelTraceObservation::Stopped {
                stop: ModelCheckLimit::MaxStates.stop_record(1, None),
                count: Some(1),
            },
            &violation,
            None,
            &eval,
        )
        .expect("stopped observation settles");
        assert!(matches!(
            record.value().incomplete_cause(),
            Some(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                    && stop.bound == Some(1)
        ));
        assert_eq!(
            (record.label(), record.execution(), record.basis()),
            (
                ResultLabel::Failed,
                Execution::ResourceIncomplete,
                SettlementBasis::Unavailable
            )
        );
        assert!(record.counterexample().is_none());
    }

    #[trace("TC-690", "FR-235-AC-1")]
    #[test]
    fn checker_observation_rows_keep_the_native_freedom_basis() {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let mut eval = fsl_eval::context::EvalContext::route_root(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        for (kind, basis) in [
            (
                CounterexampleKind::Deadlock,
                SettlementBasis::DecisiveCounterexample,
            ),
            (CounterexampleKind::TimeLock, SettlementBasis::ClosedScope),
        ] {
            let violation = payload(kind);
            let record = replay_observation_record(
                ModelTraceObservation::Reproduced {
                    value: ModelTraceValue::Truth(false),
                    trace_position: None,
                },
                &violation,
                None,
                &eval,
            )
            .expect("reproduced observation settles");
            assert!(matches!(
                record.value().native_value(),
                TerminalValue::Refuted
            ));
            assert_eq!(record.basis(), basis);
            assert_eq!(record.counterexample(), Some(&violation));
        }
    }
}

/// The V-6 cause of an undecided EN-6 run.
pub fn undecided_cause(cause: &ZoneUndecided) -> InconclusiveCause {
    match cause {
        // FR-127's V-6 rows, which FR-235 extends.
        ZoneUndecided::NoInitialState => InconclusiveCause::NoInitialState,
        ZoneUndecided::NoInstance => InconclusiveCause::NoInstance,
        ZoneUndecided::UndecidedSuccessor(_) => InconclusiveCause::UndecidedSuccessor,
        // FR-235's V-6 rows.
        ZoneUndecided::NoAdmittedBehaviour => InconclusiveCause::NoAdmittedBehaviour,
        ZoneUndecided::LassoNotConcretized => InconclusiveCause::LassoNotConcretized,
        // Spec gap STD-493: a violation found with no counterexample
        // form, as FR-241's lasso that does not concretise.
        ZoneUndecided::DeadlockAfterDelay => InconclusiveCause::LassoNotConcretized,
        // Spec gap STD-493: a reading with no value (ADR-024 WA-4), as
        // FR-127's undecided successor reading.
        ZoneUndecided::InsufficientData(_) => InconclusiveCause::UndecidedSuccessor,
    }
}

/// The V-7 record of an EN-6 run that `cause` stopped.
fn stopped(cause: ZoneStop, ctx: &EvalContext<'_>) -> ZoneCheckRecord {
    match stop_cause(cause, ctx.bounds().cancel()) {
        Some(cause) => ZoneCheckRecord::incomplete(cause),
        None => ZoneCheckRecord::failed(),
    }
}

/// Preserve the source engine's limit and cancellation identity at adapters.
pub fn stop_cause(cause: ZoneStop, cancel: &Cancel) -> Option<IncompleteCause> {
    match cause {
        ZoneStop::LimitReached(limit) => {
            let (limit, value) = match limit {
                ZoneCheckLimit::MaxSymbolicStates(value) => {
                    (ModelCheckLimit::ZoneMaxSymbolicStates, value)
                }
                ZoneCheckLimit::MaxSymbolicTransitions(value) => {
                    (ModelCheckLimit::ZoneMaxSymbolicTransitions, value)
                }
                ZoneCheckLimit::MaxAutomatonStates(value) => {
                    (ModelCheckLimit::ZoneMaxAutomatonStates, value)
                }
                ZoneCheckLimit::MaxZoneBytes(value) => (ModelCheckLimit::ZoneMaxZoneBytes, value),
                ZoneCheckLimit::MaxCheckWork(value) => (ModelCheckLimit::ZoneMaxCheckWork, value),
                ZoneCheckLimit::MaxClocks(value) => (ModelCheckLimit::MaxClocks, value),
            };
            Some(IncompleteCause::Stopped {
                stop: Box::new(limit.stop_record(value, None)),
            })
        }
        ZoneStop::Cancelled => cancel.cause().map(|source| IncompleteCause::Stopped {
            stop: Box::new(crate::settling::cancellation_stop(source)),
        }),
    }
}

/// FR-235's rows for a `Holds` by what FR-245's checker returned for its
/// certificate: `Proved{ZoneCertified, Certified}` only when it accepts.
#[implements("FR-235-AC-2")]
fn certified<O>(
    checked: Result<ZoneCertificateVerdict, ZoneCertificateRefusal<O>>,
    non_zeno: Option<NonZeno>,
    ctx: &EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    let mut record = match checked {
        Ok(ZoneCertificateVerdict::Accepted) => ZoneCheckRecord::row(
            TerminalValue::Proved {
                basis: ProofBasis::ZoneCertified,
                certification: Certification::Certified,
            },
            ResultLabel::Proved,
            SettlementBasis::ClosedScope,
            Execution::Completed,
            Truth::Satisfied,
        ),
        Ok(ZoneCertificateVerdict::Rejected(CertificateRejection { rule, at })) => {
            let at = match fsl_replay_base::proof_result::SharedCertificateLocus::try_new(
                at,
                ctx.bounds(),
                ctx.builder(),
            ) {
                Ok(at) => at,
                Err((at, failure)) => {
                    return Err(ZoneSettleRefusal::CertificateRetention {
                        rejection: CertificateRejection { rule, at },
                        failure,
                    });
                }
            };
            ZoneCheckRecord::inconclusive(InconclusiveCause::CertificateRejected { rule, at })
        }
        Ok(ZoneCertificateVerdict::Stopped(cause)) => ZoneCheckRecord::incomplete(cause),
        Err(refusal) => {
            let code = refusal.code();
            match refusal {
                ZoneCertificateRefusal::SourceKey(original) => {
                    return Err(ZoneCheckRefusal::SourceKey { original, code }.into())
                }
                ZoneCertificateRefusal::NativeConstruction(stop) => {
                    return Err(ZoneCheckRefusal::NativeConstruction(stop).into());
                }
                ZoneCertificateRefusal::Package(refusal) => emission_row(*refusal, ctx)?,
                ZoneCertificateRefusal::Provision(refusal) => match *refusal {
                    ImportViewRefusal::RootEmission { refusal }
                    | ImportViewRefusal::Emission {
                        refusal: Some(refusal),
                        ..
                    } => emission_row(*refusal, ctx)?,
                    ImportViewRefusal::Read { refusal, .. } => match *refusal {
                        StageFailure::Cancelled(cause) => {
                            stop_record(ctx, Stop::Cancelled { cause })?
                        }
                        _ => ZoneCheckRecord::failed(),
                    },
                    _ => ZoneCheckRecord::failed(),
                },
                ZoneCertificateRefusal::Admission(refusal) => match *refusal {
                    AdmissionFailure::Stopped(stop) => stop_record(ctx, stop)?,
                    AdmissionFailure::Recorded(record) => stopped_record(record),
                    AdmissionFailure::Refused(_)
                    | AdmissionFailure::Incomplete(_)
                    | AdmissionFailure::Fault(_) => ZoneCheckRecord::failed(),
                },
                ZoneCertificateRefusal::TimedSubject(refusal) => match *refusal {
                    TimedSubjectRefusal::Construction(stop) => match stop {
                        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
                            ZoneCheckRecord::incomplete(IncompleteCause::Stopped {
                                stop: Box::new(record),
                            })
                        }
                        failure @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
                        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                            return Err(ZoneCheckRefusal::NativeConstruction(failure).into());
                        }
                        fsl_eval::simulation::ExpansionFailure::Fault(_) => {
                            ZoneCheckRecord::failed()
                        }
                    },
                    TimedSubjectRefusal::Cancelled(cause) => {
                        stop_record(ctx, Stop::Cancelled { cause })?
                    }
                    TimedSubjectRefusal::NotSimulated(NotSimulated::Stopped(stop)) => {
                        stopped_record(stop)
                    }
                    _ => ZoneCheckRecord::failed(),
                },
                ZoneCertificateRefusal::TaskProductPlan(refusal) => match *refusal {
                    TaskProductPlanRefusal::Stopped(ModelKeyError::Stopped(stop)) => {
                        stopped_record(stop)
                    }
                    _ => ZoneCheckRecord::failed(),
                },
                ZoneCertificateRefusal::ObligationMismatch { .. }
                | ZoneCertificateRefusal::IdentityMismatch { .. }
                | ZoneCertificateRefusal::RefinementMismatch { .. }
                | ZoneCertificateRefusal::ProvisionBinding(_) => {
                    ZoneCheckRecord::inconclusive(InconclusiveCause::ReplayRefused(
                        fsl_foundation::diagnostic::Code::StaleDependency,
                    ))
                }
                // FR-125 Instancing: the item has no instance set to check over.
                ZoneCertificateRefusal::Vacuous(vacuity) => {
                    ZoneCheckRecord::inconclusive(undecided_cause(&vacuity.into()))
                }
                // A checker that cannot read the certificate's item is a tool
                // failure (ADR-013 C-09), never a verdict.
                ZoneCertificateRefusal::UnsupportedItem
                | ZoneCertificateRefusal::Unbounded
                | ZoneCertificateRefusal::Undecided
                | ZoneCertificateRefusal::Fault(_) => ZoneCheckRecord::failed(),
            }
        }
    };
    record.non_zeno = non_zeno;
    record.certificate_checked = true;
    Ok(record)
}

fn emission_row(
    refusal: EmitRefusal,
    ctx: &EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    match refusal {
        EmitRefusal::Stopped(stop) => stop_record(ctx, *stop),
        EmitRefusal::Cancelled { cause } => stop_record(ctx, Stop::Cancelled { cause }),
        _ => Ok(ZoneCheckRecord::failed()),
    }
}

/// FR-144 and FSpec FR-430: settle EN-6's timed refinement item as one
/// terminal record. Its safety half settles by FR-144's rows over EN-6's
/// causes:
///
/// - V-1: `Holds` settles `Proved{ZoneCertified, Certified}` only when
///   `check` (FR-245 over FR-244's refinement form) accepts its
///   certificate, by [`settle_zone_check`]'s certificate rows;
/// - V-4: `Violated` settles `refuted`, `decisive-counterexample`, only
///   when `replay` (FR-145 over FR-241's delays) reproduces it; a replay
///   that disagrees is `ReplayParity`, one that a budget stops is V-7
///   naming the limit, and a refusal is `ReplayRefused` (a fault `failed`);
/// - V-6: `Undecided` is `inconclusive` with the zone search's cause, or
///   with the mapping's (`mapping-undetermined`, `undecided-successor`);
/// - V-7: `Stopped` is `incomplete` naming the EN-6 or step budget, or the
///   cancellation;
/// - an evaluator fault is `failed`.
///
/// The item's value is the safety half's unless the safety half is
/// `proved`, and then it is the liveness half's (FR-144, as
/// `settle_refinement` settles an untimed item): a liveness half that holds
/// is `Proved{Exhaustive, Uncertified}`, since no core checker covers it
/// (ADR-020 CT-4); a `Violated` one is `refuted` only through `replay` of its
/// lasso; an `Unsupported` one is V-8 with its cause (ADR-020 AX-5); and
/// otherwise it takes the safety half's rows.
#[implements("FR-430-AC-8", "FR-144-AC-4")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_timed_refinement<'a>(
    outcome: &TimedRefinementOutcome<serde_json::Value>,
    request: TimedRefinementSettlementRequest<'a, 'a, '_>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    let native = request.replay;
    let max_clocks = request.proof.max_clocks;
    let retained_clocks = matches!(
        request.clocks,
        fsl_replay_base::certificate::subject::vocabulary::SettlementClockSelection::RetainedNative
    );
    let replay = |payload: &TemporalCounterexample,
                  _: &mut OutputAdmission,
                  ctx: &mut EvalContext<'_>| {
        if !retained_clocks {
            return Err(ReplayRefusal::Request(
                fsl_replay_base::request::ReplayRequestRefusal::AdmissionMismatch,
            ));
        }
        fsl_replay_certificate_check::model_check::refinement_replay::replay_timed_refinement_trace(
            native, payload, max_clocks, ctx,
        )
    };
    let inputs = |ctx: &EvalContext<'_>| refinement_inputs(request, ctx);
    let liveness = match (&outcome.safety, &outcome.liveness) {
        (TimedSafetyOutcome::Holds { certificate, .. }, Some(liveness)) => {
            let safety = settle_certificate(certificate, inputs, None, ctx)?;
            if !matches!(safety.value.native_value(), TerminalValue::Proved { .. }) {
                return Ok(safety);
            }
            liveness
        }
        (safety, _) => return timed_safety(safety, output_owner, ctx, inputs, replay),
    };
    Ok(match liveness {
        // No core checker covers the liveness half (ADR-020 CT-4).
        TimedLivenessHalf::Checked(TimedLivenessOutcome::Holds { .. }) => ZoneCheckRecord::row(
            TerminalValue::Proved {
                basis: ProofBasis::Exhaustive,
                certification: Certification::Uncertified,
            },
            ResultLabel::Proved,
            SettlementBasis::ClosedScope,
            Execution::Completed,
            Truth::Satisfied,
        ),
        TimedLivenessHalf::Checked(TimedLivenessOutcome::Violated { counterexample, .. }) => {
            violated(counterexample, replay, output_owner, ctx)?
        }
        TimedLivenessHalf::Checked(TimedLivenessOutcome::Undecided { cause, .. }) => {
            undecided(cause)
        }
        TimedLivenessHalf::Checked(TimedLivenessOutcome::Stopped { cause, .. }) => {
            timed_stopped(cause.clone(), ctx)
        }
        TimedLivenessHalf::Checked(TimedLivenessOutcome::Fault { .. }) => ZoneCheckRecord::failed(),
        // The item layer reports a refused liveness half as its refusal; a
        // settlement that reaches here proves nothing.
        TimedLivenessHalf::Refused(ZoneCheckRefusal::NativeConstruction(stop)) => {
            return Err(ZoneCheckRefusal::NativeConstruction(stop.clone()).into());
        }
        TimedLivenessHalf::Refused(_) => ZoneCheckRecord::failed(),
    })
}

/// The safety half's record, by FR-144's rows over EN-6's causes.
#[implements("FR-430-AC-8")]
fn timed_safety<'a>(
    outcome: &TimedSafetyOutcome<serde_json::Value>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    inputs: impl FnOnce(&EvalContext<'_>) -> Result<CheckInputs<'a>, ReplayRefusal>,
    replay: impl FnOnce(
        &TemporalCounterexample,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<RefinementTraceSettlement, ReplayRefusal>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    Ok(match outcome {
        TimedSafetyOutcome::Holds { certificate, .. } => {
            return settle_certificate(certificate, inputs, None, ctx)
        }
        TimedSafetyOutcome::Violated { counterexample, .. } => {
            return violated(counterexample, replay, output_owner, ctx)
        }
        TimedSafetyOutcome::Undecided { cause, .. } => undecided(cause),
        TimedSafetyOutcome::Stopped { cause, .. } => timed_stopped(cause.clone(), ctx),
        TimedSafetyOutcome::Fault { .. } => ZoneCheckRecord::failed(),
    })
}

/// The checker's reading of the certificate an engine stored.
fn checked_form(
    certificate: &StoredZoneCertificate<ItemObligation<serde_json::Value>>,
    ctx: &EvalContext<'_>,
) -> Result<ZoneCertificate<ItemObligation<serde_json::Value>>, ZoneSettleRefusal> {
    read_stored_certificate(certificate, ctx).map_err(|error| match error {
        fsl_replay_certificate_check::certificate::zone::ZoneError::Stopped(stop) => {
            ZoneSettleRefusal::ReplayMaterialization(Box::new(replay_stop(ctx, stop)))
        }
        _ => ZoneCheckRefusal::Fault("zone-certificate-shape").into(),
    })
}

/// A half's counterexample: `refuted`, `decisive-counterexample`, only when
/// `replay` (FR-145 over FR-241's delays) reproduces it.
#[implements("FR-144-AC-4")]
fn violated(
    counterexample: &TemporalCounterexample,
    replay: impl FnOnce(
        &TemporalCounterexample,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<RefinementTraceSettlement, ReplayRefusal>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    Ok(match replay(counterexample, output_owner, ctx) {
        Ok(RefinementTraceSettlement::Reproduced { .. }) => ZoneCheckRecord {
            counterexample: Some(
                match counterexample.copy_within(ctx.bounds(), ctx.builder()) {
                    Ok(counterexample) => counterexample,
                    Err(stop) => return stop_record(ctx, stop),
                },
            ),
            replay_checked: true,
            ..ZoneCheckRecord::row(
                TerminalValue::Refuted,
                ResultLabel::Refuted,
                SettlementBasis::DecisiveCounterexample,
                Execution::Completed,
                Truth::Violated,
            )
        },
        Ok(RefinementTraceSettlement::Inconclusive(cause)) => {
            ZoneCheckRecord::inconclusive(InconclusiveCause::ReplayParity(cause))
        }
        Ok(RefinementTraceSettlement::Stopped(reached)) => {
            ZoneCheckRecord::incomplete(IncompleteCause::Stopped {
                stop: Box::new(reached),
            })
        }
        // A fault stays a tool failure (ADR-013 C-09).
        Err(refusal) => return replay_refusal(refusal, ctx),
    })
}

#[implements("FR-235-AC-3", "FR-144-AC-4")]
#[implements("FR-1051-AC-43")]
fn replay_refusal(
    refusal: ReplayRefusal,
    ctx: &EvalContext<'_>,
) -> Result<ZoneCheckRecord, ZoneSettleRefusal> {
    let refusal = match refusal {
        ReplayRefusal::Stopped(stop) => {
            return Ok(ZoneCheckRecord::incomplete(IncompleteCause::Stopped {
                stop,
            }));
        }
        ReplayRefusal::Admission(AdmissionFailure::Stopped(stop)) => return stop_record(ctx, stop),
        ReplayRefusal::Admission(AdmissionFailure::Recorded(record)) => {
            return Ok(stopped_record(record))
        }
        ReplayRefusal::RefinementSubject(original) => match *original {
            ProtocolSystemsRefusal::Package(failure) => match (*failure).into_stop() {
                Ok(stop) => return Ok(stopped_record(stop)),
                Err(failure) => ReplayRefusal::RefinementSubject(Box::new(
                    ProtocolSystemsRefusal::Package(Box::new(failure)),
                )),
            },
            other => ReplayRefusal::RefinementSubject(Box::new(other)),
        },
        original @ (ReplayRefusal::NativeClause(_)
        | ReplayRefusal::NativeClausePreparation(_)
        | ReplayRefusal::InitialMapping(_)
        | ReplayRefusal::ValueMaterialization(_)) => {
            return Err(ZoneSettleRefusal::ReplayMaterialization(Box::new(original)))
        }
        ReplayRefusal::NativeExpansion(stop) => return Err(native_replay_refusal(stop)),
        other => other,
    };
    if is_replay_materialization_failure(&refusal) {
        return Err(ZoneSettleRefusal::ReplayMaterialization(Box::new(refusal)));
    }
    if let Some(requested) = refusal.native_allocation_requested() {
        return Err(ZoneCheckRefusal::NativeConstruction(
            fsl_eval::simulation::ExpansionFailure::allocation(requested),
        )
        .into());
    }
    Ok(match TerminalValue::from(&refusal) {
        TerminalValue::Inconclusive(cause) => ZoneCheckRecord::inconclusive(cause),
        _ => ZoneCheckRecord::failed(),
    })
}

fn is_replay_materialization_failure(refusal: &ReplayRefusal) -> bool {
    matches!(
        refusal,
        ReplayRefusal::OutputAdmission(_)
            | ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
            | ReplayRefusal::ReplayMaterializationReservationSizeOverflow
    )
}

/// A half that decided nothing: `inconclusive` with the zone search's
/// cause or the mapping's.
fn undecided(cause: &TimedRefinementUndecided) -> ZoneCheckRecord {
    ZoneCheckRecord::inconclusive(match cause {
        TimedRefinementUndecided::Zone(zone) => undecided_cause(zone),
        TimedRefinementUndecided::Undetermined(undetermined) => undetermined_cause(undetermined),
    })
}

/// A half that stopped: `incomplete` naming the EN-6 or step budget, or
/// the cancellation.
fn timed_stopped(cause: TimedRefinementStop, ctx: &EvalContext<'_>) -> ZoneCheckRecord {
    match cause {
        TimedRefinementStop::Zone(zone) => stopped(zone, ctx),
        TimedRefinementStop::Step(reached) => {
            ZoneCheckRecord::incomplete(IncompleteCause::Stopped {
                stop: Box::new(reached),
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::proof_result::certificate_locus::CertificateLocus;
    use fsl_replay_base::proof_result::certificate_rule::CertificateRule;
    use ix_trace_rs::trace;

    fn eval(builder_bytes: u64) -> EvalContext<'static> {
        let bounds = fsl_replay_base::test_support::fixture_bounds();
        EvalContext::route_root(
            bounds,
            filament_eval::StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes,
            },
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        )
    }

    #[test]
    #[trace("FR-235-AC-2")]
    fn an_unsupported_certificate_refusal_is_a_failure_without_evidence() {
        let context = eval(1024);
        let record = certified::<()>(Err(ZoneCertificateRefusal::UnsupportedItem), None, &context)
            .expect("the private refusal map needs no retained witness");
        assert!(matches!(
            record.value().native_value(),
            TerminalValue::Failed
        ));
        assert_eq!(record.label(), ResultLabel::Failed);
        assert!(record.counterexample().is_none());
    }

    #[test]
    #[trace("FR-235-AC-2", "FR-289-AC-3")]
    fn nonportable_allocation_stop_remains_a_typed_native_refusal() {
        let context = eval(1024);
        let original = filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: 73,
        });
        let result = stop_record(&context, original.clone());
        let Err(ZoneSettleRefusal::Check(ZoneCheckRefusal::NativeConstruction(stop))) = result
        else {
            panic!("a raw allocation stop remains typed, not a generic result: {result:?}");
        };
        assert_eq!(stop, fsl_eval::simulation::ExpansionFailure::allocation(73));
    }

    #[test]
    #[trace("FR-235-AC-3", "FR-289-AC-3")]
    fn replay_stop_preserves_its_original_portable_stop_record() {
        let context = eval(1024);
        let original = Box::new(fsl_foundation::stop_record::StopRecord {
            cause: fsl_foundation::stop_record::StopCause::Deadline,
            setting: Some(fsl_foundation::stop_record::DEADLINE_SETTING),
            bound: None,
            needed: None,
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        });
        let original_ptr = std::ptr::from_ref(original.as_ref());
        let record = replay_refusal(ReplayRefusal::Stopped(original), &context)
            .expect("a portable replay stop becomes an incomplete record");
        let Some(IncompleteCause::Stopped { stop }) = record.value().incomplete_cause() else {
            panic!("the terminal retains its exact portable stop cause");
        };
        assert!(std::ptr::eq(stop.as_ref(), original_ptr));
        assert_eq!(stop.cause, fsl_foundation::stop_record::StopCause::Deadline);
    }

    #[test]
    #[trace("FR-235-AC-2", "FR-430-AC-8")]
    fn rejected_and_stopped_checks_keep_their_exact_locus_and_bound() {
        let context = eval(1024);
        for at in [
            CertificateLocus::Entry { index: 0 },
            CertificateLocus::ZoneNode { node: 0 },
        ] {
            let entry = matches!(&at, CertificateLocus::Entry { .. });
            let verdict = ZoneCertificateVerdict::Rejected(CertificateRejection {
                rule: CertificateRule::BadState,
                at,
            });
            let record = certified::<()>(Ok(verdict), None, &context).expect("retained rejection");
            let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
                record.value.native_value()
            else {
                panic!("the rejection retains its locus");
            };
            assert_eq!(*rule, CertificateRule::BadState);
            if entry {
                assert!(matches!(
                    at.as_locus(),
                    CertificateLocus::Entry { index: 0 }
                ));
            } else {
                assert!(matches!(
                    at.as_locus(),
                    CertificateLocus::ZoneNode { node: 0 }
                ));
            }
        }
        let stop = ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped {
            stop: Box::new(ModelCheckLimit::ZoneMaxSymbolicStates.stop_record(9, None)),
        });
        let record = certified::<()>(Ok(stop), None, &context).expect("retained stop");
        assert!(matches!(
            record.value.incomplete_cause(),
            Some(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::ZoneMaxSymbolicStates.setting())
                    && stop.bound == Some(9)
        ));
    }

    #[test]
    fn source_key_refusals_keep_native_categories_and_original_payloads() {
        use filament_semantic_value::semantic_node::IdentityRefusal;
        use fsl_eval::simulation::model::ModelKeyError;
        use fsl_foundation::diagnostic::Code;

        let cases = [
            (ModelKeyError::SizeOverflow, Code::ResourceExhausted),
            (
                ModelKeyError::Unsupported("retained-type"),
                Code::UnknownRequiredFeature,
            ),
            (
                ModelKeyError::TransitionIdentity(IdentityRefusal::NonCanonical),
                Code::InvalidRuntimeInput,
            ),
            (
                ModelKeyError::TransitionIdentity(IdentityRefusal::InputBytes {
                    bound: 17,
                    required: 29,
                }),
                Code::StageLimitExceeded,
            ),
            (
                ModelKeyError::TransitionIdentity(IdentityRefusal::Allocation { requested: 43 }),
                Code::ResourceExhausted,
            ),
        ];
        let context = eval(0);
        for (original, expected_code) in cases {
            let original_kind = std::mem::discriminant(&original);
            let refusal = certified::<()>(
                Err(ZoneCertificateRefusal::SourceKey(original)),
                None,
                &context,
            )
            .expect_err("source-key refusal retains its original native data");
            let ZoneSettleRefusal::Check(ZoneCheckRefusal::SourceKey { original, code }) = refusal
            else {
                panic!("source-key refusal must keep its typed source: {refusal:?}");
            };
            assert_eq!(code, expected_code);
            assert_eq!(std::mem::discriminant(&original), original_kind);
            match &original {
                ModelKeyError::SizeOverflow => {}
                ModelKeyError::Unsupported(name) => assert_eq!(*name, "retained-type"),
                ModelKeyError::TransitionIdentity(IdentityRefusal::NonCanonical) => {}
                ModelKeyError::TransitionIdentity(IdentityRefusal::InputBytes {
                    bound,
                    required,
                }) => {
                    assert_eq!((*bound, *required), (17, 29));
                }
                ModelKeyError::TransitionIdentity(IdentityRefusal::Allocation { requested }) => {
                    assert_eq!(*requested, 43)
                }
                _ => panic!("fixture must preserve the exact original variant"),
            }
        }
    }

    #[test]
    fn certificate_locus_retention_denial_returns_the_original_rejection() {
        let key = fsl_eval::simulation::StateKey::from_canonical_bytes(b"{\"state\":7}".to_vec());
        let original_bytes = key.as_bytes().as_ptr();
        let context = eval(0);
        let refusal = certified::<()>(
            Ok(ZoneCertificateVerdict::Rejected(CertificateRejection {
                rule: CertificateRule::ShapeMismatch,
                at: CertificateLocus::ModelKey(key),
            })),
            None,
            &context,
        )
        .expect_err("the actual output owner denies retaining this locus");
        let ZoneSettleRefusal::CertificateRetention { rejection, failure } = refusal else {
            panic!("the original rejection accompanies its admission denial: {refusal:?}");
        };
        assert_eq!(rejection.rule, CertificateRule::ShapeMismatch);
        let CertificateLocus::ModelKey(key) = rejection.at else {
            panic!("the original typed model-key locus is preserved");
        };
        assert!(std::ptr::eq(key.as_bytes().as_ptr(), original_bytes));
        assert_eq!(key.as_bytes(), b"{\"state\":7}");
        assert!(matches!(
            failure,
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
                class: filament_exact::StorageClass::Builder,
                bound: 0,
                ..
            })
        ));
    }
}
