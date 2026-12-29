// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-144 (ADR-020 RE-4, RE-5, ADR-018 V-1, V-4 to V-7): the settlement of a
//! refinement's safety half as an FR-331 terminal record, by FR-127's rows.
//!
//! A `Violated` half settles `refuted` only through its replay (FR-145)
//! reproducing it; a replay that settles `inconclusive` settles V-6 with
//! `ReplayParity`, a refusal V-6 with `ReplayRefused` and a fault `failed`.
//! An undecided half settles V-6 with `MappingUndetermined` or
//! `UndecidedSuccessor`, and a fault of the engine or the mapping settles
//! `failed` (FSpec FR-383).
//!
//! A `Holds` half settles `proved` (`Exhaustive`, `Certified`, `closed-scope`)
//! only after the core's own [`check_simulation_certificate`] (FR-149)
//! accepts its certificate. A rejected certificate settles `inconclusive`
//! with `CertificateRejected{rule, at}` (ADR-018 PC-2), a check that a limit
//! or a cancellation stops settles V-7 naming the limit, and a certificate
//! that names another refinement settles `StaleDependency` with both
//! refinement names.
//!
//! [`settle_refinement`] settles the whole item from its two halves. A
//! liveness half that holds settles `proved` `Uncertified`, since the core
//! has no checker for it (ADR-020 CT-4); a `Violated` one settles `refuted`
//! only through the replay of its lasso, as a safety half does. The item's
//! value is the safety half's unless the safety half is `proved`, and then it
//! is the liveness half's: `Unsupported` carries the proved safety half
//! beside it (ADR-020 AX-5).
//!
//! The item's requirement record and its `Refinement` property form are
//! S3's (`CheckedRefinement::property_form`), and its obligation identity is
//! the request writer's (`fsl_route::deadlock::ModelRefinementItem`).

use crate::model_check::settle::record::ModelCheckRecordExt as _;
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::evidence::EvidenceMode;
use fsl_replay_base::proof_result::refinement_values::RetainedRefinementReplayParityExt as _;
use ix_trace_rs::implements;

use crate::model_check::settle::record::{model_record_from_parts, ModelCheckRecord};
use crate::model_check::settle::{
    row_failed, row_inconclusive, row_of_check, row_proof, row_proved, row_refused, row_refuted,
    row_stale_refinement, row_stopped_run, row_stopped_shared_run, row_unsupported, Row,
    EXPLICIT_STATE,
};
use fsl_replay_base::certificate::simulation::vocabulary::{ConcreteFairness, ConcreteTransition};
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_base::model_check::outcome::{ModelCheckOutcome, UndecidedCause};
use fsl_replay_base::proof_result::refinement_values::{
    RefinementTraceSettlement, RetainedRefinementReplayParity,
};
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis, TerminalValue,
};
use fsl_replay_base::refinement::vocabulary::ProtocolSystemsRefusal;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError;
use fsl_replay_certificate_check::certificate::simulation::{
    check_simulation_certificate, SimulationCertificateRequest, SimulationRefusal,
};
use fsl_replay_certificate_check::model_check::refinement_replay::ProtocolAssumptionReplaySettlement;
use fsl_replay_certificate_check::model_check::refinement_replay::{
    replay_protocol_assumption_witness, replay_refinement_trace, RefinementReplayRequest,
};
use fsl_replay_certificate_check::model_check::replay::stop_refusal;
use fsl_replay_certificate_check::refinement::Undetermined;
use fsl_replay_certificate_check::refinement::{
    LivenessHalf, ProtocolAssumptionWitness, RefinementOutcome, SafetyOutcome, SafetyUndecided,
};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_semantics::model::observation::AdmissionFailure;

#[derive(Debug)]
enum RetainedRefinementTraceStorage {
    Inline(RefinementTraceSettlement),
    Shared(fsl_replay_base::proof_result::SharedOutput<RefinementTraceSettlement>),
}

/// The last native refinement replay result retained during settlement.
///
/// Reproduced and stopped results stay inline. An inconclusive result shares
/// one admitted allocation with its terminal `ReplayParity` cause.
#[derive(Debug)]
pub struct RetainedRefinementTraceSettlement {
    storage: RetainedRefinementTraceStorage,
    /// Assumptions of a trace that did not reproduce. A reproduced trace
    /// retains them in the counterexample itself.
    #[cfg(feature = "test-support")]
    pub fairness: Vec<ConcreteFairness>,
    #[cfg(not(feature = "test-support"))]
    pub(crate) fairness: Vec<ConcreteFairness>,
}

impl RetainedRefinementTraceSettlement {
    /// Retain the original replay result. Inconclusive results reserve shared
    /// storage under the caller's bounds before allocation.
    #[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    #[allow(
        clippy::result_large_err,
        reason = "Admission denial must return the original native replay result"
    )]
    pub fn try_retain(
        original: RefinementTraceSettlement,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, (RefinementTraceSettlement, filament_exact::Stop)> {
        if matches!(&original, RefinementTraceSettlement::Inconclusive(_)) {
            let source =
                fsl_replay_base::proof_result::RetainedOutput::admit(original, bounds, storage)?;
            Ok(Self {
                storage: RetainedRefinementTraceStorage::Shared(source),
                fairness: Vec::new(),
            })
        } else {
            Ok(Self {
                storage: RetainedRefinementTraceStorage::Inline(original),
                fairness: Vec::new(),
            })
        }
    }

    /// Borrow the original native settlement without projecting or rebuilding it.
    #[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    pub fn borrowed_settlement(&self) -> &RefinementTraceSettlement {
        match &self.storage {
            RetainedRefinementTraceStorage::Inline(settlement) => settlement,
            RetainedRefinementTraceStorage::Shared(settlement) => settlement.as_ref(),
        }
    }

    /// Share the already-admitted original source with its terminal cause.
    #[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    pub fn replay_parity_handle(&self) -> Option<RetainedRefinementReplayParity> {
        let RetainedRefinementTraceStorage::Shared(source) = &self.storage else {
            return None;
        };
        RetainedRefinementReplayParity::new(std::sync::Arc::clone(source)).ok()
    }

    pub(crate) fn retained_bytes() -> usize {
        fsl_replay_base::proof_result::shared_storage_bytes::<
            fsl_replay_base::proof_result::RetainedOutput<RefinementTraceSettlement>,
        >()
    }
}

/// FR-144's terminal record of one refinement item: the item's own record
/// and the value each half settled.
#[derive(Debug)]
pub struct RefinementRecord {
    /// The item's record, with the counterexample a `refuted` item carries.
    pub record: ModelCheckRecord<ConcreteTransition>,
    /// The safety half's value; `None` when `check_refinement` refused and
    /// no half was decided.
    pub safety: Option<RefinementHalfValue>,
    /// The liveness half's value; `None` when the refinement has none, and
    /// when `check_refinement` refused.
    pub liveness: Option<RefinementHalfValue>,
    /// The internal fault `check_refinement` refused with, which the item
    /// settles `failed` with; `None` for an item that has an outcome.
    pub fault: Option<InternalFault>,
    /// The last native replay callback result, independently of which half's
    /// terminal value the item selected.
    pub replay_settlement: Option<RetainedRefinementTraceSettlement>,
}

/// One settled refinement half, stored once either in the selected item
/// record or in this value when it is the other half.
#[derive(Debug)]
pub enum RefinementHalfValue {
    /// The selected half's value is already owned by [`RefinementRecord::record`].
    InRecord,
    /// The other half's distinct value.
    Value(Box<TerminalValue>),
}

impl RefinementRecord {
    /// The safety half's value, borrowing the selected item record when it owns it.
    pub fn safety(&self) -> Option<&TerminalValue> {
        self.safety.as_ref().map(|value| {
            (match value {
                RefinementHalfValue::InRecord => &self.record.value,
                RefinementHalfValue::Value(value) => value.as_ref(),
            })
            .native_value()
        })
    }

    /// The liveness half's value, borrowing the selected item record when it owns it.
    pub fn liveness(&self) -> Option<&TerminalValue> {
        self.liveness.as_ref().map(|value| {
            (match value {
                RefinementHalfValue::InRecord => &self.record.value,
                RefinementHalfValue::Value(value) => value.as_ref(),
            })
            .native_value()
        })
    }
}

/// FR-144: settle the refusal `check_refinement` returned for an internal
/// fault of its second phase (FR-143): the item is `failed` with that fault
/// and no half value, the safety half and its certificate having been
/// discarded with the outcome.
pub fn settle_refinement_refusal(
    fault: &InternalFault,
    limits: &ModelCheckLimits,
) -> RefinementRecord {
    RefinementRecord {
        record: record_of(row_failed(), limits, None, None),
        safety: None,
        liveness: None,
        fault: Some(fault.clone()),
        replay_settlement: None,
    }
}

/// FR-144: settle `outcome` as one terminal record, each half by its own
/// rows. The safety half's certificate is checked by
/// [`check_simulation_certificate`] over `certified`, and each `Violated`
/// half's counterexample is handed to `replay` (FR-145).
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record. If retaining an inconclusive native replay is refused, returns
/// that original replay settlement with the typed output-owner denial. A
/// configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
#[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
#[implements("FR-1030-AC-13")]
///
/// ```compile_fail,E0308
/// use fsl_foundation::budget::OutputAdmission;
/// use fsl_replay_certificate_check::refinement::RefinementOutcome;
/// use fsl_replay_settle::model_check::refinement_settle::settle_refinement;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(outcome: RefinementOutcome, owner: &mut OutputAdmission) {
///     let _ = settle_refinement(outcome, || unreachable!(), owner);
/// }
/// ```
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_refinement(
    outcome: RefinementOutcome,
    request: &RefinementReplayRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<
    RefinementRecord,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    settle_refinement_with_evidence_mode(outcome, request, EvidenceMode::Checked, output_owner, ctx)
}

/// Settle a refinement that needs its original mapped counterexample
/// projection. Only Checked mode retains custody for later proof transfer.
///
/// # Errors
/// Returns the original checker, mapped finding or retention refusal.
pub fn settle_refinement_with_evidence_mode(
    outcome: RefinementOutcome,
    request: &RefinementReplayRequest<'_, '_>,
    evidence_mode: EvidenceMode,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<
    RefinementRecord,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let limits = &request.limits;
    let certified = &request.subject;
    let transfer_storage = if evidence_mode.is_checked() {
        reserve_transfer_context(certified, ctx)?
    } else {
        None
    };
    let (safety, safety_replay) = settle_refinement_safety_retaining(
        outcome.safety,
        limits,
        evidence_mode.is_checked().then_some(certified),
        output_owner,
        ctx,
        |payload, ctx| replay_refinement_trace(request, payload, ctx),
    )?;
    let (liveness, liveness_replay) = match outcome.liveness {
        None => (None, None),
        Some(LivenessHalf::Unsupported(cause)) => (
            Some(record_of(row_unsupported(cause), limits, None, None)),
            None,
        ),
        Some(LivenessHalf::Checked(checked)) => {
            let (record, source) =
                settle_liveness(checked, limits, output_owner, ctx, |payload, ctx| {
                    replay_refinement_trace(request, payload, ctx)
                })?;
            (Some(record), source)
        }
    };
    let mut settled = refinement_record(safety, liveness, liveness_replay.or(safety_replay));
    retain_transfer_context(&mut settled, certified, transfer_storage);
    Ok(settled)
}

/// Settle a native exact refinement that produced no counterexample.
///
/// # Errors
/// Returns the original row admission refusal. A supplied outcome that
/// needs replay fails closed.
pub fn settle_refinement_without_finding(
    outcome: RefinementOutcome,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<
    RefinementRecord,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let unavailable = |_: &TemporalCounterexample<ConcreteTransition>, _: &mut EvalContext<'_>| {
        Err(ReplayRefusal::Fault(InternalFault::new(
            "refinement", "unchecked-settlement-has-no-finding",
        )))
    };
    let (safety, _) =
        settle_refinement_safety_retaining(outcome.safety, limits, None, output_owner, ctx, unavailable)?;
    let liveness = match outcome.liveness {
        None => None,
        Some(LivenessHalf::Unsupported(cause)) => {
            Some(record_of(row_unsupported(cause), limits, None, None))
        }
        Some(LivenessHalf::Checked(outcome)) => {
            Some(settle_liveness(outcome, limits, output_owner, ctx, unavailable)?.0)
        }
    };
    Ok(refinement_record(safety, liveness, None))
}

/// Settle a native exact safety refutation whose mapped finding has already
/// been projected from the original run. Other outcomes use their own rows.
#[must_use]
pub fn settle_refinement_native_safety_finding(
    outcome: RefinementOutcome,
    limits: &ModelCheckLimits,
) -> Option<RefinementRecord> {
    let RefinementOutcome {
        safety: SafetyOutcome::Violated { counterexample, .. },
        liveness: None,
    } = outcome else {
        return None;
    };
    let record = record_of(row_refuted(SettlementBasis::EngineFinding), limits, None, None)
        .with_finding(Some(counterexample));
    Some(refinement_record(record, None, None))
}

/// FR-144/FR-145: settle a refinement while replaying typed protocol
/// assumption-relation witnesses in its safety half.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record. If retaining an inconclusive native replay is refused, returns
/// that original replay settlement with the typed output-owner denial. A
/// configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
#[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
#[implements("FR-1030-AC-13")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_refinement_with_assumption_replay(
    outcome: RefinementOutcome,
    request: &RefinementReplayRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<
    RefinementRecord,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let limits = &request.limits;
    let certified = &request.subject;
    let transfer_storage = reserve_transfer_context(certified, ctx)?;
    let (safety, safety_replay) = settle_refinement_safety_with_assumption_replay_retaining(
        outcome.safety,
        limits,
        certified,
        output_owner,
        ctx,
        |payload, ctx| replay_refinement_trace(request, payload, ctx),
        |witness, ctx| replay_protocol_assumption_witness(request, witness, ctx),
    )?;
    let (liveness, liveness_replay) = match outcome.liveness {
        None => (None, None),
        Some(LivenessHalf::Unsupported(cause)) => (
            Some(record_of(row_unsupported(cause), limits, None, None)),
            None,
        ),
        Some(LivenessHalf::Checked(checked)) => {
            let (record, source) =
                settle_liveness(checked, limits, output_owner, ctx, |payload, ctx| {
                    replay_refinement_trace(request, payload, ctx)
                })?;
            (Some(record), source)
        }
    };
    let mut settled = refinement_record(safety, liveness, liveness_replay.or(safety_replay));
    retain_transfer_context(&mut settled, certified, transfer_storage);
    Ok(settled)
}

#[implements("FR-1030-AC-13")]
fn reserve_transfer_context(
    request: &SimulationCertificateRequest<'_>,
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<
    Option<filament_exact::StorageLease>,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    let SubjectPackage::Source { package, .. } = request.concrete.package else {
        return Ok(None);
    };
    if !request.concrete.proof_bounds.is_empty() {
        return Ok(None);
    }
    let graph = package.checker_record();
    if let Some((_, facts)) = graph
        .refinements_with_facts()
        .find(|(refinement, _)| refinement.name() == request.refinement)
    {
        if let Some(claim) = facts.requirement_occurrence() {
            let abstract_initial = match &request.abstract_initial {
                fsl_replay_base::refinement::vocabulary::AbstractInitial::Snapshots(initial) => {
                    Some(initial.as_slice())
                }
                fsl_replay_base::refinement::vocabulary::AbstractInitial::Mapped => None,
            };
            return crate::settling::reserve_transfer_context(package.checked().package_name(), claim, &request.concrete.binding, abstract_initial, ctx.builder())
                .map(Some)
                .map_err(|failure| fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError::RunEndAdmission { failure });
        }
    }
    Ok(None)
}

#[implements("FR-1030-AC-13")]
fn retain_transfer_context(
    record: &mut RefinementRecord,
    request: &SimulationCertificateRequest<'_>,
    storage: Option<filament_exact::StorageLease>,
) {
    let Some(storage) = storage else { return };
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    let SubjectPackage::Source { package, .. } = request.concrete.package else {
        return;
    };
    if !request.concrete.proof_bounds.is_empty() {
        return;
    }
    let graph = package.checker_record();
    let Some((_, facts)) = graph
        .refinements_with_facts()
        .find(|(refinement, _)| refinement.name() == request.refinement)
    else {
        return;
    };
    let Some(claim) = facts.requirement_occurrence() else {
        return;
    };
    let abstract_initial = match &request.abstract_initial {
        fsl_replay_base::refinement::vocabulary::AbstractInitial::Snapshots(initial) => {
            Some(initial.as_slice())
        }
        fsl_replay_base::refinement::vocabulary::AbstractInitial::Mapped => None,
    };
    record.record.transfer_context = Some(crate::settling::transfer_context(
        fsl_replay_base::proof_result::transfer_context::TransferOwner::Source(
            package.shared_graph(),
        ),
        crate::settling::TransferSubject {
            claim,
            binding: &request.concrete.binding,
            abstract_initial,
            stutter_closure: false,
        },
        &record.record.value,
        filament_checked::model::capability::Capability::TemporalSatisfaction,
        None,
        None,
        storage,
    ));
}

#[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
fn refinement_record(
    safety: ModelCheckRecord<ConcreteTransition>,
    liveness: Option<ModelCheckRecord<ConcreteTransition>>,
    replay_settlement: Option<RetainedRefinementTraceSettlement>,
) -> RefinementRecord {
    match liveness {
        Some(liveness) if safety.value.proof_view().is_some() => RefinementRecord {
            safety: Some(RefinementHalfValue::Value(Box::new(safety.into_value()))),
            liveness: Some(RefinementHalfValue::InRecord),
            fault: None,
            replay_settlement,
            record: liveness,
        },
        Some(liveness) => RefinementRecord {
            safety: Some(RefinementHalfValue::InRecord),
            liveness: Some(RefinementHalfValue::Value(Box::new(liveness.into_value()))),
            fault: None,
            replay_settlement,
            record: safety,
        },
        None => RefinementRecord {
            safety: Some(RefinementHalfValue::InRecord),
            liveness: None,
            fault: None,
            replay_settlement,
            record: safety,
        },
    }
}

/// The liveness half's record: `proved` `Uncertified` when it holds, `refuted`
/// when its lasso replays, and the same rows as the safety half's otherwise.
#[implements("FR-127-AC-20")]
#[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
#[implements("FR-169-AC-8")]
#[implements("FR-144-AC-12")]
fn settle_liveness(
    outcome: ModelCheckOutcome<ConcreteTransition>,
    limits: &ModelCheckLimits,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    replay: impl FnOnce(
        &TemporalCounterexample<ConcreteTransition>,
        &mut EvalContext<'_>,
    ) -> Result<RefinementTraceSettlement, ReplayRefusal>,
) -> Result<
    (
        ModelCheckRecord<ConcreteTransition>,
        Option<RetainedRefinementTraceSettlement>,
    ),
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let outcome = match outcome {
        ModelCheckOutcome::Stopped { stop, .. } => {
            return Ok((
                record_of(
                    row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop)),
                    limits,
                    None,
                    None,
                ),
                None,
            ));
        }
        ModelCheckOutcome::StoppedShared { stop, .. } => {
            return Ok((
                record_of(
                    row_stopped_run(
                        IncompleteCause::ResourceExhausted,
                        Some(stop.as_ref().as_ref().clone()),
                    ),
                    limits,
                    None,
                    None,
                ),
                None,
            ));
        }
        ModelCheckOutcome::Incomplete { cause, stats } => {
            match super::settle::share_incomplete_cause(cause, ctx) {
                Ok(cause) => ModelCheckOutcome::Incomplete { cause, stats },
                Err((_, stop)) => return Err(super::settle::settlement_stop(ctx, stop)),
            }
        }
        outcome => outcome,
    };
    let mut counterexample_reproduced = false;
    let mut replay_settlement = None;
    let row = match &outcome {
        // No core checker covers the liveness half (ADR-020 CT-4).
        ModelCheckOutcome::HoldsReduced { .. } => row_proof(
            ProofBasis::Exhaustive,
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        ),
        ModelCheckOutcome::Violated {
            counterexample: payload,
            ..
        } => match replay(payload, ctx) {
            Ok(original) => {
                let retained = RetainedRefinementTraceSettlement::try_retain(
                    original,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|(original, failure)| {
                    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError::ReplayRetention {
                        original: Box::new(original),
                        failure,
                    }
                })?;
                let row = match retained.borrowed_settlement() {
                    RefinementTraceSettlement::Reproduced { .. } => {
                        counterexample_reproduced = true;
                        row_refuted(SettlementBasis::DecisiveCounterexample)
                    }
                    RefinementTraceSettlement::Inconclusive(_) => {
                        row_inconclusive(InconclusiveCause::RetainedRefinementReplayParity(
                            retained
                                .replay_parity_handle()
                                .expect("an inconclusive replay has an admitted parity handle"),
                        ))
                    }
                    RefinementTraceSettlement::Stopped(reached) => {
                        row_stopped_run(IncompleteCause::ResourceExhausted, Some(reached.clone()))
                    }
                };
                replay_settlement = Some(retained);
                row
            }
            Err(refusal) => refinement_replay_refusal_row(refusal, ctx)?,
        },
        ModelCheckOutcome::Undecided { cause, .. } => row_inconclusive(match cause {
            UndecidedCause::UndecidedSuccessor => InconclusiveCause::UndecidedSuccessor,
            UndecidedCause::NoInitialState => InconclusiveCause::NoInitialState,
            UndecidedCause::NoInstance => InconclusiveCause::NoInstance,
            UndecidedCause::MatchUndetermined => InconclusiveCause::MatchUndetermined,
            UndecidedCause::VacuousMatch => InconclusiveCause::VacuousMatch,
            UndecidedCause::NoAdmittedBehaviour => InconclusiveCause::NoAdmittedBehaviour,
            UndecidedCause::InstanceBoundReached { bound, states } => {
                InconclusiveCause::InstanceBoundReached {
                    bound: *bound,
                    states: *states,
                }
            }
        }),
        ModelCheckOutcome::Incomplete { cause, .. } => super::settle::copied_incomplete_row(cause),
        ModelCheckOutcome::RefutedIgnoringConstraints { .. } => {
            row_inconclusive(InconclusiveCause::RefutedIgnoringConstraints)
        }
        ModelCheckOutcome::Stopped { .. } | ModelCheckOutcome::StoppedShared { .. } => {
            unreachable!("stopped outcomes are moved above")
        }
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
        // The second phase of a refinement returns no other outcome.
        ModelCheckOutcome::Holds { .. }
        | ModelCheckOutcome::HoldsUnchecked { .. }
        | ModelCheckOutcome::FiniteInduction
        | ModelCheckOutcome::ViolatedUnchecked { .. }
        | ModelCheckOutcome::Reduction { .. }
        | ModelCheckOutcome::Memory { .. }
        | ModelCheckOutcome::RecoveryView { .. }
        | ModelCheckOutcome::BoundReached { .. } => row_failed(),
    };
    let counterexample = match outcome {
        ModelCheckOutcome::Violated { counterexample, .. } if counterexample_reproduced => {
            Some(counterexample)
        }
        ModelCheckOutcome::Violated { counterexample, .. } => {
            if let Some(replay) = &mut replay_settlement {
                replay.fairness = counterexample.fairness;
            }
            None
        }
        _ => None,
    };
    Ok((
        record_of(row, limits, None, counterexample),
        replay_settlement,
    ))
}

/// The record of `row` for a run under `limits`.
#[implements("FSpec-FR-331-AC-81")]
fn record_of(
    row: Row,
    limits: &ModelCheckLimits,
    depth: Option<u64>,
    counterexample: Option<Box<TemporalCounterexample<ConcreteTransition>>>,
) -> ModelCheckRecord<ConcreteTransition> {
    model_record_from_parts(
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
        counterexample,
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

fn refinement_replay_refusal_row(
    refusal: ReplayRefusal,
    ctx: &EvalContext<'_>,
) -> Result<Row, ModelCheckSettlementError> {
    let refusal = match refusal {
        ReplayRefusal::Admission(AdmissionFailure::Stopped(stop)) => {
            return Ok(super::settle::stop_row(ctx, stop))
        }
        ReplayRefusal::Admission(AdmissionFailure::Recorded(record)) => {
            ReplayRefusal::Stopped(Box::new(record))
        }
        ReplayRefusal::RefinementSubject(original) => {
            let ProtocolSystemsRefusal::Package(failure) = *original else {
                return row_refused(ReplayRefusal::RefinementSubject(original));
            };
            match (*failure).into_stop() {
                Ok(stop) => ReplayRefusal::Stopped(Box::new(stop)),
                Err(failure) => ReplayRefusal::RefinementSubject(Box::new(
                    ProtocolSystemsRefusal::Package(Box::new(failure)),
                )),
            }
        }
        other => other,
    };
    row_refused(refusal)
}

/// FR-144: settle `outcome`, a safety run under `limits`, as one terminal
/// record. A `Holds` outcome's certificate is checked by
/// [`check_simulation_certificate`] over `certified`, under `limits` and
/// `cancel`. A `Violated` outcome's counterexample is handed to `replay`
/// (FR-145) and settles by its result.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record. If retaining an inconclusive native replay is refused, returns
/// that original replay settlement with the typed output-owner denial. A
/// configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_refinement_safety(
    outcome: SafetyOutcome,
    request: &RefinementReplayRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<
    ModelCheckRecord<ConcreteTransition>,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let (record, _) = settle_refinement_safety_retaining(
        outcome,
        &request.limits,
        Some(&request.subject),
        output_owner,
        ctx,
        |payload, ctx| replay_refinement_trace(request, payload, ctx),
    )?;
    Ok(record)
}

#[implements("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
#[implements("FR-144-AC-12")]
fn settle_refinement_safety_retaining(
    outcome: SafetyOutcome,
    limits: &ModelCheckLimits,
    certified: Option<&SimulationCertificateRequest<'_>>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    replay: impl FnOnce(
        &TemporalCounterexample<ConcreteTransition>,
        &mut EvalContext<'_>,
    ) -> Result<RefinementTraceSettlement, ReplayRefusal>,
) -> Result<
    (
        ModelCheckRecord<ConcreteTransition>,
        Option<RetainedRefinementTraceSettlement>,
    ),
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let outcome = match outcome {
        SafetyOutcome::Stopped { stop, .. } => {
            return Ok((
                record_of(
                    row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop)),
                    limits,
                    None,
                    None,
                ),
                None,
            ));
        }
        outcome => outcome,
    };
    let mut counterexample_reproduced = false;
    let mut replay_settlement = None;
    let mut depth = None;
    let row = match &outcome {
        SafetyOutcome::FingerprintComplete {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
            ..
        } => row_inconclusive(InconclusiveCause::FingerprintCollisionBound {
            fingerprint_bits: *fingerprint_bits,
            fingerprint_seed: *fingerprint_seed,
            fingerprint_key_inputs: *fingerprint_key_inputs,
        }),
        SafetyOutcome::HoldsUncertified { .. } => row_proof(
            ProofBasis::Exhaustive,
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        ),
        SafetyOutcome::Holds { certificate, .. } => {
            let Some(certified) = certified else {
                return Ok((record_of(row_failed(), limits, None, None), None));
            };
            match check_simulation_certificate(certified, certificate, limits, ctx) {
                Err(SimulationRefusal::Undeclared {
                    certificate,
                    declared,
                }) => row_stale_refinement(certificate, declared),
                Err(SimulationRefusal::Subject(refusal)) => row_of_check(
                    Err(refusal),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    ctx,
                )?,
                Ok(check) => row_of_check(
                    Ok(check),
                    || {
                        Ok(row_proved(
                            ProofBasis::Exhaustive,
                            SettlementBasis::ClosedScope,
                        ))
                    },
                    ctx,
                )?,
            }
        }
        SafetyOutcome::Violated {
            counterexample: payload,
            ..
        } => match replay(payload, ctx) {
            Ok(original) => {
                let retained = RetainedRefinementTraceSettlement::try_retain(
                    original,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .map_err(|(original, failure)| {
                    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError::ReplayRetention {
                        original: Box::new(original),
                        failure,
                    }
                })?;
                let row = match retained.borrowed_settlement() {
                    RefinementTraceSettlement::Reproduced { .. } => {
                        counterexample_reproduced = true;
                        row_refuted(SettlementBasis::DecisiveCounterexample)
                    }
                    RefinementTraceSettlement::Inconclusive(_) => {
                        row_inconclusive(InconclusiveCause::RetainedRefinementReplayParity(
                            retained
                                .replay_parity_handle()
                                .expect("an inconclusive replay has an admitted parity handle"),
                        ))
                    }
                    RefinementTraceSettlement::Stopped(reached) => {
                        row_stopped_run(IncompleteCause::ResourceExhausted, Some(reached.clone()))
                    }
                };
                replay_settlement = Some(retained);
                row
            }
            Err(refusal) => refinement_replay_refusal_row(refusal, ctx)?,
        },
        SafetyOutcome::BoundReached { depth: reached, .. } => {
            depth = Some(*reached);
            row_inconclusive(InconclusiveCause::BoundReached { depth: *reached })
        }
        SafetyOutcome::Undecided { cause, .. } => row_inconclusive(safety_undecided_cause(cause)),
        SafetyOutcome::Stopped { .. } => unreachable!("stopped outcomes are moved above"),
        SafetyOutcome::Fault { .. } => row_failed(),
    };
    let counterexample = match outcome {
        SafetyOutcome::Violated { counterexample, .. } if counterexample_reproduced => {
            Some(counterexample)
        }
        SafetyOutcome::Violated { counterexample, .. } => {
            if let Some(replay) = &mut replay_settlement {
                replay.fairness = counterexample.fairness;
            }
            None
        }
        _ => None,
    };
    Ok((
        record_of(row, limits, depth, counterexample),
        replay_settlement,
    ))
}

/// FR-144/FR-145: settle a protocol refinement's safety half, replaying
/// typed assumption-relation witnesses before retaining their inconclusive
/// cause. A witness that does not replay settles by `ReplayParity`; a
/// replay limit remains V-7.
/// # Errors
///
/// Returns the original physical native construction failure or the original
/// typed rejection and output-owner denial before publishing a terminal
/// record; a configured limit keeps its existing settlement rule.
#[implements("FR-259-AC-7")]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_refinement_safety_with_assumption_replay(
    outcome: SafetyOutcome,
    request: &RefinementReplayRequest<'_, '_>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<
    ModelCheckRecord<ConcreteTransition>,
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let (record, _) = settle_refinement_safety_with_assumption_replay_retaining(
        outcome,
        &request.limits,
        &request.subject,
        output_owner,
        ctx,
        |payload, ctx| replay_refinement_trace(request, payload, ctx),
        |witness, ctx| replay_protocol_assumption_witness(request, witness, ctx),
    )?;
    Ok(record)
}

fn settle_refinement_safety_with_assumption_replay_retaining(
    outcome: SafetyOutcome,
    limits: &ModelCheckLimits,
    certified: &SimulationCertificateRequest<'_>,
    output_owner: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    replay: impl FnOnce(
        &TemporalCounterexample<ConcreteTransition>,
        &mut EvalContext<'_>,
    ) -> Result<RefinementTraceSettlement, ReplayRefusal>,
    replay_assumption: impl FnOnce(
        &ProtocolAssumptionWitness,
        &mut EvalContext<'_>,
    ) -> Result<ProtocolAssumptionReplaySettlement, ReplayRefusal>,
) -> Result<
    (
        ModelCheckRecord<ConcreteTransition>,
        Option<RetainedRefinementTraceSettlement>,
    ),
    fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError,
> {
    let witness = match outcome {
        SafetyOutcome::Undecided {
            cause: SafetyUndecided::ProtocolAssumptionNotEstablished(witness),
            ..
        } => witness,
        other => {
            return settle_refinement_safety_retaining(
                other,
                limits,
                Some(certified),
                output_owner,
                ctx,
                replay,
            );
        }
    };
    let row = match replay_assumption(&witness, ctx) {
        Ok(ProtocolAssumptionReplaySettlement::Reproduced) => row_inconclusive(
            InconclusiveCause::ProtocolAssumptionNotEstablished(*witness),
        ),
        Ok(ProtocolAssumptionReplaySettlement::Inconclusive(cause)) => {
            row_inconclusive(InconclusiveCause::ReplayParity(cause))
        }
        Ok(ProtocolAssumptionReplaySettlement::Stopped(reached)) => {
            row_stopped_run(IncompleteCause::ResourceExhausted, Some(reached))
        }
        Err(refusal) => refinement_replay_refusal_row(refusal, ctx)?,
    };
    Ok((record_of(row, limits, None, None), None))
}

#[cfg(test)]
mod retained_source_tests {
    use filament_exact::{StorageBudget, StorageClass};
    use fsl_replay_base::test_support::fixture_bounds;
    use ix_trace_rs::trace;

    use super::*;

    fn disagreement(
        replayed: filament_semantic_value::catalog::Category,
    ) -> RefinementTraceSettlement {
        RefinementTraceSettlement::Inconclusive(
            fsl_replay_base::result::DisagreementCause::Verdicts {
                proved: fsl_replay_base::result::ReplayResultVerdict::from_category(
                    filament_semantic_value::catalog::Category::Violation,
                ),
                replayed: fsl_replay_base::result::ReplayResultVerdict::from_category(replayed),
            },
        )
    }

    fn retained_cause(value: &TerminalValue) -> &fsl_replay_base::result::DisagreementCause {
        let TerminalValue::Inconclusive(InconclusiveCause::RetainedRefinementReplayParity(handle)) =
            value
        else {
            panic!("the original replay cause remains in the selected or nonselected half")
        };
        handle.cause()
    }

    #[test]
    #[trace("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    fn refinement_record_keeps_both_half_causes_and_last_callback_source() {
        let bounds = fixture_bounds();
        let output_owner = StorageBudget::new(StorageClass::Retained, 1_048_576);
        let safety_source = RetainedRefinementTraceSettlement::try_retain(
            disagreement(filament_semantic_value::catalog::Category::Success),
            bounds,
            &output_owner,
        )
        .expect("the owner admits the safety source");
        let liveness_source = RetainedRefinementTraceSettlement::try_retain(
            disagreement(filament_semantic_value::catalog::Category::Inconclusive),
            bounds,
            &output_owner,
        )
        .expect("the same owner admits the liveness source");
        let safety_original = match safety_source.borrowed_settlement() {
            RefinementTraceSettlement::Inconclusive(cause) => cause as *const _,
            _ => unreachable!(),
        };
        let liveness_original = match liveness_source.borrowed_settlement() {
            RefinementTraceSettlement::Inconclusive(cause) => cause as *const _,
            _ => unreachable!(),
        };
        let safety = record_of(
            row_inconclusive(InconclusiveCause::RetainedRefinementReplayParity(
                safety_source.replay_parity_handle().unwrap(),
            )),
            &ModelCheckLimits::default(),
            None,
            None,
        );
        let liveness = record_of(
            row_inconclusive(InconclusiveCause::RetainedRefinementReplayParity(
                liveness_source.replay_parity_handle().unwrap(),
            )),
            &ModelCheckLimits::default(),
            None,
            None,
        );

        let record = refinement_record(safety, Some(liveness), Some(liveness_source));
        assert!(std::ptr::eq(
            safety_original,
            retained_cause(&record.record.value) as *const _
        ));
        assert!(std::ptr::eq(
            safety_original,
            retained_cause(record.safety().unwrap()) as *const _
        ));
        assert!(std::ptr::eq(
            liveness_original,
            retained_cause(record.liveness().unwrap()) as *const _
        ));
        assert!(std::ptr::eq(
            liveness_original,
            match record
                .replay_settlement
                .as_ref()
                .unwrap()
                .borrowed_settlement()
            {
                RefinementTraceSettlement::Inconclusive(cause) => cause as *const _,
                _ => unreachable!(),
            }
        ));
    }
}

#[cfg(test)]
mod retained_replay_tests {
    use super::RetainedRefinementTraceSettlement;
    use filament_exact::{Needed, PhysicalStop, Stop, StorageBudget, StorageClass};
    use filament_semantic_value::catalog::Category;
    use fsl_foundation::stop_record::StopRecord;
    use fsl_replay_base::proof_result::refinement_values::RefinementTraceSettlement;
    use fsl_replay_base::result::terminal_data::ModelCheckLimit;
    use fsl_replay_base::result::{DisagreementCause, ReplayResultVerdict};
    use fsl_replay_base::test_support::fixture_bounds;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-145-AC-15", "FSpec-FR-331-AC-87")]
    fn retained_refinement_replay_shares_only_admitted_original_inconclusive_source() {
        let original = RefinementTraceSettlement::Inconclusive(DisagreementCause::Verdicts {
            proved: ReplayResultVerdict::from_category(Category::Violation),
            replayed: ReplayResultVerdict::from_category(Category::Success),
        });
        let requested = u64::try_from(RetainedRefinementTraceSettlement::retained_bytes()).unwrap();
        let bounds = fixture_bounds();
        let owner = StorageBudget::new(StorageClass::Retained, requested);

        let retained = RetainedRefinementTraceSettlement::try_retain(original, bounds, &owner)
            .expect("the request owner admits the one shared native settlement");
        assert_eq!(owner.live(), requested);
        let RefinementTraceSettlement::Inconclusive(cause) = retained.borrowed_settlement() else {
            panic!("the source remains its original inconclusive settlement")
        };
        let fsl_replay_base::result::DisagreementCause::Verdicts { proved, replayed } = cause
        else {
            panic!("retention preserves the original typed verdict disagreement")
        };
        assert_eq!(
            proved.category(),
            filament_semantic_value::catalog::Category::Violation
        );
        assert_eq!(
            replayed.category(),
            filament_semantic_value::catalog::Category::Success
        );
        let parity = retained
            .replay_parity_handle()
            .expect("the admitted inconclusive source yields its checked handle");
        assert!(std::ptr::eq(cause, parity.cause()));

        let denied_original =
            RefinementTraceSettlement::Inconclusive(DisagreementCause::Verdicts {
                proved: ReplayResultVerdict::from_category(Category::Violation),
                replayed: ReplayResultVerdict::from_category(Category::Success),
            });
        let (returned, failure) =
            RetainedRefinementTraceSettlement::try_retain(denied_original, bounds, &owner)
                .expect_err("the owner has no room for a second source");
        let RefinementTraceSettlement::Inconclusive(returned_cause) = returned else {
            panic!("denial preserves the original settlement variant")
        };
        let fsl_replay_base::result::DisagreementCause::Verdicts { proved, replayed } =
            returned_cause
        else {
            panic!("denial preserves the original typed verdict disagreement")
        };
        assert_eq!(
            proved.category(),
            filament_semantic_value::catalog::Category::Violation
        );
        assert_eq!(
            replayed.category(),
            filament_semantic_value::catalog::Category::Success
        );
        assert_eq!(
            failure,
            Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Retained,
                bound: requested,
                requested: Needed::Exact(2 * requested),
            })
        );
        assert_eq!(owner.live(), requested);
        drop(retained);
        assert_eq!(owner.live(), requested);
        drop(parity);
        assert_eq!(owner.live(), 0);

        let inline_owner = StorageBudget::new(StorageClass::Retained, 0);
        let reproduced = RetainedRefinementTraceSettlement::try_retain(
            RefinementTraceSettlement::Reproduced {
                failure: fsl_replay_certificate_check::refinement::RefinementFailure::InitialNotAbstract {
                    initial: 0,
                },
                mapped: Vec::new(),
            },
            bounds,
            &inline_owner,
        )
        .expect("a reproduced result stays inline with no retained storage");
        assert!(matches!(
            reproduced.borrowed_settlement(),
            RefinementTraceSettlement::Reproduced { .. }
        ));
        assert!(reproduced.replay_parity_handle().is_none());

        let inline = RetainedRefinementTraceSettlement::try_retain(
            RefinementTraceSettlement::Stopped(ModelCheckLimit::MaxStates.stop_record(1, None)),
            bounds,
            &inline_owner,
        )
        .expect("a stopped result stays inline with no retained storage");
        assert!(matches!(
            inline.borrowed_settlement(),
            RefinementTraceSettlement::Stopped(_)
        ));
        assert!(inline.replay_parity_handle().is_none());
        assert_eq!(inline_owner.live(), 0);
    }
}

/// The cause the item settles `inconclusive` with.
pub(crate) fn undetermined_cause(undetermined: &Undetermined) -> InconclusiveCause {
    match undetermined {
        Undetermined::Mapping(_) => InconclusiveCause::MappingUndetermined,
        Undetermined::UndecidedSuccessor => InconclusiveCause::UndecidedSuccessor,
        Undetermined::ProtocolAssumptionNotEstablished(witness) => {
            InconclusiveCause::ProtocolAssumptionNotEstablished((**witness).clone())
        }
    }
}

/// The cause the item settles `inconclusive` with.
fn safety_undecided_cause(undecided: &SafetyUndecided) -> InconclusiveCause {
    match undecided {
        SafetyUndecided::NoInitialState => InconclusiveCause::NoInitialState,
        SafetyUndecided::Undetermined(undetermined) => undetermined_cause(undetermined),
        SafetyUndecided::ProtocolAssumptionNotEstablished(witness) => {
            InconclusiveCause::ProtocolAssumptionNotEstablished((**witness).clone())
        }
    }
}
