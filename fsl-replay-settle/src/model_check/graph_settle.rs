// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-169 (ADR-022 GV-1 to GV-7, GC-1 to GC-4): the one settlement map from
//! a state-graph item instance's FR-168 outcome to its terminal record.
//!
//! Evidence settles only through its independent replay (FR-170) against
//! the checked request and raw evidence data. A `Witnessed`
//! or `Holds` outcome settles `proved` only after the core's own
//! [`check_state_graph`], which the map runs itself against the request's
//! own package, accepts its certificate: a rejected certificate settles
//! `Inconclusive(CertificateRejected{rule, at})` and a stopped check
//! settles `Incomplete`, whatever the replay would give, and a `Witnessed`
//! outcome is replayed only after its certificate is accepted. Every row is
//! built by FR-127's own row builders, so the two maps settle each shared
//! row alike.

use fsl_eval::context::EvalContext;
use fsl_foundation::budget::OutputAdmission;
use fsl_replay_base::model_check::state_graph::StateGraphInstanceOutcomeExt as _;
use ix_trace_rs::implements;

use crate::model_check::settle::{
    row_failed, row_incomplete, row_inconclusive, row_of_check, row_proof, row_proved, row_refused,
    row_refuted, row_stopped_run, row_stopped_shared_run, settlement_stop, stop_row,
};
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::limits::model_check_limits::ModelCheckLimits;
use fsl_replay_base::model_check::identity::{ClauseRootRefusal, StateGraphIdentity};
use fsl_replay_base::model_check::settle::vocabulary::Row;
use fsl_replay_base::model_check::state_graph::{
    GraphEvidence, GraphUndefined, GraphWitness, OpenCause, RunEnd, StateGraphInstanceOutcome,
    StateGraphOutcome, WitnessPath, WitnessSource,
};
use fsl_replay_base::model_check::state_graph_certificate::StateGraphCertificate;
use fsl_replay_base::outcome::front_end_refusal::CompileRefusal;
#[cfg(test)]
use fsl_replay_base::proof_result::verdict_label::{Execution, ResultLabel, Truth};
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_base::proof_result::{
    Certification, InconclusiveCause, ProofBasis, SettlementBasis,
};
use fsl_replay_base::result::replay_values::{GraphReplayResult, GraphReplaySettlement};
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use fsl_replay_certificate_check::certificate::closure::TemporalCertificateCheck;
use fsl_replay_certificate_check::certificate::settlement::ModelCheckSettlementError;
use fsl_replay_certificate_check::certificate::state_graph::{
    check_state_graph, StateGraphCertificateRequest,
};
use fsl_replay_engine::execute::ReplayRefusal;
use fsl_semantics::model::observation::AdmissionFailure;

use fsl_replay_base::model_check::graph_settle::vocabulary;
pub use vocabulary::{StateGraphMethod, StateGraphSettlementContext};

pub use super::graph_record::StateGraphRecord;

pub use fsl_replay_engine::graph_settlement_replay::GraphReplayData;

/// A checked timed state-graph certificate, the custody a timed completion
/// returns.
pub type CheckedGraph<'a> =
    fsl_replay_certificate_check::certificate::zone_certificate::CheckedStateGraphCertificate<'a>;

/// The same timed completion returned with the replay or retention refusal
/// that stopped its settlement.
pub type TimedGraphRefusal<'a> = Box<(CheckedGraph<'a>, ReplayRefusal)>;

/// Project a completed timed graph's native findings without replay.
/// Returns `None` when the witness sequence does not match the initial states.
#[must_use]
#[implements("FR-169-AC-8")]
pub fn settle_timed_graph_unchecked(
    method: &StateGraphMethod,
    witness_samples: u64,
    initial: usize,
    finding: Option<&GraphEvidence>,
) -> Option<StateGraphRecord> {
    let mut undefined = None;
    let row = match finding {
        None => row_proof(
            ProofBasis::Exhaustive,
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        ),
        Some(GraphEvidence::Witness { paths, .. }) => {
            if paths.len() != initial
                || paths.iter().enumerate().any(|(index, (path, _))| {
                    !matches!(path, WitnessPath::Path(path)
                        if usize::try_from(path.initial).is_ok_and(|at| at == index))
                })
            {
                return None;
            }
            row_proof(
                ProofBasis::Witness {
                    sources: paths.iter().map(|(_, source)| source.clone()).collect(),
                },
                Certification::Uncertified,
                SettlementBasis::DecisiveWitness,
            )
        }
        Some(GraphEvidence::Trap { .. } | GraphEvidence::PathPair { .. }) => {
            row_refuted(SettlementBasis::EngineFinding)
        }
        Some(GraphEvidence::Undefined {
            undefined: found, ..
        }) => {
            undefined = Some(found.clone());
            row_refuted(SettlementBasis::EngineFinding)
        }
    };
    let mut record = record_of(row, 0, method, None, undefined);
    record.witness_samples = witness_samples;
    Some(record)
}

/// Retain the original timed check's holding result, replaying its concrete
/// witnesses under that same checked request. The closed completion, rather
/// than a supplied verdict or proof basis, owns the native decision.
/// A replay that reaches a limit returns an incomplete record with that limit.
///
/// # Errors
/// Return the same completion with the original replay or retention refusal.
#[implements("FR-289-AC-3", "FR-1051-AC-43")]
pub fn settle_timed_graph_completion<'a>(
    completion: CheckedGraph<'a>,
    method: &StateGraphMethod,
    witness_samples: u64,
    reading: &fsl_replay_base::certificate::subject::vocabulary::TimedReplay,
    replay: Option<Result<GraphReplayData<'a>, ReplayRefusal>>,
    ctx: &mut EvalContext<'_>,
    output: &mut OutputAdmission,
) -> Result<(Option<StateGraphRecord>, CheckedGraph<'a>), TimedGraphRefusal<'a>> {
    use fsl_replay_certificate_check::certificate::zone_certificate::{
        CertifiedItem, StateGraphCertificateDecision, ZoneCertificateVerdict,
    };
    if !matches!(completion.verdict(), ZoneCertificateVerdict::Accepted)
        || completion.decision() != Some(StateGraphCertificateDecision::Holds)
    {
        return Ok((None, completion));
    }
    let replay = match replay {
        Some(Err(refusal)) => return Err(Box::new((completion, refusal))),
        original => original,
    };
    let result = (|| {
        let request = completion.request();
        let (claim, over) = match &request.item {
            CertifiedItem::StateGraph { claim, over } => (*claim, *over),
            _ => {
                return Err(ReplayRefusal::ModelGraphMismatch {
                    member: "claim_kind",
                })
            }
        };
        if request.model != reading.model
            || request.max_clocks != reading.max_clocks
            || reading.digital
        {
            return Err(ReplayRefusal::ModelGraphMismatch {
                member: "timed_subject",
            });
        }
        let occurrence = claim
            .occurrence()
            .ok_or(ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity",
            })?;
        let replay_reproduced = replay.is_some();
        match replay {
            Some(data) => {
                let mut data = data?;
                if data.expected_over.is_some() && data.expected_over != Some(over) {
                    return Err(ReplayRefusal::ModelGraphMismatch {
                        member: "native_instance_evidence",
                    });
                }
                data.expected_over = Some(over);
                let replayed = data.check(
                    fsl_replay_engine::graph_settlement_replay::GraphReplaySelection {
                        selected: &request.subject,
                        instance: None,
                        claim: occurrence,
                        reading: Some(reading),
                    },
                    method.limits,
                    ctx,
                    output,
                )?;
                match replayed.settlement {
                    GraphReplaySettlement::Reproduced => {}
                    GraphReplaySettlement::Inconclusive(_) => return Ok(None),
                    GraphReplaySettlement::Stopped(reached) => {
                        return Ok(Some(stopped_timed_replay(method, witness_samples, reached)));
                    }
                }
            }
            None if matches!(
                claim.form().view(),
                filament_checked::model::state_graph::StateGraphFormView::Possible { .. }
            ) =>
            {
                return Err(ReplayRefusal::ModelGraphMismatch {
                    member: "native_instance_evidence",
                });
            }
            None => {}
        }
        let mut record = record_of(
            row_proof(
                ProofBasis::ZoneCertified,
                Certification::Certified,
                SettlementBasis::ClosedScope,
            ),
            0,
            method,
            None,
            None,
        );
        record.witness_samples = witness_samples;
        record.independently_checked = true;
        record.replay_reproduced = replay_reproduced;
        retain_graph_context(&mut record, &request.subject, claim, ctx)?;
        Ok(Some(record))
    })();
    match result {
        Ok(record) => Ok((record, completion)),
        Err(refusal) => Err(Box::new((completion, refusal))),
    }
}

/// Rebuild only the source identity lookup's input from its checked owner.
/// The certificate and evidence checkers build their own semantic systems.
fn identity_simulation<'a>(
    subject: &fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'a>,
) -> fsl_eval::simulation::model::ModelSimulationRequest<'a> {
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    let mut input = match subject.package {
        SubjectPackage::Source { package, read } => {
            let mut input = fsl_eval::simulation::model::ModelCheckInput::source(package);
            input.source_read = read;
            input
        }
        SubjectPackage::Package(owner) => owner.input(),
    };
    if let Some((ledger, identity)) = &subject.reference_budget {
        input = input.with_reference_budget(std::sync::Arc::clone(ledger), *identity);
    }
    fsl_eval::simulation::model::ModelSimulationRequest {
        input,
        packages: subject.binding.packages,
        snapshots: subject.binding.snapshots,
        initial: subject.binding.initial.clone(),
        universes: subject.binding.universes.clone(),
        limits: subject.limits,
    }
}

/// One original graph item and raw replay evidence, without a replay decision.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::model_check::graph_settle::GraphSettlementRequest;
/// use ix_trace_rs::trace;
/// #[trace("FR-1051-AC-42")]
/// fn callback(request: &mut GraphSettlementRequest<'_, '_, '_>, replay: fn()) {
///     request.replay = replay;
/// }
/// ```
pub struct GraphSettlementRequest<'a, 's, 'p> {
    /// The native run's selection, method and clock configuration.
    pub context: StateGraphSettlementContext<'a, 's>,
    /// Graph witness acquisition data, read only for evidence rows.
    pub replay: Result<GraphReplayData<'p>, ReplayRefusal>,
}

/// Replay the original timed graph's candidate under its checked request.
/// Only refuting candidate forms can issue a refuted native record; a
/// caller's holding outcome or replay observation supplies no authority.
/// A replay that reaches a limit returns an incomplete record with that limit.
/// The original over-reference moves back to the adapter without copying.
#[implements("FR-289-AC-3", "FR-1051-AC-42", "FR-1051-AC-43")]
pub fn settle_graph_refutation(
    instance: StateGraphInstanceOutcome,
    selection: (
        &StateGraphMethod,
        &fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'_>,
        &filament_checked::model::state_graph::CheckedStateGraphClaim,
    ),
    reading: &fsl_replay_base::certificate::subject::vocabulary::TimedReplay,
    witness_samples: u64,
    replay: Result<GraphReplayData<'_>, ReplayRefusal>,
    ctx: &mut EvalContext<'_>,
    output: &mut OutputAdmission,
) -> Result<
    (
        Option<StateGraphRecord>,
        Option<filament_exact::ObjectReference>,
    ),
    ReplayRefusal,
> {
    let (method, subject, claim) = selection;
    let occurrence = claim.occurrence().ok_or_else(|| {
        ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
            "replay",
            "graph-claim-occurrence",
        ))
    })?;
    let result = replay?.check(
        fsl_replay_engine::graph_settlement_replay::GraphReplaySelection {
            selected: subject,
            instance: Some(&instance),
            claim: occurrence,
            reading: Some(reading),
        },
        method.limits,
        ctx,
        output,
    )?;
    match result.settlement {
        GraphReplaySettlement::Reproduced => {}
        GraphReplaySettlement::Inconclusive(_) => return Ok((None, instance.over)),
        GraphReplaySettlement::Stopped(reached) => {
            return Ok((
                Some(stopped_timed_replay(method, witness_samples, reached)),
                instance.over,
            ));
        }
    }
    let undefined = match instance.outcome {
        StateGraphOutcome::Trapped { .. } | StateGraphOutcome::PathPair { .. } => None,
        StateGraphOutcome::Undefined { undefined, .. } => Some(undefined),
        _ => return Ok((None, instance.over)),
    };
    // A source claim handle is admitted by its own checked owner, even when
    // another package has an identical structural occurrence.
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    if claim.claim().kind() != filament_checked::model::capability::Capability::TemporalSatisfaction
    {
        return Err(ReplayRefusal::ModelGraphMismatch {
            member: "claim_kind",
        });
    }
    if let SubjectPackage::Source { package, .. } = subject.package {
        if !package
            .checked()
            .state_graph_claims()
            .iter()
            .any(|own| std::ptr::eq(own, claim))
        {
            return Err(ReplayRefusal::ModelGraphMismatch {
                member: "claim_identity",
            });
        }
    }
    let mut record = record_of(
        row_refuted(SettlementBasis::DecisiveCounterexample),
        0,
        method,
        None,
        undefined,
    );
    record.witness_samples = witness_samples;
    record.independently_checked = true;
    record.replay_reproduced = true;
    retain_graph_context(&mut record, subject, claim, ctx)?;
    Ok((Some(record), instance.over))
}

fn stopped_timed_replay(
    method: &StateGraphMethod,
    witness_samples: u64,
    reached: StopRecord,
) -> StateGraphRecord {
    let mut record = record_of(replay_limit_row(reached), 0, method, None, None);
    record.witness_samples = witness_samples;
    record
}

/// Retain the decisive row's original unqualified scope after the independent
/// native check. A stopped or refused row keeps its original failure priority.
#[implements("FR-289-AC-3", "FR-1030-AC-13", "FSpec-FR-331-AC-87")]
fn retain_graph_context(
    record: &mut StateGraphRecord,
    subject: &fsl_replay_base::certificate::subject::vocabulary::CheckedSubject<'_>,
    claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    retain_graph_binding_context(
        record,
        subject.package,
        &subject.binding,
        &subject.proof_bounds,
        claim,
        ctx,
    )
}

#[implements("FR-289-AC-3", "FR-1051-AC-43")]
pub(super) fn retain_graph_binding_context(
    record: &mut StateGraphRecord,
    package: fsl_replay_base::certificate::subject::vocabulary::SubjectPackage<'_>,
    binding: &fsl_replay_base::certificate::subject::vocabulary::SubjectBinding<'_>,
    proof_bounds: &[fsl_foundation::bound::ProofBound],
    claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
    ctx: &EvalContext<'_>,
) -> Result<(), ReplayRefusal> {
    if !proof_bounds.is_empty()
        || !matches!(
            record.value.native_value(),
            TerminalValue::Proved { .. } | TerminalValue::Refuted
        )
    {
        return Ok(());
    }
    use fsl_replay_base::certificate::subject::vocabulary::SubjectPackage;
    use fsl_replay_base::proof_result::transfer_context::TransferOwner;
    let occurrence = claim.occurrence().ok_or_else(|| {
        ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
            "replay",
            "graph-claim-occurrence",
        ))
    })?;
    let package_name = match package {
        SubjectPackage::Source { package, .. } => package.checked().package_name(),
        SubjectPackage::Package(input) => input.package().package().name(),
    };
    let storage = crate::settling::reserve_transfer_context(
        package_name,
        occurrence,
        binding,
        None,
        ctx.builder(),
    )
    .map_err(ReplayRefusal::ValueMaterialization)?;
    let owner = match package {
        SubjectPackage::Source { package, .. } => TransferOwner::Source(package.shared_graph()),
        SubjectPackage::Package(input) => TransferOwner::Admitted {
            binding: input.package().package().admission_binding(),
            package: package_name.to_owned(),
        },
    };
    record.transfer_context = Some(crate::settling::transfer_context(
        owner,
        crate::settling::TransferSubject {
            claim: occurrence,
            binding,
            abstract_initial: None,
            stutter_closure: false,
        },
        &record.value,
        claim.claim().kind(),
        None,
        None,
        storage,
    ));
    Ok(())
}

/// FR-169: settle `instance`, decided by a run under `method`, as one
/// terminal record. A `Witnessed` or `Holds` outcome's certificate is checked
/// by [`check_state_graph`] over `subject` for `claim`'s instance. Evidence is
/// handed to `replay` (FR-170) and settles by its result: reproduced settles
/// the outcome's row; a disagreement is
/// `ReplayParity`; a stopped trap replay is `Incomplete(LimitReached)`; a
/// refusal is `ReplayRefused`, except an internal fault, which is `Failed`.
/// # Errors
///
/// Returns the original physical native construction failure before publishing
/// a terminal record; a configured limit keeps its existing settlement rule.
/// Certificate retention uses the caller's request output admission.
/// A retention denial preserves the original rejection and admission failure.
/// The returned instance keeps the original evidence on both success and
/// failure; sharing a native stopped end never replaces its original cause.
/// Replay borrows this same output owner for its independent check.
#[implements("FR-169-AC-19", "FR-160-AC-2")]
#[implements("FR-169-AC-4", "FR-169-AC-8")]
#[implements("FR-169-AC-15", "FSpec-FR-331-AC-87")]
#[allow(
    clippy::result_large_err,
    reason = "Return the original native evidence instance on every settlement failure"
)]
#[implements("FR-1051-AC-42", "FR-1051-AC-43")]
#[implements("FR-289-AC-3")]
pub fn settle_state_graph(
    instance: StateGraphInstanceOutcome,
    request: GraphSettlementRequest<'_, '_, '_>,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (StateGraphRecord, StateGraphInstanceOutcome),
    (StateGraphInstanceOutcome, ModelCheckSettlementError),
> {
    let instance = instance
        .try_into_shared_end(ctx.bounds(), ctx.builder())
        .map_err(|(instance, failure)| {
            (
                instance,
                ModelCheckSettlementError::RunEndAdmission { failure },
            )
        })?;
    let (method, subject, claim, clocks) = vocabulary::settlement_inputs(request.context);
    let result = settle_shared_state_graph(
        &instance,
        StateGraphSettlementContext::new(method, subject, claim, clocks),
        output,
        ctx,
        |instance, owner, ctx| {
            let occurrence = claim.occurrence().ok_or_else(|| {
                ReplayRefusal::Fault(filament_semantic_value::catalog::InternalFault::new(
                    "replay",
                    "graph-claim-occurrence",
                ))
            })?;
            request.replay?.check(
                fsl_replay_engine::graph_settlement_replay::GraphReplaySelection {
                    selected: subject,
                    instance: Some(instance),
                    claim: occurrence,
                    reading: None,
                },
                method.limits,
                ctx,
                owner,
            )
        },
    );
    match result {
        Ok((mut record, checked_decision)) => {
            if checked_decision {
                if let Err(refusal) = retain_graph_context(&mut record, subject, claim, ctx) {
                    return Err((
                        instance,
                        ModelCheckSettlementError::ReplayMaterialization(Box::new(refusal)),
                    ));
                }
            }
            Ok((record, instance))
        }
        Err(error) => Err((instance, error)),
    }
}

/// Settle the native state-graph result without reopening the checker subject
/// or replaying its concrete witnesses.
///
/// # Errors
/// Preserves the original native instance on a storage admission failure.
#[implements("FR-169-AC-8")]
#[allow(clippy::result_large_err, reason = "return the original native instance on denial")]
pub fn settle_state_graph_unchecked(
    instance: StateGraphInstanceOutcome,
    method: &StateGraphMethod,
    initial: usize,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (StateGraphRecord, StateGraphInstanceOutcome),
    (StateGraphInstanceOutcome, ModelCheckSettlementError),
> {
    let instance = instance
        .try_into_shared_end(ctx.bounds(), ctx.builder())
        .map_err(|(instance, failure)| {
            (instance, ModelCheckSettlementError::RunEndAdmission { failure })
        })?;
    match settle_graph_outcome(&instance, method, initial, None, output, ctx, |_, _, _| {
        unreachable!("unchecked state-graph settlement does not replay")
    }) {
        Ok((record, _)) => Ok((record, instance)),
        Err(error) => Err((instance, error)),
    }
}

/// Settle borrowed evidence whose stopped run end has already been admitted.
#[implements("FR-169-AC-19", "FR-160-AC-2", "FR-169-AC-4", "FR-169-AC-8")]
#[implements("FR-169-AC-15", "FSpec-FR-331-AC-87")]
#[implements("FR-289-AC-3")]
#[implements("FR-255-AC-1")]
fn settle_shared_state_graph(
    instance: &StateGraphInstanceOutcome,
    context: StateGraphSettlementContext<'_, '_>,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    replay: impl FnOnce(
        &StateGraphInstanceOutcome,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<GraphReplayResult, ReplayRefusal>,
) -> Result<(StateGraphRecord, bool), ModelCheckSettlementError> {
    let (method, subject, claim, temporal_clock_selections) =
        vocabulary::settlement_inputs(context);
    let walks_stopped = instance.walks_stopped;
    let initial = subject.binding.initial.len();
    let simulation = identity_simulation(subject);
    // FR-410 "Behavior": a claim the request's recompiled package gives no
    // root is a fault of the request. The item settles `Failed` (or
    // `Incomplete` when the route's bounds stopped the emission) before any
    // certificate is checked or evidence replayed.
    // The claim is compared against the request package's own declaration
    // of it: the same name at the same occurrence. A claim of another
    // package can share the structural node key of a declaration here.
    // The package route's claim is the package form of the occurrence its
    // own bytes name ([`PackageModelInput::state_graph_claim`]): there is no
    // recompiled declaration to compare it with.
    match subject.package {
        fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Package(_) => {}
        fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Source {
            package,
            ..
        } => {
            let held = package
                .checked()
                .state_graph_claims()
                .iter()
                .find(|own| own.name() == claim.name())
                .is_some_and(|own| std::ptr::eq(own, claim));
            if !held {
                return Ok((
                    record_of(row_failed(), walks_stopped, method, None, None),
                    false,
                ));
            }
            if let Err(refusal) = StateGraphIdentity::resolve_for_run(
                fsl_package::provide_package,
                &simulation,
                package,
                claim,
                temporal_clock_selections,
                ctx.bounds(),
                ctx.builder(),
            ) {
                let row = match refusal {
                    ClauseRootRefusal::Cancelled(source) => {
                        row_incomplete(IncompleteCause::Stopped {
                            stop: Box::new(crate::settling::cancellation_stop(source)),
                        })
                    }
                    ClauseRootRefusal::Stopped(stop) => graph_setup_stop(ctx, stop)?,
                    ClauseRootRefusal::EmitLimit(refusal) => CompileRefusal::Emit(*refusal, None)
                        .stop_record()
                        .map_or_else(row_failed, replay_limit_row),
                    // The claim-root read reached a caller `i2.*` limit: the row
                    // names that setting and its bound (FR-255 Behavior 1).
                    ClauseRootRefusal::Limit(limit) => {
                        match ModelCheckLimit::from_setting(limit.setting()) {
                            Some(reached) => row_stopped_run(
                                IncompleteCause::ResourceExhausted,
                                Some(reached.stop_record(limit.configured_bound(), None)),
                            ),
                            None => row_failed(),
                        }
                    }
                    ClauseRootRefusal::Undeclared { .. }
                    | ClauseRootRefusal::Unresolved(_)
                    | ClauseRootRefusal::Package(_)
                    | ClauseRootRefusal::Provision(_)
                    | ClauseRootRefusal::MissingProvision => row_failed(),
                };
                return Ok((record_of(row, walks_stopped, method, None, None), false));
            }
        }
    }
    // The checker reads its own model input from the package the run's
    // input names (FR-1051 "No producer objects"); the run's input itself
    // is not passed.
    let subject_copy = match crate::settling::copy_subject(subject, ctx) {
        Ok(copy) => copy,
        Err(stop) => {
            return Ok((
                record_of(
                    graph_setup_stop(ctx, stop)?,
                    walks_stopped,
                    method,
                    None,
                    None,
                ),
                false,
            ))
        }
    };
    let check = Certified {
        request: StateGraphCertificateRequest {
            subject: subject_copy,
            claim,
            over: instance.over.clone(),
        },
        limits: &method.limits,
    };
    settle_graph_outcome(instance, method, initial, Some(check), output, ctx, replay)
}

#[allow(clippy::too_many_arguments, reason = "reuse the same row mapping with or without checker custody")]
fn settle_graph_outcome(
    instance: &StateGraphInstanceOutcome,
    method: &StateGraphMethod,
    initial: usize,
    check: Option<Certified<'_, '_>>,
    output: &mut OutputAdmission,
    ctx: &mut EvalContext<'_>,
    replay: impl FnOnce(
        &StateGraphInstanceOutcome,
        &mut OutputAdmission,
        &mut EvalContext<'_>,
    ) -> Result<GraphReplayResult, ReplayRefusal>,
) -> Result<(StateGraphRecord, bool), ModelCheckSettlementError> {
    let walks_stopped = instance.walks_stopped;
    let mut end = None;
    let mut undefined = None;
    // Only an accepted native certificate or independently reproduced
    // evidence can establish custody for this decision. A supplied label is
    // still reported under its existing policy, without acquiring custody.
    let mut checked_decision = false;
    let mut certificate_checked = false;
    let mut replay_checked = false;
    let mut replay_reproduced = false;
    let replay_once = |instance: &StateGraphInstanceOutcome,
                           output: &mut OutputAdmission,
                           ctx: &mut EvalContext<'_>| {
        let result = replay(instance, output, ctx);
        if let Ok(result) = &result {
            replay_reproduced = matches!(result.settlement, GraphReplaySettlement::Reproduced);
            replay_checked = !matches!(result.settlement, GraphReplaySettlement::Stopped(_));
        }
        result
    };
    let row = match &instance.outcome {
        // FR-168 returns one witness per initial state, in order; any other
        // shape is the engine's broken invariant, never a proof.
        StateGraphOutcome::Witnessed { paths, .. }
        | StateGraphOutcome::WitnessedUnchecked { paths, .. }
            if !one_per_initial(paths, initial) =>
        {
            row_failed()
        }
        StateGraphOutcome::HoldsReduced {
            witnesses: Some(paths),
            ..
        }
        | StateGraphOutcome::HoldsUnchecked {
            witnesses: Some(paths),
            ..
        } if !one_per_initial(paths, initial) => row_failed(),
        StateGraphOutcome::HoldsUnchecked { witnesses, reductions } if check.is_none() => {
            let (basis, settlement) = if !reductions.is_empty() {
                (ProofBasis::Reduced { reductions: reductions.clone() }, SettlementBasis::ClosedScope)
            } else if let Some(paths) = witnesses {
                (ProofBasis::Witness { sources: sources(paths) }, SettlementBasis::DecisiveWitness)
            } else {
                (ProofBasis::Exhaustive, SettlementBasis::ClosedScope)
            };
            row_proof(basis, Certification::Uncertified, settlement)
        }
        StateGraphOutcome::HoldsUnchecked { .. } => row_failed(),
        StateGraphOutcome::Witnessed { paths, certificate } => {
            let Some(check) = check.as_ref() else {
                return Ok((record_of(row_failed(), walks_stopped, method, None, None), false));
            };
            check.row(certificate, output, ctx, &mut certificate_checked, |output, ctx| {
                replayed(replay_once(instance, output, ctx), ctx, || {
                    checked_decision = true;
                    row_proved(
                        ProofBasis::Witness {
                            sources: sources(paths),
                        },
                        SettlementBasis::DecisiveWitness,
                    )
                })
            })?
        }
        StateGraphOutcome::Holds { certificate } => {
            let Some(check) = check.as_ref() else {
                return Ok((record_of(row_failed(), walks_stopped, method, None, None), false));
            };
            check.row(certificate, output, ctx, &mut certificate_checked, |_, _| {
                checked_decision = true;
                Ok(if method.state_constraint {
                    row_proof(
                        ProofBasis::Exhaustive,
                        Certification::Uncertified,
                        SettlementBasis::ClosedScope,
                    )
                } else {
                    row_proved(ProofBasis::Exhaustive, SettlementBasis::ClosedScope)
                })
            })?
        }
        StateGraphOutcome::HoldsReduced {
            reductions,
            witnesses: Some(_),
        } if check.is_some() => replayed(replay_once(instance, output, ctx), ctx, || {
            checked_decision = true;
            row_proof(
                ProofBasis::Reduced {
                    reductions: reductions.clone(),
                },
                Certification::Uncertified,
                SettlementBasis::ClosedScope,
            )
        })?,
        StateGraphOutcome::HoldsReduced {
            reductions,
            ..
        } => row_proof(
            ProofBasis::Reduced {
                reductions: reductions.clone(),
            },
            Certification::Uncertified,
            SettlementBasis::ClosedScope,
        ),
        StateGraphOutcome::ReductionNotPreserving { reduction, form } => {
            row_inconclusive(InconclusiveCause::StateGraphReductionNotPreserving {
                reduction: *reduction,
                form: *form,
            })
        }
        StateGraphOutcome::FingerprintComplete {
            fingerprint_bits,
            fingerprint_seed,
            fingerprint_key_inputs,
        } => row_inconclusive(InconclusiveCause::FingerprintCollisionBound {
            fingerprint_bits: *fingerprint_bits,
            fingerprint_seed: *fingerprint_seed,
            fingerprint_key_inputs: *fingerprint_key_inputs,
        }),
        StateGraphOutcome::WitnessedUnchecked {
            paths,
            end: run_end,
            ..
        } => {
            let witnessed = || {
                // Only a `WellDefinednessUnchecked` record states the run's end
                // record.
                end = Some(shared_end(run_end));
                row_inconclusive(InconclusiveCause::WellDefinednessUnchecked {
                    sources: sources(paths),
                })
            };
            if check.is_some() {
                replayed(replay_once(instance, output, ctx), ctx, witnessed)?
            } else {
                let mut witnessed = witnessed;
                witnessed()
            }
        }
        StateGraphOutcome::Undefined { undefined: found, .. } if check.is_none() => {
            undefined = Some(found.clone());
            row_refuted(SettlementBasis::EngineFinding)
        }
        StateGraphOutcome::Trapped { .. } | StateGraphOutcome::PathPair { .. }
            if check.is_none() => row_refuted(SettlementBasis::EngineFinding),
        StateGraphOutcome::Trapped { .. } => replayed(replay_once(instance, output, ctx), ctx, || {
            checked_decision = true;
            row_refuted(SettlementBasis::ClosedScope)
        })?,
        StateGraphOutcome::PathPair { .. } => replayed(replay_once(instance, output, ctx), ctx, || {
            checked_decision = true;
            row_refuted(SettlementBasis::DecisiveCounterexample)
        })?,
        StateGraphOutcome::Undefined {
            undefined: found, ..
        } => replayed(replay_once(instance, output, ctx), ctx, || {
            checked_decision = true;
            undefined = Some(found.clone());
            row_refuted(SettlementBasis::DecisiveCounterexample)
        })?,
        StateGraphOutcome::NoDecision {
            end: RunEnd::StoppedShared { stop },
            ..
        } => row_stopped_run(
            IncompleteCause::ResourceExhausted,
            Some(stop.as_ref().as_ref().clone()),
        ),
        StateGraphOutcome::NoDecision {
            end: RunEnd::Stopped(stop),
            ..
        } => row_stopped_run(IncompleteCause::ResourceExhausted, Some(stop.clone())),
        StateGraphOutcome::NoDecision {
            end: RunEnd::Incomplete(cause),
            ..
        } => super::settle::copied_incomplete_row(cause),
        StateGraphOutcome::NoDecision {
            end: RunEnd::IncompleteShared { cause },
            ..
        } => row_stopped_shared_run(&cause, None),
        StateGraphOutcome::NoDecision {
            end: RunEnd::Completed,
            open,
        } => {
            let horizon_only =
                !open.is_empty() && open.iter().all(|cause| *cause == OpenCause::MaxDepth);
            match method.max_depth {
                _ if open.contains(&OpenCause::UndecidedSuccessor) => {
                    row_inconclusive(InconclusiveCause::UndecidedSuccessor)
                }
                // V-6: a cut state may hide a refutation or a target.
                _ if open.contains(&OpenCause::ConstraintBoundary) => {
                    row_inconclusive(InconclusiveCause::ConstraintReached {
                        boundary_states: instance.boundary_states,
                    })
                }
                // V-5: the horizon alone left nodes open.
                Some(depth) if horizon_only => {
                    row_inconclusive(InconclusiveCause::BoundReached { depth })
                }
                // A completed run with no open node decides its claim, a
                // horizon node needs a horizon, and a completed run leaves no
                // node unexpanded: the engine broke an invariant.
                Some(_) | None => row_failed(),
            }
        }
        StateGraphOutcome::NoInitialState => row_inconclusive(InconclusiveCause::NoInitialState),
        StateGraphOutcome::NoInstance => row_inconclusive(InconclusiveCause::NoInstance),
    };
    let mut record = record_of(row, walks_stopped, method, end, undefined);
    record.independently_checked = certificate_checked || replay_checked;
    record.replay_reproduced = replay_reproduced;
    Ok((record, checked_decision))
}

/// Keep portable setup stops in the incomplete row and carry the original failures
/// that have no portable stop record through the settlement error.
fn graph_setup_stop(
    ctx: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> Result<Row, ModelCheckSettlementError> {
    use filament_exact::{PhysicalStop, Stop};

    match stop {
        Stop::Semantic(_)
        | Stop::Physical(PhysicalStop::Allocation { .. } | PhysicalStop::Capacity { .. }) => {
            Err(settlement_stop(ctx, stop))
        }
        _ => Ok(stop_row(ctx, stop)),
    }
}

/// Forward only the handle of a run end normalized by the owned entry.
#[implements("FR-169-AC-8", "FSpec-FR-331-AC-87")]
fn shared_end(end: &RunEnd) -> RunEnd {
    match end {
        RunEnd::Completed => RunEnd::Completed,
        RunEnd::StoppedShared { stop } => RunEnd::StoppedShared {
            stop: std::sync::Arc::clone(stop),
        },
        RunEnd::Stopped(stop) => RunEnd::Stopped(stop.clone()),
        RunEnd::IncompleteShared { cause } => RunEnd::IncompleteShared {
            cause: std::sync::Arc::clone(cause),
        },
        RunEnd::Incomplete(_) => {
            unreachable!("shared end forwards only an already retained run stop")
        }
    }
}

/// `row` as the terminal record of `instance` under `method`.
#[implements("FR-621-AC-25")]
pub(super) fn record_of(
    row: Row,
    walks_stopped: u64,
    method: &StateGraphMethod,
    end: Option<RunEnd>,
    undefined: Option<GraphUndefined>,
) -> StateGraphRecord {
    StateGraphRecord {
        transfer_context: None,
        independently_checked: false,
        replay_reproduced: false,
        value: row.value,
        state_constraint: method.state_constraint,
        label: row.label,
        basis: row.basis,
        execution: row.execution,
        truth: row.truth,
        method: crate::model_check::settle::EXPLICIT_STATE,
        max_depth: method.max_depth,
        limits: method.limits.used(),
        seed: method.seed,
        witness_samples: method.limits.witness_samples,
        walks_stopped,
        end,
        undefined,
    }
}

/// The core check of a state-graph certificate for one instance.
struct Certified<'r, 'a> {
    request: StateGraphCertificateRequest<'a>,
    limits: &'r ModelCheckLimits,
}

impl Certified<'_, '_> {
    /// `accepted`'s row when the core accepts `certificate`; the check's row
    /// otherwise.
    #[implements("FR-169-AC-15", "FSpec-FR-331-AC-87")]
    fn row(
        &self,
        certificate: &StateGraphCertificate,
        output: &mut OutputAdmission,
        ctx: &mut EvalContext<'_>,
        completed: &mut bool,
        accepted: impl FnOnce(
            &mut OutputAdmission,
            &mut EvalContext<'_>,
        ) -> Result<Row, ModelCheckSettlementError>,
    ) -> Result<Row, ModelCheckSettlementError> {
        let checked = check_state_graph(&self.request, certificate, self.limits, ctx);
        *completed = matches!(
            &checked,
            Ok(TemporalCertificateCheck::Accepted | TemporalCertificateCheck::Rejected(_))
        );
        match checked {
            Ok(TemporalCertificateCheck::Accepted) => accepted(output, ctx),
            checked => row_of_check(
                checked,
                || unreachable!("the accepted check already invoked its callback"),
                ctx,
            ),
        }
    }
}

/// The row of a replay `result`: `reproduced`'s when it reproduced the
/// evidence.
#[implements("FSpec-FR-331-AC-87")]
fn replayed(
    result: Result<GraphReplayResult, ReplayRefusal>,
    ctx: &EvalContext<'_>,
    reproduced: impl FnOnce() -> Row,
) -> Result<Row, ModelCheckSettlementError> {
    Ok(match result {
        Ok(GraphReplayResult { settlement, .. }) => match settlement {
            GraphReplaySettlement::Reproduced => reproduced(),
            GraphReplaySettlement::Inconclusive(cause) => {
                row_inconclusive(InconclusiveCause::ReplayParity(cause))
            }
            GraphReplaySettlement::Stopped(reached) => replay_limit_row(reached),
        },
        Err(ReplayRefusal::Admission(AdmissionFailure::Stopped(stop))) => {
            graph_setup_stop(ctx, stop)?
        }
        Err(ReplayRefusal::Admission(AdmissionFailure::Recorded(record))) => row_stopped_run(
            IncompleteCause::Stopped {
                stop: Box::new(record),
            },
            None,
        ),
        Err(refusal) => row_refused(refusal)?,
    })
}

fn replay_limit_row(reached: StopRecord) -> Row {
    row_stopped_run(IncompleteCause::ResourceExhausted, Some(reached))
}

/// Each witness's source, in initial-state order.
fn sources(paths: &[GraphWitness]) -> Vec<WitnessSource> {
    paths.iter().map(|witness| witness.source.clone()).collect()
}

/// Whether `paths` holds exactly one witness per initial state of a subject
/// with `initial` states, in initial-state order.
fn one_per_initial(paths: &[GraphWitness], initial: usize) -> bool {
    paths.len() == initial
        && paths.iter().enumerate().all(|(index, witness)| {
            usize::try_from(witness.path.initial).is_ok_and(|at| at == index)
        })
}

#[cfg(test)]
mod stop_custody_tests {
    use super::*;
    use fsl_foundation::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use fsl_replay_base::proof_result::RetainedOutput;
    use fsl_replay_base::test_support::FixtureContext;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    #[test]
    #[trace("FR-169-AC-8", "FSpec-FR-331-AC-87")]
    fn shared_family_stop_keeps_the_same_source_in_evidence_and_terminal_row() {
        let native = Box::new(SemanticIncomplete {
            code: "semantic_incomplete".to_owned(),
            cause: "missing-value".to_owned(),
            fields: IncompleteFields::Projected(None),
            occurrence_index: Some(2),
            value_path: None,
            source: None,
        });
        let original = std::ptr::from_ref(native.as_ref());
        let fixture = FixtureContext::new();
        let cause = RetainedOutput::admit(
            IncompleteCause::FamilySemanticIncomplete(native),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the original incomplete cause fits the fixture");
        let end = RunEnd::IncompleteShared {
            cause: Arc::clone(&cause),
        };
        let forwarded = shared_end(&end);
        let RunEnd::IncompleteShared { cause: held } = forwarded else {
            panic!("evidence forwards the existing stop handle")
        };
        assert!(Arc::ptr_eq(&cause, &held));
        let row = row_stopped_shared_run(&cause, None);
        assert_eq!(row.label, ResultLabel::Failed);
        assert_eq!(row.execution, Execution::ResourceIncomplete);
        assert_eq!(row.truth, Truth::Unavailable);
        assert_eq!(row.basis, SettlementBasis::Unavailable);
        let TerminalValue::IncompleteShared(terminal) = row.value.native_value() else {
            panic!("family incompleteness forwards the source instead of reconstructing it")
        };
        assert!(Arc::ptr_eq(terminal, &held));
        let IncompleteCause::FamilySemanticIncomplete(native) = terminal.as_ref().as_ref() else {
            panic!("the original native family payload remains intact")
        };
        assert!(std::ptr::eq(native.as_ref(), original));
    }

    #[test]
    #[trace("FR-169-AC-8")]
    fn terminal_limit_projection_leaves_the_original_run_cause_unchanged() {
        let fixture = FixtureContext::new();
        let cause = RetainedOutput::admit(
            IncompleteCause::ResourceExhausted,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the original incomplete cause fits the fixture");
        let reached = ModelCheckLimit::MaxStates.stop_record(3, None);
        let row = row_stopped_shared_run(&cause, Some(reached));
        assert!(matches!(
            row.value.native_value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some("model_check.max_states") && stop.bound == Some(3)
        ));
        assert!(matches!(
            cause.as_ref().as_ref(),
            IncompleteCause::ResourceExhausted
        ));
        let row = row_stopped_shared_run(&cause, None);
        let TerminalValue::IncompleteShared(terminal) = row.value.native_value() else {
            panic!("an unnamed resource stop preserves its original shared source")
        };
        assert!(Arc::ptr_eq(&cause, terminal));
    }
}

#[cfg(test)]
mod replay_refusal_tests {
    use super::*;
    use fsl_foundation::budget::{OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_replay_base::test_support::fixture_bounds;
    use ix_trace_rs::trace;

    fn context() -> EvalContext<'static> {
        EvalContext::route_root(
            fixture_bounds(),
            filament_eval::StorageLimits::default(),
            fsl_eval::context::StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        )
    }

    #[test]
    #[trace("FR-169-AC-5", "FSpec-FR-331-AC-87")]
    fn a_native_graph_replay_stop_keeps_its_exact_bound_without_a_verdict() {
        let reached = ModelCheckLimit::MaxStates.stop_record(4, None);
        let row = replayed(
            Ok(GraphReplayResult {
                settlement: GraphReplaySettlement::Stopped(reached),
                evaluated_predicates: Vec::new(),
                closure_nodes: None,
                first_target: None,
                unique_path: false,
            }),
            &context(),
            || panic!("a stopped checker replay has no reproduced row"),
        )
        .expect("the private stopped-row map retains no witness");
        assert!(matches!(
            row.value.native_value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                    && stop.bound == Some(4)
        ));
        assert_eq!(row.label, ResultLabel::Failed);
        assert_eq!(row.execution, Execution::ResourceIncomplete);
    }

    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn replay_materialization_refusals_keep_the_original_typed_source() {
        let ctx = context();
        let mut output = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: 0 });
        let nodes = output.admit_projected_nodes(1).unwrap_err();
        for (refusal, admission, requested) in [
            (ReplayRefusal::OutputAdmission(nodes), Some(nodes), None),
            (
                ReplayRefusal::ReplayMaterializationHostAllocationFailed { requested: 17 },
                None,
                Some(17),
            ),
            (
                ReplayRefusal::ReplayMaterializationReservationSizeOverflow,
                None,
                None,
            ),
        ] {
            let Err(error) = replayed(Err(refusal), &ctx, || {
                panic!("a refused replay cannot reproduce evidence")
            }) else {
                panic!("materialization refusal must not become a terminal verdict")
            };
            assert_eq!(error.admission_failure().copied(), admission);
            assert_eq!(error.native_allocation_requested(), requested);
            match error.replay_refusal() {
                Some(ReplayRefusal::OutputAdmission(failure)) => {
                    assert_eq!(Some(*failure), admission);
                    assert!(matches!(
                        failure,
                        OutputAdmissionFailure::ProjectedNodes {
                            limit: 0,
                            consumed: 0,
                            requested: 1
                        }
                    ));
                }
                Some(ReplayRefusal::ReplayMaterializationHostAllocationFailed {
                    requested: original,
                }) => assert_eq!(Some(*original), requested),
                Some(ReplayRefusal::ReplayMaterializationReservationSizeOverflow) => {
                    assert!(admission.is_none());
                    assert!(requested.is_none());
                }
                _ => panic!("the exact original refusal variant must survive graph settlement"),
            }
        }
    }
}
