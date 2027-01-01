// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-875: an `on each` probabilistic claim settled one instance at a time.
//!
//! Timed windows solve each activated continuation and its original reset
//! process. Checked evidence and subsystem refutations use the FR-201
//! certificate for that same result.

use super::accounting;
use crate::analyze::items::NOT_YET;
use crate::exact_probabilistic::ItemExec;
use filament_checked::model::probabilistic::{Bound, ProbForm, ProbScheduler};
use filament_exact::Cancel;
use fsl_eval::simulation::model::{en5_admission, Admission, DelayClass, ModelSystem};
use fsl_replay::statistical::{OnEachRead, SubjectLimits};
use fsl_replay::{
    BoundsExploration, BoundsMethod, ExactBound, ExactEntry, ExactOrBounds, ExactProbBuildIssue,
    ExactProbabilityCertificate, ExactProbabilityValue, OnEachOutcome, OnEachWindowActivation,
    OnEachWindowDocument, OnEachWindowReset, OnEachWindowResetPolicy, OnEachWindowRoot,
    ProbabilisticCounterexample, ProbabilityDocumentLimits, ProbabilityUndefinedWitness,
    ProbabilityWitnessReplay, ProofBasis,
};

use ix_trace_rs::implements;

use super::{
    broken, build_refusal, check_subject, checked_report_in, document_failure, finish_replay,
    graph_failure, ordinary, settled, single_initial, stop, EngineReport, ExactReport,
    ProductRefusal, ProductRequest, Refusal, ReplayWitness, Step,
};

mod initial;

#[implements(
    "FR-203-AC-29",
    "FR-203-AC-30",
    "FR-203-AC-31",
    "FR-203-AC-32",
    "FR-875-AC-9",
    "FR-875-AC-10"
)]
#[implements("FR-204-AC-46", "FSpec-FR-411-AC-12")]
#[implements("FR-204-AC-59")]
#[implements("FR-203-AC-42", "FR-204-AC-57", "FR-204-AC-59")]
#[implements("FR-875-AC-1", "FR-875-AC-3", "FR-875-AC-4")]
#[implements("FR-621-AC-37")]
pub(super) fn run<'a>(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    exec: &'a ItemExec<'a>,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
    accounting: &mut accounting::Capture,
) -> EngineReport {
    let claim = request.claim;
    let simulation = request.subject.simulation.clone();
    let source_probabilistic = simulation.input.source_probabilistic;
    let limits = request.limits;
    let subject = SubjectLimits {
        expansion: simulation.limits.expansion,
        meter: exec.bounds().limits(),
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(&limits);
    let item = match crate::engine_kernel::claim_identity::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure(error, &limits, subject, exec),
    };
    let delay_window = match &claim.form() {
        filament_checked::model::probabilistic::ProbForm::MeanOfFraction { fraction, .. }
        | filament_checked::model::probabilistic::ProbForm::Probability {
            event:
                filament_checked::model::probabilistic::Event::Compare {
                    measure:
                        filament_checked::model::probabilistic::BoundedMeasure::Fraction(fraction),
                    ..
                },
            ..
        } => {
            fraction.timed_window().is_some()
                && matches!(
                    fraction.weight(),
                    Some(filament_checked::model::probabilistic::Weighting::Delay)
                )
        }
        _ => false,
    };
    let admitted = if delay_window {
        crate::exact_probabilistic::admit_in_scope(simulation.clone(), exec, cancel)
    } else {
        ModelSystem::new(simulation.clone(), &mut exec.ctx_mut()).map_err(ProductRefusal::admission)
    };
    if let Some(cause) = cancel.tripped() {
        return settled(ExactProbBuildIssue::Cancelled(cause), subject, exec);
    }
    let system = match admitted {
        Ok(system) => system,
        Err(refusal) => return build_refusal(refusal, subject, exec),
    };
    if matches!(
        &claim.form(),
        filament_checked::model::probabilistic::ProbForm::LongRunFraction {
            weight: Some(filament_checked::model::probabilistic::Weighting::Delay),
            ..
        }
    ) {
        return match crate::engine_kernel::on_each_instancing::on_each_has_instance(
            &system,
            claim,
            exec.bounds(),
            exec.storage(),
        ) {
            Ok(crate::engine_kernel::on_each_instancing::OnEachInstances::NoInitialState) => {
                EngineReport::Exact(Box::new(ExactReport::NoInitialState))
            }
            Ok(crate::engine_kernel::on_each_instancing::OnEachInstances::NoInstance) => {
                EngineReport::Exact(Box::new(ExactReport::NoInstance))
            }
            Ok(crate::engine_kernel::on_each_instancing::OnEachInstances::Some) => {
                super::long_run::run_delay_general(
                    request,
                    cancel,
                    exec,
                    None,
                    tamper_witness,
                    accounting,
                )
            }
            Err(error) => failure(error, &limits, subject, exec),
        };
    }
    let checker = || match check_subject(&simulation, exec) {
        Some(Ok(checker)) => Ok(checker),
        Some(Err(failure)) => stop(build_refusal(ProductRefusal::admission(failure), subject, exec)),
        None => stop(broken()),
    };
    let Some(source_probabilistic) = source_probabilistic else {
        return broken();
    };
    let claims = source_probabilistic.claims();
    if crate::exact_probabilistic::is_window_claim(claim) {
        let window_failure = |error| {
            if delay_window && matches!(&error, fsl_replay::ProbabilityDocumentError::Limit { .. })
            {
                build_refusal(ProductRefusal::Document(Box::new(error)), subject, exec)
            } else {
                failure(error, &limits, subject, exec)
            }
        };
        let generated = match on_each_window_outcome(
            &system,
            claim,
            &item,
            accounting::timed_model(accounting, &limits),
            document_limits,
            cancel,
            exec,
            accounting,
            delay_window,
        ) {
            Ok(WindowOutcome::Document(document)) => document,
            Ok(WindowOutcome::Native(basis)) => return ordinary::proof(basis, &system, exec),
            Ok(WindowOutcome::NoInitialState) => {
                return EngineReport::Exact(Box::new(ExactReport::NoInitialState));
            }
            Ok(WindowOutcome::NoInstance) => {
                return EngineReport::Exact(Box::new(ExactReport::NoInstance));
            }
            Ok(WindowOutcome::Stopped(report)) => return *report,
            Err(WindowDocumentFailure::Product(refusal)) => {
                return build_refusal(refusal, subject, exec);
            }
            Err(WindowDocumentFailure::Document(error)) => {
                return window_failure(error);
            }
        };
        let checker = match checker() {
            Ok(checker) => checker,
            Err(report) => return *report,
        };
        let checked = checker.check_document_as(
            claims,
            &item,
            &generated.bytes,
            fsl_replay::CertificateRole::Claim,
            accounting::document(accounting, document_limits),
            cancel,
        );
        let checked = match checked {
            Err(error @ fsl_replay::ProbabilityDocumentError::Limit { .. }) if delay_window => {
                return window_failure(error);
            }
            other => other,
        };
        let certificate = match &checked {
            Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(accepted)) => {
                match accepted
                    .certificate()
                    .checked_copy(exec.bounds(), exec.storage())
                {
                    Ok(certificate) => certificate,
                    Err(stop) => {
                        return window_failure(super::model_graph::kernel_stop(
                            &exec.ctx(),
                            cancel,
                            stop,
                        ))
                    }
                }
            }
            _ => ExactProbabilityCertificate { values: Vec::new() },
        };
        if let Ok(fsl_replay::ExactProbabilityCertificateCheck::Rejected(rejection)) = &checked {
            if rejection.rule == fsl_replay::ProbabilityCertificateRule::ThresholdMissed {
                let rejected_initial = match &rejection.at {
                    fsl_replay::ProbabilityCertificateLocus::ProductState(key) => Some(key),
                    _ => None,
                };
                let subsystem = match fsl_replay::subsystem_from_bytes(
                    &generated.bytes,
                    accounting::document(accounting, document_limits),
                    cancel,
                ) {
                    Ok(subsystem) => subsystem,
                    Err(error) => return window_failure(error),
                };
                for root in generated
                    .roots
                    .iter()
                    .filter(|root| rejected_initial.is_some_and(|key| key == &root.initial_key))
                {
                    let witness = ProbabilisticCounterexample {
                        item: item.clone(),
                        binding: root.over.clone(),
                        instance: Some(root.instance.clone()),
                        initial: root.initial.clone(),
                        initial_key: root.initial_key.clone(),
                        scheduler: Vec::new(),
                        paths: Vec::new(),
                        subsystem: Some(Box::new(subsystem.clone())),
                    };
                    match checker.replay_on_each_witness(
                        claims,
                        &item,
                        &witness,
                        accounting::document(accounting, document_limits),
                        accounting::witness_paths(accounting, limits.max_witness_paths),
                        cancel,
                    ) {
                        Ok(replayed @ ProbabilityWitnessReplay::Reproduced(_)) => {
                            return finish_replay(
                                Ok(replayed),
                                claim,
                                &system,
                                ReplayWitness {
                                    witness: &witness,
                                    scheduler: &[],
                                },
                                &limits,
                                subject,
                                cancel,
                                exec,
                            );
                        }
                        Ok(ProbabilityWitnessReplay::Parity) => {}
                        Err(fsl_replay::ProbabilityDocumentError::Unsupported) => {
                            return super::not_yet(NOT_YET);
                        }
                        Err(error) => return window_failure(error),
                    }
                }
            }
        }
        return checked_report_in(
            checked,
            certificate,
            None,
            None,
            subject,
            &system,
            cancel,
            exec,
        );
    }
    if !exec.evidence_mode().is_checked() {
        match initial::settle(&system, claim, &item, &limits, subject, exec) {
            Ok(Some(report)) => return report,
            Ok(None) => {}
            Err(report) => return *report,
        }
    }
    let checker = match checker() {
        Ok(checker) => checker,
        Err(report) => return *report,
    };
    let outcome = match checker.on_each_outcome(
        claims,
        &item,
        accounting::document(accounting, document_limits),
        accounting::witness_paths(accounting, limits.max_witness_paths),
        cancel,
    ) {
        Ok(outcome) => outcome,
        Err(error) => return failure(error, &limits, subject, exec),
    };
    match outcome {
        OnEachOutcome::NoInitialState => EngineReport::Exact(Box::new(ExactReport::NoInitialState)),
        OnEachOutcome::NoInstance => EngineReport::Exact(Box::new(ExactReport::NoInstance)),
        OnEachOutcome::Holds { document } => {
            let checked = checker.check_document_as(
                claims,
                &item,
                &document,
                fsl_replay::CertificateRole::Claim,
                accounting::document(accounting, document_limits),
                cancel,
            );
            let certificate = match &checked {
                Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(accepted)) => {
                    match accepted
                        .certificate()
                        .checked_copy(exec.bounds(), exec.storage())
                    {
                        Ok(certificate) => certificate,
                        Err(stop) => {
                            return failure(
                                super::model_graph::kernel_stop(&exec.ctx(), cancel, stop),
                                &limits,
                                subject,
                                exec,
                            );
                        }
                    }
                }
                _ => ExactProbabilityCertificate { values: Vec::new() },
            };
            checked_report_in(
                checked,
                certificate,
                None,
                None,
                subject,
                &system,
                cancel,
                exec,
            )
        }
        OnEachOutcome::Fails { evidence } => {
            let mut witness = *evidence;
            if let Some(tamper) = tamper_witness {
                tamper(&mut witness);
            }
            let replayed = match checker.replay_on_each_witness(
                claims,
                &item,
                &witness,
                accounting::document(accounting, document_limits),
                accounting::witness_paths(accounting, limits.max_witness_paths),
                cancel,
            ) {
                Ok(replayed) => replayed,
                Err(fsl_replay::ProbabilityDocumentError::Unsupported) => {
                    return super::not_yet(NOT_YET)
                }
                Err(error) => return failure(error, &limits, subject, exec),
            };
            finish_replay(
                Ok(replayed),
                claim,
                &system,
                ReplayWitness {
                    witness: &witness,
                    scheduler: &[],
                },
                &limits,
                subject,
                cancel,
                exec,
            )
        }
        OnEachOutcome::Undefined { evidence } => {
            let replayed = checker.replay_undefined(
                &evidence.path.item,
                &evidence,
                accounting::replay(accounting, &limits),
                cancel,
            );
            finish_undefined(
                replayed, &system, claim, &evidence, &limits, subject, cancel, exec,
            )
        }
    }
}

#[implements("FR-875-AC-9", "FR-875-AC-10", "FR-940-AC-61")]
fn finish_undefined(
    replayed: Result<fsl_replay::ProbabilityWitnessReplay, fsl_replay::ProbabilityWitnessError>,
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    witness: &ProbabilityUndefinedWitness,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match replayed {
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(token)) => {
            match undefined_wire(system, claim, witness, limits, subject, exec) {
                Ok(wire) => super::refuted_output(token, wire, system, cancel, exec),
                Err(report) => *report,
            }
        }
        Ok(fsl_replay::ProbabilityWitnessReplay::Parity) => {
            EngineReport::Exact(Box::new(ExactReport::ReplayParity))
        }
        Err(error) => super::undefined::failure(error, subject, limits, None, exec),
    }
}

#[implements("FR-875-AC-9", "FR-875-AC-10", "FR-940-AC-61")]
fn undefined_wire(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    witness: &ProbabilityUndefinedWitness,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> Step<super::ProbabilityWire> {
    let bound = match fsl_replay::shared_wire::ProbabilisticBound::of_claim(
        claim.form(),
        exec.bounds(),
        exec.storage(),
    ) {
        Ok(Some(bound)) => bound,
        Ok(None) => return stop(super::not_yet(NOT_YET)),
        Err(error) => {
            return stop(failure(
                super::model_graph::kernel_stop(&exec.ctx(), exec.cancel(), error),
                limits,
                subject,
                exec,
            ));
        }
    };
    let Some(occurrence) = claim.claim().occurrence() else {
        return stop(broken());
    };
    match fsl_replay::probabilistic_undefined_wire(
        witness,
        occurrence,
        &bound,
        &super::claim_subject::value_schema(system.input()),
        &|state| {
            system
                .state_key(
                    state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &exec.ctx(),
                )
                .ok()
                .map(|(_, key)| key)
        },
        &[],
    ) {
        Ok(wire) => Ok(Ok(wire)),
        Err(_) => stop(broken()),
    }
}

enum WindowDocumentFailure {
    Product(ProductRefusal),
    Document(fsl_replay::ProbabilityDocumentError),
}

struct WindowWitnessRoot {
    initial: fsl_eval::simulation::model::ModelSimState,
    initial_key: fsl_replay::ProbabilityProductKey,
    over: Option<filament_exact::ObjectReference>,
    instance: filament_exact::ObjectReference,
}

struct WindowDocument {
    bytes: Vec<u8>,
    roots: Vec<WindowWitnessRoot>,
}

enum WindowOutcome {
    Document(WindowDocument),
    Native(ProofBasis),
    NoInitialState,
    NoInstance,
    Stopped(Box<EngineReport>),
}

struct SolvedWindowRoot {
    initial_index: u32,
    witness: WindowWitnessRoot,
    activations: Vec<(fsl_replay::ProbabilityProductKey, super::SolvedOnEachWindow)>,
    reset: Option<SolvedWindowReset>,
}

type ActionGroups<'p> = Vec<(
    crate::exact_probabilistic::ProductAction,
    Vec<&'p crate::exact_probabilistic::ProbEdge>,
)>;

fn action_groups<'p>(
    product: &'p crate::exact_probabilistic::ProbProduct,
    ids: &[crate::exact_probabilistic::ProbStateId],
    index: usize,
) -> ActionGroups<'p> {
    let mut groups: ActionGroups<'p> = Vec::new();
    for edge in product.outgoing(ids[index]) {
        if let Some((_, edges)) = groups.iter_mut().find(|(action, _)| *action == edge.choice) {
            edges.push(edge);
        } else {
            groups.push((edge.choice.clone(), vec![edge]));
        }
    }
    groups
}

/// The rank of each reset-process state under the selected choices: the
/// least number of positive-probability steps to a terminal state. The
/// fixpoint rescans every state once per round, polling cancellation at each
/// round and each state scanned (FR-203-AC-29).
#[implements("FR-203-AC-29")]
fn reset_ranks<T>(
    product: &crate::exact_probabilistic::ProbProduct,
    terminal: &[Option<T>],
    choices: &[Option<usize>],
    cancel: &Cancel,
) -> Result<Vec<Option<u64>>, fsl_replay::ProbabilityDocumentError> {
    let ids = product.ids().collect::<Vec<_>>();
    let mut ranks = vec![None; product.states.len()];
    for (index, value) in terminal.iter().enumerate() {
        if value.is_some() {
            ranks[index] = Some(0_u64);
        }
    }
    loop {
        super::model_graph::poll(cancel)?;
        let mut changed = false;
        for index in 0..product.states.len() {
            if ranks[index].is_some() || terminal[index].is_some() {
                continue;
            }
            super::model_graph::poll(cancel)?;
            let selected = choices
                .get(index)
                .copied()
                .flatten()
                .ok_or(fsl_replay::ProbabilityDocumentError::Malformed)?;
            let groups = action_groups(product, &ids, index);
            let (_, edges) = groups
                .get(selected)
                .ok_or(fsl_replay::ProbabilityDocumentError::Malformed)?;
            let rank = edges
                .iter()
                .filter(|edge| !edge.probability.is_zero())
                .filter_map(|edge| ranks.get(edge.to.index()).copied().flatten())
                .min()
                .map(|rank| rank.saturating_add(1));
            if let Some(rank) = rank {
                ranks[index] = Some(rank);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Ok(ranks)
}

/// The explored prefix and the post-window payoffs at its activation frontier
/// jointly define the reset process whose certificate is constructed below.
struct WindowResetBoundary<'a> {
    prefix: &'a crate::exact_probabilistic::ProbProduct,
    post_values: &'a [(
        crate::exact_probabilistic::ProbStateId,
        crate::exact_probabilistic::Q,
    )],
}

struct SolvedWindowReset {
    product: crate::exact_probabilistic::ProbProduct,
    terminal: Vec<Option<crate::exact_probabilistic::Q>>,
    values: Vec<crate::exact_probabilistic::Q>,
    choices: Vec<Option<usize>>,
    value: filament_exact::Rational,
}

#[implements("FR-196-AC-16", "FR-204-AC-57")]
#[implements("FR-621-AC-37")]
#[implements("FR-203-AC-42")]
fn solve_window_reset(
    boundary: WindowResetBoundary<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    exec: &ItemExec<'_>,
    accounting: &mut accounting::Capture,
) -> Result<Option<SolvedWindowReset>, fsl_replay::ProbabilityDocumentError> {
    use crate::exact_probabilistic::UnboundedObjective;
    let Some((product, terminal)) = crate::exact_probabilistic::build_reset_process(
        boundary.prefix,
        boundary.post_values,
        exec,
    )
    .map_err(|error| match error {
        crate::exact_probabilistic::FhError::Stopped(stop) => {
            fsl_replay::ProbabilityDocumentError::Stopped(stop.0)
        }
        _ => fsl_replay::ProbabilityDocumentError::Unsupported,
    })?
    else {
        return Ok(None);
    };
    let objective = match &claim.form() {
        filament_checked::model::probabilistic::ProbForm::Probability { bound, .. }
        | filament_checked::model::probabilistic::ProbForm::MeanOfFraction { bound, .. } => {
            match bound {
                filament_checked::model::probabilistic::Bound::AtLeast(_) => {
                    UnboundedObjective::Min
                }
                filament_checked::model::probabilistic::Bound::AtMost(_) => UnboundedObjective::Max,
            }
        }
        _ => return Err(fsl_replay::ProbabilityDocumentError::Unsupported),
    };
    let (values, choices) = crate::exact_probabilistic::decide_reset_process(
        &product,
        &terminal,
        objective,
        accounting::solver(accounting, limits),
        exec,
    )
    .inspect_err(|error| accounting::unbounded_stop(accounting, limits, error))
    .map_err(|_| fsl_replay::ProbabilityDocumentError::Unsupported)?;
    let initial = product
        .initial
        .first()
        .map(|(_, _, state)| state.index())
        .ok_or(fsl_replay::ProbabilityDocumentError::Malformed)?;
    let value = values
        .get(initial)
        .ok_or(fsl_replay::ProbabilityDocumentError::Malformed)
        .and_then(|value| {
            super::arithmetic::owned_copy(exec, value).map_err(|fail| match fail {
                crate::exact_probabilistic::Fail::Stopped(stop) => {
                    fsl_replay::ProbabilityDocumentError::Stopped(stop)
                }
                crate::exact_probabilistic::Fail::Kernel(_) => {
                    fsl_replay::ProbabilityDocumentError::Malformed
                }
            })
        })?;
    Ok(Some(SolvedWindowReset {
        product,
        terminal,
        values,
        choices,
        value,
    }))
}

#[implements("FR-203-AC-42", "FR-204-AC-57", "FR-621-AC-37")]
fn reset_certificate(
    system: &ModelSystem<'_>,
    solution: Option<SolvedWindowReset>,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> Result<OnEachWindowReset, fsl_replay::ProbabilityDocumentError> {
    let Some(SolvedWindowReset {
        product,
        terminal,
        values,
        choices,
        value,
    }) = solution else {
        return Ok(OnEachWindowReset {
            value: None,
            values: Vec::new(),
            policy: Vec::new(),
            ranking: Vec::new(),
        });
    };
    let mut value_rows = product
        .states
        .iter()
        .zip(&values)
        .filter_map(|(state, value)| {
            state
                .certificate_state
                .clone()
                .and_then(|key| Some((key, value)))
        })
        .map(|(key, value)| {
            let value = super::arithmetic::owned_copy(exec, value).map_err(|fail| match fail {
                crate::exact_probabilistic::Fail::Stopped(stop) => {
                    fsl_replay::ProbabilityDocumentError::Stopped(stop)
                }
                crate::exact_probabilistic::Fail::Kernel(_) => {
                    fsl_replay::ProbabilityDocumentError::Malformed
                }
            })?;
            Ok(ExactProbabilityValue { state: key, value })
        })
        .collect::<Result<Vec<_>, fsl_replay::ProbabilityDocumentError>>()?;
    value_rows.sort_by(|left, right| left.state.cmp(&right.state));

    let ids = product.ids().collect::<Vec<_>>();
    let action_groups = |index: usize| action_groups(&product, &ids, index);
    let ranks = reset_ranks(&product, &terminal, &choices, cancel)?;
    let mut policy_rows = Vec::new();
    let mut rank_rows = Vec::new();
    for state in product.ids() {
        let index = state.index();
        if terminal[index].is_some() {
            continue;
        }
        let selected = choices
            .get(index)
            .copied()
            .flatten()
            .ok_or(fsl_replay::ProbabilityDocumentError::Malformed)?;
        let key = product.states[index]
            .certificate_state
            .clone()
            .ok_or(fsl_replay::ProbabilityDocumentError::Malformed)?;
        let groups = action_groups(index);
        let (action, _) = groups
            .get(selected)
            .ok_or(fsl_replay::ProbabilityDocumentError::Malformed)?;
        let canonical = super::canonical_action(system, &product, action, exec, &|state| {
            state
                .certificate_state
                .clone()
                .ok_or(fsl_replay::ProbabilityDocumentError::Malformed)
        })?;
        let action_bytes = canonical
            .to_bytes()
            .map_err(|_| fsl_replay::ProbabilityDocumentError::Malformed)?;
        policy_rows.push(OnEachWindowResetPolicy {
            state: key.clone(),
            choice: u32::try_from(selected)
                .map_err(|_| fsl_replay::ProbabilityDocumentError::Malformed)?,
            action: action_bytes,
        });
        rank_rows.push((
            key,
            ranks[index].ok_or(fsl_replay::ProbabilityDocumentError::Malformed)?,
        ));
    }
    policy_rows.sort_by(|left, right| left.state.cmp(&right.state));
    rank_rows.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(OnEachWindowReset {
        value: Some(value),
        values: value_rows,
        policy: policy_rows,
        ranking: rank_rows,
    })
}

#[implements("FR-196-AC-16", "FR-203-AC-42", "FR-204-AC-57")]
fn ordinary_window_basis(
    roots: &[SolvedWindowRoot],
    bound: &Bound,
    exec: &ItemExec<'_>,
) -> Step<Option<ProofBasis>> {
    let mut entries = Vec::new();
    let mut worst = None;
    for root in roots {
        if root
            .activations
            .iter()
            .any(|(_, activation)| activation.post_upper.is_some())
        {
            return Ok(None);
        }
        let Some(reset) = &root.reset else {
            if !root.activations.is_empty() {
                return stop(broken());
            }
            continue;
        };
        let value = &reset.value;
        if !ordinary::holds(bound, value, exec)? {
            return Ok(None);
        }
        let replace = match worst {
            Some(previous) => {
                let order = ordinary::compare(exec, value, previous)?;
                match bound {
                    Bound::AtLeast(_) => order.is_lt(),
                    Bound::AtMost(_) => order.is_gt(),
                }
            }
            None => true,
        };
        if replace {
            worst = Some(value);
        }
        if entries.try_reserve(1).is_err() {
            return stop(EngineReport::Exact(Box::new(
                ExactReport::ResourceExhausted,
            )));
        }
        entries.push(ExactEntry {
            initial: root.initial_index,
            binding: root.witness.over.clone(),
            instance: Some(root.witness.instance.clone()),
            value: ExactOrBounds::Exact {
                value: ordinary::rational(value, exec)?,
            },
            extremum: None,
        });
    }
    Ok(Some(match worst {
        None => ProofBasis::Exhaustive,
        Some(value) => ProofBasis::ExactValue {
            value: ordinary::rational(value, exec)?,
            entries,
            reductions: Vec::new(),
        },
    }))
}

/// The sole root already activates. Its entire conditioned payoff is the
/// value of the inner window, with the same extrema and outward endpoints.
#[implements(
    "FR-197-AC-3",
    "FR-197-AC-4",
    "FR-203-AC-42",
    "FR-204-AC-57",
    "FR-204-AC-59"
)]
fn ordinary_initial_window_bounds(
    solved: &super::SolvedOnEachWindow,
    claim: fsl_replay::ClaimRef<'_>,
    instance: &filament_exact::ObjectReference,
    exec: &ItemExec<'_>,
) -> Step<Option<ProofBasis>> {
    let Some((upper, precision_bits)) = &solved.post_upper else {
        return Ok(None);
    };
    let (ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. }) = claim.form()
    else {
        return stop(broken());
    };
    let upper = upper.rational(exec).map_err(|error| {
        Box::new(match error {
            crate::exact_probabilistic::FhError::Stopped(record) => super::stopped(&record.0),
            _ => broken(),
        })
    })?;
    let lower = &solved.post_value;
    let adverse = match bound {
        Bound::AtLeast(_) => lower,
        Bound::AtMost(_) => &upper,
    };
    if !ordinary::holds(bound, adverse, exec)? {
        return Ok(None);
    }
    Ok(Some(ProofBasis::ValueBounds {
        lower: ordinary::rational(lower, exec)?,
        upper: ExactBound::Finite(ordinary::rational(&upper, exec)?),
        method: BoundsMethod::BackwardInduction {
            precision_bits: *precision_bits,
        },
        exploration: BoundsExploration::Complete,
        entries: vec![ExactEntry {
            initial: 0,
            binding: None,
            instance: Some(instance.clone()),
            value: ExactOrBounds::Bounds {
                lower: ordinary::rational(lower, exec)?,
                upper: ExactBound::Finite(ordinary::rational(&upper, exec)?),
            },
            extremum: None,
        }],
        reductions: Vec::new(),
    }))
}

#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-204-AC-57", "FR-286-AC-31", "FR-621-AC-33", "FR-621-AC-37")]
#[implements("FR-197-AC-3", "FR-197-AC-4", "FR-203-AC-42", "FR-204-AC-59")]
fn on_each_window_outcome<'a>(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &fsl_package_base::ObligationIdentity,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    document_limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &'a ItemExec<'a>,
    accounting: &mut accounting::Capture,
    delay_window: bool,
) -> Result<WindowOutcome, WindowDocumentFailure> {
    let Some(value_type) = claim.activation().value_type() else {
        return Err(WindowDocumentFailure::Document(
            fsl_replay::ProbabilityDocumentError::Unsupported,
        ));
    };
    if claim.over().is_some() {
        return Err(WindowDocumentFailure::Product(
            ProductRefusal::TimedFormShape {
                span: claim.facts().span(),
                claim: claim.claim().occurrence().cloned(),
                member: fsl_semantics::check::timed_form_member_path(claim.claim()),
            },
        ));
    }
    let filament_exact::ValueType::Reference(object) = value_type else {
        return Err(WindowDocumentFailure::Document(
            fsl_replay::ProbabilityDocumentError::Unsupported,
        ));
    };
    let instances = system
        .claim_bindings(value_type, exec.bounds(), exec.storage())
        .map_err(|error| WindowDocumentFailure::Product(ProductRefusal::not_simulated(error)))?
        .into_instances()
        .into_iter()
        .map(|instance| {
            let reference = system
                .written_reference(object.clone(), &instance, exec.bounds(), exec.storage())
                .map_err(|stop| {
                    ProductRefusal::Stopped(crate::exact_probabilistic::ProductStop::Record(
                        Box::new(stop),
                    ))
                })?
                .map_err(ProductRefusal::Internal)?;
            Ok::<_, ProductRefusal>((instance, reference))
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(WindowDocumentFailure::Product)?;
    let timed =
        fsl_eval::simulation::model::TimedSystem::new(system, &claim.subject().alias, &exec.ctx())
            .map_err(|_| {
                WindowDocumentFailure::Document(fsl_replay::ProbabilityDocumentError::Unsupported)
            })?;
    let ordinary = !exec.evidence_mode().is_checked()
        && matches!(claim.scheduler(), ProbScheduler::Workload(_))
        && claim.fairness().is_empty();
    // The reset solver can use exact digital duration payoffs from an
    // all-given subject. The producer's route reading rejects strict and
    // non-digital shapes before those payoffs can settle an ordinary result.
    let ordinary = if ordinary && delay_window {
        crate::exact_probabilistic::route::conditions(system, &timed, claim, exec)
            .map_err(|error| WindowDocumentFailure::Product(ProductRefusal::expansion(error)))?
            .is_some_and(|conditions| {
                conditions.delays == DelayClass::Given
                    && matches!(en5_admission(conditions), Admission::Digital)
            })
    } else {
        ordinary
    };
    let mut roots = Vec::new();
    let mut document_roots = Vec::new();
    let mut witness_roots = Vec::new();
    let initials = timed
        .initial(&mut exec.ctx_mut())
        .map_err(|stop| WindowDocumentFailure::Product(ProductRefusal::expansion(stop)))?;
    if ordinary && initials.is_empty() {
        return Ok(WindowOutcome::NoInitialState);
    }
    if ordinary && instances.is_empty() {
        return Ok(WindowOutcome::NoInstance);
    }
    let single_delay_root = ordinary && delay_window && initials.len() == 1 && instances.len() == 1;
    for (initial_index, initial) in initials.into_iter().enumerate() {
        let initial_index = u32::try_from(initial_index).map_err(|_| {
            WindowDocumentFailure::Document(fsl_replay::ProbabilityDocumentError::Malformed)
        })?;
        for (instance, reference) in &instances {
            if cancel.poll() {
                if let Some(cause) = cancel.tripped() {
                    return Err(WindowDocumentFailure::Document(
                        fsl_replay::ProbabilityDocumentError::Cancelled(cause),
                    ));
                }
            }
            let timed = fsl_eval::simulation::model::TimedSystem::new(
                system,
                &claim.subject().alias,
                &exec.ctx(),
            )
            .map_err(|_| {
                WindowDocumentFailure::Document(fsl_replay::ProbabilityDocumentError::Unsupported)
            })?;
            let built = crate::exact_probabilistic::build_activation_frontier(
                system,
                timed,
                claim,
                crate::exact_probabilistic::ExactProbabilityControls { limits, item: exec },
                vec![initial.clone()],
                (instance.clone(), reference.clone()),
                super::candidate::NativeProbabilityOperations,
            )
            .map_err(WindowDocumentFailure::Product)?;
            let crate::exact_probabilistic::ProbBuild::ActivationFrontier {
                product,
                roots: activations,
            } = built
            else {
                return Err(WindowDocumentFailure::Document(
                    fsl_replay::ProbabilityDocumentError::Unsupported,
                ));
            };
            let Some((_, _, initial_id)) = single_initial(&product.initial) else {
                return Err(WindowDocumentFailure::Document(
                    fsl_replay::ProbabilityDocumentError::Malformed,
                ));
            };
            let initial_key = product.states[initial_id.index()]
                .certificate_state
                .clone()
                .ok_or_else(|| {
                    WindowDocumentFailure::Document(fsl_replay::ProbabilityDocumentError::Malformed)
                })?;
            let witness = WindowWitnessRoot {
                initial: initial.discrete().clone(),
                initial_key: initial_key.clone(),
                over: None,
                instance: reference.clone(),
            };
            let mut window_activations = Vec::with_capacity(activations.len());
            let mut documents = Vec::new();
            let mut post_values = Vec::with_capacity(activations.len());
            let immediate_activation = single_delay_root
                && matches!(activations.as_slice(), [activation] if activation.id == *initial_id);
            for activation in activations {
                let timed = fsl_eval::simulation::model::TimedSystem::new(
                    system,
                    &claim.subject().alias,
                    &exec.ctx(),
                )
                .map_err(|_| {
                    WindowDocumentFailure::Document(
                        fsl_replay::ProbabilityDocumentError::Unsupported,
                    )
                })?;
                let solved = super::solve_on_each_window(
                    system,
                    timed,
                    claim,
                    limits,
                    exec,
                    activation.state,
                    (instance.clone(), reference.clone()),
                    accounting,
                )
                .map_err(WindowDocumentFailure::Document)?;
                if immediate_activation {
                    match ordinary_initial_window_bounds(&solved, claim, reference, exec) {
                        Ok(Some(basis)) => return Ok(WindowOutcome::Native(basis)),
                        Ok(None) => {}
                        Err(report) => return Ok(WindowOutcome::Stopped(report)),
                    }
                }
                let post_value = exec.copy(&solved.post_value).map_err(|fail| {
                    WindowDocumentFailure::Document(match fail {
                        crate::exact_probabilistic::Fail::Stopped(stop) => {
                            fsl_replay::ProbabilityDocumentError::Stopped(stop)
                        }
                        crate::exact_probabilistic::Fail::Kernel(_) => {
                            fsl_replay::ProbabilityDocumentError::Malformed
                        }
                    })
                })?;
                if ordinary {
                    window_activations.push((activation.key, solved));
                } else {
                    let (document, window_initial) = super::on_each_window_document(
                        solved,
                        claim,
                        item,
                        document_limits,
                        cancel,
                        exec,
                        accounting,
                    )
                    .map_err(WindowDocumentFailure::Document)?;
                    documents.push(OnEachWindowActivation {
                        key: activation.key,
                        window_initial,
                        document,
                    });
                }
                post_values.push((activation.id, post_value));
            }
            let reset = solve_window_reset(
                WindowResetBoundary {
                    prefix: &product,
                    post_values: &post_values,
                },
                claim,
                limits,
                exec,
                accounting,
            )
            .map_err(WindowDocumentFailure::Document)?;
            if ordinary {
                roots.push(SolvedWindowRoot {
                    initial_index,
                    witness,
                    activations: window_activations,
                    reset,
                });
            } else {
                let reset = reset_certificate(system, reset, cancel, exec)
                    .map_err(WindowDocumentFailure::Document)?;
                document_roots.push(window_root_document(
                    initial_index, &witness, documents, reset,
                ));
                witness_roots.push(witness);
            }
        }
    }
    if ordinary {
        let bound = match claim.form() {
            ProbForm::Probability { bound, .. } | ProbForm::MeanOfFraction { bound, .. } => bound,
            _ => {
                return Err(WindowDocumentFailure::Document(
                    fsl_replay::ProbabilityDocumentError::Unsupported,
                ));
            }
        };
        match ordinary_window_basis(&roots, bound, exec) {
            Ok(Some(basis)) => return Ok(WindowOutcome::Native(basis)),
            Ok(None) => {}
            Err(report) => return Ok(WindowOutcome::Stopped(report)),
        }
    }
    for root in roots {
        let mut activations = Vec::with_capacity(root.activations.len());
        for (key, solved) in root.activations {
            let (document, window_initial) = super::on_each_window_document(
                solved,
                claim,
                item,
                document_limits,
                cancel,
                exec,
                accounting,
            )
            .map_err(WindowDocumentFailure::Document)?;
            activations.push(OnEachWindowActivation {
                key,
                window_initial,
                document,
            });
        }
        let reset = reset_certificate(system, root.reset, cancel, exec)
            .map_err(WindowDocumentFailure::Document)?;
        document_roots.push(window_root_document(
            root.initial_index,
            &root.witness,
            activations,
            reset,
        ));
        witness_roots.push(root.witness);
    }
    let bytes = fsl_replay::write_on_each_window_document(
        &OnEachWindowDocument {
            identity: item.clone(),
            roots: document_roots,
        },
        accounting::document(accounting, document_limits),
        cancel,
    )
    .map_err(WindowDocumentFailure::Document)?;
    Ok(WindowOutcome::Document(WindowDocument {
        bytes,
        roots: witness_roots,
    }))
}

#[implements("FR-203-AC-42", "FR-204-AC-57")]
fn window_root_document(
    initial_index: u32,
    root: &WindowWitnessRoot,
    activations: Vec<OnEachWindowActivation>,
    reset: OnEachWindowReset,
) -> OnEachWindowRoot {
    OnEachWindowRoot {
        initial_index,
        initial: root.initial_key.clone(),
        over: root.over.clone(),
        instance: root.instance.clone(),
        activations,
        reset,
    }
}

/// An `on each` claim requested with statistical evidence: `no-instance`
/// over an empty instance set, and otherwise `unsupported` at FR-875's
/// profile boundary, which admits only exact evidence.
pub(in crate::analyze) fn statistical(
    read: OnEachRead,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match read {
        OnEachRead::NoInitialState => EngineReport::Exact(Box::new(ExactReport::NoInitialState)),
        OnEachRead::NoInstance => EngineReport::Exact(Box::new(ExactReport::NoInstance)),
        OnEachRead::Unimplemented => super::not_yet(NOT_YET),
        OnEachRead::Cancelled(cause) => {
            settled(ExactProbBuildIssue::Cancelled(cause), subject, exec)
        }
        OnEachRead::Admission(failure) => {
            build_refusal(ProductRefusal::admission(*failure), subject, exec)
        }
        OnEachRead::Document(error) => instance_failure(error, subject, exec),
    }
}

/// How reading a statistical item's instance set fails. A statistical
/// request carries no exact product limits, and the read builds no product
/// graph, so a state or edge limit cannot be reached: one reported here is a
/// broken invariant, never a limit the request did not set.
fn instance_failure(
    error: fsl_replay::ProbabilityDocumentError,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    use fsl_replay::{ExactProbabilityGraphError as Graph, ProbabilityDocumentError as Document};
    match error {
        Document::Graph(Graph::Cancelled(cause)) => {
            settled(ExactProbBuildIssue::Cancelled(cause), subject, exec)
        }
        Document::Graph(Graph::RequiresBound) => EngineReport::Refused(Refusal::RequiresBound),
        Document::Graph(Graph::ExtentLimit) => EngineReport::Refused(Refusal::Incomplete(
            fsl_replay::IncompleteCause::ResourceExhausted,
        )),
        Document::Graph(Graph::NoInitialState) => {
            EngineReport::Exact(Box::new(ExactReport::NoInitialState))
        }
        Document::Graph(Graph::NoInstance) => {
            EngineReport::Exact(Box::new(ExactReport::NoInstance))
        }
        Document::Graph(Graph::UnsupportedBinding) | Document::Unsupported => {
            super::not_yet(NOT_YET)
        }
        Document::Graph(Graph::ExpansionRefused) => broken(),
        Document::Graph(Graph::ConflictingIdentity) => EngineReport::Refused(
            Refusal::InvalidRequest(filament_semantic_value::catalog::CatalogCode::new(
                "invalid_runtime_input",
                "conflicting-identity",
            )),
        ),
        Document::Graph(_) => broken(),
        error => document_failure(error, subject, exec),
    }
}

/// How a failed on-each run settles: the graph and budget causes as every
/// exact route settles them (FR-741 Budgets), an undefined guard or target
/// read as an item this route does not yet refute by undefined path, and the
/// rest through the shared document failures.
#[implements("FR-281-AC-11")]
fn failure(
    error: fsl_replay::ProbabilityDocumentError,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    subject: SubjectLimits<'_>,
    exec: &ItemExec<'_>,
) -> EngineReport {
    match error {
        fsl_replay::ProbabilityDocumentError::Graph(error) => {
            super::graph_failure_at_claim(error, limits, subject, None, exec)
        }
        // The reset-construction optimum, a cyclic phase graph, a form other than
        // unbounded `eventually`, a timed claim and a fairness set are not built.
        fsl_replay::ProbabilityDocumentError::Unsupported => super::not_yet(NOT_YET),
        fsl_replay::ProbabilityDocumentError::UndefinedPredicate(_) => broken(),
        error => document_failure(error, subject, exec),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze::items::{BROKEN, NOT_YET};
    use crate::analyze::Refusal;
    use ix_trace_rs::trace;

    /// FR-203-AC-29: the producer's reset-process rank fixpoint. Over a chain
    /// of six states, each with one step to the next and the last terminal,
    /// the ranks are 5, 4, 3, 2, 1, 0.
    #[trace("FR-203-AC-29")]
    #[test]
    fn the_reset_rank_fixpoint_ranks_a_chain_by_its_distance_to_the_terminal() {
        use crate::exact_probabilistic::{
            ProbEdge, ProbKey, ProbProduct, ProductAction, ProductKind,
        };
        let key = |model: u8| ProbKey {
            binding: None,
            activation_binding: None,
            model: vec![model],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
        };
        let cancel = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let mut product = ProbProduct {
            states: (0..6).map(key).collect(),
            kind: ProductKind::Mdp,
            edges: Vec::new(),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: vec![Vec::new(); 6],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let ids = product.ids().collect::<Vec<_>>();
        product.edges = (0..5)
            .map(|index| ProbEdge {
                from: ids[index],
                choice: ProductAction::UnitDelay,
                action: None,
                draw: None,
                to: ids[index + 1],
                probability: match exec.integer(1) {
                    Ok(value) => value,
                    Err(stop) => std::panic::panic_any(stop),
                },
                elapsed: match exec.integer(0) {
                    Ok(value) => value,
                    Err(stop) => std::panic::panic_any(stop),
                },
                rewards: match exec.boxed(Vec::new()) {
                    Ok(value) => value,
                    Err(stop) => std::panic::panic_any(stop),
                },
            })
            .collect();
        let terminal = (0..6)
            .map(|index| (index == 5).then_some(()))
            .collect::<Vec<_>>();
        let choices = (0..6)
            .map(|index| (index < 5).then_some(0))
            .collect::<Vec<_>>();
        let ranks = super::reset_ranks(&product, &terminal, &choices, &cancel)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(
            ranks,
            vec![Some(5), Some(4), Some(3), Some(2), Some(1), Some(0)]
        );
    }

    /// QSL-2850 FR-281 "Engine refusals": the product build reports a first
    /// undefined read itself, so one the checker finds afterwards is a
    /// disagreement (a fault); a form the route does not build stays unbuilt.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn an_undefined_read_after_a_clean_build_is_a_fault_not_an_unbuilt_form() {
        let cancel = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: exec.bounds().limits(),
        };
        let limits = crate::exact_probabilistic::ExactProbLimits::default();
        let undefined = fsl_replay::ProbabilityDocumentError::UndefinedPredicate(
            fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
        );
        assert!(matches!(
            failure(undefined, &limits, subject, &exec),
            EngineReport::Refused(Refusal::Failed(code)) if code == BROKEN
        ));
        assert!(matches!(
            failure(
                fsl_replay::ProbabilityDocumentError::Unsupported,
                &limits,
                subject,
                &exec,
            ),
            EngineReport::Refused(Refusal::Unsupported(code)) if code == NOT_YET
        ));
    }

    #[trace("FR-281-AC-11")]
    #[test]
    fn graph_identity_conflict_keeps_its_invalid_request_reason() {
        let cancel = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = crate::exact_probabilistic::ItemExec::new(root.exec(), u64::MAX);
        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: exec.bounds().limits(),
        };
        let report = instance_failure(
            fsl_replay::ProbabilityDocumentError::Graph(
                fsl_replay::ExactProbabilityGraphError::ConflictingIdentity,
            ),
            subject,
            &exec,
        );
        assert!(matches!(
            report,
            EngineReport::Refused(Refusal::InvalidRequest(code))
                if code.to_string() == "invalid_runtime_input/conflicting-identity"
        ));
    }
}
