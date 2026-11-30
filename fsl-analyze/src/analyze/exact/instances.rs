// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-875: an `on each` probabilistic claim settled one instance at a time.
//!
//! The producer's own `on each` settlement (`super::on_each`) writes the
//! per-instance FR-201 `conditional` ratio certificate or the instance
//! refutation witness; this adapter runs it under the item's limits and
//! settles through the same checked-report and replayed-refutation path as
//! every exact item, the checker reading each with its own code.

use filament_exact::Cancel;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::statistical::{OnEachRead, SubjectLimits};
use fsl_replay::{
    ExactProbBuildIssue, ExactProbabilityCertificate, ExactProbabilityValue,
    OnEachWindowActivation, OnEachWindowDocument, OnEachWindowRoot, ProbabilisticCounterexample,
    ProbabilityDocumentLimits, ProbabilitySubsystemCertificate, ProbabilityWitnessReplay,
};

use super::on_each::{on_each_outcome, OnEach};
use ix_trace_rs::implements;

use super::{
    broken, build_refusal, check_subject, checked_report, document_failure, finish_replay,
    graph_failure, settled, EngineReport, ExactReport, ProductRefusal, ProductRequest, Refusal,
};

#[implements("FR-203-AC-29", "FR-203-AC-30", "FR-203-AC-31", "FR-203-AC-32")]
pub(super) fn run(
    request: ProductRequest<'_>,
    cancel: &Cancel,
    tamper_witness: Option<&dyn Fn(&mut ProbabilisticCounterexample)>,
) -> EngineReport {
    let claim = request.claim;
    let simulation = request.subject.simulation.clone();
    let source_probabilistic = simulation.input.source_probabilistic;
    let limits = request.limits;
    let work = filament_exact::WorkScope::new(simulation.meter);
    let meter = simulation.meter;
    let subject = SubjectLimits {
        expansion: simulation.expansion,
        meter: &meter,
    };
    let document_limits = ProbabilityDocumentLimits::for_exact(&limits, meter);
    let item = match super::claim_subject::claim_identity(claim) {
        Ok(item) => item,
        Err(error) => return graph_failure(error, &limits, subject),
    };
    let checker = check_subject(&simulation, cancel);
    let admitted = ModelSystem::new_with_cancel(simulation, cancel);
    if let Some(cause) = cancel.tripped() {
        return settled(&ExactProbBuildIssue::Cancelled(cause), subject);
    }
    let system = match admitted {
        Ok(system) => system,
        Err(failure) => return build_refusal(ProductRefusal::Admission(failure), subject),
    };
    let checker = match checker {
        Some(Ok(checker)) => checker,
        Some(Err(failure)) => return build_refusal(ProductRefusal::Admission(failure), subject),
        None => return broken(),
    };
    let Some(source_probabilistic) = source_probabilistic else {
        return broken();
    };
    let claims = source_probabilistic.claims();
    if crate::exact_probabilistic::is_window_claim(claim) {
        let generated = match on_each_window_document(
            &system,
            claim,
            &item,
            &limits,
            document_limits,
            cancel,
        ) {
            Ok(document) => document,
            Err(WindowDocumentFailure::Product(refusal)) => {
                return build_refusal(refusal, subject);
            }
            Err(WindowDocumentFailure::Document(error)) => {
                return failure(error, &limits, subject);
            }
        };
        let checked = checker.check_document_as_with_work_scope(
            claims,
            &item,
            &generated.bytes,
            fsl_replay::CertificateRole::Claim,
            document_limits,
            cancel,
            &work,
        );
        let certificate = match &checked {
            Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(accepted)) => {
                accepted.certificate().clone()
            }
            _ => ExactProbabilityCertificate { values: Vec::new() },
        };
        if let Ok(fsl_replay::ExactProbabilityCertificateCheck::Rejected(rejection)) = &checked {
            if rejection.rule == fsl_replay::ProbabilityCertificateRule::ThresholdMissed {
                let rejected_initial = match &rejection.at {
                    fsl_replay::ProbabilityCertificateLocus::ProductState(key) => Some(key),
                    _ => None,
                };
                let subsystem = match ProbabilitySubsystemCertificate::from_bytes(
                    &generated.bytes,
                    document_limits,
                    cancel,
                ) {
                    Ok(subsystem) => subsystem,
                    Err(error) => return failure(error, &limits, subject),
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
                    match checker.replay_on_each_witness_with_work_scope(
                        claims,
                        &item,
                        &witness,
                        document_limits,
                        limits.max_witness_paths,
                        cancel,
                        Some(&work),
                    ) {
                        Ok(replayed @ ProbabilityWitnessReplay::Reproduced(_)) => {
                            return finish_replay(
                                Ok(replayed),
                                claim,
                                &system,
                                &witness,
                                &[],
                                &limits,
                                subject,
                            );
                        }
                        Ok(ProbabilityWitnessReplay::Parity) => {}
                        Err(fsl_replay::ProbabilityDocumentError::Unsupported) => {
                            return super::not_yet();
                        }
                        Err(error) => return failure(error, &limits, subject),
                    }
                }
            }
        }
        return checked_report(checked, certificate, None, None, subject);
    }
    let outcome = match on_each_outcome(
        &system,
        claim,
        &item,
        document_limits,
        limits.max_witness_paths,
        cancel,
        &work,
    ) {
        Ok(outcome) => outcome,
        Err(error) => return failure(error, &limits, subject),
    };
    match outcome {
        OnEach::NoInitialState => EngineReport::Exact(Box::new(ExactReport::NoInitialState)),
        OnEach::NoInstance => EngineReport::Exact(Box::new(ExactReport::NoInstance)),
        OnEach::Holds { document } => {
            let checked = checker.check_document_as_with_work_scope(
                claims,
                &item,
                &document,
                fsl_replay::CertificateRole::Claim,
                document_limits,
                cancel,
                &work,
            );
            let certificate = match &checked {
                Ok(fsl_replay::ExactProbabilityCertificateCheck::Accepted(accepted)) => {
                    accepted.certificate().clone()
                }
                _ => ExactProbabilityCertificate { values: Vec::new() },
            };
            checked_report(checked, certificate, None, None, subject)
        }
        OnEach::Fails { evidence } => {
            let mut witness = *evidence;
            if let Some(tamper) = tamper_witness {
                tamper(&mut witness);
            }
            let replayed = match checker.replay_on_each_witness_with_work_scope(
                claims,
                &item,
                &witness,
                document_limits,
                limits.max_witness_paths,
                cancel,
                Some(&work),
            ) {
                Ok(replayed) => replayed,
                Err(fsl_replay::ProbabilityDocumentError::Unsupported) => return super::not_yet(),
                Err(error) => return failure(error, &limits, subject),
            };
            finish_replay(
                Ok(replayed),
                claim,
                &system,
                &witness,
                &[],
                &limits,
                subject,
            )
        }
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

#[allow(clippy::too_many_arguments)]
fn on_each_window_document(
    system: &ModelSystem<'_>,
    claim: &fsl_semantics::check::CheckedProbabilisticClaim,
    item: &fsl_package::ObligationIdentity,
    limits: &crate::exact_probabilistic::ExactProbLimits,
    document_limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<WindowDocument, WindowDocumentFailure> {
    let fsl_semantics::check::ClaimActivation::Each { value_type, .. } = &claim.activation else {
        return Err(WindowDocumentFailure::Document(
            fsl_replay::ProbabilityDocumentError::Unsupported,
        ));
    };
    if claim.over.is_some() {
        return Err(WindowDocumentFailure::Product(
            ProductRefusal::TimedFormShape {
                span: claim.span,
                claim: claim.occurrence().cloned(),
                member: claim.timed_form_member_path(),
            },
        ));
    }
    let filament_exact::ValueType::Reference(object) = &**value_type else {
        return Err(WindowDocumentFailure::Document(
            fsl_replay::ProbabilityDocumentError::Unsupported,
        ));
    };
    let instances = system
        .claim_bindings(value_type)
        .map_err(|error| WindowDocumentFailure::Product(ProductRefusal::NotSimulated(error)))?
        .into_instances()
        .into_iter()
        .map(|instance| {
            let reference = system
                .written_reference(object.clone(), &instance)
                .map_err(ProductRefusal::Internal)?;
            Ok::<_, ProductRefusal>((instance, reference))
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(WindowDocumentFailure::Product)?;
    let timed = fsl_eval::simulation::model::TimedSystem::new(system, &claim.subject.alias)
        .map_err(|_| {
            WindowDocumentFailure::Document(fsl_replay::ProbabilityDocumentError::Unsupported)
        })?;
    let mut roots = Vec::new();
    let mut witness_roots = Vec::new();
    for (initial_index, initial) in timed.initial().into_iter().enumerate() {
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
            let timed = fsl_eval::simulation::model::TimedSystem::new(system, &claim.subject.alias)
                .map_err(|_| {
                    WindowDocumentFailure::Document(
                        fsl_replay::ProbabilityDocumentError::Unsupported,
                    )
                })?;
            let built = crate::exact_probabilistic::build_activation_frontier(
                system,
                timed,
                claim,
                limits,
                cancel,
                vec![initial.clone()],
                (instance.clone(), reference.clone()),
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
            let [(_, _, initial_id)] = product.initial.as_slice() else {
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
            witness_roots.push(WindowWitnessRoot {
                initial: initial.discrete().clone(),
                initial_key: initial_key.clone(),
                over: None,
                instance: reference.clone(),
            });
            let mut window_activations = Vec::with_capacity(activations.len());
            for activation in activations {
                let mut target = vec![false; product.states.len()];
                *target.get_mut(activation.id.index()).ok_or_else(|| {
                    WindowDocumentFailure::Document(fsl_replay::ProbabilityDocumentError::Malformed)
                })? = true;
                let solved = crate::exact_probabilistic::decide_reachability(
                    &product,
                    &target,
                    crate::exact_probabilistic::UnboundedObjective::Max,
                    limits,
                    cancel,
                )
                .map_err(|_| {
                    WindowDocumentFailure::Document(
                        fsl_replay::ProbabilityDocumentError::Unsupported,
                    )
                })?;
                let mass_values = product
                    .states
                    .iter()
                    .zip(solved.values)
                    .filter_map(|(state, value)| {
                        let key = state.certificate_state.clone()?;
                        match value {
                            crate::exact_probabilistic::ExtRational::Finite(value) => {
                                Some(Ok(ExactProbabilityValue { state: key, value }))
                            }
                            crate::exact_probabilistic::ExtRational::PlusInfinity => {
                                Some(Err(WindowDocumentFailure::Document(
                                    fsl_replay::ProbabilityDocumentError::Malformed,
                                )))
                            }
                        }
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let timed =
                    fsl_eval::simulation::model::TimedSystem::new(system, &claim.subject.alias)
                        .map_err(|_| {
                            WindowDocumentFailure::Document(
                                fsl_replay::ProbabilityDocumentError::Unsupported,
                            )
                        })?;
                let (document, window_initial) = super::on_each_window_document(
                    system,
                    timed,
                    claim,
                    item,
                    limits,
                    document_limits,
                    cancel,
                    activation.state,
                    (instance.clone(), reference.clone()),
                )
                .map_err(WindowDocumentFailure::Document)?;
                window_activations.push(OnEachWindowActivation {
                    key: activation.key,
                    window_initial,
                    mass_values,
                    document,
                });
            }
            roots.push(OnEachWindowRoot {
                initial_index,
                initial: initial_key,
                over: None,
                instance: reference.clone(),
                activations: window_activations,
            });
        }
    }
    let bytes = fsl_replay::write_on_each_window_document(
        &OnEachWindowDocument {
            identity: item.clone(),
            roots,
        },
        document_limits,
        cancel,
    )
    .map_err(WindowDocumentFailure::Document)?;
    Ok(WindowDocument {
        bytes,
        roots: witness_roots,
    })
}

/// An `on each` claim requested with statistical evidence: `no-instance`
/// over an empty instance set, and otherwise `unsupported` at FR-875's
/// profile boundary, which admits only exact evidence.
pub(in crate::analyze) fn statistical(
    read: OnEachRead,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    match read {
        OnEachRead::NoInitialState => EngineReport::Exact(Box::new(ExactReport::NoInitialState)),
        OnEachRead::NoInstance => EngineReport::Exact(Box::new(ExactReport::NoInstance)),
        OnEachRead::Unimplemented => super::not_yet(),
        OnEachRead::Cancelled(cause) => settled(&ExactProbBuildIssue::Cancelled(cause), subject),
        OnEachRead::Admission(failure) => {
            build_refusal(ProductRefusal::Admission(*failure), subject)
        }
        OnEachRead::Document(error) => instance_failure(error, subject),
    }
}

/// How reading a statistical item's instance set fails. A statistical
/// request carries no exact product limits, and the read builds no product
/// graph, so a state or edge limit cannot be reached: one reported here is a
/// broken invariant, never a limit the request did not set.
fn instance_failure(
    error: fsl_replay::ProbabilityDocumentError,
    subject: SubjectLimits<'_>,
) -> EngineReport {
    use fsl_replay::{ExactProbabilityGraphError as Graph, ProbabilityDocumentError as Document};
    match error {
        Document::Graph(Graph::Cancelled(cause)) => {
            settled(&ExactProbBuildIssue::Cancelled(cause), subject)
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
        Document::Graph(
            Graph::UnsupportedBinding | Graph::ExpansionRefused | Graph::ConflictingIdentity,
        )
        | Document::Unsupported => super::not_yet(),
        Document::Graph(_) => broken(),
        error => document_failure(error, subject),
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
) -> EngineReport {
    match error {
        fsl_replay::ProbabilityDocumentError::Graph(error) => graph_failure(error, limits, subject),
        // The reset-construction optimum, a cyclic phase graph, a form other than
        // unbounded `eventually`, a timed claim and a fairness set are not built.
        fsl_replay::ProbabilityDocumentError::Unsupported => super::not_yet(),
        fsl_replay::ProbabilityDocumentError::UndefinedPredicate(_) => broken(),
        error => document_failure(error, subject),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::analyze::items::{BROKEN, NOT_YET};
    use crate::analyze::Refusal;
    use ix_trace_rs::trace;

    /// QSL-2850 FR-281 "Engine refusals": the product build reports a first
    /// undefined read itself, so one the checker finds afterwards is a
    /// disagreement (a fault); a form the route does not build stays unbuilt.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn an_undefined_read_after_a_clean_build_is_a_fault_not_an_unbuilt_form() {
        let meter = fsl_replay::AccountingLimits::default().0;
        let subject = SubjectLimits {
            expansion: fsl_eval::simulation::model::ExpansionLimits { max_candidates: 1 },
            meter: &meter,
        };
        let limits = crate::exact_probabilistic::ExactProbLimits::default();
        let undefined = fsl_replay::ProbabilityDocumentError::UndefinedPredicate(
            fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
        );
        assert!(matches!(
            failure(undefined, &limits, subject),
            EngineReport::Refused(Refusal::Failed(code)) if code == BROKEN
        ));
        assert!(matches!(
            failure(fsl_replay::ProbabilityDocumentError::Unsupported, &limits, subject),
            EngineReport::Refused(Refusal::Unsupported(code)) if code == NOT_YET
        ));
    }
}
