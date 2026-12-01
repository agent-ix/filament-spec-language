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
    ExactProbBuildIssue, ExactProbabilityCertificate, OnEachOutcome, ProbabilisticCounterexample,
    ProbabilityCheckSubject, ProbabilityDocumentLimits, ProbabilityUndefinedWitness,
};

use ix_trace_rs::implements;

use super::{
    broken, build_refusal, check_subject, checked_report, document_failure, finish_replay,
    graph_failure, settled, EngineReport, ExactReport, ProductRefusal, ProductRequest, Refusal,
};

#[implements(
    "FR-203-AC-29",
    "FR-203-AC-30",
    "FR-203-AC-31",
    "FR-203-AC-32",
    "FR-875-AC-9",
    "FR-875-AC-10"
)]
#[implements("FR-204-AC-46")]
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
    if matches!(
        &claim.form,
        fsl_semantics::check::ProbForm::LongRunFraction {
            weight: Some(fsl_semantics::check::Weighting::Delay),
            ..
        }
    ) {
        return match super::on_each_instancing::on_each_has_instance(&system, claim, cancel) {
            Ok(super::on_each_instancing::OnEachInstances::NoInitialState) => {
                EngineReport::Exact(Box::new(ExactReport::NoInitialState))
            }
            Ok(super::on_each_instancing::OnEachInstances::NoInstance) => {
                EngineReport::Exact(Box::new(ExactReport::NoInstance))
            }
            Ok(super::on_each_instancing::OnEachInstances::Some) => {
                super::reset_long_run::unavailable(subject)
            }
            Err(error) => failure(error, &limits, subject),
        };
    }
    let checker = match checker {
        Some(Ok(checker)) => checker,
        Some(Err(failure)) => return build_refusal(ProductRefusal::Admission(failure), subject),
        None => return broken(),
    };
    let Some(source_probabilistic) = source_probabilistic else {
        return broken();
    };
    let claims = source_probabilistic.claims();
    let outcome = match checker.on_each_outcome_with_work_scope(
        claims,
        &item,
        document_limits,
        limits.max_witness_paths,
        cancel,
        Some(&work),
    ) {
        Ok(outcome) => outcome,
        Err(error) => return failure(error, &limits, subject),
    };
    match outcome {
        OnEachOutcome::NoInitialState => EngineReport::Exact(Box::new(ExactReport::NoInitialState)),
        OnEachOutcome::NoInstance => EngineReport::Exact(Box::new(ExactReport::NoInstance)),
        OnEachOutcome::Holds { document } => {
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
        OnEachOutcome::Fails { evidence } => {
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
        OnEachOutcome::Undefined { evidence } => finish_undefined(UndefinedWitnessContext {
            checker: &checker,
            system: &system,
            claim,
            witness: &evidence,
            limits: &limits,
            cancel,
            subject,
            work: &work,
        }),
    }
}

struct UndefinedWitnessContext<'context, 'subject> {
    checker: &'context ProbabilityCheckSubject<'subject>,
    system: &'context ModelSystem<'subject>,
    claim: &'context fsl_semantics::check::CheckedProbabilisticClaim,
    witness: &'context ProbabilityUndefinedWitness,
    limits: &'context crate::exact_probabilistic::ExactProbLimits,
    cancel: &'context Cancel,
    subject: SubjectLimits<'subject>,
    work: &'context filament_exact::WorkScope,
}

#[implements("FR-875-AC-9", "FR-875-AC-10")]
fn finish_undefined(context: UndefinedWitnessContext<'_, '_>) -> EngineReport {
    let UndefinedWitnessContext {
        checker,
        system,
        claim,
        witness,
        limits,
        cancel,
        subject,
        work,
    } = context;
    let replayed = checker.replay_undefined_with_work_scope(
        &witness.path.item,
        witness,
        limits,
        cancel,
        Some(work),
    );
    match replayed {
        Ok(fsl_replay::ProbabilityWitnessReplay::Reproduced(token)) => {
            let Some(bound) = fsl_replay::shared_wire::ProbabilisticBound::of_claim(&claim.form)
            else {
                return super::not_yet();
            };
            let Some(occurrence) = claim.occurrence() else {
                return broken();
            };
            let input = system.input();
            let value_schema = fsl_replay::ProbabilisticValueSchema::new(
                input.types,
                input.variant_types,
                input.enums,
            );
            let value_schema = match input.enum_members {
                Some(enum_members) => value_schema.with_enum_members(enum_members),
                None => value_schema,
            };
            let wire = fsl_replay::probabilistic_undefined_wire(
                witness,
                occurrence,
                &bound,
                &value_schema,
                &|state| {
                    system
                        .state_key(
                            state,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        )
                        .ok()
                        .map(|(_, key)| key)
                },
                &[],
            );
            match wire {
                Ok(wire) => {
                    EngineReport::Exact(Box::new(ExactReport::Refuted(token, Box::new(Ok(wire)))))
                }
                Err(_) => broken(),
            }
        }
        Ok(fsl_replay::ProbabilityWitnessReplay::Parity) => {
            EngineReport::Exact(Box::new(ExactReport::ReplayParity))
        }
        Err(error) => super::undefined::failure(error, subject, limits, None),
    }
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
