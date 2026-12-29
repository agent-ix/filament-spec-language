// SPDX-License-Identifier: AGPL-3.0-or-later
//! Hyperproperty command items over the request's admitted model subject
//! (FR-631, FR-640-AC-12): one EN-1 run of the clause, settled through the
//! replay gate.

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::CheckedStepMatch;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    CheckedHyperLetters, ExpansionLimits, ModelSimulationRequest, ModelSystem,
};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::RequestIndex;
use fsl_replay::outcome::accounting::{AccountingError, AccountingSettlement, ItemAccounting};
use fsl_replay::{
    settle_hyper_check, settle_hyper_check_unchecked, BoundCovers, HyperOutcome,
    HyperReplayRequest, IncompleteCause, InconclusiveCause, RunStats, UndecidedCause,
};
use fsl_route::Mode;
use ix_trace_rs::implements;

use super::instance_records::{single_existential_item, undecided};
use super::items::{admission, model_refusal, BROKEN};
use super::{AnalyzeItem, AnalyzeLimits, EngineReport, Refusal, SubjectBinding, TemporalItem};
use crate::model_check::{
    alias_provisions, alias_system, check_hyper_capturing_reductions, manifest, HyperCheckRequest,
    ModelRelationOutcome, ModelRelationRefusal, ModelRelationStats,
};

pub(super) type AccountingCapture = Result<ItemAccounting, AccountingError>;

pub(super) fn search_parameters(
    accounting: &mut AccountingCapture,
    simulation: &ModelSimulationRequest<'_>,
    constraint: Option<&str>,
) {
    super::accounting::update(accounting, |core| {
        core.set_limit("max_candidates", simulation.limits.expansion.max_candidates)?;
        if let Some(constraint) = constraint.and_then(|name| simulation.input.constraint_node(name))
        {
            core.set_constraint(fsl_package::wire_id::structural_id(&constraint))?;
        }
        Ok(())
    });
}

/// The item that runs the checked hyper clause `key` names, or none when the
/// occurrence names no hyper clause. Every alias ranges over the one admitted
/// request subject: its populations carry each model's objects, and each
/// object parameter names its own model's population.
#[implements("FR-621-AC-37")]
#[implements("FR-255-AC-1")]
#[implements("FR-255-AC-49")]
pub(super) fn hyper_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a super::SourceProvision,
    key: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    evidence_mode: EvidenceMode,
) -> Option<AnalyzeItem<'a>> {
    let clause = analysis
        .package
        .checked()
        .hyper_clauses()
        .iter()
        .find(|clause| clause.occurrence() == Some(key))?;
    let package = analysis.package;
    let input = analysis.model.clone();
    let binding = binding.clone();
    let form = form.clone();
    let replay_claim = key.clone();
    Some(
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            Some(DeclarationFamily::TemporalTrace),
            Mode::Bounded,
            manifest::BACKEND_ID,
            move |cancel: &Cancel, _engine, _claim, _diagnostic, output_admission| {
                let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
                let root = limits.route_root(cancel);
                let mut exec = root.exec();
                let report = (|| {
                    let evaluator_clause = clause;
                    let simulation = ModelSimulationRequest {
                        input: input.clone().with_session_limits(limits.evaluation),
                        packages: binding.packages,
                        snapshots: binding.snapshots,
                        initial: binding.initial.clone(),
                        universes: binding.universes.clone(),
                        limits: fsl_eval::simulation::model::SubjectRunLimits {
                            normalization: limits.subject.normalization,
                            observation: limits.subject.observation,
                            expansion: ExpansionLimits {
                                max_candidates: form.max_candidates,
                            },
                            emit: limits.subject.emit,
                        },
                    };
                    // One system per alias, over its own model (FR-173 "Event-position
                    // form": a trace is read over its own model), and the system of each
                    // trace variable out of them, in quantifier order.
                    let provisions = alias_provisions(&simulation, clause);
                    let mut owned = Vec::with_capacity(clause.identity().aliases().len());
                    for (index, alias) in clause.identity().aliases().iter().enumerate() {
                        let provision = provisions.get(index).and_then(Option::as_ref);
                        match alias_system(&simulation, provision, alias.as_str(), &mut exec) {
                            Ok(system) => owned.push(system),
                            Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                        }
                    }
                    let slot_of = |name: &str| {
                        clause
                            .identity()
                            .aliases()
                            .iter()
                            .position(|alias| alias.as_str() == name)
                    };
                    let mut systems = Vec::with_capacity(clause.quantifiers().len());
                    for quantifier in clause.quantifiers() {
                        match slot_of(quantifier.model_alias()).and_then(|slot| owned.get(slot)) {
                            Some(system) => systems.push(system),
                            None => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                        }
                    }
                    let letters = match CheckedHyperLetters::for_evaluator(
                        input.evaluator,
                        evaluator_clause,
                        systems.clone(),
                        &exec,
                    ) {
                        Ok(letters) => letters,
                        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
                            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                                stop,
                            )))
                        }
                        Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                    };
                    let matcher =
                        CheckedStepMatch::for_evaluator(input.evaluator, evaluator_clause);
                    // An HP-5 clause is decided by its own engine: lasso-and-product
                    // closure, or closed finite executions under the event-position
                    // profile (FR-173).
                    if matches!(
                        clause.form(),
                        Some(filament_checked::model::hyper::HyperForm::SingleExistential)
                    ) {
                        let Some(system) = owned.first() else {
                            return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                        };
                        let mut alone = simulation.clone();
                        if let Some(provision) = provisions.first().and_then(Option::as_ref) {
                            alone.snapshots = provision;
                        }
                        return single(
                            package,
                            (clause, evaluator_clause),
                            alone,
                            system,
                            &letters,
                            SingleControl {
                                form: &form,
                                evidence_mode,
                                limits,
                                cancel,
                                exec: &mut exec,
                                provision,
                                binding: &binding,
                                accounting: &mut accounting,
                            },
                            output_admission,
                        );
                    }
                    let retained = limits.engines.item_budget(cancel);
                    search_parameters(
                        &mut accounting,
                        &simulation,
                        form.reductions.constraint.as_deref(),
                    );
                    let used_reductions = std::cell::Cell::new(false);
                    let search = limits.effective_model_check_search();
                    let outcome = match check_hyper_capturing_reductions(
                        HyperCheckRequest {
                            fingerprint: search.fingerprint,
                            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
                            clause,
                            evaluator_clause,
                            subjects: clause
                                .identity()
                                .aliases()
                                .iter()
                                .map(|_| ModelSubject {
                                    simulation: simulation.clone(),
                                    proof_bounds: Vec::new(),
                                })
                                .collect(),
                            letters: &letters,
                            matcher: &matcher,
                            limits: form.limits,
                            max_depth: form.max_depth,
                            reductions: form.reductions.clone(),
                            retained: Some(&retained),
                        },
                        evidence_mode,
                        &used_reductions,
                        &mut accounting,
                        &mut exec,
                    ) {
                        Ok(outcome) => outcome,
                        Err(refusal) => {
                            return Ok(EngineReport::Refused(model_refusal(refusal, &exec)))
                        }
                    };
                    let needs_confirmation = search.fingerprint.is_some()
                        && matches!(outcome, HyperOutcome::Violated { .. });
                    let settled = if evidence_mode.is_checked() || needs_confirmation {
                        // Check the certificate over each alias's original model.
                        let mut subjects = Vec::with_capacity(clause.identity().aliases().len());
                        for slot in 0..clause.identity().aliases().len() {
                            let proof_bounds = match form
                                .proof_bounds
                                .iter()
                                .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
                                .collect::<Result<Vec<_>, _>>()
                            {
                                Ok(bounds) => bounds,
                                Err(stop) => {
                                    return Ok(EngineReport::Refused(
                                        super::items::kernel_stop_refusal(stop),
                                    ));
                                }
                            };
                            let mut simulation = simulation.clone();
                            if let Some(provision) = provisions.get(slot).and_then(Option::as_ref) {
                                simulation.snapshots = provision;
                            }
                            subjects.push(ModelSubject {
                                simulation,
                                proof_bounds,
                            });
                        }
                        let certificate = fsl_replay::ProductClosureRequest {
                            subject: fsl_replay::CheckedProductSubject {
                                subjects: match checked_hyper_subjects(&subjects, &exec) {
                                    Ok(subjects) => subjects,
                                    Err(_) => {
                                        return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)))
                                    }
                                },
                                claim: replay_claim.clone(),
                                position_limit: crate::plan::MODEL_BASED_POSITIONS,
                            },
                        };
                        let selected_instance = match &outcome {
                            fsl_replay::HyperOutcome::Violated { counterexample, .. } => {
                                counterexample.instance.clone()
                            }
                            _ => Vec::new(),
                        };
                        settle_hyper_check(
                            outcome,
                            &fsl_replay::HyperSettlementRequest {
                                limits: form.limits,
                                requested: &form.requested_limits,
                                replay: HyperReplayRequest {
                                    subject: certificate.subject,
                                    instance: selected_instance,
                                    meter: limits.value,
                                    max_witness_set: form.limits.max_witness_set,
                                    identity: form.limits.identity,
                                    max_states: u64::try_from(form.limits.limits.max_states)
                                        .unwrap_or(u64::MAX),
                                    cancel,
                                },
                            },
                            output_admission,
                            &mut exec,
                        )
                    } else {
                        settle_hyper_check_unchecked(
                            outcome,
                            &form.limits,
                            &form.requested_limits,
                            output_admission,
                            &mut exec,
                        )
                    };
                    Ok(match settled {
                        Ok(record) => {
                            super::accounting::update(&mut accounting, |core| {
                                super::settlement::accounting::hyper_parameters(
                                    core,
                                    &record,
                                    clause.form().as_ref(),
                                    used_reductions.get(),
                                )
                            });
                            match super::reference_output::hyper(
                                &record,
                                clause.occurrence(),
                                &owned,
                                |_, alias| slot_of(alias),
                                &exec,
                            ) {
                                Ok(wire) => EngineReport::Hyper(Box::new(record), wire),
                                Err(cause) => EngineReport::Refused(*cause),
                            }
                        }
                        Err(fsl_replay::HyperSettleRefusal::Settlement(original)) => {
                            return Ok(EngineReport::Refused(
                                super::items::model_settlement_refusal(*original)?,
                            ));
                        }
                        Err(fsl_replay::HyperSettleRefusal::CertificateRetention {
                            rejection,
                            failure,
                        }) => {
                            return Err(super::AnalyzeRefusal::CertificateRetention {
                                rejection: *rejection,
                                failure,
                            });
                        }
                        Err(fsl_replay::HyperSettleRefusal::Certificate(original))
                            if matches!(
                                *original,
                                fsl_replay::ProductClosureRefusal::Identity(_)
                            ) =>
                        {
                            EngineReport::Refused(super::items::product_settlement_refusal(
                                *original,
                            )?)
                        }
                        Err(refusal) => match refusal.allocation_requested() {
                            Some(requested) => {
                                EngineReport::Refused(super::items::native_construction(
                                    fsl_eval::simulation::ExpansionFailure::allocation(requested),
                                ))
                            }
                            None => EngineReport::Refused(Refusal::Failed(BROKEN)),
                        },
                    })
                })();
                report.map(|report| report.with_accounting(accounting))
            },
        )
        .claimed(key.clone()),
    )
}

struct SingleControl<'a, 'capture, 'b> {
    form: &'a TemporalItem,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    limits: AnalyzeLimits,
    cancel: &'a Cancel,
    exec: &'capture mut EvalContext<'b>,
    provision: &'a super::SourceProvision,
    binding: &'a SubjectBinding<'a>,
    accounting: &'capture mut AccountingCapture,
}

pub(super) fn hp5_confirmation(instance: &fsl_replay::ExistentialInstanceOutcome) -> bool {
    matches!(
        &instance.outcome,
        fsl_replay::ExistentialOutcome::Witnessed { .. }
            | fsl_replay::ExistentialOutcome::WitnessedUnchecked { .. }
            | fsl_replay::ExistentialOutcome::Undefined { .. }
    )
}

/// Decide and settle an HP-5 item, instance by instance, and report the record
/// of the instance that decides it.
#[implements("FR-181-AC-8", "FR-181-AC-11", "FR-181-AC-12", "FR-621-AC-25")]
#[implements("FR-621-AC-37")]
#[implements("FR-255-AC-1")]
#[implements("FR-255-AC-49")]
fn single(
    package: &fsl_package::CheckedPackage,
    (clause, evaluator_clause): (
        &filament_checked::model::hyper::CheckedHyperClause,
        &filament_checked::model::hyper::CheckedHyperClause,
    ),
    simulation: ModelSimulationRequest<'_>,
    system: &ModelSystem<'_>,
    letters: &CheckedHyperLetters<'_, '_>,
    control: SingleControl<'_, '_, '_>,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<EngineReport, super::AnalyzeRefusal> {
    use fsl_replay::{StateGraphMethod, StateGraphPropertyForm, TerminalValue};
    let SingleControl {
        form,
        evidence_mode,
        limits,
        cancel,
        exec,
        provision,
        binding,
        accounting,
    } = control;
    let mut budgets = form.limits;
    if let Some(samples) = form.witness_samples {
        budgets.witness_samples = samples;
    }
    let subject = ModelSubject {
        simulation: simulation.clone(),
        proof_bounds: Vec::new(),
    };
    search_parameters(accounting, &simulation, None);
    let search = limits.effective_model_check_search();
    let run = match crate::model_check::check_single_existential_capturing(
        crate::model_check::SingleExistentialRequest {
            fingerprint: search.fingerprint,
            spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
            clause,
            evaluator_clause,
            subject,
            letters,
            limits: budgets,
            max_depth: form.max_depth,
            seed: form.seed,
        },
        evidence_mode,
        Some(accounting),
        &mut *exec,
    ) {
        Ok(run) => run,
        Err(refusal) => return Ok(EngineReport::Refused(model_refusal(refusal, &exec))),
    };
    match preflight_run_end(run.run_end) {
        Ok(Some(cause)) => return Ok(EngineReport::Refused(Refusal::Incomplete(cause))),
        Ok(None) => {}
        Err(()) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
    }
    let closed = clause.profile()
        == filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension;
    let needs_confirmation = !closed && search.fingerprint.is_some();
    let request = if evidence_mode.is_checked()
        || (needs_confirmation && run.instances.iter().any(hp5_confirmation))
    {
        let proof_bounds = match form
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()
        {
            Ok(bounds) => bounds,
            Err(stop) => {
                return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(stop)));
            }
        };
        let subjects = [ModelSubject {
            simulation: simulation.clone(),
            proof_bounds,
        }];
        Some(fsl_replay::ProductClosureRequest {
            subject: fsl_replay::CheckedProductSubject {
                subjects: match checked_hyper_subjects(&subjects, exec) {
                    Ok(subjects) => subjects,
                    Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                },
                claim: match clause.occurrence() {
                    Some(claim) => claim.clone(),
                    None => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                },
                position_limit: crate::plan::MODEL_BASED_POSITIONS,
            },
        })
    } else {
        None
    };
    let max_depth = match form.max_depth.map(u64::try_from).transpose() {
        Ok(depth) => depth,
        Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
    };
    let method = StateGraphMethod {
        limits: budgets,
        max_depth,
        seed: run.seed,
        state_constraint: form.reductions.constraint.is_some(),
    };
    let mut reports = Vec::with_capacity(run.instances.len());
    for instance in run.instances {
        let exploration = instance.stats;
        let named = if clause.parameters().len() == 1 {
            match item_binding(clause, system, &instance.instance, exec) {
                Ok(Some(named)) => named,
                Ok(None) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                Err(stop) => {
                    return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                        stop,
                    )))
                }
            }
        } else {
            None
        };
        let settled = if let Some(request) = request.as_ref().filter(|_| {
            evidence_mode.is_checked() || hp5_confirmation(&instance)
        }) {
            fsl_replay::settle_existential(request, instance, &method, output_owner, exec)
        } else {
            fsl_replay::settle_existential_unchecked(
                system, clause, instance, &method, exec,
            )
        };
        let settled = match settled {
            Ok(settled) => settled,
            Err(refusal) => {
                let refusal = match refusal {
                    fsl_replay::ExistentialSettlementRefusal::Product(refusal) => {
                        super::items::product_settlement_refusal(refusal)?
                    }
                    fsl_replay::ExistentialSettlementRefusal::InvalidInstance { .. } => {
                        Refusal::Failed(BROKEN)
                    }
                };
                return Ok(EngineReport::Refused(refusal));
            }
        };
        super::accounting::update(accounting, |core| {
            super::settlement::accounting::graph_parameters(core, &settled.record)
        });
        let mut wire = None;
        if let Some(evidence) = settled.evidence.as_ref() {
            if evidence.over().len() != clause.parameters().len() {
                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
            }
            let mut references = Vec::with_capacity(clause.parameters().len());
            for (index, (parameter, instance)) in
                clause.parameters().iter().zip(evidence.over()).enumerate()
            {
                let Some(declared) = clause
                    .parameters()
                    .get(index)
                    .map(|parameter| parameter.object())
                else {
                    return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                };
                let reference = match system.written_reference(
                    declared.clone(),
                    instance,
                    exec.bounds(),
                    exec.builder(),
                ) {
                    Ok(Ok(reference)) => reference,
                    Ok(Err(_)) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                    Err(stop) => {
                        return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                            stop,
                        )))
                    }
                };
                references.push((parameter.name(), reference));
            }
            let bindings: Vec<_> = references
                .iter()
                .map(|(parameter, reference)| (*parameter, reference))
                .collect();
            let locus =
                fsl_replay::graph_undefined_occurrence(package, evidence, clause.occurrence());
            wire = match fsl_replay::graph_evidence_wire_for_parameters(
                evidence,
                StateGraphPropertyForm::Possible,
                &bindings,
                locus.as_ref(),
            ) {
                Ok(wire) => Some(wire),
                Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
            };
            // FR-170: the evidence is replayed from its written document by the one
            // reader, as the state-graph items replay theirs.
            // The closed event-position settlement keeps its own replay (settle_closed).
            if let (Some(document), false, true) =
                (wire.as_ref(), closed, evidence_mode.is_checked())
            {
                let unavailable = super::clause_item::UnavailableEmission::default();
                let replay = ReplayEnvelope {
                    package,
                    provision,
                    binding,
                    limits,
                    form,
                    simulation: &simulation,
                    clause,
                    document,
                    cancel,
                    unavailable: &unavailable,
                };
                match replay.run(accounting, output_owner, &mut *exec) {
                    Ok(true) => {}
                    Err(original)
                        if super::is_replay_materialization_failure(original.as_ref()) =>
                    {
                        return Err(super::AnalyzeRefusal::ReplayMaterialization(original))
                    }
                    Ok(false) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                    Err(original) => {
                        if let Some(refusal) = unavailable.take() {
                            return Ok(EngineReport::Refused(Refusal::UnavailableEmission(
                                refusal,
                            )));
                        }
                        return Ok(EngineReport::Refused(match *original {
                            fsl_replay::ReplayRefusal::Request(
                                fsl_replay::ReplayRequestRefusal::BoundExceeded(exceeded),
                            ) => Refusal::ReplayInputBytes(exceeded),
                            _ => Refusal::Failed(BROKEN),
                        }));
                    }
                }
            }
        }
        let refuted = matches!(
            settled.record.value().native_value(),
            TerminalValue::Refuted
        );
        let proved = matches!(
            settled.record.value().native_value(),
            TerminalValue::Proved { .. }
        );
        // FSpec FR-390: a non-proved record names its instance,
        // in the one typed form of the state-graph items (FR-621-AC-24).
        let named = if proved { None } else { named };
        let report = super::GraphReport {
            backend_instance: None,
            backend_counterexample: None,
            backend_evidence: None,
            record: settled.record,
            instance: named,
            exploration,
            counterexample: if refuted { wire.clone() } else { None },
            evidence: if !refuted { wire } else { None },
            certificate_document: None,
            checker: (proved && evidence_mode.is_checked())
                .then_some(fsl_replay::CertificateChecker::ProductClosure),
        };
        reports.push(report);
        // A refutation decides the item whatever the earlier instances gave.
        if refuted {
            break;
        }
    }
    if reports.is_empty() {
        // FR-125 "Instancing": no initial state settles before no instance.
        let cause = if simulation.initial.is_empty() {
            InconclusiveCause::NoInitialState
        } else {
            InconclusiveCause::NoInstance
        };
        return Ok(undecided(cause, &method, budgets.witness_samples));
    }
    Ok(super::reference_output::graph(
        system,
        single_existential_item(reports, exec.bounds(), exec.builder()),
        exec,
    ))
}

/// Convert a run-level preflight stop without inventing an instance binding.
pub(super) fn preflight_run_end(
    end: Option<fsl_replay::RunEnd>,
) -> Result<Option<IncompleteCause>, ()> {
    use fsl_foundation::stop_record::StopCause;
    let stop = match end {
        None => return Ok(None),
        Some(fsl_replay::RunEnd::Stopped(stop)) => stop,
        Some(fsl_replay::RunEnd::StoppedShared { stop }) => stop.as_ref().as_ref().clone(),
        Some(_) => return Err(()),
    };
    match stop.cause {
        StopCause::Cancelled | StopCause::Deadline => Ok(Some(IncompleteCause::Stopped {
            stop: Box::new(stop),
        })),
        _ => Err(()),
    }
}

/// The item-level binding of `instance`: the clause's object parameter bound
/// to the reference its evidence writes. `Some(None)` for a clause with no
/// object parameter, `None` when the key names no instance of `system`.
///
/// # Errors
///
/// The kernel stop that ended listing the instances or writing the reference.
#[implements("FR-621-AC-24", "FR-628-AC-4")]
fn item_binding(
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    system: &ModelSystem<'_>,
    instance: &[(String, String)],
    exec: &EvalContext<'_>,
) -> Result<Option<Option<fsl_replay::StateGraphInstance>>, fsl_eval::simulation::ExpansionFailure>
{
    use fsl_eval::simulation::model::NoClaimInstances;
    use fsl_eval::simulation::NotSimulated;
    let (Some(parameter), Some(declared), Some((_, key))) = (
        clause.parameters().first(),
        clause
            .parameters()
            .first()
            .map(|parameter| parameter.object()),
        instance.first(),
    ) else {
        return Ok(Some(None));
    };
    let instances = match system.claim_instances(
        &filament_exact::ValueType::Reference(declared.clone()),
        exec.bounds(),
        exec.builder(),
    ) {
        Ok(instances) => instances,
        Err(NoClaimInstances::NotSimulated(NotSimulated::Stopped(stop))) => return Err(stop.into()),
        Err(_) => return Ok(None),
    };
    let Some(bound) = instances.as_slice().iter().find(|found| &found.key == key) else {
        return Ok(None);
    };
    let Ok(reference) =
        system.written_reference(declared.clone(), bound, exec.bounds(), exec.builder())?
    else {
        return Ok(None);
    };
    Ok(
        fsl_replay::StateGraphInstance::new(Some(parameter.name()), Some(&reference))
            .ok()
            .map(Some),
    )
}

/// The item that runs the checked step relation `key` names (FR-179): the
/// reachable transition tuples of its executions enumerated explicitly and
/// settled through the replay gate, or none when the occurrence names no step
/// relation.
pub(super) fn relation_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    key: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    shared: Option<crate::provider::Shared<'_>>,
    cancel: &Cancel,
    evidence_mode: EvidenceMode,
) -> Option<AnalyzeItem<'a>> {
    let checked = analysis.package.checked().step_relation(key)?;
    let root = limits.route_root(cancel);
    let exec = root.exec();
    let (bounds, storage) = (exec.bounds(), exec.builder());
    // A relation the package does not describe refuses as broken; one whose
    // description the route stopped refuses with that stop.
    let broken = || Refusal::Failed(BROKEN);
    let relation = match shared {
        Some(shared) => (|| {
            use fsl_package::AnalysisView;
            let view = fsl_package::BarePackage::new(shared.read.admitted());
            let mut found = None;
            for row in view.claim_names() {
                if row.occurrence.ordinal != key.origin().ordinal()
                    || row.occurrence.role != fsl_package::CheckedOccurrenceRole::Claim
                {
                    continue;
                }
                let node = view
                    .node_key(&row.declaration, bounds, storage)
                    .map_err(super::items::kernel_stop_refusal)?;
                if node.as_ref() == Some(key.node()) {
                    found = Some(row);
                    break;
                }
            }
            let row = found.ok_or_else(broken)?;
            let selected = fsl_package::ClaimOccurrence {
                declaration: row.declaration.clone(),
                occurrence: row.occurrence.clone(),
            };
            let package_form = match view.model_relation_form(&selected, bounds, storage) {
                Ok(form) => form,
                Err(fsl_package::ModelRelationFormRefusal::Stopped(stop)) => {
                    return Err(super::items::kernel_stop_refusal(stop))
                }
                Err(_) => return Err(broken()),
            };
            fsl_eval::simulation::model::ModelRelationDescriptor::of_source_form(
                analysis.package,
                checked,
                &package_form,
                bounds,
                storage,
            )
            .map_err(|failure| admission(&failure))
        })(),
        None => fsl_eval::simulation::model::ModelRelationDescriptor::of_source(
            analysis.package,
            checked,
            bounds,
            storage,
        )
        .map_err(|failure| admission(&failure)),
    };
    let relation = match relation {
        Ok(relation) => relation,
        Err(refusal) => {
            return Some(
                AnalyzeItem::new(
                    index,
                    Capability::TemporalSatisfaction,
                    Some(DeclarationFamily::RelationClaim),
                    Mode::Bounded,
                    manifest::BACKEND_ID,
                    move |_| EngineReport::Refused(refusal),
                )
                .report_only()
                .claimed(key.clone()),
            )
        }
    };
    let input = analysis.model.clone();
    let binding = binding.clone();
    let form = form.clone();
    Some(
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            Some(DeclarationFamily::RelationClaim),
            Mode::Bounded,
            manifest::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, output_admission| {
                run_relation(
                    index,
                    &input,
                    &binding,
                    limits,
                    &relation,
                    &form,
                    evidence_mode,
                    super::ItemControl {
                        cancel,
                        output_owner: output_admission,
                    },
                )
            },
        )
        .claimed(key.clone()),
    )
}

#[implements("FR-621-AC-37")]
#[implements("FR-125-AC-4")]
#[implements("FR-126-AC-33", "FR-126-AC-34")]
#[implements("FR-255-AC-1")]
#[implements("FR-255-AC-49")]
fn run_relation<'a>(
    index: RequestIndex,
    input: &fsl_eval::simulation::model::ModelCheckInput<'_>,
    binding: &SubjectBinding<'_>,
    limits: AnalyzeLimits,
    relation: &fsl_eval::simulation::model::ModelRelationDescriptor,
    form: &'a TemporalItem,
    evidence_mode: EvidenceMode,
    control: super::ItemControl<'_>,
) -> Result<EngineReport, super::AnalyzeRefusal> {
    let super::ItemControl {
        cancel,
        output_owner: output_admission,
    } = control;
    let simulation = ModelSimulationRequest {
        input: input.clone().with_session_limits(limits.evaluation),
        packages: binding.packages,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: limits.subject.normalization,
            observation: limits.subject.observation,
            expansion: ExpansionLimits {
                max_candidates: form.max_candidates,
            },
            emit: limits.subject.emit,
        },
    };
    let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let mut subjects = Vec::with_capacity(relation.aliases().len());
    for _ in relation.aliases() {
        let proof_bounds = match form
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()
        {
            Ok(bounds) => bounds,
            Err(stop) => {
                return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                    stop,
                )))
            }
        };
        subjects.push(ModelSubject {
            simulation: simulation.clone(),
            proof_bounds,
        });
    }
    search_parameters(&mut accounting, &simulation, None);
    let search = limits.effective_model_check_search();
    let report = (|| {
        // FR-125-AC-4, FR-126: a subject with no initial state is
        // `Undecided(NoInitialState)` before any state is explored, so no
        // relation tuple is enumerated and no certificate is offered.
        let outcome = if simulation.initial.is_empty() {
            HyperOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats: RunStats::default(),
            }
        } else {
            let mut request_subjects = Vec::with_capacity(subjects.len());
            for subject in &subjects {
                let proof_bounds = match subject
                    .proof_bounds
                    .iter()
                    .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
                    .collect::<Result<Vec<_>, _>>()
                {
                    Ok(bounds) => bounds,
                    Err(stop) => {
                        return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                            stop,
                        )));
                    }
                };
                request_subjects.push(ModelSubject {
                    simulation: subject.simulation.clone(),
                    proof_bounds,
                });
            }
            let outcome = match crate::model_check::check_model_relation_input_with_accounting(
                crate::model_check::ModelRelationInput {
                    fingerprint: search.fingerprint,
                    spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
                    relation,
                    evaluator: input.evaluator,
                    subjects: request_subjects,
                    limits: form.limits,
                    max_depth: form.max_depth,
                },
                evidence_mode,
                Some(&mut accounting),
                &mut exec,
            ) {
                Ok(outcome) => outcome,
                Err(ModelRelationRefusal::Model(refusal)) => {
                    return Ok(EngineReport::Refused(model_refusal(refusal, &exec)));
                }
                Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
            };
            let (stats, stopped) = match &outcome {
                ModelRelationOutcome::Holds { stats, .. }
                | ModelRelationOutcome::HoldsUnchecked { stats }
                | ModelRelationOutcome::FingerprintComplete { stats, .. }
                | ModelRelationOutcome::Refuted { stats, .. }
                | ModelRelationOutcome::BoundReached { stats, .. }
                | ModelRelationOutcome::Undecided { stats } => (*stats, None),
                ModelRelationOutcome::Stopped { stats, stop, .. } => (*stats, Some(stop.clone())),
            };
            super::accounting::update(&mut accounting, |core| {
                if let ModelRelationOutcome::FingerprintComplete {
                    fingerprint_bits,
                    fingerprint_seed,
                    fingerprint_key_inputs,
                    ..
                } = &outcome
                {
                    core.set_fingerprint(
                        *fingerprint_bits,
                        fingerprint_seed,
                        *fingerprint_key_inputs,
                    )?;
                }
                core.set_method(
                    fsl_replay::outcome::accounting::AccountingMethod::Exploration,
                    form.max_depth
                        .map(u64::try_from)
                        .transpose()
                        .map_err(|_| AccountingError::UnsafeCount)?,
                )?;
                core.set_limit(
                    "max_states",
                    u64::try_from(form.limits.limits.max_states)
                        .map_err(|_| AccountingError::UnsafeCount)?,
                )?;
                core.set_limit(
                    "max_transitions",
                    u64::try_from(form.limits.limits.max_transitions)
                        .map_err(|_| AccountingError::UnsafeCount)?,
                )?;
                if stats.relation_tuples > 0
                    || stopped.as_ref().is_some_and(|stop| {
                        stop.setting
                            == Some(fsl_replay::ModelCheckLimit::MaxRelationTuples.setting())
                    })
                {
                    core.set_limit(
                        fsl_replay::ModelCheckLimit::MaxRelationTuples.as_str(),
                        form.limits.max_relation_tuples,
                    )?;
                }
                super::accounting::reached(core, stopped)
            });
            let counts = |stats: ModelRelationStats| RunStats {
                product_states: stats.states,
                product_edges: stats.transitions,
                ..RunStats::default()
            };
            match outcome {
                ModelRelationOutcome::Holds { certificate, stats } => HyperOutcome::Holds {
                    certificates: vec![certificate],
                    stats: counts(stats),
                },
                ModelRelationOutcome::HoldsUnchecked { stats } => {
                    HyperOutcome::HoldsProductUnchecked {
                        reductions: None,
                        stats: counts(stats),
                    }
                }
                ModelRelationOutcome::FingerprintComplete {
                    fingerprint_bits,
                    fingerprint_seed,
                    fingerprint_key_inputs,
                    stats,
                } => HyperOutcome::FingerprintComplete {
                    fingerprint_bits,
                    fingerprint_seed,
                    fingerprint_key_inputs,
                    stats: counts(stats),
                },
                ModelRelationOutcome::Refuted {
                    counterexample,
                    stats,
                } => HyperOutcome::Violated {
                    counterexample,
                    stats: counts(stats),
                },
                ModelRelationOutcome::BoundReached { depth, stats } => HyperOutcome::BoundReached {
                    depth,
                    covers: BoundCovers::JointSteps,
                    stats: counts(stats),
                },
                ModelRelationOutcome::Stopped { stats, stop, .. } => HyperOutcome::Stopped {
                    stop,
                    stats: counts(stats),
                },
                ModelRelationOutcome::Undecided { stats } => HyperOutcome::Undecided {
                    cause: UndecidedCause::UndecidedSuccessor,
                    stats: counts(stats),
                },
            }
        };
        let mut systems = Vec::with_capacity(relation.executions().len());
        for alias in relation.execution_aliases() {
            let Some(identity) = relation.model_package_identity(alias) else {
                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
            };
            match ModelSystem::for_model_identity(simulation.clone(), identity, &mut exec) {
                Ok(system) => systems.push(system),
                Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
            }
        }
        // A counterexample found in an inexact graph needs exact confirmation.
        let needs_confirmation =
            search.fingerprint.is_some() && matches!(outcome, HyperOutcome::Violated { .. });
        let settled = if evidence_mode.is_checked() || needs_confirmation {
            let certificate = fsl_replay::ModelRelationClosureRequest {
                subject: fsl_replay::CheckedProductSubject {
                    subjects: match checked_hyper_subjects(&subjects, &exec) {
                        Ok(subjects) => subjects,
                        Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                    },
                    claim: relation.occurrence().clone(),
                    position_limit: crate::plan::MODEL_BASED_POSITIONS,
                },
            };
            fsl_replay::settle_model_relation_check(
                outcome,
                &fsl_replay::HyperSettlementRequest {
                    limits: form.limits,
                    requested: &form.requested_limits,
                    replay: HyperReplayRequest {
                        subject: certificate.subject,
                        instance: Vec::new(),
                        meter: limits.value,
                        max_witness_set: form.limits.max_witness_set,
                        identity: form.limits.identity,
                        max_states: u64::try_from(form.limits.limits.max_states)
                            .unwrap_or(u64::MAX),
                        cancel,
                    },
                },
                output_admission,
                &mut exec,
            )
        } else {
            settle_hyper_check_unchecked(
                outcome,
                &form.limits,
                &form.requested_limits,
                output_admission,
                &mut exec,
            )
        };
        Ok(match settled {
            Ok(record) => {
                match super::reference_output::hyper(
                    &record,
                    Some(relation.occurrence()),
                    &systems,
                    |variable, alias| {
                        relation
                            .executions()
                            .iter()
                            .zip(relation.execution_aliases())
                            .position(|((execution, _), expected_alias)| {
                                execution == variable && expected_alias == alias
                            })
                    },
                    &exec,
                ) {
                    Ok(wire) => EngineReport::Hyper(Box::new(record), wire),
                    Err(cause) => EngineReport::Refused(*cause),
                }
            }
            Err(fsl_replay::HyperSettleRefusal::Settlement(original)) => {
                return Ok(EngineReport::Refused(
                    super::items::model_settlement_refusal(*original)?,
                ));
            }
            Err(fsl_replay::HyperSettleRefusal::CertificateRetention { rejection, failure }) => {
                return Err(super::AnalyzeRefusal::CertificateRetention {
                    rejection: *rejection,
                    failure,
                });
            }
            Err(fsl_replay::HyperSettleRefusal::Certificate(original))
                if matches!(*original, fsl_replay::ProductClosureRefusal::Identity(_)) =>
            {
                EngineReport::Refused(super::items::product_settlement_refusal(*original)?)
            }
            Err(_refusal) => EngineReport::Refused(Refusal::Failed(BROKEN)),
        })
    })();
    report.map(|report| report.with_accounting(accounting))
}

/// The package route's HP-1 subject, containing no checked source structures.
pub(super) struct PackageRelationSubject<'a> {
    input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    relation: fsl_eval::simulation::model::ModelRelationDescriptor,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: TemporalItem,
}

impl<'a> PackageRelationSubject<'a> {
    pub(super) fn new(
        input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
        relation: fsl_eval::simulation::model::ModelRelationDescriptor,
        binding: SubjectBinding<'a>,
        limits: AnalyzeLimits,
    ) -> Self {
        Self {
            input: input.input(),
            relation,
            binding,
            limits,
            form: TemporalItem::default(),
        }
    }

    pub(super) fn configured(mut self, form: TemporalItem) -> Self {
        self.form = form;
        self
    }

    pub(super) fn item(self, index: RequestIndex, evidence_mode: EvidenceMode) -> AnalyzeItem<'a> {
        let key = self.relation.occurrence().clone();
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            Some(DeclarationFamily::RelationClaim),
            Mode::Bounded,
            manifest::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, output_admission| {
                run_relation(
                    index,
                    &self.input,
                    &self.binding,
                    self.limits,
                    &self.relation,
                    &self.form,
                    evidence_mode,
                    super::ItemControl {
                        cancel,
                        output_owner: output_admission,
                    },
                )
            },
        )
        .claimed(key)
    }
}

/// Preserve the invocation's native bindings, proof bounds and resource handles.
#[implements("FR-1051-AC-4")]
pub(super) fn checked_hyper_subjects<'a>(
    subjects: &[ModelSubject<'a>],
    exec: &EvalContext<'_>,
) -> Result<Vec<fsl_replay::CheckedSubject<'a>>, fsl_replay::ReplayRefusal> {
    subjects
        .iter()
        .map(|subject| {
            let proof_bounds = subject
                .proof_bounds
                .iter()
                .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
                .collect::<Result<Vec<_>, _>>()
                .map_err(fsl_replay::ReplayRefusal::ValueMaterialization)?;
            fsl_replay::checked_subject(&subject.simulation, proof_bounds).ok_or_else(|| {
                fsl_replay::ReplayRefusal::Fault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "hyper-item",
                        "subject-has-checked-owner",
                    ),
                )
            })
        })
        .collect()
}

/// The replay of one HP-5 instance's written evidence through the replay
/// boundary (FR-170, FSpec FR-393): the envelope carries the canonical bytes
/// of the document, its obligation is the hyper item's own (`Authored`), and
/// the checker reads the document back over the recompiled package.
struct ReplayEnvelope<'r, 'a> {
    package: &'r fsl_package::CheckedPackage,
    provision: &'r super::SourceProvision,
    binding: &'r SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: &'r TemporalItem,
    simulation: &'r ModelSimulationRequest<'a>,
    clause: &'r filament_checked::model::hyper::CheckedHyperClause,
    document: &'r serde_json::Value,
    cancel: &'r Cancel,
    unavailable: &'r super::clause_item::UnavailableEmission,
}

#[implements("FR-621-AC-37")]
fn capture_replay_stop(accounting: &mut AccountingCapture, error: &fsl_replay::ReplayRefusal) {
    if let fsl_replay::ReplayRefusal::Request(fsl_replay::ReplayRequestRefusal::BoundExceeded(
        bound,
    )) = error
    {
        super::accounting::update(accounting, |core| {
            core.set_limit("input_bytes", bound.bound)?;
            core.mark_reached("input_bytes")
        });
    }
}

impl ReplayEnvelope<'_, '_> {
    /// Whether the replay reproduced the evidence.
    #[implements("FR-170-AC-11")]
    fn run(
        &self,
        accounting: &mut AccountingCapture,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
        exec: &mut EvalContext<'_>,
    ) -> Result<bool, Box<fsl_replay::ReplayRefusal>> {
        use fsl_replay::{
            GraphEvidenceEnvelope, GraphReplaySettlement, ModelTraceSubject, ProfileSelection,
            ReplayRequestWire, ReplayResult, ReplaySource, RequestTargetWire, SubjectIdentity,
        };
        let fault = |cause: &'static str| {
            Box::new(fsl_replay::ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new("analyze", cause),
            ))
        };
        let occurrence = self
            .clause
            .occurrence()
            .cloned()
            .ok_or_else(|| fault("hyper-occurrence"))?;
        let node = occurrence.node().clone();
        let selections = super::clause_item::clock_selections(self.package, self.provision);
        let package_provision = super::clause_item::complete_provision(
            crate::provider::package_provision_for_analysis(
                self.package,
                &selections,
                self.cancel,
                self.limits.subject.emit,
            ),
            self.unavailable,
        )
        .map_err(Box::new)?;
        let fsl_package_base::AnalysisEmission::Complete(emission) = &package_provision.emission
        else {
            return Err(fault("package-emission"));
        };
        super::accounting::update(accounting, |core| {
            core.set_limit("input_bytes", self.limits.replay.input_bytes)
        });
        let package = super::clause_item::read_package(emission.package().bytes(), &self.limits)
            .inspect_err(|error| capture_replay_stop(accounting, error))
            .map_err(Box::new)?;
        let obligation = fsl_package::ObligationIdentity::new(node.clone(), None, 0);
        let proof_bounds = self
            .form
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|stop| Box::new(fsl_replay::ReplayRefusal::ValueMaterialization(stop)))?;
        let identity_subject = ModelSubject {
            simulation: self.simulation.clone(),
            proof_bounds,
        };
        let identity = SubjectIdentity::of(&identity_subject, exec.bounds(), exec.builder())
            .map_err(|stop| Box::new(fsl_replay::ReplayRefusal::ValueMaterialization(stop)))?;
        // The one definition of a hyper item's obligation.
        let item = fsl_route::deadlock::ItemObligation {
            subject: identity,
            kind: fsl_route::deadlock::ObligationKind::Authored(occurrence.clone()),
            reductions: fsl_route::reductions::ObligationReductions::default(),
        };
        let document =
            filament_canonical::to_vec(self.document, filament_canonical::Limits::new(u64::MAX))
                .map_err(|_| fault("hyper-evidence-bytes"))?;
        let envelope = GraphEvidenceEnvelope::new(
            obligation.clone(),
            item,
            occurrence,
            node,
            Vec::<ProfileSelection>::new(),
            self.limits.value,
            Vec::new(),
            fsl_foundation::BackendId::new(manifest::BACKEND_ID),
            document,
        );
        let (documents, _documents_storage) = super::replay_documents(self.binding, exec)?;
        let wire = ReplayRequestWire {
            certificate: None,
            package,
            profile_selections: Vec::new(),
            dependencies: crate::source_acquisition::dependency_wires(self.package),
            replay_target: RequestTargetWire::default(),
            source: std::sync::Arc::new(ReplaySource::ModelGraph(Box::new(envelope))),
            invocation: None,
            observation: None,
            source_invocation: None,
            obligation_identity: obligation,
            backend: manifest::BACKEND_ID.to_owned(),
            state_environment: fsl_replay::StateEnvironment::new(Vec::new()),
            value_limits: self.limits.value,
            stage_limits: self.limits.replay_stage_limits(),
            supplied_limits: None,
            object_environment: None,
            declared_domains: Vec::new(),
            byte_provision: self.provision.wire_entries(),
            documents,
        };
        let subject = ModelTraceSubject {
            timed: None,
            initial: self.binding.initial.clone(),
            universes: self.binding.universes.clone(),
            expansion: ExpansionLimits {
                max_candidates: self.form.max_candidates,
            },
            stutter_closure: false,
        };
        match fsl_replay::replay_model_graph_with_cancel_and_temporal_selections(
            wire,
            fsl_replay::GraphSourceReplayEvidence {
                packages: self.binding.packages,
                subject: &subject,
                provision: &package_provision,
                expected: None,
            },
            &selections,
            None,
            fsl_replay_certificate_check::model_check::graph_replay::GraphReplayControls {
                reference_budget: super::clause_item::replay_budget(&self.simulation.input),
                identity: self.form.limits.identity,
                replay_limits: self.limits.replay,
                ctx: exec,
            },
        )
        .inspect_err(|error| capture_replay_stop(accounting, error))
        .map_err(Box::new)?
        {
            ReplayResult::ModelGraph(replayed) => Ok(matches!(
                replayed.settlement,
                GraphReplaySettlement::Reproduced
            )),
            _ => Err(fault("hyper-replay-result")),
        }
    }
}
