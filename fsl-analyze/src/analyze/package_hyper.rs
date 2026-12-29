// SPDX-License-Identifier: AGPL-3.0-or-later
//! Universal hyper analysis over authenticated package facts (FR-940).

use std::collections::BTreeMap;
use std::sync::Arc;

use super::hyper_route::{search_parameters, AccountingCapture};
use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_checked::model::hyper::CheckedHyperClause;
use filament_exact::Cancel;
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::CheckedStepMatch;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{
    CheckedHyperLetters, ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem,
    PackageModelInput,
};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::RequestIndex;
use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
use fsl_route::Mode;
use ix_trace_rs::implements;

use super::items::{admission, model_refusal, BROKEN};
use super::{AnalyzeItem, AnalyzeLimits, EngineReport, Refusal, SubjectBinding, TemporalItem};
use crate::model_check::{check_hyper_capturing_reductions, manifest, HyperCheckRequest};

/// A package-only universal hyper subject. The selected clause is authenticated
/// again by the independent checker before its proof can settle.
pub(super) struct PackageHyperSubject<'a> {
    input: ModelCheckInput<'a>,
    source_clause: filament_checked::model::hyper::CheckedHyperClause,
    source: fsl_semantics::source::HyperClauseMetadata,
    binding: SubjectBinding<'a>,
    limits: AnalyzeLimits,
    form: TemporalItem,
}

impl<'a> PackageHyperSubject<'a> {
    pub(super) fn new(
        input: &'a PackageModelInput<'a>,
        source_clause: filament_checked::model::hyper::CheckedHyperClause,
        source: fsl_semantics::source::HyperClauseMetadata,
        binding: SubjectBinding<'a>,
        limits: AnalyzeLimits,
    ) -> Self {
        Self {
            input: input.input(),
            source_clause,
            source,
            binding,
            limits,
            form: TemporalItem::default(),
        }
    }

    pub(super) fn configured(mut self, form: TemporalItem) -> Self {
        self.form = form;
        self
    }

    /// Each subject alias of the clause with the identity of the model it
    /// selects.
    pub(super) fn subject_models(&self) -> Option<&BTreeMap<String, Arc<str>>> {
        self.source.subject_models()
    }

    pub(super) fn item_with_evidence(
        self,
        index: RequestIndex,
        evidence_mode: EvidenceMode,
    ) -> AnalyzeItem<'a> {
        let key = self.source.occurrence().cloned();
        let item = AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            Some(DeclarationFamily::TemporalTrace),
            Mode::Bounded,
            manifest::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, output_admission| {
                self.run(index, cancel, evidence_mode, output_admission)
            },
        );
        match key {
            Some(key) => item.claimed(key),
            None => item,
        }
    }

    #[implements("FR-940-AC-17", "FR-173-AC-6", "FR-621-AC-25")]
    #[implements("FR-621-AC-37")]
    #[implements("FR-255-AC-1")]
    #[implements("FR-255-AC-49")]
    fn run(
        &self,
        index: RequestIndex,
        cancel: &Cancel,
        evidence_mode: EvidenceMode,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<EngineReport, super::AnalyzeRefusal> {
        let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
        let root = self.limits.route_root(cancel);
        let mut exec = root.exec();
        let report = (|| {
            let form = &self.form;
            let limits = self.limits;
            let simulation = ModelSimulationRequest {
                input: self.input.clone().with_session_limits(limits.evaluation),
                packages: self.binding.packages,
                snapshots: self.binding.snapshots,
                initial: self.binding.initial.clone(),
                universes: self.binding.universes.clone(),
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: limits.subject.normalization,
                    observation: limits.subject.observation,
                    expansion: ExpansionLimits {
                        max_candidates: form.max_candidates,
                    },
                    emit: limits.subject.emit,
                },
            };
            let single_existential = matches!(
                self.source_clause.form(),
                Some(filament_checked::model::hyper::HyperForm::SingleExistential)
            );
            let Some(occurrence) = self.source.occurrence() else {
                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
            };
            let prepare_check = |exec: &EvalContext<'_>| {
                let mut subjects = Vec::new();
                for _ in self.source_clause.identity().aliases() {
                    match form
                        .proof_bounds
                        .iter()
                        .map(|bound| bound.checked_copy(exec.bounds(), exec.builder()))
                        .collect::<Result<Vec<_>, _>>()
                    {
                        Ok(proof_bounds) => subjects.push(ModelSubject {
                            simulation: simulation.clone(),
                            proof_bounds,
                        }),
                        Err(stop) => {
                            return Err(Box::new(EngineReport::Refused(
                                super::items::kernel_stop_refusal(stop),
                            )))
                        }
                    }
                }
                Ok(fsl_replay::PackageHyperClosureRequest {
                    subject: fsl_replay::CheckedProductSubject {
                        subjects: match super::hyper_route::checked_hyper_subjects(&subjects, exec)
                        {
                            Ok(subjects) => subjects,
                            Err(_) => {
                                return Err(Box::new(EngineReport::Refused(Refusal::Failed(
                                    BROKEN,
                                ))))
                            }
                        },
                        claim: occurrence.clone(),
                        position_limit: crate::plan::MODEL_BASED_POSITIONS,
                    },
                })
            };
            let source_clause = &self.source_clause;
            let evaluator_clause = &self.source_clause;
            let Some(package_models) = self.source.subject_models() else {
                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
            };
            let mut owned = Vec::with_capacity(evaluator_clause.identity().aliases().len());
            for alias in evaluator_clause.identity().aliases() {
                match ModelSystem::for_hyper_alias_with_package_models(
                    simulation.clone(),
                    evaluator_clause,
                    alias.as_str(),
                    package_models,
                    &mut exec,
                ) {
                    Ok(system) => owned.push(system),
                    Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                }
            }
            let slot_of = |name: &str| {
                evaluator_clause
                    .identity()
                    .aliases()
                    .iter()
                    .position(|alias| alias.as_str() == name)
            };
            let systems: Vec<_> = match evaluator_clause
                .quantifiers()
                .iter()
                .map(|quantifier| {
                    slot_of(quantifier.model_alias()).and_then(|slot| owned.get(slot))
                })
                .collect::<Option<Vec<_>>>()
            {
                Some(systems) => systems,
                None => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
            };
            if single_existential {
                return self.single_existential(
                    &prepare_check,
                    source_clause,
                    evaluator_clause,
                    simulation.clone(),
                    &systems,
                    form,
                    limits,
                    evidence_mode,
                    &mut exec,
                    &mut accounting,
                    output_admission,
                );
            }
            let letters = match CheckedHyperLetters::for_evaluator(
                self.input.evaluator,
                evaluator_clause,
                systems.clone(),
                &exec,
            ) {
                Ok(letters) => letters,
                Err(fsl_eval::simulation::model::LettersRefusal::ReferenceBindingsAdmission(
                    failure,
                )) => return Ok(EngineReport::Refused(admission(&failure))),
                Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
                    return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                        stop,
                    )))
                }
                Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
            };
            let matcher = CheckedStepMatch::for_evaluator(self.input.evaluator, evaluator_clause);
            let retained = limits.engines.item_budget(cancel);
            search_parameters(
                &mut accounting,
                &simulation,
                form.reductions.constraint.as_deref(),
            );
            let used_reductions = std::cell::Cell::new(false);
            let search = self.limits.effective_model_check_search();
            let subjects = evaluator_clause
                .identity()
                .aliases()
                .iter()
                .map(|_| ModelSubject {
                    simulation: simulation.clone(),
                    proof_bounds: Vec::new(),
                })
                .collect();
            let outcome = match check_hyper_capturing_reductions(
                HyperCheckRequest {
                    fingerprint: search.fingerprint,
                    spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
                    clause: source_clause,
                    evaluator_clause,
                    subjects,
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
                Err(refusal) => return Ok(EngineReport::Refused(model_refusal(refusal, &exec))),
            };
            let confirm_finding = search.fingerprint.is_some()
                && matches!(&outcome, fsl_replay::HyperOutcome::Violated { .. });
            let settled = if evidence_mode.is_checked() || confirm_finding {
                let certificate = match prepare_check(&exec) {
                    Ok(certificate) => certificate,
                    Err(report) => return Ok(*report),
                };
                let selected_instance = match &outcome {
                    fsl_replay::HyperOutcome::Violated { counterexample, .. } => {
                        counterexample.instance.clone()
                    }
                    _ => Vec::new(),
                };
                fsl_replay::settle_package_hyper_check(
                    outcome,
                    &fsl_replay::HyperSettlementRequest {
                        limits: form.limits,
                        requested: &form.requested_limits,
                        replay: fsl_replay::HyperReplayRequest {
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
                fsl_replay::settle_hyper_check_unchecked(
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
                            source_clause.form().as_ref(),
                            used_reductions.get(),
                        )
                    });
                    match super::reference_output::hyper(
                        &record,
                        Some(occurrence),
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
                    if matches!(*original, fsl_replay::ProductClosureRefusal::Identity(_)) =>
                {
                    EngineReport::Refused(super::items::product_settlement_refusal(*original)?)
                }
                Err(refusal) => match refusal.allocation_requested() {
                    Some(requested) => EngineReport::Refused(super::items::native_construction(
                        fsl_eval::simulation::ExpansionFailure::allocation(requested),
                    )),
                    None => EngineReport::Refused(Refusal::Failed(BROKEN)),
                },
            })
        })();
        report.map(|report| report.with_accounting(accounting))
    }

    #[implements("FR-940-AC-17", "FR-181-AC-10")]
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-621-AC-37")]
    #[implements("FR-255-AC-49")]
    fn single_existential<'p>(
        &self,
        prepare_check: &impl Fn(
            &EvalContext<'_>,
        )
            -> Result<fsl_replay::PackageHyperClosureRequest<'p>, Box<EngineReport>>,
        source_clause: &filament_checked::model::hyper::CheckedHyperClause,
        evaluator_clause: &CheckedHyperClause,
        simulation: ModelSimulationRequest<'_>,
        systems: &[&ModelSystem<'_>],
        form: &TemporalItem,
        limits: AnalyzeLimits,
        evidence_mode: EvidenceMode,
        exec: &mut EvalContext<'_>,
        accounting: &mut AccountingCapture,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<EngineReport, super::AnalyzeRefusal> {
        use fsl_replay::{StateGraphMethod, StateGraphPropertyForm, TerminalValue};

        if !source_clause.parameters().is_empty() {
            return Ok(EngineReport::Refused(Refusal::Unsupported(
                super::items::NOT_YET,
            )));
        }
        let [system] = systems else {
            return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
        };
        let mut budgets = form.limits;
        if let Some(samples) = form.witness_samples {
            budgets.witness_samples = samples;
        }
        let subject = ModelSubject {
            simulation: simulation.clone(),
            proof_bounds: Vec::new(),
        };
        let letters = match CheckedHyperLetters::for_evaluator(
            self.input.evaluator,
            evaluator_clause,
            vec![*system],
            exec,
        ) {
            Ok(letters) => letters,
            Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
                return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                    stop,
                )))
            }
            Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
        };
        search_parameters(accounting, &simulation, None);
        let search = limits.effective_model_check_search();
        let run = match crate::model_check::check_single_existential_capturing(
            crate::model_check::SingleExistentialRequest {
                fingerprint: search.fingerprint,
                spill_memory_ceiling_bytes: search.spill_memory_ceiling_bytes,
                clause: source_clause,
                evaluator_clause,
                subject,
                letters: &letters,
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
        match super::hyper_route::preflight_run_end(run.run_end) {
            Ok(Some(cause)) => return Ok(EngineReport::Refused(Refusal::Incomplete(cause))),
            Ok(None) => {}
            Err(()) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
        }
        let needs_confirmation = search.fingerprint.is_some()
            && source_clause.profile()
                != filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension;
        let certificate = if evidence_mode.is_checked()
            || (needs_confirmation
                && run
                    .instances
                    .iter()
                    .any(super::hyper_route::hp5_confirmation))
        {
            match prepare_check(exec) {
                Ok(certificate) => Some(certificate),
                Err(report) => return Ok(*report),
            }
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
            let settled = if let Some(certificate) = certificate.as_ref().filter(|_| {
                evidence_mode.is_checked() || super::hyper_route::hp5_confirmation(&instance)
            }) {
                fsl_replay::settle_package_existential(
                    certificate,
                    instance,
                    &method,
                    output_owner,
                    exec,
                )
            } else {
                fsl_replay::settle_existential_unchecked(
                    system,
                    source_clause,
                    instance,
                    &method,
                    exec,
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
            let wire = if let Some(evidence) = settled.evidence.as_ref() {
                let reference = match (
                    source_clause
                        .parameters()
                        .first()
                        .map(|parameter| parameter.object()),
                    evidence.over().first(),
                ) {
                    (Some(declared), Some(instance)) => {
                        match system.written_reference(
                            declared.clone(),
                            instance,
                            exec.bounds(),
                            exec.builder(),
                        ) {
                            Ok(Ok(reference)) => Some(reference),
                            Ok(Err(_)) => {
                                return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)))
                            }
                            Err(stop) => {
                                return Ok(EngineReport::Refused(
                                    super::items::kernel_stop_refusal(stop),
                                ))
                            }
                        }
                    }
                    (None, None) => None,
                    _ => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                };
                match fsl_replay::graph_evidence_wire(
                    evidence,
                    StateGraphPropertyForm::Possible,
                    source_clause
                        .parameters()
                        .first()
                        .map(|parameter| parameter.name()),
                    reference.as_ref(),
                    source_clause.occurrence(),
                ) {
                    Ok(wire) => Some(wire),
                    Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                }
            } else {
                None
            };
            let refuted = matches!(
                settled.record.value().native_value(),
                TerminalValue::Refuted
            );
            let proved = matches!(
                settled.record.value().native_value(),
                TerminalValue::Proved { .. }
            );
            reports.push(super::GraphReport {
                backend_instance: None,
                backend_counterexample: None,
                backend_evidence: None,
                record: settled.record,
                instance: None,
                exploration,
                counterexample: if refuted { wire.clone() } else { None },
                evidence: if !refuted { wire } else { None },
                certificate_document: None,
                checker: (proved && evidence_mode.is_checked())
                    .then_some(fsl_replay::CertificateChecker::ProductClosure),
            });
            if refuted {
                break;
            }
        }
        if reports.is_empty() {
            let cause = if simulation.initial.is_empty() {
                fsl_replay::InconclusiveCause::NoInitialState
            } else {
                fsl_replay::InconclusiveCause::NoInstance
            };
            return Ok(super::instance_records::undecided(
                cause,
                &method,
                budgets.witness_samples,
            ));
        }
        Ok(super::reference_output::graph(
            system,
            super::instance_records::single_existential_item(
                reports,
                exec.bounds(),
                exec.builder(),
            ),
            exec,
        ))
    }
}
