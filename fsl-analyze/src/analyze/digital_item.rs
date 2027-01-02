// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-1 item that decides an authored temporal clause of a closed timed
//! subject on FR-243's digital-clock route, for an item naming
//! `options.method` `digital-clocks` (FR-632): explicit-state search over
//! the subject's integer-clock reading ([`crate::model_check::digital`]),
//! settled by FR-625's map with basis `exhaustive`. Checked mode replays
//! its counterexample with FR-237's timed replay. A subject or claim that is
//! not closed is declined `invalid-input` before any search, naming the strict
//! constraint or interval, and a closed claim digitisation does not preserve
//! is declined with `not_digitisable` (FR-243).

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelSystem, TimedSubjectRefusal, TimedSystem, DEFAULT_MAX_CLOCKS,
};
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::RequestIndex;
use fsl_replay::outcome::accounting::{AccountingSettlement, ItemAccounting};
use fsl_replay::{
    settle_model_check, settle_model_check_unchecked, CertificateRequest, DeclineCode,
    ModelCheckOutcome, NotDigitisable, ProofRefusalCause, ReplayTargetMembers, RequestTargetWire,
    TimedReplay,
};
use fsl_route::Mode;
use ix_trace_rs::implements;
use serde_json::{json, Map};

use super::clause_item::{clause_name, ReplayInputs, ReplayShape, CLAUSE_TRANSCRIPT};
use super::items::{admission, BROKEN, CLAUSE_FAMILY, NOT_YET};
use super::timed_item::{certificate_simulation, subject_refusal, timed_model};
use super::{
    AnalyzeItem, AnalyzeLimits, ClauseItemRefusal, EngineReport, Refusal, SourceProvision,
    SubjectBinding, TemporalItem,
};
use crate::model_check::digital::{
    check_digital_with_search, DigitalLimits, DigitalRefusal, DigitalRequest, Strict,
};
use crate::model_check::manifest as en1;

/// FR-243's digital-clock item for the authored clause at `key` over the
/// timed subject of `package`, or `None` when the package holds no such
/// clause or no timed model.
#[implements("FR-1051-AC-4")]
#[implements("FR-128-AC-20")]
#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-126-AC-33", "FR-126-AC-35", "FR-621-AC-37")]
pub(super) fn digital_clause_item<'a>(
    analysis: &super::RunInput<'a>,
    binding: &SubjectBinding<'a>,
    limits: AnalyzeLimits,
    provision: &'a SourceProvision,
    key: &OccurrenceKey,
    index: RequestIndex,
    form: &'a TemporalItem,
    evidence_mode: EvidenceMode,
) -> Option<AnalyzeItem<'a>> {
    let package = analysis.package;
    let node = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.identity() == key.node() && node.claim() == key.origin())?;
    let model = timed_model(package)?;
    let facts = package.checker_record().temporal_clause_facts_of(node)?;
    let (binding, form, input, invocation, source_observation) = (
        binding.clone(),
        form.clone(),
        analysis.model.clone(),
        analysis.invocation.clone(),
        analysis.source_observation.clone(),
    );
    let output_claim = key.clone();
    Some(
        AnalyzeItem::new_with_output_admission(
            index,
            Capability::TemporalSatisfaction,
            CLAUSE_FAMILY,
            Mode::Bounded,
            en1::BACKEND_ID,
            move |cancel, _engine, _claim, _diagnostic, owner| {
                let mut accounting = ItemAccounting::new(index, AccountingSettlement::Result);
                let root = limits.route_root(cancel);
                let mut exec = root.exec();
                let report = (|| {
                    if !digital_form_supported(node.clause(), &form) {
                        return Ok(EngineReport::Refused(Refusal::Unsupported(NOT_YET)));
                    }
                    let simulation = || certificate_simulation(&input, &binding, limits, &form);
                    let system = match ModelSystem::new(simulation(), &mut exec) {
                        Ok(system) => system,
                        Err(failure) => return Ok(EngineReport::Refused(admission(&failure))),
                    };
                    let max_clocks = form.max_clocks.unwrap_or(DEFAULT_MAX_CLOCKS);
                    let timed =
                        match TimedSystem::with_max_clocks(&system, &model, max_clocks, &exec) {
                            Ok(timed) => timed,
                            Err(refusal) => {
                                return Ok(EngineReport::Refused(subject_refusal(&refusal)))
                            }
                        };
                    let Some(model_facts) =
                        package.checker_record().timed_model_facts_of(timed.model())
                    else {
                        return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                    };
                    let letters = match system.clause_letters(node, &exec) {
                        Ok(letters) => letters,
                        Err(fsl_eval::simulation::model::LettersRefusal::Stopped(stop)) => {
                            return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(
                                stop,
                            )))
                        }
                        Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                    };
                    let request = DigitalRequest {
                        subject: &timed,
                        clause: node.clause(),
                        facts,
                        model_facts,
                        letters: &letters,
                        limits: digital_limits(&form),
                    };
                    let search = limits.effective_model_check_search();
                    let outcome = match check_digital_with_search(
                        &request,
                        search,
                        Some(&mut accounting),
                        &mut exec,
                    ) {
                        Ok(outcome) => outcome,
                        Err(refusal) => {
                            return Ok(digital_claim_report(
                                &letters,
                                &output_claim,
                                EngineReport::Refused(digital_refusal(&refusal, &exec)),
                            ));
                        }
                    };
                    let confirm_inexact_finding = search.fingerprint.is_some()
                        && matches!(&outcome.outcome, ModelCheckOutcome::Violated { .. });
                    let record = if evidence_mode.is_checked() || confirm_inexact_finding {
                        let name = match clause_name(node, exec.bounds(), exec.builder()) {
                            Ok(name) => name,
                            Err(ClauseItemRefusal::Stopped(stop)) => {
                                return Ok(EngineReport::Refused(
                                    super::items::kernel_stop_refusal(stop),
                                ));
                            }
                            Err(_) => return Ok(EngineReport::Refused(Refusal::Failed(BROKEN))),
                        };
                        let inputs = ReplayInputs {
                            cancel,
                            reference_budget: super::clause_item::replay_budget(system.input()),
                            backend: en1::BACKEND_ID,
                            package,
                            binding: &binding,
                            limits: &limits,
                            provision,
                            max_candidates: form.max_candidates,
                            timed: Some(TimedReplay {
                                model: model.clone(),
                                exploration: fsl_eval::simulation::ExplorationLimits::default(),
                                max_clocks,
                                digital: true,
                            }),
                            stutter_closure: false,
                            invocation: invocation.as_ref(),
                            source_observation: source_observation.as_ref(),
                        };
                        // The closure checker reads no digital-clock product: the
                        // proof settles `uncertified` with no certificate (FR-625).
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
                        let Some(subject) = super::checked_subject(&simulation(), proof_bounds)
                        else {
                            return Ok(EngineReport::Refused(Refusal::Failed(BROKEN)));
                        };
                        let claim = fsl_replay::node_occurrence(node);
                        let certificate = CertificateRequest {
                            temporal_clock_selections: &[],
                            subject,
                            package_provision: Ok(None),
                            item: fsl_replay::CheckItem::Clause { claim: &claim },
                            smt_encoding: form.smt_encoding.unwrap_or_default(),
                        };
                        settle_model_check(
                            outcome.outcome,
                            fsl_replay::ModelSettlementRequest {
                                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                                reading: inputs.timed.clone(),
                                certificate: &certificate,
                                limits: &form.limits,
                                replay: super::clause_item::source_replay_data(
                                    &inputs,
                                    ReplayShape {
                                        target: RequestTargetWire::state_clause(name.clone()),
                                        members: ReplayTargetMembers::state_clause(name.clone()),
                                        node: node.identity().clone(),
                                        occurrence: OccurrenceKey::new(
                                            node.identity().clone(),
                                            node.claim().clone(),
                                        ),
                                        transcript: CLAUSE_TRANSCRIPT,
                                    },
                                ),
                            },
                            owner,
                            &mut exec,
                        )
                    } else {
                        settle_digital_unchecked(outcome.outcome, &form.limits, owner, &mut exec)
                    };
                    finish_digital(
                        &system,
                        &letters,
                        record,
                        outcome.non_zeno,
                        &output_claim,
                        &exec,
                    )
                })();
                report.map(|report| report.with_accounting(accounting))
            },
        )
        .claimed(key.clone()),
    )
}

pub(super) fn digital_form_supported(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
    form: &TemporalItem,
) -> bool {
    form.abstract_subject.is_none()
        && form.stutter_closure.is_none()
        && form.fairness == clause.fairness()
}

pub(super) fn digital_limits(form: &TemporalItem) -> DigitalLimits {
    DigitalLimits {
        max_states: u64::try_from(form.limits.limits.max_states).unwrap_or(u64::MAX),
        max_transitions: u64::try_from(form.limits.limits.max_transitions).unwrap_or(u64::MAX),
        max_automaton_states: form.limits.max_automaton_states,
    }
}

pub(super) fn settle_digital_unchecked(
    outcome: ModelCheckOutcome,
    limits: &fsl_replay::ModelCheckLimits,
    owner: &mut fsl_foundation::budget::OutputAdmission,
    exec: &mut EvalContext<'_>,
) -> Result<fsl_replay::ModelCheckRecord, fsl_replay::ModelCheckSettlementError> {
    let outcome = match outcome {
        ModelCheckOutcome::Violated { counterexample, stats } => {
            ModelCheckOutcome::ViolatedUnchecked { counterexample, stats }
        }
        outcome => outcome,
    };
    settle_model_check_unchecked(outcome, limits, owner, exec)
}

pub(super) fn finish_digital(
    system: &ModelSystem<'_>,
    letters: &fsl_eval::simulation::model::ClauseLetters<'_, '_>,
    record: Result<fsl_replay::ModelCheckRecord, fsl_replay::ModelCheckSettlementError>,
    non_zeno: Option<fsl_replay::NonZeno>,
    claim: &OccurrenceKey,
    exec: &EvalContext<'_>,
) -> Result<EngineReport, super::AnalyzeRefusal> {
    let record = match record {
        Ok(record) => record,
        Err(stop) => return Ok(EngineReport::Refused(super::items::model_settlement_refusal(stop)?)),
    };
    let over = match record
        .counterexample()
        .or_else(|| record.finding())
        .and_then(|found| found.over_binding.as_ref())
        .map(|instance| letters.instance_reference(instance, exec))
        .transpose()
    {
        Ok(over) => over.flatten(),
        Err(stop) => return Ok(EngineReport::Refused(super::items::kernel_stop_refusal(stop))),
    };
    let report =
        super::reference_output::clause(system, Box::new(record), over, non_zeno, Some(claim), exec);
    Ok(digital_claim_report(letters, claim, report))
}

pub(super) fn digital_claim_report(
    letters: &fsl_eval::simulation::model::ClauseLetters<'_, '_>,
    claim: &OccurrenceKey,
    report: EngineReport,
) -> EngineReport {
    match letters.take_use_failure() {
        Some(failure) => super::reference_output::consuming_use(report, failure, claim),
        None => report,
    }
}

/// FR-243 "Refusals": a strict constraint or interval declines the item
/// `invalid-input` naming it, before any search; a clause with no claim
/// automaton the route reads is unsupported, as EN-6 reads it.
#[implements("FR-126-AC-35")]
pub(super) fn digital_refusal(refusal: &DigitalRefusal, exec: &EvalContext<'_>) -> Refusal {
    match refusal {
        DigitalRefusal::SpillStorage(error) => super::items::model_refusal(
            crate::model_check::ModelCheckRefusal::SpillStorage(error.clone()),
            exec,
        ),
        DigitalRefusal::SpillMemoryCeiling => {
            super::items::model_refusal(
                crate::model_check::ModelCheckRefusal::SpillMemoryCeiling,
                exec,
            )
        }
        DigitalRefusal::Strict(strict) => {
            let mut detail = Map::new();
            match strict {
                Strict::Constraint(span) => {
                    detail.insert(
                        "strict_constraint".to_owned(),
                        json!({"start": span.start, "end": span.end}),
                    );
                }
                Strict::PackageConstraint(node) => {
                    detail.insert(
                        "strict_constraint".to_owned(),
                        json!({"package_node": node.package()}),
                    );
                }
                Strict::Interval(interval) => {
                    detail.insert("strict_interval".to_owned(), json!(interval));
                }
            }
            Refusal::declined_with_detail(
                ProofRefusalCause::InvalidInput,
                DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                CatalogCode::new("invalid_runtime_input", "strict-clock-constraint"),
                detail,
            )
        }
        DigitalRefusal::NotDigitisable(declined) => not_digitisable(*declined),
        DigitalRefusal::UnsupportedForm => Refusal::Unsupported(NOT_YET),
        DigitalRefusal::Instances(refusal) => {
            subject_refusal(&TimedSubjectRefusal::NotSimulated(refusal.clone()))
        }
        DigitalRefusal::Atom(_) | DigitalRefusal::Fault(_) => Refusal::Failed(BROKEN),
    }
}

/// FR-243: an item digitisation does not preserve declines `invalid-input`
/// with FSpec FR-272's `not_digitisable` member, before any search.
#[implements("FR-243-AC-5", "FR-243-AC-6", "FR-243-AC-7")]
pub(super) fn not_digitisable(declined: NotDigitisable) -> Refusal {
    let Ok(member) = serde_json::to_value(declined) else {
        return Refusal::Failed(BROKEN);
    };
    let mut detail = Map::new();
    detail.insert(NotDigitisable::MEMBER.to_owned(), member);
    Refusal::declined_with_detail(
        ProofRefusalCause::InvalidInput,
        DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
        NotDigitisable::CATALOG,
        detail,
    )
}
