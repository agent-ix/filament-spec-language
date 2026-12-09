// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-7 item over a checked schedulability or response claim (FR-246,
//! FR-633): the claim's task set, with its WCETs, blocking terms and jitter,
//! is part of the checked claim, so the checked package is everything the
//! item needs. EN-7 decides it in closed form (FR-247) and FR-248's map
//! settles it after the independent recomputation agrees.

use ix_trace_rs::implements;

use crate::task_admission::schedule as admission;

use filament_exact::Identifier;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::{
    Arrival, ClosedFormAnalysis, ClosedFormOutcome, Criticality, DeclineCode, MissEvidence,
    ProofRefusalCause, QualifiedName, ScheduleClaim, ScheduleSubject, SchedulingPolicy, Task,
    TaskSetRefusal, TerminalValue, Wcet,
};
use fsl_route::Mode;
use fsl_semantics::check::{self as checked, Capability, DeclarationFamily};

use super::{AnalyzeItem, EngineReport, Refusal};
use crate::schedulability::{self, manifest, ScheduleLimits};

/// What EN-7 reported for one item: FR-248's settled value and the outcome
/// whose evidence it settled.
#[derive(Debug)]
pub(crate) struct ClosedFormReport {
    /// The value FR-248's map settled the outcome as.
    pub(crate) value: TerminalValue,
    /// EN-7's outcome, with its evidence.
    pub(crate) outcome: ClosedFormOutcome,
    /// FSpec FR-419's `schedulability-miss` counterexample of a miss.
    pub(crate) miss: Option<serde_json::Value>,
}

/// Why a checked claim has no closed-form subject.
enum Lowering {
    /// The package holds no checked schedulability claim at `claim`, or no
    /// task set it is over.
    Absent,
    /// The checked task set or claim names a value the subject refuses.
    Refused(TaskSetRefusal),
}

#[derive(Debug)]
pub(super) enum ClosedFormRetentionError {
    /// The request owner's output limit rejected source retention.
    OutputAdmission {
        /// The original stopped outcome.
        original: fsl_replay::ClosedFormOutcome,
        /// The owner's typed refusal.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// Retention returned a terminal value outside the incomplete forms.
    UnexpectedTerminal(fsl_replay::TerminalValue),
}

/// The EN-7 item of the checked claim at `claim`, or `None` when the package
/// holds no schedulability claim there.
pub(super) fn schedule_item<'a>(
    package: &CheckedPackage,
    request_index: RequestIndex,
    claim: &OccurrenceKey,
    max_demand_points: u64,
) -> Option<AnalyzeItem<'a>> {
    let (subject, name, unit) = match subject_of(package, claim) {
        Ok(found) => found,
        Err(Lowering::Absent) => return None,
        Err(Lowering::Refused(refusal)) => return Some(refused_item(request_index, refusal)),
    };
    Some(subject_item(
        request_index,
        subject,
        name,
        unit,
        max_demand_points,
    ))
}

/// The EN-7 item of a checked task set's `refusal`: the declined item the
/// source and the package routes both settle a task set the subject refuses.
pub(super) fn refused_item<'a>(
    request_index: RequestIndex,
    refusal: TaskSetRefusal,
) -> AnalyzeItem<'a> {
    let diagnostic = CatalogCode::new(refusal.code().as_str(), refusal.cause());
    item(request_index, move |_| {
        EngineReport::Refused(Refusal::Declined(
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(refusal.code()),
            diagnostic,
        ))
    })
}

/// The EN-7 item over the closed-form `subject` of the claim `name`, whose
/// task set's time unit is `unit`. Both routes build their item here, so a
/// task set settles identically from the source's checked rows and from a
/// package's admitted rows.
pub(super) fn subject_item<'a>(
    request_index: RequestIndex,
    subject: ScheduleSubject,
    name: String,
    unit: String,
    max_demand_points: u64,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        request_index,
        Capability::Schedulability,
        Some(DeclarationFamily::RealTime),
        Mode::Unbounded,
        manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, output_owner| {
            let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
                request_index,
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            );
            super::accounting::update(&mut accounting, |record| {
                record.set_limit("max_demand_points", max_demand_points)
            });
            let outcome =
                schedulability::analyze(&subject, &ScheduleLimits { max_demand_points }, cancel);
            let miss = miss_wire(&name, &unit, &subject, &outcome);
            let (value, outcome) = match settle_analyzed(&subject, outcome, output_owner, cancel) {
                Ok(pair) => pair,
                Err(ClosedFormRetentionError::OutputAdmission { original, failure }) => {
                    return Err(super::AnalyzeRefusal::ClosedFormRetention {
                        subject,
                        original: Box::new(original),
                        miss,
                        accounting: Box::new(accounting),
                        failure,
                    })
                }
                Err(ClosedFormRetentionError::UnexpectedTerminal(terminal)) => {
                    return Err(super::AnalyzeRefusal::ClosedFormRetentionInvariant {
                        subject,
                        terminal,
                        miss,
                        accounting: Box::new(accounting),
                    })
                }
            };
            super::accounting::update(&mut accounting, |record| {
                super::settlement::accounting::value_stop(record, &value)
            });
            Ok(EngineReport::ClosedForm(Box::new(ClosedFormReport {
                value,
                outcome,
                miss,
            }))
            .with_accounting(accounting))
        },
    )
}

/// FR-248's verdict map over EN-7's outcome: an owned stop is retained under
/// the output owner (FSpec-FR-331-AC-87), and every claimed verdict settles
/// only after the checker's independent recomputation agrees.
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3", "FSpec-FR-331-AC-87")]
pub(super) fn settle_analyzed(
    subject: &ScheduleSubject,
    outcome: fsl_replay::ClosedFormOutcome,
    owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &filament_exact::Cancel,
) -> Result<(TerminalValue, fsl_replay::ClosedFormOutcome), ClosedFormRetentionError> {
    use filament_semantic_value::catalog::Category;
    use fsl_replay::{Certification, InconclusiveCause, ProofBasis};

    match outcome {
        fsl_replay::ClosedFormOutcome::Stopped(cause) => {
            match TerminalValue::Incomplete(cause).try_split_for_retention(owner) {
                Ok((terminal, original)) => match stopped_outcome(original) {
                    Ok(outcome) => Ok((terminal, outcome)),
                    Err(terminal) => Err(ClosedFormRetentionError::UnexpectedTerminal(terminal)),
                },
                Err((original, failure)) => match stopped_outcome(original) {
                    Ok(original) => {
                        Err(ClosedFormRetentionError::OutputAdmission { original, failure })
                    }
                    Err(terminal) => Err(ClosedFormRetentionError::UnexpectedTerminal(terminal)),
                },
            }
        }
        fsl_replay::ClosedFormOutcome::StoppedShared(cause) => Ok((
            TerminalValue::IncompleteShared(std::sync::Arc::clone(&cause)),
            fsl_replay::ClosedFormOutcome::StoppedShared(cause),
        )),
        outcome @ fsl_replay::ClosedFormOutcome::Schedulable(_) => Ok((
            checked_claim(
                subject,
                &outcome,
                Category::Success,
                TerminalValue::Proved {
                    basis: ProofBasis::ClosedForm {
                        analysis: subject.analysis(),
                    },
                    certification: Certification::Certified,
                },
                cancel,
            ),
            outcome,
        )),
        outcome @ fsl_replay::ClosedFormOutcome::Miss(_) => Ok((
            checked_claim(
                subject,
                &outcome,
                Category::Violation,
                TerminalValue::Refuted,
                cancel,
            ),
            outcome,
        )),
        outcome @ fsl_replay::ClosedFormOutcome::SufficientTestFailed(_) => Ok((
            checked_claim(
                subject,
                &outcome,
                Category::Inconclusive,
                TerminalValue::Inconclusive(InconclusiveCause::SufficientTestFailed),
                cancel,
            ),
            outcome,
        )),
    }
}

/// The stop outcome of an incomplete terminal the retention split returned.
#[implements("FSpec-FR-331-AC-87")]
fn stopped_outcome(value: TerminalValue) -> Result<fsl_replay::ClosedFormOutcome, TerminalValue> {
    match value {
        TerminalValue::Incomplete(cause) => Ok(fsl_replay::ClosedFormOutcome::Stopped(cause)),
        TerminalValue::IncompleteShared(cause) => {
            Ok(fsl_replay::ClosedFormOutcome::StoppedShared(cause))
        }
        terminal => Err(terminal),
    }
}

/// The claimed verdict, kept only when the checker's recomputation agrees.
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3")]
fn checked_claim(
    subject: &ScheduleSubject,
    outcome: &fsl_replay::ClosedFormOutcome,
    claimed: filament_semantic_value::catalog::Category,
    agreed: TerminalValue,
    cancel: &filament_exact::Cancel,
) -> TerminalValue {
    use filament_semantic_value::catalog::Category;
    use fsl_replay::{ClosedFormCheck, DisagreementCause, IncompleteCause, InconclusiveCause};

    match fsl_replay::recompute(subject, outcome, cancel) {
        ClosedFormCheck::Agrees => agreed,
        ClosedFormCheck::Cancelled(source) => {
            TerminalValue::Incomplete(IncompleteCause::Cancelled { source })
        }
        ClosedFormCheck::Disagrees(_) => TerminalValue::Inconclusive(
            InconclusiveCause::ReplayParity(DisagreementCause::NoValue {
                proved: fsl_replay::ReplayResultVerdict::from_category(claimed),
                replayed: fsl_replay::ReplayResultVerdict::from_category(Category::Inconclusive),
            }),
        ),
    }
}

#[cfg(test)]
mod tests;

fn item<'a>(
    request_index: RequestIndex,
    work: impl FnOnce(&filament_exact::Cancel) -> EngineReport + 'a,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new(
        request_index,
        Capability::Schedulability,
        Some(DeclarationFamily::RealTime),
        Mode::Unbounded,
        manifest::BACKEND_ID,
        work,
    )
}

/// The closed-form subject of the checked claim at `claim`: its task set and
/// its claim, in the task set's one unit.
#[implements("FR-246-AC-4")]
fn subject_of(
    package: &CheckedPackage,
    claim: &OccurrenceKey,
) -> Result<(ScheduleSubject, String, String), Lowering> {
    let model = package.graph().task_sets();
    let checked = model
        .claims()
        .iter()
        .find(|checked| checked.occurrence().as_ref() == Some(claim))
        .ok_or(Lowering::Absent)?;
    let set = model.task_set_of(checked).ok_or(Lowering::Absent)?;
    let name = QualifiedName::new(vec![identifier(&set.name)?]).map_err(|_| Lowering::Absent)?;
    let tasks = set.tasks.iter().map(task).collect::<Result<Vec<_>, _>>()?;
    let task_set = admission::task_set(name, tasks).map_err(Lowering::Refused)?;
    let claim = match &checked.claim {
        checked::ScheduleClaim::Schedulable(policy) => ScheduleClaim::Schedulable(match policy {
            checked::SchedulingPolicy::FixedPriority => SchedulingPolicy::FixedPriority,
            checked::SchedulingPolicy::Edf => SchedulingPolicy::Edf,
            checked::SchedulingPolicy::Amc => SchedulingPolicy::Amc,
        }),
        checked::ScheduleClaim::Response { task, bound } => ScheduleClaim::Response {
            task: identifier(task)?,
            bound: bound.clone(),
        },
    };
    let subject = admission::subject(task_set, claim).map_err(Lowering::Refused)?;
    let unit = set
        .unit
        .as_ref()
        .map(|unit| unit.name.clone())
        .unwrap_or_default();
    Ok((subject, checked.name.clone(), unit))
}

fn identifier(name: &str) -> Result<Identifier, Lowering> {
    Identifier::new(name).map_err(|_| Lowering::Absent)
}

fn task(task: &checked::Task) -> Result<Task, Lowering> {
    Ok(Task {
        name: identifier(&task.name)?,
        arrival: match &task.arrival {
            checked::Arrival::Periodic { period } => Arrival::Periodic {
                period: period.clone(),
            },
            checked::Arrival::Sporadic { min_interarrival } => Arrival::Sporadic {
                min_interarrival: min_interarrival.clone(),
            },
        },
        deadline: task.deadline.clone(),
        wcet: match &task.wcet {
            checked::Wcet::Single(budget) => Wcet::Single(budget.clone()),
            checked::Wcet::Dual { lo, hi } => Wcet::Dual {
                lo: lo.clone(),
                hi: hi.clone(),
            },
        },
        priority: task.priority,
        criticality: match task.criticality {
            checked::Criticality::Lo => Criticality::Lo,
            checked::Criticality::Hi => Criticality::Hi,
        },
        jitter: task.jitter.clone(),
        blocking: task.blocking.clone(),
    })
}

/// FSpec FR-419's `schedulability-miss` counterexample of the miss `outcome`
/// reports over `subject` (FSL FR-621 "A refuted schedulability item"): every
/// time value an FR-181 rational in the task set's checked unit `unit`.
/// `None` for an outcome that is no miss, or a miss naming a task the set
/// does not hold.
#[implements("FR-248-AC-1", "FR-248-AC-3")]
pub(super) fn miss_wire(
    claim: &str,
    unit: &str,
    subject: &ScheduleSubject,
    outcome: &ClosedFormOutcome,
) -> Option<serde_json::Value> {
    let ClosedFormOutcome::Miss(evidence) = outcome else {
        return None;
    };
    let rational = |value: &filament_exact::Rational| {
        serde_json::json!({
            "type": "rational",
            "numerator": value.numerator().as_big().to_string(),
            "denominator": value.denominator().as_big().to_string(),
        })
    };
    let miss = match evidence {
        MissEvidence::FixedPriority {
            task,
            job,
            iterates,
        } => {
            let found = subject
                .task_set()
                .tasks()
                .iter()
                .find(|found| &found.name == task)?;
            let last = iterates.last()?;
            let offset = filament_exact::Rational::from_integer(filament_exact::Integer::from(
                i128::from(*job),
            ))
            .mul(admission::interval(&found.arrival));
            let response = last.add(&found.jitter).sub(&offset);
            let bound = match subject.claim() {
                ScheduleClaim::Response { bound, .. } => bound.clone(),
                ScheduleClaim::Schedulable(_) => found.deadline.clone(),
            };
            let mut miss = serde_json::json!({
                "kind": "response",
                "task": task.as_str(),
                "job": job.to_string(),
                "iterates": iterates.iter().map(&rational).collect::<Vec<_>>(),
                "response": rational(&response),
                "bound": rational(&bound),
            });
            if admission::analysis(subject) == ClosedFormAnalysis::AmcRtb {
                miss["mode"] = serde_json::json!("lo");
            }
            miss
        }
        MissEvidence::Edf(witness) => serde_json::json!({
            "kind": "demand",
            "t": rational(&witness.t),
            "demand": rational(&witness.demand),
        }),
        MissEvidence::Utilization(utilization) => serde_json::json!({
            "kind": "utilization",
            "utilization": rational(utilization),
        }),
    };
    Some(serde_json::json!({
        "type": "schedulability-miss",
        "claim": claim,
        "analysis": admission::analysis(subject),
        "unit": unit,
        "miss": miss,
    }))
}
