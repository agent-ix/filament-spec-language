// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EN-7 item over a checked schedulability or response claim (FR-246,
//! FR-633): the claim's task set, with its WCETs, blocking terms and jitter,
//! is part of the checked claim, so the checked package is everything the
//! item needs. EN-7 decides it in closed form (FR-247) and FR-248's map
//! settles it after the independent recomputation agrees.

use ix_trace_rs::implements;

use crate::task_admission::schedule as admission;

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_exact::Identifier;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::RequestIndex;
use fsl_package::CheckedPackage;
use fsl_replay::TerminalValue::{Incomplete, IncompleteShared};
use fsl_replay::{
    task_set_refusal_cause, task_set_refusal_code, CheckedSchedule, ClosedFormAnalysis,
    ClosedFormOutcome, ClosedFormScheduleClaim, ClosedFormTask, DeclineCode, MissEvidence,
    ProofRefusalCause, QualifiedName, ScheduleSubject, TaskSetRefusal, TerminalValue,
};
use fsl_route::Mode;

use super::{AnalyzeItem, EngineReport, Refusal};
use crate::schedulability::{self, manifest, ScheduleLimits};

/// What EN-7 reported for one item: FR-248's settled value and the outcome
/// whose evidence it settled.
#[derive(Debug)]
pub(crate) struct ClosedFormReport {
    /// The value FR-248's map settled the outcome as.
    pub(crate) terminal: fsl_replay::TerminalRecord,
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
    /// A bounded read or copy stopped while constructing the subject.
    Stopped(filament_exact::Stop),
}

#[derive(Debug)]
pub(super) enum ClosedFormRetentionError {
    /// The request owner's output limit rejected source retention.
    OutputAdmission {
        /// The original stopped outcome.
        original: Box<fsl_replay::ClosedFormOutcome>,
        /// The owner's typed refusal.
        failure: fsl_foundation::budget::OutputAdmissionFailure,
    },
    /// Retention returned a terminal value outside the incomplete forms.
    UnexpectedTerminal(Box<fsl_replay::TerminalValue>),
}

/// The EN-7 item of the checked claim at `claim`, or `None` when the package
/// holds no schedulability claim there.
pub(super) fn schedule_item<'a>(
    package: &CheckedPackage,
    request_index: RequestIndex,
    claim: &OccurrenceKey,
    max_demand_points: u64,
    limits: super::AnalyzeLimits,
    read_exec: &fsl_eval::context::EvalContext<'_>,
) -> Option<AnalyzeItem<'a>> {
    let (subject, name, unit) = match subject_of(package, claim, read_exec) {
        Ok(found) => found,
        Err(Lowering::Absent) => return None,
        Err(Lowering::Refused(refusal)) => return Some(refused_item(request_index, refusal)),
        Err(Lowering::Stopped(stop)) => {
            return Some(item(request_index, move |_| {
                EngineReport::Refused(super::items::kernel_stop_refusal(stop))
            }))
        }
    };
    let admitted = match CheckedSchedule::from_checked(package, claim, read_exec) {
        Ok(Ok(schedule)) => Some(schedule),
        Ok(Err(_)) => None,
        Err(stop) => {
            return Some(item(request_index, move |_| {
                EngineReport::Refused(super::items::kernel_stop_refusal(stop))
            }))
        }
    };
    Some(subject_item(
        request_index,
        claim.clone(),
        subject,
        admitted,
        name,
        unit,
        max_demand_points,
        limits,
    ))
}

/// The EN-7 item of a checked task set's `refusal`: the declined item the
/// source and the package routes both settle a task set the subject refuses.
pub(super) fn refused_item<'a>(
    request_index: RequestIndex,
    refusal: TaskSetRefusal,
) -> AnalyzeItem<'a> {
    let code = task_set_refusal_code(&refusal);
    let cause = task_set_refusal_cause(&refusal);
    let diagnostic = CatalogCode::new(code.as_str(), cause);
    item(request_index, move |_| {
        EngineReport::Refused(Refusal::Declined(
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(code),
            diagnostic,
        ))
    })
}

/// The EN-7 item over the closed-form `subject` of the claim `name`, whose
/// task set's time unit is `unit`. Both routes build their item here, so a
/// task set settles identically from the source's checked rows and from a
/// package's admitted rows.
#[implements("FR-289-AC-3", "FR-248-AC-6")]
pub(super) fn subject_item<'a>(
    request_index: RequestIndex,
    expected: OccurrenceKey,
    subject: ScheduleSubject,
    admitted: Option<CheckedSchedule>,
    name: String,
    unit: String,
    max_demand_points: u64,
    limits: super::AnalyzeLimits,
) -> AnalyzeItem<'a> {
    AnalyzeItem::new_with_output_admission(
        request_index,
        Capability::Schedulability,
        Some(DeclarationFamily::RealTime),
        Mode::Unbounded,
        manifest::BACKEND_ID,
        move |cancel, _engine, _claim, _diagnostic, _output_owner| {
            let root = limits.route_root(cancel);
            let mut exec = root.exec();
            let mut accounting = fsl_replay::outcome::accounting::ItemAccounting::new(
                request_index,
                fsl_replay::outcome::accounting::AccountingSettlement::Result,
            );
            super::accounting::update(&mut accounting, |record| {
                record.set_limit("max_demand_points", max_demand_points)
            });
            // The checker admitted this claim from the package itself; a producer
            // subject the checker refuses has no verdict to settle.
            let Some(schedule) = admitted.as_ref() else {
                return Ok(EngineReport::Refused(Refusal::Failed(super::items::BROKEN))
                    .with_accounting(accounting));
            };
            let outcome = schedulability::analyze(
                &subject,
                &ScheduleLimits { max_demand_points },
                exec.route(),
            );
            let miss = match miss_wire(&name, &unit, &subject, &outcome, &exec) {
                Ok(miss) => miss,
                Err(stop) => {
                    return Ok(EngineReport::Refused(
                        super::items::kernel_stop_refusal(stop),
                    ))
                }
            };
            let checked = match schedule.settle(outcome, &exec) {
                Ok(checked) => checked,
                Err(stop) => {
                    return Ok(EngineReport::Refused(
                        super::items::kernel_stop_refusal(stop),
                    ))
                }
            };
            let (terminal, outcome) = match fsl_replay::settle::closed_form_terminal(
                request_index, fsl_foundation::BackendId::new(manifest::BACKEND_ID),
                &expected, checked, exec.bounds(), exec.builder(),
            ) {
                Ok(pair) => pair,
                Err(fsl_replay::settle::ClosedFormTerminalRefusal::Retention(original, failure)) => {
                    let (value, _, _) = original.into_parts();
                    let original = match stopped_outcome(value) {
                        Ok(original) => original,
                        Err(terminal) => return Err(super::AnalyzeRefusal::ClosedFormRetentionInvariant {
                            subject: Box::new(subject), terminal, miss,
                            accounting: Box::new(accounting),
                        }),
                    };
                    return Err(super::AnalyzeRefusal::ClosedFormRetention {
                        subject: Box::new(subject),
                        original: Box::new(original),
                        miss,
                        accounting: Box::new(accounting),
                        failure,
                    })
                }
                Err(fsl_replay::settle::ClosedFormTerminalRefusal::ForeignClaim(original)) =>
                    return Err(super::AnalyzeRefusal::ClosedFormClaim(Box::new(original))),
            };
            super::accounting::update(&mut accounting, |record| {
                super::settlement::accounting::value_stop(record, terminal.value())
            });
            Ok(EngineReport::ClosedForm(Box::new(ClosedFormReport {
                terminal,
                outcome,
                miss,
            }))
            .with_accounting(accounting))
        },
    )
}

/// FR-248's verdict map over EN-7's outcome: an owned stop is retained under
/// the output owner (FSpec-FR-331-AC-87), and every claimed verdict is the
/// checker's own settlement over the subject it admitted for the claim, so
/// this code writes no certification (FR-248-AC-6).
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3", "FSpec-FR-331-AC-87")]
#[cfg(test)]
pub(super) fn settle_analyzed(
    schedule: &CheckedSchedule,
    outcome: fsl_replay::ClosedFormOutcome,
    owner: &mut fsl_foundation::budget::OutputAdmission,
    cancel: &filament_exact::Cancel,
) -> Result<(TerminalValue, fsl_replay::ClosedFormOutcome), ClosedFormRetentionError> {
    match outcome {
        fsl_replay::ClosedFormOutcome::Stopped(cause) => {
            match TerminalValue::Incomplete(cause).try_split_for_retention(owner) {
                Ok((terminal, original)) => match stopped_outcome(original) {
                    Ok(outcome) => Ok((terminal, outcome)),
                    Err(terminal) => Err(ClosedFormRetentionError::UnexpectedTerminal(terminal)),
                },
                Err((original, failure)) => match stopped_outcome(original) {
                    Ok(original) => Err(ClosedFormRetentionError::OutputAdmission {
                        original: Box::new(original),
                        failure,
                    }),
                    Err(terminal) => Err(ClosedFormRetentionError::UnexpectedTerminal(terminal)),
                },
            }
        }
        fsl_replay::ClosedFormOutcome::StoppedShared(cause) => Ok((
            TerminalValue::IncompleteShared(std::sync::Arc::clone(&cause)),
            fsl_replay::ClosedFormOutcome::StoppedShared(cause),
        )),
        outcome => {
            let (value, outcome, _) = schedule.settle(outcome, cancel).into_parts();
            match outcome {
                Some(outcome) => Ok((value, outcome)),
                None => Err(ClosedFormRetentionError::UnexpectedTerminal(Box::new(
                    value,
                ))),
            }
        }
    }
}

/// The stop outcome of an incomplete terminal the retention split returned.
#[implements("FSpec-FR-331-AC-87")]
fn stopped_outcome(
    value: TerminalValue,
) -> Result<fsl_replay::ClosedFormOutcome, Box<TerminalValue>> {
    match value {
        Incomplete(cause) => Ok(fsl_replay::ClosedFormOutcome::Stopped(cause)),
        IncompleteShared(cause) => Ok(ClosedFormOutcome::StoppedShared(cause)),
        terminal => Err(Box::new(terminal)),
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
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<(ScheduleSubject, String, String), Lowering> {
    let mut matching = None;
    let model = package.checked().task_sets();
    for checked in model.claims() {
        if fsl_semantics::source::schedule_claim_occurrence(
            checked,
            exec.bounds(),
            exec.builder(),
        )
        .map_err(Lowering::Stopped)?
        .as_ref()
            == Some(claim)
        {
            matching = Some(checked);
            break;
        }
    }
    let checked = matching.ok_or(Lowering::Absent)?;
    let set = model.task_set_of(checked).ok_or(Lowering::Absent)?;
    let name = QualifiedName::new(vec![identifier(set.name(), exec)?])
        .map_err(|_| Lowering::Absent)?;
    let tasks = set
        .tasks()
        .iter()
        .map(|checked_task| task(checked_task, exec))
        .collect::<Result<Vec<_>, _>>()?;
    let task_set = admission::task_set(name, tasks, exec.route()).map_err(|failure| match failure {
        admission::Admission::Stopped(stop) => Lowering::Stopped(stop),
        admission::Admission::Refused(refusal) => Lowering::Refused(refusal),
    })?;
    let claim = match &checked.claim() {
        filament_checked::model::task::ScheduleClaim::Schedulable(policy) => {
            ClosedFormScheduleClaim::Schedulable(*policy)
        }
        filament_checked::model::task::ScheduleClaim::Response { task, bound } => {
            ClosedFormScheduleClaim::Response {
                task: identifier(task, exec)?,
                bound: bound.checked_copy(exec.bounds(), exec.builder()).map_err(Lowering::Stopped)?,
            }
        }
    };
    let subject = admission::subject(task_set, claim, exec.route()).map_err(|failure| match failure {
        admission::Admission::Stopped(stop) => Lowering::Stopped(stop),
        admission::Admission::Refused(refusal) => Lowering::Refused(refusal),
    })?;
    let unit = set.unit().map(str::to_owned).unwrap_or_default();
    Ok((subject, checked.name().to_owned(), unit))
}

fn identifier(
    name: &str,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<Identifier, Lowering> {
    Identifier::construct(name.to_owned(), exec.bounds(), exec.builder()).map_err(Lowering::Stopped)
}

fn task(
    task: &filament_checked::model::task::Task,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<ClosedFormTask, Lowering> {
    use filament_checked::model::task::{Arrival, Wcet};
    let copy = |value: &filament_exact::Rational| {
        value.checked_copy(exec.bounds(), exec.builder()).map_err(Lowering::Stopped)
    };
    let arrival = match task.arrival() {
        Arrival::Periodic { period } => Arrival::Periodic { period: copy(period)? },
        Arrival::Sporadic { min_interarrival } => Arrival::Sporadic {
            min_interarrival: copy(min_interarrival)?,
        },
    };
    let wcet = match task.wcet() {
        Wcet::Single(value) => Wcet::Single(copy(value)?),
        Wcet::Dual { lo, hi } => Wcet::Dual {
            lo: copy(lo)?,
            hi: copy(hi)?,
        },
    };
    Ok(ClosedFormTask {
        name: identifier(task.name(), exec)?,
        arrival,
        deadline: copy(task.deadline())?,
        wcet,
        priority: task.priority(),
        criticality: task.criticality(),
        jitter: copy(task.jitter())?,
        blocking: copy(task.blocking())?,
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
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<Option<serde_json::Value>, filament_exact::Stop> {
    use filament_exact::RationalArithmetic;
    let ClosedFormOutcome::Miss(evidence) = outcome else {
        return Ok(None);
    };
    let rational = |value: &filament_exact::Rational| -> Result<serde_json::Value, filament_exact::Stop> {
        let numerator = fsl_foundation::scalar_wire::integer_text(
            value.numerator(),
            exec.bounds().limits().text_input_bytes,
            exec.bounds(),
            exec.builder(),
        )?;
        let denominator = fsl_foundation::scalar_wire::integer_text(
            value.denominator(),
            exec.bounds().limits().text_input_bytes,
            exec.bounds(),
            exec.builder(),
        )?;
        Ok(serde_json::json!({
            "type": "rational",
            "numerator": numerator,
            "denominator": denominator,
        }))
    };
    let miss = match evidence {
        MissEvidence::FixedPriority {
            task,
            job,
            iterates,
        } => {
            let Some(found) = subject
                .task_set()
                .tasks()
                .iter()
                .find(|found| &found.name == task) else {
                return Ok(None);
            };
            let Some(last) = iterates.last() else {
                return Ok(None);
            };
            let job_text = job.to_string();
            let job = filament_exact::Integer::from(i128::from(*job));
            let job = filament_exact::Rational::from_parts(
                &job,
                &filament_exact::Integer::one(),
                exec.bounds(),
                exec.builder(),
            )?;
            let arrival = admission::interval(&found.arrival)
                .checked_copy(exec.bounds(), exec.builder())?;
            let offset = rational_arithmetic(RationalArithmetic::Multiply(&job, &arrival), exec)?;
            let jitter = found.jitter.checked_copy(exec.bounds(), exec.builder())?;
            let sum = rational_arithmetic(RationalArithmetic::Add(last, &jitter), exec)?;
            let response = rational_arithmetic(
                RationalArithmetic::Subtract(&sum, &offset),
                exec,
            )?;
            let bound = match subject.claim() {
                ClosedFormScheduleClaim::Response { bound, .. } => {
                    bound.checked_copy(exec.bounds(), exec.builder())?
                }
                ClosedFormScheduleClaim::Schedulable(_) => {
                    found.deadline.checked_copy(exec.bounds(), exec.builder())?
                }
            };
            let iterates = iterates
                .iter()
                .map(&rational)
                .collect::<Result<Vec<_>, _>>()?;
            let response = rational(&response)?;
            let bound = rational(&bound)?;
            let mut miss = serde_json::json!({
                "kind": "response",
                "task": task.as_str(),
                "job": job_text,
                "iterates": iterates,
                "response": response,
                "bound": bound,
            });
            if admission::analysis(subject) == ClosedFormAnalysis::AmcRtb {
                miss["mode"] = serde_json::json!("lo");
            }
            miss
        }
        MissEvidence::Edf(witness) => serde_json::json!({
            "kind": "demand",
            "t": rational(&witness.t)?,
            "demand": rational(&witness.demand)?,
        }),
        MissEvidence::Utilization(utilization) => serde_json::json!({
            "kind": "utilization",
            "utilization": rational(utilization)?,
        }),
    };
    Ok(Some(serde_json::json!({
        "type": "schedulability-miss",
        "claim": claim,
        "analysis": admission::analysis(subject),
        "unit": unit,
        "miss": miss,
    })))
}

fn rational_arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<filament_exact::Rational, filament_exact::Stop> {
    match filament_exact::evaluate_rational_arithmetic(
        operation,
        None,
        exec.bounds(),
        exec.builder(),
    ) {
        filament_exact::Outcome::Completed(value) => Ok(value),
        filament_exact::Outcome::Stopped(stop) => Err(stop),
    }
}
