// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248's layer-6 entry: rebuild the schedulability subject from checked
//! package evidence, then independently recompute the reported outcome.

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_contract_model::{
    CheckedLiteralRead, CheckedLiteralValue, CheckedNodeId, CheckedSchedulabilityKind,
    CheckedSchedulingPolicy, CheckedTaskArrival, CheckedTaskCriticality,
};
use filament_exact::{Identifier, Integer, Rational, SemanticStop, Stop};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_package_read::bare::BarePackage;
use ix_trace_rs::implements;

use crate::certificate::closed_form::recompute::ClosedFormCheck;
use crate::certificate::closed_form::settle::ClosedFormSettlement;
use crate::certificate::closed_form::task_set::{admit_schedule_subject, admit_task_set};
use crate::certificate::exact_ops;
use crate::execute::refusal::ReplayRefusal;
use crate::{
    ClosedFormOutcome, ClosedFormScheduleClaim, ClosedFormTask, QualifiedName, ScheduleSubject,
    TaskSetRefusal,
};

/// The claim occurrence selected by FR-454: `[node, "claim", ordinal]`.
pub type ClaimTriple = OccurrenceKey;

/// The closed-form result together with the identity of its originating
/// obligation.
#[derive(Debug)]
pub struct ClosedFormResult {
    /// The obligation whose schedulability claim was analyzed.
    pub originating_obligation: fsl_package_base::ObligationIdentity,
    /// The analysis outcome and its evidence.
    pub outcome: ClosedFormOutcome,
}

/// Why the closed-form check could not obtain a checked schedulability
/// subject from the request.
#[derive(Debug)]
pub enum CertificateRefusal {
    /// Recompilation or package checking refused the request.
    Recompile(ReplayRefusal),
    /// The requested claim occurrence does not resolve to a checked
    /// schedulability claim with a task set.
    ClaimRootUnresolved,
    /// The checked task set or claim cannot form an admitted replay subject.
    TaskSet(TaskSetRefusal),
    /// A checked identifier cannot be represented by the replay API.
    InvalidIdentifier(String),
    /// A `claim`/`schedulability` row member of the package cannot be read.
    MalformedRow,
    /// The claim occurrence ordinal cannot be represented in O-09.
    ObligationIdentity(fsl_package_base::ObligationIdentityError),
    /// The selected item, reported outcome, and claim occurrence do not
    /// identify the same schedulability obligation.
    ObligationIdentityMismatch {
        /// The identity selected by the caller.
        item: fsl_package_base::ObligationIdentity,
        /// The identity carried by the closed-form result.
        result: fsl_package_base::ObligationIdentity,
        /// The identity derived from the selected claim occurrence.
        claim: fsl_package_base::ObligationIdentity,
    },
}

/// The schedulability subject the checker admitted itself, for one claim
/// (FR-248-AC-6). Its only constructors read the checked package
/// ([`CheckedSchedule::from_checked`]) or the package's rows
/// ([`CheckedSchedule::from_package`]); no caller supplies a task set, a claim
/// or a subject, so a verdict over it is a verdict over the claim it names.
#[derive(Debug)]
pub struct CheckedSchedule {
    subject: ScheduleSubject,
    claim: ClaimTriple,
}

impl CheckedSchedule {
    /// Admit the schedule of the claim at `claim` from the checked package.
    ///
    /// # Errors
    /// The outer error is a stop of `exec`'s bounds or storage. The inner
    /// [`CertificateRefusal::ClaimRootUnresolved`] when the package holds no
    /// schedulability claim there; the task-set and identifier refusals when
    /// the checked task set or claim cannot form a subject.
    #[implements("FR-248-AC-1", "FR-248-AC-5", "FR-248-AC-6")]
    pub fn from_checked(
        checked: &fsl_package_base::CheckedPackage,
        claim: &ClaimTriple,
        exec: &EvalContext<'_>,
    ) -> Result<Result<Self, CertificateRefusal>, Stop> {
        let model = checked.checked().task_sets();
        let mut found = None;
        for candidate in model.claims() {
            let occurrence = fsl_semantics::source::schedule_claim_occurrence(
                candidate,
                exec.bounds(),
                exec.builder(),
            )?;
            if occurrence.as_ref() == Some(claim) {
                found = Some(candidate);
                break;
            }
        }
        let Some(checked_claim) = found else {
            return Ok(Err(CertificateRefusal::ClaimRootUnresolved));
        };
        let Some(source_set) = model.task_set_of(checked_claim) else {
            return Ok(Err(CertificateRefusal::ClaimRootUnresolved));
        };
        let name = match identifier(source_set.name(), exec)? {
            Some(name) => name,
            None => {
                return Ok(Err(CertificateRefusal::InvalidIdentifier(
                    source_set.name().to_owned(),
                )))
            }
        };
        let Ok(set_name) = crate::QualifiedName::new(vec![name]) else {
            return Ok(Err(CertificateRefusal::ClaimRootUnresolved));
        };
        let mut tasks = Vec::new();
        exact_ops::growth(&mut tasks, source_set.tasks().len(), exec)?;
        for task in source_set.tasks() {
            match convert_task(task, exec)? {
                Ok(task) => tasks.push(task),
                Err(refusal) => return Ok(Err(refusal)),
            }
        }
        let task_set = match admit_task_set(set_name, tasks, exec)? {
            Ok(task_set) => task_set,
            Err(refusal) => return Ok(Err(CertificateRefusal::TaskSet(refusal))),
        };
        let schedule = match checked_claim.claim() {
            filament_checked::model::task::ScheduleClaim::Schedulable(policy) => {
                ClosedFormScheduleClaim::Schedulable(*policy)
            }
            filament_checked::model::task::ScheduleClaim::Response { task, bound } => {
                let Some(task) = identifier(task, exec)? else {
                    return Ok(Err(CertificateRefusal::InvalidIdentifier(task.clone())));
                };
                ClosedFormScheduleClaim::Response {
                    task,
                    bound: exact_ops::copy_rational(bound, exec)?,
                }
            }
        };
        Ok(admit_schedule_subject(task_set, schedule, exec)?
            .map(|subject| Self {
                subject,
                claim: claim.clone(),
            })
            .map_err(CertificateRefusal::TaskSet))
    }

    /// Admit the schedule of the claim at `declaration` and `ordinal` from the
    /// package's admitted `claim`/`schedulability` rows. The checker finds the
    /// row itself; no caller selects it.
    ///
    /// # Errors
    /// The outer error is a stop of `exec`'s bounds or storage. The inner
    /// [`CertificateRefusal::ClaimRootUnresolved`] when the package holds no
    /// such row; [`CertificateRefusal::MalformedRow`] when a row member cannot
    /// be read; the task-set refusals when the rows cannot form a subject.
    #[implements("FR-248-AC-1", "FR-248-AC-5", "FR-248-AC-6")]
    pub fn from_package(
        package: &BarePackage<'_>,
        declaration: &CheckedNodeId,
        ordinal: u64,
        exec: &EvalContext<'_>,
    ) -> Result<Result<Self, CertificateRefusal>, Stop> {
        let Ok(roots) = fsl_package_read::schedulability_roots(
            package.package(),
            exec.bounds(),
            exec.builder(),
        )?
        else {
            return Ok(Err(CertificateRefusal::MalformedRow));
        };
        let Some(root) = roots.iter().find(|root| {
            root.claim().declaration() == declaration
                && root.claim().occurrence().ordinal == ordinal
        }) else {
            return Ok(Err(CertificateRefusal::ClaimRootUnresolved));
        };
        match schedule_of(root, exec)? {
            Ok(subject) => Ok(Ok(Self {
                subject,
                claim: root.occurrence().clone(),
            })),
            Err(refusal) => Ok(Err(refusal)),
        }
    }

    /// Recompute `outcome`'s evidence over the admitted subject.
    #[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3", "FR-248-AC-6")]
    pub fn recompute(
        &self,
        outcome: &ClosedFormOutcome,
        exec: &EvalContext<'_>,
    ) -> ClosedFormCheck {
        super::recompute::recompute(&self.subject, outcome, exec)
    }

    /// The verdict `outcome` settles as once the checker has recomputed it
    /// over the admitted subject (FR-248), with the claim it admitted.
    ///
    /// # Errors
    ///
    /// A semantic or physical kernel stop of the recomputation, which has no
    /// stop record and settles nothing, unchanged.
    #[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3", "FR-248-AC-6")]
    pub fn settle(
        &self,
        outcome: ClosedFormOutcome,
        exec: &EvalContext<'_>,
    ) -> Result<ClosedFormSettlement, filament_exact::Stop> {
        super::settle::settle(&self.subject, self.claim.clone(), outcome, exec)
    }
}

/// A row-read refusal, or a stop of the caller's bounds or storage.
type RowRead<T> = Result<Result<T, CertificateRefusal>, Stop>;

/// The subject the schedulability row `root` states.
fn schedule_of(
    root: &fsl_package_read::SchedulabilityRoot<'_>,
    exec: &EvalContext<'_>,
) -> RowRead<ScheduleSubject> {
    let claim = root.claim();
    let mut tasks = Vec::new();
    exact_ops::growth(&mut tasks, claim.tasks().len(), exec)?;
    for task in claim.tasks() {
        match row_task(&task, exec)? {
            Ok(task) => tasks.push(task),
            Err(refusal) => return Ok(Err(refusal)),
        }
    }
    let schedule = match claim.kind() {
        CheckedSchedulabilityKind::Schedulable => {
            ClosedFormScheduleClaim::Schedulable(match claim.policy() {
                CheckedSchedulingPolicy::FixedPriority => SchedulingPolicy::FixedPriority,
                CheckedSchedulingPolicy::Edf => SchedulingPolicy::Edf,
                CheckedSchedulingPolicy::Amc => SchedulingPolicy::Amc,
            })
        }
        CheckedSchedulabilityKind::Response => {
            let (Some(task), Some(bound)) = (
                claim.response_task(),
                claim.response_bound(exec.bounds(), exec.builder())?,
            ) else {
                return Ok(Err(CertificateRefusal::MalformedRow));
            };
            let (Ok(task), Ok(bound)) = (row_identifier(task, exec)?, row_rational(&bound, exec)?)
            else {
                return Ok(Err(CertificateRefusal::MalformedRow));
            };
            ClosedFormScheduleClaim::Response { task, bound }
        }
    };
    let Ok(name) = row_identifier("TaskSet", exec)? else {
        return Ok(Err(CertificateRefusal::MalformedRow));
    };
    let Ok(name) = QualifiedName::new(vec![name]) else {
        return Ok(Err(CertificateRefusal::MalformedRow));
    };
    let task_set = match admit_task_set(name, tasks, exec)? {
        Ok(task_set) => task_set,
        Err(refusal) => return Ok(Err(CertificateRefusal::TaskSet(refusal))),
    };
    Ok(admit_schedule_subject(task_set, schedule, exec)?.map_err(CertificateRefusal::TaskSet))
}

/// `text` as an identifier under the caller's bounds; `None` when it is no
/// identifier. Any other stop of the caller's bounds or storage stays a stop.
fn identifier(text: &str, exec: &EvalContext<'_>) -> Result<Option<Identifier>, Stop> {
    match Identifier::construct(text.to_owned(), exec.bounds(), exec.builder()) {
        Ok(name) => Ok(Some(name)),
        Err(Stop::Semantic(SemanticStop::InvalidIdentifier)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

fn row_identifier(name: &str, exec: &EvalContext<'_>) -> RowRead<Identifier> {
    Ok(identifier(name, exec)?.ok_or(CertificateRefusal::MalformedRow))
}

fn row_rational(read: &CheckedLiteralRead<'_>, exec: &EvalContext<'_>) -> RowRead<Rational> {
    match &read.value {
        CheckedLiteralValue::Rational {
            numerator,
            denominator,
        } if !denominator.is_zero() => Ok(Ok(exact_ops::ratio(numerator, denominator, exec)?)),
        CheckedLiteralValue::Integer(value) => Ok(Ok(exact_ops::whole(value, exec)?)),
        _ => Ok(Err(CertificateRefusal::MalformedRow)),
    }
}

/// A row member read under the caller's bounds, its refusal returned.
macro_rules! row {
    ($read:expr) => {
        match $read? {
            Ok(value) => value,
            Err(refusal) => return Ok(Err(refusal)),
        }
    };
}

fn row_task(
    task: &filament_contract_model::CheckedSchedulabilityTaskRef<'_>,
    exec: &EvalContext<'_>,
) -> RowRead<ClosedFormTask> {
    let (bounds, storage) = (exec.bounds(), exec.builder());
    let period = row!(row_rational(&task.period(bounds, storage)?, exec));
    let lo = row!(row_rational(&task.wcet(bounds, storage)?, exec));
    let wcet = match task.wcet_hi(bounds, storage)? {
        Some(hi) => Wcet::Dual {
            lo,
            hi: row!(row_rational(&hi, exec)),
        },
        None => Wcet::Single(lo),
    };
    let priority = match task.priority(bounds, storage)? {
        Some(CheckedLiteralRead {
            value: CheckedLiteralValue::Integer(value),
            ..
        }) => match Integer::to_u64(&value) {
            Some(priority) => Some(priority),
            None => return Ok(Err(CertificateRefusal::MalformedRow)),
        },
        Some(_) => return Ok(Err(CertificateRefusal::MalformedRow)),
        None => None,
    };
    Ok(Ok(ClosedFormTask {
        name: row!(row_identifier(task.name(), exec)),
        arrival: match task.arrival() {
            CheckedTaskArrival::Periodic => Arrival::Periodic { period },
            CheckedTaskArrival::Sporadic => Arrival::Sporadic {
                min_interarrival: period,
            },
        },
        deadline: row!(row_rational(&task.deadline(bounds, storage)?, exec)),
        wcet,
        priority,
        criticality: match task.criticality() {
            CheckedTaskCriticality::Lo => Criticality::Lo,
            CheckedTaskCriticality::Hi => Criticality::Hi,
        },
        jitter: row!(row_rational(&task.jitter(bounds, storage)?, exec)),
        blocking: row!(row_rational(&task.blocking(bounds, storage)?, exec)),
    }))
}

fn convert_task(
    task: &filament_checked::model::task::Task,
    exec: &EvalContext<'_>,
) -> RowRead<ClosedFormTask> {
    let Some(name) = identifier(task.name(), exec)? else {
        return Ok(Err(CertificateRefusal::InvalidIdentifier(
            task.name().to_owned(),
        )));
    };
    let copy = |value: &Rational| exact_ops::copy_rational(value, exec);
    Ok(Ok(ClosedFormTask {
        name,
        arrival: match task.arrival() {
            Arrival::Periodic { period } => Arrival::Periodic {
                period: copy(period)?,
            },
            Arrival::Sporadic { min_interarrival } => Arrival::Sporadic {
                min_interarrival: copy(min_interarrival)?,
            },
        },
        deadline: copy(task.deadline())?,
        wcet: match task.wcet() {
            Wcet::Single(budget) => Wcet::Single(copy(budget)?),
            Wcet::Dual { lo, hi } => Wcet::Dual {
                lo: copy(lo)?,
                hi: copy(hi)?,
            },
        },
        priority: task.priority(),
        criticality: task.criticality(),
        jitter: copy(task.jitter())?,
        blocking: copy(task.blocking())?,
    }))
}
