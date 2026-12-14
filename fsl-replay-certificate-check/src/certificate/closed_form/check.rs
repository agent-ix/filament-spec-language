// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248's layer-6 entry: rebuild the schedulability subject from checked
//! package evidence, then independently recompute the reported outcome.

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_contract_model::{
    CheckedLiteralRead, CheckedLiteralValue, CheckedNodeId, CheckedSchedulabilityKind,
    CheckedSchedulingPolicy, CheckedTaskArrival, CheckedTaskCriticality,
};
use filament_exact::{Cancel, Identifier, Integer, Rational};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_read::bare::BarePackage;
use ix_trace_rs::implements;

use crate::certificate::closed_form::recompute::ClosedFormCheck;
use crate::certificate::closed_form::settle::ClosedFormSettlement;
use crate::certificate::closed_form::task_set::{admit_schedule_subject, admit_task_set};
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
    /// [`CertificateRefusal::ClaimRootUnresolved`] when the package holds no
    /// schedulability claim there; the task-set and identifier refusals when
    /// the checked task set or claim cannot form a subject.
    #[implements("FR-248-AC-1", "FR-248-AC-5", "FR-248-AC-6")]
    pub fn from_checked(
        checked: &fsl_package_base::CheckedPackage,
        claim: &ClaimTriple,
    ) -> Result<Self, CertificateRefusal> {
        let model = checked.checked().task_sets();
        let checked_claim = model
            .claims()
            .iter()
            .find(|candidate| {
                fsl_semantics::source::schedule_claim_occurrence(candidate).as_ref() == Some(claim)
            })
            .ok_or(CertificateRefusal::ClaimRootUnresolved)?;
        let source_set = model
            .task_set_of(checked_claim)
            .ok_or(CertificateRefusal::ClaimRootUnresolved)?;
        let name = Identifier::new(source_set.name())
            .map_err(|_| CertificateRefusal::InvalidIdentifier(source_set.name().to_owned()))?;
        let task_set = admit_task_set(
            crate::QualifiedName::new(vec![name])
                .map_err(|_| CertificateRefusal::ClaimRootUnresolved)?,
            source_set
                .tasks()
                .iter()
                .map(convert_task)
                .collect::<Result<Vec<_>, _>>()?,
        )
        .map_err(CertificateRefusal::TaskSet)?;
        let schedule = match checked_claim.claim() {
            filament_checked::model::task::ScheduleClaim::Schedulable(policy) => {
                ClosedFormScheduleClaim::Schedulable(*policy)
            }
            filament_checked::model::task::ScheduleClaim::Response { task, bound } => {
                ClosedFormScheduleClaim::Response {
                    task: Identifier::new(task)
                        .map_err(|_| CertificateRefusal::InvalidIdentifier(task.clone()))?,
                    bound: bound.clone(),
                }
            }
        };
        let subject =
            admit_schedule_subject(task_set, schedule).map_err(CertificateRefusal::TaskSet)?;
        Ok(Self {
            subject,
            claim: claim.clone(),
        })
    }

    /// Admit the schedule of the claim at `declaration` and `ordinal` from the
    /// package's admitted `claim`/`schedulability` rows. The checker finds the
    /// row itself; no caller selects it.
    ///
    /// # Errors
    /// [`CertificateRefusal::ClaimRootUnresolved`] when the package holds no
    /// such row; [`CertificateRefusal::MalformedRow`] when a row member cannot
    /// be read; the task-set refusals when the rows cannot form a subject.
    #[implements("FR-248-AC-1", "FR-248-AC-5", "FR-248-AC-6")]
    pub fn from_package(
        package: &BarePackage<'_>,
        declaration: &CheckedNodeId,
        ordinal: u64,
    ) -> Result<Self, CertificateRefusal> {
        let roots = fsl_package_read::schedulability_roots(package.package())
            .map_err(|_| CertificateRefusal::MalformedRow)?;
        let root = roots
            .iter()
            .find(|root| {
                root.claim().declaration() == declaration
                    && root.claim().occurrence().ordinal == ordinal
            })
            .ok_or(CertificateRefusal::ClaimRootUnresolved)?;
        let claim = root.claim();
        let tasks = claim
            .tasks()
            .map(|task| row_task(&task))
            .collect::<Result<Vec<_>, _>>()?;
        let schedule = match claim.kind() {
            CheckedSchedulabilityKind::Schedulable => {
                ClosedFormScheduleClaim::Schedulable(match claim.policy() {
                    CheckedSchedulingPolicy::FixedPriority => SchedulingPolicy::FixedPriority,
                    CheckedSchedulingPolicy::Edf => SchedulingPolicy::Edf,
                    CheckedSchedulingPolicy::Amc => SchedulingPolicy::Amc,
                })
            }
            CheckedSchedulabilityKind::Response => ClosedFormScheduleClaim::Response {
                task: row_identifier(
                    claim
                        .response_task()
                        .ok_or(CertificateRefusal::MalformedRow)?,
                )?,
                bound: row_rational(
                    &claim
                        .response_bound()
                        .ok_or(CertificateRefusal::MalformedRow)?,
                )?,
            },
        };
        let name = QualifiedName::new(vec![row_identifier("TaskSet")?])
            .map_err(|_| CertificateRefusal::MalformedRow)?;
        let task_set = admit_task_set(name, tasks).map_err(CertificateRefusal::TaskSet)?;
        let subject =
            admit_schedule_subject(task_set, schedule).map_err(CertificateRefusal::TaskSet)?;
        Ok(Self {
            subject,
            claim: root.occurrence().clone(),
        })
    }

    /// The claim occurrence this schedule was admitted for.
    pub fn claim(&self) -> &ClaimTriple {
        &self.claim
    }

    /// Recompute `outcome`'s evidence over the admitted subject.
    #[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3", "FR-248-AC-6")]
    pub fn recompute(&self, outcome: &ClosedFormOutcome, cancel: &Cancel) -> ClosedFormCheck {
        super::recompute::recompute(&self.subject, outcome, cancel)
    }

    /// The verdict `outcome` settles as once the checker has recomputed it
    /// over the admitted subject (FR-248), with the claim it admitted.
    #[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3", "FR-248-AC-6")]
    pub fn settle(&self, outcome: ClosedFormOutcome, cancel: &Cancel) -> ClosedFormSettlement {
        super::settle::settle(&self.subject, self.claim.clone(), outcome, cancel)
    }
}

fn row_identifier(name: &str) -> Result<Identifier, CertificateRefusal> {
    Identifier::new(name).map_err(|_| CertificateRefusal::MalformedRow)
}

fn row_rational(read: &CheckedLiteralRead<'_>) -> Result<Rational, CertificateRefusal> {
    match &read.value {
        CheckedLiteralValue::Rational {
            numerator,
            denominator,
        } => Rational::new(numerator.clone(), denominator.clone())
            .map_err(|_| CertificateRefusal::MalformedRow),
        CheckedLiteralValue::Integer(value) => Ok(Rational::from_integer(value.clone())),
        _ => Err(CertificateRefusal::MalformedRow),
    }
}

fn row_task(
    task: &filament_contract_model::CheckedSchedulabilityTaskRef<'_>,
) -> Result<ClosedFormTask, CertificateRefusal> {
    let period = row_rational(&task.period())?;
    let wcet = match task.wcet_hi() {
        Some(hi) => Wcet::Dual {
            lo: row_rational(&task.wcet())?,
            hi: row_rational(&hi)?,
        },
        None => Wcet::Single(row_rational(&task.wcet())?),
    };
    let priority = match task.priority() {
        Some(CheckedLiteralRead {
            value: CheckedLiteralValue::Integer(value),
            ..
        }) => Some(Integer::to_u64(&value).ok_or(CertificateRefusal::MalformedRow)?),
        Some(_) => return Err(CertificateRefusal::MalformedRow),
        None => None,
    };
    Ok(ClosedFormTask {
        name: row_identifier(task.name())?,
        arrival: match task.arrival() {
            CheckedTaskArrival::Periodic => Arrival::Periodic { period },
            CheckedTaskArrival::Sporadic => Arrival::Sporadic {
                min_interarrival: period,
            },
        },
        deadline: row_rational(&task.deadline())?,
        wcet,
        priority,
        criticality: match task.criticality() {
            CheckedTaskCriticality::Lo => Criticality::Lo,
            CheckedTaskCriticality::Hi => Criticality::Hi,
        },
        jitter: row_rational(&task.jitter())?,
        blocking: row_rational(&task.blocking())?,
    })
}
fn convert_task(
    task: &filament_checked::model::task::Task,
) -> Result<ClosedFormTask, CertificateRefusal> {
    let name = Identifier::new(task.name())
        .map_err(|_| CertificateRefusal::InvalidIdentifier(task.name().to_owned()))?;
    Ok(ClosedFormTask {
        name,
        arrival: task.arrival().clone(),
        deadline: task.deadline().clone(),
        wcet: task.wcet().clone(),
        priority: task.priority(),
        criticality: task.criticality(),
        jitter: task.jitter().clone(),
        blocking: task.blocking().clone(),
    })
}
