// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248's layer-6 entry: rebuild the schedulability subject from checked
//! package evidence, then independently recompute the reported outcome.

use filament_exact::{Cancel, Identifier};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

use crate::certificate::closed_form::task_set::{admit_schedule_subject, admit_task_set};
use crate::certificate::source::{SourcePhase, SourceRequest, SourceResult};
use crate::execute::refusal::ReplayRefusal;
use crate::{
    ClosedFormCheck, ClosedFormOutcome, ClosedFormScheduleClaim, ClosedFormTask, ReplayRequest,
    ScheduleSubject, TaskSetRefusal,
};
use std::ops::ControlFlow;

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

/// The exact claim and certificate associated with a source request.
pub struct ClosedFormInput<'a> {
    claim: &'a ClaimTriple,
    result: &'a ClosedFormResult,
    cancel: &'a Cancel,
}

/// Validate the obligation before paying for source compilation.
#[implements("FR-201-AC-87")]
fn prepare_closed_form<'a>(
    request: ReplayRequest,
    packages: &'a ModelPackageInput,
    item: &fsl_package_base::ObligationIdentity,
    claim: &'a ClaimTriple,
    result: &'a ClosedFormResult,
    cancel: &'a Cancel,
) -> Result<SourceRequest<'a, ClosedFormInput<'a>>, CertificateRefusal> {
    let claim_identity = fsl_package_base::ObligationIdentity::from_claim_occurrence(claim)
        .map_err(CertificateRefusal::ObligationIdentity)?;
    if item != &result.originating_obligation || result.originating_obligation != claim_identity {
        return Err(CertificateRefusal::ObligationIdentityMismatch {
            item: item.clone(),
            result: result.originating_obligation.clone(),
            claim: claim_identity,
        });
    }
    let limits = request.limits();
    Ok(SourceRequest::new(
        Ok(request),
        packages,
        &[],
        limits,
        ClosedFormInput {
            claim,
            result,
            cancel,
        },
    ))
}

/// Read the recompiled task set and independently check the evidence in exact rationals.
#[implements("FR-248-AC-1", "FR-201-AC-87")]
pub fn check_closed_form<'a>(
    step: SourcePhase<
        (
            ReplayRequest,
            &'a ModelPackageInput,
            &'a fsl_package_base::ObligationIdentity,
            &'a ClaimTriple,
            &'a ClosedFormResult,
            &'a Cancel,
        ),
        SourceResult<ClosedFormInput<'a>>,
    >,
) -> Result<ControlFlow<ClosedFormCheck, SourceRequest<'a, ClosedFormInput<'a>>>, CertificateRefusal>
{
    match step {
        SourcePhase::Input((request, packages, item, claim, result, cancel)) => {
            prepare_closed_form(request, packages, item, claim, result, cancel)
                .map(ControlFlow::Continue)
        }
        SourcePhase::Compiled(source) => check_task_set(source).map(ControlFlow::Break),
    }
}

#[implements("FR-248-AC-1")]
fn check_task_set(
    source: SourceResult<ClosedFormInput<'_>>,
) -> Result<ClosedFormCheck, CertificateRefusal> {
    let ClosedFormInput {
        claim,
        result,
        cancel,
    } = source.subject;
    let (_, _, recompiled) = source.compiled.map_err(CertificateRefusal::Recompile)?;
    let checked = recompiled.checked.package();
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
    let claim = match checked_claim.claim() {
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
    let subject = admit_schedule_subject(task_set, claim).map_err(CertificateRefusal::TaskSet)?;
    Ok(crate::recompute(&subject, &result.outcome, cancel))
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
