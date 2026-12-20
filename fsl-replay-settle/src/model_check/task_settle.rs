// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native task refutation issuance from the original checked replay request.

use std::num::NonZeroU64;

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_foundation::task_transition::TaskProductTransition;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::certificate::subject::vocabulary::{CheckedSubject, SubjectPackage};
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_base::proof_result::transfer_context::TransferOwner;
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_certificate_check::certificate::task_product::TaskProductTraceReplayRefusal;
use fsl_replay_certificate_check::certificate::zone_certificate::TaskReplayResources;
use fsl_replay_certificate_check::model_check::replay::{
    replay_task_product_counterexample, ModelTraceObservation,
};
use ix_trace_rs::implements;

/// The original independent replay or terminal-retention refusal.
#[derive(Debug, thiserror::Error)]
pub enum TaskTerminalRefusal {
    /// The replay's complete native refusal.
    #[error(transparent)]
    Replay(#[from] TaskProductTraceReplayRefusal),
    /// The original invocation refused retaining its newly checked context.
    #[error("task terminal retention refused: {0}")]
    OutputAdmission(OutputAdmissionFailure),
}

/// The task-product counterexample to replay and the checked subject and
/// claim it refutes.
pub struct TaskCounterexample<'r, 's> {
    /// The checked subject the run explored.
    pub subject: &'r CheckedSubject<'s>,
    /// The refuted claim.
    pub claim: &'r OccurrenceKey,
    /// The run's live-clock ceiling.
    pub max_clocks: NonZeroU64,
    /// The counterexample the run reported.
    pub payload: &'r TemporalCounterexample<TaskProductTransition>,
}

/// Independently replay the request data and seal its refutation immediately.
/// An observation returned by a caller is never accepted as authority.
/// The original replay meter, identity and cancellation are used unchanged;
/// newly retained subject metadata is funded only after replay reproduces.
#[implements("FR-289-AC-3", "FR-237-AC-16", "FR-1030-AC-13")]
pub fn settle_task_counterexample(
    request_index: RequestIndex,
    backend: BackendId,
    counterexample: TaskCounterexample<'_, '_>,
    resources: &mut TaskReplayResources<'_, '_>,
    output: &mut OutputAdmission,
) -> Result<Option<crate::TerminalRecord>, TaskTerminalRefusal> {
    let TaskCounterexample {
        subject,
        claim,
        max_clocks,
        payload,
    } = counterexample;
    let result =
        replay_task_product_counterexample(subject, claim, max_clocks, payload, resources)?;
    if !matches!(
        result.observation(),
        ModelTraceObservation::Reproduced { .. }
    ) {
        return Ok(None);
    }
    let package = match subject.package {
        SubjectPackage::Source { package, .. } => package.checked().package_name(),
        SubjectPackage::Package(input) => input.package().package().name(),
    };
    crate::settling::admit_transfer_context(package, claim, &subject.binding, None, output)
        .map_err(TaskTerminalRefusal::OutputAdmission)?;
    let owner = match subject.package {
        SubjectPackage::Source { package, .. } => TransferOwner::Source(package.shared_graph()),
        SubjectPackage::Package(input) => TransferOwner::Admitted {
            binding: input.package().package().admission_binding(),
            package: package.to_owned(),
        },
    };
    let record = crate::settling::refuted_record(request_index, backend, None);
    let context = crate::settling::transfer_context(
        owner,
        crate::settling::TransferSubject {
            claim,
            binding: &subject.binding,
            abstract_initial: None,
            stutter_closure: false,
        },
        &TerminalValue::Refuted,
        filament_checked::model::capability::Capability::Schedulability,
        None,
        None,
    );
    Ok(Some(crate::settling::retain_transfer_context(
        record,
        Some(context),
    )))
}
