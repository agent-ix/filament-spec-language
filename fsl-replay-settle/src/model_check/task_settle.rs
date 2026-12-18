// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native task refutation issuance from the original checked replay request.

use std::num::NonZeroU64;

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, SearchPolicy};
use fsl_foundation::task_transition::TaskProductTransition;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay_base::certificate::subject::vocabulary::{CheckedSubject, SubjectPackage};
use fsl_replay_base::model_check::counterexample::TemporalCounterexample;
use fsl_replay_base::proof_result::transfer_context::TransferOwner;
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_certificate_check::certificate::task_product::TaskProductTraceReplayRefusal;
use fsl_replay_certificate_check::certificate::zone_certificate::TaskReplayResources;
use fsl_replay_certificate_check::model_check::replay::{
    replay_task_product_counterexample_under, ModelTraceObservation,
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

/// Independently replay the request data and seal its refutation immediately.
/// An observation returned by a caller is never accepted as authority.
/// The original replay meter, identity and cancellation are used unchanged;
/// newly retained subject metadata is funded only after replay reproduces.
#[implements("FR-289-AC-3", "FR-237-AC-16", "FR-1030-AC-13")]
pub fn settle_task_counterexample(
    request_index: RequestIndex,
    backend: BackendId,
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    max_clocks: NonZeroU64,
    payload: &TemporalCounterexample<TaskProductTransition>,
    resources: &mut TaskReplayResources<'_>,
    output: &mut OutputAdmission,
) -> Result<Option<crate::TerminalRecord>, TaskTerminalRefusal> {
    settle_task_counterexample_under(
        request_index,
        backend,
        subject,
        claim,
        max_clocks,
        payload,
        resources,
        output,
        SearchPolicy::V1,
    )
}

/// Independently replay and seal the refutation under the selected task policy.
///
/// # Errors
/// As [`settle_task_counterexample`].
pub fn settle_task_counterexample_under(
    request_index: RequestIndex,
    backend: BackendId,
    subject: &CheckedSubject<'_>,
    claim: &OccurrenceKey,
    max_clocks: NonZeroU64,
    payload: &TemporalCounterexample<TaskProductTransition>,
    resources: &mut TaskReplayResources<'_>,
    output: &mut OutputAdmission,
    policy: SearchPolicy,
) -> Result<Option<crate::TerminalRecord>, TaskTerminalRefusal> {
    let result = replay_task_product_counterexample_under(
        subject, claim, max_clocks, payload, resources, policy,
    )?;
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
        claim,
        &subject.binding,
        None,
        false,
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
