// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement arms that run on their own stack frames, so the public analyze
//! entry fits the 512 KiB stack (FR-356-AC-9).

use ix_trace_rs::implements;

use super::{
    terminal, AnalyzeRecord, AnalyzeRefusal, BackendId, RequestIndex, Settlement,
    TaskProductReport, TerminalRecord, TerminalValue,
};

/// Run one settlement arm on its own stack frame and keep its record on the
/// heap: a debug build gives each arm's temporaries separate slots in the
/// enclosing frame, which the 512 KiB stack cannot hold.
#[implements("FR-356-AC-9")]
#[inline(never)]
pub(super) fn boxed_arm(arm: impl FnOnce() -> AnalyzeRecord) -> Box<AnalyzeRecord> {
    Box::new(arm())
}

/// [`boxed_arm`] for an arm that can refuse.
#[implements("FR-356-AC-9")]
#[inline(never)]
pub(super) fn fallible_arm(
    arm: impl FnOnce() -> Result<AnalyzeRecord, AnalyzeRefusal>,
) -> Result<Box<AnalyzeRecord>, AnalyzeRefusal> {
    arm().map(Box::new)
}

/// [`terminal`], building the terminal record outside the caller's frame.
#[implements("FR-356-AC-9")]
#[inline(never)]
pub(super) fn terminal_by(record: impl FnOnce() -> TerminalRecord) -> Settlement {
    terminal(record())
}

/// The record of a task-product search.
#[implements("FR-356-AC-9")]
#[inline(never)]
pub(super) fn task_product(
    index: RequestIndex,
    backend: BackendId,
    report: Box<TaskProductReport>,
    proof_value: Option<TerminalValue>,
) -> AnalyzeRecord {
    let settlement = if report.counterexample.is_some() {
        TerminalRecord::of_model_settlement(
            index,
            backend.clone(),
            TerminalValue::Refuted,
            report.temporal_counterexample.as_deref(),
        )
        .unwrap_or_else(|_| TerminalRecord::failed(index, backend.clone()))
    } else if let Some(value) = proof_value {
        TerminalRecord::of_model_settlement(
            index,
            backend.clone(),
            value,
            report.temporal_counterexample.as_deref(),
        )
        .unwrap_or_else(|_| TerminalRecord::failed(index, backend.clone()))
    } else {
        // FSpec FR-235 V-7, FR-331: a work-budget stop is `limit-reached`
        // for `max_task_product_work`; an open choice with its frontier
        // evidence is `unresolved-dynamics`; a closed search with no
        // accepted FR-418 certificate is `certificate-unchecked`. A stop
        // that fits none of them is an engine fault, never a limit.
        let cause = match &report.outcome {
            crate::zone_check::TaskProductSearchOutcome::Stopped {
                cause: crate::zone_check::TaskProductSearchStop::WorkLimit(value),
                ..
            } => Some(fsl_replay::IncompleteCause::LimitReached {
                limit: fsl_replay::ModelCheckLimit::TaskProductWork,
                value: *value,
                required: None,
            }),
            // FSpec FR-331: unresolved dynamics with its frontier
            // evidence is `bounded-search-incomplete`.
            crate::zone_check::TaskProductSearchOutcome::Stopped {
                cause:
                    crate::zone_check::TaskProductSearchStop::UnresolvedChoice
                    | crate::zone_check::TaskProductSearchStop::QueueOverflow,
                ..
            } if report.task_search.is_some() => {
                Some(fsl_replay::IncompleteCause::UnresolvedDynamics)
            }
            crate::zone_check::TaskProductSearchOutcome::Stopped {
                cause: crate::zone_check::TaskProductSearchStop::RegionClosureRequired,
                ..
            } => Some(fsl_replay::IncompleteCause::CertificateUnchecked),
            crate::zone_check::TaskProductSearchOutcome::Stopped {
                cause: crate::zone_check::TaskProductSearchStop::Cancelled(source),
                ..
            } => Some(fsl_replay::IncompleteCause::Cancelled { source: *source }),
            // Missing evidence, or a refutation whose counterexample did
            // not reproduce.
            crate::zone_check::TaskProductSearchOutcome::Stopped {
                cause:
                    crate::zone_check::TaskProductSearchStop::UnresolvedChoice
                    | crate::zone_check::TaskProductSearchStop::QueueOverflow,
                ..
            }
            | crate::zone_check::TaskProductSearchOutcome::Refuted(_) => None,
        };
        cause.map_or_else(
            || TerminalRecord::failed(index, backend.clone()),
            |cause| TerminalRecord::incomplete(index, backend.clone(), cause),
        )
    };
    AnalyzeRecord {
        task_product_counterexample: report.counterexample.clone().map(Box::new),
        backend_counterexample: report.backend_counterexample.clone(),
        task_product: Some(report),
        ..AnalyzeRecord::of(index, terminal(settlement))
    }
}
