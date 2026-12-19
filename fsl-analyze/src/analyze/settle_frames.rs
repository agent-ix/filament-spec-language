// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settlement arms that run on their own stack frames, so the public analyze
//! entry fits the 512 KiB stack (FR-356-AC-9).

use ix_trace_rs::implements;

use super::{
    terminal, AnalysisSettlement, AnalyzeRecord, AnalyzeRefusal, BackendId, DeclineCode,
    IncompleteCause, ProofRefusalCause, RequestIndex, TaskProductReport, TerminalRecord,
    TerminalValue,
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
pub(super) fn terminal_by(record: impl FnOnce() -> TerminalRecord) -> AnalysisSettlement {
    terminal(record())
}

/// The record of a task-product search.
#[implements("FR-356-AC-9")]
#[implements("FR-237-AC-16")]
#[implements("FR-255-AC-74")]
#[implements("FR-289-AC-3")]
#[inline(never)]
pub(super) fn task_product(
    index: RequestIndex,
    backend: BackendId,
    mut report: Box<TaskProductReport>,
    proof_value: Option<TerminalValue>,
) -> AnalyzeRecord {
    let settlement = if let Some(stop) = &report.readmission_stop {
        let (limit, value) = match stop {
            super::task_product_item::ReadmissionStop::Accounting(stop) => (
                fsl_replay::ModelCheckLimit::EvaluationMeter {
                    counter: stop.limit_kind,
                },
                stop.limit,
            ),
            // FR-255-AC-74: the checker's storage owner names its bound.
            super::task_product_item::ReadmissionStop::Storage(record) => (
                fsl_replay::ModelCheckLimit::StorageCheckerBytes,
                record.bound.unwrap_or(0),
            ),
        };
        TerminalRecord::incomplete(
            index,
            backend.clone(),
            IncompleteCause::LimitReached {
                limit,
                value,
                required: None,
            },
        )
    } else if report.counterexample.is_some() {
        report
            .native_refutation
            .take()
            .unwrap_or_else(|| TerminalRecord::failed(index, backend.clone()))
    } else if let Some(value) = proof_value {
        TerminalRecord::from_nonrefuting_value(index, backend.clone(), value)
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

#[implements("FR-281-AC-11")]
pub(super) fn settle_reference_output_error(
    index: RequestIndex,
    backend: BackendId,
    error: Box<fsl_replay::ReferenceOutputError>,
) -> AnalyzeRecord {
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_replay::{ReferenceCodecError, ReferenceOutputError};

    let code = error.catalog_code();
    let classified = if let Some(source) = error.cancellation() {
        TerminalRecord::incomplete(index, backend, IncompleteCause::Cancelled { source })
    } else if let ReferenceOutputError::Codec(ReferenceCodecError::Key {
        source: ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Limit(limit)),
        ..
    }) = error.as_ref()
    {
        TerminalRecord::incomplete(
            index,
            backend,
            IncompleteCause::LimitReached {
                limit: fsl_replay::ModelCheckLimit::IdentityInputBytes,
                value: limit.configured_bound(),
                required: None,
            },
        )
    } else {
        match fsl_foundation::Code::from_code(code.code()).map(|code| code.category()) {
            Some(filament_semantic_value::catalog::Category::Incomplete) => {
                TerminalRecord::incomplete(index, backend, IncompleteCause::ResourceExhausted)
            }
            Some(filament_semantic_value::catalog::Category::InternalFailure) => {
                TerminalRecord::failed(index, backend)
            }
            _ => TerminalRecord::declined_with(
                index,
                backend,
                ProofRefusalCause::InvalidInput,
                DeclineCode::Fsl(
                    fsl_foundation::Code::from_code(code.code())
                        .unwrap_or(fsl_foundation::Code::InvalidRuntimeInput),
                ),
                code,
            ),
        }
    }
    .with_reference_output_error(&error);
    let mut settled = AnalyzeRecord::of(index, terminal(classified));
    settled.reference_output_error = Some(error);
    settled
}

/// The record of an identity encoding refusal.
#[implements("FR-255-AC-1")]
#[inline(never)]
pub(super) fn identity_refusal(
    index: RequestIndex,
    backend: BackendId,
    error: fsl_foundation::diagnostic::EncodingRefusal,
) -> AnalyzeRecord {
    use filament_semantic_value::catalog::CatalogCoded;
    use fsl_foundation::diagnostic::EncodingRefusal;
    let terminal_record = match error {
        EncodingRefusal::Limit(limit) => {
            let detail = limit
                .catalog_fields()
                .unwrap_or_default()
                .into_iter()
                .map(|(name, value)| (name.to_owned(), serde_json::json!(value)))
                .collect();
            TerminalRecord::incomplete(
                index,
                backend,
                IncompleteCause::LimitReached {
                    limit: fsl_replay::ModelCheckLimit::IdentityInputBytes,
                    value: limit.configured_bound(),
                    required: None,
                },
            )
            .with_diagnostic(Some(limit.catalog_code()))
            .with_diagnostic_detail(detail)
        }
        EncodingRefusal::Allocation { requested } => {
            TerminalRecord::allocation_failed(index, backend, requested)
        }
        EncodingRefusal::NoEncoding(_) => TerminalRecord::failed(index, backend),
    };
    AnalyzeRecord::of(index, terminal(terminal_record))
}
