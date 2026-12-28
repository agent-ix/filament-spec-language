// SPDX-License-Identifier: AGPL-3.0-or-later
//! The clause rank's side of the refinement classification: the exhaustive
//! `match` over a clause run's disposition (FR-342).

use filament_exact::{PhysicalStop, Stop};
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::Code;
use fsl_replay_base::outcome::front_end_refusal::RefusalCauseExt as _;
use fsl_replay_spine::spine::refinement::ClassificationExt as _;
use fsl_replay_spine::spine::RunRefusal;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

use super::{
    classify_outcome, classify_refusal, ClassifiableClauseRun, Classification, RefinementClass,
    RefusalCause, RunClassification,
};
use crate::spine::clause::ClauseDisposition;
use crate::spine::clause::ClauseRunReport;

impl ClassifiableClauseRun for ClauseRunReport {
    fn run_classification(&self) -> RunClassification {
        RunClassification {
            stage: self.disposition.stage(),
            classification: classify_disposition(&self.disposition),
        }
    }
}

/// An admission the kernel stopped: incomplete, keeping the stop's record.
#[implements("FR-340-AC-4")]
fn stopped_admission(code: Code, record: Option<StopRecord>) -> Classification {
    Classification::new(
        RefinementClass::Incomplete,
        vec![RefusalCause::new(code, None).stopped(record)],
    )
}

/// The common record of a bare kernel stop, naming the setting of its bound.
fn kernel_record(stop: &Stop) -> Option<StopRecord> {
    let setting = match stop {
        Stop::ValueLimit { limit, .. } => fsl_foundation::stop_record::limit_setting(*limit),
        Stop::Physical(PhysicalStop::WorkspaceLimit { class, .. }) => {
            fsl_foundation::stop_record::storage_setting(*class)
        }
        _ => fsl_foundation::stop_record::DEADLINE_SETTING,
    };
    StopRecord::from_kernel(stop.clone(), setting).ok()
}

#[implements("FR-342-AC-3")]
fn classify_disposition(disposition: &ClauseDisposition) -> Classification {
    use RefinementClass::{Absent, Incomplete, Refused, ToolFailure};
    let one = |class, code, cause| Classification::new(class, vec![RefusalCause::new(code, cause)]);
    match disposition {
        ClauseDisposition::Compile(refusal) => classify_refusal(refusal),
        ClauseDisposition::UnknownLanguage { .. } => one(ToolFailure, Code::UnknownLanguage, None),
        ClauseDisposition::ExtractionClauseCount { .. } => {
            one(ToolFailure, Code::ExtractionClauseCount, None)
        }
        ClauseDisposition::MissingName { .. } => {
            one(Absent, Code::MissingDeclaration, Some("missing-name"))
        }
        ClauseDisposition::NotAPredicate { .. } => {
            one(Refused, Code::IllTyped, Some("type-mismatch"))
        }
        ClauseDisposition::PackageAdmission(failure) => {
            let (class, admission) = match failure.as_ref() {
                filament_eval::CallAdmissionFailure::Refused(record) => (Refused, record),
                filament_eval::CallAdmissionFailure::Incomplete(record) => (Incomplete, record),
            };
            one(
                class,
                Code::from_code(admission.record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(admission.record.catalog.cause()),
            )
        }
        ClauseDisposition::Admit(failure) => match failure {
            AdmissionFailure::Refused(record) => one(
                Refused,
                Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(record.catalog.cause()),
            ),
            AdmissionFailure::Incomplete(record) => one(
                Incomplete,
                Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(record.catalog.cause()),
            ),
            AdmissionFailure::Fault(_) => one(ToolFailure, Code::RuntimeInvariant, None),
            AdmissionFailure::Stopped(stop) => stopped_admission(
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0,
                kernel_record(stop),
            ),
            AdmissionFailure::Recorded(record) => stopped_admission(
                fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).0,
                Some(record.clone()),
            ),
        },
        ClauseDisposition::SnapshotAdmission { failure, .. } => match failure {
            AdmissionFailure::Refused(record) => one(
                Refused,
                Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(record.catalog.cause()),
            ),
            AdmissionFailure::Incomplete(record) => one(
                Incomplete,
                Code::from_code(record.catalog.code()).unwrap_or(Code::RuntimeInvariant),
                Some(record.catalog.cause()),
            ),
            AdmissionFailure::Fault(_) => one(ToolFailure, Code::RuntimeInvariant, None),
            AdmissionFailure::Stopped(stop) => stopped_admission(
                fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop).0,
                kernel_record(stop),
            ),
            AdmissionFailure::Recorded(record) => stopped_admission(
                fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record).0,
                Some(record.clone()),
            ),
        },
        ClauseDisposition::ArgumentRefusal(refusal) if refusal.cancel_cause().is_some() => {
            let cause = match refusal.cancel_cause() {
                Some(filament_exact::CancelCause::Requested) => Some("requested"),
                Some(filament_exact::CancelCause::Deadline) => Some("deadline"),
                None => None,
            };
            one(Incomplete, Code::Cancelled, cause)
        }
        ClauseDisposition::ArgumentRefusal(refusal) => match refusal.as_ref() {
            RunRefusal::Stopped(record) => {
                stopped_admission(Code::ResourceExhausted, Some((**record).clone()))
            }
            _ => one(Refused, refusal.code(), None),
        },
        ClauseDisposition::Evaluate(outcome) => classify_outcome(outcome),
        ClauseDisposition::FrameViolation(witness) => {
            one(Refused, witness.code, Some(witness.cause))
        }
        ClauseDisposition::OperationContractViolation(_) => {
            Classification::new(Refused, Vec::new())
        }
        ClauseDisposition::EvaluateFault(_) => one(ToolFailure, Code::RuntimeInvariant, None),
        // A refinement check runs state clauses and functions; it selects no
        // temporal clause, so a temporal disposition is a broken invariant.
        ClauseDisposition::UseSource { .. }
        | ClauseDisposition::ConsumingSlot { .. }
        | ClauseDisposition::Temporal(_)
        | ClauseDisposition::TemporalRefusal(_)
        | ClauseDisposition::TraceRefused(_)
        | ClauseDisposition::ProgressContradiction(_)
        | ClauseDisposition::TemporalValuation(_) => one(ToolFailure, Code::RuntimeInvariant, None),
    }
}
