// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned refusal precedence and query admission over native data.

use filament_semantic_value::catalog::InternalFault;
use fsl_eval::simulation::model::NoClaimInstances;
use fsl_eval::simulation::NotSimulated;
use fsl_eval::smt::{Measure, Refusal, SmtEncodingRefusal, SmtQueryKind};
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::implements;

pub(super) fn fault(invariant: &'static str) -> SmtEncodingRefusal {
    SmtEncodingRefusal::Fault(InternalFault::new("smt-encoding", invariant))
}

#[implements("FR-315-AC-2")]
pub(super) const fn starts_initial(kind: SmtQueryKind) -> bool {
    match kind {
        SmtQueryKind::Unrolling { .. } | SmtQueryKind::InductionBase { .. } => true,
        SmtQueryKind::InductionStep { .. } => false,
    }
}

pub(super) const fn depth(kind: SmtQueryKind) -> u64 {
    match kind {
        SmtQueryKind::Unrolling { depth }
        | SmtQueryKind::InductionBase { depth }
        | SmtQueryKind::InductionStep { depth } => depth,
    }
}

pub(super) const fn kind_name(kind: SmtQueryKind) -> &'static str {
    match kind {
        SmtQueryKind::Unrolling { .. } => "unrolling",
        SmtQueryKind::InductionBase { .. } => "induction-base",
        SmtQueryKind::InductionStep { .. } => "induction-step",
    }
}

#[implements("FR-315-AC-40")]
pub(super) const fn setting(measure: Measure) -> &'static str {
    match measure {
        Measure::Constants => "smt_encoding.max_constants",
        Measure::Applications => "smt_encoding.max_applications",
        Measure::MonitorAtoms => "smt_encoding.max_monitor_atoms",
        Measure::MonitorStates => "smt_encoding.max_monitor_states",
        Measure::Candidates => "smt_encoding.max_candidates",
        Measure::ScriptBytes => "smt_encoding.max_script_bytes",
    }
}

#[implements("FR-315-AC-62")]
pub(super) fn claim_refusal(failure: NoClaimInstances) -> SmtEncodingRefusal {
    match failure {
        // A stop met while instancing stays a stop.
        NoClaimInstances::NotSimulated(NotSimulated::Stopped(stop)) => {
            SmtEncodingRefusal::Stopped(stop)
        }
        NoClaimInstances::NotSimulated(NotSimulated::ConflictingIdentity(conflict)) => {
            Refusal::ConflictingIdentity(Box::new(conflict.admission_failure())).into()
        }
        NoClaimInstances::NotSimulated(refusal) => Refusal::RequiresBound(refusal).into(),
        NoClaimInstances::NoInitialState => Refusal::NoInitialState.into(),
        NoClaimInstances::NoInstance => Refusal::NoInstance.into(),
    }
}

/// FR-315 row 4: the refusal of a subject that did not admit; a stop met
/// during admission stays a stop.
pub(super) fn admission_refusal(failure: AdmissionFailure) -> SmtEncodingRefusal {
    match failure {
        AdmissionFailure::Stopped(stop) => stop.into(),
        AdmissionFailure::Recorded(record) => record.into(),
        other @ (AdmissionFailure::Refused(_)
        | AdmissionFailure::Incomplete(_)
        | AdmissionFailure::Fault(_)) => Refusal::SubjectAdmission(Box::new(other)).into(),
    }
}

#[implements("FR-315-AC-62")]
pub(super) const fn refusal_row(failure: &SmtEncodingRefusal) -> u8 {
    let SmtEncodingRefusal::Refused(refusal) = failure else {
        return 0;
    };
    match refusal {
        Refusal::ItemForm { .. } | Refusal::ItemTranslation(_) | Refusal::RaceOverModel => 1,
        Refusal::Profile => 2,
        Refusal::QueryKind { .. } => 3,
        Refusal::SubjectAdmission(_) => 4,
        Refusal::RequiresBound(_) => 5,
        Refusal::NoInitialState => 6,
        Refusal::ConflictingIdentity(_) => 7,
        Refusal::NoInstance => 8,
        Refusal::ObjectLifecycle(_) => 9,
        Refusal::ConstantName { .. } => 10,
        Refusal::FieldSort { .. } => 11,
        Refusal::ParameterDomain { .. } => 12,
        Refusal::FieldDomain { .. } => 13,
        Refusal::InstanceType { .. } | Refusal::SeveralInstances { .. } => 14,
        Refusal::TooLarge {
            measure: Measure::ScriptBytes,
            ..
        } => 17,
        Refusal::TooLarge { .. } => 15,
        Refusal::OutOfFragment { .. } | Refusal::ExactScalar { .. } => 16,
        Refusal::HyperForm { .. } => 18,
        Refusal::SubjectBinding { .. } => 19,
        Refusal::InstanceBinding { .. } => 20,
        Refusal::ProductIdentity { .. } => 21,
        Refusal::HyperBody { .. } => 22,
        Refusal::MatchConjunct { .. } => 23,
        Refusal::RefinementAnyRow { .. } => 24,
        Refusal::RefinementOpenArgument { .. } => 25,
    }
}
