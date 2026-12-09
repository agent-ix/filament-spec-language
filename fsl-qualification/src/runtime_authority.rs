// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1060: qualification compositions retain the actual owners' capabilities.

// Keep the owner's refusal inline; wrapping a budget denial must not allocate.
#![allow(clippy::result_large_err)]

use filament_contract_model::{NativeJoinBudget, NativeJoinLocus};
use filament_observation::authority::{self, admission, bundle, query};
use fsl_analyze::monitor_root::{
    AdmittedPlanAuthority, PlanAuthorityRefusal, PlanAuthoritySelection,
    PlanAuthorityValidationCaps, PlanRoot,
};
use fsl_foundation::SourceIdentity;
use fsl_replay::MonitorSubject;
use ix_trace_rs::implements;

/// Original byte inputs of the observation owner's progress admission reader.
/// This contains no serialized trusted view or independently inferred identity.
#[derive(Clone, Copy, Debug)]
pub struct ProgressInput<'a> {
    /// The complete owner-defined progress-admission request.
    pub request: &'a [u8],
    /// Separately listed event bytes, exclusive with embedded request records.
    pub events: Option<&'a [u8]>,
    /// Explicit caller limits for observation authority admission.
    pub limits: authority::Limits,
}

/// Which owning admission refused the qualification composition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanAuthorityQualificationCode {
    /// The observation owner did not admit progress.
    ProgressAdmission,
    /// The plan-root owner did not admit the independent selection.
    PlanAuthority,
}

/// The unmodified owning refusal; no lifecycle diagnostic is manufactured.
#[derive(Debug, thiserror::Error)]
pub enum PlanAuthorityQualificationError {
    /// Raw observation progress admission refused.
    #[error(transparent)]
    ProgressAdmission(#[from] admission::AdmissionError),
    /// Same-emission plan authority admission refused.
    #[error(transparent)]
    PlanAuthority(#[from] PlanAuthorityRefusal),
}

impl PlanAuthorityQualificationError {
    /// The stable owning admission family; the variant retains the native cause.
    pub const fn code(&self) -> PlanAuthorityQualificationCode {
        match self {
            Self::ProgressAdmission(_) => PlanAuthorityQualificationCode::ProgressAdmission,
            Self::PlanAuthority(_) => PlanAuthorityQualificationCode::PlanAuthority,
        }
    }
}

/// Admit real observation progress, then join it to the selected original root.
/// Checked source and claim are independently supplied, never read from `root`.
/// The observation reader authenticates its own selections before this join.
///
/// # Errors
/// The original observation admission or plan-authority refusal.
#[implements("FR-1060-AC-1", "FR-1060-AC-2", "FR-1060-AC-5")]
pub fn admit_plan_authority(
    root: PlanRoot,
    checked_source: &SourceIdentity,
    checked_claim: &MonitorSubject,
    progress: ProgressInput<'_>,
    validation: PlanAuthorityValidationCaps,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
) -> Result<AdmittedPlanAuthority, PlanAuthorityQualificationError> {
    let admitted = admission::admit_progress(progress.request, progress.events, progress.limits)?;
    let (view, observation, _) = admitted.into_parts();
    root.admit_authority(
        PlanAuthoritySelection {
            source: checked_source,
            claim: checked_claim,
            observation_subject: observation.subject(),
            observation_clock: observation.clock(),
            observation_source: observation.source(),
        },
        Some(view),
        validation,
        budget,
        locus,
    )
    .map_err(PlanAuthorityQualificationError::PlanAuthority)
}

/// Strictly admit original lineage against independently admitted bundles and
/// evaluate the caller's original complete query selection under its limits.
/// The returned owner's evaluation retains canonical bytes, identity and usage.
///
/// # Errors
/// The actual lineage reader or query evaluator's original authority error.
#[implements("FR-1060-AC-3", "FR-1060-AC-4", "FR-1060-AC-5")]
pub fn evaluate_query(
    lineage_bytes: &[u8],
    head: &bundle::View,
    direct_children: &[bundle::View],
    authority_limits: authority::Limits,
    selection: &query::Selection,
    limits: query::Limits,
) -> Result<query::Evaluation, authority::Error> {
    let lineage = bundle::read_lineage(lineage_bytes, head, direct_children, authority_limits)?;
    query::evaluate(&lineage, selection, limits)
}
