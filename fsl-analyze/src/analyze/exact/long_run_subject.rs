// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own reading of a long-run claim's subject (FR-1051 P-3,
//! FR-199): its admission, its `over` binding, its workload, its weight's
//! objective and its fairness records, derived without the checker's long-run
//! `subject()`. The long-run document writer (`long_run_document`) reads it;
//! the checker keeps its own `subject()` for its check.

use crate::exact_probabilistic::ItemExec;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::task::Workload;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::Cancel;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{
    ClaimBinding, ProbabilityDocumentError, ProbabilityDocumentLimits, ProbabilityRewardObjective,
};
use ix_trace_rs::implements;

test_support_public!(pub(super),
/// The admitted subject of a long-run claim.
struct LongRunSubject<'a> {
    /// The legacy single-binding test projection. Production uses all bindings.
    #[cfg(feature = "test-support")]
    pub binding: Option<ClaimBinding>,
    /// All admitted bindings for the exact unconditional product profile.
    pub bindings: Vec<ClaimBinding>,
    /// The claim's workload, `None` under every scheduler.
    pub workload: Option<&'a Workload>,
    /// The checked weight objective, `None` for an unweighted claim: the
    /// declaring model, the reward's name and its unit (`None` for an
    /// integer reward).
    pub weight: Option<ProbabilityRewardObjective>,
    /// The claim's fairness set, ascending by its records' canonical octets.
    pub fairness: Vec<fsl_replay::FairnessRecord>,
}
);

test_support_public!(pub(super),
/// Read `claim`'s long-run subject in `system`.
///
/// # Errors
/// `Unsupported` for a claim outside the long-run profiles (another form, a
/// profile other than the infinite-trace or event-position ones, a timed
/// subject, delay weighting, or a fair weighted claim under every
/// scheduler); the binding's or workload's refusal; the fairness records'
/// or reward unit's refusal; or the cancellation cause.
#[implements("FR-201-AC-48")]
fn long_run_subject<'a>(
    system: &ModelSystem<'a>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
    storage: &mut u64,
) -> Result<LongRunSubject<'a>, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    let ProbForm::LongRunFraction { weight, .. } = &claim.form() else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if !matches!(
        fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity()),
        Some(TemporalProfile::InfiniteTrace | TemporalProfile::EventPositionFalseExtension)
    ) || !matches!(
        TimedSystem::for_subject(system, claim.subject(), &exec.ctx()),
        Err(TimedSubjectRefusal::NoTimedModel { .. })
    ) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let bindings = super::claim_subject::claim_bindings(system, claim, exec).map_err(|error| {
        match error {
            super::claim_subject::ClaimSubjectError::Graph(error) => {
                ProbabilityDocumentError::Graph(error)
            }
            super::claim_subject::ClaimSubjectError::Stopped(record) => {
                ProbabilityDocumentError::Stopped(record)
            }
            super::claim_subject::ClaimSubjectError::Kernel(stop) => {
                ProbabilityDocumentError::Kernel(stop)
            }
        }
    })?;
    #[cfg(feature = "test-support")]
    let binding = match bindings.as_slice() {
        [binding] => Some(binding.clone()),
        _ => None,
    };
    let workload = super::claim_subject::claim_workload(system, claim)?;
    let fairness = if claim.fairness().is_empty() {
        Vec::new()
    } else {
        super::fairness_records::fair_records(system, claim, limits, exec)?
    };
    let weight = match weight {
        // Delay weighting reads a timed subject, which the guard above refused.
        Some(Weighting::Delay) => return Err(ProbabilityDocumentError::Unsupported),
        Some(Weighting::Reward(name)) => {
            super::model_graph::poll(cancel)?;
            Some(super::reward_admission::reward_objective(
                system, claim, name, limits, cancel, exec, storage,
            )?)
        }
        None => None,
    };
    if workload.is_none() && weight.is_some() && !claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(LongRunSubject {
        #[cfg(feature = "test-support")]
        binding,
        bindings,
        workload,
        weight,
        fairness,
    })
}
);
