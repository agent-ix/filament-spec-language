// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own cyclic-DTMC subject admission (FR-1051 P-5): an
//! unwindowed `eventually` or a first-hit expected reward over an untimed,
//! unfair infinite-trace subject whose stopped graph is a chain, under the
//! certificate's ceilings and the item's work. It computes no value. The
//! checker admits the same subject with its own code; neither calls the
//! other.
//!
//! The `eventually` reading builds the graph from the one initial state,
//! labelled by complete product keys, stopped at the first state where the
//! target holds. Every live state has one choice, every positive edge's
//! probability fits the scalar ceiling, and every state's reverse distance
//! from the targets fits a rank. The expected-reward reading is the
//! cyclic-DTMC profile of the producer's reward admission.

#[cfg(feature = "test-support")]
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
#[cfg(feature = "test-support")]
use filament_checked::model::probabilistic::ProbForm;
#[cfg(feature = "test-support")]
use filament_checked::model::probabilistic::ReachTarget;
#[cfg(feature = "test-support")]
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::Rational;
#[cfg(feature = "test-support")]
use filament_exact::{Cancel, ObjectReference};
#[cfg(feature = "test-support")]
use filament_semantic_value::identity_limits::IdentityLimits;
#[cfg(feature = "test-support")]
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
#[cfg(feature = "test-support")]
use fsl_replay::ProbabilityKeyAdmission;
use fsl_replay::{
    ExactProbabilityGraphError, ProbabilityDocumentError, ProbabilityDocumentLimit,
    ProbabilityDocumentLimits,
};

use super::model_graph::Built;
#[cfg(feature = "test-support")]
use super::model_graph::{self, charge, poll, tick, Question, Reading, Scope};

/// Admit `claim`'s cyclic-DTMC subject in `system`.
///
/// # Errors
/// `Unsupported` outside the profile (another form, a finite-trace,
/// fair or timed subject, or a state with several choices); the exhausted
/// state, edge, storage, scalar, rank or identity ceiling; the key owner's,
/// accounting or expansion refusal; an undefined or refused target; or the
/// cancellation cause.
#[cfg(feature = "test-support")]
pub fn admit_cyclic_eventual_subject(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<(), ProbabilityDocumentError> {
    admit_cyclic_eventual_subject_with_identity(
        system,
        claim,
        limits,
        cancel,
        IdentityLimits::default(),
    )
}

/// [`admit_cyclic_eventual_subject`] under an explicit owner identity
/// ceiling.
///
/// # Errors
/// As [`admit_cyclic_eventual_subject`].
#[cfg(feature = "test-support")]
pub fn admit_cyclic_eventual_subject_with_identity(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    identity: IdentityLimits,
) -> Result<(), ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    poll(cancel)?;
    let infinite = fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        == Some(TemporalProfile::InfiniteTrace);
    let untimed = matches!(
        TimedSystem::for_subject(system, &claim.subject()),
        Err(TimedSubjectRefusal::NoTimedModel { .. })
    );
    if !infinite || !untimed || !claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut meter = filament_exact::Meter::new(limits.accounting).with_cancel(cancel.clone());
    let mut storage = 0_u64;
    let mut scope = Scope {
        meter: &mut meter,
        storage: &mut storage,
    };
    let predicate = match &claim.form() {
        ProbForm::Reach {
            target: ReachTarget::Eventually(predicate),
            ..
        } => predicate,
        ProbForm::ExpectedReward { .. } => {
            return super::reward_admission::admit_cyclic_dtmc_reward_subject(
                system, claim, limits, cancel, identity, &mut scope,
            );
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let binding = super::claim_subject::claim_binding(system, claim)?;
    let reference = binding.as_ref().map(|bound| &bound.reference);
    let workload = super::claim_subject::claim_workload(system, claim)?;
    let question = Question {
        target: Some(predicate),
        binding: reference,
        additional_bindings: &[],
        workload,
        stop_at_target: true,
        visit_after_target: true,
        states: limits.states,
        edges: limits.edges,
        storage_bytes: limits.storage_bytes,
        identity,
        expand: None,
    };
    let mut reading = FullKeys {
        system,
        limits,
        identity,
        cancel,
    };
    let graph = model_graph::build(system, question, &mut reading, &mut scope, cancel)
        .map_err(|stop| shape(stop, limits))?;
    for node in graph.states.values() {
        tick(cancel, scope.meter)?;
        if node.choices.len() > 1 {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        for edge in node.choices.iter().flatten() {
            tick(cancel, scope.meter)?;
            scalar(&edge.probability, limits.scalar_bits)?;
        }
    }
    super::reward_admission::progress_ranks(&graph, limits, cancel, &mut scope).map(drop)
}

/// A graph stop: the states or edges ceiling, or the refusal as it is.
pub(super) fn shape(stop: Built, limits: ProbabilityDocumentLimits) -> ProbabilityDocumentError {
    let limit = |limit, bound: usize| {
        let bound = u64::try_from(bound).unwrap_or(u64::MAX);
        ProbabilityDocumentError::Limit {
            limit,
            bound,
            actual: bound.saturating_add(1),
        }
    };
    match stop {
        Built::Refused(error) => error,
        Built::Graph(ExactProbabilityGraphError::LimitReached) => {
            limit(ProbabilityDocumentLimit::States, limits.states)
        }
        Built::Graph(ExactProbabilityGraphError::EdgeLimitReached) => {
            limit(ProbabilityDocumentLimit::Edges, limits.edges)
        }
        Built::Graph(error) => error.into(),
    }
}

pub(super) fn scalar(value: &Rational, bits: u64) -> Result<(), ProbabilityDocumentError> {
    let widest = value
        .numerator()
        .magnitude_bits()
        .max(value.denominator().magnitude_bits());
    if widest > bits {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::RationalBits,
            bound: bits,
            actual: widest,
        });
    }
    Ok(())
}

/// Complete FR-196 product keys of the claim's binding, under the owner's
/// identity ceiling and the certificate's storage.
#[cfg(feature = "test-support")]
struct FullKeys<'a, 'm> {
    system: &'a ModelSystem<'m>,
    limits: ProbabilityDocumentLimits,
    identity: IdentityLimits,
    cancel: &'a Cancel,
}

#[cfg(feature = "test-support")]
impl Reading for FullKeys<'_, '_> {
    fn key(
        &mut self,
        scope: &mut Scope<'_>,
        state: &ModelSimState,
        binding: Option<&ObjectReference>,
    ) -> Result<Vec<u8>, ProbabilityDocumentError> {
        poll(self.cancel)?;
        let mut admission = ProbabilityKeyAdmission::new(
            scope.meter,
            scope.storage,
            self.limits.storage_bytes,
            self.cancel,
        );
        let key = (|| {
            let raw = self.system.state_key_bytes_with_budget(
                state,
                self.identity,
                &mut admission,
                self.cancel,
            )?;
            super::keys::model_state_key_with_budget(
                binding,
                &raw,
                self.identity,
                &mut admission,
                self.cancel,
            )
        })();
        key.map(|key| key.as_bytes().to_vec())
            .map_err(|error| admission.refusal(error))
    }

    fn reserve(
        &mut self,
        scope: &mut Scope<'_>,
        bytes: usize,
    ) -> Result<(), ProbabilityDocumentError> {
        charge(scope.storage, self.limits.storage_bytes, bytes as u64)
    }

    fn visit(
        &mut self,
        scope: &mut Scope<'_>,
        _: &[u8],
        _: &ModelSimState,
        _: Option<bool>,
        _: Option<&ObjectReference>,
    ) -> Result<(), ProbabilityDocumentError> {
        tick(self.cancel, scope.meter)
    }
}
