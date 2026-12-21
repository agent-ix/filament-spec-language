// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own cyclic-DTMC subject admission (FR-1051 P-5): an
//! unwindowed `eventually` or a first-hit expected reward over an untimed,
//! unfair infinite-trace subject whose stopped graph is a chain, under the
//! certificate's ceilings and the item's execution context. It computes no value. The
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
use crate::exact_probabilistic::ItemExec;
#[cfg(feature = "test-support")]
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
use fsl_eval::context::EvalContext;
#[cfg(feature = "test-support")]
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_replay::{
    ExactProbabilityGraphError, ProbabilityDocumentError, ProbabilityDocumentLimit,
    ProbabilityDocumentLimits,
};

use super::model_graph::Built;
#[cfg(feature = "test-support")]
use super::model_graph::{self, charge, poll, Question, Reading, Scope};

/// Admit `claim`'s cyclic-DTMC subject in `system`.
///
/// # Errors
/// `Unsupported` outside the profile (another form, a finite-trace,
/// fair or timed subject, or a state with several choices); the exhausted
/// state, edge, storage, scalar, rank or identity ceiling; the key owner's,
/// stop or expansion refusal; an undefined or refused target; or the
/// cancellation cause.
#[cfg(feature = "test-support")]
pub fn admit_cyclic_eventual_subject(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> Result<(), ProbabilityDocumentError> {
    admit_cyclic_eventual_subject_with_identity(
        system,
        claim,
        limits,
        cancel,
        exec,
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
    exec: &ItemExec<'_>,
    identity: IdentityLimits,
) -> Result<(), ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    poll(cancel)?;
    let infinite = fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        == Some(TemporalProfile::InfiniteTrace);
    let untimed = matches!(
        TimedSystem::for_subject(system, claim.subject(), &exec.ctx()),
        Err(TimedSubjectRefusal::NoTimedModel { .. })
    );
    if !infinite || !untimed || !claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut storage = 0_u64;
    let mut context = exec.ctx_mut();
    let mut scope = Scope {
        item: exec,
        exec: &mut context,
        storage: &mut storage,
    };
    let predicate = match &claim.form() {
        ProbForm::Reach {
            target: ReachTarget::Eventually(predicate),
            ..
        } => predicate,
        ProbForm::ExpectedReward { .. } => {
            return super::reward_admission::admit_cyclic_dtmc_reward_subject(
                system, claim, limits, cancel, exec, identity, &mut scope,
            );
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let binding = super::claim_subject::claim_binding(system, claim, exec)
        .map_err(super::reward_admission::claim_subject_error)?;
    let reference = binding.as_ref().map(|bound| &bound.reference);
    let workload = super::claim_subject::claim_workload(system, claim)
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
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
        poll(cancel)?;
        if node.choices.len() > 1 {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        for edge in node.choices.iter().flatten() {
            poll(cancel)?;
            scalar(&edge.probability, limits.scalar_bits)?;
        }
    }
    super::reward_admission::progress_ranks(&graph, limits, cancel, exec, &mut scope).map(drop)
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
        scope: &mut Scope<'_, '_>,
        state: &ModelSimState,
        binding: Option<&ObjectReference>,
    ) -> Result<Vec<u8>, ProbabilityDocumentError> {
        poll(self.cancel)?;
        let exec: &EvalContext<'_> = scope.exec;
        let key = self
            .system
            .state_key_bytes_with_budget(state, self.identity, exec)
            .and_then(|raw| {
                super::keys::model_state_key_with_budget(binding, &raw, self.identity, exec)
            })
            .map(|key| key.as_bytes().to_vec())
            .map_err(|error| super::candidate::key_refusal(exec, error))?;
        // The key is retained in the graph: it counts against the
        // document's working storage.
        charge(
            scope.storage,
            self.limits.storage_bytes,
            u64::try_from(key.len()).unwrap_or(u64::MAX),
        )?;
        Ok(key)
    }

    fn reserve(
        &mut self,
        scope: &mut Scope<'_, '_>,
        bytes: usize,
    ) -> Result<(), ProbabilityDocumentError> {
        charge(scope.storage, self.limits.storage_bytes, bytes as u64)
    }

    fn visit(
        &mut self,
        _: &mut Scope<'_, '_>,
        _: &[u8],
        _: &ModelSimState,
        _: Option<bool>,
        _: Option<&ObjectReference>,
    ) -> Result<(), ProbabilityDocumentError> {
        poll(self.cancel)
    }
}
