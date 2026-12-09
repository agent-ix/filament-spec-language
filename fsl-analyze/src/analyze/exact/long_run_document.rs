// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own long-run certificate writers (FR-1051 P-3, FR-199,
//! FR-201's long-run profiles): the document's identity, its scheduler
//! optimisation, its fairness records, its checked weight objective and the
//! reachable states where the claim's predicate holds, each derived here
//! from the producer's long-run subject and its own model graph. The solver's
//! values and components are carried as given. The checker reads every
//! member again with its own code; neither calls the other, and nothing
//! written here is acceptance.

use filament_exact::{Cancel, Meter, ObjectReference, WorkScope};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_package::ObligationIdentity;
use fsl_replay::{
    ExactProbabilityGraphError, ExactProbabilityValue, LongRunOptimization,
    LongRunProbabilityComponent, LongRunProbabilityDocument, ProbabilityDocumentError,
    ProbabilityDocumentLimit, ProbabilityDocumentLimits, ProbabilityKeyAdmission,
    ProbabilityProductKey, WeightedLongRunProbabilityDocument,
};
use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use ix_trace_rs::implements;

use super::long_run_subject::{long_run_subject, LongRunSubject};
use super::model_graph::{self, charge, tick, Built, Question, Reading, Scope};

test_support_public!(pub(super),
/// The unweighted long-run document for `claim` (FR-201's long-run profile)
/// with the solver's `values` and `components`.
///
/// # Errors
/// `Unsupported` for a weighted claim or a claim outside the long-run
/// profiles; the subject's or graph's refusal (an undefined or refused
/// predicate, the exhausted ceiling, the key owner's or accounting refusal);
/// or the cancellation cause.
#[implements("FR-201-AC-27", "FR-203-AC-29")]
#[allow(clippy::too_many_arguments)]
fn long_run_document(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    item: &ObligationIdentity,
    values: Vec<ExactProbabilityValue>,
    components: Vec<LongRunProbabilityComponent>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&WorkScope>,
) -> Result<LongRunProbabilityDocument, ProbabilityDocumentError> {
    let (document, weight) = document(
        system, claim, item, values, components, limits, cancel, work,
    )?;
    if weight.is_some() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    Ok(document)
}
);

test_support_public!(pub(super),
/// The weighted long-run document for `claim` (FR-201's weighted long-run
/// profile): the unweighted members and the checked weight objective.
///
/// # Errors
/// `Unsupported` for an unweighted claim; otherwise as
/// [`long_run_document`], with the reward objective's refusal.
#[implements("FR-201-AC-31", "FR-203-AC-29")]
#[allow(clippy::too_many_arguments)]
fn weighted_long_run_document(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    item: &ObligationIdentity,
    values: Vec<ExactProbabilityValue>,
    components: Vec<LongRunProbabilityComponent>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&WorkScope>,
) -> Result<WeightedLongRunProbabilityDocument, ProbabilityDocumentError> {
    let (certificate, weight) = document(
        system, claim, item, values, components, limits, cancel, work,
    )?;
    let weight = weight.ok_or(ProbabilityDocumentError::Unsupported)?;
    Ok(WeightedLongRunProbabilityDocument {
        certificate,
        weight,
    })
}
);

/// The scheduler optimisation a long-run document is written for (FR-411
/// "Long-run fractions"): the workload's single chain, or under every
/// scheduler the minimum for a `>=` bound and the maximum for a `<=` bound.
#[implements("FR-201-AC-27")]
pub(super) fn optimization(scheduler: &ProbScheduler, bound: &Bound) -> LongRunOptimization {
    match (scheduler, bound) {
        (ProbScheduler::Workload(_), _) => LongRunOptimization::Workload,
        (ProbScheduler::Every, Bound::AtLeast(_)) => LongRunOptimization::Minimum,
        (ProbScheduler::Every, Bound::AtMost(_)) => LongRunOptimization::Maximum,
    }
}

#[allow(clippy::too_many_arguments)]
fn document(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    item: &ObligationIdentity,
    values: Vec<ExactProbabilityValue>,
    components: Vec<LongRunProbabilityComponent>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&WorkScope>,
) -> Result<
    (
        LongRunProbabilityDocument,
        Option<fsl_replay::ProbabilityRewardObjective>,
    ),
    ProbabilityDocumentError,
> {
    let ProbForm::LongRunFraction {
        bound, predicate, ..
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let mut meter = work
        .map_or_else(|| Meter::new(limits.accounting), WorkScope::meter)
        .with_cancel(cancel.clone());
    let mut storage = 0_u64;
    let LongRunSubject {
        bindings,
        workload,
        weight,
        fairness,
        ..
    } = long_run_subject(system, claim, limits, cancel, &mut meter, &mut storage)?;
    let references = bindings
        .iter()
        .map(|binding| binding.reference.clone())
        .collect::<Vec<_>>();
    let predicate_states = predicate_states(
        system,
        Question {
            target: Some(predicate),
            binding: references.first(),
            additional_bindings: references.get(1..).unwrap_or_default(),
            workload,
            stop_at_target: false,
            visit_after_target: false,
            states: limits.states,
            edges: limits.edges,
            storage_bytes: limits.storage_bytes,
            identity: IdentityLimits::default(),
            expand: None,
        },
        cancel,
        &mut Scope {
            meter: &mut meter,
            storage: &mut storage,
        },
    )?;
    Ok((
        LongRunProbabilityDocument {
            identity: item.clone(),
            optimization: optimization(&claim.scheduler(), bound),
            fairness,
            predicate_states,
            values,
            components,
        },
        weight,
    ))
}

/// Every reachable state where the question's target holds, as its full
/// product key, in canonical key order (FR-201: "the exact reachable keys
/// where the predicate holds"). The keys are retained against the
/// certificate's storage.
#[implements("FR-201-AC-27")]
fn predicate_states(
    system: &ModelSystem<'_>,
    question: Question<'_>,
    cancel: &Cancel,
    scope: &mut Scope<'_>,
) -> Result<Vec<ProbabilityProductKey>, ProbabilityDocumentError> {
    let mut reading = Keys {
        system,
        identity: question.identity,
        storage_bytes: question.storage_bytes,
        cancel,
    };
    let graph = model_graph::build(system, question, &mut reading, scope, cancel).map_err(
        |stop| match stop {
            Built::Refused(error) => error,
            Built::Graph(error) => graph_stop(error, &question),
        },
    )?;
    let mut keys = Vec::new();
    for (key, node) in graph.states {
        tick(cancel, scope.meter)?;
        if node.terminal == Some(true) {
            charge(
                scope.storage,
                question.storage_bytes,
                u64::try_from(
                    key.len()
                        .saturating_add(std::mem::size_of::<ProbabilityProductKey>()),
                )
                .unwrap_or(u64::MAX),
            )?;
            keys.push(ProbabilityProductKey::from_canonical_bytes(key));
        }
    }
    Ok(keys)
}

/// A graph stop of the predicate-state reading, with the reached ceiling
/// named as a document limit.
fn graph_stop(
    error: ExactProbabilityGraphError,
    question: &Question<'_>,
) -> ProbabilityDocumentError {
    let limit = |limit, bound: usize| {
        let bound = u64::try_from(bound).unwrap_or(u64::MAX);
        ProbabilityDocumentError::Limit {
            limit,
            bound,
            actual: bound.saturating_add(1),
        }
    };
    match error {
        ExactProbabilityGraphError::LimitReached => {
            limit(ProbabilityDocumentLimit::States, question.states)
        }
        ExactProbabilityGraphError::EdgeLimitReached => {
            limit(ProbabilityDocumentLimit::Edges, question.edges)
        }
        other => other.into(),
    }
}

/// Full product keys under the claim's binding, admitted by the key owner's
/// budget.
struct Keys<'a, 'm> {
    system: &'a ModelSystem<'m>,
    identity: IdentityLimits,
    storage_bytes: u64,
    cancel: &'a Cancel,
}

impl Reading for Keys<'_, '_> {
    fn key(
        &mut self,
        scope: &mut Scope<'_>,
        state: &ModelSimState,
        binding: Option<&ObjectReference>,
    ) -> Result<Vec<u8>, ProbabilityDocumentError> {
        model_graph::poll(self.cancel)?;
        let mut admission = ProbabilityKeyAdmission::new(
            scope.meter,
            scope.storage,
            self.storage_bytes,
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
        charge(
            scope.storage,
            self.storage_bytes,
            u64::try_from(bytes).unwrap_or(u64::MAX),
        )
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
