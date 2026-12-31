// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own expected-reward subject admission (FR-1051 P-5): the
//! eligible acyclic, cyclic-DTMC or cyclic-MDP reward profile, the claim's
//! declared reward and unit, and every reached draw's cost, under the
//! certificate's ceilings and the item's execution context. It computes no value. The
//! checker admits the same subject with its own code; neither calls the
//! other.
//!
//! The profiles are tried in order: acyclic, then cyclic DTMC, then cyclic
//! MDP, each when the one before it is outside its profile (`Unsupported`),
//! an undefined or refused predicate, or a cycle. A states ceiling reached
//! by the acyclic or DTMC reading is `Limit { States }`, which a partial
//! product may still settle (FSpec FR-411).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::task::Workload;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Cancel, Identifier, ObjectReference, Value, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_replay::{
    ExactProbBuildIssue, ExactProbabilityGraphError, ProbabilityDocumentError,
    ProbabilityDocumentLimit, ProbabilityDocumentLimits,
};

use ix_trace_rs::implements;

use super::arithmetic;
use super::model_graph::{self, charge, poll, Built, Graph, Question, Reading, Scope};
use crate::exact_probabilistic::{ItemExec, ProbProduct, Q};

/// The largest rank a document may carry (2^53 - 1).
const MAX_RANK: u64 = 9_007_199_254_740_991;

#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) enum Profile {
    Acyclic,
    CyclicDtmc,
    CyclicMdp,
}

test_support_public!(pub(super),
/// Admit `claim`'s expected-reward subject in `system`.
///
/// # Errors
/// `Unsupported` outside every reward profile; the exhausted ceiling; the
/// key owner's, stop or expansion refusal; an undefined or refused
/// predicate; or the cancellation cause.
#[implements("FR-201-AC-45")]
fn admit_expected_reward_subject(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    item: &ItemExec<'_>,
) -> Result<(), ProbabilityDocumentError> {
    admit_expected_reward_subject_with_identity(
        system,
        claim,
        limits,
        cancel,
        item,
        IdentityLimits::default(),
    )
}
);

test_support_public!(pub(super),
/// [`admit_expected_reward_subject`] under an explicit owner identity ceiling.
///
/// # Errors
/// As [`admit_expected_reward_subject`].
#[implements("FR-201-AC-45")]
fn admit_expected_reward_subject_with_identity(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    item: &ItemExec<'_>,
    identity: IdentityLimits,
) -> Result<(), ProbabilityDocumentError> {
    poll(cancel)?;
    let ProbForm::ExpectedReward { reward, until, .. } = &claim.form() else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let mut storage = 0_u64;
    let mut context = item.ctx_mut();
    let mut scope = Scope {
        item,
        exec: &mut context,
        storage: &mut storage,
    };
    let subject = Subject {
        system,
        claim,
        reward,
        until,
        limits,
        identity,
        cancel,
        item,
    };
    let first = match subject.markov(Profile::Acyclic, &mut scope) {
        Err(error) if may_retry(&error) => error,
        result => return result.map(drop),
    };
    let second = match subject.markov(Profile::CyclicDtmc, &mut scope) {
        Err(error) if may_retry(&error) => error,
        result => return result.map(drop),
    };
    let _ = first;
    let predicate_failed = matches!(&second, ProbabilityDocumentError::UndefinedPredicate(_))
        || matches!(&second, ProbabilityDocumentError::Build(issue)
            if matches!(issue.as_ref(), ExactProbBuildIssue::Predicate(_) | ExactProbBuildIssue::PredicateShared(_)));
    match subject.mdp(&mut scope, None) {
        // An inapplicable MDP profile must not erase a predicate failure the
        // stopped traversal already observed.
        Err(ProbabilityDocumentError::Unsupported) if predicate_failed => Err(second),
        result => result.map(drop),
    }
}
);

/// The cyclic-DTMC reward reading of `claim` alone, with no profile tried
/// before it (FR-201 "cyclic DTMC" first-hit expected reward).
///
/// # Errors
/// As [`admit_expected_reward_subject`], with `Unsupported` for a claim
/// that is not an expected reward or a subject that is not a chain.
#[cfg(feature = "test-support")]
pub(super) fn admit_cyclic_dtmc_reward_subject(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    item: &ItemExec<'_>,
    identity: IdentityLimits,
    scope: &mut Scope<'_, '_>,
) -> Result<(), ProbabilityDocumentError> {
    poll(cancel)?;
    let ProbForm::ExpectedReward { reward, until, .. } = &claim.form() else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    Subject {
        system,
        claim,
        reward,
        until,
        limits,
        identity,
        cancel,
        item,
    }
    .markov(Profile::CyclicDtmc, scope)
    .map(drop)
}

/// Whether the next profile is tried after `error`.
fn may_retry(error: &ProbabilityDocumentError) -> bool {
    matches!(
        error,
        ProbabilityDocumentError::Unsupported
            | ProbabilityDocumentError::UndefinedPredicate(_)
            | ProbabilityDocumentError::Graph(ExactProbabilityGraphError::Cycle)
    ) || matches!(error, ProbabilityDocumentError::Build(issue)
            if matches!(issue.as_ref(), ExactProbBuildIssue::Predicate(_) | ExactProbBuildIssue::PredicateShared(_)))
}

/// Validate the original first-hit costs retained by the lower completion,
/// including the cost of a draw whose post-state was omitted.
#[implements("FR-201-AC-45", "FR-1042-AC-11", "FR-1042-AC-25")]
pub(super) fn validate_partial_costs(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    completion: &ProbProduct,
    target: &[bool],
    limits: ProbabilityDocumentLimits,
    item: &ItemExec<'_>,
) -> Result<(), ProbabilityDocumentError> {
    let ProbForm::ExpectedReward { reward, .. } = &claim.form() else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let unit = match system.reward_value_type(claim.subject(), reward.as_str()) {
        Some(ValueType::Integer | ValueType::Int(_)) => None,
        Some(ValueType::Quantity(unit)) => Some(unit),
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    if completion.states.len() != target.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    for edge in &completion.edges {
        item.poll().map_err(ProbabilityDocumentError::Stopped)?;
        let from_target = target
            .get(edge.from.index())
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if *from_target || edge.probability.is_zero() {
            continue;
        }
        let Some((_, value)) = edge.rewards.iter().find(|(name, _)| name == reward) else {
            continue;
        };
        let (numerator, denominator_bits) = match (value, &unit) {
            (Value::Integer(value), None) => (value, 1),
            (Value::Quantity(value), Some(unit)) if value.unit() == *unit => (
                value.magnitude().numerator(),
                value.magnitude().denominator().magnitude_bits(),
            ),
            _ => return Err(ProbabilityDocumentError::Unsupported),
        };
        let actual = numerator.magnitude_bits().max(denominator_bits);
        if actual > limits.scalar_bits {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::RationalBits,
                bound: limits.scalar_bits,
                actual,
            });
        }
        if numerator.is_negative() {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    }
    Ok(())
}

pub(super) fn claim_subject_error(
    error: super::claim_subject::ClaimSubjectError,
) -> ProbabilityDocumentError {
    match error {
        super::claim_subject::ClaimSubjectError::Graph(
            error @ ExactProbabilityGraphError::UnsupportedBinding,
        ) => ProbabilityDocumentError::Graph(error),
        super::claim_subject::ClaimSubjectError::Graph(error) => error.into(),
        super::claim_subject::ClaimSubjectError::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        super::claim_subject::ClaimSubjectError::Kernel(stop) => {
            ProbabilityDocumentError::Kernel(stop)
        }
    }
}

fn infinite_trace(claim: fsl_replay::ClaimRef<'_>) -> bool {
    fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
        == Some(TemporalProfile::InfiniteTrace)
}

fn untimed(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    exec: &EvalContext<'_>,
) -> bool {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    matches!(
        TimedSystem::for_subject(system, claim.subject(), exec),
        Err(TimedSubjectRefusal::NoTimedModel { .. })
    )
}

struct Subject<'s, 'm, 'i, 'e> {
    system: &'s ModelSystem<'m>,
    claim: fsl_replay::ClaimRef<'s>,
    reward: &'s Identifier,
    until: &'s CheckedPredicate,
    limits: ProbabilityDocumentLimits,
    identity: IdentityLimits,
    cancel: &'s Cancel,
    item: &'i ItemExec<'e>,
}

impl Subject<'_, '_, '_, '_> {
    /// The acyclic or cyclic-DTMC reading, under the claim's own scheduler.
    fn markov(
        &self,
        profile: Profile,
        scope: &mut Scope<'_, '_>,
    ) -> Result<RewardSubject, ProbabilityDocumentError> {
        let claim = self.claim;
        if profile == Profile::CyclicDtmc && !infinite_trace(claim) {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        if !claim.fairness().is_empty() || !untimed(self.system, claim, scope.exec) {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let bindings = super::claim_subject::claim_bindings(self.system, claim, self.item)
            .map_err(claim_subject_error)?;
        let references = bindings
            .iter()
            .map(|binding| binding.reference.clone())
            .collect::<Vec<_>>();
        let workload = super::claim_subject::claim_workload(self.system, claim)?;
        if !infinite_trace(claim) {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        self.enumerate(
            profile,
            references.first(),
            references.get(1..).unwrap_or_default(),
            workload,
            scope,
            None,
        )
        .map_err(|error| match error {
            ProbabilityDocumentError::Graph(ExactProbabilityGraphError::LimitReached) => {
                let bound = u64::try_from(self.limits.states).unwrap_or(u64::MAX);
                ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::States,
                    bound,
                    actual: bound.saturating_add(1),
                }
            }
            ProbabilityDocumentError::Graph(ExactProbabilityGraphError::EdgeLimitReached) => {
                let bound = u64::try_from(self.limits.edges).unwrap_or(u64::MAX);
                ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::Edges,
                    bound,
                    actual: bound.saturating_add(1),
                }
            }
            other => other,
        })
    }

    /// The cyclic-MDP reading, over every scheduler.
    #[implements("FSpec-FR-412-AC-5")]
    fn mdp(
        &self,
        scope: &mut Scope<'_, '_>,
        expand: Option<&BTreeSet<Vec<u8>>>,
    ) -> Result<RewardSubject, ProbabilityDocumentError> {
        let claim = self.claim;
        if !matches!(claim.scheduler(), ProbScheduler::Every)
            || !claim.fairness().is_empty()
            || !infinite_trace(claim)
            || !untimed(self.system, claim, scope.exec)
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let bindings = super::claim_subject::claim_bindings(self.system, claim, self.item)
            .map_err(claim_subject_error)?;
        let references = bindings
            .iter()
            .map(|binding| binding.reference.clone())
            .collect::<Vec<_>>();
        self.enumerate(
            Profile::CyclicMdp,
            references.first(),
            references.get(1..).unwrap_or_default(),
            None,
            scope,
            expand,
        )
    }

    #[implements("FR-201-AC-91", "FSpec-FR-412-AC-45")]
    fn enumerate(
        &self,
        profile: Profile,
        binding: Option<&ObjectReference>,
        additional_bindings: &[ObjectReference],
        workload: Option<&Workload>,
        scope: &mut Scope<'_, '_>,
        expand: Option<&BTreeSet<Vec<u8>>>,
    ) -> Result<RewardSubject, ProbabilityDocumentError> {
        let limits = self.limits;
        poll(self.cancel)?;
        poll(self.cancel)?;
        let objective = reward_objective(
            self.system,
            self.claim,
            self.reward,
            limits,
            self.cancel,
            self.item,
            scope.storage,
        )?;
        let unit = objective.unit.clone();
        let mut reading = Costs {
            system: self.system,
            workload,
            name: self.reward,
            unit,
            limits,
            identity: self.identity,
            cancel: self.cancel,
            profile,
            collect: profile == Profile::Acyclic,
            remaining_edges: limits.edges,
            costs: BTreeMap::new(),
            item: self.item,
        };
        let question = |target, stop_at_target| Question {
            target,
            binding,
            additional_bindings,
            workload,
            stop_at_target,
            visit_after_target: profile != Profile::Acyclic,
            states: limits.states,
            edges: limits.edges,
            storage_bytes: limits.storage_bytes,
            identity: self.identity,
            expand,
        };
        if profile != Profile::Acyclic {
            // The original model, before the query is read: a DTMC has one
            // choice at each live state.
            poll(self.cancel)?;
            let original = built(model_graph::build(
                self.system,
                question(None, false),
                &mut reading,
                scope,
            ))?;
            for node in original.states.values() {
                poll(self.cancel)?;
                if profile == Profile::CyclicDtmc && node.choices.len() > 1 {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
            }
        }
        reading.collect = true;
        if profile != Profile::Acyclic {
            poll(self.cancel)?;
        }
        let graph = built(model_graph::build(
            self.system,
            question(Some(self.until), profile != Profile::Acyclic),
            &mut reading,
            scope,
        ))?;
        let costs = std::mem::take(&mut reading.costs);
        let found = match profile {
            Profile::CyclicMdp => Ok(RewardSubject {
                graph,
                ranks: BTreeMap::new(),
                costs: Some(costs),
                objective: None,
            }),
            Profile::CyclicDtmc => {
                let ranks = progress_ranks(&graph, limits, self.item, scope)?;
                Ok(RewardSubject {
                    graph,
                    ranks,
                    costs: None,
                    objective: None,
                })
            }
            Profile::Acyclic => acyclic_ranks(graph, costs, expand, limits, scope),
        };
        found.map(|found| RewardSubject {
            objective: Some(objective),
            ..found
        })
    }
}

/// A reward profile's graph and witness ranks (none for the cyclic MDP
/// profile). Cyclic MDP proofs retain draw costs so their Bellman values can
/// derive progress ranks.
pub(super) struct RewardSubject {
    pub(super) graph: Graph,
    pub(super) ranks: BTreeMap<Vec<u8>, u64>,
    pub(super) costs: Option<BTreeMap<Vec<u8>, Vec<Vec<Q>>>>,
    /// The claim's reward objective, read and charged once with the graph.
    pub(super) objective: Option<fsl_replay::ProbabilityRewardObjective>,
}

/// The reward subject of `claim` under `profile` alone, for the producer's
/// proof document; `expand` limits expansion to a partial product's named
/// states (FSpec FR-411).
///
/// # Errors
/// As [`admit_expected_reward_subject`].
#[allow(clippy::too_many_arguments)]
#[implements("FSpec-FR-412-AC-5")]
pub(super) fn reward_subject(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    profile: Profile,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    item: &ItemExec<'_>,
    identity: IdentityLimits,
    scope: &mut Scope<'_, '_>,
    expand: Option<&BTreeSet<Vec<u8>>>,
) -> Result<RewardSubject, ProbabilityDocumentError> {
    poll(cancel)?;
    let ProbForm::ExpectedReward { reward, until, .. } = &claim.form() else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let subject = Subject {
        system,
        claim,
        reward,
        until,
        limits,
        identity,
        cancel,
        item,
    };
    match (profile, expand) {
        (Profile::CyclicMdp, _) => subject.mdp(scope, expand),
        (_, None) => subject.markov(profile, scope),
        (_, Some(_)) => {
            if !claim.fairness().is_empty()
                || !untimed(system, claim, scope.exec)
                || !infinite_trace(claim)
            {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            let bindings = super::claim_subject::claim_bindings(system, claim, item)
                .map_err(claim_subject_error)?;
            let references = bindings
                .iter()
                .map(|binding| binding.reference.clone())
                .collect::<Vec<_>>();
            let workload = super::claim_subject::claim_workload(system, claim)?;
            subject.enumerate(
                profile,
                references.first(),
                references.get(1..).unwrap_or_default(),
                workload,
                scope,
                expand,
            )
        }
    }
}

/// The claim's checked reward objective (FR-201 "reward objective"): the
/// declaring model's root node in the subject's package, the reward's name
/// and its unit, `None` for an integer reward. The checker reads the same
/// objective with its own code; neither calls the other.
///
/// # Errors
/// `Unsupported` for an undeclared or non-numeric reward, or a claim whose
/// model is absent; a scalar/storage ceiling or cancellation cause otherwise.
#[implements("FR-201-AC-31")]
#[implements("FR-940-AC-39")]
pub(super) fn reward_objective(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    name: &Identifier,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    item: &ItemExec<'_>,
    storage: &mut u64,
) -> Result<fsl_replay::ProbabilityRewardObjective, ProbabilityDocumentError> {
    let value_type = system
        .reward_value_type(claim.subject(), name.as_str())
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    charge(storage, limits.storage_bytes, name.as_str().len() as u64)?;
    let unit = match value_type {
        ValueType::Integer | ValueType::Int(_) => None,
        ValueType::Quantity(unit) => {
            for (_, exponent) in unit.compound_terms().into_iter().flatten() {
                poll(cancel)?;
                let bits = exponent.magnitude_bits();
                if bits > limits.scalar_bits {
                    return Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::RationalBits,
                        bound: limits.scalar_bits,
                        actual: bits,
                    });
                }
                charge(
                    storage,
                    limits.storage_bytes,
                    (std::mem::size_of::<(filament_exact::NodeKey, filament_exact::Integer)>()
                        as u64)
                        .saturating_add(bits.div_ceil(8)),
                )?;
            }
            Some(unit.clone())
        }
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let model = if let Some(package) = system.source_package() {
        package
            .checker_record()
            .model_roots()
            .find(|(selection, _)| **selection == claim.subject().package)
            .map(|(_, node)| node)
            .ok_or(ProbabilityDocumentError::Unsupported)?
    } else {
        let package = system
            .input()
            .package_owner()
            .ok_or(ProbabilityDocumentError::Unsupported)?
            .package();
        let occurrence = claim
            .claim()
            .occurrence()
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let mut matching_read = None;
        for read in package.package().probabilistic_claims() {
            let node = package
                .node_key(&read.node, item.bounds(), item.storage())
                .map_err(|stop| arithmetic_error(item.fail(stop)))?;
            if node.as_ref() == Some(occurrence.node()) {
                matching_read = Some(read);
                break;
            }
        }
        let read = matching_read.ok_or(ProbabilityDocumentError::Unsupported)?;
        package
            .node_key(&read.subject, item.bounds(), item.storage())
            .map_err(|stop| arithmetic_error(item.fail(stop)))?
            .ok_or(ProbabilityDocumentError::Unsupported)?
    };
    Ok(fsl_replay::ProbabilityRewardObjective {
        model,
        name: name.clone(),
        unit,
    })
}

fn built(result: Result<Graph, Built>) -> Result<Graph, ProbabilityDocumentError> {
    result.map_err(|stop| match stop {
        Built::Refused(error) => error,
        Built::Graph(error) => error.into(),
    })
}

/// The reward reading: full product keys and, once `collect` is set, every
/// expanded state's draw costs.
struct Costs<'a, 'm, 'i, 'e> {
    system: &'a ModelSystem<'m>,
    workload: Option<&'a Workload>,
    name: &'a Identifier,
    unit: Option<filament_exact::UnitId>,
    limits: ProbabilityDocumentLimits,
    identity: IdentityLimits,
    cancel: &'a Cancel,
    profile: Profile,
    collect: bool,
    remaining_edges: usize,
    costs: BTreeMap<Vec<u8>, Vec<Vec<Q>>>,
    item: &'i ItemExec<'e>,
}

impl Reading for Costs<'_, '_, '_, '_> {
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
        scope: &mut Scope<'_, '_>,
        key: &[u8],
        state: &ModelSimState,
        terminal: Option<bool>,
        _: Option<&ObjectReference>,
    ) -> Result<(), ProbabilityDocumentError> {
        if self.collect && self.profile != Profile::Acyclic {
            poll(self.cancel)?;
        }
        if !self.collect || self.profile != Profile::Acyclic && terminal == Some(true) {
            return Ok(());
        }
        charge(
            scope.storage,
            self.limits.storage_bytes,
            (key.len() as u64).saturating_add(std::mem::size_of::<Vec<Vec<Q>>>() as u64),
        )?;
        let costs = self.step_costs(scope, state)?;
        self.costs.insert(key.to_vec(), costs);
        Ok(())
    }
}

impl Costs<'_, '_, '_, '_> {
    /// Every positive draw's cost at `state`; the values are checked and not
    /// kept, since admission computes no expected value.
    fn step_costs(
        &mut self,
        scope: &mut Scope<'_, '_>,
        state: &ModelSimState,
    ) -> Result<Vec<Vec<Q>>, ProbabilityDocumentError> {
        let limits = self.limits;
        let cancel = self.cancel;
        let row = std::mem::size_of::<Vec<Q>>() as u64;
        if let Some(workload) = self.workload {
            let workload = super::claim_subject::evaluator_workload(self.system, workload)
                .ok_or(ProbabilityDocumentError::Unsupported)?;
            let steps = self
                .system
                .weighted_steps_with_budget(state, workload, self.identity, scope.exec)
                .map_err(|error| super::candidate::expansion_refusal(scope.exec, error))?
                .map_err(|stop| {
                    model_graph::unsteppable(
                        self.system,
                        stop,
                        self.item.bounds(),
                        self.item.storage(),
                    )
                })?;
            let mut stutter = false;
            for step in &steps {
                scope
                    .item
                    .poll()
                    .map_err(ProbabilityDocumentError::Stopped)?;
                stutter |= matches!(
                    step.transition,
                    fsl_eval::simulation::model::TransitionId::Stutter
                );
            }
            if stutter {
                return if steps.len() == 1 {
                    Ok(Vec::new())
                } else {
                    Err(ProbabilityDocumentError::Unsupported)
                };
            }
            charge(scope.storage, limits.storage_bytes, row)?;
            let mut costs = Vec::new();
            for step in steps {
                poll(cancel)?;
                if !step.probability.is_zero() {
                    poll(cancel)?;
                    costs.push(self.cost(&step.rewards, scope)?);
                }
            }
            return Ok(vec![costs]);
        }
        let actions = self
            .system
            .actions_with_budget(state, self.identity, scope.exec)
            .map_err(|error| super::candidate::expansion_refusal(scope.exec, error))?
            .map_err(|_| {
                ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::UndecidedSuccessor))
            })?;
        poll(cancel)?;
        let mut rows = Vec::new();
        for action in actions {
            poll(cancel)?;
            charge(scope.storage, limits.storage_bytes, row)?;
            let mut costs = Vec::new();
            for draw in action.draws {
                poll(cancel)?;
                if draw.probability.is_zero() {
                    continue;
                }
                if draw.successors.len() != 1 {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
                poll(cancel)?;
                costs.push(self.cost(&draw.rewards, scope)?);
            }
            rows.push(costs);
        }
        Ok(rows)
    }

    /// One draw's cost: its value of the claim's reward, zero when the draw
    /// has none; a nonnegative integer, or a quantity in the reward's unit.
    fn cost(
        &mut self,
        rewards: &[(Identifier, Value)],
        scope: &mut Scope<'_, '_>,
    ) -> Result<Q, ProbabilityDocumentError> {
        let limits = self.limits;
        let cancel = self.cancel;
        poll(cancel)?;
        if self.remaining_edges == 0 {
            let bound = limits.edges as u64;
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Edges,
                bound,
                actual: bound.saturating_add(1),
            });
        }
        self.remaining_edges -= 1;
        charge(
            scope.storage,
            limits.storage_bytes,
            std::mem::size_of::<Q>() as u64,
        )?;
        let Some((_, value)) = rewards.iter().find(|(name, _)| name == self.name) else {
            return arithmetic::from_integer(self.item, &filament_exact::Integer::from(0_i64))
                .map_err(arithmetic_error);
        };
        let (numerator, denominator) = match value {
            Value::Integer(integer) => (integer.magnitude_bits(), 1),
            Value::Quantity(quantity) => (
                quantity.magnitude().numerator().magnitude_bits(),
                quantity.magnitude().denominator().magnitude_bits(),
            ),
            _ => return Err(ProbabilityDocumentError::Unsupported),
        };
        let widest = numerator.max(denominator);
        if widest > limits.scalar_bits {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::RationalBits,
                bound: limits.scalar_bits,
                actual: widest,
            });
        }
        charge(
            scope.storage,
            limits.storage_bytes,
            numerator
                .div_ceil(8)
                .saturating_add(denominator.div_ceil(8)),
        )?;
        let value = match (value, &self.unit) {
            (Value::Integer(integer), None) => {
                arithmetic::from_integer(self.item, integer).map_err(arithmetic_error)?
            }
            (Value::Quantity(quantity), Some(unit)) if quantity.unit() == unit => {
                arithmetic::copy(self.item, quantity.magnitude()).map_err(arithmetic_error)?
            }
            _ => return Err(ProbabilityDocumentError::Unsupported),
        };
        let zero = arithmetic::from_integer(self.item, &filament_exact::Integer::from(0_i64))
            .map_err(arithmetic_error)?;
        if arithmetic::compare(self.item, &value, &zero).map_err(arithmetic_error)?
            == std::cmp::Ordering::Less
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let widest = value
            .numerator()
            .magnitude_bits()
            .max(value.denominator().magnitude_bits());
        if widest > limits.scalar_bits {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::RationalBits,
                bound: limits.scalar_bits,
                actual: widest,
            });
        }
        Ok(value)
    }
}

fn rank_limit() -> ProbabilityDocumentError {
    ProbabilityDocumentError::Limit {
        limit: ProbabilityDocumentLimit::Rank,
        bound: MAX_RANK,
        actual: MAX_RANK + 1,
    }
}

fn arithmetic_error(error: crate::exact_probabilistic::Fail) -> ProbabilityDocumentError {
    match error {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
    }
}

/// The cyclic-DTMC progress witness: the reverse distance of every state
/// from the targets, under the rank ceiling.
pub(super) fn progress_ranks(
    graph: &Graph,
    limits: ProbabilityDocumentLimits,
    item: &ItemExec<'_>,
    scope: &mut Scope<'_, '_>,
) -> Result<BTreeMap<Vec<u8>, u64>, ProbabilityDocumentError> {
    let reference = std::mem::size_of::<&Vec<u8>>() as u64;
    let mut reverse = BTreeMap::<&[u8], Vec<&[u8]>>::new();
    let mut ranks = BTreeMap::<&[u8], u64>::new();
    let mut pending = VecDeque::new();
    let zero = arithmetic::from_integer(item, &filament_exact::Integer::from(0_i64))
        .map_err(arithmetic_error)?;
    for (key, node) in &graph.states {
        item.poll().map_err(ProbabilityDocumentError::Stopped)?;
        charge(
            scope.storage,
            limits.storage_bytes,
            (key.len() as u64)
                .saturating_add(
                    std::mem::size_of::<(fsl_replay::ProbabilityProductKey, u64)>() as u64,
                ),
        )?;
        ranks.insert(key, 0);
        if node.terminal == Some(true) {
            charge(scope.storage, limits.storage_bytes, reference)?;
            pending.push_back(key.as_slice());
        }
        for edge in node.choices.iter().flatten() {
            item.poll().map_err(ProbabilityDocumentError::Stopped)?;
            if arithmetic::compare(item, &edge.probability, &zero).map_err(arithmetic_error)?
                == std::cmp::Ordering::Greater
            {
                charge(
                    scope.storage,
                    limits.storage_bytes,
                    (std::mem::size_of::<(&Vec<u8>, Vec<&Vec<u8>>)>() as u64)
                        .saturating_add(reference),
                )?;
                reverse
                    .entry(edge.target.as_slice())
                    .or_default()
                    .push(key.as_slice());
            }
        }
    }
    let mut seen = BTreeSet::new();
    while let Some(key) = pending.pop_front() {
        item.poll().map_err(ProbabilityDocumentError::Stopped)?;
        let next = ranks
            .get(key)
            .copied()
            .ok_or(ProbabilityDocumentError::Malformed)?
            .checked_add(1)
            .filter(|rank| *rank <= MAX_RANK)
            .ok_or_else(rank_limit)?;
        for previous in reverse.get(key).into_iter().flatten() {
            item.poll().map_err(ProbabilityDocumentError::Stopped)?;
            if graph
                .states
                .get(*previous)
                .is_some_and(|node| node.terminal != Some(true))
                && !seen.contains(previous)
            {
                charge(scope.storage, limits.storage_bytes, 2 * reference)?;
                seen.insert(*previous);
                ranks.insert(previous, next);
                pending.push_back(previous);
            }
        }
    }
    Ok(ranks
        .into_iter()
        .map(|(key, rank)| (key.to_vec(), rank))
        .collect())
}

/// Storage for one topological traversal: an indegree, a ready-set entry and
/// an output key per state.
fn reserve_order(
    graph: &Graph,
    scope: &mut Scope<'_, '_>,
    bound: u64,
) -> Result<(), ProbabilityDocumentError> {
    let label = std::mem::size_of::<fsl_replay::ProbabilityProductKey>() as u64;
    for key in graph.states.keys() {
        scope
            .item
            .poll()
            .map_err(ProbabilityDocumentError::Stopped)?;
        let bytes = (key.len() as u64)
            .saturating_mul(3)
            .saturating_add(
                std::mem::size_of::<(fsl_replay::ProbabilityProductKey, usize)>() as u64,
            )
            .saturating_add(label.saturating_mul(2));
        charge(scope.storage, bound, bytes)?;
    }
    Ok(())
}

/// The acyclic profile: the graph terminates beyond an early target, every
/// non-target state has a move, and every state's height fits a rank.
fn acyclic_ranks(
    mut graph: Graph,
    mut costs: BTreeMap<Vec<u8>, Vec<Vec<Q>>>,
    expand: Option<&BTreeSet<Vec<u8>>>,
    limits: ProbabilityDocumentLimits,
    scope: &mut Scope<'_, '_>,
) -> Result<RewardSubject, ProbabilityDocumentError> {
    let label = std::mem::size_of::<fsl_replay::ProbabilityProductKey>() as u64;
    reserve_order(&graph, scope, limits.storage_bytes)?;
    model_graph::topological_order(&graph, scope.item)?;
    // A state a partial product leaves unexpanded has no choices to read, so
    // only an expanded one can be a non-target terminal.
    for (key, node) in &graph.states {
        scope
            .item
            .poll()
            .map_err(ProbabilityDocumentError::Stopped)?;
        if expand.is_none_or(|named| named.contains(key))
            && node.choices.is_empty()
            && node.terminal != Some(true)
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
    }
    for key in graph.states.keys() {
        scope
            .item
            .poll()
            .map_err(ProbabilityDocumentError::Stopped)?;
        let bytes = (key.len() as u64)
            .saturating_mul(2)
            .saturating_add(label)
            .saturating_add(std::mem::size_of::<(
                fsl_replay::ProbabilityProductKey,
                (Option<bool>, Vec<Vec<model_graph::Edge>>),
            )>() as u64);
        charge(scope.storage, limits.storage_bytes, bytes)?;
    }
    // Stop at the first target: the part reached from all initial states
    // without passing a target.
    let mut pending = VecDeque::from(graph.initials.clone());
    let mut queued = graph.initials.iter().cloned().collect::<BTreeSet<_>>();
    let mut stopped = BTreeMap::new();
    while let Some(key) = pending.pop_front() {
        scope
            .item
            .poll()
            .map_err(ProbabilityDocumentError::Stopped)?;
        if stopped.contains_key(&key) {
            continue;
        }
        let mut node = graph
            .states
            .remove(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if node.terminal == Some(true) {
            node.choices.clear();
            costs.remove(&key);
        } else {
            for edge in node.choices.iter().flatten() {
                scope
                    .item
                    .poll()
                    .map_err(ProbabilityDocumentError::Stopped)?;
                if queued.insert(edge.target.clone()) {
                    pending.push_back(edge.target.clone());
                }
            }
        }
        stopped.insert(key, node);
    }
    graph.states = stopped;
    reserve_order(&graph, scope, limits.storage_bytes)?;
    for key in graph.states.keys() {
        scope
            .item
            .poll()
            .map_err(ProbabilityDocumentError::Stopped)?;
        charge(
            scope.storage,
            limits.storage_bytes,
            (key.len() as u64)
                .saturating_add(
                    std::mem::size_of::<(fsl_replay::ProbabilityProductKey, u64)>() as u64,
                ),
        )?;
    }
    let mut ranks = BTreeMap::<Vec<u8>, u64>::new();
    for key in model_graph::topological_order(&graph, scope.item)?
        .into_iter()
        .rev()
    {
        scope
            .item
            .poll()
            .map_err(ProbabilityDocumentError::Stopped)?;
        let node = graph
            .states
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut rank = 0_u64;
        for edge in node.choices.iter().flatten() {
            scope
                .item
                .poll()
                .map_err(ProbabilityDocumentError::Stopped)?;
            let successor = ranks
                .get(&edge.target)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            rank = rank.max(
                successor
                    .checked_add(1)
                    .filter(|rank| *rank <= MAX_RANK)
                    .ok_or_else(rank_limit)?,
            );
        }
        ranks.insert(key, rank);
    }
    costs.retain(|key, _| graph.states.contains_key(key));
    Ok(RewardSubject {
        graph,
        ranks,
        costs: None,
        objective: None,
    })
}
