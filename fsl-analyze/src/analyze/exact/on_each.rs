// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own `on each` settlement (FR-875, FR-1051 P-4): every
//! instance of the claim's trigger binder read over its own phase graph, the
//! FR-201 `conditional` ratio certificate when every instance holds, and the
//! FSpec FR-413 path-set evidence of the first instance in key order that
//! fails.
//!
//! An instance is read from its first activating position and conditioned
//! on activating (FR-196 "Conditioned readings"): its value is
//! `Pr(eventually target and activated) / Pr(activated)`, and an instance
//! with `Pr(activated) = 0` holds vacuously. The checker rebuilds every phase
//! graph, row and refutation with its own code; the two share the data types
//! (`ProbabilityProductKey`, `ProbabilisticCounterexample`), the model's step
//! relation and predicate reader, and the S-12 schedule spelling, never a
//! derivation.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};
use std::num::NonZeroUsize;

use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine as _};
use filament_exact::{Cancel, Meter, ObjectReference, Rational, RationalArithmetic, WorkScope};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    ModelSimState, ModelSystem, PredicateReading, ScheduledIdentity, TransitionId, Unsteppable,
    WeightedStep,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_package::ObligationIdentity;
use fsl_replay::{
    Combined, ExactProbBuildIssue, ExactProbabilityGraphError, ExactProbabilityValue, InstanceFold,
    InstanceVerdict, ModelCheckLimit, ProbabilisticCounterexample, ProbabilityDocumentError,
    ProbabilityDocumentIoLimits, ProbabilityDocumentLimit, ProbabilityDocumentLimits,
    ProbabilityProductKey, ProbabilityWitnessPath, ProbabilityWitnessStep, ProductAction, Step,
};
use fsl_semantics::check::{
    ActivationGuard, Bound, CheckedPredicate, CheckedProbabilisticClaim, ClaimActivation, ProbForm,
    ReachTarget, StatePredicate, TemporalProfile, Workload,
};
use ix_trace_rs::implements;
use quire_canonical::{Encode, Reservation, ReservationDenied, Sink, Writer};

use super::model_graph::poll;
use crate::model_check::{parameter_instances, ParameterRequest};

const PROFILE: &str = "filament.probability-objective/on-each-reachability/v1";

type Key = ProbabilityProductKey;

/// What `on each` settles to.
pub enum OnEach {
    /// The subject has no initial state: `no-initial-state`, before
    /// `no-instance` (FSpec FR-361-AC-16).
    NoInitialState,
    /// The population has no instance (FR-875-AC-1).
    NoInstance,
    /// Every instance holds: the unchecked `conditional` certificate bytes.
    Holds {
        /// Canonical certificate document bytes.
        document: Vec<u8>,
    },
    /// The first instance in key order that fails, with its evidence.
    Fails {
        /// Unreplayed path-set evidence naming the instance.
        evidence: Box<ProbabilisticCounterexample>,
    },
}

/// One positive-probability step of an instance's phase graph.
#[derive(Clone)]
struct Edge {
    to: Key,
    probability: Rational,
    action: ScheduledIdentity,
    transition: ModelTransition,
    draw: Vec<filament_exact::Value>,
}

/// One state of an instance's phase graph.
struct WalkState {
    /// The activation guard has held at or before this state.
    active: bool,
    /// `Some(true)` for an active state at the target, `Some(false)` for a
    /// state with no successor, `None` for a state with successors.
    terminal: Option<bool>,
    edges: Vec<Edge>,
}

/// The phase graph of one instance from one initial state.
struct Walk {
    root: Key,
    states: BTreeMap<Key, WalkState>,
    models: BTreeMap<Key, ModelSimState>,
}

/// One instance read from one initial state.
struct Root {
    over: Option<ObjectReference>,
    reference: ObjectReference,
    start: ModelSimState,
    walk: Walk,
}

/// The states, edges and key storage one item spends across every
/// instance's graph.
#[derive(Default)]
struct Spent {
    states: usize,
    edges: usize,
    storage: u64,
}

impl Spent {
    fn state(
        &mut self,
        key: &Key,
        limits: ProbabilityDocumentLimits,
    ) -> Result<(), ProbabilityDocumentError> {
        self.states = self.states.saturating_add(1);
        if self.states > limits.states {
            return Err(ExactProbabilityGraphError::LimitReached.into());
        }
        let actual = self
            .storage
            .saturating_add(u64::try_from(key.as_bytes().len()).unwrap_or(u64::MAX));
        if actual > limits.storage_bytes {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound: limits.storage_bytes,
                actual,
            });
        }
        self.storage = actual;
        Ok(())
    }

    fn edge(&mut self, limits: ProbabilityDocumentLimits) -> Result<(), ProbabilityDocumentError> {
        self.edges = self.edges.saturating_add(1);
        if self.edges > limits.edges {
            return Err(ExactProbabilityGraphError::EdgeLimitReached.into());
        }
        Ok(())
    }
}

/// The admitted `on-each-reachability/v1` subject (FR-875 "Profile
/// boundary").
struct Subject<'a> {
    guard: Option<ActivationGuard<'a>>,
    target: &'a CheckedPredicate,
    bound: &'a Bound,
    workload: &'a Workload,
}

fn admit<'a>(
    system: &ModelSystem<'a>,
    claim: &'a CheckedProbabilisticClaim,
) -> Result<Subject<'a>, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    let ProbForm::Reach {
        bound,
        target: ReachTarget::Eventually(target),
    } = &claim.form
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    if !claim.fairness.is_empty()
        || TemporalProfile::from_identity(claim.profile.identity())
            != Some(TemporalProfile::InfiniteTrace)
        || !matches!(
            TimedSystem::for_subject(system, &claim.subject),
            Err(TimedSubjectRefusal::NoTimedModel { .. })
        )
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let workload = super::claim_subject::claim_workload(system, claim)?
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    Ok(Subject {
        guard: claim.activation.guard(),
        target,
        bound,
        workload,
    })
}

/// The instance set of an `on each` claim (FR-875 "Instances"): its initial
/// states, `over` instances (one `None` without an `over` parameter) and
/// activation objects, each expanded once.
struct Instances {
    initials: Vec<ModelSimState>,
    overs: Vec<Option<ObjectReference>>,
    each: Vec<ObjectReference>,
}

impl Instances {
    /// Read the populations only; the claim's profile is not consulted.
    fn of(
        system: &ModelSystem<'_>,
        claim: &CheckedProbabilisticClaim,
    ) -> Result<Self, ProbabilityDocumentError> {
        let ClaimActivation::Each { value_type, .. } = &claim.activation else {
            return Err(ProbabilityDocumentError::Unsupported);
        };
        let overs = match &claim.over {
            None => vec![None],
            Some(over) => references(system, &over.value_type)?
                .into_iter()
                .map(Some)
                .collect(),
        };
        Ok(Self {
            initials: system.initial(),
            overs,
            each: references(system, value_type)?,
        })
    }
}

/// What an `on each` claim's instances are (FR-125 "Instancing").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OnEachInstances {
    /// The subject has an initial state and the claim has an instance.
    Some,
    /// The subject has no initial state.
    NoInitialState,
    /// The subject has an initial state and the claim no instance.
    NoInstance,
}

/// The object types `claim` ranges over, its `over` parameter then its
/// `on each` binder, as FR-125's ordering reads them (`parameter_instances`).
/// S3 admits only object types in both places.
pub(super) fn claim_parameters<'a, 'm>(
    system: &'a ModelSystem<'m>,
    claim: &'a CheckedProbabilisticClaim,
) -> Vec<ParameterRequest<'a, 'm>> {
    let over = claim
        .over
        .as_ref()
        .map(|over| (over.name.as_str(), &over.value_type));
    let each = match &claim.activation {
        ClaimActivation::Each {
            binder, value_type, ..
        } => Some((binder.as_str(), &**value_type)),
        _ => None,
    };
    over.into_iter()
        .chain(each)
        .filter_map(|(name, value_type)| match value_type {
            filament_exact::ValueType::Reference(object) => Some(ParameterRequest {
                name,
                object,
                system,
            }),
            _ => None,
        })
        .collect()
}

/// The producer's own FR-125 instancing reading of an `on each` claim, over
/// its `over` type and its activation type together. Only the populations
/// are read.
fn instancing(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> Result<OnEachInstances, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::NoClaimInstances;
    if !matches!(claim.activation, ClaimActivation::Each { .. }) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    match parameter_instances(&[system], &claim_parameters(system, claim)) {
        Ok(_) => Ok(OnEachInstances::Some),
        Err(NoClaimInstances::NoInitialState) => Ok(OnEachInstances::NoInitialState),
        Err(NoClaimInstances::NoInstance) => Ok(OnEachInstances::NoInstance),
        Err(NoClaimInstances::NotSimulated(error)) => Err(not_simulated(error)),
    }
}

/// A population that does not expand, as the document refusal it settles.
fn not_simulated(error: fsl_eval::simulation::NotSimulated) -> ProbabilityDocumentError {
    ProbabilityDocumentError::from(match error {
        fsl_eval::simulation::NotSimulated::RequiresBound(_) => {
            ExactProbabilityGraphError::RequiresBound
        }
        fsl_eval::simulation::NotSimulated::Extent(
            fsl_semantics::family::ClassifyFailure::Limit(_),
        ) => ExactProbabilityGraphError::ExtentLimit,
        fsl_eval::simulation::NotSimulated::ConflictingIdentity(_) => {
            ExactProbabilityGraphError::ConflictingIdentity
        }
        _ => ExactProbabilityGraphError::ExpansionRefused,
    })
}

/// The written reference of each instance of `value_type` (FR-741
/// "Binding").
#[implements("FR-125-AC-9")]
fn references(
    system: &ModelSystem<'_>,
    value_type: &filament_exact::ValueType,
) -> Result<Vec<ObjectReference>, ProbabilityDocumentError> {
    let filament_exact::ValueType::Reference(object) = value_type else {
        return Err(ExactProbabilityGraphError::UnsupportedBinding.into());
    };
    let instances: Vec<ModelInstance> = system.instances(value_type).map_err(not_simulated)?;
    instances
        .iter()
        .map(|instance| {
            system
                .written_reference(object.clone(), instance)
                .map_err(|_| ExactProbabilityGraphError::ExpansionRefused.into())
        })
        .collect()
}

fn build_issue(issue: ExactProbBuildIssue) -> ProbabilityDocumentError {
    ProbabilityDocumentError::Build(Box::new(issue))
}

fn holds<P: StatePredicate>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    predicate: &P,
    over: Option<&ObjectReference>,
    instance: &ObjectReference,
    cancel: &Cancel,
) -> Result<bool, ProbabilityDocumentError> {
    let readings = system.state_predicates_bound_with_cancel(
        state,
        &[(
            predicate,
            over,
            vec![filament_exact::Value::Reference(instance.clone())],
        )],
        cancel,
    );
    poll(cancel)?;
    let reading = readings
        .map_err(|stop| build_issue(ExactProbBuildIssue::Expansion(stop)))?
        .pop()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    match reading {
        PredicateReading::True => Ok(true),
        PredicateReading::False => Ok(false),
        PredicateReading::Undefined { cause, .. } => {
            Err(ProbabilityDocumentError::UndefinedPredicate(cause))
        }
        PredicateReading::Refused(outcome) => {
            Err(build_issue(ExactProbBuildIssue::Predicate(outcome)))
        }
    }
}

/// The positive-probability steps of `state` under the workload; none for a
/// state that only stutters.
fn moves(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    workload: &Workload,
    cancel: &Cancel,
) -> Result<Vec<WeightedStep>, ProbabilityDocumentError> {
    let workload = super::claim_subject::evaluator_workload(system, workload)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    let stepped = system.weighted_steps_with_cancel(state, workload, cancel);
    poll(cancel)?;
    let steps = stepped
        .map_err(|stop| build_issue(ExactProbBuildIssue::Expansion(stop)))?
        .map_err(|stop| {
            build_issue(match stop {
                Unsteppable::NotMarkov(cause) => ExactProbBuildIssue::NotMarkov(cause),
                Unsteppable::UndecidedSuccessor(_) => ExactProbBuildIssue::UndecidedSuccessor,
            })
        })?;
    if steps
        .iter()
        .any(|step| matches!(step.transition, TransitionId::Stutter))
    {
        return if steps.len() == 1 {
            Ok(Vec::new())
        } else {
            Err(ProbabilityDocumentError::Unsupported)
        };
    }
    Ok(steps
        .into_iter()
        .filter(|step| !step.probability.is_zero())
        .collect())
}

/// One instance's phase graph from `start`, breadth first.
#[allow(clippy::too_many_arguments)]
fn walk(
    system: &ModelSystem<'_>,
    subject: &Subject<'_>,
    start: &ModelSimState,
    over: Option<&ObjectReference>,
    instance: &ObjectReference,
    limits: ProbabilityDocumentLimits,
    spent: &mut Spent,
    cancel: &Cancel,
) -> Result<Walk, ProbabilityDocumentError> {
    let io = ProbabilityDocumentIoLimits {
        bytes: limits.bytes,
        storage_bytes: limits.storage_bytes,
    };
    let key = |state: &ModelSimState, active: bool| {
        let (model, _) = system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        super::keys::on_each_state_key(over, instance, active, &model, io, cancel)
    };
    let activates = |state: &ModelSimState| match &subject.guard {
        Some(guard) => holds(system, state, guard, over, instance, cancel),
        None => Ok(true),
    };
    let first = activates(start)?;
    let root = key(start, first)?;
    spent.state(&root, limits)?;
    let mut states = BTreeMap::new();
    let mut models = BTreeMap::from([(root.clone(), start.clone())]);
    let mut seen = BTreeSet::from([root.clone()]);
    let mut pending = VecDeque::from([(root.clone(), start.clone(), first)]);
    while let Some((at, state, active)) = pending.pop_front() {
        poll(cancel)?;
        if active && holds(system, &state, subject.target, over, instance, cancel)? {
            states.insert(
                at,
                WalkState {
                    active,
                    terminal: Some(true),
                    edges: Vec::new(),
                },
            );
            continue;
        }
        let steps = moves(system, &state, subject.workload, cancel)?;
        if steps.is_empty() {
            states.insert(
                at,
                WalkState {
                    active,
                    terminal: Some(false),
                    edges: Vec::new(),
                },
            );
            continue;
        }
        let mut edges = Vec::with_capacity(steps.len());
        for step in steps {
            poll(cancel)?;
            let next_active = active || activates(&step.post)?;
            let to = key(&step.post, next_active)?;
            spent.edge(limits)?;
            let (TransitionId::Operation(transition), Some(action)) =
                (step.transition, step.identity)
            else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            if seen.insert(to.clone()) {
                spent.state(&to, limits)?;
                models.insert(to.clone(), step.post.clone());
                pending.push_back((to.clone(), step.post, next_active));
            }
            edges.push(Edge {
                to,
                probability: step.probability,
                action,
                transition,
                draw: step.random,
            });
        }
        states.insert(
            at,
            WalkState {
                active,
                terminal: None,
                edges,
            },
        );
    }
    Ok(Walk {
        root,
        states,
        models,
    })
}

#[implements("FR-875-AC-3")]
fn roots(
    system: &ModelSystem<'_>,
    subject: &Subject<'_>,
    instances: &Instances,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<Root>, ProbabilityDocumentError> {
    let mut spent = Spent::default();
    let mut found = Vec::new();
    // Instance by instance, the initial state varying fastest: the first
    // failing root is then the first failing instance in key order.
    for over in &instances.overs {
        for reference in &instances.each {
            for start in &instances.initials {
                let walked = walk(
                    system,
                    subject,
                    start,
                    over.as_ref(),
                    reference,
                    limits,
                    &mut spent,
                    cancel,
                )?;
                found.push(Root {
                    over: over.clone(),
                    reference: reference.clone(),
                    start: start.clone(),
                    walk: walked,
                });
            }
        }
    }
    Ok(found)
}

/// Exact arithmetic charged to the item's work and held to the scalar
/// ceiling.
struct Arith<'a> {
    meter: &'a mut Meter,
    cancel: &'a Cancel,
    limits: ProbabilityDocumentLimits,
}

impl Arith<'_> {
    fn apply(
        &mut self,
        operation: RationalArithmetic<'_>,
    ) -> Result<Rational, ProbabilityDocumentError> {
        poll(self.cancel)?;
        let value = match filament_exact::evaluate_rational_arithmetic(operation, None, self.meter)
        {
            filament_exact::Outcome::Completed(value) => value,
            filament_exact::Outcome::Incomplete(incomplete) => {
                return Err(match self.cancel.tripped() {
                    Some(cause) => ProbabilityDocumentError::Cancelled(cause),
                    None => ProbabilityDocumentError::Accounting(Box::new(incomplete)),
                });
            }
            filament_exact::Outcome::Undefined(_) | filament_exact::Outcome::Refused(_) => {
                return Err(ProbabilityDocumentError::Malformed);
            }
        };
        let bits = value
            .numerator()
            .magnitude_bits()
            .max(value.denominator().magnitude_bits());
        if bits > self.limits.scalar_bits {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::RationalBits,
                bound: self.limits.scalar_bits,
                actual: bits,
            });
        }
        Ok(value)
    }
}

fn rational(value: i64) -> Rational {
    Rational::from_integer(value.into())
}

/// Successors before predecessors. A cycle has no ordering and is refused:
/// the rows below are the unique solution only on an acyclic graph.
fn postorder<'a>(
    walk: &'a Walk,
    cancel: &Cancel,
) -> Result<Vec<&'a Key>, ProbabilityDocumentError> {
    let mut order = Vec::with_capacity(walk.states.len());
    let mut done: BTreeSet<&Key> = BTreeSet::new();
    let mut open: BTreeSet<&Key> = BTreeSet::from([&walk.root]);
    let mut stack: Vec<(&Key, usize)> = vec![(&walk.root, 0)];
    while let Some((at, next)) = stack.pop() {
        poll(cancel)?;
        let state = walk
            .states
            .get(at)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        match state.edges.get(next) {
            None => {
                open.remove(at);
                done.insert(at);
                order.push(at);
            }
            Some(edge) => {
                stack.push((at, next + 1));
                if open.contains(&edge.to) {
                    return Err(ExactProbabilityGraphError::Cycle.into());
                }
                if !done.contains(&edge.to) {
                    open.insert(&edge.to);
                    stack.push((&edge.to, 0));
                }
            }
        }
    }
    Ok(order)
}

type Rows = BTreeMap<Key, Rational>;

/// FR-196 "Conditioned readings": a state's numerator `Pr(eventually target
/// and activated)` and denominator `Pr(activated)`. An active state has
/// denominator 1, and numerator 1 at the target; another decided state has
/// 0; an undecided state has its successors' probability-weighted sum.
fn row(
    state: &WalkState,
    numerator: bool,
    rows: &Rows,
    arith: &mut Arith<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    match (numerator, state.active, state.terminal) {
        (false, true, _) | (true, true, Some(true)) => Ok(rational(1)),
        (_, _, Some(_)) => Ok(rational(0)),
        (_, _, None) => {
            let mut sum = rational(0);
            let mut mass = rational(0);
            for edge in &state.edges {
                let next = rows
                    .get(&edge.to)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let product = arith.apply(RationalArithmetic::Multiply(&edge.probability, next))?;
                sum = arith.apply(RationalArithmetic::Add(&sum, &product))?;
                mass = arith.apply(RationalArithmetic::Add(&mass, &edge.probability))?;
            }
            if mass != rational(1) {
                return Err(ProbabilityDocumentError::Malformed);
            }
            Ok(sum)
        }
    }
}

/// Every root's rows and the shared height ranks: a decided state 0, any
/// other one more than its highest successor.
fn solve(
    roots: &[Root],
    arith: &mut Arith<'_>,
) -> Result<(Rows, Rows, BTreeMap<Key, u64>), ProbabilityDocumentError> {
    let mut numerator = Rows::new();
    let mut denominator = Rows::new();
    let mut heights: BTreeMap<Key, u64> = BTreeMap::new();
    for root in roots {
        for key in postorder(&root.walk, arith.cancel)? {
            if numerator.contains_key(key) {
                continue;
            }
            let state = root
                .walk
                .states
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let upper = row(state, true, &numerator, arith)?;
            let lower = row(state, false, &denominator, arith)?;
            let height = if state.terminal.is_some() {
                0
            } else {
                let mut most = 0;
                for edge in &state.edges {
                    most = most.max(
                        *heights
                            .get(&edge.to)
                            .ok_or(ProbabilityDocumentError::Malformed)?,
                    );
                }
                most + 1
            };
            heights.insert(key.clone(), height);
            numerator.insert(key.clone(), upper);
            denominator.insert(key.clone(), lower);
        }
    }
    Ok((numerator, denominator, heights))
}

/// A root's conditioned value, absent when it never activates.
fn conditioned(
    root: &Key,
    numerator: &Rows,
    denominator: &Rows,
    arith: &mut Arith<'_>,
) -> Result<Option<Rational>, ProbabilityDocumentError> {
    let (Some(upper), Some(lower)) = (numerator.get(root), denominator.get(root)) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    if lower.is_zero() {
        return Ok(None);
    }
    arith
        .apply(RationalArithmetic::Divide(upper, lower))
        .map(Some)
}

fn meets(bound: &Bound, value: &Rational) -> bool {
    match bound {
        Bound::AtLeast(threshold) => value >= threshold,
        Bound::AtMost(threshold) => value <= threshold,
    }
}

fn values(rows: &Rows) -> Vec<ExactProbabilityValue> {
    rows.iter()
        .map(|(state, value)| ExactProbabilityValue {
            state: state.clone(),
            value: value.clone(),
        })
        .collect()
}

/// What the `on each` claim's instances over `system` are: no initial state,
/// then no `over` instance or no object of the activation's type, settle
/// first (FR-125 "Instancing", FR-875 "Instances"). Only the populations are
/// read, so an empty instance set settles whatever the claim's form or
/// evidence kind.
///
/// # Errors
/// A claim whose activation is not `on each`, a population that has no
/// universe or does not expand, or the cancellation cause.
#[implements("FR-875-AC-1")]
pub fn on_each_has_instance(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    cancel: &Cancel,
) -> Result<OnEachInstances, ProbabilityDocumentError> {
    poll(cancel)?;
    instancing(system, claim)
}

/// Settle every instance of the `on each` claim `claim` (the obligation
/// `item`) over `system`. `max_paths` bounds a refutation's path set
/// (`exact_prob.max_witness_paths`).
///
/// # Errors
/// An unsupported claim form or subject, a refused expansion or predicate,
/// the configured limits or the cancellation cause.
#[implements("FR-203-AC-29", "FR-875-AC-3")]
#[allow(clippy::too_many_arguments)]
pub fn on_each_outcome(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    max_paths: u64,
    cancel: &Cancel,
    work: &WorkScope,
) -> Result<OnEach, ProbabilityDocumentError> {
    poll(cancel)?;
    // No initial state, then no instance, settle before the profile is
    // admitted (FR-125 "Instancing", FR-875-AC-1).
    match instancing(system, claim)? {
        OnEachInstances::NoInitialState => return Ok(OnEach::NoInitialState),
        OnEachInstances::NoInstance => return Ok(OnEach::NoInstance),
        OnEachInstances::Some => {}
    }
    let instances = Instances::of(system, claim)?;
    let subject = admit(system, claim)?;
    let found = roots(system, &subject, &instances, limits, cancel)?;
    let mut meter = work.meter().with_cancel(cancel.clone());
    let mut arith = Arith {
        meter: &mut meter,
        cancel,
        limits,
    };
    let (numerator, denominator, heights) = solve(&found, &mut arith)?;
    let ranking: Vec<(Key, u64)> = heights.into_iter().collect();
    // FR-621: the shared fold over the roots in key order, so the first
    // failing instance is the item's.
    let count = NonZeroUsize::new(found.len()).ok_or(ProbabilityDocumentError::Malformed)?;
    let mut fold = InstanceFold::new(count);
    let mut activating = false;
    for root in &found {
        let value = conditioned(&root.walk.root, &numerator, &denominator, &mut arith)?;
        activating |= value.is_some();
        let fails = value
            .as_ref()
            .is_some_and(|value| !meets(subject.bound, value));
        let verdict = if fails {
            InstanceVerdict::Refuted(Some(root))
        } else {
            InstanceVerdict::Proved(None)
        };
        if fold.push(verdict) == Step::Stop {
            break;
        }
    }
    match fold.finish() {
        Ok(Combined::Proved { .. }) => {}
        Ok(Combined::Refuted {
            outcome: Some(root),
            ..
        }) => {
            let evidence = evidence(system, root, subject.bound, item, max_paths, &mut arith)?;
            return Ok(OnEach::Fails {
                evidence: Box::new(evidence),
            });
        }
        _ => return Err(ProbabilityDocumentError::Malformed),
    }
    let parts = activating.then(|| (values(&numerator), values(&denominator)));
    let document = encode(
        &Document {
            identity: item,
            parts: parts.as_ref().map(|(numerator, denominator)| {
                (
                    numerator.as_slice(),
                    denominator.as_slice(),
                    ranking.as_slice(),
                )
            }),
        },
        limits,
        cancel,
    )?;
    Ok(OnEach::Holds { document })
}

/// The keys from which an active state is reachable, the state itself
/// included.
fn activatable<'a>(
    walk: &'a Walk,
    cancel: &Cancel,
) -> Result<BTreeSet<&'a Key>, ProbabilityDocumentError> {
    let mut set: BTreeSet<&Key> = BTreeSet::new();
    for key in postorder(walk, cancel)? {
        let state = walk
            .states
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if state.active || state.edges.iter().any(|edge| set.contains(&edge.to)) {
            set.insert(key);
        }
    }
    Ok(set)
}

/// How a path ending at a state counts toward FSpec FR-413's two masses.
#[derive(Eq, PartialEq)]
enum Leaf {
    /// Activated, and the event is false (`>= θ`) or true (`<= θ`).
    Violating,
    /// No activating state is reachable from here.
    NotActivated,
    /// Activated and not violating: left out of the path set.
    Other,
}

fn leaf_of(bound: &Bound, state: &WalkState, activates: bool) -> Option<Leaf> {
    if !activates {
        return Some(Leaf::NotActivated);
    }
    if state.active && state.terminal.is_some() {
        let violating = match bound {
            Bound::AtLeast(_) => state.terminal == Some(false),
            Bound::AtMost(_) => state.terminal == Some(true),
        };
        return Some(if violating {
            Leaf::Violating
        } else {
            Leaf::Other
        });
    }
    None
}

/// FSpec FR-413: the evidence refutes when `V > (1 - θ) · (1 - N)` for
/// `>= θ` and `V > θ · (1 - N)` for `<= θ`, strictly.
fn refutes(
    bound: &Bound,
    violating: &Rational,
    not_activated: &Rational,
    arith: &mut Arith<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    let rest = arith.apply(RationalArithmetic::Subtract(&rational(1), not_activated))?;
    let share = match bound {
        Bound::AtLeast(threshold) => {
            arith.apply(RationalArithmetic::Subtract(&rational(1), threshold))?
        }
        Bound::AtMost(threshold) => threshold.clone(),
    };
    let goal = arith.apply(RationalArithmetic::Multiply(&share, &rest))?;
    Ok(*violating > goal)
}

/// A frontier node of the most-probable-first path search.
struct Frontier {
    probability: Rational,
    order: usize,
    at: Key,
    trail: Vec<Edge>,
}

impl PartialEq for Frontier {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}
impl Eq for Frontier {}
impl PartialOrd for Frontier {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for Frontier {
    fn cmp(&self, other: &Self) -> Ordering {
        self.probability
            .cmp(&other.probability)
            .then(other.order.cmp(&self.order))
    }
}

/// The failing instance's path set, most probable first, until it refutes.
fn evidence(
    system: &ModelSystem<'_>,
    root: &Root,
    bound: &Bound,
    item: &ObligationIdentity,
    max_paths: u64,
    arith: &mut Arith<'_>,
) -> Result<ProbabilisticCounterexample, ProbabilityDocumentError> {
    let reachable = activatable(&root.walk, arith.cancel)?;
    let mut paths: Vec<Vec<Edge>> = Vec::new();
    let mut violating = rational(0);
    let mut not_activated = rational(0);
    let mut order = 0_usize;
    let mut frontier = BinaryHeap::from([Frontier {
        probability: rational(1),
        order,
        at: root.walk.root.clone(),
        trail: Vec::new(),
    }]);
    // Most probable first; the graph is acyclic, so every trail ends.
    while let Some(node) = frontier.pop() {
        poll(arith.cancel)?;
        let state = root
            .walk
            .states
            .get(&node.at)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        match leaf_of(bound, state, reachable.contains(&node.at)) {
            Some(Leaf::Other) => continue,
            Some(leaf) => {
                if u64::try_from(paths.len()).unwrap_or(u64::MAX) >= max_paths {
                    return Err(build_issue(ExactProbBuildIssue::Limit {
                        limit: ModelCheckLimit::ExactProbMaxWitnessPaths,
                        value: max_paths,
                    }));
                }
                let mass = if leaf == Leaf::Violating {
                    &mut violating
                } else {
                    &mut not_activated
                };
                *mass = arith.apply(RationalArithmetic::Add(mass, &node.probability))?;
                paths.push(node.trail);
                if refutes(bound, &violating, &not_activated, arith)? {
                    break;
                }
            }
            None => {
                for edge in &state.edges {
                    order += 1;
                    let chance = arith.apply(RationalArithmetic::Multiply(
                        &node.probability,
                        &edge.probability,
                    ))?;
                    let mut trail = node.trail.clone();
                    trail.push(edge.clone());
                    frontier.push(Frontier {
                        probability: chance,
                        order,
                        at: edge.to.clone(),
                        trail,
                    });
                }
            }
        }
    }
    if !refutes(bound, &violating, &not_activated, arith)? {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let paths = paths
        .iter()
        .map(|trail| path_of(system, root, trail))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(ProbabilisticCounterexample {
        item: item.clone(),
        binding: root.over.clone(),
        instance: Some(root.reference.clone()),
        initial: root.start.clone(),
        initial_key: root.walk.root.clone(),
        scheduler: Vec::new(),
        paths,
        subsystem: None,
    })
}

fn path_of(
    system: &ModelSystem<'_>,
    root: &Root,
    trail: &[Edge],
) -> Result<ProbabilityWitnessPath, ProbabilityDocumentError> {
    let steps = trail
        .iter()
        .map(|edge| {
            let post = root
                .walk
                .models
                .get(&edge.to)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let schedule = fsl_replay::Schedule::of(system, &edge.action)
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            Ok(ProbabilityWitnessStep {
                choice: ProductAction::Identity(schedule),
                action: Some(edge.action.clone()),
                transition: Some(edge.transition.clone()),
                draw: Some(edge.draw.clone()),
                post: post.clone(),
                post_key: edge.to.clone(),
                elapsed: rational(0),
            })
        })
        .collect::<Result<Vec<_>, ProbabilityDocumentError>>()?;
    Ok(ProbabilityWitnessPath { steps })
}

/// FR-201's `conditional` certificate in FSpec FR-412's spelling: mode
/// `ratio` with an `exact` numerator and denominator part over the shared
/// ranks, or mode `vacuous` with empty top-level `values`.
struct Document<'a> {
    identity: &'a ObligationIdentity,
    parts: Option<RatioParts<'a>>,
}

/// The `ratio` mode's numerator values, denominator values and shared ranks.
type RatioParts<'a> = (
    &'a [ExactProbabilityValue],
    &'a [ExactProbabilityValue],
    &'a [(Key, u64)],
);

impl Document<'_> {
    fn head<S: Sink + ?Sized>(
        &self,
        kind: &str,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        writer.name("identity")?;
        writer.begin_object()?;
        writer.name("node_id")?;
        fsl_foundation::node_wire::encode_node_key(self.identity.node(), writer)?;
        writer.name("model")?;
        match self.identity.model() {
            Some(model) => writer.string(model.as_str())?,
            None => writer.null()?,
        }
        writer.name("ordinal")?;
        writer.integer(i128::from(self.identity.ordinal()))?;
        writer.end_object()?;
        writer.name("objective")?;
        writer.begin_object()?;
        writer.name("profile")?;
        writer.string(PROFILE)?;
        writer.name("optimization")?;
        writer.string("workload")?;
        writer.end_object()?;
        writer.name("kind")?;
        writer.string(kind)
    }

    fn part<S: Sink + ?Sized>(
        &self,
        rows: &[ExactProbabilityValue],
        ranking: &[(Key, u64)],
        writer: &mut Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        writer.begin_object()?;
        self.head("exact", writer)?;
        writer.name("values")?;
        writer.begin_array()?;
        for row in rows {
            writer.begin_object()?;
            writer.name("state")?;
            writer.string(&URL_SAFE_NO_PAD.encode(row.state.as_bytes()))?;
            writer.name("value")?;
            writer.begin_object()?;
            writer.name("numerator")?;
            writer.string(&row.value.numerator().to_string())?;
            writer.name("denominator")?;
            writer.string(&row.value.denominator().to_string())?;
            writer.end_object()?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.name("ranking")?;
        writer.begin_array()?;
        for (state, rank) in ranking {
            writer.begin_object()?;
            writer.name("rank")?;
            writer.integer(i128::from(*rank))?;
            writer.name("state")?;
            writer.string(&URL_SAFE_NO_PAD.encode(state.as_bytes()))?;
            writer.end_object()?;
        }
        writer.end_array()?;
        writer.end_object()
    }
}

impl Encode for Document<'_> {
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        writer.begin_object()?;
        self.head("conditional", writer)?;
        if self.parts.is_none() {
            writer.name("values")?;
            writer.begin_array()?;
            writer.end_array()?;
        }
        writer.name("conditional")?;
        writer.begin_object()?;
        writer.name("mode")?;
        match self.parts {
            Some((numerator, denominator, ranking)) => {
                writer.string("ratio")?;
                writer.name("numerator")?;
                self.part(numerator, ranking, writer)?;
                writer.name("denominator")?;
                self.part(denominator, ranking, writer)?;
            }
            None => writer.string("vacuous")?,
        }
        writer.end_object()?;
        writer.end_object()
    }
}

/// Working storage charged against the certificate's storage ceiling.
struct Storage<'c> {
    used: u64,
    bound: u64,
    cancel: &'c Cancel,
    stop: Option<ProbabilityDocumentError>,
}

impl Reservation for Storage<'_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        if let Err(error) = poll(self.cancel) {
            self.stop = Some(error);
            return Err(ReservationDenied);
        }
        let after = self.used.saturating_add(bytes as u64);
        if after > self.bound {
            self.stop = Some(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                bound: self.bound,
                actual: after,
            });
            return Err(ReservationDenied);
        }
        self.used = after;
        Ok(())
    }
}

fn encode(
    document: &Document<'_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    let mut storage = Storage {
        used: 0,
        bound: limits.storage_bytes,
        cancel,
        stop: None,
    };
    let result = super::keys::encode_charged(document, limits.bytes, &mut storage);
    if let Some(stop) = storage.stop.take() {
        return Err(stop);
    }
    result.map_err(|error| match error {
        quire_canonical::Error::Limit(limit) => ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::Bytes,
            bound: limit.bound,
            actual: limit.required,
        },
        _ => ProbabilityDocumentError::Malformed,
    })
}
