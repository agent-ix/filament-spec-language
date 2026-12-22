// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-187: the probabilistic structure of a model state's successors.
//!
//! [`ModelSystem::actions`] groups FR-120's successors by **scheduled
//! identity** (ADR-024 PM-2: a transition identity without its random
//! arguments) and gives each scheduled identity its draws: every vector of
//! its random parameters' supports, with the product of their PM-1
//! probabilities, the post-states it reaches and its rewards (PM-5).
//! [`ModelSystem::weighted_steps`] resolves the scheduler by a workload
//! (PM-2) and gives each transition its exact step probability, or the first
//! scheduled identity and drawn vector that breaks the Markov condition
//! (PM-3). EN-4 (FR-189) reads this structure and does not compute it.
//!
//! A random parameter's support is its finite domain for enumeration, and a
//! random argument is part of the transition identity, so the support graph
//! is FR-120's state graph: every transition `weighted_steps` gives positive
//! probability is one of FR-120's successors and every such successor gets
//! one (PM-6).

use filament_checked::model::probabilistic::CheckedReward;
use std::cmp::Ordering;
use std::collections::BTreeMap;

use filament_checked::model::probabilistic::CheckedProbabilisticModel;
use filament_checked::model::task::Workload;
use filament_exact::{
    Bounds, EffectiveId, Identifier, Integer, ObjectReference, Outcome, Quantity, Rational, Stop,
    StorageBudget, Value, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::diagnostic::Code;
use fsl_semantics::model::observation::AdmissionFailure;

use ix_trace_rs::implements;

use super::contracts::{verdict, ClauseEvaluationVerdict};
use super::domain::{Domain, Odometer};
use super::encode::{canonical_json, value_enc, values_equal, Typing};
use super::frames::{identity_bytes, text_of};
use super::input::PackageRewards;
use super::walk::{expand_enabled, stop, stopped};
use super::{refused, ClauseOutcome, ModelSimState, ModelSystem, BROKEN};
use crate::context::EvalContext;
use crate::simulation::expansion::ExpansionFailure;
use crate::simulation::StateKey;
use crate::temporal::Numbers;
use crate::value::ProjectedReward;

mod refusal_keys;

/// A transition identity without its random arguments (ADR-024 PM-2): the
/// operation, the receiver and the non-random arguments.
#[derive(Debug)]
pub struct ScheduledIdentity {
    /// The operation's declaration identity text, as
    /// [`ModelTransition::operation`] carries it.
    pub operation: String,
    /// The receiver.
    pub receiver: ObjectReference,
    /// One value per non-random parameter, in declared order.
    pub arguments: Vec<Value>,
}

impl PartialEq for ScheduledIdentity {
    fn eq(&self, other: &Self) -> bool {
        self.operation == other.operation
            && self.receiver == other.receiver
            && same_values(&self.arguments, &other.arguments)
    }
}

/// One scheduled identity enabled at a state, with its draws (FR-187).
#[derive(Debug)]
pub struct Action {
    /// The scheduled identity.
    pub identity: ScheduledIdentity,
    /// One draw per vector of its random parameters' supports, in canonical
    /// order of the vectors; one draw with no random value for an operation
    /// with no random parameter.
    pub draws: Vec<Draw>,
}

/// One vector of a scheduled identity's random arguments (FR-187).
#[derive(Debug)]
pub struct Draw {
    /// The complete operation identity, with every argument in declared order,
    /// retained even when this draw has no successor.
    pub transition: ModelTransition,
    /// One value per random parameter, in declared order.
    pub random: Vec<Value>,
    /// The product of the values' PM-1 probabilities: the draws of an
    /// action sum to exactly 1.
    pub probability: Rational,
    /// FR-120's post-states of the transition, in canonical order: exactly
    /// one when the Markov condition holds (PM-3).
    pub successors: Vec<(ModelTransition, ModelSimState)>,
    /// Every reward of the model, in ascending name order: the operation's
    /// own reward evaluated on the transition's arguments, or 0.
    pub rewards: Vec<(Identifier, Value)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum SuccessorOrdering {
    Canonical,
    Unordered,
}

/// The transition a weighted or sampled step takes: an operation's, or the
/// terminal stutter step (ADR-018 SM-4), which no operation takes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TransitionId {
    /// An application of an operation, by its FR-181 transition identity.
    Operation(ModelTransition),
    /// The terminal stutter step: the state repeats.
    Stutter,
}

/// One transition of a state under a workload, with its exact step
/// probability (FR-187, ADR-024 PM-3).
#[derive(Debug)]
pub struct WeightedStep {
    /// The transition.
    pub transition: TransitionId,
    /// The scheduled identity the transition applies; `None` for the
    /// stutter step.
    pub identity: Option<ScheduledIdentity>,
    /// The drawn random values, in declared order; empty for the stutter
    /// step and for an operation with no random parameter.
    pub random: Vec<Value>,
    /// The post-state.
    pub post: ModelSimState,
    /// The step probability: the operation's weight share, times one over
    /// its enabled scheduled identities, times the draw's probability.
    pub probability: Rational,
    /// The step's rewards, as [`Draw::rewards`]; every reward 0 on the
    /// stutter step.
    pub rewards: Vec<(Identifier, Value)>,
}

/// A scheduled identity and drawn vector with no post-state, or with
/// several under a workload: the subject is not a Markov chain at the state
/// (ADR-024 PM-3).
#[derive(Debug)]
pub struct NotMarkov {
    /// The state's canonical key.
    pub state: StateKey,
    /// The scheduled identity.
    pub transition: ScheduledIdentity,
    /// The complete operation identity of the draw, with every argument in
    /// declared order, retained independently of its post-states.
    pub drawn_transition: ModelTransition,
    /// The drawn random values, in declared order.
    pub random: Vec<Value>,
    /// How many post-states the drawn vector gives: 0, or more than 1.
    pub post_states: u64,
    /// The first two distinct post-state keys in the owner's deterministic
    /// order; empty when there are no post-states.
    pub post_state_examples: Vec<StateKey>,
}

impl PartialEq for NotMarkov {
    fn eq(&self, other: &Self) -> bool {
        self.state == other.state
            && self.transition == other.transition
            && self.drawn_transition == other.drawn_transition
            && same_values(&self.random, &other.random)
            && self.post_states == other.post_states
            && self.post_state_examples == other.post_state_examples
    }
}

/// `same_values` is an equivalence: a drawn vector equals itself.
impl Eq for NotMarkov {}

/// A contract conjunction of an application or a postcondition candidate
/// was undecided at the state (FR-120's `ContractUndetermined` finding), so
/// its successors, and its step probabilities, are not exactly known
/// (FR-187).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndecidedSuccessor {
    /// The state's canonical key.
    pub state: StateKey,
    /// The first contract conjunction the expansion evaluated undefined,
    /// not refused (ADR-018 UE-6): the route refutes with it rather than
    /// reading the state as undecided. `None` when only a refused
    /// conjunction left the successors unknown.
    pub undefined: Option<super::UndefinedContract>,
}

/// Why [`ModelSystem::weighted_steps`] gives a state no step probabilities
/// (FR-187).
#[derive(Debug, PartialEq)]
pub enum Unsteppable {
    /// A scheduled identity and drawn vector has no post-state or several.
    NotMarkov(Box<NotMarkov>),
    /// A contract conjunction was undecided at the state.
    UndecidedSuccessor(UndecidedSuccessor),
}

/// Whether two values are the same: equal typed canonical forms, or equal
/// quantities, which have no such form.
pub(crate) fn same_value(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Quantity(left), Value::Quantity(right)) => {
            left.unit() == right.unit() && left.magnitude() == right.magnitude()
        }
        _ => values_equal(left, right),
    }
}

/// Compare two lists by typed canonical value equality, including quantities.
pub fn same_values(left: &[Value], right: &[Value]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(left, right)| same_value(left, right))
}

/// Two reward lists are the same: equal names and values, in order.
pub fn same_rewards(left: &[(Identifier, Value)], right: &[(Identifier, Value)]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|((left, left_value), (right, right_value))| {
                left == right && same_value(left_value, right_value)
            })
}

/// A value's place in canonical value order: Booleans `false` before
/// `true`; integers, rationals, decimals and quantities (one parameter's
/// quantities share a unit) numerically; enum members by their canonical
/// rank; every other value by its typed canonical form's bytes. Values of
/// one type always have keys of one variant.
#[derive(Debug)]
pub(crate) enum OrderKey {
    Boolean(bool),
    Number(Rational),
    Rank(u32),
    Bytes(Vec<u8>),
}

impl OrderKey {
    const fn variant(&self) -> u8 {
        match self {
            Self::Boolean(_) => 0,
            Self::Number(_) => 1,
            Self::Rank(_) => 2,
            Self::Bytes(_) => 3,
        }
    }

    /// The order of `self` and `other`: by variant, then by value, numbers
    /// compared under `numbers`' bounds.
    fn compare(&self, other: &Self, numbers: &Numbers<'_>) -> Result<Ordering, Stop> {
        Ok(match (self, other) {
            (Self::Boolean(left), Self::Boolean(right)) => left.cmp(right),
            (Self::Number(left), Self::Number(right)) => numbers.order(left, right)?,
            (Self::Rank(left), Self::Rank(right)) => left.cmp(right),
            (Self::Bytes(left), Self::Bytes(right)) => left.cmp(right),
            _ => self.variant().cmp(&other.variant()),
        })
    }
}

/// The lexicographic order of two key vectors, the first key most significant.
fn compare_keys(
    left: &[OrderKey],
    right: &[OrderKey],
    numbers: &Numbers<'_>,
) -> Result<Ordering, Stop> {
    for (left, right) in left.iter().zip(right) {
        let order = left.compare(right, numbers)?;
        if !order.is_eq() {
            return Ok(order);
        }
    }
    Ok(left.len().cmp(&right.len()))
}

/// `value`'s [`OrderKey`], built under the bounds and builder storage of
/// `ctx`.
///
/// # Errors
///
/// The kernel stop of a numeric key or of the canonical bytes;
/// `runtime_invariant`/`established-invariant-broken` when a value ordered
/// by its bytes has no typed canonical form.
pub(crate) fn order_key(
    value: &Value,
    typing: Typing<'_>,
    ctx: &EvalContext<'_>,
) -> Result<OrderKey, ExpansionFailure> {
    let numbers = Numbers::of(ctx);
    Ok(match value {
        Value::Boolean(flag) => OrderKey::Boolean(*flag),
        Value::Integer(integer) => OrderKey::Number(
            numbers
                .rational(integer)
                .map_err(ExpansionFailure::from_stop)?,
        ),
        Value::Rational(rational) => OrderKey::Number(
            numbers
                .copy(rational)
                .map_err(ExpansionFailure::from_stop)?,
        ),
        Value::Decimal(decimal) => OrderKey::Number(
            decimal
                .representation()
                .to_rational(ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?,
        ),
        Value::Quantity(quantity) => OrderKey::Number(
            numbers
                .copy(quantity.magnitude())
                .map_err(ExpansionFailure::from_stop)?,
        ),
        Value::Enum(member) => OrderKey::Rank(member.rank()),
        _ => OrderKey::Bytes(
            super::encode::bounded::value_bytes(value, typing, super::identity_limits(), ctx)
                .map_err(key_stop)?,
        ),
    })
}

/// The expansion stop of a key refusal: a kernel stop stays the stop.
fn key_stop(error: super::ModelKeyError) -> ExpansionFailure {
    match error {
        super::ModelKeyError::Stopped(kernel) => stopped(kernel),
        super::ModelKeyError::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
        ) => ExpansionFailure::allocation(requested),
        _ => stop(BROKEN),
    }
}

/// `keyed` sorted by its keys under `compare`.
fn sort_keyed<K, T>(
    keyed: &mut [(K, T)],
    compare: impl Fn(&K, &K) -> Result<Ordering, Stop>,
) -> Result<(), ExpansionFailure> {
    fsl_eval_kernel::try_sort_by(keyed, |left, right| compare(&left.0, &right.0))
        .map_err(ExpansionFailure::from_stop)
}

/// `items` sorted by `key`, every key computed first and compared under the
/// bounds and builder storage of `ctx`.
pub(crate) fn sorted_by_key<T>(
    items: Vec<T>,
    key: impl Fn(&T) -> Result<OrderKey, ExpansionFailure>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<T>, ExpansionFailure> {
    let numbers = Numbers::of(ctx);
    let mut keyed = items
        .into_iter()
        .map(|item| key(&item).map(|key| (key, item)))
        .collect::<Result<Vec<_>, _>>()?;
    sort_keyed(&mut keyed, |left, right| left.compare(right, &numbers))?;
    Ok(keyed.into_iter().map(|(_, item)| item).collect())
}

/// One value of a random parameter's support, in declared order, borrowed
/// from the checked declarations.
pub(crate) struct SupportItem<'a> {
    /// The value.
    pub(crate) value: &'a Value,
    /// Its declared weight.
    pub(crate) weight: &'a Rational,
    /// Its PM-1 probability.
    pub(crate) probability: &'a Rational,
}

/// A random parameter of an operation: its position among the operation's
/// parameters and its support.
pub(crate) struct RandomSupport<'a> {
    /// The parameter's 0-based position.
    pub(crate) position: usize,
    /// Its support, in declared order.
    pub(crate) items: Vec<SupportItem<'a>>,
}

impl RandomSupport<'_> {
    /// Bounded copies of the support's values, in declared order.
    ///
    /// # Errors
    ///
    /// The kernel stop of a copy under the bounds and builder storage of
    /// `ctx`.
    pub(super) fn values(&self, ctx: &EvalContext<'_>) -> Result<Vec<Value>, Stop> {
        let mut values = Vec::new();
        values
            .try_reserve_exact(self.items.len())
            .map_err(|_| allocation::<Value>(self.items.len()))?;
        for item in &self.items {
            values.push(item.value.checked_copy(ctx.bounds(), ctx.builder())?);
        }
        Ok(values)
    }

    /// The probability of `value`, a value of the support.
    fn probability(&self, value: &Value) -> Option<&Rational> {
        self.items
            .iter()
            .find(|item| same_value(item.value, value))
            .map(|item| item.probability)
    }
}

/// The physical stop of a refused buffer of `count` items of `T`.
fn allocation<T>(count: usize) -> Stop {
    Stop::Physical(filament_exact::PhysicalStop::Allocation {
        requested_bytes: count.saturating_mul(size_of::<T>()),
    })
}

/// Bounded copies of `values` under the bounds and builder storage of `ctx`,
/// their buffer admitted by `key_policy` when there is one.
fn copied_values(
    values: &[Value],
    key_policy: Option<&dyn super::key_budget::KeyPolicy>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Value>, ExpansionFailure> {
    let mut copies = Vec::new();
    super::key_budget::reserve(key_policy, &mut copies, values.len())?;
    for value in values {
        copies.push(
            value
                .checked_copy(ctx.bounds(), ctx.builder())
                .map_err(ExpansionFailure::from_stop)?,
        );
    }
    Ok(copies)
}

/// A bounded copy of `scheduled` under the bounds and builder storage of
/// `ctx`.
fn copied_identity(
    scheduled: &ScheduledIdentity,
    key_policy: Option<&dyn super::key_budget::KeyPolicy>,
    ctx: &EvalContext<'_>,
) -> Result<ScheduledIdentity, ExpansionFailure> {
    if let Some(policy) = key_policy {
        policy.admit(scheduled.operation.len())?;
    }
    Ok(ScheduledIdentity {
        operation: scheduled.operation.clone(),
        receiver: scheduled.receiver.clone(),
        arguments: copied_values(&scheduled.arguments, key_policy, ctx)?,
    })
}

/// What [`ModelSystem`] reads from FR-185's checked declarations: the random
/// supports are borrowed from them, the reward zeros built once.
#[derive(Default)]
pub(super) struct Tables<'a> {
    /// Each operation's random parameters, by (declaring type, name), in
    /// ascending position.
    random: BTreeMap<(EffectiveId, String), Vec<RandomSupport<'a>>>,
    /// Every reward name of the model, ascending, with the zero of its type
    /// (the type of its first declaration).
    names: Vec<(Identifier, Value)>,
    /// Every reward of the model in canonical order.
    rewards: Vec<RewardSlot>,
}

impl<'a> Tables<'a> {
    /// The tables of `model`, the reward names and zeros built under
    /// `bounds` and `storage`.
    pub(super) fn of(
        model: &'a CheckedProbabilisticModel,
        source_model: Option<&filament_checked::model::probabilistic::CheckedProbabilisticModel>,
        read_rewards: Option<&PackageRewards>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        let mut random: BTreeMap<(EffectiveId, String), Vec<RandomSupport<'a>>> = BTreeMap::new();
        for parameter in model.random_parameters() {
            let operation = parameter.operation();
            random
                .entry((operation.declaring().clone(), operation.name().to_owned()))
                .or_default()
                .push(RandomSupport {
                    position: parameter.position(),
                    items: parameter
                        .support()
                        .iter()
                        .map(|value| SupportItem {
                            value: &value.value().0,
                            weight: value.weight(),
                            probability: value.probability(),
                        })
                        .collect(),
                });
        }
        for supports in random.values_mut() {
            supports.sort_by_key(|support| support.position);
        }
        let mut names: BTreeMap<String, Value> = BTreeMap::new();
        // A package route's read rewards are projected one for one.
        if read_rewards.map_or(0, PackageRewards::len) != model.read_rewards().len() {
            return Err(super::fault("reward-projections"));
        }
        let rewards = DeclaredReward::order(model, source_model, read_rewards);
        for reward in rewards
            .iter()
            .filter_map(|slot| DeclaredReward::at(*slot, model, source_model, read_rewards))
        {
            if !names.contains_key(reward.name()) {
                let value_type = reward
                    .value_type()
                    .ok_or_else(|| super::fault("reward-type"))?;
                let zero = zero_of(value_type, bounds, storage)
                    .map_err(|stop| {
                        super::ProbabilityAdmissionFailure::NativeConstruction(
                            ExpansionFailure::from_stop(stop),
                        )
                    })?
                    .ok_or_else(|| super::fault("reward-type"))?;
                names.insert(reward.name().to_owned(), zero);
            }
        }
        let names = names
            .into_iter()
            .map(|(name, zero)| {
                Identifier::construct(name, bounds, storage)
                    .map(|name| (name, zero))
                    .map_err(|stop| {
                        super::ProbabilityAdmissionFailure::NativeConstruction(
                            ExpansionFailure::from_stop(stop),
                        )
                    })
            })
            .collect::<Result<_, _>>()?;
        Ok(Self {
            random,
            names,
            rewards,
        })
    }

    /// The random parameter at `position` of the operation `name` that
    /// `declaring` declares, when it is one.
    pub(super) fn support(
        &self,
        declaring: EffectiveId,
        name: &str,
        position: usize,
    ) -> Option<&RandomSupport<'a>> {
        self.random_of(declaring, name)
            .iter()
            .find(|support| support.position == position)
    }

    /// Every random parameter of the operation, in ascending position.
    pub(crate) fn random_of(&self, declaring: EffectiveId, name: &str) -> &[RandomSupport<'a>] {
        self.random
            .get(&(declaring, name.to_owned()))
            .map_or(&[], Vec::as_slice)
    }
}

/// A reward of the model as its route holds it: the source route's checked
/// expression, or the record the package route reads back from a `reward`
/// node, whose expression is a clause function of the package projected once.
#[derive(Clone, Copy)]
enum DeclaredReward<'m> {
    Source(&'m CheckedReward),
    Read {
        reward: &'m filament_checked::model::probabilistic::CheckedReadReward,
        projected: &'m PackageRewards,
        index: usize,
    },
}

/// Where a reward sits in its route's declarations.
#[derive(Clone, Copy)]
enum RewardSlot {
    Source(usize),
    Read(usize),
}

impl<'m> DeclaredReward<'m> {
    /// Every reward of `model` in canonical order: by operation key, then
    /// name. A package carries no declaration order, so both routes order
    /// their rewards alike, and a model with several negative rewards
    /// refuses at the same one on either.
    fn order(
        model: &'m CheckedProbabilisticModel,
        source_model: Option<&'m filament_checked::model::probabilistic::CheckedProbabilisticModel>,
        read: Option<&'m PackageRewards>,
    ) -> Vec<RewardSlot> {
        let source_rewards = source_model.map_or(0, |source| source.rewards().len());
        let mut slots: Vec<RewardSlot> = (0..source_rewards).map(RewardSlot::Source).collect();
        if read.is_some() {
            slots.extend((0..model.read_rewards().len()).map(RewardSlot::Read));
        }
        slots.sort_by(|left, right| {
            let (left, right) = (
                Self::at(*left, model, source_model, read),
                Self::at(*right, model, source_model, read),
            );
            match (left, right) {
                (Some(left), Some(right)) => {
                    (left.operation_key(), left.name()).cmp(&(right.operation_key(), right.name()))
                }
                _ => std::cmp::Ordering::Equal,
            }
        });
        slots
    }

    /// The reward at `slot`.
    fn at(
        slot: RewardSlot,
        model: &'m CheckedProbabilisticModel,
        source_model: Option<&'m filament_checked::model::probabilistic::CheckedProbabilisticModel>,
        read: Option<&'m PackageRewards>,
    ) -> Option<Self> {
        match slot {
            RewardSlot::Source(index) => source_model?.rewards().get(index).map(Self::Source),
            RewardSlot::Read(index) => Some(Self::Read {
                reward: model.read_rewards().get(index)?,
                projected: read?,
                index,
            }),
        }
    }

    fn name(&self) -> &str {
        match self {
            Self::Source(reward) => reward.name(),
            Self::Read { reward, .. } => reward.name(),
        }
    }

    fn operation_key(&self) -> &filament_checked::key::DeclarationKey {
        match self {
            Self::Source(reward) => reward.operation().key(),
            Self::Read { reward, .. } => reward.operation().key(),
        }
    }

    fn operation_model(&self) -> &str {
        match self {
            Self::Source(reward) => reward.operation().model(),
            Self::Read { reward, .. } => reward.operation().model(),
        }
    }

    fn operation_name(&self) -> &str {
        match self {
            Self::Source(reward) => reward.operation().name(),
            Self::Read { reward, .. } => reward.operation().name(),
        }
    }

    fn operation_declaring(&self) -> EffectiveId {
        match self {
            Self::Source(reward) => reward.operation().declaring().clone(),
            Self::Read { reward, .. } => reward.operation().declaring().clone(),
        }
    }

    /// The operation's parameters, each with its type, in slot order.
    fn parameters(&self) -> &[(String, ValueType)] {
        match self {
            Self::Source(reward) => reward.parameters(),
            Self::Read { reward, .. } => reward.parameters(),
        }
    }

    /// The type of the value the reward computes.
    fn value_type(&self) -> Option<&'m ValueType> {
        match self {
            Self::Source(reward) => Some(reward.value_type()),
            Self::Read {
                projected, index, ..
            } => projected.reward(*index).map(ProjectedReward::value_type),
        }
    }
}

/// The zero of a reward type: `0` of an integer type, `0` of a quantity's
/// unit.
fn zero_of(
    value_type: &ValueType,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<Value>, Stop> {
    Ok(match value_type {
        ValueType::Integer | ValueType::Int(_) => Some(Value::Integer(Integer::zero())),
        ValueType::Quantity(unit) => Some(Value::Quantity(Quantity::new(
            Numbers::under(bounds, storage).zero()?,
            unit.clone(),
        ))),
        _ => None,
    })
}

/// `value` as a record field renders it: an integer in decimal, a Boolean
/// as `true` or `false`, anything else by its typed canonical text.
fn rendered_value(
    value: &Value,
    typing: Typing<'_>,
    ctx: &EvalContext<'_>,
) -> Result<String, ExpansionFailure> {
    match value {
        Value::Integer(integer) => Numbers::of(ctx)
            .decimal(integer)
            .map_err(ExpansionFailure::from_stop),
        Value::Boolean(flag) => Ok(flag.to_string()),
        _ => text_of(value, typing),
    }
}

/// Whether a reward value is below zero.
fn is_negative(value: &Value) -> bool {
    match value {
        Value::Integer(integer) => integer.is_negative(),
        Value::Quantity(quantity) => quantity.magnitude().numerator().is_negative(),
        _ => false,
    }
}

impl ModelSystem<'_> {
    /// Clone an existing scheduled identity after its ordinary owning string,
    /// argument vector and atomic payload copies have been admitted by the
    /// caller. Arc-backed value graphs remain shared as in ordinary Clone.
    ///
    /// # Errors
    /// The caller's original storage, value-limit or cancellation stop.
    #[implements("FR-196-AC-28", "FR-204-AC-45")]
    pub fn clone_scheduled_identity_with_budget(
        &self,
        scheduled: &ScheduledIdentity,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<ScheduledIdentity, super::ModelKeyError> {
        clone_scheduled_identity_in(scheduled, identity, ctx)
    }

    /// [`Self::clone_scheduled_identity_with_budget`] under the caller's
    /// bounds and a handle on its builder storage, for a caller whose context
    /// is lent to a running walk.
    ///
    /// # Errors
    /// The caller's original storage, value-limit or cancellation stop.
    pub fn clone_scheduled_identity_within(
        &self,
        scheduled: &ScheduledIdentity,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ScheduledIdentity, super::ModelKeyError> {
        clone_scheduled_identity_in(
            scheduled,
            identity,
            &super::key_budget::KeyBounds::new(bounds, storage),
        )
    }

    /// The checked declarations this system reads.
    fn declarations(&self) -> &CheckedProbabilisticModel {
        self.input.probabilistic
    }

    /// The declaration identity text of every operation this system applies.
    /// A written transition names an operation by its `node` URI, and a reader
    /// resolves that URI back to one of these texts (FR-120).
    pub fn operation_identity_texts(&self) -> impl Iterator<Item = &str> {
        self.applications
            .values()
            .flatten()
            .map(|application| application.text.as_str())
    }

    /// The operation whose declaration identity text is `text`: its
    /// declaring type and name.
    pub(crate) fn operation_of_text(&self, text: &str) -> Option<(EffectiveId, &str)> {
        self.applications
            .values()
            .flatten()
            .find(|application| application.text == text)
            .map(|application| (application.declaring.clone(), application.name.as_str()))
    }

    /// The random parameters of the operation whose identity text is `text`,
    /// in ascending position.
    pub(crate) fn random_of_text(&self, text: &str) -> &[RandomSupport<'_>] {
        match self.operation_of_text(text) {
            Some((declaring, name)) => self.probabilistic.random_of(declaring, name),
            None => &[],
        }
    }

    /// The parameter positions drawn by the operation named by `text`, in
    /// declaration order. These are excluded from a plan's scheduled action
    /// identity (FSpec FR-809).
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    pub fn random_parameter_positions<'s>(
        &'s self,
        text: &str,
    ) -> impl Iterator<Item = usize> + 's {
        self.random_of_text(text)
            .iter()
            .map(|support| support.position)
    }

    /// The exact checked mass assigned to `value` at one random parameter.
    /// Plan search uses this alongside the native candidate cursor, which
    /// avoids materializing the legacy full expansion.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    pub fn random_value_probability(
        &self,
        text: &str,
        position: usize,
        value: &Value,
    ) -> Option<&Rational> {
        self.random_of_text(text)
            .iter()
            .find(|support| support.position == position)?
            .probability(value)
    }

    /// `value` in FR-181 typed canonical form under this system's
    /// declarations, as a transition identity spells its arguments. `None`
    /// when the value has no canonical form.
    pub fn typed_value(&self, value: &Value) -> Option<serde_json::Value> {
        canonical_json(&value_enc(value, self.typing()))
    }

    /// The scheduled identity of `transition` (ADR-024 PM-2, FSpec FR-405):
    /// its operation, receiver and non-random arguments. `None` for an
    /// operation this system does not apply, whose random parameters are
    /// unknown.
    #[implements("FSpec-FR-410-AC-6")]
    pub fn scheduled_transition(&self, transition: &ModelTransition) -> Option<ModelTransition> {
        self.operation_of_text(transition.operation())?;
        let random = self.random_of_text(transition.operation());
        let arguments: Vec<String> = transition
            .arguments()
            .iter()
            .enumerate()
            .filter(|(position, _)| random.iter().all(|support| support.position != *position))
            .map(|(_, argument)| argument.clone())
            .collect();
        let longest = std::iter::once(transition.operation().len())
            .chain(transition.receiver().map(str::len))
            .chain(arguments.iter().map(String::len))
            .max()?;
        // Each text is already canonical, so its re-encoding is its length.
        ModelTransition::new(
            transition.operation().to_owned(),
            transition.receiver().map(str::to_owned),
            arguments,
            filament_canonical::Limits::new(u64::try_from(longest).ok()?),
        )
        .ok()
    }

    /// Encode a complete native draw, retaining every nonrandom argument's
    /// original canonical document, including opaque clock selectors.
    ///
    /// This removes only declared random DATA argument positions from the
    /// Schedule. Native timed invocations append Clock selectors after that
    /// data prefix. The caller supplies the authenticated invocation; this
    /// representation operation does not prove source membership.
    ///
    /// # Errors
    /// Original metadata, identity, work, storage and cancellation refusals.
    #[implements("FR-196-AC-25", "FR-204-AC-45")]
    pub fn pending_drawn_transition_key_bytes_with_budget(
        &self,
        actual: &ModelTransition,
        random: &[Value],
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<u8>, super::ModelKeyError> {
        use super::key_budget::KeyPolicy;
        use super::ModelKeyError;
        let supports = {
            let scope = super::key_budget::KeyScope::new(identity, ctx);
            let result = (|| {
                let mut selected = None;
                for application in self.applications.values().flatten() {
                    scope.poll()?;
                    if scope
                        .compare(application.text.as_bytes(), actual.operation().as_bytes())?
                        .is_eq()
                    {
                        selected = Some(application);
                        break;
                    }
                }
                let application = selected.ok_or_else(|| {
                    scope.fail(ModelKeyError::Unsupported("original drawn operation"))
                })?;
                let mut supports = &[][..];
                for ((declaring, name), values) in &self.probabilistic.random {
                    scope.poll()?;
                    if Self::operation_declaration_order(
                        declaring,
                        name,
                        &application.declaring,
                        &application.name,
                        &scope,
                    )?
                    .is_eq()
                    {
                        supports = values.as_slice();
                        break;
                    }
                }
                if supports.len() != random.len() {
                    return Err(scope.fail(ModelKeyError::Unsupported(
                        "original drawn parameter vector",
                    )));
                }
                // These are DATA argument positions. Native timed invocation
                // documents append Clock selectors after the data prefix.
                for support in supports {
                    scope.poll()?;
                    if support.position >= application.declaration.parameters().len() {
                        return Err(scope.fail(ModelKeyError::Unsupported(
                            "original random data parameter position",
                        )));
                    }
                }
                Ok(supports)
            })();
            scope.finish_key(result)?
        };
        super::encode::bounded::pending_drawn_transition_bytes(
            actual,
            supports.iter().map(|support| support.position),
            random,
            self.typing(),
            identity,
            ctx,
        )
    }

    /// Every reward of the model, in canonical order.
    fn declared_rewards(&self) -> impl Iterator<Item = DeclaredReward<'_>> {
        self.probabilistic.rewards.iter().filter_map(|slot| {
            DeclaredReward::at(
                *slot,
                self.declarations(),
                self.input.source_probabilistic,
                self.input.read_rewards,
            )
        })
    }

    /// The declared result type of the subject's named source or package reward.
    #[implements("FR-940-AC-39")]
    pub fn reward_value_type(
        &self,
        subject: &filament_checked::model::probabilistic::ModelSubjectRef,
        name: &str,
    ) -> Option<&ValueType> {
        self.declared_rewards()
            .find(|reward| {
                reward.name() == name
                    && subject.owns_operation(reward.operation_model(), reward.operation_key())
            })?
            .value_type()
    }

    /// The reward `reward` evaluated on `arguments`.
    fn reward_value(
        &self,
        reward: DeclaredReward<'_>,
        arguments: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Value, ExpansionFailure> {
        self.reward_read(reward, arguments, ctx)
            .map_err(|failure| match failure {
                super::ProbabilityAdmissionFailure::NativeConstruction(stop) => stop,
                super::ProbabilityAdmissionFailure::Evaluation(stop) => {
                    ExpansionFailure::Stopped(stop)
                }
                super::ProbabilityAdmissionFailure::Admission(AdmissionFailure::Stopped(stop)) => {
                    stopped(stop)
                }
                super::ProbabilityAdmissionFailure::Admission(_) => stop(BROKEN),
            })
    }

    fn reward_read(
        &self,
        reward: DeclaredReward<'_>,
        arguments: Vec<Value>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Value, super::ProbabilityAdmissionFailure> {
        let evaluation = match reward {
            DeclaredReward::Source(reward) => {
                self.evaluator().evaluate_reward(reward, arguments, ctx)
            }
            DeclaredReward::Read {
                projected, index, ..
            } => projected
                .reward(index)
                .ok_or(InternalFault::new("FR-187", "reward-is-projected"))
                .and_then(|reward| reward.evaluate(projected.world(), arguments, ctx)),
        }
        .map_err(|_| super::fault("reward-evaluation"))?;
        let outcome = match evaluation.outcome {
            filament_eval::FamilyOutcome::Evaluated(Outcome::Completed(value)) => {
                return Ok(value);
            }
            outcome => outcome,
        };
        match verdict(outcome, evaluation.location.as_ref()) {
            ClauseEvaluationVerdict::Undecided(ClauseOutcome::Allocation { requested, .. }) => {
                Err(super::ProbabilityAdmissionFailure::NativeConstruction(
                    ExpansionFailure::allocation(requested),
                ))
            }
            ClauseEvaluationVerdict::Undecided(ClauseOutcome::KernelStopped(stop)) => {
                Err(super::ProbabilityAdmissionFailure::Evaluation(stop))
            }
            _ => Err(super::fault("reward-evaluation").into()),
        }
    }

    /// Every reward of the model for a transition of the operation `name`
    /// that `declaring` declares with `arguments`, in ascending name order:
    /// the operation's reward of that name, or 0 (FR-187).
    fn rewards_of(
        &self,
        declaring: EffectiveId,
        name: &str,
        arguments: &[(String, Value)],
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(Identifier, Value)>, ExpansionFailure> {
        let mut rewards = Vec::new();
        super::key_budget::reserve(key_policy, &mut rewards, self.probabilistic.names.len())?;
        for (reward_name, zero) in &self.probabilistic.names {
            let declared = self.declared_rewards().find(|reward| {
                reward.operation_declaring() == declaring
                    && reward.operation_name() == name
                    && reward.name() == reward_name.as_str()
            });
            let value = match declared {
                Some(reward) => {
                    let mut copies = Vec::new();
                    super::key_budget::reserve(key_policy, &mut copies, arguments.len())?;
                    for (_, value) in arguments {
                        copies.push(
                            value
                                .checked_copy(ctx.bounds(), ctx.builder())
                                .map_err(ExpansionFailure::from_stop)?,
                        );
                    }
                    self.reward_value(reward, copies, &mut *ctx)?
                }
                None => zero
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(ExpansionFailure::from_stop)?,
            };
            rewards.push((reward_name.clone(), value));
        }
        Ok(rewards)
    }

    /// The rewards among `rewards` that the operation whose identity text is
    /// `operation` declares, in their order, copied under the bounds and
    /// builder storage of `ctx`: a sampled step's rewards (FSpec FR-410
    /// "Sampled witness", FR-405).
    ///
    /// # Errors
    ///
    /// The kernel stop of a copy.
    #[implements("FSpec-FR-410-AC-15")]
    pub(crate) fn declared_rewards_of(
        &self,
        operation: &str,
        rewards: &[(Identifier, Value)],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<(Identifier, Value)>, Stop> {
        let mut declared = Vec::new();
        for (name, value) in rewards {
            ctx.bounds().poll()?;
            if self.declared_rewards().any(|reward| {
                reward.name() == name.as_str()
                    && self.operation_text(reward.operation_declaring(), reward.operation_name())
                        == Some(operation)
            }) {
                declared
                    .try_reserve(1)
                    .map_err(|_| allocation::<(Identifier, Value)>(declared.len() + 1))?;
                declared.push((
                    name.clone(),
                    value.checked_copy(ctx.bounds(), ctx.builder())?,
                ));
            }
        }
        Ok(declared)
    }

    /// Whether the model declares any reward.
    pub(crate) fn has_rewards(&self) -> bool {
        !self.probabilistic.names.is_empty()
    }

    /// Every reward of the model at 0, copied under the bounds and builder
    /// storage of `ctx`: the stutter step's rewards.
    ///
    /// # Errors
    ///
    /// The kernel stop of a copy.
    pub fn zero_rewards(&self, ctx: &EvalContext<'_>) -> Result<Vec<(Identifier, Value)>, Stop> {
        let names = &self.probabilistic.names;
        let mut zeros = Vec::new();
        zeros
            .try_reserve_exact(names.len())
            .map_err(|_| allocation::<(Identifier, Value)>(names.len()))?;
        for (name, zero) in names {
            zeros.push((
                name.clone(),
                zero.checked_copy(ctx.bounds(), ctx.builder())?,
            ));
        }
        Ok(zeros)
    }

    /// FR-187 admission: every reward evaluated on every argument vector of
    /// its operation's finite parameter domains, in canonical order (the
    /// first parameter most significant), refusing the first negative value
    /// with `invalid_probabilistic_model`/`negative-reward` naming the
    /// operation, the reward and the arguments. A random parameter ranges
    /// over its support; a parameter of a type with no finite domain here,
    /// or of an object type (a reward reads no state, so no object), leaves
    /// its reward unchecked. The vectors count against the expansion's
    /// candidate bound.
    pub(super) fn check_rewards(&self, ctx: &mut EvalContext<'_>) -> Result<(), AdmissionFailure> {
        self.check_rewards_stopping(ctx)
            .map_err(|failure| match failure {
                super::ProbabilityAdmissionFailure::NativeConstruction(stop) => match stop {
                    ExpansionFailure::Stopped(record) => AdmissionFailure::Stopped(record),
                    ExpansionFailure::Allocation { requested_bytes } => {
                        AdmissionFailure::Incomplete(Box::new(
                            fsl_semantics::model::observation::allocation_failed_record(
                                requested_bytes,
                            ),
                        ))
                    }
                    ExpansionFailure::Fault(_) => {
                        super::fault("ordinary-native-construction-fault")
                    }
                },
                super::ProbabilityAdmissionFailure::Admission(failure) => failure,
                super::ProbabilityAdmissionFailure::Evaluation(stop) => {
                    AdmissionFailure::Stopped(stop)
                }
            })
    }

    /// Check the rewards while retaining the kernel stop that interrupted an
    /// evaluation, for the probability constructor's engine settlement.
    pub(super) fn check_rewards_stopping(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), super::ProbabilityAdmissionFailure> {
        let construction = |error| {
            super::ProbabilityAdmissionFailure::NativeConstruction(
                super::clock_domain::construction_stop(error),
            )
        };
        let mut budget = 0u64;
        for reward in self.declared_rewards() {
            let mut domains = Vec::new();
            let mut finite = true;
            for (position, (_, value_type)) in reward.parameters().iter().enumerate() {
                let domain = match self.probabilistic.support(
                    reward.operation_declaring(),
                    reward.operation_name(),
                    position,
                ) {
                    Some(support) => Some(Domain::Listed(support.values(ctx).map_err(|stop| {
                        super::ProbabilityAdmissionFailure::NativeConstruction(
                            ExpansionFailure::from_stop(stop),
                        )
                    })?)),
                    // A reward reads no state, so a Clock reference (a place of an
                    // object) has no domain here and leaves its reward unchecked.
                    None if !super::domain::clock_reference_paths(value_type, self.types, ctx)
                        .map_err(construction)?
                        .is_empty() =>
                    {
                        None
                    }
                    None => Domain::of(value_type, &[], self.types, &self.record_orders, ctx)
                        .map_err(construction)?,
                };
                let Some(domain) = domain else {
                    finite = false;
                    break;
                };
                domains.try_reserve(1).map_err(|_| {
                    super::ProbabilityAdmissionFailure::NativeConstruction(
                        ExpansionFailure::allocation(domains.len() + 1),
                    )
                })?;
                domains.push(domain);
            }
            if !finite {
                continue;
            }
            let mut radices = Vec::new();
            radices.try_reserve_exact(domains.len()).map_err(|_| {
                super::ProbabilityAdmissionFailure::NativeConstruction(
                    ExpansionFailure::allocation(domains.len()),
                )
            })?;
            for domain in &domains {
                radices.push(domain.len(ctx).map_err(construction)?);
            }
            let mut vectors = Odometer::new(radices);
            while let Some(digits) = vectors.next_digits() {
                budget = budget.saturating_add(1);
                if budget > self.limits.max_candidates {
                    return Err(AdmissionFailure::Incomplete(Box::new(super::record(
                        Code::ResourceExhausted,
                        "insufficient-next-charge",
                        &[("limit", "max_candidates".to_owned())],
                    )))
                    .into());
                }
                let mut arguments = Vec::new();
                arguments.try_reserve_exact(domains.len()).map_err(|_| {
                    super::ProbabilityAdmissionFailure::NativeConstruction(
                        ExpansionFailure::allocation(domains.len()),
                    )
                })?;
                for (domain, digit) in domains.iter().zip(&digits) {
                    arguments.push(
                        domain
                            .nth(*digit, ctx)
                            .map_err(construction)?
                            .ok_or_else(|| super::fault("reward-domain"))?,
                    );
                }
                // A reward that does not complete on a vector refuses
                // admission: its sign there is unknown.
                let copies = copied_values(&arguments, None, ctx)
                    .map_err(super::ProbabilityAdmissionFailure::NativeConstruction)?;
                let value = self.reward_read(reward, copies, &mut *ctx)?;
                if is_negative(&value) {
                    let rendered = reward
                        .parameters()
                        .iter()
                        .zip(&arguments)
                        .map(|((name, _), value)| {
                            rendered_value(value, self.typing(), ctx)
                                .map(|text| format!("{name} = {text}"))
                        })
                        .collect::<Result<Vec<_>, _>>()
                        .map_err(|stop| match stop.stop_record() {
                            Some(_) => super::ProbabilityAdmissionFailure::NativeConstruction(stop),
                            None => super::fault("reward-argument-text").into(),
                        })?;
                    let (code, cause) = NEGATIVE_REWARD;
                    return Err(refused(
                        code,
                        cause,
                        &[
                            ("operation", reward.operation_key().node.clone()),
                            ("reward", reward.name().to_owned()),
                            ("arguments", rendered.join(", ")),
                        ],
                    )
                    .into());
                }
            }
        }
        Ok(())
    }

    /// FR-187: each scheduled identity whose effective precondition holds at
    /// `state` and that has a post-state for some drawn vector, in
    /// canonical transition order of the scheduled identities, with every
    /// draw of its random parameters' supports in canonical order. A draw
    /// with no post-state carries none, for the caller to report as
    /// [`NotMarkov`]; one with several carries them all, for a scheduler to
    /// choose among.
    ///
    /// A random parameter is read by no precondition (FR-185), so a
    /// scheduled identity's precondition holds for every draw or for none.
    ///
    /// `Ok(Err(UndecidedSuccessor))` when a precondition or a postcondition
    /// candidate of the state's expansion does not decide: the expansion
    /// runs before any draw is judged, so this comes before [`NotMarkov`].
    ///
    /// # Errors
    ///
    /// The [`ExpansionFailure`] FR-120's expansion stops with;
    /// The stop of a reward evaluation or of the expansion, with a
    /// cancellation keeping the cause the context observed.
    #[implements("FR-187-AC-1", "FR-187-AC-2")]
    pub fn actions(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Action>, UndecidedSuccessor>, ExpansionFailure> {
        self.actions_impl(state, None, ctx)
    }

    /// Actions with cumulative admission for internal raw model-state keys.
    ///
    /// # Errors
    /// Identity admission and ordinary expansion stops remain distinct.
    pub fn actions_with_budget(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Action>, UndecidedSuccessor>, super::ModelKeyExpansionError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        scope.finish(self.actions_impl(state, Some(&scope), ctx))
    }

    /// The same complete action construction with its original model findings
    /// retained. Source qualification can distinguish a semantic premise miss
    /// from the exact accounting refusal that the legacy undecided result
    /// deliberately does not carry. No finding is copied or reconstructed.
    /// `None` means the findings left the action relation undecided; `Some`
    /// contains the complete kernel from that same expansion.
    ///
    /// # Errors
    /// Original identity admission, cancellation or expansion stops.
    #[implements("FR-204-AC-44", "FR-204-AC-45")]
    pub fn actions_with_budget_and_findings(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(Option<Vec<Action>>, Vec<super::ModelFinding>), super::ModelKeyExpansionError>
    {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        let result = super::walk::expand_enabled_with_context(
            self,
            state,
            None,
            None,
            None,
            Some(&scope),
            &mut *ctx,
        )
        .and_then(|expansion| {
            self.actions_and_findings_from_expansion(state, Some(&scope), expansion, ctx)
        });
        scope.finish(result)
    }

    fn actions_impl(
        &self,
        state: &ModelSimState,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Action>, UndecidedSuccessor>, ExpansionFailure> {
        Ok(self
            .enabled_actions_impl(state, key_policy, SuccessorOrdering::Canonical, ctx)?
            .map(|mut actions| {
                actions
                    .retain(|action| action.draws.iter().any(|draw| !draw.successors.is_empty()));
                actions
            }))
    }

    #[implements("FR-187-AC-1", "FR-187-AC-2", "FR-204-AC-43")]
    pub(super) fn actions_with_timed_context<'s>(
        &'s self,
        state: &'s ModelSimState,
        post_presence: super::walk::PostPresence<'s>,
        clock_selectors: &'s super::domain::ClockSelectorMaxima,
        key_policy: Option<&'s dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Action>, UndecidedSuccessor>, ExpansionFailure> {
        let expansion = super::walk::expand_enabled_with_context(
            self,
            state,
            Some(post_presence),
            Some(clock_selectors),
            None,
            key_policy,
            &mut *ctx,
        )?;
        Ok(self
            .actions_from_expansion(
                state,
                key_policy,
                SuccessorOrdering::Canonical,
                expansion,
                ctx,
            )?
            .map(|mut actions| {
                actions
                    .retain(|action| action.draws.iter().any(|draw| !draw.successors.is_empty()));
                actions
            }))
    }

    #[implements("FR-204-AC-44", "FR-204-AC-45")]
    pub(super) fn actions_with_timed_context_and_findings<'s>(
        &'s self,
        state: &'s ModelSimState,
        post_presence: super::walk::PostPresence<'s>,
        clock_selectors: &'s super::domain::ClockSelectorMaxima,
        key_policy: Option<&'s dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(Option<Vec<Action>>, Vec<super::ModelFinding>), ExpansionFailure> {
        let expansion = super::walk::expand_enabled_with_context(
            self,
            state,
            Some(post_presence),
            Some(clock_selectors),
            None,
            key_policy,
            &mut *ctx,
        )?;
        self.actions_and_findings_from_expansion(state, key_policy, expansion, ctx)
    }

    #[implements("FR-204-AC-44", "FR-204-AC-45")]
    fn actions_and_findings_from_expansion(
        &self,
        state: &ModelSimState,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        (mut expansion, enabled): (super::ModelExpansion, Vec<super::frames::EnabledVector>),
        ctx: &mut EvalContext<'_>,
    ) -> Result<(Option<Vec<Action>>, Vec<super::ModelFinding>), ExpansionFailure> {
        let findings = std::mem::take(&mut expansion.findings);
        // Do not perform even the undecided result's state-key conversion
        // after a recorded refusal: its new charge could hide the original
        // scalar stop. None means that no complete kernel was produced.
        if super::guard_stop(&findings).is_some() {
            return Ok((None, findings));
        }
        let actions = self
            .actions_from_expansion_findings(
                state,
                key_policy,
                SuccessorOrdering::Canonical,
                (expansion, enabled),
                &findings,
                ctx,
            )?
            .ok()
            .map(|mut actions| {
                actions
                    .retain(|action| action.draws.iter().any(|draw| !draw.successors.is_empty()));
                actions
            });
        Ok((actions, findings))
    }

    /// [`Self::actions`] with every enabled scheduled identity, those with no
    /// post-state for any draw included: a state with none is terminal
    /// (FR-124), and a drawn vector with no post-state is [`NotMarkov`].
    pub(crate) fn enabled_actions(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Action>, UndecidedSuccessor>, ExpansionFailure> {
        self.enabled_actions_impl(state, None, SuccessorOrdering::Canonical, ctx)
    }

    #[implements("FR-187-AC-3", "FR-187-AC-7", "FR-187-AC-8", "FSpec-FR-406-AC-2")]
    fn enabled_actions_impl(
        &self,
        state: &ModelSimState,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        successor_ordering: SuccessorOrdering,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Action>, UndecidedSuccessor>, ExpansionFailure> {
        // The ordinary model entry has no authenticated timed frame context.
        // TimedSystem supplies that context through actions_with_timed_context.
        let (expansion, enabled) = match key_policy {
            Some(policy) => {
                super::walk::expand_enabled_with_key_policy(self, state, policy, &mut *ctx)?
            }
            None => expand_enabled(self, state, None, &mut *ctx)?,
        };
        self.actions_from_expansion(
            state,
            key_policy,
            successor_ordering,
            (expansion, enabled),
            ctx,
        )
    }

    #[implements("FR-187-AC-3", "FR-187-AC-7", "FR-187-AC-8")]
    fn actions_from_expansion(
        &self,
        state: &ModelSimState,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        successor_ordering: SuccessorOrdering,
        (mut expansion, enabled): (super::ModelExpansion, Vec<super::frames::EnabledVector>),
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Action>, UndecidedSuccessor>, ExpansionFailure> {
        let findings = std::mem::take(&mut expansion.findings);
        self.actions_from_expansion_findings(
            state,
            key_policy,
            successor_ordering,
            (expansion, enabled),
            &findings,
            ctx,
        )
    }

    #[implements("FR-187-AC-3", "FR-187-AC-7", "FR-187-AC-8", "FR-204-AC-45")]
    fn actions_from_expansion_findings(
        &self,
        state: &ModelSimState,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        successor_ordering: SuccessorOrdering,
        (expansion, enabled): (super::ModelExpansion, Vec<super::frames::EnabledVector>),
        findings: &[super::ModelFinding],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<Action>, UndecidedSuccessor>, ExpansionFailure> {
        ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        if let Some(classified) = super::guard_stop(findings) {
            // A model expansion records no protocol finding.
            let undefined = match classified {
                super::GuardStop::Undefined(super::GuardSite::Contract(contract)) => Some(contract),
                super::GuardStop::Undefined(super::GuardSite::Protocol { .. }) => {
                    return Err(stop(BROKEN));
                }
                super::GuardStop::Refused => None,
            };
            let key = match key_policy {
                Some(policy) => policy.key(self, state.state())?,
                None => self
                    .canonical_state_key(state, ctx)
                    .map_err(super::state_key_stop)?,
            };
            return Ok(Err(UndecidedSuccessor {
                state: key,
                undefined,
            }));
        }
        // The builder budget is shared, so its handle outlives the context borrow.
        let builder = ctx.builder().clone();
        let numbers = Numbers::under(ctx.bounds(), &builder);
        let mut successors: Vec<Option<(ModelTransition, ModelSimState)>> =
            expansion.successors.into_iter().map(Some).collect();
        let mut groups: Vec<(Vec<u8>, Action)> = Vec::new();
        for vector in enabled {
            let supports = self
                .probabilistic
                .random_of(vector.declaring.clone(), &vector.name);
            let mut probability = numbers.one().map_err(ExpansionFailure::from_stop)?;
            for support in supports {
                let (_, value) = vector
                    .args
                    .get(support.position)
                    .ok_or_else(|| stop(BROKEN))?;
                probability = numbers
                    .mul(
                        &probability,
                        support.probability(value).ok_or_else(|| stop(BROKEN))?,
                    )
                    .map_err(ExpansionFailure::from_stop)?;
            }
            let rewards = self.rewards_of(
                vector.declaring.clone(),
                &vector.name,
                &vector.args,
                key_policy,
                &mut *ctx,
            )?;
            // The drawn values and the scheduled arguments move out of the
            // vector, each in ascending position.
            let mut random = Vec::new();
            super::key_budget::reserve(key_policy, &mut random, supports.len())?;
            let mut arguments = Vec::new();
            super::key_budget::reserve(
                key_policy,
                &mut arguments,
                vector.args.len().saturating_sub(supports.len()),
            )?;
            for (position, (_, value)) in vector.args.into_iter().enumerate() {
                if supports.iter().any(|support| support.position == position) {
                    random.push(value);
                } else {
                    arguments.push(value);
                }
            }
            let order = identity_bytes(
                &vector.operation,
                &vector.receiver,
                &arguments,
                self.typing(),
            )?;
            let mut reached = Vec::new();
            super::key_budget::reserve(key_policy, &mut reached, vector.successors.len())?;
            for index in vector.successors.clone() {
                let successor = successors
                    .get_mut(index)
                    .and_then(Option::take)
                    .ok_or_else(|| stop(BROKEN))?;
                let key = (successor_ordering == SuccessorOrdering::Canonical)
                    .then(|| match key_policy {
                        Some(policy) => policy.key(self, successor.1.state()),
                        None => self
                            .canonical_state_key(&successor.1, ctx)
                            .map_err(super::state_key_stop),
                    })
                    .transpose()?;
                reached.push((key, successor));
            }
            if successor_ordering == SuccessorOrdering::Canonical {
                match key_policy {
                    Some(policy) => {
                        super::key_budget::sort(policy, &mut reached, |left, right| {
                            let (Some(left), Some(right)) = (&left.0, &right.0) else {
                                return Err(stop(BROKEN));
                            };
                            policy.compare(left.as_bytes(), right.as_bytes())
                        })?
                    }
                    None => reached.sort_by(|left, right| left.0.cmp(&right.0)),
                }
            };
            let draw = Draw {
                transition: vector.transition,
                random,
                probability,
                successors: reached
                    .into_iter()
                    .map(|(_, successor)| successor)
                    .collect(),
                rewards,
            };
            match groups.iter_mut().find(|(key, _)| *key == order) {
                Some((_, action)) => action.draws.push(draw),
                None => groups.push((
                    order,
                    Action {
                        identity: ScheduledIdentity {
                            operation: vector.operation,
                            receiver: vector.receiver,
                            arguments,
                        },
                        draws: vec![draw],
                    },
                )),
            }
        }
        groups.sort_by(|left, right| left.0.cmp(&right.0));
        let mut actions = Vec::new();
        super::key_budget::reserve(key_policy, &mut actions, groups.len())?;
        for (_, mut action) in groups {
            // A vector's key is its values' keys, the first most significant.
            let mut keyed = Vec::new();
            super::key_budget::reserve(key_policy, &mut keyed, action.draws.len())?;
            for draw in action.draws {
                let mut keys = Vec::new();
                super::key_budget::reserve(key_policy, &mut keys, draw.random.len())?;
                for value in &draw.random {
                    keys.push(order_key(value, self.typing(), ctx)?);
                }
                keyed.push((keys, draw));
            }
            sort_keyed(&mut keyed, |left, right| {
                compare_keys(left, right, &numbers)
            })?;
            action.draws = keyed.into_iter().map(|(_, draw)| draw).collect();
            actions.push(action);
        }
        Ok(Ok(actions))
    }

    /// FR-187: every transition of `state` with its exact step probability
    /// under `workload` (ADR-024 PM-2, PM-3): operation `o` with probability
    /// `w(o) / Σ w(O(s))` over the enabled operations, each of its enabled
    /// scheduled identities `1 / |E_o(s)|`, and each draw its probability.
    /// The probabilities sum to exactly 1, in canonical transition order. At
    /// a terminal state (no enabled scheduled identity) the only step is the
    /// stutter step, with probability 1 and every reward 0.
    ///
    /// Distinct draws and distinct scheduled identities have distinct
    /// transition identities, so no two steps share a transition and a
    /// post-state.
    ///
    /// # Errors
    ///
    /// `Ok(Err(Unsteppable::UndecidedSuccessor))` as [`Self::actions`];
    /// otherwise `Ok(Err(Unsteppable::NotMarkov))` for the first enabled
    /// scheduled identity and drawn vector, in canonical order, with no
    /// post-state or several. As
    /// [`Self::actions`]; `runtime_invariant`/`established-invariant-broken`
    /// when `workload` gives no weight to an enabled operation, which a
    /// workload of another model's subject does.
    #[implements("FR-187-AC-1", "FR-187-AC-2", "FR-187-AC-3", "FSpec-FR-406-AC-2")]
    pub fn weighted_steps(
        &self,
        state: &ModelSimState,
        workload: &Workload,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<WeightedStep>, Unsteppable>, ExpansionFailure> {
        self.weighted_steps_impl(state, workload, None, ctx)
    }

    /// Weighted steps with cumulative admission for internal raw state keys.
    ///
    /// # Errors
    /// Identity admission and ordinary expansion stops remain distinct.
    pub fn weighted_steps_with_budget(
        &self,
        state: &ModelSimState,
        workload: &Workload,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<WeightedStep>, Unsteppable>, super::ModelKeyExpansionError> {
        let scope = super::key_budget::KeyScope::new(identity, ctx);
        scope.finish(self.weighted_steps_impl(state, workload, Some(&scope), ctx))
    }

    #[implements("FR-187-AC-3", "FSpec-FR-406-AC-2")]
    fn weighted_steps_impl(
        &self,
        state: &ModelSimState,
        workload: &Workload,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Vec<WeightedStep>, Unsteppable>, ExpansionFailure> {
        // A Markov refusal needs only its first two canonical post-state keys;
        // sorting every successor first can consume the caller's key budget.
        let mut actions = match self.enabled_actions_impl(
            state,
            key_policy,
            SuccessorOrdering::Unordered,
            &mut *ctx,
        )? {
            Ok(actions) => actions,
            Err(undecided) => return Ok(Err(Unsteppable::UndecidedSuccessor(undecided))),
        };
        // The builder budget is shared, so its handle outlives the context borrow.
        let builder = ctx.builder().clone();
        let numbers = Numbers::under(ctx.bounds(), &builder);
        if actions.is_empty() {
            return Ok(Ok(vec![WeightedStep {
                transition: TransitionId::Stutter,
                identity: None,
                random: Vec::new(),
                post: state.clone(),
                probability: numbers.one().map_err(ExpansionFailure::from_stop)?,
                rewards: self
                    .zero_rewards(ctx)
                    .map_err(ExpansionFailure::from_stop)?,
            }]));
        }
        let key = match key_policy {
            Some(policy) => policy.key(self, state.state())?,
            None => self
                .canonical_state_key(state, ctx)
                .map_err(super::state_key_stop)?,
        };
        let unmarkov = actions.iter().enumerate().find_map(|(at, action)| {
            let drawn = action
                .draws
                .iter()
                .position(|draw| draw.successors.len() != 1)?;
            Some((at, drawn))
        });
        if let Some((at, drawn)) = unmarkov {
            let action = &actions[at];
            let draw = &action.draws[drawn];
            let post_state_examples = match key_policy {
                Some(policy) if draw.successors.len() > 2 => {
                    self.not_markov_record_keys(state, &action.identity, draw, policy)?
                }
                _ => None,
            };
            let post_state_examples = match post_state_examples {
                Some(keys) => keys,
                None => self.not_markov_post_keys_impl(draw, key_policy, ctx)?,
            };
            let post_states = u64::try_from(draw.successors.len())
                .expect("supported targets have at most 64-bit usize");
            let mut action = actions.swap_remove(at);
            let draw = action.draws.swap_remove(drawn);
            let cause = NotMarkov {
                state: key,
                transition: action.identity,
                drawn_transition: draw.transition,
                random: draw.random,
                post_states,
                post_state_examples,
            };
            if let Some(policy) = key_policy {
                policy.poll()?;
                policy.admit(size_of::<NotMarkov>())?;
            }
            return Ok(Err(Unsteppable::NotMarkov(Box::new(cause))));
        }
        let mut operations: BTreeMap<String, (Rational, u64)> = BTreeMap::new();
        for action in &actions {
            let operation = &action.identity.operation;
            let entry = match operations.get_mut(operation) {
                Some(entry) => entry,
                None => {
                    let weight = self.weight_of(workload, operation, ctx)?;
                    operations.entry(operation.clone()).or_insert((weight, 0))
                }
            };
            entry.1 += 1;
        }
        let drawn = draw_weights(operations.values().map(|(weight, _)| weight), ctx)
            .map_err(ExpansionFailure::from_stop)?;
        let drawn: BTreeMap<&str, Rational> = operations
            .keys()
            .map(String::as_str)
            .zip(drawn)
            .filter_map(|(operation, weight)| Some((operation, weight?)))
            .collect();
        let mut total = numbers.zero().map_err(ExpansionFailure::from_stop)?;
        for weight in drawn.values() {
            total = numbers
                .add(&total, weight)
                .map_err(ExpansionFailure::from_stop)?;
        }
        let mut steps: Vec<(Vec<u8>, WeightedStep)> = Vec::new();
        for action in actions {
            let (_, identities) = operations
                .get(action.identity.operation.as_str())
                .ok_or_else(|| stop(BROKEN))?;
            let Some(effective_weight) = drawn.get(action.identity.operation.as_str()) else {
                continue;
            };
            let count = numbers
                .count(*identities)
                .map_err(ExpansionFailure::from_stop)?;
            let share = match numbers
                .div(effective_weight, &total)
                .map_err(ExpansionFailure::from_stop)?
            {
                Some(share) => numbers
                    .div(&share, &count)
                    .map_err(ExpansionFailure::from_stop)?,
                None => None,
            }
            .ok_or_else(|| stop(BROKEN))?;
            let mut identity = Some(action.identity);
            let mut draws = action.draws.into_iter().peekable();
            while let Some(draw) = draws.next() {
                let [(transition, post)] =
                    <[_; 1]>::try_from(draw.successors).map_err(|_| stop(BROKEN))?;
                let bytes = self.transition_key(&transition).map_err(|_| stop(BROKEN))?;
                // The last draw of the action takes its identity; the others
                // take bounded copies.
                let scheduled = match (draws.peek(), identity.as_ref()) {
                    (Some(_), Some(scheduled)) => copied_identity(scheduled, key_policy, ctx)?,
                    _ => identity.take().ok_or_else(|| stop(BROKEN))?,
                };
                steps.push((
                    bytes,
                    WeightedStep {
                        transition: TransitionId::Operation(transition),
                        identity: Some(scheduled),
                        random: draw.random,
                        post,
                        probability: numbers
                            .mul(&share, &draw.probability)
                            .map_err(ExpansionFailure::from_stop)?,
                        rewards: draw.rewards,
                    },
                ));
            }
        }
        steps.sort_by(|left, right| left.0.cmp(&right.0));
        Ok(Ok(steps.into_iter().map(|(_, step)| step).collect()))
    }

    /// Capture the first two post-state keys in canonical order with a linear
    /// scan, without ordering every successor.
    pub(crate) fn not_markov_post_keys(
        &self,
        draw: &Draw,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<StateKey>, ExpansionFailure> {
        self.not_markov_post_keys_impl(draw, None, ctx)
    }

    #[implements("FR-187-AC-3", "FSpec-FR-406-AC-2")]
    fn not_markov_post_keys_impl(
        &self,
        draw: &Draw,
        key_policy: Option<&dyn super::key_budget::KeyPolicy>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<StateKey>, ExpansionFailure> {
        let mut keys = Vec::new();
        super::key_budget::reserve(key_policy, &mut keys, draw.successors.len().min(2))?;
        let mut examples = [None, None];
        for (_, post) in &draw.successors {
            ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let key = match key_policy {
                Some(policy) => policy.key(self, post.state())?,
                None => self
                    .canonical_state_key(post, ctx)
                    .map_err(super::state_key_stop)?,
            };
            refusal_keys::keep_first_two_in_order(
                &mut examples,
                key,
                |left, right| match key_policy {
                    Some(policy) => policy.compare(left.as_bytes(), right.as_bytes()),
                    None => Ok(left.cmp(right)),
                },
            )?;
        }
        keys.extend(examples.into_iter().flatten());
        Ok(keys)
    }

    /// `workload`'s weight for the operation whose identity text is
    /// `operation`.
    pub(crate) fn weight_of(
        &self,
        workload: &Workload,
        operation: &str,
        ctx: &EvalContext<'_>,
    ) -> Result<Rational, ExpansionFailure> {
        let (_, weight) = workload
            .operations()
            .iter()
            .find(|(weighted, _)| {
                self.operation_text(weighted.declaring().clone(), weighted.name())
                    == Some(operation)
            })
            .ok_or_else(|| stop(BROKEN))?;
        weight
            .checked_copy(ctx.bounds(), ctx.builder())
            .map_err(ExpansionFailure::from_stop)
    }
}

/// The catalog code and cause of a negative reward (FR-187): a model whose
/// reward is negative is an invalid probabilistic model.
pub(crate) const NEGATIVE_REWARD: (Code, &str) =
    (Code::InvalidProbabilisticModel, "negative-reward");

#[cfg(test)]
mod tests;

/// FR-187 (FSpec FR-406): the weight each of the tied operations `weights`
/// takes in a draw among them, in the same order. An operation of weight 0
/// takes none (`None`) while another has a positive weight; when every weight
/// is 0 each takes 1, so they are drawn uniformly. Both the model's
/// `weighted_steps` and the digital product's tie ordering draw by this rule.
/// Each weight taken is a copy made under the bounds and builder storage of
/// `ctx`.
///
/// # Errors
///
/// The kernel stop of a copy.
pub fn draw_weights<'w>(
    weights: impl IntoIterator<Item = &'w Rational> + Clone,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Option<Rational>>, Stop> {
    let numbers = Numbers::of(ctx);
    let any_positive = weights.clone().into_iter().any(|weight| !weight.is_zero());
    weights
        .into_iter()
        .map(|weight| {
            if !any_positive {
                numbers.one().map(Some)
            } else if weight.is_zero() {
                Ok(None)
            } else {
                numbers.copy(weight).map(Some)
            }
        })
        .collect()
}

/// Copy `scheduled` under `route`'s bounds and builder storage.
fn clone_scheduled_identity_in<'a>(
    scheduled: &ScheduledIdentity,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    route: &impl super::key_budget::KeyRoute<'a>,
) -> Result<ScheduledIdentity, super::ModelKeyError> {
    use super::key_budget::KeyPolicy;
    let scope = super::key_budget::KeyScope::new(identity, route);
    let result = (|| {
        scope.poll()?;
        scope.admit(scheduled.operation.len())?;
        let mut arguments = Vec::new();
        super::key_budget::reserve(Some(&scope), &mut arguments, scheduled.arguments.len())?;
        for value in &scheduled.arguments {
            arguments.push(scope.copy_value(value)?);
        }
        Ok(ScheduledIdentity {
            operation: scheduled.operation.clone(),
            receiver: scheduled.receiver.clone(),
            arguments,
        })
    })();
    scope.finish_key(result)
}
