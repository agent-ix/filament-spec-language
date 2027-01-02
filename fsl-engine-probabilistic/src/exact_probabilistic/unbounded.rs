// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact algorithms for the unbounded probabilistic forms (FR-198, FR-199).

use super::item::{is_negative, ItemExec};
use super::rows::{Evaluation, RowsError};
use super::{ProbEdge, ProbProduct, ProbStateId, ProductAction, ProductKind};
use crate::exact_probabilistic::Q;
use filament_exact::{Integer, Rational, Value};
use fsl_replay_base::limits::model_check_limits::ExactProbLimits;
use ix_trace_rs::implements;

mod general;
pub use general::decide_general_delay_long_run_mdp;
mod fraction_helpers;
#[cfg(test)]
mod weighted_pair_tests;
use fraction_helpers::enumerate_fraction_policies;
mod proper_terminal;
#[cfg(test)]
mod restricted_scc_tests;
pub use proper_terminal::solve as decide_proper_terminal;

type PolicySolution = (Vec<Q>, Vec<Option<usize>>, u64);
type RewardPolicySolution = (Vec<ExtRational>, Vec<Option<usize>>, u64);
type IntervalStep = (Vec<Q>, Vec<Q>, Vec<Option<usize>>);
pub(super) type MecOptimization = (Q, Vec<Option<usize>>, Vec<Q>, u64);
type FractionBiasSolution = (Vec<Option<usize>>, Vec<Q>, u64);

#[derive(Clone, Copy)]
enum FractionWeight<'a> {
    Positions,
    Reward(&'a str),
    Elapsed,
}

/// The weighting and extremum of one recurrent fraction optimization.
pub(super) struct FractionObjective<'a> {
    weight: FractionWeight<'a>,
    objective: UnboundedObjective,
}

struct RewardObjective<'a> {
    reward: &'a str,
    objective: UnboundedObjective,
}

impl<'a> FractionObjective<'a> {
    pub(super) fn reward(weight: Option<&'a str>, objective: UnboundedObjective) -> Self {
        Self {
            weight: FractionWeight::of_reward(weight),
            objective,
        }
    }
}

impl FractionWeight<'_> {
    fn of_reward(reward: Option<&str>) -> FractionWeight<'_> {
        match reward {
            Some(name) => FractionWeight::Reward(name),
            None => FractionWeight::Positions,
        }
    }

    fn at(self, edge: &ProbEdge, item: &ItemExec<'_>) -> Result<Q, UnboundedError> {
        match self {
            Self::Positions => Ok(item.one()?),
            Self::Reward(name) => reward_value(edge, name, item),
            Self::Elapsed if !is_negative(&edge.elapsed) => Ok(edge.elapsed.clone()),
            Self::Elapsed => Err(UnboundedError::InvalidState),
        }
    }
}

/// What an exact linear solve must fit: the working-storage byte ceiling
/// (`certificate_check.max_working_bytes`) and the bit length of every entry
/// it forms.
#[derive(Clone, Copy)]
pub(super) struct Dense {
    pub(super) max_bytes: u64,
    pub(super) max_rational_bits: u64,
}

impl Dense {
    pub(super) fn new(limits: &ExactProbLimits) -> Self {
        Self {
            max_bytes: limits.document.storage_bytes,
            max_rational_bits: limits.max_rational_bits,
        }
    }

    /// No ceiling: a caller whose limits carry none.
    pub(super) const fn unlimited() -> Self {
        Self {
            max_bytes: u64::MAX,
            max_rational_bits: u64::MAX,
        }
    }
}

/// The bounds one policy iteration runs under.
#[derive(Clone, Copy)]
pub(super) struct PolicyBudget {
    pub max_iterations: u64,
    pub max_rational_bits: u64,
    pub dense: Dense,
}

impl PolicyBudget {
    pub(super) fn new(limits: &ExactProbLimits) -> Self {
        Self {
            max_iterations: limits.max_policy_iterations,
            max_rational_bits: limits.max_rational_bits,
            dense: Dense::new(limits),
        }
    }
}

/// A finite exact value or positive infinity (FR-198).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExtRational {
    /// An exact rational value.
    Finite(Q),
    /// An unbounded expected reward.
    PlusInfinity,
}

/// The minimum or maximum scheduler objective.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnboundedObjective {
    /// Minimize over schedulers.
    Min,
    /// Maximize over schedulers.
    Max,
}

/// Exact reachability values and the selected action at each state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnboundedResult {
    /// One exact value per product state.
    pub values: Vec<ExtRational>,
    /// The action-group index selected at each state, when it has choices,
    /// then the row choice selected at each row of each `FreeDelays` state
    /// (FR-204; [`super::free_delays_choice`]).
    pub policy: Vec<Option<usize>>,
    /// Exact policy improvements performed.
    pub policy_iterations: u64,
}

/// Reachability output from interval iteration and exact policy iteration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnboundedOutcome {
    /// Exact policy values, or one exact workload solve.
    Exact(UnboundedResult),
    /// Sound outward-rounded bounds after interval iteration.
    Bounds {
        /// Lower endpoint for each product state.
        lower: Vec<super::Dyadic>,
        /// Upper endpoint for each product state.
        upper: Vec<super::Dyadic>,
        /// Dyadic precision used.
        precision_bits: u32,
        /// Bellman sweeps performed.
        sweeps: u64,
        /// Selected action-group index per state, then per `FreeDelays`
        /// row as in [`UnboundedResult::policy`].
        policy: Vec<Option<usize>>,
    },
    /// Some initial state's interval straddled the threshold at maximum precision.
    PrecisionBudget {
        /// Lower endpoint for each product state.
        lower: Vec<super::Dyadic>,
        /// Upper endpoint for each product state.
        upper: Vec<super::Dyadic>,
    },
    /// Exact policy iteration stopped at a configured limit.
    Stopped(fsl_replay_base::limits::model_check_limits::ExactProbLimit),
}

/// Exact long-run result, with one value and gain–bias pair per recurrent
/// component (FR-199, FR-201 candidate data).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LongRunResult {
    /// Recurrent components in canonical state order.
    pub components: Vec<ComponentValue>,
    /// Exact value for each product state, including its eventual component.
    pub values: Vec<ExtRational>,
    /// Selected action per state for MDP products; absent for workloads. It is
    /// a deterministic stationary scheduler that attains `values`: a component
    /// state whose optimum leaves its component takes the exit, and the rest of
    /// the component heads for it.
    pub policy: Option<Vec<Option<usize>>>,
    /// Component proof actions over every scheduler; absent for workloads.
    /// A mixed weighted MEC uses a positive-denominator attaining policy for
    /// its primary pair. The separate `policy` attains the combined values.
    pub component_policy: Option<Vec<Option<usize>>>,
    /// Gain–bias equations per recurrent component, with the positive ratio
    /// in a mixed weighted MEC. Its combined result is in `components`.
    pub gain_bias: Vec<GainBias>,
    /// One scalar unweighted pair and attaining subcomponent per mixed MEC.
    pub zero_weight: Vec<ZeroWeightResult>,
}

/// Candidate numerical zero-subcomponent evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ZeroWeightResult {
    /// The complete parent maximal end component.
    pub component: Vec<ProbStateId>,
    /// Its extremal zero-subcomponent ratio and the union of their biases.
    pub gain_bias: GainBias,
    /// Original graph action indices on exactly one attaining subcomponent.
    pub policy: Vec<(ProbStateId, usize)>,
}

/// Exact long-run value for one bottom component or maximal end component.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComponentValue {
    /// Product states in the component, in discovery order.
    pub states: Vec<ProbStateId>,
    /// The component's long-run fraction.
    pub rho: Q,
}

/// Gain and state bias for a long-run component.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GainBias {
    /// Mean reward or fraction of the component.
    pub gain: Q,
    /// Bias values in the same order as the component's states.
    pub bias: Vec<(ProbStateId, Q)>,
}

/// Why an unbounded product could not be solved.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum UnboundedError {
    /// A state or edge refers outside the product.
    #[error("the probabilistic product contains an invalid state reference")]
    InvalidState,
    /// A nonterminal product state has no available action.
    #[error("an undecided probabilistic product state has no action")]
    MissingAction,
    /// An action has invalid probability mass.
    #[error("a probabilistic product choice has invalid probability mass")]
    InvalidProbability,
    /// A linear system was singular after qualitative states were removed.
    #[error("the exact policy equations are singular")]
    Singular,
    /// The policy improvement budget was reached.
    #[error("maximum exact policy iterations reached")]
    MaxPolicyIterations,
    /// The item stopped at a count, a value or storage bound, its deadline or a
    /// cancellation. A stop is never a verdict.
    #[error(transparent)]
    Stopped(super::item::Stopped),
    /// An exact rational exceeded the configured bit budget.
    #[error("maximum exact rational bit length reached")]
    MaxRationalBits,
    /// The reward is absent or not an exact numeric value on an edge.
    #[error("the requested reward is missing or nonnumeric")]
    MissingReward,
    /// A long-run component has no positive total weight.
    #[error("a long-run component has zero total weight")]
    ZeroWeightComponent,
    /// An exact linear system would exceed the working-storage ceiling
    /// (`certificate_check.max_working_bytes`).
    #[error("the exact linear system exceeds the working-storage limit")]
    MaxWorkingBytes,
}

/// Solve unbounded reachability for one target set by exact policy iteration.
///
/// The caller supplies a state-label vector and the extremum. Qualitative
/// target and target-avoiding states are fixed before the linear equations are
/// solved, so singular recurrent classes do not enter policy evaluation.
#[implements("FR-198-AC-1", "FR-198-AC-3", "FR-198-AC-5")]
pub fn decide_reachability(
    product: &ProbProduct,
    target: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedResult, UnboundedError> {
    decide_reachability_with_blocked(product, target, None, objective, limits, item)
}

/// Decide `A until B`, fixing states where neither predicate holds to zero.
#[implements("FR-201-AC-15")]
pub fn decide_until(
    product: &ProbProduct,
    from: &[bool],
    target: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedResult, UnboundedError> {
    if from.len() != target.len() {
        return Err(UnboundedError::InvalidState);
    }
    let blocked = from
        .iter()
        .zip(target)
        .map(|(from, target)| !from && !target)
        .collect::<Vec<_>>();
    decide_reachability_with_blocked(product, target, Some(&blocked), objective, limits, item)
}

/// Decide `always P` as the complement of eventual `not P`, exchanging the
/// minimum and maximum objective.
#[implements("FR-201-AC-16")]
pub fn decide_always(
    product: &ProbProduct,
    predicate: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedResult, UnboundedError> {
    if predicate.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let complement = predicate.iter().map(|value| !value).collect::<Vec<_>>();
    let complement_objective = match objective {
        UnboundedObjective::Min => UnboundedObjective::Max,
        UnboundedObjective::Max => UnboundedObjective::Min,
    };
    let mut result = decide_reachability(product, &complement, complement_objective, limits, item)?;
    let one = item.one()?;
    for value in &mut result.values {
        *value = match value {
            ExtRational::Finite(value) => ExtRational::Finite(item.sub(&one, value)?),
            ExtRational::PlusInfinity => return Err(UnboundedError::InvalidState),
        };
    }
    Ok(result)
}

/// An evaluation with its target and blocked labels extended to it.
type EvaluatedReach<'p> = (Evaluation<'p>, Vec<bool>, Option<Vec<bool>>);

/// The evaluation of `product` (FR-204's row-factored operator at a
/// `FreeDelays` state) with `target` and `blocked` extended to it.
fn evaluation_of<'p>(
    product: &'p ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
    item: &ItemExec<'_>,
) -> Result<EvaluatedReach<'p>, UnboundedError> {
    let evaluation = Evaluation::of(product, item)?;
    let target = evaluation
        .extend(target)
        .ok_or(UnboundedError::InvalidState)?;
    let blocked = blocked
        .map(|blocked| {
            evaluation
                .extend(blocked)
                .ok_or(UnboundedError::InvalidState)
        })
        .transpose()?;
    Ok((evaluation, target, blocked))
}

fn decide_reachability_with_blocked(
    product: &ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedResult, UnboundedError> {
    let (evaluation, target, blocked) = evaluation_of(product, target, blocked, item)?;
    let mut result = reachability(
        &evaluation.product,
        &target,
        blocked.as_deref(),
        objective,
        limits,
        item,
    )?;
    result.values = evaluation.restrict(result.values);
    Ok(result)
}

#[implements("FR-198-AC-3")]
fn reachability(
    product: &ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedResult, UnboundedError> {
    if target.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    if blocked.is_some_and(|blocked| blocked.len() != target.len()) {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::build(product, &[], blocked.unwrap_or_default(), false, item)?;
    // Nominal MDP products with exactly one semantic action are chains. Use
    // the exact chain qualitative boundary without changing their identity,
    // action labels or the general MDP operator.
    let chain = product.kind == ProductKind::Dtmc
        || (product.states.iter().all(|state| state.pending.is_none())
            && graph.choices.iter().all(|choices| choices.len() <= 1));
    // Graph::build groups a DTMC row into one choice and checks its unit
    // total. With one positive edge in each such row, a path to the target
    // is certain. The qualitative pass already finds every such state.
    let deterministic = product.kind == ProductKind::Dtmc
        && graph
            .choices
            .iter()
            .flatten()
            .all(|choice| choice.edges.len() == 1);
    let zero = item.zero()?;
    let one = item.one()?;
    let fixed_zero = match (chain, objective) {
        (true, _) => graph.dtmc_prob0(target, item)?,
        (false, UnboundedObjective::Max) => graph.max_prob0(target)?,
        (false, UnboundedObjective::Min) => graph.safe_avoid_target(target, blocked, item)?,
    };
    let min_prob_one = if !chain && objective == UnboundedObjective::Min {
        Some(
            graph
                .can_avoid_target_with_blocked(target, blocked, item)?
                .iter()
                .map(|can_avoid| !can_avoid)
                .collect::<Vec<_>>(),
        )
    } else {
        None
    };
    let mut fixed = vec![None; target.len()];
    for i in 0..target.len() {
        if target[i] {
            fixed[i] = Some(one.clone());
        } else if fixed_zero[i] || blocked.is_some_and(|blocked| blocked[i]) {
            fixed[i] = Some(zero.clone());
        } else if deterministic || min_prob_one.as_ref().is_some_and(|set| set[i]) {
            fixed[i] = Some(one.clone());
        }
    }
    let initial_policy = initial_policy(&graph, &fixed, objective, item)?;
    if fixed.iter().all(Option::is_some) {
        // FR-198: the budget covers every state value, graph-decided ones too.
        if fixed
            .iter()
            .flatten()
            .any(|value| value.max_part_bits() > limits.max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        return Ok(UnboundedResult {
            values: fixed
                .into_iter()
                .map(|value| ExtRational::Finite(value.unwrap_or_else(|| zero.clone())))
                .collect(),
            policy: initial_policy,
            policy_iterations: 0,
        });
    }
    let (values, policy, iterations) = policy_iteration(
        &graph,
        &fixed,
        objective,
        initial_policy,
        PolicyBudget::new(limits),
        item,
    )?;
    Ok(UnboundedResult {
        values: values.into_iter().map(ExtRational::Finite).collect(),
        policy,
        policy_iterations: iterations,
    })
}

/// Run outward-rounded Bellman iteration and use exact policy iteration when
/// the interval cannot decide `threshold` within the configured budgets.
#[implements("FR-198-AC-7", "FR-198-AC-8")]
pub fn decide_reachability_threshold(
    product: &ProbProduct,
    target: &[bool],
    objective: UnboundedObjective,
    threshold: &Rational,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedOutcome, UnboundedError> {
    decide_reachability_threshold_with_blocked(
        product, target, None, objective, threshold, limits, item,
    )
}

/// Threshold form of [`decide_until`].
#[implements("FR-201-AC-15")]
pub fn decide_until_threshold(
    product: &ProbProduct,
    from: &[bool],
    target: &[bool],
    objective: UnboundedObjective,
    threshold: &Rational,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedOutcome, UnboundedError> {
    if from.len() != target.len() {
        return Err(UnboundedError::InvalidState);
    }
    let blocked = from
        .iter()
        .zip(target)
        .map(|(from, target)| !from && !target)
        .collect::<Vec<_>>();
    decide_reachability_threshold_with_blocked(
        product,
        target,
        Some(&blocked),
        objective,
        threshold,
        limits,
        item,
    )
}

#[implements("FR-198-AC-8", "FR-203-AC-23")]
fn decide_reachability_threshold_with_blocked(
    product: &ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
    objective: UnboundedObjective,
    threshold: &Rational,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedOutcome, UnboundedError> {
    let (evaluation, target, blocked) = evaluation_of(product, target, blocked, item)?;
    Ok(
        match reachability_threshold(
            &evaluation.product,
            &target,
            blocked.as_deref(),
            objective,
            threshold,
            limits,
            item,
        )? {
            UnboundedOutcome::Exact(mut result) => {
                result.values = evaluation.restrict(result.values);
                UnboundedOutcome::Exact(result)
            }
            UnboundedOutcome::Bounds {
                lower,
                upper,
                precision_bits,
                sweeps,
                policy,
            } => UnboundedOutcome::Bounds {
                lower: evaluation.restrict(lower),
                upper: evaluation.restrict(upper),
                precision_bits,
                sweeps,
                policy,
            },
            UnboundedOutcome::PrecisionBudget { lower, upper } => {
                UnboundedOutcome::PrecisionBudget {
                    lower: evaluation.restrict(lower),
                    upper: evaluation.restrict(upper),
                }
            }
            stopped @ UnboundedOutcome::Stopped(_) => stopped,
        },
    )
}

#[implements("FR-198-AC-5")]
#[implements("FR-198-AC-8", "FR-203-AC-23")]
fn reachability_threshold(
    product: &ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
    objective: UnboundedObjective,
    threshold: &Rational,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedOutcome, UnboundedError> {
    if target.len() != product.states.len()
        || limits.precision_bits == 0
        || limits.max_precision_bits < limits.precision_bits
    {
        return Err(UnboundedError::InvalidState);
    }
    if blocked.is_some_and(|blocked| blocked.len() != target.len()) {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::build(product, &[], blocked.unwrap_or_default(), false, item)?;
    let fixed_zero = match (product.kind, objective) {
        (ProductKind::Dtmc, _) => graph.dtmc_prob0(target, item)?,
        (ProductKind::Mdp, UnboundedObjective::Max) => graph.max_prob0(target)?,
        (ProductKind::Mdp, UnboundedObjective::Min) => {
            graph.safe_avoid_target(target, blocked, item)?
        }
    };
    let min_prob_one = if product.kind == ProductKind::Mdp && objective == UnboundedObjective::Min {
        Some(
            graph
                .can_avoid_target_with_blocked(target, blocked, item)?
                .iter()
                .map(|can_avoid| !can_avoid)
                .collect::<Vec<_>>(),
        )
    } else {
        None
    };
    // The components of the non-target states. Dropping a whole component for
    // holding a target would leave its smaller ones uncollapsed, and a witness
    // there may stay for ever.
    let mecs = if product.kind == ProductKind::Mdp && objective == UnboundedObjective::Max {
        maximal_end_components_from(
            &graph,
            (0..target.len()).filter(|s| !target[*s]).collect(),
            item,
        )?
    } else {
        Vec::new()
    };
    let zero = item.zero()?;
    let one = item.one()?;
    let mut fixed = vec![None; target.len()];
    for index in 0..target.len() {
        if target[index] {
            fixed[index] = Some(one.clone());
        } else if fixed_zero[index] || blocked.is_some_and(|blocked| blocked[index]) {
            fixed[index] = Some(zero.clone());
        } else if min_prob_one.as_ref().is_some_and(|set| set[index]) {
            fixed[index] = Some(one.clone());
        }
    }

    let mut precision = limits.precision_bits;
    let mut sweeps = 0_u64;
    loop {
        let mut lower = vec![zero.clone(); target.len()];
        let mut upper = vec![one.clone(); target.len()];
        for (index, value) in fixed.iter().enumerate() {
            if let Some(value) = value {
                lower[index] = value.clone();
                upper[index] = value.clone();
            }
        }
        let mut policy = vec![None; target.len()];
        for _ in 0..limits.max_iterations {
            let (next_lower, next_upper, next_policy) = interval_sweep(
                &graph,
                &fixed,
                IntervalState {
                    lower: &lower,
                    upper: &upper,
                },
                objective,
                precision,
                &mecs,
                item,
            )?;
            lower = next_lower;
            upper = next_upper;
            policy = next_policy;
            sweeps += 1;
            if initial_intervals_decide(product, &lower, &upper, threshold, item)? {
                return Ok(UnboundedOutcome::Bounds {
                    lower: round_all(&lower, precision, false, item)?,
                    upper: round_all(&upper, precision, true, item)?,
                    precision_bits: precision,
                    sweeps,
                    policy,
                });
            }
        }
        match reachability(product, target, blocked, objective, limits, item) {
            Ok(result) => return Ok(UnboundedOutcome::Exact(result)),
            Err(UnboundedError::MaxPolicyIterations) => {
                return Ok(UnboundedOutcome::Stopped(
                    fsl_replay_base::limits::model_check_limits::ExactProbLimit::MaxPolicyIterations,
                ));
            }
            Err(UnboundedError::MaxRationalBits) => {
                if precision < limits.max_precision_bits {
                    precision = precision.saturating_mul(2).min(limits.max_precision_bits);
                    continue;
                }
                return Ok(UnboundedOutcome::PrecisionBudget {
                    lower: round_all(&lower, precision, false, item)?,
                    upper: round_all(&upper, precision, true, item)?,
                });
            }
            Err(error) => return Err(error),
        }
    }
}

/// Decide an expected reward to the first target visit.
///
/// States from which the objective permits a positive probability of never
/// reaching the target receive positive infinity. Remaining states are
/// evaluated by exact policy iteration.
#[implements("FR-198-AC-2", "FR-198-AC-10")]
pub fn decide_expected_reward(
    product: &ProbProduct,
    target: &[bool],
    reward: &str,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedResult, UnboundedError> {
    let (evaluation, target, _) = evaluation_of(product, target, None, item)?;
    let mut result = expected_reward(
        &evaluation.product,
        &target,
        reward,
        objective,
        limits,
        item,
    )?;
    result.values = evaluation.restrict(result.values);
    Ok(result)
}

#[implements("FR-198-AC-2")]
fn expected_reward(
    product: &ProbProduct,
    target: &[bool],
    reward: &str,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<UnboundedResult, UnboundedError> {
    if target.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::new(product, item)?;
    let can_avoid = graph.can_avoid_target(target, item)?;
    let almost_sure_some_policy = graph.almost_sure_reach(target, item)?;
    let infinite = match objective {
        UnboundedObjective::Max => can_avoid,
        UnboundedObjective::Min => almost_sure_some_policy.iter().map(|value| !value).collect(),
    };
    let mut initial_policy = graph
        .choices
        .iter()
        .map(|choices| (!choices.is_empty()).then_some(0))
        .collect::<Vec<_>>();
    if objective == UnboundedObjective::Min {
        let proper_policy = graph.almost_sure_policy(target)?;
        for (state, action) in proper_policy.into_iter().enumerate() {
            if action.is_some() {
                initial_policy[state] = action;
            }
        }
    }
    let zero = item.zero()?;
    let mut fixed = vec![None; target.len()];
    for i in 0..target.len() {
        if target[i] || infinite[i] {
            fixed[i] = Some(zero.clone());
        }
    }
    if fixed.iter().all(Option::is_some) {
        // FR-198: as for reachability; a positive infinity holds no rational.
        if fixed
            .iter()
            .zip(&infinite)
            .filter(|(_, infinite)| !**infinite)
            .filter_map(|(value, _)| value.as_ref())
            .any(|value| value.max_part_bits() > limits.max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        return Ok(UnboundedResult {
            values: fixed
                .into_iter()
                .enumerate()
                .map(|(index, value)| {
                    if infinite[index] {
                        ExtRational::PlusInfinity
                    } else {
                        ExtRational::Finite(value.unwrap_or_else(|| zero.clone()))
                    }
                })
                .collect(),
            policy: initial_policy,
            policy_iterations: 0,
        });
    }
    let (values, policy, iterations) = policy_iteration_reward(
        &graph,
        &fixed,
        target,
        &infinite,
        RewardObjective { reward, objective },
        PolicyBudget::new(limits),
        initial_policy,
        item,
    )?;
    Ok(UnboundedResult {
        values,
        policy,
        policy_iterations: iterations,
    })
}

/// Refine `policy` so that it keeps every state some scheduler can hold away
/// from `target` forever away from it: such a state takes its first choice
/// whose successors all can be held away too. With `positive`, a state from
/// which those states are reachable takes a choice that moves one step
/// closer to them, so the target is avoided with positive probability
/// wherever any scheduler can avoid it. Other states keep their selection.
///
/// Both passes are worklists, linear in states and edges; one item visit is
/// charged per edge and per state taken from a worklist.
pub fn avoiding_policy(
    product: &ProbProduct,
    target: &[bool],
    policy: &[Option<usize>],
    positive: bool,
    item: &ItemExec<'_>,
) -> Result<Vec<Option<usize>>, UnboundedError> {
    if target.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::new(product, item)?;
    let count = target.len();
    let mut safe = target.iter().map(|target| !target).collect::<Vec<_>>();
    // Per choice, its edges into states not (or no longer) held away; per
    // state, its choices with none; per state, the (state, choice) edges in.
    let mut leaks = Vec::with_capacity(count);
    let mut held = vec![0_usize; count];
    let mut into = vec![Vec::new(); count];
    for (state, choices) in graph.choices.iter().enumerate() {
        let mut counts = Vec::with_capacity(choices.len());
        for (choice, edges) in choices.iter().enumerate() {
            let mut leaking = 0_usize;
            for edge in &edges.edges {
                charge_refinement_work(item)?;
                into[edge.to.index()].push((state, choice));
                if !safe[edge.to.index()] {
                    leaking += 1;
                }
            }
            if leaking == 0 {
                held[state] += 1;
            }
            counts.push(leaking);
        }
        leaks.push(counts);
    }
    let mut pending = (0..count)
        .filter(|state| safe[*state] && held[*state] == 0)
        .collect::<std::collections::VecDeque<_>>();
    for state in &pending {
        safe[*state] = false;
    }
    while let Some(lost) = pending.pop_front() {
        charge_refinement_work(item)?;
        for &(state, choice) in &into[lost] {
            charge_refinement_work(item)?;
            leaks[state][choice] += 1;
            if leaks[state][choice] == 1 {
                held[state] -= 1;
                if safe[state] && held[state] == 0 {
                    safe[state] = false;
                    pending.push_back(state);
                }
            }
        }
    }
    let mut refined = policy.to_vec();
    refined.resize(count, None);
    for state in 0..count {
        if safe[state] {
            refined[state] = leaks[state].iter().position(|leaking| *leaking == 0);
        }
    }
    if positive {
        // Breadth-first from the held-away states over edges into them: each
        // newly reached state's recorded choice steps one level closer.
        let mut reached = safe.clone();
        let mut frontier = (0..count)
            .filter(|state| safe[*state])
            .collect::<std::collections::VecDeque<_>>();
        while let Some(next) = frontier.pop_front() {
            charge_refinement_work(item)?;
            for &(state, choice) in &into[next] {
                charge_refinement_work(item)?;
                if !reached[state] && !target[state] {
                    reached[state] = true;
                    refined[state] = Some(choice);
                    frontier.push_back(state);
                }
            }
        }
    }
    Ok(refined)
}

/// Decide a workload's unweighted or reward-weighted long-run fraction
/// exactly from its bottom strongly connected components (FR-199).
#[implements("FR-199-AC-1", "FR-199-AC-2", "FR-199-AC-3", "FR-199-AC-4")]
pub fn decide_long_run_workload(
    product: &ProbProduct,
    predicate: &[bool],
    weight: Option<&str>,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<LongRunResult, UnboundedError> {
    if predicate.len() != product.states.len() || product.kind != ProductKind::Dtmc {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::new(product, item)?;
    let sccs = graph_components(&graph);
    let mut fixed = vec![None; predicate.len()];
    let mut components = Vec::new();
    let mut gain_bias = Vec::new();
    for mut states in sccs {
        states.sort_unstable();
        let member = states
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        let bottom = states.iter().all(|state| {
            graph.choices[*state].iter().all(|choice| {
                choice
                    .edges
                    .iter()
                    .all(|edge| member.contains(&edge.to.index()))
            })
        });
        if !bottom {
            continue;
        }
        let stationary = stationary_distribution(&graph, &states, Dense::new(limits), item)?;
        if stationary
            .iter()
            .any(|value| value.max_part_bits() > limits.max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        let zero = item.zero()?;
        let one = item.one()?;
        let mut numerator = zero.clone();
        let mut denominator = zero.clone();
        let mut state_reward = Vec::with_capacity(states.len());
        let mut state_weight = Vec::with_capacity(states.len());
        for (local, state) in states.iter().copied().enumerate() {
            let choice = graph.choices[state]
                .first()
                .ok_or(UnboundedError::MissingAction)?;
            let mut expected_weight = zero.clone();
            for edge in &choice.edges {
                let step_weight = match weight {
                    Some(name) => reward_value(edge, name, item)?,
                    None => one.clone(),
                };
                let step = item.mul(&edge.probability, &step_weight)?;
                expected_weight = item.add(&expected_weight, &step)?;
            }
            let local_reward = if predicate[state] {
                expected_weight.clone()
            } else {
                zero.clone()
            };
            let reward_mass = item.mul(&stationary[local], &local_reward)?;
            numerator = item.add(&numerator, &reward_mass)?;
            let weight_mass = item.mul(&stationary[local], &expected_weight)?;
            denominator = item.add(&denominator, &weight_mass)?;
            state_reward.push(local_reward);
            state_weight.push(expected_weight);
        }
        if denominator.is_zero() {
            // FR-199 defines a zero-weight component by its unweighted
            // fraction. Every recurrent step contributes one position, so
            // the stationary mass of predicate states is the exact ratio.
            numerator = zero.clone();
            denominator = zero.clone();
            for (local, state) in states.iter().copied().enumerate() {
                state_weight[local] = one.clone();
                state_reward[local] = if predicate[state] {
                    one.clone()
                } else {
                    zero.clone()
                };
                let mass = item.mul(&stationary[local], &state_reward[local])?;
                numerator = item.add(&numerator, &mass)?;
                denominator = item.add(&denominator, &stationary[local])?;
            }
        }
        let rho = item
            .div(&numerator, &denominator)?
            .ok_or(UnboundedError::ZeroWeightComponent)?;
        let policy = graph
            .choices
            .iter()
            .map(|choices| (!choices.is_empty()).then_some(0))
            .collect::<Vec<_>>();
        let bias = component_bias(
            &graph,
            &states,
            &state_reward,
            &state_weight,
            &rho,
            &policy,
            states[0],
            Dense::new(limits),
            item,
        )?;
        if rho.max_part_bits() > limits.max_rational_bits
            || bias
                .iter()
                .any(|value| value.max_part_bits() > limits.max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        for state in &states {
            fixed[*state] = Some(rho.clone());
        }
        components.push(ComponentValue {
            states: states.iter().copied().map(ProbStateId).collect(),
            rho: rho.clone(),
        });
        gain_bias.push(GainBias {
            gain: rho,
            bias: states
                .iter()
                .copied()
                .zip(bias)
                .map(|(state, value)| (ProbStateId(state), value))
                .collect(),
        });
    }
    if components.is_empty() {
        return Err(UnboundedError::InvalidState);
    }
    let policy = graph
        .choices
        .iter()
        .map(|choices| (!choices.is_empty()).then_some(0))
        .collect::<Vec<_>>();
    let values = evaluate_policy(&graph, &fixed, &policy, Dense::new(limits), item)?;
    Ok(LongRunResult {
        components,
        values: values.into_iter().map(ExtRational::Finite).collect(),
        policy: None,
        component_policy: None,
        gain_bias,
        zero_weight: Vec::new(),
    })
}

/// Decide a long-run fraction over every scheduler by MEC optima and exact
/// Dinkelbach updates (FR-199).
#[implements("FR-199-AC-2", "FR-199-AC-6", "FR-203-AC-29")]
pub fn decide_long_run_mdp(
    product: &ProbProduct,
    predicate: &[bool],
    weight: Option<&str>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<LongRunResult, UnboundedError> {
    long_run_mdp(
        product,
        predicate,
        FractionWeight::of_reward(weight),
        objective,
        limits,
        item,
    )
}

/// Optimize actual elapsed weights on an admitted positive-progress product.
#[implements("FR-204-AC-41", "FR-199-AC-8")]
pub fn decide_delay_long_run_mdp(
    product: &ProbProduct,
    predicate: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<LongRunResult, UnboundedError> {
    long_run_mdp(
        product,
        predicate,
        FractionWeight::Elapsed,
        objective,
        limits,
        item,
    )
}

#[implements("FR-199-AC-2", "FR-199-AC-6", "FR-199-AC-8")]
#[implements("FR-199-AC-10", "FR-924-AC-9")]
fn long_run_mdp(
    product: &ProbProduct,
    predicate: &[bool],
    weight: FractionWeight<'_>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<LongRunResult, UnboundedError> {
    if predicate.len() != product.states.len() || product.kind != ProductKind::Mdp {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::new(product, item)?;
    let mecs = maximal_end_components_from(&graph, (0..product.states.len()).collect(), item)?;
    if mecs.is_empty() && product.decided.is_empty() {
        return Err(UnboundedError::InvalidState);
    }
    let policy_bytes = predicate
        .len()
        .checked_mul(std::mem::size_of::<Option<usize>>())
        .and_then(|bytes| bytes.checked_mul(2))
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(UnboundedError::MaxWorkingBytes)?;
    if policy_bytes > limits.document.storage_bytes {
        return Err(UnboundedError::MaxWorkingBytes);
    }
    let mut selected_policy = vec![None; predicate.len()];
    let mut proof_policy = vec![None; predicate.len()];
    let mut components = Vec::new();
    let mut gain_bias = Vec::new();
    let mut zero_elapsed = Vec::new();
    let mut zero_weight = Vec::new();
    for component in mecs {
        let optimized = optimize_mec_fraction(
            &graph,
            &component,
            predicate,
            FractionObjective { weight, objective },
            limits,
            item,
        );
        let (rho, component_policy, bias, _) = match optimized {
            Err(UnboundedError::ZeroWeightComponent)
                if matches!(weight, FractionWeight::Elapsed) =>
            {
                zero_elapsed.push(component);
                continue;
            }
            other => other?,
        };
        for state in &component {
            selected_policy[*state] = component_policy[*state];
            proof_policy[*state] = component_policy[*state];
        }
        let mut combined = rho.clone();
        if matches!(weight, FractionWeight::Reward(_)) {
            if let Some(pair) = fraction_helpers::zero_pair(
                &graph, &component, predicate, weight, objective, limits, item,
            )? {
                let zero_attains = match objective {
                    UnboundedObjective::Min => item.le(&pair.gain_bias.gain, &combined)?,
                    UnboundedObjective::Max => item.ge(&pair.gain_bias.gain, &combined)?,
                };
                if zero_attains {
                    combined = pair.gain_bias.gain.clone();
                    let mut ends = Vec::new();
                    for (state, action) in &pair.policy {
                        ends.push(state.index());
                        selected_policy[state.index()] = Some(*action);
                    }
                    route_within_component(&graph, &component, &ends, &mut selected_policy, item)?;
                } else {
                    fraction_helpers::route_positive_attainer(
                        &graph,
                        &component,
                        &component_policy,
                        &mut selected_policy,
                        weight,
                        item,
                    )?;
                }
                zero_weight.push(pair);
            }
        }
        components.push(ComponentValue {
            states: component.iter().copied().map(ProbStateId).collect(),
            rho: combined,
        });
        gain_bias.push(GainBias {
            gain: rho,
            bias: component
                .iter()
                .copied()
                .enumerate()
                .map(|(local, state)| (ProbStateId(state), bias[local].clone()))
                .collect(),
        });
    }
    // A component state may do better by leaving its component for another, so
    // its value is not its component's alone: solve the quotient.
    let (values, policy) = solve_long_run_quotient(
        &graph,
        &components,
        &zero_elapsed,
        &selected_policy,
        objective,
        PolicyBudget::new(limits),
        item,
    )?;
    Ok(LongRunResult {
        components,
        values: values.into_iter().map(ExtRational::Finite).collect(),
        policy: Some(policy),
        component_policy: Some(proof_policy),
        gain_bias,
        zero_weight,
    })
}

/// The optimal long-run value of every state over every scheduler, by strategy
/// iteration on the de Alfaro quotient: each maximal end component collapses
/// to one node whose options are to stay (value `rho`, a fixed absorbing
/// node) or to take any action that leaves the component, and every other
/// state keeps its actions. No policy of the quotient cycles forever, since a
/// closed cycle of components would be a larger end component. Returns the
/// values and a deterministic stationary scheduler attaining them. A
/// zero-elapsed MEC has exits but no absorbing stay option.
#[implements("FR-199-AC-10", "FR-924-AC-9", "FR-203-AC-29")]
fn solve_long_run_quotient(
    graph: &Graph<'_>,
    components: &[ComponentValue],
    zero_elapsed: &[Vec<usize>],
    component_policy: &[Option<usize>],
    objective: UnboundedObjective,
    budget: PolicyBudget,
    item: &ItemExec<'_>,
) -> Result<(Vec<Q>, Vec<Option<usize>>), UnboundedError> {
    let PolicyBudget {
        max_iterations,
        max_rational_bits,
        dense,
    } = budget;
    let zero = item.zero()?;
    let one = item.one()?;
    let count = graph.product.states.len();
    let mecs = components.len().saturating_add(zero_elapsed.len());
    // Node ids: a state outside every component is its own node; component `m`
    // is node `count + m`; its absorbing "stay" node is `count + mecs + m`.
    let mut node_of = (0..count).collect::<Vec<_>>();
    let mut members = Vec::with_capacity(mecs);
    for (m, component) in components.iter().enumerate() {
        let states = component
            .states
            .iter()
            .map(|state| state.index())
            .collect::<Vec<_>>();
        for state in &states {
            node_of[*state] = count + m;
        }
        members.push(states);
    }
    for states in zero_elapsed {
        let m = members.len();
        for state in states {
            charge_refinement_work(item)?;
            node_of[*state] = count + m;
        }
        members.push(states.clone());
    }
    let nodes = count + 2 * mecs;
    let merged = |choice: &Choice<'_>| -> Result<Vec<(usize, Q)>, UnboundedError> {
        let mut sums = std::collections::BTreeMap::<usize, Q>::new();
        for edge in &choice.edges {
            let entry = sums
                .entry(node_of[edge.to.index()])
                .or_insert_with(|| zero.clone());
            *entry = item.add(entry, &edge.probability)?;
        }
        Ok(sums.into_iter().collect())
    };
    // Per node, its actions as successor distributions, and where each came
    // from: a state's own choice, or (for a component node) an exit.
    let mut actions: Vec<Vec<Vec<(usize, Q)>>> = vec![Vec::new(); nodes];
    let mut origin: Vec<Vec<Option<(usize, usize)>>> = vec![Vec::new(); nodes];
    for state in 0..count {
        charge_refinement_work(item)?;
        if node_of[state] != state {
            continue;
        }
        for (index, choice) in graph.choices[state].iter().enumerate() {
            actions[state].push(merged(choice)?);
            origin[state].push(Some((state, index)));
        }
    }
    let mut fixed = vec![None; nodes];
    for (state, verdict) in &graph.product.decided {
        let slot = fixed
            .get_mut(state.index())
            .ok_or(UnboundedError::InvalidState)?;
        *slot = Some(match verdict {
            super::MonitorVerdict::Accept => one.clone(),
            super::MonitorVerdict::Reject => zero.clone(),
        });
    }
    for (m, states) in members.iter().enumerate() {
        charge_refinement_work(item)?;
        let node = count + m;
        if let Some(component) = components.get(m) {
            actions[node].push(vec![(count + mecs + m, one.clone())]);
            origin[node].push(None);
            fixed[count + mecs + m] = Some(component.rho.clone());
        } else {
            // The unused stay slot is fixed, but no action may select it.
            fixed[count + mecs + m] = Some(zero.clone());
        }
        for state in states {
            for (index, choice) in graph.choices[*state].iter().enumerate() {
                if choice
                    .edges
                    .iter()
                    .any(|edge| node_of[edge.to.index()] != node)
                {
                    actions[node].push(merged(choice)?);
                    origin[node].push(Some((*state, index)));
                }
            }
        }
        if actions[node].is_empty() {
            // The numerical graph supplies no progress. Only the complete
            // source can establish that this is a physical lock.
            return Err(UnboundedError::ZeroWeightComponent);
        }
    }
    // Unused ids (a component's states) and the absorbing nodes are fixed.
    for (id, slot) in fixed.iter_mut().enumerate().take(count) {
        if node_of[id] != id {
            *slot = Some(zero.clone());
        }
    }
    let mut policy = vec![0_usize; nodes];
    let mut iterations = 0_u64;
    let values = loop {
        charge_refinement_work(item)?;
        let transient = (0..nodes)
            .filter(|node| fixed[*node].is_none())
            .collect::<Vec<_>>();
        let mut positions = vec![None; nodes];
        for (position, node) in transient.iter().copied().enumerate() {
            positions[node] = Some(position);
        }
        let mut matrix = dense_system(transient.len(), dense, item)?;
        for (row, node) in transient.iter().copied().enumerate() {
            matrix[row][row] = one.clone();
            for (to, probability) in &actions[node][policy[node]] {
                match fixed[*to].as_ref() {
                    Some(value) => {
                        let term = item.mul(probability, value)?;
                        matrix[row][transient.len()] =
                            item.add(&matrix[row][transient.len()], &term)?;
                    }
                    None => {
                        let column = positions[*to].ok_or(UnboundedError::InvalidState)?;
                        matrix[row][column] = item.sub(&matrix[row][column], probability)?;
                    }
                }
            }
        }
        let solved = solve_linear(matrix, dense, item)?;
        let mut values = fixed
            .iter()
            .map(|value| value.clone().unwrap_or_else(|| zero.clone()))
            .collect::<Vec<_>>();
        for (position, node) in transient.iter().copied().enumerate() {
            values[node] = solved[position].clone();
        }
        if values
            .iter()
            .any(|value| value.max_part_bits() > max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        let mut improved = false;
        for node in transient {
            let value_of = |action: &[(usize, Q)]| -> Result<Q, UnboundedError> {
                let mut sum = zero.clone();
                for (to, p) in action {
                    let term = item.mul(p, &values[*to])?;
                    sum = item.add(&sum, &term)?;
                }
                Ok(sum)
            };
            let mut best = policy[node];
            let mut best_value = value_of(&actions[node][best])?;
            for (index, action) in actions[node].iter().enumerate() {
                let value = value_of(action)?;
                let better = match objective {
                    UnboundedObjective::Min => item.lt(&value, &best_value)?,
                    UnboundedObjective::Max => item.gt(&value, &best_value)?,
                };
                if better {
                    best = index;
                    best_value = value;
                }
            }
            if best != policy[node] {
                policy[node] = best;
                improved = true;
            }
        }
        if !improved {
            break values;
        }
        iterations += 1;
        if iterations > max_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
    };
    // The scheduler: a state outside every component takes its chosen action;
    // a component that stays plays its own policy; one that leaves heads, by
    // the shortest inner route, for the state holding its exit.
    let mut scheduler = vec![None; count];
    for state in 0..count {
        if node_of[state] == state {
            scheduler[state] = origin[state]
                .get(policy[state])
                .copied()
                .flatten()
                .map(|(_, index)| index);
        }
    }
    for (m, states) in members.iter().enumerate() {
        let node = count + m;
        match origin[node][policy[node]] {
            None => {
                for state in states {
                    scheduler[*state] = component_policy[*state];
                }
            }
            Some((exit, index)) => {
                let inside = |state: usize, choice: &Choice<'_>| {
                    let _ = state;
                    choice
                        .edges
                        .iter()
                        .all(|edge| node_of[edge.to.index()] == node)
                };
                scheduler[exit] = Some(index);
                let mut reached = std::collections::BTreeSet::from([exit]);
                while reached.len() < states.len() {
                    let mut grown = false;
                    for state in states {
                        if reached.contains(state) {
                            continue;
                        }
                        let route = graph.choices[*state]
                            .iter()
                            .enumerate()
                            .find(|(_, choice)| {
                                inside(*state, choice)
                                    && choice
                                        .edges
                                        .iter()
                                        .any(|edge| reached.contains(&edge.to.index()))
                            });
                        if let Some((index, _)) = route {
                            scheduler[*state] = Some(index);
                            reached.insert(*state);
                            grown = true;
                        }
                    }
                    if !grown {
                        return Err(UnboundedError::InvalidState);
                    }
                }
            }
        }
    }
    let state_values = (0..count)
        .map(|state| values[node_of[state]].clone())
        .collect();
    Ok((state_values, scheduler))
}

#[derive(Clone)]
pub struct Choice<'a> {
    pub edges: Vec<&'a ProbEdge>,
}

pub struct Graph<'a> {
    pub product: &'a ProbProduct,
    pub choices: Vec<Vec<Choice<'a>>>,
}

impl<'a> Graph<'a> {
    pub fn new(product: &'a ProbProduct, item: &ItemExec<'_>) -> Result<Self, UnboundedError> {
        Self::build(product, &[], &[], false, item)
    }

    /// A numerical view of independently decided physical outcomes. Original
    /// source actions remain in the product for law and continuation checks.
    #[implements("FR-204-AC-44", "FR-924-AC-10")]
    pub fn with_absorbing_decisions(
        product: &'a ProbProduct,
        item: &ItemExec<'_>,
    ) -> Result<Self, UnboundedError> {
        Self::build(product, &[], &[], true, item)
    }

    /// The graph of `product` in which every state with a `terminal` value is
    /// absorbing: its outgoing edges are not choices.
    pub fn with_terminals(
        product: &'a ProbProduct,
        terminal: &[Option<Q>],
        item: &ItemExec<'_>,
    ) -> Result<Self, UnboundedError> {
        Self::build(product, terminal, &[], false, item)
    }

    #[implements("FR-204-AC-44", "FR-196-AC-16")]
    fn build(
        product: &'a ProbProduct,
        terminal: &[Option<Q>],
        blocked: &[bool],
        absorb_decided: bool,
        item: &ItemExec<'_>,
    ) -> Result<Self, UnboundedError> {
        let count = product.states.len();
        let mut decided = vec![false; count];
        for (state, _) in &product.decided {
            *decided
                .get_mut(state.index())
                .ok_or(UnboundedError::InvalidState)? = true;
        }
        if !blocked.is_empty()
            && product
                .edges
                .iter()
                .any(|edge| edge.from.index() >= count || edge.to.index() >= count)
        {
            return Err(UnboundedError::InvalidState);
        }
        let mut choices = Vec::with_capacity(count);
        for state in product.ids() {
            poll(item)?;
            let index = state.index();
            let is_blocked = blocked.get(index).copied().unwrap_or(false);
            decided[index] |= is_blocked;
            if is_blocked
                || terminal.get(index).is_some_and(Option::is_some)
                || (absorb_decided && decided[index])
            {
                choices.push(Vec::new());
                continue;
            }
            let edges = product.outgoing(state);
            let mut groups: Vec<Choice<'a>> = Vec::new();
            for edge in edges {
                poll(item)?;
                if edge.from.index() >= product.states.len()
                    || edge.to.index() >= product.states.len()
                {
                    return Err(UnboundedError::InvalidState);
                }
                if is_negative(&edge.probability) {
                    return Err(UnboundedError::InvalidProbability);
                }
                if edge.probability.is_zero() {
                    continue;
                }
                if groups.last().is_some_and(|group| {
                    group.edges.first().is_some_and(|first| {
                        product.kind == ProductKind::Dtmc
                            || same_action(&first.choice, &edge.choice)
                    })
                }) {
                    if let Some(group) = groups.last_mut() {
                        group.edges.push(edge);
                    }
                } else {
                    groups.push(Choice { edges: vec![edge] });
                }
            }
            for group in &groups {
                if let [edge] = group.edges.as_slice() {
                    if is_one(&edge.probability) {
                        continue;
                    }
                    return Err(UnboundedError::InvalidProbability);
                }
                let mut mass = item.zero()?;
                for edge in &group.edges {
                    mass = item.add(&mass, &edge.probability)?;
                }
                if !is_one(&mass) {
                    return Err(UnboundedError::InvalidProbability);
                }
            }
            if !decided[index] && groups.is_empty() {
                return Err(UnboundedError::MissingAction);
            }
            choices.push(groups);
        }
        Ok(Self { product, choices })
    }

    #[implements("FR-198-AC-1", "FR-198-AC-3")]
    fn dtmc_prob0(
        &self,
        target: &[bool],
        item: &ItemExec<'_>,
    ) -> Result<Vec<bool>, UnboundedError> {
        let mut reaches_target = target.to_vec();
        let decided = self.decision_mask()?;
        let mut predecessors = vec![Vec::new(); reaches_target.len()];
        for state in self.product.ids() {
            poll(item)?;
            let source = state.index();
            if decided[source] {
                continue;
            }
            for choice in &self.choices[source] {
                for edge in &choice.edges {
                    predecessors[edge.to.index()].push(source);
                }
            }
        }
        let mut frontier = reaches_target
            .iter()
            .enumerate()
            .filter_map(|(state, reaches)| reaches.then_some(state))
            .collect::<Vec<_>>();
        let mut cursor = 0;
        while let Some(destination) = frontier.get(cursor).copied() {
            poll(item)?;
            cursor += 1;
            for source in &predecessors[destination] {
                if !reaches_target[*source] {
                    reaches_target[*source] = true;
                    frontier.push(*source);
                }
            }
        }
        Ok(reaches_target.iter().map(|reaches| !reaches).collect())
    }

    /// Greatest set in which every action stays away from the target.
    fn max_prob0(&self, target: &[bool]) -> Result<Vec<bool>, UnboundedError> {
        let mut set = target
            .iter()
            .map(|is_target| !is_target)
            .collect::<Vec<_>>();
        loop {
            let mut next = set.clone();
            for state in self.product.ids() {
                let i = state.index();
                if !set[i] {
                    continue;
                }
                next[i] = self.choices[i]
                    .iter()
                    .all(|choice| choice.edges.iter().all(|edge| set[edge.to.index()]));
            }
            if next == set {
                return Ok(set);
            }
            set = next;
        }
    }

    /// States from which some scheduler can avoid the target with probability 1.
    #[implements("FR-198-AC-1", "FR-198-AC-2")]
    fn safe_avoid_target(
        &self,
        target: &[bool],
        blocked: Option<&[bool]>,
        item: &ItemExec<'_>,
    ) -> Result<Vec<bool>, UnboundedError> {
        // A safe end component is found by iteratively deleting states with
        // no action whose positive-probability successors remain in the set.
        let decided = self.decision_mask()?;
        let mut safe = target
            .iter()
            .map(|is_target| !is_target)
            .collect::<Vec<_>>();
        loop {
            let mut next = safe.clone();
            for state in self.product.ids() {
                poll(item)?;
                let i = state.index();
                if safe[i]
                    && !decided[i]
                    && !blocked.is_some_and(|blocked| blocked[i])
                    && !self.choices[i]
                        .iter()
                        .any(|choice| choice.edges.iter().all(|edge| safe[edge.to.index()]))
                {
                    next[i] = false;
                }
            }
            if next == safe {
                return Ok(safe);
            }
            safe = next;
        }
    }

    fn decision_mask(&self) -> Result<Vec<bool>, UnboundedError> {
        let mut decided = vec![false; self.choices.len()];
        for (state, _) in &self.product.decided {
            *decided
                .get_mut(state.index())
                .ok_or(UnboundedError::InvalidState)? = true;
        }
        Ok(decided)
    }

    /// States from which a scheduler can fail to reach the target with
    /// positive probability.
    pub fn can_avoid_target(
        &self,
        target: &[bool],
        item: &ItemExec<'_>,
    ) -> Result<Vec<bool>, UnboundedError> {
        self.can_avoid_target_with_blocked(target, None, item)
    }

    fn can_avoid_target_with_blocked(
        &self,
        target: &[bool],
        blocked: Option<&[bool]>,
        item: &ItemExec<'_>,
    ) -> Result<Vec<bool>, UnboundedError> {
        let safe = self.safe_avoid_target(target, blocked, item)?;
        // A finite positive-probability path into the safe set suffices;
        // other successors need not themselves permit target avoidance.
        let mut reachable = safe.clone();
        loop {
            let mut next = reachable.clone();
            for state in self.product.ids() {
                poll(item)?;
                let index = state.index();
                if !target[index]
                    && !reachable[index]
                    && self.choices[index]
                        .iter()
                        .any(|choice| choice.edges.iter().any(|edge| reachable[edge.to.index()]))
                {
                    next[index] = true;
                }
            }
            if next == reachable {
                return Ok(reachable);
            }
            reachable = next;
        }
    }

    /// States from which some deterministic memoryless policy reaches target
    /// almost surely, via the standard nested attractor computation.
    #[implements("FR-203-AC-29", "FR-204-AC-45", "FR-924-AC-10")]
    pub fn almost_sure_reach(
        &self,
        target: &[bool],
        item: &ItemExec<'_>,
    ) -> Result<Vec<bool>, UnboundedError> {
        if target.len() != self.product.states.len() {
            return Err(UnboundedError::InvalidState);
        }
        let mut candidate = vec![true; target.len()];
        loop {
            let mut attractor = target.to_vec();
            loop {
                let mut next = attractor.clone();
                for state in self.product.ids() {
                    charge_refinement_work(item)?;
                    let index = state.index();
                    if !candidate[index] || attractor[index] {
                        continue;
                    }
                    for choice in &self.choices[index] {
                        for _ in &choice.edges {
                            charge_refinement_work(item)?;
                        }
                    }
                    let can_progress = self.choices[index].iter().any(|choice| {
                        choice.edges.iter().all(|edge| candidate[edge.to.index()])
                            && choice.edges.iter().any(|edge| attractor[edge.to.index()])
                    });
                    if can_progress {
                        next[index] = true;
                    }
                }
                if next == attractor {
                    break;
                }
                attractor = next;
            }
            if attractor == candidate {
                return Ok(candidate);
            }
            candidate = attractor;
        }
    }

    fn almost_sure_policy(&self, target: &[bool]) -> Result<Vec<Option<usize>>, UnboundedError> {
        let count = target.len();
        let mut candidate = vec![true; count];
        loop {
            let mut rank = vec![None; count];
            for (index, is_target) in target.iter().copied().enumerate() {
                if is_target {
                    rank[index] = Some(0_usize);
                }
            }
            let mut policy = vec![None; count];
            loop {
                let mut changed = false;
                for state in self.product.ids() {
                    let index = state.index();
                    if !candidate[index] || rank[index].is_some() {
                        continue;
                    }
                    let selected = self.choices[index].iter().enumerate().find_map(
                        |(choice_index, choice)| {
                            let stays_inside =
                                choice.edges.iter().all(|edge| candidate[edge.to.index()]);
                            let minimum_successor_rank = choice
                                .edges
                                .iter()
                                .filter_map(|edge| rank[edge.to.index()])
                                .min();
                            (stays_inside && minimum_successor_rank.is_some())
                                .then_some((choice_index, minimum_successor_rank))
                        },
                    );
                    if let Some((choice_index, minimum_successor_rank)) = selected {
                        let next_rank = minimum_successor_rank
                            .and_then(|value| value.checked_add(1))
                            .ok_or(UnboundedError::InvalidState)?;
                        rank[index] = Some(next_rank);
                        policy[index] = Some(choice_index);
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
            let region = rank.iter().map(Option::is_some).collect::<Vec<_>>();
            if region == candidate {
                return Ok(policy);
            }
            candidate = region;
        }
    }
}

/// Whether two product action bodies are the same scheduler choice.
#[implements("FR-201-AC-82", "FR-202-AC-3", "FR-196-AC-16")]
pub fn same_action(left: &ProductAction, right: &ProductAction) -> bool {
    match (left, right) {
        (ProductAction::Reset, ProductAction::Reset) => true,
        (ProductAction::Identity(a), ProductAction::Identity(b)) => a == b,
        (ProductAction::PostState(a), ProductAction::PostState(b)) => a == b,
        (ProductAction::TerminalStutter, ProductAction::TerminalStutter)
        | (ProductAction::UnitDelay, ProductAction::UnitDelay)
        | (ProductAction::EnterIdleDelay, ProductAction::EnterIdleDelay)
        | (ProductAction::EnterIdleTail, ProductAction::EnterIdleTail)
        | (ProductAction::IdleDelay, ProductAction::IdleDelay)
        | (ProductAction::IdleObserve, ProductAction::IdleObserve) => true,
        (
            ProductAction::WorkloadResolve {
                identity: left,
                delay: left_delay,
            },
            ProductAction::WorkloadResolve {
                identity: right,
                delay: right_delay,
            },
        ) => left == right && left_delay == right_delay,
        (ProductAction::FreeDelays(left), ProductAction::FreeDelays(right)) => left == right,
        _ => false,
    }
}

pub(super) fn policy_iteration(
    graph: &Graph<'_>,
    fixed: &[Option<Q>],
    objective: UnboundedObjective,
    mut policy: Vec<Option<usize>>,
    budget: PolicyBudget,
    item: &ItemExec<'_>,
) -> Result<PolicySolution, UnboundedError> {
    let PolicyBudget {
        max_iterations,
        max_rational_bits,
        dense,
    } = budget;
    let count = graph.product.states.len();
    if graph.product.kind == ProductKind::Mdp && max_iterations == 0 {
        return Err(UnboundedError::MaxPolicyIterations);
    }
    let mut iterations = 0;
    loop {
        let values = evaluate_policy(graph, fixed, &policy, dense, item)?;
        if values
            .iter()
            .any(|value| value.max_part_bits() > max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        let mut improved = false;
        for state in graph.product.ids() {
            let i = state.index();
            if fixed[i].is_some() {
                continue;
            }
            let choices = &graph.choices[i];
            let mut best = policy[i].ok_or(UnboundedError::MissingAction)?;
            let mut best_value = choice_value(&choices[best], &values, item)?;
            if best_value.max_part_bits() > max_rational_bits {
                return Err(UnboundedError::MaxRationalBits);
            }
            for (choice_index, choice) in choices.iter().enumerate() {
                let value = choice_value(choice, &values, item)?;
                if value.max_part_bits() > max_rational_bits {
                    return Err(UnboundedError::MaxRationalBits);
                }
                let better = match objective {
                    UnboundedObjective::Min => item.lt(&value, &best_value)?,
                    UnboundedObjective::Max => item.gt(&value, &best_value)?,
                };
                if better {
                    best = choice_index;
                    best_value = value;
                }
            }
            if policy[i] != Some(best) {
                policy[i] = Some(best);
                improved = true;
            }
        }
        if !improved {
            return Ok((values, policy, iterations));
        }
        if iterations >= max_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        iterations += 1;
        if iterations
            > u64::try_from(count)
                .unwrap_or(u64::MAX)
                .saturating_mul(1_000_000)
        {
            return Err(UnboundedError::MaxPolicyIterations);
        }
    }
}

#[implements("FR-198-AC-2")]
#[allow(
    clippy::too_many_arguments,
    reason = "Policy iteration takes the graph, the fixed states, the objective and the item together."
)]
fn policy_iteration_reward(
    graph: &Graph<'_>,
    fixed: &[Option<Q>],
    target: &[bool],
    infinite: &[bool],
    objective: RewardObjective<'_>,
    limits: PolicyBudget,
    mut policy: Vec<Option<usize>>,
    item: &ItemExec<'_>,
) -> Result<RewardPolicySolution, UnboundedError> {
    let RewardObjective { reward, objective } = objective;
    let count = graph.product.states.len();
    if graph.product.kind == ProductKind::Mdp && limits.max_iterations == 0 {
        return Err(UnboundedError::MaxPolicyIterations);
    }
    let mut iterations = 0;
    loop {
        let values = evaluate_reward_policy(
            graph,
            fixed,
            target,
            infinite,
            reward,
            &policy,
            limits.dense,
            item,
        )?;
        if values.iter().any(|value| match value {
            ExtRational::Finite(value) => value.max_part_bits() > limits.max_rational_bits,
            ExtRational::PlusInfinity => false,
        }) {
            return Err(UnboundedError::MaxRationalBits);
        }
        let mut improved = false;
        for state in graph.product.ids() {
            let i = state.index();
            if fixed[i].is_some() {
                continue;
            }
            let choices = &graph.choices[i];
            let mut best = policy[i].ok_or(UnboundedError::MissingAction)?;
            let mut best_value =
                reward_choice_value(&choices[best], &values, target, reward, item)?;
            if let ExtRational::Finite(value) = &best_value {
                if value.max_part_bits() > limits.max_rational_bits {
                    return Err(UnboundedError::MaxRationalBits);
                }
            }
            for (choice_index, choice) in choices.iter().enumerate() {
                let value = reward_choice_value(choice, &values, target, reward, item)?;
                if let ExtRational::Finite(value) = &value {
                    if value.max_part_bits() > limits.max_rational_bits {
                        return Err(UnboundedError::MaxRationalBits);
                    }
                }
                let ordering = compare_ext_rational(&value, &best_value, item)?;
                let better = match objective {
                    UnboundedObjective::Min => ordering.is_lt(),
                    UnboundedObjective::Max => ordering.is_gt(),
                };
                if better {
                    best = choice_index;
                    best_value = value;
                }
            }
            if policy[i] != Some(best) {
                policy[i] = Some(best);
                improved = true;
            }
        }
        if !improved {
            return Ok((values, policy, iterations));
        }
        if iterations >= limits.max_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        iterations += 1;
        if iterations
            > u64::try_from(count)
                .unwrap_or(u64::MAX)
                .saturating_mul(1_000_000)
        {
            return Err(UnboundedError::MaxPolicyIterations);
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn evaluate_reward_policy(
    graph: &Graph<'_>,
    fixed: &[Option<Q>],
    target: &[bool],
    infinite: &[bool],
    reward: &str,
    policy: &[Option<usize>],
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Vec<ExtRational>, UnboundedError> {
    let policy_infinite = policy_infinite_states(graph, target, infinite, policy, item)?;
    let zero = item.zero()?;
    let boundary = fixed.iter().zip(&policy_infinite).map(|(value, infinite)| {
        if *infinite {
            Some(zero.clone())
        } else {
            value.clone()
        }
    });
    let values = solve_policy_components(graph, boundary, policy, Some(reward), dense, item)?;
    Ok(values
        .into_iter()
        .zip(policy_infinite)
        .map(|(value, infinite)| {
            if infinite {
                ExtRational::PlusInfinity
            } else {
                ExtRational::Finite(value)
            }
        })
        .collect())
}

fn policy_infinite_states(
    graph: &Graph<'_>,
    target: &[bool],
    globally_infinite: &[bool],
    policy: &[Option<usize>],
    item: &ItemExec<'_>,
) -> Result<Vec<bool>, UnboundedError> {
    let count = graph.product.states.len();
    let members = (0..count)
        .filter(|state| !target[*state])
        .collect::<std::collections::BTreeSet<_>>();
    let mut adjacency = vec![Vec::new(); count];
    for state in members.iter().copied() {
        let Some(choice_index) = policy[state] else {
            continue;
        };
        let choice = graph.choices[state]
            .get(choice_index)
            .ok_or(UnboundedError::MissingAction)?;
        for edge in &choice.edges {
            if !target[edge.to.index()] {
                adjacency[state].push(edge.to.index());
            }
        }
    }

    let mut infinite = globally_infinite.to_vec();
    for component in restricted_scc(&members, &adjacency, item)? {
        let component_members = component
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        let is_non_target_bottom = component.iter().all(|state| {
            let Some(choice_index) = policy[*state] else {
                return false;
            };
            graph.choices[*state][choice_index]
                .edges
                .iter()
                .all(|edge| component_members.contains(&edge.to.index()))
        });
        if is_non_target_bottom {
            for state in component {
                infinite[state] = true;
            }
        }
    }

    loop {
        let mut changed = false;
        for state in members.iter().copied() {
            if infinite[state] {
                continue;
            }
            let Some(choice_index) = policy[state] else {
                continue;
            };
            if graph.choices[state][choice_index]
                .edges
                .iter()
                .any(|edge| infinite[edge.to.index()])
            {
                infinite[state] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Ok(infinite)
}

fn reward_choice_value(
    choice: &Choice<'_>,
    values: &[ExtRational],
    target: &[bool],
    reward: &str,
    item: &ItemExec<'_>,
) -> Result<ExtRational, UnboundedError> {
    let zero = item.zero()?;
    let mut total = zero.clone();
    for edge in &choice.edges {
        let continuation = if target[edge.to.index()] {
            ExtRational::Finite(zero.clone())
        } else {
            values[edge.to.index()].clone()
        };
        match continuation {
            ExtRational::Finite(continuation) => {
                let earned = reward_value(edge, reward, item)?;
                let paid = item.add(&earned, &continuation)?;
                let term = item.mul(&edge.probability, &paid)?;
                total = item.add(&total, &term)?;
            }
            ExtRational::PlusInfinity => return Ok(ExtRational::PlusInfinity),
        }
    }
    Ok(ExtRational::Finite(total))
}

fn compare_ext_rational(
    left: &ExtRational,
    right: &ExtRational,
    item: &ItemExec<'_>,
) -> Result<std::cmp::Ordering, UnboundedError> {
    Ok(match (left, right) {
        (ExtRational::Finite(left), ExtRational::Finite(right)) => item.cmp(left, right)?,
        (ExtRational::Finite(_), ExtRational::PlusInfinity) => std::cmp::Ordering::Less,
        (ExtRational::PlusInfinity, ExtRational::Finite(_)) => std::cmp::Ordering::Greater,
        (ExtRational::PlusInfinity, ExtRational::PlusInfinity) => std::cmp::Ordering::Equal,
    })
}

fn evaluate_policy(
    graph: &Graph<'_>,
    fixed: &[Option<Q>],
    policy: &[Option<usize>],
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Vec<Q>, UnboundedError> {
    solve_policy_components(graph, fixed.iter().cloned(), policy, None, dense, item)
}

/// Evaluate a selected action per state. The condensation order makes all
/// external continuations known before a component is solved. Acyclic rows
/// need one substitution, while a residual cycle needs its own exact system.
#[implements("FR-198-AC-2", "FR-198-AC-3", "FR-203-AC-28")]
fn solve_policy_components(
    graph: &Graph<'_>,
    boundary: impl ExactSizeIterator<Item = Option<Q>>,
    policy: &[Option<usize>],
    reward: Option<&str>,
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Vec<Q>, UnboundedError> {
    #[cfg(feature = "test-support")]
    let _solving = SolveScope::enter();
    let count = graph.choices.len();
    if boundary.len() != count || policy.len() != count {
        return Err(UnboundedError::InvalidState);
    }
    // The boundary and solved values live alongside the selected rows and
    // local indices throughout the component walk.
    let bytes = count
        .checked_mul(
            std::mem::size_of::<Option<Q>>()
                + std::mem::size_of::<Option<&Choice<'_>>>()
                + std::mem::size_of::<usize>(),
        )
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(UnboundedError::MaxWorkingBytes)?;
    let dense = Dense {
        max_bytes: dense
            .max_bytes
            .checked_sub(bytes)
            .ok_or(UnboundedError::MaxWorkingBytes)?,
        ..dense
    };
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| UnboundedError::MaxWorkingBytes)?;
    values.extend(boundary);
    let mut selected = Vec::new();
    selected
        .try_reserve_exact(count)
        .map_err(|_| UnboundedError::MaxWorkingBytes)?;
    for (state, choices) in graph.choices.iter().enumerate() {
        poll(item)?;
        let choice = if values[state].is_some() {
            None
        } else {
            let action = policy[state].ok_or(UnboundedError::MissingAction)?;
            Some(choices.get(action).ok_or(UnboundedError::MissingAction)?)
        };
        selected.push(choice);
    }
    let groups = fsl_engine_kernel::model_check::scc::try_component_groups(
        count,
        |state, next| Some(selected[state]?.edges.get(next)?.to.index()),
        &mut || poll(item),
    )?;
    let mut local = Vec::new();
    local
        .try_reserve_exact(count)
        .map_err(|_| UnboundedError::MaxWorkingBytes)?;
    local.resize(count, usize::MAX);
    let one = item.one()?;
    for group in groups.into_iter().rev() {
        if let [state] = group.as_slice() {
            let Some(choice) = selected[*state] else {
                continue;
            };
            if choice.edges.iter().all(|edge| edge.to.index() != *state) {
                values[*state] = Some(substitute_policy_row(choice, &values, reward, dense, item)?);
                continue;
            }
        }
        for (index, state) in group.iter().copied().enumerate() {
            local[state] = index;
        }
        let mut system = SparseSystem::new(group.len(), dense, item)?;
        for (row, state) in group.iter().copied().enumerate() {
            system.update(row, row, &one, false, None, item)?;
            let choice = selected[state].ok_or(UnboundedError::MissingAction)?;
            for edge in &choice.edges {
                poll(item)?;
                let destination = edge.to.index();
                let column = local[destination];
                if column != usize::MAX {
                    system.update(row, column, &edge.probability, true, None, item)?;
                } else {
                    let value = values[destination]
                        .as_ref()
                        .ok_or(UnboundedError::InvalidState)?;
                    let term = item.mul(&edge.probability, value)?;
                    system.add_rhs(row, &term, item)?;
                }
                if let Some(reward) = reward {
                    let earned = reward_value(edge, reward, item)?;
                    let term = item.mul(&edge.probability, &earned)?;
                    system.add_rhs(row, &term, item)?;
                }
            }
        }
        for (state, value) in group.into_iter().zip(solve_sparse(system, item)?) {
            local[state] = usize::MAX;
            values[state] = Some(value);
        }
    }
    values
        .into_iter()
        .map(|value| value.ok_or(UnboundedError::InvalidState))
        .collect()
}

fn substitute_policy_row(
    choice: &Choice<'_>,
    values: &[Option<Q>],
    reward: Option<&str>,
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Q, UnboundedError> {
    poll(item)?;
    // A single successor therefore carries the entire continuation as-is.
    if reward.is_none() {
        if let [edge] = choice.edges.as_slice() {
            if is_one(&edge.probability) {
                let value = values[edge.to.index()]
                    .as_ref()
                    .ok_or(UnboundedError::InvalidState)?;
                return check_dense_result(dense, value.clone());
            }
        }
    }
    let mut result = item.zero()?;
    for edge in &choice.edges {
        poll(item)?;
        let value = values[edge.to.index()]
            .as_ref()
            .ok_or(UnboundedError::InvalidState)?;
        let term = item.mul(&edge.probability, value)?;
        result = item.add(&result, &term)?;
        if let Some(reward) = reward {
            let earned = reward_value(edge, reward, item)?;
            let term = item.mul(&edge.probability, &earned)?;
            result = item.add(&result, &term)?;
        }
    }
    check_dense_result(dense, result)
}

/// Poll the item's cancellation and deadline without counting a visit.
fn poll(item: &ItemExec<'_>) -> Result<(), UnboundedError> {
    item.poll()
        .map_err(|record| UnboundedError::Stopped(record.into()))
}

/// Solve the augmented system `matrix` by rational Gaussian elimination. Each
/// exact operation applies the caller's value and storage bounds. The dense
/// ceiling is checked on each normalized result, and the item is polled once
/// per eliminated row.
#[implements("FR-203-AC-28", "FR-203-AC-29", "FR-204-AC-45")]
fn solve_linear(
    mut matrix: Vec<Vec<Q>>,
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Vec<Q>, UnboundedError> {
    #[cfg(feature = "test-support")]
    let _solving = SolveScope::enter();
    let size = matrix.len();
    if matrix.iter().any(|row| row.len() != size + 1) {
        return Err(UnboundedError::Singular);
    }
    for row in &matrix {
        poll(item)?;
        if row
            .iter()
            .any(|value| value.max_part_bits() > dense.max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
    }
    let zero = item.zero()?;
    for column in 0..size {
        let pivot_row = (column..size)
            .find(|row| !matrix[*row][column].is_zero())
            .ok_or(UnboundedError::Singular)?;
        matrix.swap(column, pivot_row);
        for row in column + 1..size {
            poll(item)?;
            if matrix[row][column].is_zero() {
                continue;
            }
            let factor = check_dense_result(
                dense,
                item.div(&matrix[row][column], &matrix[column][column])?
                    .ok_or(UnboundedError::Singular)?,
            )?;
            for entry in column + 1..=size {
                if matrix[column][entry].is_zero() {
                    continue;
                }
                let scaled = check_dense_result(dense, item.mul(&factor, &matrix[column][entry])?)?;
                matrix[row][entry] =
                    check_dense_result(dense, item.sub(&matrix[row][entry], &scaled)?)?;
            }
            matrix[row][column] = zero.clone();
        }
    }
    let mut solution = vec![zero; size];
    for row in (0..size).rev() {
        poll(item)?;
        let mut value = matrix[row][size].clone();
        for column in row + 1..size {
            if matrix[row][column].is_zero() {
                continue;
            }
            let product =
                check_dense_result(dense, item.mul(&matrix[row][column], &solution[column])?)?;
            value = check_dense_result(dense, item.sub(&value, &product)?)?;
        }
        solution[row] = check_dense_result(
            dense,
            item.div(&value, &matrix[row][row])?
                .ok_or(UnboundedError::Singular)?,
        )?;
    }
    Ok(solution)
}

/// A sparse augmented policy system. Rows keep sorted `(column, value)`
/// entries so exact elimination has deterministic traversal and can account
/// for fill-in as it appears.
pub(super) struct SparseSystem {
    rows: Vec<Vec<(usize, Q)>>,
    columns: Vec<Vec<usize>>,
    rhs: Vec<Q>,
    dense: Dense,
    base_bytes: usize,
    row_entry_capacity: usize,
    column_entry_capacity: usize,
}

impl SparseSystem {
    pub(super) fn new(size: usize, dense: Dense, item: &ItemExec<'_>) -> Result<Self, UnboundedError> {
        let base = size
            .checked_mul(2 * std::mem::size_of::<Vec<(usize, Q)>>() + 2 * std::mem::size_of::<Q>())
            .ok_or(UnboundedError::MaxWorkingBytes)?;
        if u64::try_from(base).map_or(true, |bytes| bytes > dense.max_bytes) {
            return Err(UnboundedError::MaxWorkingBytes);
        }
        let mut rows = Vec::new();
        rows.try_reserve_exact(size)
            .map_err(|_| UnboundedError::MaxWorkingBytes)?;
        rows.resize_with(size, Vec::new);
        let mut columns = Vec::new();
        columns
            .try_reserve_exact(size)
            .map_err(|_| UnboundedError::MaxWorkingBytes)?;
        columns.resize_with(size, Vec::new);
        let mut rhs = Vec::new();
        rhs.try_reserve_exact(size)
            .map_err(|_| UnboundedError::MaxWorkingBytes)?;
        for _ in 0..size {
            rhs.push(item.zero()?);
        }
        let base_bytes = rows
            .capacity()
            .checked_mul(std::mem::size_of::<Vec<(usize, Q)>>())
            .and_then(|bytes| {
                columns
                    .capacity()
                    .checked_mul(std::mem::size_of::<Vec<usize>>())
                    .and_then(|columns| bytes.checked_add(columns))
            })
            .and_then(|bytes| {
                rhs.capacity()
                    .checked_mul(std::mem::size_of::<Q>())
                    .and_then(|rhs| bytes.checked_add(rhs))
            })
            .and_then(|bytes| {
                size.checked_mul(std::mem::size_of::<Q>())
                    .and_then(|solution| bytes.checked_add(solution))
            })
            .ok_or(UnboundedError::MaxWorkingBytes)?;
        if u64::try_from(base_bytes).map_or(true, |bytes| bytes > dense.max_bytes) {
            return Err(UnboundedError::MaxWorkingBytes);
        }
        Ok(Self {
            rows,
            columns,
            rhs,
            dense,
            base_bytes,
            row_entry_capacity: 0,
            column_entry_capacity: 0,
        })
    }

    fn storage_bytes(&self) -> Result<usize, UnboundedError> {
        self.row_entry_capacity
            .checked_mul(std::mem::size_of::<(usize, Q)>())
            .and_then(|entries| {
                self.column_entry_capacity
                    .checked_mul(std::mem::size_of::<usize>())
                    .and_then(|columns| entries.checked_add(columns))
            })
            .and_then(|entries| self.base_bytes.checked_add(entries))
            .ok_or(UnboundedError::MaxWorkingBytes)
    }

    fn reserve_entry(&mut self, row: usize, column: usize) -> Result<(), UnboundedError> {
        let row_growth = self.rows[row].len() == self.rows[row].capacity();
        let column_growth = self.columns[column].len() == self.columns[column].capacity();
        let predicted = self
            .storage_bytes()?
            .checked_add(if row_growth {
                std::mem::size_of::<(usize, Q)>()
            } else {
                0
            })
            .and_then(|bytes| {
                bytes.checked_add(if column_growth {
                    std::mem::size_of::<usize>()
                } else {
                    0
                })
            })
            .ok_or(UnboundedError::MaxWorkingBytes)?;
        if u64::try_from(predicted).map_or(true, |bytes| bytes > self.dense.max_bytes) {
            return Err(UnboundedError::MaxWorkingBytes);
        }
        if self.rows[row].len() == self.rows[row].capacity() {
            let before = self.rows[row].capacity();
            self.rows[row]
                .try_reserve_exact(1)
                .map_err(|_| UnboundedError::MaxWorkingBytes)?;
            let increase = self.rows[row]
                .capacity()
                .checked_sub(before)
                .ok_or(UnboundedError::MaxWorkingBytes)?;
            self.row_entry_capacity = self
                .row_entry_capacity
                .checked_add(increase)
                .ok_or(UnboundedError::MaxWorkingBytes)?;
        }
        if self.columns[column].len() == self.columns[column].capacity() {
            let before = self.columns[column].capacity();
            self.columns[column]
                .try_reserve_exact(1)
                .map_err(|_| UnboundedError::MaxWorkingBytes)?;
            let increase = self.columns[column]
                .capacity()
                .checked_sub(before)
                .ok_or(UnboundedError::MaxWorkingBytes)?;
            self.column_entry_capacity = self
                .column_entry_capacity
                .checked_add(increase)
                .ok_or(UnboundedError::MaxWorkingBytes)?;
        }
        if u64::try_from(self.storage_bytes()?).map_or(true, |bytes| bytes > self.dense.max_bytes) {
            return Err(UnboundedError::MaxWorkingBytes);
        }
        Ok(())
    }

    fn remove(&mut self, row: usize, column: usize) {
        if let Ok(index) = self.rows[row].binary_search_by_key(&column, |(entry, _)| *entry) {
            self.rows[row].remove(index);
            if let Ok(index) = self.columns[column].binary_search(&row) {
                self.columns[column].remove(index);
            }
        }
    }

    fn swap_rows(&mut self, left: usize, right: usize) {
        if left == right {
            return;
        }
        self.rows.swap(left, right);
        self.rhs.swap(left, right);
        for column in 0..self.columns.len() {
            if self.rows[left]
                .binary_search_by_key(&column, |(entry, _)| *entry)
                .is_err()
                && self.rows[right]
                    .binary_search_by_key(&column, |(entry, _)| *entry)
                    .is_err()
            {
                continue;
            }
            self.remove_column_row(column, left);
            self.remove_column_row(column, right);
            if self.rows[left]
                .binary_search_by_key(&column, |(entry, _)| *entry)
                .is_ok()
            {
                self.insert_column_row(column, left);
            }
            if self.rows[right]
                .binary_search_by_key(&column, |(entry, _)| *entry)
                .is_ok()
            {
                self.insert_column_row(column, right);
            }
        }
    }

    fn remove_column_row(&mut self, column: usize, row: usize) {
        if let Ok(index) = self.columns[column].binary_search(&row) {
            self.columns[column].remove(index);
        }
    }

    fn insert_column_row(&mut self, column: usize, row: usize) {
        if let Err(index) = self.columns[column].binary_search(&row) {
            self.columns[column].insert(index, row);
        }
    }

    pub(super) fn update(
        &mut self,
        row: usize,
        column: usize,
        value: &Q,
        subtract: bool,
        elimination_bound: Option<Dense>,
        item: &ItemExec<'_>,
    ) -> Result<(), UnboundedError> {
        let entries = self.rows.get(row).ok_or(UnboundedError::InvalidState)?;
        let found = entries.binary_search_by_key(&column, |(column, _)| *column);
        let next = match (found, subtract) {
            (Ok(index), true) => item.sub(&entries[index].1, value)?,
            (Ok(index), false) => item.add(&entries[index].1, value)?,
            (Err(_), true) => {
                let zero = item.zero()?;
                item.sub(&zero, value)?
            }
            (Err(_), false) => value.clone(),
        };
        // The solve checks each assembled coefficient. During elimination,
        // every update already belongs to the working system.
        let next = match elimination_bound {
            Some(dense) => check_dense_result(dense, next)?,
            None => next,
        };
        match found {
            Ok(index) if next.is_zero() => {
                self.rows[row].remove(index);
                if let Ok(index) = self.columns[column].binary_search(&row) {
                    self.columns[column].remove(index);
                }
            }
            Ok(index) => self.rows[row][index].1 = next,
            Err(_) if next.is_zero() => {}
            Err(index) => {
                self.reserve_entry(row, column)?;
                self.rows[row].insert(index, (column, next));
                self.insert_column_row(column, row);
            }
        }
        Ok(())
    }

    pub(super) fn add_rhs(
        &mut self,
        row: usize,
        value: &Q,
        item: &ItemExec<'_>,
    ) -> Result<(), UnboundedError> {
        let current = self.rhs.get(row).ok_or(UnboundedError::InvalidState)?;
        self.rhs[row] = item.add(current, value)?;
        Ok(())
    }
}

/// Solve a sparse augmented system by exact Gaussian elimination. The
/// selected policy may contain any supported stochastic row; elimination
/// materializes fill-in only where the exact equations require it.
#[implements("FR-203-AC-28")]
pub(super) fn solve_sparse(
    mut system: SparseSystem,
    item: &ItemExec<'_>,
) -> Result<Vec<Q>, UnboundedError> {
    if system.rows.len() != system.rhs.len() {
        return Err(UnboundedError::Singular);
    }
    let dense = system.dense;
    let size = system.rows.len();
    for (row, rhs) in system.rows.iter().zip(&system.rhs) {
        poll(item)?;
        if rhs.max_part_bits() > dense.max_rational_bits
            || row
                .iter()
                .any(|(_, value)| value.max_part_bits() > dense.max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
    }
    let zero = item.zero()?;
    for column in 0..size {
        let pivot_row = system.columns[column]
            .iter()
            .copied()
            .find(|row| *row >= column)
            .ok_or(UnboundedError::Singular)?;
        system.swap_rows(column, pivot_row);
        let pivot = system.rows[column]
            .binary_search_by_key(&column, |(entry, _)| *entry)
            .ok()
            .map(|index| system.rows[column][index].1.clone())
            .ok_or(UnboundedError::Singular)?;
        let pivot_len = system.rows[column].len();
        let mut row_cursor = system.columns[column].partition_point(|row| *row <= column);
        while let Some(row) = system.columns[column].get(row_cursor).copied() {
            poll(item)?;
            let Ok(index) = system.rows[row].binary_search_by_key(&column, |(entry, _)| *entry)
            else {
                row_cursor += 1;
                continue;
            };
            let factor = check_dense_result(
                dense,
                item.div(&system.rows[row][index].1, &pivot)?
                    .ok_or(UnboundedError::Singular)?,
            )?;
            for entry in 0..pivot_len {
                let (target_column, pivot_value) = system.rows[column][entry].clone();
                if target_column <= column {
                    continue;
                }
                let scaled = check_dense_result(dense, item.mul(&factor, &pivot_value)?)?;
                system.update(row, target_column, &scaled, true, Some(dense), item)?;
            }
            let scaled_rhs = check_dense_result(dense, item.mul(&factor, &system.rhs[column])?)?;
            system.rhs[row] = check_dense_result(dense, item.sub(&system.rhs[row], &scaled_rhs)?)?;
            system.remove(row, column);
        }
    }
    let mut solution = vec![zero; size];
    for row in (0..size).rev() {
        poll(item)?;
        let mut value = system.rhs[row].clone();
        for (column, coefficient) in system.rows[row].iter().filter(|(column, _)| *column > row) {
            let product = check_dense_result(dense, item.mul(coefficient, &solution[*column])?)?;
            value = check_dense_result(dense, item.sub(&value, &product)?)?;
        }
        let diagonal = system.rows[row]
            .binary_search_by_key(&row, |(column, _)| *column)
            .ok()
            .map(|index| system.rows[row][index].1.clone())
            .ok_or(UnboundedError::Singular)?;
        solution[row] = check_dense_result(
            dense,
            item.div(&value, &diagonal)?
                .ok_or(UnboundedError::Singular)?,
        )?;
    }
    Ok(solution)
}

fn check_dense_result(dense: Dense, value: Q) -> Result<Q, UnboundedError> {
    if value.max_part_bits() > dense.max_rational_bits {
        Err(UnboundedError::MaxRationalBits)
    } else {
        Ok(value)
    }
}

#[cfg(feature = "test-support")]
thread_local! {
    static SOLVING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether this thread is evaluating an exact numerical system.
#[cfg(feature = "test-support")]
pub fn solving_exact_equations() -> bool {
    SOLVING.with(std::cell::Cell::get)
}

#[cfg(feature = "test-support")]
struct SolveScope(bool);

#[cfg(feature = "test-support")]
impl SolveScope {
    fn enter() -> Self {
        Self(SOLVING.with(|solving| solving.replace(true)))
    }
}

#[cfg(feature = "test-support")]
impl Drop for SolveScope {
    fn drop(&mut self) {
        SOLVING.with(|solving| solving.set(self.0));
    }
}

#[implements("FR-198-AC-2", "FR-201-AC-5")]
pub(super) fn choice_value(
    choice: &Choice<'_>,
    values: &[Q],
    item: &ItemExec<'_>,
) -> Result<Q, UnboundedError> {
    if let [edge] = choice.edges.as_slice() {
        if is_one(&edge.probability) {
            return values
                .get(edge.to.index())
                .cloned()
                .ok_or(UnboundedError::InvalidState);
        }
    }
    let mut sum = item.zero()?;
    for edge in &choice.edges {
        let value = values
            .get(edge.to.index())
            .ok_or(UnboundedError::InvalidState)?;
        let term = item.mul(&edge.probability, value)?;
        sum = item.add(&sum, &term)?;
    }
    Ok(sum)
}

/// The lower and upper value of every state before a Bellman sweep.
#[derive(Clone, Copy)]
struct IntervalState<'a> {
    lower: &'a [Q],
    upper: &'a [Q],
}

fn interval_sweep(
    graph: &Graph<'_>,
    fixed: &[Option<Q>],
    state: IntervalState<'_>,
    objective: UnboundedObjective,
    precision: u32,
    mecs: &[Vec<usize>],
    item: &ItemExec<'_>,
) -> Result<IntervalStep, UnboundedError> {
    let IntervalState { lower, upper } = state;
    let mut next_lower = lower.to_vec();
    let mut next_upper = upper.to_vec();
    let mut policy = vec![None; lower.len()];
    for state in graph.product.ids() {
        let index = state.index();
        if fixed[index].is_some() || mecs.iter().any(|component| component.contains(&index)) {
            continue;
        }
        let choices = &graph.choices[index];
        if choices.is_empty() {
            return Err(UnboundedError::MissingAction);
        }
        let mut lower_values = Vec::with_capacity(choices.len());
        let mut upper_values = Vec::with_capacity(choices.len());
        for choice in choices {
            lower_values.push(choice_value(choice, lower, item)?);
            upper_values.push(choice_value(choice, upper, item)?);
        }
        let selected_lower = select_value(&lower_values, objective, item)?;
        let selected_upper = select_value(&upper_values, objective, item)?;
        next_lower[index] = round_rational(&selected_lower, precision, false, item)?;
        next_upper[index] = round_rational(&selected_upper, precision, true, item)?;
        let witness_values = match objective {
            UnboundedObjective::Max => &upper_values,
            UnboundedObjective::Min => &lower_values,
        };
        policy[index] = select_index(witness_values, objective, item)?;
    }
    if objective == UnboundedObjective::Max {
        for component in mecs {
            let member = component
                .iter()
                .copied()
                .collect::<std::collections::BTreeSet<_>>();
            let mut macro_value: Option<&Q> = None;
            for value in component.iter().filter_map(|state| upper.get(*state)) {
                let replace = match macro_value {
                    None => true,
                    Some(current) => item.gt(value, current)?,
                };
                if replace {
                    macro_value = Some(value);
                }
            }
            let macro_value = match macro_value {
                Some(value) => value.clone(),
                None => item.one()?,
            };
            let mut best: Option<(usize, usize, Q)> = None;
            for state in component {
                let state_choices = &graph.choices[*state];
                let lower_action_values = state_choices
                    .iter()
                    .map(|choice| choice_value(choice, lower, item))
                    .collect::<Result<Vec<_>, _>>()?;
                let selected = select_value(&lower_action_values, objective, item)?;
                next_lower[*state] = round_rational(&selected, precision, false, item)?;
                for (choice_index, choice) in graph.choices[*state].iter().enumerate() {
                    if choice
                        .edges
                        .iter()
                        .all(|edge| member.contains(&edge.to.index()))
                    {
                        continue;
                    }
                    let mut value = item.zero()?;
                    for edge in &choice.edges {
                        let continuation = if member.contains(&edge.to.index()) {
                            &macro_value
                        } else {
                            upper
                                .get(edge.to.index())
                                .ok_or(UnboundedError::InvalidState)?
                        };
                        let term = item.mul(&edge.probability, continuation)?;
                        value = item.add(&value, &term)?;
                    }
                    let replace = match best.as_ref() {
                        None => true,
                        Some((_, _, current)) => item.gt(&value, current)?,
                    };
                    if replace {
                        best = Some((*state, choice_index, value));
                    }
                }
            }
            if let Some((owner, owner_choice, best_value)) = best {
                let collapsed = round_rational(&best_value, precision, true, item)?;
                for state in component {
                    next_upper[*state] = collapsed.clone();
                }
                expand_one_mec_policy(graph, component, owner, owner_choice, &mut policy, item)?;
            }
        }
    }
    Ok((next_lower, next_upper, policy))
}

fn select_value(
    values: &[Q],
    objective: UnboundedObjective,
    item: &ItemExec<'_>,
) -> Result<Q, UnboundedError> {
    match select_index(values, objective, item)? {
        Some(index) => Ok(values[index].clone()),
        None => Ok(item.zero()?),
    }
}

fn select_index(
    values: &[Q],
    objective: UnboundedObjective,
    item: &ItemExec<'_>,
) -> Result<Option<usize>, UnboundedError> {
    let mut selected: Option<usize> = None;
    for (index, value) in values.iter().enumerate() {
        let replace = match selected {
            None => true,
            Some(current) => match objective {
                UnboundedObjective::Min => item.lt(value, &values[current])?,
                UnboundedObjective::Max => item.gt(value, &values[current])?,
            },
        };
        if replace {
            selected = Some(index);
        }
    }
    Ok(selected)
}

/// `value` rounded to a multiple of `2^-precision`, outward when `upward`.
fn round_dyadic(
    value: &Rational,
    precision: u32,
    upward: bool,
    item: &ItemExec<'_>,
) -> Result<super::Dyadic, UnboundedError> {
    Ok(super::finite_horizon::round(
        value, precision, upward, item,
    )?)
}

fn round_rational(
    value: &Rational,
    precision: u32,
    upward: bool,
    item: &ItemExec<'_>,
) -> Result<Q, UnboundedError> {
    Ok(round_dyadic(value, precision, upward, item)?.rational(item)?)
}

fn round_all(
    values: &[Q],
    precision: u32,
    upward: bool,
    item: &ItemExec<'_>,
) -> Result<Vec<super::Dyadic>, UnboundedError> {
    values
        .iter()
        .map(|value| round_dyadic(value, precision, upward, item))
        .collect()
}

fn initial_intervals_decide(
    product: &ProbProduct,
    lower: &[Q],
    upper: &[Q],
    threshold: &Rational,
    item: &ItemExec<'_>,
) -> Result<bool, UnboundedError> {
    let initial = product
        .initial
        .iter()
        .map(|(_, _, state)| state.index())
        .collect::<Vec<_>>();
    let indices: Vec<usize> = if initial.is_empty() {
        (0..lower.len()).collect()
    } else {
        initial
    };
    for index in indices {
        let Some((low, high)) = lower.get(index).zip(upper.get(index)) else {
            return Ok(false);
        };
        if !(item.lt(threshold, low)? || item.gt(threshold, high)?) {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn reward_value(
    edge: &ProbEdge,
    reward: &str,
    item: &ItemExec<'_>,
) -> Result<Q, UnboundedError> {
    let value = edge
        .rewards
        .iter()
        .find(|(name, _)| name.as_str() == reward)
        .map(|(_, value)| value);
    let Some(value) = value else {
        return Ok(item.zero()?);
    };
    match value {
        Value::Integer(value) => Ok(item.from_integer(value)?),
        Value::Quantity(value) => Ok(item.copy(value.magnitude())?),
        _ => Err(UnboundedError::MissingReward),
    }
}

/// Whether `value` is exactly one.
fn is_one(value: &Rational) -> bool {
    let one = Integer::from(1_i64);
    *value.numerator() == one && *value.denominator() == one
}

/// The strongly connected components of the untimed product, from the one
/// shared SCC kernel (FR-196: untimed EN-5 reuses its decomposition).
fn graph_components(graph: &Graph<'_>) -> Vec<Vec<usize>> {
    let mut adjacency = vec![Vec::new(); graph.product.states.len()];
    for (from, choices) in graph.choices.iter().enumerate() {
        for edge in choices.iter().flat_map(|choice| &choice.edges) {
            adjacency[from].push(edge.to.index());
        }
    }
    fsl_engine_kernel::model_check::scc::component_groups(adjacency.len(), |node, next| {
        adjacency[node].get(next).copied()
    })
}

pub(super) fn maximal_end_components(
    graph: &Graph<'_>,
    item: &ItemExec<'_>,
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    maximal_end_components_from(
        graph,
        (0..graph.product.states.len()).collect::<std::collections::BTreeSet<_>>(),
        item,
    )
}

/// Admit one state or edge visit of a refinement pass against the item-wide count.
pub(crate) fn charge_refinement_work(item: &ItemExec<'_>) -> Result<(), UnboundedError> {
    item.visit()
        .map_err(|record| UnboundedError::Stopped(record.into()))
}

#[implements("FR-1041-AC-6")]
pub(super) fn maximal_end_components_from(
    graph: &Graph<'_>,
    initial: std::collections::BTreeSet<usize>,
    item: &ItemExec<'_>,
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    let mut pending = vec![initial];
    let mut result = Vec::new();
    while let Some(mut candidate) = pending.pop() {
        charge_refinement_work(item)?;
        loop {
            let mut retained = std::collections::BTreeSet::new();
            for state in candidate.iter().copied() {
                charge_refinement_work(item)?;
                let mut closed = false;
                for choice in &graph.choices[state] {
                    charge_refinement_work(item)?;
                    let mut internal = true;
                    for edge in &choice.edges {
                        charge_refinement_work(item)?;
                        internal &= candidate.contains(&edge.to.index());
                    }
                    closed |= internal;
                }
                if closed {
                    retained.insert(state);
                }
            }
            if retained == candidate {
                break;
            }
            candidate = retained;
            if candidate.is_empty() {
                break;
            }
        }
        if candidate.is_empty() {
            continue;
        }
        let mut adjacency = vec![Vec::new(); graph.product.states.len()];
        for state in candidate.iter().copied() {
            charge_refinement_work(item)?;
            for choice in &graph.choices[state] {
                charge_refinement_work(item)?;
                let mut internal = true;
                for edge in &choice.edges {
                    charge_refinement_work(item)?;
                    internal &= candidate.contains(&edge.to.index());
                }
                if internal {
                    for edge in &choice.edges {
                        charge_refinement_work(item)?;
                        let target = edge.to.index();
                        adjacency[state].push(target);
                    }
                }
            }
        }
        let components = restricted_scc(&candidate, &adjacency, item)?;
        if components.len() == 1 && components[0].len() == candidate.len() {
            result.push(
                components
                    .into_iter()
                    .next()
                    .ok_or(UnboundedError::InvalidState)?,
            );
        } else {
            pending.extend(
                components
                    .into_iter()
                    .map(|component| component.into_iter().collect()),
            );
        }
    }
    result.sort_by_key(|component| component.iter().min().copied().unwrap_or(usize::MAX));
    Ok(result)
}

struct FractionPolicy {
    rho: Q,
    numerator: Q,
    denominator: Q,
    choices: Vec<Option<usize>>,
    recurrent: Vec<usize>,
    rewards: Vec<Q>,
    weights: Vec<Q>,
}

fn fraction_policy_bytes(candidate: &FractionPolicy) -> Option<u64> {
    let mut bytes = std::mem::size_of::<FractionPolicy>()
        .checked_add(
            candidate
                .choices
                .len()
                .checked_mul(std::mem::size_of::<Option<usize>>())?,
        )?
        .checked_add(
            candidate
                .recurrent
                .len()
                .checked_mul(std::mem::size_of::<usize>())?,
        )?
        .checked_add(
            candidate
                .rewards
                .len()
                .checked_add(candidate.weights.len())?
                .checked_mul(std::mem::size_of::<Q>())?,
        )?;
    for value in [&candidate.rho, &candidate.numerator, &candidate.denominator]
        .into_iter()
        .chain(candidate.rewards.iter())
        .chain(candidate.weights.iter())
    {
        let heap = value
            .numerator()
            .magnitude_bits()
            .saturating_add(value.denominator().magnitude_bits())
            .div_ceil(8);
        bytes = bytes.checked_add(usize::try_from(heap).ok()?)?;
    }
    u64::try_from(bytes).ok()
}

#[implements("FR-199-AC-2", "FR-199-AC-6", "FR-203-AC-29", "FR-204-AC-41")]
#[implements("FR-199-AC-9", "FR-199-AC-10")]
pub(super) fn optimize_mec_fraction(
    graph: &Graph<'_>,
    component: &[usize],
    predicate: &[bool],
    fraction: FractionObjective<'_>,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<MecOptimization, UnboundedError> {
    let FractionObjective { weight, objective } = fraction;
    let zero = item.zero()?;
    let one = item.one()?;
    let limit = limits.max_policy_iterations;
    let max_rational_bits = limits.max_rational_bits;
    if limit == 0 && !matches!(weight, FractionWeight::Elapsed) {
        return Err(UnboundedError::MaxPolicyIterations);
    }
    let members = component
        .iter()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    let internal = component
        .iter()
        .map(|state| {
            let actions = graph.choices[*state]
                .iter()
                .enumerate()
                .filter_map(|(index, choice)| {
                    choice
                        .edges
                        .iter()
                        .all(|edge| members.contains(&edge.to.index()))
                        .then_some(index)
                })
                .collect::<Vec<_>>();
            (!actions.is_empty())
                .then_some(actions)
                .ok_or(UnboundedError::MissingAction)
        })
        .collect::<Result<Vec<_>, _>>()?;
    if matches!(weight, FractionWeight::Elapsed) {
        let mut positive = false;
        for (local, state) in component.iter().copied().enumerate() {
            for action in &internal[local] {
                for edge in &graph.choices[state][*action].edges {
                    charge_refinement_work(item)?;
                    positive |= !edge.probability.is_zero() && !weight.at(edge, item)?.is_zero();
                }
            }
        }
        if !positive {
            return Err(UnboundedError::ZeroWeightComponent);
        }
        if limit == 0 {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        // If every positive residence has the same letter, the ratio is
        // fixed regardless of the number of transparent zero-time choices.
        // Route to a positive internal edge rather than enumerating all
        // policies of those dispatch and observation states.
        let mut letter = None;
        let mut progress = None;
        let mut constant = true;
        for (local, state) in component.iter().copied().enumerate() {
            for action in &internal[local] {
                for edge in &graph.choices[state][*action].edges {
                    charge_refinement_work(item)?;
                    if weight.at(edge, item)?.is_zero() {
                        continue;
                    }
                    if letter.is_some_and(|letter| letter != predicate[state]) {
                        constant = false;
                    }
                    letter = Some(predicate[state]);
                    progress.get_or_insert((state, *action));
                }
            }
        }
        if constant {
            let (owner, action) = progress.ok_or(UnboundedError::ZeroWeightComponent)?;
            let mut policy = vec![None; graph.product.states.len()];
            policy[owner] = Some(action);
            route_within_component(graph, component, &[owner], &mut policy, item)?;
            return Ok((
                if letter == Some(true) {
                    one
                } else {
                    zero.clone()
                },
                policy,
                vec![zero; component.len()],
                1,
            ));
        }
    }
    // A zero weighted denominator is a property of a recurrent component,
    // not of one arbitrarily selected policy. Detect the case before policy
    // enumeration so every policy in an all-zero MEC uses the unweighted
    // occupancy objective. This also lets the policy search compare choices
    // whose induced chain has multiple recurrent classes.
    let unweighted_component = if let FractionWeight::Reward(name) = weight {
        let mut has_internal_edge = false;
        let mut all_zero = true;
        for (local, state) in component.iter().copied().enumerate() {
            for action in &internal[local] {
                let choice = graph.choices[state]
                    .get(*action)
                    .ok_or(UnboundedError::MissingAction)?;
                for edge in &choice.edges {
                    has_internal_edge = true;
                    if !reward_value(edge, name, item)?.is_zero() {
                        all_zero = false;
                    }
                }
            }
        }
        has_internal_edge && all_zero
    } else {
        false
    };
    let (candidates, examined) = enumerate_fraction_policies(
        graph,
        component,
        predicate,
        fraction,
        limits,
        item,
        &internal,
        unweighted_component,
    )?;

    if candidates.is_empty() {
        return Err(if matches!(weight, FractionWeight::Elapsed) {
            UnboundedError::InvalidState
        } else {
            UnboundedError::ZeroWeightComponent
        });
    }
    if matches!(weight, FractionWeight::Elapsed) {
        let candidate = &candidates[0];
        let rho = candidate.rho.clone();
        // The selected positive unichain already supplies a sharp policy.
        // Its exact potential can avoid active-basis enumeration, provided
        // it satisfies every original action inequality. A failing
        // potential retains the complete search below.
        let bias = component_bias(
            graph,
            component,
            &candidate.rewards,
            &candidate.weights,
            &rho,
            &candidate.choices,
            candidate.recurrent[0],
            Dense::new(limits),
            item,
        )?;
        if bias
            .iter()
            .any(|value| value.max_part_bits() > max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        if fraction_bias_holds(
            graph,
            component,
            predicate,
            &internal,
            &rho,
            &bias,
            &candidate.choices,
            objective,
            FractionWeight::Elapsed,
            limits,
            item,
        )? {
            return Ok((rho, candidate.choices.clone(), bias, examined));
        }
        let (policy, bias, examined) = fraction_bias(
            graph,
            component,
            predicate,
            &internal,
            &rho,
            objective,
            limits,
            item,
            examined,
            FractionWeight::Elapsed,
        )?;
        return Ok((rho, policy, bias, examined));
    }
    let mut rho = candidates[0].rho.clone();
    let mut rounds = 0_u64;
    loop {
        charge_refinement_work(item)?;
        let mut best: Option<(&FractionPolicy, Q)> = None;
        for candidate in &candidates {
            let scaled = item.mul(&rho, &candidate.denominator)?;
            let gain = item.sub(&candidate.numerator, &scaled)?;
            let replace = match best.as_ref() {
                None => true,
                Some((_, current)) => match objective {
                    UnboundedObjective::Min => item.lt(&gain, current)?,
                    UnboundedObjective::Max => item.gt(&gain, current)?,
                },
            };
            if replace {
                best = Some((candidate, gain));
            }
        }
        let (candidate, gain) = best.ok_or(UnboundedError::ZeroWeightComponent)?;
        if gain.is_zero() {
            let bias = component_bias(
                graph,
                component,
                &candidate.rewards,
                &candidate.weights,
                &candidate.rho,
                &candidate.choices,
                candidate.recurrent[0],
                Dense::new(limits),
                item,
            )?;
            let linear_weight = if unweighted_component {
                FractionWeight::Positions
            } else {
                weight
            };
            // A mixed zero/positive reward objective additionally uses
            // FR-411's recurrent fallback classification. It is not the
            // elapsed objective's positive-progress linear functional.
            if !fraction_bias_holds(
                graph,
                component,
                predicate,
                &internal,
                &candidate.rho,
                &bias,
                &candidate.choices,
                objective,
                linear_weight,
                limits,
                item,
            )? {
                let (policy, bias, rounds) = fraction_bias(
                    graph,
                    component,
                    predicate,
                    &internal,
                    &candidate.rho,
                    objective,
                    limits,
                    item,
                    examined.saturating_add(rounds),
                    linear_weight,
                )?;
                let mut policy = policy;
                for state in &candidate.recurrent {
                    charge_refinement_work(item)?;
                    policy[*state] = candidate.choices[*state];
                }
                return Ok((candidate.rho.clone(), policy, bias, rounds));
            }
            return Ok((
                candidate.rho.clone(),
                candidate.choices.clone(),
                bias,
                rounds,
            ));
        }
        if rounds.saturating_add(examined) >= limit {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        rho = candidate.rho.clone();
        rounds += 1;
    }
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-199-AC-2", "FR-199-AC-6", "FR-204-AC-41")]
fn fraction_bias_holds(
    graph: &Graph<'_>,
    component: &[usize],
    predicate: &[bool],
    internal: &[Vec<usize>],
    rho: &Rational,
    bias: &[Q],
    policy: &[Option<usize>],
    objective: UnboundedObjective,
    weight: FractionWeight<'_>,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<bool, UnboundedError> {
    let mut local_of = vec![None; graph.product.states.len()];
    for (local, state) in component.iter().copied().enumerate() {
        local_of[state] = Some(local);
    }
    for (local, state) in component.iter().copied().enumerate() {
        for action in &internal[local] {
            charge_refinement_work(item)?;
            let rate = excess_rate(predicate[state], rho, item)?;
            let right = action_bias(
                &graph.choices[state][*action],
                &local_of,
                &rate,
                bias,
                weight,
                limits,
                item,
            )?;
            let own = &bias[local];
            if match objective {
                UnboundedObjective::Max => item.lt(own, &right)?,
                UnboundedObjective::Min => item.gt(own, &right)?,
            } || policy[state] == Some(*action) && *own != right
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `holds` as one or zero, less `rho`: a state's rate over the ratio.
fn excess_rate(holds: bool, rho: &Rational, item: &ItemExec<'_>) -> Result<Q, UnboundedError> {
    let level = if holds { item.one()? } else { item.zero()? };
    Ok(item.sub(&level, rho)?)
}

/// The expected `rate * weight + bias` of `choice`'s edges: the right side of
/// its gain-bias equation. Every partial sum is admitted against the item's
/// `max_rational_bits`.
fn action_bias(
    choice: &Choice<'_>,
    local_of: &[Option<usize>],
    rate: &Rational,
    bias: &[Q],
    weight: FractionWeight<'_>,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<Q, UnboundedError> {
    let mut right = item.zero()?;
    for edge in &choice.edges {
        charge_refinement_work(item)?;
        let target = local_of[edge.to.index()].ok_or(UnboundedError::InvalidState)?;
        let span = weight.at(edge, item)?;
        let earned = item.mul(rate, &span)?;
        let total = item.add(&earned, &bias[target])?;
        let term = item.mul(&edge.probability, &total)?;
        right = item.add(&right, &term)?;
        if right.max_part_bits() > limits.max_rational_bits {
            return Err(UnboundedError::MaxRationalBits);
        }
    }
    Ok(right)
}

/// Advance a finite product of action lists in its existing policy order.
#[implements("FR-199-AC-9")]
fn next_fraction_policy(indices: &mut [usize], actions: &[Vec<usize>]) -> bool {
    for (index, choices) in indices.iter_mut().zip(actions).rev() {
        *index += 1;
        if *index < choices.len() {
            return true;
        }
        *index = 0;
    }
    false
}

/// Find a tight finite policy whose every bottom class carries elapsed time.
/// A feasible bias can have only improper tight policies, so `None` tells the
/// caller to continue the bias-vertex search rather than discard the MEC.
#[implements("FR-199-AC-9", "FR-924-AC-9", "FR-203-AC-29")]
fn tight_elapsed_policy(
    graph: &Graph<'_>,
    component: &[usize],
    actions: &[Vec<usize>],
    limits: &ExactProbLimits,

    item: &ItemExec<'_>,
    examined: &mut u64,
) -> Result<Option<Vec<Option<usize>>>, UnboundedError> {
    let bytes = graph
        .product
        .states
        .len()
        .checked_mul(std::mem::size_of::<Option<usize>>())
        .and_then(|bytes| {
            component
                .len()
                .checked_mul(std::mem::size_of::<usize>())
                .and_then(|indices| bytes.checked_add(indices))
        })
        .and_then(|bytes| {
            actions
                .len()
                .checked_mul(std::mem::size_of::<Vec<usize>>())
                .and_then(|rows| bytes.checked_add(rows))
        })
        .and_then(|bytes| {
            actions.iter().try_fold(bytes, |bytes, row| {
                row.capacity()
                    .checked_mul(std::mem::size_of::<usize>())
                    .and_then(|row| bytes.checked_add(row))
            })
        })
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(UnboundedError::MaxWorkingBytes)?;
    if bytes > limits.document.storage_bytes {
        return Err(UnboundedError::MaxWorkingBytes);
    }
    let mut policy = vec![None; graph.product.states.len()];
    let mut indices = vec![0_usize; component.len()];
    loop {
        charge_refinement_work(item)?;
        *examined = (*examined).saturating_add(1);
        if *examined > limits.max_policy_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        for (local, state) in component.iter().copied().enumerate() {
            charge_refinement_work(item)?;
            policy[state] = Some(actions[local][indices[local]]);
        }
        let bottoms = policy_bottom_components(graph, component, &policy, item)?;
        let mut proper = !bottoms.is_empty();
        for bottom in bottoms {
            let mut positive = false;
            for state in bottom {
                let action = policy[state].ok_or(UnboundedError::MissingAction)?;
                for edge in &graph.choices[state][action].edges {
                    charge_refinement_work(item)?;
                    let elapsed = FractionWeight::Elapsed.at(edge, item)?;
                    positive |= !edge.probability.is_zero() && !elapsed.is_zero();
                }
            }
            proper &= positive;
        }
        if proper {
            return Ok(Some(policy));
        }
        if !next_fraction_policy(&mut indices, actions) {
            return Ok(None);
        }
    }
}

/// Find a bounded Bellman potential at the exact recurrent ratio, including
/// a sharp policy with multiple bottom classes. Fixing h[0]=0 makes the
/// all-action potential polyhedron bounded: a recession vector is harmonic
/// for every internal action, and the MEC maximum principle forces it to be
/// constant. A Bellman solution exists for a finite communicating MDP. The
/// face fixing one tight action per state therefore contains a vertex. We
/// enumerate its possible independent active rows, solve exactly, and check
/// every inequality before returning it. Without an independently attaining
/// weighted policy, require one equality at every state. Weighted transient
/// actions need not be tight: their finite prefix does not change the ratio.
#[allow(clippy::too_many_arguments)]
#[implements("FR-199-AC-2", "FR-199-AC-6", "FR-204-AC-41")]
#[implements("FR-203-AC-29", "FR-204-AC-45")]
#[implements("FR-199-AC-9", "FR-924-AC-9")]
fn fraction_bias(
    graph: &Graph<'_>,
    component: &[usize],
    predicate: &[bool],
    internal: &[Vec<usize>],
    rho: &Rational,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
    mut examined: u64,
    weight: FractionWeight<'_>,
) -> Result<FractionBiasSolution, UnboundedError> {
    let count = component.len();
    if count == 0 {
        return Err(UnboundedError::InvalidState);
    }
    let constraints = internal
        .iter()
        .enumerate()
        .flat_map(|(local, actions)| actions.iter().map(move |action| (local, *action)))
        .collect::<Vec<_>>();
    let mut local_of = vec![None; graph.product.states.len()];
    for (local, state) in component.iter().copied().enumerate() {
        local_of[state] = Some(local);
    }
    let rows = count - 1;
    if constraints.len() < rows {
        return Err(UnboundedError::MissingAction);
    }
    let dense = Dense::new(limits);
    let one = item.one()?;
    let mut active = (0..rows).collect::<Vec<_>>();
    loop {
        charge_refinement_work(item)?;
        examined = examined.saturating_add(1);
        if examined > limits.max_policy_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        let mut matrix = dense_system(count, dense, item)?;
        for (row, selected) in active.iter().copied().enumerate() {
            let (local, action) = constraints[selected];
            let state = component[local];
            matrix[row][local] = one.clone();
            let mut elapsed = item.zero()?;
            for edge in &graph.choices[state][action].edges {
                charge_refinement_work(item)?;
                let target = local_of[edge.to.index()].ok_or(UnboundedError::InvalidState)?;
                matrix[row][target] = item.sub(&matrix[row][target], &edge.probability)?;
                let span = weight.at(edge, item)?;
                let step = item.mul(&edge.probability, &span)?;
                elapsed = item.add(&elapsed, &step)?;
            }
            let rate = excess_rate(predicate[state], rho, item)?;
            matrix[row][count] = item.mul(&rate, &elapsed)?;
        }
        matrix[count - 1][0] = one.clone();
        let solution = solve_linear(matrix, dense, item);
        match solution {
            Ok(bias) => {
                if bias
                    .iter()
                    .any(|value| value.max_part_bits() > limits.max_rational_bits)
                {
                    return Err(UnboundedError::MaxRationalBits);
                }
                let elapsed = matches!(weight, FractionWeight::Elapsed);
                let action_bytes = component
                    .len()
                    .checked_mul(std::mem::size_of::<Vec<usize>>())
                    .and_then(|bytes| {
                        constraints
                            .len()
                            .checked_mul(std::mem::size_of::<usize>())
                            .and_then(|actions| bytes.checked_add(actions))
                    })
                    .and_then(|bytes| {
                        graph
                            .product
                            .states
                            .len()
                            .checked_mul(std::mem::size_of::<Option<usize>>())
                            .and_then(|policy| bytes.checked_add(policy))
                    })
                    .and_then(|bytes| {
                        component
                            .len()
                            .checked_mul(std::mem::size_of::<usize>())
                            .and_then(|indices| bytes.checked_add(indices))
                    })
                    .and_then(|bytes| u64::try_from(bytes).ok())
                    .ok_or(UnboundedError::MaxWorkingBytes)?;
                if elapsed && action_bytes > limits.document.storage_bytes {
                    return Err(UnboundedError::MaxWorkingBytes);
                }
                let mut policy = vec![None; graph.product.states.len()];
                let mut tight = if elapsed {
                    internal
                        .iter()
                        .map(|actions| Vec::with_capacity(actions.len()))
                        .collect()
                } else {
                    Vec::new()
                };
                let mut feasible = true;
                for (local, action) in &constraints {
                    charge_refinement_work(item)?;
                    let state = component[*local];
                    let rate = excess_rate(predicate[state], rho, item)?;
                    let right = action_bias(
                        &graph.choices[state][*action],
                        &local_of,
                        &rate,
                        &bias,
                        weight,
                        limits,
                        item,
                    )?;
                    let left = &bias[*local];
                    if match objective {
                        UnboundedObjective::Max => item.lt(left, &right)?,
                        UnboundedObjective::Min => item.gt(left, &right)?,
                    } {
                        feasible = false;
                        break;
                    }
                    if *left == right && policy[state].is_none() {
                        policy[state] = Some(*action);
                    }
                    if elapsed && *left == right {
                        tight[*local].push(*action);
                    }
                }
                if feasible && component.iter().all(|state| policy[*state].is_some()) {
                    if matches!(weight, FractionWeight::Elapsed) {
                        drop(policy);
                        if let Some(policy) = tight_elapsed_policy(
                            graph,
                            component,
                            &tight,
                            limits,
                            item,
                            &mut examined,
                        )? {
                            return Ok((policy, bias, examined));
                        }
                    } else {
                        return Ok((policy, bias, examined));
                    }
                }
            }
            Err(UnboundedError::Singular) => {}
            Err(error) => return Err(error),
        }
        // Next n-1 element subset of the full internal-action constraints.
        let Some(cursor) = (0..rows)
            .rev()
            .find(|cursor| active[*cursor] < constraints.len() - rows + *cursor)
        else {
            break;
        };
        active[cursor] += 1;
        for next in cursor + 1..rows {
            active[next] = active[next - 1] + 1;
        }
    }
    Err(UnboundedError::InvalidState)
}

#[implements("FR-203-AC-29")]
fn policy_bottom_components(
    graph: &Graph<'_>,
    component: &[usize],
    policy: &[Option<usize>],
    item: &ItemExec<'_>,
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    if component.is_empty() {
        return Ok(Vec::new());
    }
    let members = component
        .iter()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    let mut adjacency = vec![Vec::new(); graph.product.states.len()];
    for state in component {
        charge_refinement_work(item)?;
        let choice_index = policy[*state].ok_or(UnboundedError::MissingAction)?;
        let choice = graph.choices[*state]
            .get(choice_index)
            .ok_or(UnboundedError::MissingAction)?;
        for edge in &choice.edges {
            charge_refinement_work(item)?;
            adjacency[*state].push(edge.to.index());
        }
    }
    let mut bottom = restricted_scc(&members, &adjacency, item)?
        .into_iter()
        .filter(|scc| {
            let scc_members = scc
                .iter()
                .copied()
                .collect::<std::collections::BTreeSet<_>>();
            scc.iter().all(|state| {
                adjacency[*state]
                    .iter()
                    .all(|successor| scc_members.contains(successor))
            })
        })
        .collect::<Vec<_>>();
    for scc in &mut bottom {
        scc.sort_unstable();
    }
    bottom.sort_by_key(|scc| scc[0]);
    Ok(bottom)
}

/// The strongly connected components of `adjacency` restricted to `members`,
/// one item visit charged for each unit of the decomposition.
fn restricted_scc(
    members: &std::collections::BTreeSet<usize>,
    adjacency: &[Vec<usize>],
    item: &ItemExec<'_>,
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    restricted_scc_with_work(members, adjacency, &mut || charge_refinement_work(item))
}

/// The strongly connected components of `adjacency` restricted to `members`,
/// from the one shared SCC kernel. Members are numbered in ascending order, so
/// roots are tried in the order a walk of `members` gives; components come in
/// the kernel's order and list their members ascending. `work` is charged once
/// for each edge leaving `members`, then `6V + 3E` times by the kernel over
/// the `V` members and the `E` edges between them; the first refusal is
/// returned.
#[implements("FR-203-AC-41")]
fn restricted_scc_with_work(
    members: &std::collections::BTreeSet<usize>,
    adjacency: &[Vec<usize>],
    work: &mut impl FnMut() -> Result<(), UnboundedError>,
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    let global = members.iter().copied().collect::<Vec<_>>();
    // Every edge leaving `members` is one unit of work, as when the walk
    // stepped over it; the kernel charges the edges inside.
    for state in &global {
        for target in &adjacency[*state] {
            if !members.contains(target) {
                work()?;
            }
        }
    }
    let mut local = vec![usize::MAX; adjacency.len()];
    for (index, state) in global.iter().enumerate() {
        local[*state] = index;
    }
    let inner = global
        .iter()
        .map(|state| {
            adjacency[*state]
                .iter()
                .filter_map(|target| Some(local[*target]).filter(|index| *index != usize::MAX))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    let groups = fsl_engine_kernel::model_check::scc::try_component_groups(
        global.len(),
        |node, next| inner[node].get(next).copied(),
        work,
    )?;
    Ok(groups
        .into_iter()
        .map(|group| group.into_iter().map(|index| global[index]).collect())
        .collect())
}

/// The policy iteration starts from. For a maximum over an MDP it must be
/// proper, reaching a fixed state from every other state, or its linear
/// system is singular; only an end component can hold it away.
fn initial_policy(
    graph: &Graph<'_>,
    fixed: &[Option<Q>],
    objective: UnboundedObjective,
    item: &ItemExec<'_>,
) -> Result<Vec<Option<usize>>, UnboundedError> {
    let mut policy = graph
        .choices
        .iter()
        .map(|choices| (!choices.is_empty()).then_some(0))
        .collect::<Vec<_>>();
    if graph.product.kind != ProductKind::Mdp || objective != UnboundedObjective::Max {
        return Ok(policy);
    }
    for component in maximal_end_components(graph, item)? {
        let held = component
            .iter()
            .copied()
            .filter(|state| fixed[*state].is_some())
            .collect::<Vec<_>>();
        if !held.is_empty() {
            // The component's other states head for its fixed ones by its
            // own actions.
            route_within_component(graph, &component, &held, &mut policy, item)?;
            continue;
        }
        let member = component
            .iter()
            .copied()
            .collect::<std::collections::BTreeSet<_>>();
        if let Some((owner, action)) = component.iter().find_map(|state| {
            graph.choices[*state]
                .iter()
                .position(|choice| {
                    choice
                        .edges
                        .iter()
                        .any(|edge| !member.contains(&edge.to.index()))
                })
                .map(|action| (*state, action))
        }) {
            expand_one_mec_policy(graph, &component, owner, action, &mut policy, item)?;
        }
    }
    Ok(policy)
}

fn expand_one_mec_policy(
    graph: &Graph<'_>,
    component: &[usize],
    owner: usize,
    owner_action: usize,
    policy: &mut [Option<usize>],
    item: &ItemExec<'_>,
) -> Result<(), UnboundedError> {
    policy[owner] = Some(owner_action);
    route_within_component(graph, component, &[owner], policy, item)
}

/// Give every state of `component` outside `ends` an action that stays in the
/// component and steps nearer to one of `ends`.
#[implements("FR-204-AC-45", "FR-924-AC-10", "FR-203-AC-29")]
fn route_within_component(
    graph: &Graph<'_>,
    component: &[usize],
    ends: &[usize],
    policy: &mut [Option<usize>],
    item: &ItemExec<'_>,
) -> Result<(), UnboundedError> {
    let members = component
        .iter()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    let mut distance = vec![None; graph.product.states.len()];
    for end in ends {
        charge_refinement_work(item)?;
        distance[*end] = Some(0_usize);
    }
    loop {
        let mut changed = false;
        for state in component {
            charge_refinement_work(item)?;
            if distance[*state].is_some() {
                continue;
            }
            let mut nearest = None;
            for choice in &graph.choices[*state] {
                let mut internal = true;
                let mut candidate = None;
                for edge in &choice.edges {
                    charge_refinement_work(item)?;
                    internal &= members.contains(&edge.to.index());
                    if let Some(next) = distance[edge.to.index()] {
                        let next = next.checked_add(1).ok_or(UnboundedError::InvalidState)?;
                        candidate = Some(candidate.map_or(next, |old: usize| old.min(next)));
                    }
                }
                if internal {
                    if let Some(candidate) = candidate {
                        nearest = Some(nearest.map_or(candidate, |old: usize| old.min(candidate)));
                    }
                }
            }
            if let Some(nearest) = nearest {
                distance[*state] = Some(nearest);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for state in component {
        charge_refinement_work(item)?;
        if ends.contains(state) {
            continue;
        }
        let current_distance = distance[*state].ok_or(UnboundedError::InvalidState)?;
        let mut action = None;
        for (index, choice) in graph.choices[*state].iter().enumerate() {
            let mut internal = true;
            let mut progresses = false;
            for edge in &choice.edges {
                charge_refinement_work(item)?;
                internal &= members.contains(&edge.to.index());
                progresses |= distance[edge.to.index()].is_some_and(|next| next < current_distance);
            }
            if internal && progresses {
                action = Some(index);
                break;
            }
        }
        let action = action.ok_or(UnboundedError::MissingAction)?;
        policy[*state] = Some(action);
    }
    Ok(())
}

fn stationary_distribution(
    graph: &Graph<'_>,
    states: &[usize],
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Vec<Q>, UnboundedError> {
    let policy = graph
        .choices
        .iter()
        .map(|choices| (!choices.is_empty()).then_some(0))
        .collect::<Vec<_>>();
    stationary_distribution_with_policy(graph, states, &policy, dense, item)
}

fn stationary_distribution_with_policy(
    graph: &Graph<'_>,
    states: &[usize],
    policy: &[Option<usize>],
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Vec<Q>, UnboundedError> {
    let count = states.len();
    if count == 0 {
        return Err(UnboundedError::InvalidState);
    }
    let one = item.one()?;
    let mut local = vec![None; graph.product.states.len()];
    for (index, state) in states.iter().copied().enumerate() {
        local[state] = Some(index);
    }
    let mut matrix = dense_system(count, dense, item)?;
    for (destination, row) in matrix.iter_mut().enumerate().take(count.saturating_sub(1)) {
        row[destination] = one.clone();
        for (source_local, source) in states.iter().copied().enumerate() {
            let choice_index = policy[source].ok_or(UnboundedError::MissingAction)?;
            let choice = graph.choices[source]
                .get(choice_index)
                .ok_or(UnboundedError::MissingAction)?;
            for edge in &choice.edges {
                if local[edge.to.index()] == Some(destination) {
                    row[source_local] = item.sub(&row[source_local], &edge.probability)?;
                }
            }
        }
    }
    matrix[count - 1][..=count].fill(one);
    solve_linear(matrix, dense, item)
}

#[allow(clippy::too_many_arguments)]
fn component_bias(
    graph: &Graph<'_>,
    states: &[usize],
    state_reward: &[Q],
    state_weight: &[Q],
    gain: &Rational,
    policy: &[Option<usize>],
    reference: usize,
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Vec<Q>, UnboundedError> {
    let count = states.len();
    if count <= 1 {
        return Ok(vec![item.zero()?; count]);
    }
    let one = item.one()?;
    let mut local = vec![None; graph.product.states.len()];
    for (index, state) in states.iter().copied().enumerate() {
        local[state] = Some(index);
    }
    let reference_index = local[reference].ok_or(UnboundedError::InvalidState)?;
    let mut matrix = dense_system(count, dense, item)?;
    let mut row = 0;
    for (state_index, state) in states.iter().copied().enumerate() {
        if state == reference {
            continue;
        }
        let coefficients = &mut matrix[row];
        coefficients[state_index] = one.clone();
        let action = policy[state].ok_or(UnboundedError::MissingAction)?;
        let choice = graph.choices[state]
            .get(action)
            .ok_or(UnboundedError::MissingAction)?;
        for edge in &choice.edges {
            if let Some(column) = local[edge.to.index()] {
                coefficients[column] = item.sub(&coefficients[column], &edge.probability)?;
            }
        }
        let owed = item.mul(gain, &state_weight[state_index])?;
        coefficients[count] = item.sub(&state_reward[state_index], &owed)?;
        row += 1;
    }
    matrix[count - 1][reference_index] = one;
    solve_linear(matrix, dense, item)
}

/// Inline bytes of one cell of a dense system: the retained rational cell.
const DENSE_CELL_BYTES: usize = std::mem::size_of::<Q>();

/// A zero `rows x (rows + 1)` augmented system, refused before any row is
/// allocated when its inline cells would exceed the
/// `certificate_check.max_working_bytes` ceiling (FR-255; digits a cell holds
/// on the heap are leased from the item's storage as each is formed).
fn dense_system(
    rows: usize,
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Vec<Vec<Q>>, UnboundedError> {
    let bytes = rows
        .checked_mul(rows.saturating_add(1))
        .and_then(|cells| cells.checked_mul(DENSE_CELL_BYTES))
        .and_then(|bytes| u64::try_from(bytes).ok());
    if bytes.is_none_or(|bytes| bytes > dense.max_bytes) {
        return Err(UnboundedError::MaxWorkingBytes);
    }
    Ok(vec![vec![item.zero()?; rows + 1]; rows])
}

impl From<super::item::Fail> for UnboundedError {
    fn from(fail: super::item::Fail) -> Self {
        match fail {
            super::item::Fail::Stopped(record) => Self::Stopped(record.into()),
            super::item::Fail::Kernel(_) => Self::InvalidState,
        }
    }
}

/// A finite-horizon failure as an unbounded-solver one: a stop stays a stop.
impl From<super::FhError> for UnboundedError {
    fn from(error: super::FhError) -> Self {
        match error {
            super::FhError::Stopped(stopped) => Self::Stopped(stopped),
            _ => Self::InvalidState,
        }
    }
}

impl From<RowsError> for UnboundedError {
    fn from(error: RowsError) -> Self {
        match error {
            RowsError::Malformed => Self::InvalidProbability,
            RowsError::Failed(fail) => fail.into(),
        }
    }
}

#[cfg(test)]
mod tests;
