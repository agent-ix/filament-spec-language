// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact algorithms for the unbounded probabilistic forms (FR-198, FR-199).

use super::rows::Evaluation;
use super::{ProbEdge, ProbProduct, ProbStateId, ProductAction, ProductKind};
use filament_exact::{Cancel, CancelCause, Charge, ChargePoint, Integer, Meter, Rational, Value};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::Setting;
use fsl_replay::ExactProbLimits;
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as BigInteger;

mod general;
pub(crate) use general::decide_general_delay_long_run_mdp;
mod proper_terminal;
#[cfg(test)]
mod restricted_scc_tests;
pub(crate) use proper_terminal::solve as decide_proper_terminal;

/// The refinement meter of a caller that supplies none: FR-100's published
/// default `work_units` allowance (FR-255), polling `cancel`.
pub(crate) fn default_refinement_meter(cancel: &Cancel) -> Meter {
    Meter::new(fsl_replay::spine::default_accounting(
        fsl_replay::spine::DEFAULT_WORK_UNITS,
    ))
    .with_cancel(cancel.clone())
}

type PolicySolution = (Vec<Rational>, Vec<Option<usize>>, u64);
type RewardPolicySolution = (Vec<ExtRational>, Vec<Option<usize>>, u64);
type IntervalStep = (Vec<Rational>, Vec<Rational>, Vec<Option<usize>>);
pub(crate) type MecOptimization = (Rational, Vec<Option<usize>>, Vec<Rational>, u64);
type FractionBiasSolution = (Vec<Option<usize>>, Vec<Rational>, u64);

#[derive(Clone, Copy)]
enum FractionWeight<'a> {
    Positions,
    Reward(&'a str),
    Elapsed,
}

/// The weighting and extremum of one recurrent fraction optimization.
pub(crate) struct FractionObjective<'a> {
    weight: FractionWeight<'a>,
    objective: UnboundedObjective,
}

impl<'a> FractionObjective<'a> {
    pub(crate) fn reward(weight: Option<&'a str>, objective: UnboundedObjective) -> Self {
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

    fn at(self, edge: &ProbEdge) -> Result<Rational, UnboundedError> {
        match self {
            Self::Positions => Ok(one()),
            Self::Reward(name) => reward_value(edge, name),
            Self::Elapsed if edge.elapsed >= zero() => Ok(edge.elapsed.clone()),
            Self::Elapsed => Err(UnboundedError::InvalidState),
        }
    }
}

/// What a dense linear solve runs under: the byte ceiling its matrices must fit
/// (`certificate_check.max_working_bytes`) and the handle its elimination polls.
#[derive(Clone, Copy)]
pub(crate) struct Dense<'a> {
    max_bytes: u64,
    cancel: &'a Cancel,
}

impl<'a> Dense<'a> {
    pub(crate) fn new(limits: &ExactProbLimits, cancel: &'a Cancel) -> Self {
        Self {
            max_bytes: limits.document.storage_bytes,
            cancel,
        }
    }

    /// No byte ceiling: a caller whose limits carry none.
    pub(crate) fn unlimited(cancel: &'a Cancel) -> Self {
        Self {
            max_bytes: u64::MAX,
            cancel,
        }
    }

    /// [`UnboundedError::Cancelled`] once the handle is cancelled.
    fn check(&self) -> Result<(), UnboundedError> {
        if self.cancel.poll() {
            return self
                .cancel
                .tripped()
                .map_or(Ok(()), |cause| Err(UnboundedError::Cancelled(cause)));
        }
        Ok(())
    }
}

/// The bounds one policy iteration runs under.
#[derive(Clone)]
pub(crate) struct PolicyBudget<'a> {
    pub(crate) max_iterations: u64,
    pub(crate) max_rational_bits: u64,
    pub(crate) dense: Dense<'a>,
    pub(crate) shared: Option<Budget>,
}

impl<'a> PolicyBudget<'a> {
    pub(crate) fn new(limits: &ExactProbLimits, cancel: &'a Cancel) -> Self {
        Self {
            max_iterations: limits.max_policy_iterations,
            max_rational_bits: limits.max_rational_bits,
            dense: Dense::new(limits, cancel),
            shared: None,
        }
    }

    pub(crate) fn with_shared(
        limits: &ExactProbLimits,
        cancel: &'a Cancel,
        shared: &Budget,
    ) -> Self {
        Self {
            max_iterations: shared.bound(Setting::ExactProbMaxPolicyIterations),
            max_rational_bits: shared.bound(Setting::ExactProbMaxRationalBits),
            dense: Dense::new(limits, cancel),
            shared: Some(shared.clone()),
        }
    }
}

#[derive(Clone)]
struct PolicyLimits<'a> {
    objective: UnboundedObjective,
    max_iterations: u64,
    max_rational_bits: u64,
    dense: Dense<'a>,
    shared: Option<Budget>,
}

/// A finite exact value or positive infinity (FR-198).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ExtRational {
    /// An exact rational value.
    Finite(Rational),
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
    /// The interval straddled the threshold at maximum precision.
    PrecisionBudget {
        /// Lower endpoint for the least-favorable initial state.
        lower: super::Dyadic,
        /// Upper endpoint for the least-favorable initial state.
        upper: super::Dyadic,
    },
    /// Exact policy iteration stopped at a configured limit.
    Stopped(fsl_replay::ExactProbLimit),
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
    /// Over every scheduler, the action each component state takes to realise
    /// its own component's value inside it (the policy its gain–bias pair
    /// belongs to); absent for workloads.
    pub component_policy: Option<Vec<Option<usize>>>,
    /// Gain–bias equations per recurrent component.
    pub gain_bias: Vec<GainBias>,
}

/// Exact long-run value for one bottom component or maximal end component.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComponentValue {
    /// Product states in the component, in discovery order.
    pub states: Vec<ProbStateId>,
    /// The component's long-run fraction.
    pub rho: Rational,
}

/// Gain and state bias for a long-run component.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GainBias {
    /// Mean reward or fraction of the component.
    pub gain: Rational,
    /// Bias values in the same order as the component's states.
    pub bias: Vec<(ProbStateId, Rational)>,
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
    /// The caller's accounting work-unit limit was reached in MEC refinement.
    #[error("the exact end-component refinement work limit was reached")]
    WorkLimit,
    /// A scalar or cumulative numerical charge denied by the caller's meter.
    #[error("the exact numerical solve reached an accounting limit")]
    Accounting(Box<filament_exact::Incomplete>),
    /// An exact rational exceeded the configured bit budget.
    #[error("maximum exact rational bit length reached")]
    MaxRationalBits,
    /// The reward is absent or not an exact numeric value on an edge.
    #[error("the requested reward is missing or nonnumeric")]
    MissingReward,
    /// A long-run component has no positive total weight.
    #[error("a long-run component has zero total weight")]
    ZeroWeightComponent,
    /// A dense linear system would exceed the working-storage ceiling
    /// (`certificate_check.max_working_bytes`).
    #[error("the dense exact linear system exceeds the working-storage limit")]
    MaxWorkingBytes,
    /// The run was cancelled during a dense solve.
    #[error("the exact solve was cancelled")]
    Cancelled(CancelCause),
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
    cancel: &Cancel,
) -> Result<UnboundedResult, UnboundedError> {
    decide_reachability_with_blocked(product, target, None, objective, limits, cancel, None)
}

pub(crate) fn decide_reachability_with_budget(
    product: &ProbProduct,
    target: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    budget: &Budget,
) -> Result<UnboundedResult, UnboundedError> {
    decide_reachability_with_blocked(
        product,
        target,
        None,
        objective,
        limits,
        cancel,
        Some(budget),
    )
}

/// Optimize terminal rewards over proper memoryless policies.
///
/// Unlike ordinary reachability, this deliberately has no qualitative
/// zero/one preprocessing: a scheduler that remains forever in a waiting
/// component is excluded by the proper-policy constraint, not assigned a
/// value by a reachability boundary.
pub fn decide_proper_terminal_expectation(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<UnboundedResult, UnboundedError> {
    if terminal.len() != product.states.len() || !terminal.iter().any(Option::is_some) {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::with_terminals(product, terminal)?;
    let targets = terminal.iter().map(Option::is_some).collect::<Vec<_>>();
    let mut meter = default_refinement_meter(cancel);
    let mut policy = graph.almost_sure_policy(&targets)?;
    if !proper_policy(&graph, &targets, &policy, &mut meter, cancel)? {
        return Err(UnboundedError::MissingAction);
    }
    let mut iterations = 0_u64;
    loop {
        let values = evaluate_policy(&graph, terminal, &policy, Dense::new(limits, cancel))?;
        if values
            .iter()
            .any(|value| value.max_part_bits() > limits.max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        let mut improvement = None;
        for state in product.ids() {
            let index = state.index();
            if targets[index] {
                continue;
            }
            let current = policy[index].ok_or(UnboundedError::MissingAction)?;
            let current_value = choice_value(&graph.choices[index][current], &values)?;
            for (candidate, choice) in graph.choices[index].iter().enumerate() {
                let candidate_value = choice_value(choice, &values)?;
                let better = match objective {
                    UnboundedObjective::Min => candidate_value < current_value,
                    UnboundedObjective::Max => candidate_value > current_value,
                };
                if !better {
                    continue;
                }
                let mut candidate_policy = policy.clone();
                candidate_policy[index] = Some(candidate);
                if proper_policy(&graph, &targets, &candidate_policy, &mut meter, cancel)? {
                    improvement = Some((index, candidate));
                    break;
                }
            }
            if improvement.is_some() {
                break;
            }
        }
        let Some((state, choice)) = improvement else {
            return Ok(UnboundedResult {
                values: values.into_iter().map(ExtRational::Finite).collect(),
                policy,
                policy_iterations: iterations,
            });
        };
        if iterations >= limits.max_policy_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        policy[state] = Some(choice);
        iterations = iterations.saturating_add(1);
    }
}

fn proper_policy(
    graph: &Graph<'_>,
    targets: &[bool],
    policy: &[Option<usize>],
    meter: &mut Meter,
    cancel: &Cancel,
) -> Result<bool, UnboundedError> {
    let transient = targets
        .iter()
        .enumerate()
        .filter_map(|(state, target)| (!target).then_some(state))
        .collect::<Vec<_>>();
    Ok(policy_bottom_components(graph, &transient, policy, meter, cancel)?.is_empty())
}

/// Decide `A until B`, fixing states where neither predicate holds to zero.
#[implements("FR-201-AC-15")]
pub fn decide_until(
    product: &ProbProduct,
    from: &[bool],
    target: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<UnboundedResult, UnboundedError> {
    if from.len() != target.len() {
        return Err(UnboundedError::InvalidState);
    }
    let blocked = from
        .iter()
        .zip(target)
        .map(|(from, target)| !from && !target)
        .collect::<Vec<_>>();
    decide_reachability_with_blocked(
        product,
        target,
        Some(&blocked),
        objective,
        limits,
        cancel,
        None,
    )
}

pub(crate) fn decide_until_with_budget(
    product: &ProbProduct,
    from: &[bool],
    target: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    budget: &Budget,
) -> Result<UnboundedResult, UnboundedError> {
    if from.len() != target.len() {
        return Err(UnboundedError::InvalidState);
    }
    let blocked = from
        .iter()
        .zip(target)
        .map(|(from, target)| !from && !target)
        .collect::<Vec<_>>();
    decide_reachability_with_blocked(
        product,
        target,
        Some(&blocked),
        objective,
        limits,
        cancel,
        Some(budget),
    )
}

/// Decide `always P` as the complement of eventual `not P`, exchanging the
/// minimum and maximum objective.
#[implements("FR-201-AC-16")]
pub fn decide_always(
    product: &ProbProduct,
    predicate: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<UnboundedResult, UnboundedError> {
    if predicate.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let complement = predicate.iter().map(|value| !value).collect::<Vec<_>>();
    let complement_objective = match objective {
        UnboundedObjective::Min => UnboundedObjective::Max,
        UnboundedObjective::Max => UnboundedObjective::Min,
    };
    let mut result =
        decide_reachability(product, &complement, complement_objective, limits, cancel)?;
    for value in &mut result.values {
        *value = match value {
            ExtRational::Finite(value) => ExtRational::Finite(one().sub(value)),
            ExtRational::PlusInfinity => return Err(UnboundedError::InvalidState),
        };
    }
    Ok(result)
}

pub(crate) fn decide_always_with_budget(
    product: &ProbProduct,
    predicate: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    budget: &Budget,
) -> Result<UnboundedResult, UnboundedError> {
    if predicate.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let complement = predicate.iter().map(|value| !value).collect::<Vec<_>>();
    let complement_objective = match objective {
        UnboundedObjective::Min => UnboundedObjective::Max,
        UnboundedObjective::Max => UnboundedObjective::Min,
    };
    let mut result = decide_reachability_with_budget(
        product,
        &complement,
        complement_objective,
        limits,
        cancel,
        budget,
    )?;
    for value in &mut result.values {
        *value = match value {
            ExtRational::Finite(value) => ExtRational::Finite(one().sub(value)),
            ExtRational::PlusInfinity => return Err(UnboundedError::InvalidState),
        };
    }
    Ok(result)
}

fn product_with_blocked(
    product: &ProbProduct,
    blocked: &[bool],
) -> Result<ProbProduct, UnboundedError> {
    if blocked.len() != product.states.len()
        || product.edges.iter().any(|edge| {
            edge.from.index() >= blocked.len() || edge.to.index() >= product.states.len()
        })
    {
        return Err(UnboundedError::InvalidState);
    }
    let mut product = product.clone();
    product.edges.retain(|edge| !blocked[edge.from.index()]);
    for (index, is_blocked) in blocked.iter().copied().enumerate() {
        if is_blocked {
            let state = ProbStateId(index);
            if !product.decided.iter().any(|(decided, _)| *decided == state) {
                product.decided.push((state, super::MonitorVerdict::Reject));
            }
        }
    }
    Ok(product)
}

/// An evaluation with its target and blocked labels extended to it.
type EvaluatedReach<'p> = (Evaluation<'p>, Vec<bool>, Option<Vec<bool>>);

/// The evaluation of `product` (FR-204's row-factored operator at a
/// `FreeDelays` state) with `target` and `blocked` extended to it.
fn evaluation_of<'p>(
    product: &'p ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
) -> Result<EvaluatedReach<'p>, UnboundedError> {
    let evaluation = Evaluation::of(product).map_err(|_| UnboundedError::InvalidProbability)?;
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
    cancel: &Cancel,
    shared_budget: Option<&Budget>,
) -> Result<UnboundedResult, UnboundedError> {
    let (evaluation, target, blocked) = evaluation_of(product, target, blocked)?;
    let mut result = reachability(
        &evaluation.product,
        &target,
        blocked.as_deref(),
        objective,
        limits,
        cancel,
        shared_budget,
    )?;
    result.values = evaluation.restrict(result.values);
    Ok(result)
}

fn reachability(
    product: &ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    shared_budget: Option<&Budget>,
) -> Result<UnboundedResult, UnboundedError> {
    if target.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    if blocked.is_some_and(|blocked| blocked.len() != target.len()) {
        return Err(UnboundedError::InvalidState);
    }
    let product_with_terminals = match blocked {
        Some(blocked) => Some(product_with_blocked(product, blocked)?),
        None => None,
    };
    let product = product_with_terminals.as_ref().unwrap_or(product);
    let graph = Graph::new(product)?;
    // Nominal MDP products with exactly one semantic action are chains. Use
    // the exact chain qualitative boundary without changing their identity,
    // action labels or the general MDP operator.
    let chain = product.kind == ProductKind::Dtmc
        || (product.states.iter().all(|state| state.pending.is_none())
            && graph.choices.iter().all(|choices| choices.len() <= 1));
    let zero = zero();
    let one = one();
    let fixed_zero = match (chain, objective) {
        (true, _) => graph.dtmc_prob0(target)?,
        (false, UnboundedObjective::Max) => graph.max_prob0(target)?,
        (false, UnboundedObjective::Min) => graph.min_prob0(target)?,
    };
    let min_prob_one = if !chain && objective == UnboundedObjective::Min {
        Some(
            graph
                .can_avoid_target(target)?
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
        } else if min_prob_one.as_ref().is_some_and(|set| set[i]) {
            fixed[i] = Some(one.clone());
        }
    }
    let initial_policy = initial_policy(&graph, &fixed, objective)?;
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
                .map(|value| {
                    ExtRational::Finite(
                        value.unwrap_or_else(|| Rational::from_integer(Integer::zero())),
                    )
                })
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
        shared_budget.map_or_else(
            || PolicyBudget::new(limits, cancel),
            |budget| PolicyBudget::with_shared(limits, cancel, budget),
        ),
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
    cancel: &Cancel,
) -> Result<UnboundedOutcome, UnboundedError> {
    decide_reachability_threshold_with_blocked(
        product, target, None, objective, threshold, limits, cancel,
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
    cancel: &Cancel,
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
        cancel,
    )
}

fn decide_reachability_threshold_with_blocked(
    product: &ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
    objective: UnboundedObjective,
    threshold: &Rational,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<UnboundedOutcome, UnboundedError> {
    let (evaluation, target, blocked) = evaluation_of(product, target, blocked)?;
    Ok(
        match reachability_threshold(
            &evaluation.product,
            &target,
            blocked.as_deref(),
            objective,
            threshold,
            limits,
            cancel,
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
            outcome @ (UnboundedOutcome::PrecisionBudget { .. } | UnboundedOutcome::Stopped(_)) => {
                outcome
            }
        },
    )
}

#[implements("FR-198-AC-5")]
fn reachability_threshold(
    product: &ProbProduct,
    target: &[bool],
    blocked: Option<&[bool]>,
    objective: UnboundedObjective,
    threshold: &Rational,
    limits: &ExactProbLimits,
    cancel: &Cancel,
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
    let product_with_terminals = match blocked {
        Some(blocked) => Some(product_with_blocked(product, blocked)?),
        None => None,
    };
    let product = product_with_terminals.as_ref().unwrap_or(product);
    let graph = Graph::new(product)?;
    let fixed_zero = match (product.kind, objective) {
        (ProductKind::Dtmc, _) => graph.dtmc_prob0(target)?,
        (ProductKind::Mdp, UnboundedObjective::Max) => graph.max_prob0(target)?,
        (ProductKind::Mdp, UnboundedObjective::Min) => graph.min_prob0(target)?,
    };
    let min_prob_one = if product.kind == ProductKind::Mdp && objective == UnboundedObjective::Min {
        Some(
            graph
                .can_avoid_target(target)?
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
        maximal_end_components_from(&graph, (0..target.len()).filter(|s| !target[*s]).collect())?
    } else {
        Vec::new()
    };
    let mut fixed = vec![None; target.len()];
    for index in 0..target.len() {
        if target[index] {
            fixed[index] = Some(one());
        } else if fixed_zero[index] || blocked.is_some_and(|blocked| blocked[index]) {
            fixed[index] = Some(zero());
        } else if min_prob_one.as_ref().is_some_and(|set| set[index]) {
            fixed[index] = Some(one());
        }
    }

    let mut precision = limits.precision_bits;
    let mut sweeps = 0_u64;
    loop {
        let mut lower = vec![zero(); target.len()];
        let mut upper = vec![one(); target.len()];
        for (index, value) in fixed.iter().enumerate() {
            if let Some(value) = value {
                lower[index] = value.clone();
                upper[index] = value.clone();
            }
        }
        let mut policy = vec![None; target.len()];
        for _ in 0..limits.max_iterations {
            let (next_lower, next_upper, next_policy) =
                interval_sweep(&graph, &fixed, &lower, &upper, objective, precision, &mecs)?;
            lower = next_lower;
            upper = next_upper;
            policy = next_policy;
            sweeps += 1;
            if initial_intervals_decide(product, &lower, &upper, threshold) {
                return Ok(UnboundedOutcome::Bounds {
                    lower: lower
                        .iter()
                        .map(|value| round_dyadic(value, precision, false))
                        .collect(),
                    upper: upper
                        .iter()
                        .map(|value| round_dyadic(value, precision, true))
                        .collect(),
                    precision_bits: precision,
                    sweeps,
                    policy,
                });
            }
        }
        match reachability(product, target, blocked, objective, limits, cancel, None) {
            Ok(result) => return Ok(UnboundedOutcome::Exact(result)),
            Err(UnboundedError::MaxPolicyIterations) => {
                return Ok(UnboundedOutcome::Stopped(
                    fsl_replay::ExactProbLimit::MaxPolicyIterations,
                ));
            }
            Err(UnboundedError::MaxRationalBits) => {
                if precision < limits.max_precision_bits {
                    precision = precision.saturating_mul(2).min(limits.max_precision_bits);
                    continue;
                }
                let index = product
                    .initial
                    .first()
                    .map(|(_, _, state)| state.index())
                    .unwrap_or(0);
                return Ok(UnboundedOutcome::PrecisionBudget {
                    lower: round_dyadic(lower.get(index).unwrap_or(&zero()), precision, false),
                    upper: round_dyadic(upper.get(index).unwrap_or(&one()), precision, true),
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
    cancel: &Cancel,
) -> Result<UnboundedResult, UnboundedError> {
    decide_expected_reward_using_budget(product, target, reward, objective, limits, cancel, None)
}

pub(crate) fn decide_expected_reward_with_budget(
    product: &ProbProduct,
    target: &[bool],
    reward: &str,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    budget: &Budget,
) -> Result<UnboundedResult, UnboundedError> {
    decide_expected_reward_using_budget(
        product,
        target,
        reward,
        objective,
        limits,
        cancel,
        Some(budget),
    )
}

fn decide_expected_reward_using_budget(
    product: &ProbProduct,
    target: &[bool],
    reward: &str,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    shared_budget: Option<&Budget>,
) -> Result<UnboundedResult, UnboundedError> {
    let (evaluation, target, _) = evaluation_of(product, target, None)?;
    let mut result = expected_reward(
        &evaluation.product,
        &target,
        reward,
        objective,
        limits,
        cancel,
        shared_budget,
    )?;
    result.values = evaluation.restrict(result.values);
    Ok(result)
}

fn expected_reward(
    product: &ProbProduct,
    target: &[bool],
    reward: &str,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    shared_budget: Option<&Budget>,
) -> Result<UnboundedResult, UnboundedError> {
    if target.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::new(product)?;
    let can_avoid = graph.can_avoid_target(target)?;
    let almost_sure_some_policy = graph.almost_sure_reach(target)?;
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
    let mut fixed = vec![None; target.len()];
    for i in 0..target.len() {
        if target[i] || infinite[i] {
            fixed[i] = Some(zero());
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
                        ExtRational::Finite(
                            value.unwrap_or_else(|| Rational::from_integer(Integer::zero())),
                        )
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
        reward,
        PolicyLimits {
            objective,
            max_iterations: limits.max_policy_iterations,
            max_rational_bits: limits.max_rational_bits,
            dense: Dense::new(limits, cancel),
            shared: shared_budget.cloned(),
        },
        initial_policy,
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
/// Both passes are worklists, linear in states and edges; `tick` is charged
/// once per edge and per state taken from a worklist.
pub fn avoiding_policy<E: From<UnboundedError>>(
    product: &ProbProduct,
    target: &[bool],
    policy: &[Option<usize>],
    positive: bool,
    tick: &mut impl FnMut() -> Result<(), E>,
) -> Result<Vec<Option<usize>>, E> {
    if target.len() != product.states.len() {
        return Err(UnboundedError::InvalidState.into());
    }
    let graph = Graph::new(product)?;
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
                tick()?;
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
        tick()?;
        for &(state, choice) in &into[lost] {
            tick()?;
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
            tick()?;
            for &(state, choice) in &into[next] {
                tick()?;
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
    cancel: &Cancel,
) -> Result<LongRunResult, UnboundedError> {
    if predicate.len() != product.states.len() || product.kind != ProductKind::Dtmc {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::new(product)?;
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
        let stationary = stationary_distribution(&graph, &states, Dense::new(limits, cancel))?;
        if stationary
            .iter()
            .any(|value| value.max_part_bits() > limits.max_rational_bits)
        {
            return Err(UnboundedError::MaxRationalBits);
        }
        let mut numerator = zero();
        let mut denominator = zero();
        let mut state_reward = Vec::with_capacity(states.len());
        let mut state_weight = Vec::with_capacity(states.len());
        for (local, state) in states.iter().copied().enumerate() {
            let choice = graph.choices[state]
                .first()
                .ok_or(UnboundedError::MissingAction)?;
            let mut expected_weight = zero();
            for edge in &choice.edges {
                let step_weight = match weight {
                    Some(name) => reward_value(edge, name)?,
                    None => one(),
                };
                expected_weight = expected_weight.add(&edge.probability.mul(&step_weight));
            }
            let local_reward = if predicate[state] {
                expected_weight.clone()
            } else {
                zero()
            };
            numerator = numerator.add(&stationary[local].mul(&local_reward));
            denominator = denominator.add(&stationary[local].mul(&expected_weight));
            state_reward.push(local_reward);
            state_weight.push(expected_weight);
        }
        if denominator.is_zero() {
            // FR-199 defines a zero-weight component by its unweighted
            // fraction. Every recurrent step contributes one position, so
            // the stationary mass of predicate states is the exact ratio.
            numerator = zero();
            denominator = zero();
            for (local, state) in states.iter().copied().enumerate() {
                state_weight[local] = one();
                state_reward[local] = if predicate[state] { one() } else { zero() };
                numerator = numerator.add(&stationary[local].mul(&state_reward[local]));
                denominator = denominator.add(&stationary[local]);
            }
        }
        let rho = numerator
            .div(&denominator)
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
            Dense::new(limits, cancel),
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
    let values = evaluate_policy(&graph, &fixed, &policy, Dense::new(limits, cancel))?;
    Ok(LongRunResult {
        components,
        values: values.into_iter().map(ExtRational::Finite).collect(),
        policy: None,
        component_policy: None,
        gain_bias,
    })
}

/// Decide a long-run fraction over every scheduler by MEC optima and exact
/// Dinkelbach updates (FR-199).
#[implements("FR-199-AC-2")]
#[implements("FR-199-AC-6")]
pub fn decide_long_run_mdp(
    product: &ProbProduct,
    predicate: &[bool],
    weight: Option<&str>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<LongRunResult, UnboundedError> {
    let mut meter = default_refinement_meter(cancel);
    decide_long_run_mdp_with_meter(
        product, predicate, weight, objective, limits, cancel, &mut meter,
    )
}

/// Exact long-run optimization charged to the item's shared work scope.
#[allow(clippy::too_many_arguments)]
#[implements("FR-199-AC-2", "FR-199-AC-6", "FR-203-AC-29")]
pub(crate) fn decide_long_run_mdp_with_meter(
    product: &ProbProduct,
    predicate: &[bool],
    weight: Option<&str>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &mut Meter,
) -> Result<LongRunResult, UnboundedError> {
    decide_long_run_mdp_internal(
        product, predicate, weight, objective, limits, cancel, meter, None,
    )
}

pub(crate) fn decide_long_run_mdp_with_budget_and_meter(
    product: &ProbProduct,
    predicate: &[bool],
    weight: Option<&str>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &mut Meter,
    budget: &Budget,
) -> Result<LongRunResult, UnboundedError> {
    decide_long_run_mdp_internal(
        product,
        predicate,
        weight,
        objective,
        limits,
        cancel,
        meter,
        Some(budget),
    )
}

fn decide_long_run_mdp_internal(
    product: &ProbProduct,
    predicate: &[bool],
    weight: Option<&str>,
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &mut Meter,
    shared_budget: Option<&Budget>,
) -> Result<LongRunResult, UnboundedError> {
    long_run_mdp(
        product,
        predicate,
        FractionWeight::of_reward(weight),
        objective,
        limits,
        cancel,
        meter,
        shared_budget,
    )
}

/// Optimize actual elapsed weights on an admitted positive-progress product.
#[implements("FR-204-AC-41", "FR-199-AC-8")]
pub(crate) fn decide_delay_long_run_mdp(
    product: &ProbProduct,
    predicate: &[bool],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &mut Meter,
) -> Result<LongRunResult, UnboundedError> {
    long_run_mdp(
        product,
        predicate,
        FractionWeight::Elapsed,
        objective,
        limits,
        cancel,
        meter,
        None,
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
    cancel: &Cancel,
    meter: &mut Meter,
    shared_budget: Option<&Budget>,
) -> Result<LongRunResult, UnboundedError> {
    if predicate.len() != product.states.len() || product.kind != ProductKind::Mdp {
        return Err(UnboundedError::InvalidState);
    }
    let graph = Graph::new(product)?;
    let mecs = maximal_end_components_from_with_work(
        &graph,
        (0..product.states.len()).collect(),
        &mut || charge_refinement_work(meter, cancel),
    )?;
    if mecs.is_empty() && product.decided.is_empty() {
        return Err(UnboundedError::InvalidState);
    }
    let mut selected_policy = vec![None; predicate.len()];
    let mut components = Vec::new();
    let mut gain_bias = Vec::new();
    let mut zero_elapsed = Vec::new();
    for component in mecs {
        let optimized = optimize_mec_fraction_with_budget(
            &graph,
            &component,
            predicate,
            FractionObjective { weight, objective },
            limits,
            cancel,
            meter,
            shared_budget,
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
        }
        components.push(ComponentValue {
            states: component.iter().copied().map(ProbStateId).collect(),
            rho: rho.clone(),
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
        shared_budget.map_or_else(
            || PolicyBudget::new(limits, cancel),
            |budget| PolicyBudget::with_shared(limits, cancel, budget),
        ),
        meter,
    )?;
    Ok(LongRunResult {
        components,
        values: values.into_iter().map(ExtRational::Finite).collect(),
        policy: Some(policy),
        component_policy: Some(selected_policy),
        gain_bias,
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
    budget: PolicyBudget<'_>,
    meter: &mut Meter,
) -> Result<(Vec<Rational>, Vec<Option<usize>>), UnboundedError> {
    let PolicyBudget {
        max_iterations,
        max_rational_bits,
        dense,
        shared,
    } = budget;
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
            charge_refinement_work(meter, dense.cancel)?;
            node_of[*state] = count + m;
        }
        members.push(states.clone());
    }
    let nodes = count + 2 * mecs;
    let merged = |choice: &Choice<'_>| {
        let mut sums = std::collections::BTreeMap::<usize, Rational>::new();
        for edge in &choice.edges {
            let entry = sums.entry(node_of[edge.to.index()]).or_insert_with(zero);
            *entry = entry.add(&edge.probability);
        }
        sums.into_iter().collect::<Vec<_>>()
    };
    // Per node, its actions as successor distributions, and where each came
    // from: a state's own choice, or (for a component node) an exit.
    let mut actions: Vec<Vec<Vec<(usize, Rational)>>> = vec![Vec::new(); nodes];
    let mut origin: Vec<Vec<Option<(usize, usize)>>> = vec![Vec::new(); nodes];
    for state in 0..count {
        charge_refinement_work(meter, dense.cancel)?;
        if node_of[state] != state {
            continue;
        }
        for (index, choice) in graph.choices[state].iter().enumerate() {
            actions[state].push(merged(choice));
            origin[state].push(Some((state, index)));
        }
    }
    let mut fixed = vec![None; nodes];
    for (state, verdict) in &graph.product.decided {
        let slot = fixed
            .get_mut(state.index())
            .ok_or(UnboundedError::InvalidState)?;
        *slot = Some(match verdict {
            super::MonitorVerdict::Accept => one(),
            super::MonitorVerdict::Reject => zero(),
        });
    }
    for (m, states) in members.iter().enumerate() {
        charge_refinement_work(meter, dense.cancel)?;
        let node = count + m;
        if let Some(component) = components.get(m) {
            actions[node].push(vec![(count + mecs + m, one())]);
            origin[node].push(None);
            fixed[count + mecs + m] = Some(component.rho.clone());
        } else {
            // The unused stay slot is fixed, but no action may select it.
            fixed[count + mecs + m] = Some(zero());
        }
        for state in states {
            for (index, choice) in graph.choices[*state].iter().enumerate() {
                if choice
                    .edges
                    .iter()
                    .any(|edge| node_of[edge.to.index()] != node)
                {
                    actions[node].push(merged(choice));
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
            *slot = Some(zero());
        }
    }
    let mut policy = vec![0_usize; nodes];
    let mut iterations = 0_u64;
    let values = loop {
        charge_refinement_work(meter, dense.cancel)?;
        let transient = (0..nodes)
            .filter(|node| fixed[*node].is_none())
            .collect::<Vec<_>>();
        let mut positions = vec![None; nodes];
        for (position, node) in transient.iter().copied().enumerate() {
            positions[node] = Some(position);
        }
        let mut matrix = dense_system(transient.len(), dense)?;
        for (row, node) in transient.iter().copied().enumerate() {
            matrix[row][row] = one();
            for (to, probability) in &actions[node][policy[node]] {
                match fixed[*to].as_ref() {
                    Some(value) => {
                        matrix[row][transient.len()] =
                            matrix[row][transient.len()].add(&probability.mul(value))
                    }
                    None => {
                        let column = positions[*to].ok_or(UnboundedError::InvalidState)?;
                        matrix[row][column] = matrix[row][column].sub(probability);
                    }
                }
            }
        }
        let solved = solve_linear(matrix, dense)?;
        let mut values = fixed
            .iter()
            .map(|value| value.clone().unwrap_or_else(zero))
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
        if let Some(shared) = &shared {
            for value in &values {
                shared
                    .admit_size(Setting::ExactProbMaxRationalBits, value.max_part_bits())
                    .map_err(|stop| match stop {
                        BudgetStop::Cancelled(cause) => UnboundedError::Cancelled(cause),
                        _ => UnboundedError::MaxRationalBits,
                    })?;
            }
        }
        let mut improved = false;
        for node in transient {
            let value_of = |action: &[(usize, Rational)]| {
                action
                    .iter()
                    .fold(zero(), |sum, (to, p)| sum.add(&p.mul(&values[*to])))
            };
            let mut best = policy[node];
            let mut best_value = value_of(&actions[node][best]);
            for (index, action) in actions[node].iter().enumerate() {
                let value = value_of(action);
                let better = match objective {
                    UnboundedObjective::Min => value < best_value,
                    UnboundedObjective::Max => value > best_value,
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
        if let Some(shared) = &shared {
            shared
                .admit_size(Setting::ExactProbMaxPolicyIterations, iterations)
                .map_err(|stop| match stop {
                    BudgetStop::Cancelled(cause) => UnboundedError::Cancelled(cause),
                    _ => UnboundedError::MaxPolicyIterations,
                })?;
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
pub(crate) struct Choice<'a> {
    pub(crate) edges: Vec<&'a ProbEdge>,
}

pub(crate) struct Graph<'a> {
    pub(crate) product: &'a ProbProduct,
    pub(crate) choices: Vec<Vec<Choice<'a>>>,
}

impl<'a> Graph<'a> {
    pub(crate) fn new(product: &'a ProbProduct) -> Result<Self, UnboundedError> {
        Self::build(product, &[], false)
    }

    /// A numerical view of independently decided physical outcomes. Original
    /// source actions remain in the product for law and continuation checks.
    #[implements("FR-204-AC-44", "FR-924-AC-10")]
    pub(crate) fn with_absorbing_decisions(
        product: &'a ProbProduct,
    ) -> Result<Self, UnboundedError> {
        Self::build(product, &[], true)
    }

    /// The graph of `product` in which every state with a `terminal` value is
    /// absorbing: its outgoing edges are not choices.
    pub(crate) fn with_terminals(
        product: &'a ProbProduct,
        terminal: &[Option<Rational>],
    ) -> Result<Self, UnboundedError> {
        Self::build(product, terminal, false)
    }

    #[implements("FR-204-AC-44", "FR-196-AC-16")]
    fn build(
        product: &'a ProbProduct,
        terminal: &[Option<Rational>],
        absorb_decided: bool,
    ) -> Result<Self, UnboundedError> {
        let mut choices = Vec::with_capacity(product.states.len());
        for state in product.ids() {
            if terminal.get(state.index()).is_some_and(Option::is_some)
                || (absorb_decided && product.decided.iter().any(|(id, _)| *id == state))
            {
                choices.push(Vec::new());
                continue;
            }
            let edges = product.outgoing(state);
            let mut groups: Vec<Choice<'a>> = Vec::new();
            for edge in edges {
                if edge.from.index() >= product.states.len()
                    || edge.to.index() >= product.states.len()
                {
                    return Err(UnboundedError::InvalidState);
                }
                if edge.probability < zero() {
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
                let mass = group
                    .edges
                    .iter()
                    .fold(zero(), |sum, edge| sum.add(&edge.probability));
                if mass != one() {
                    return Err(UnboundedError::InvalidProbability);
                }
            }
            if !product.decided.iter().any(|(id, _)| *id == state) && groups.is_empty() {
                return Err(UnboundedError::MissingAction);
            }
            choices.push(groups);
        }
        Ok(Self { product, choices })
    }

    fn dtmc_prob0(&self, target: &[bool]) -> Result<Vec<bool>, UnboundedError> {
        let mut reaches_target = target.to_vec();
        loop {
            let mut changed = false;
            for state in self.product.ids() {
                let i = state.index();
                if reaches_target[i] || self.product.decided.iter().any(|(id, _)| *id == state) {
                    continue;
                }
                if self.choices[i][0]
                    .edges
                    .iter()
                    .any(|edge| reaches_target[edge.to.index()])
                {
                    reaches_target[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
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
    fn min_prob0(&self, target: &[bool]) -> Result<Vec<bool>, UnboundedError> {
        // A safe end component is found by iteratively deleting states with
        // no action whose positive-probability successors remain in the set.
        let mut safe = target
            .iter()
            .map(|is_target| !is_target)
            .collect::<Vec<_>>();
        loop {
            let mut next = safe.clone();
            for state in self.product.ids() {
                let i = state.index();
                if safe[i]
                    && !self.product.decided.iter().any(|(id, _)| *id == state)
                    && !self.choices[i]
                        .iter()
                        .any(|choice| choice.edges.iter().all(|edge| safe[edge.to.index()]))
                {
                    next[i] = false;
                }
            }
            if next == safe {
                break;
            }
            safe = next;
        }
        let mut reachable = safe.clone();
        loop {
            let mut next = reachable.clone();
            for state in self.product.ids() {
                let i = state.index();
                if !target[i]
                    && !reachable[i]
                    && self.choices[i]
                        .iter()
                        .any(|choice| choice.edges.iter().all(|edge| reachable[edge.to.index()]))
                {
                    next[i] = true;
                }
            }
            if next == reachable {
                return Ok(reachable);
            }
            reachable = next;
        }
    }

    /// States from which a scheduler can fail to reach the target with
    /// positive probability.
    pub(crate) fn can_avoid_target(&self, target: &[bool]) -> Result<Vec<bool>, UnboundedError> {
        let mut safe = target
            .iter()
            .map(|is_target| !is_target)
            .collect::<Vec<_>>();
        loop {
            let mut next = safe.clone();
            for state in self.product.ids() {
                let index = state.index();
                if safe[index]
                    && !self.product.decided.iter().any(|(id, _)| *id == state)
                    && !self.choices[index]
                        .iter()
                        .any(|choice| choice.edges.iter().all(|edge| safe[edge.to.index()]))
                {
                    next[index] = false;
                }
            }
            if next == safe {
                break;
            }
            safe = next;
        }
        // A finite positive-probability path into the safe set suffices;
        // other successors need not themselves permit target avoidance.
        let mut reachable = safe.clone();
        loop {
            let mut next = reachable.clone();
            for state in self.product.ids() {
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
    pub(crate) fn almost_sure_reach(&self, target: &[bool]) -> Result<Vec<bool>, UnboundedError> {
        self.almost_sure_reach_with_work(target, &mut || Ok(()))
    }

    #[implements("FR-203-AC-29", "FR-204-AC-45", "FR-924-AC-10")]
    pub(crate) fn almost_sure_reach_with_work(
        &self,
        target: &[bool],
        work: &mut impl FnMut() -> Result<(), UnboundedError>,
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
                    work()?;
                    let index = state.index();
                    if !candidate[index] || attractor[index] {
                        continue;
                    }
                    for choice in &self.choices[index] {
                        for _ in &choice.edges {
                            work()?;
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
pub(crate) fn same_action(left: &ProductAction, right: &ProductAction) -> bool {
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

pub(crate) fn policy_iteration(
    graph: &Graph<'_>,
    fixed: &[Option<Rational>],
    objective: UnboundedObjective,
    mut policy: Vec<Option<usize>>,
    budget: PolicyBudget,
) -> Result<PolicySolution, UnboundedError> {
    let PolicyBudget {
        max_iterations,
        max_rational_bits,
        dense,
        shared,
    } = budget;
    let count = graph.product.states.len();
    if graph.product.kind == ProductKind::Mdp && max_iterations == 0 {
        return Err(UnboundedError::MaxPolicyIterations);
    }
    let mut iterations = 0;
    loop {
        let values = evaluate_policy(graph, fixed, &policy, dense)?;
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
            let mut best_value = choice_value(&choices[best], &values)?;
            if best_value.max_part_bits() > max_rational_bits {
                return Err(UnboundedError::MaxRationalBits);
            }
            for (choice_index, choice) in choices.iter().enumerate() {
                let value = choice_value(choice, &values)?;
                if value.max_part_bits() > max_rational_bits {
                    return Err(UnboundedError::MaxRationalBits);
                }
                let better = match objective {
                    UnboundedObjective::Min => value < best_value,
                    UnboundedObjective::Max => value > best_value,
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
        if let Some(shared) = &shared {
            shared
                .admit_size(
                    Setting::ExactProbMaxPolicyIterations,
                    iterations.saturating_add(1),
                )
                .map_err(|stop| match stop {
                    BudgetStop::Cancelled(cause) => UnboundedError::Cancelled(cause),
                    _ => UnboundedError::MaxPolicyIterations,
                })?;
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

fn policy_iteration_reward(
    graph: &Graph<'_>,
    fixed: &[Option<Rational>],
    target: &[bool],
    infinite: &[bool],
    reward: &str,
    limits: PolicyLimits<'_>,
    mut policy: Vec<Option<usize>>,
) -> Result<RewardPolicySolution, UnboundedError> {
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
            let mut best_value = reward_choice_value(&choices[best], &values, target, reward)?;
            if let ExtRational::Finite(value) = &best_value {
                if value.max_part_bits() > limits.max_rational_bits {
                    return Err(UnboundedError::MaxRationalBits);
                }
            }
            for (choice_index, choice) in choices.iter().enumerate() {
                let value = reward_choice_value(choice, &values, target, reward)?;
                if let ExtRational::Finite(value) = &value {
                    if value.max_part_bits() > limits.max_rational_bits {
                        return Err(UnboundedError::MaxRationalBits);
                    }
                }
                let ordering = compare_ext_rational(&value, &best_value);
                let better = match limits.objective {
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
        if let Some(shared) = &limits.shared {
            shared
                .admit_size(
                    Setting::ExactProbMaxPolicyIterations,
                    iterations.saturating_add(1),
                )
                .map_err(|stop| match stop {
                    BudgetStop::Cancelled(cause) => UnboundedError::Cancelled(cause),
                    _ => UnboundedError::MaxPolicyIterations,
                })?;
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

fn evaluate_reward_policy(
    graph: &Graph<'_>,
    fixed: &[Option<Rational>],
    target: &[bool],
    infinite: &[bool],
    reward: &str,
    policy: &[Option<usize>],
    dense: Dense<'_>,
) -> Result<Vec<ExtRational>, UnboundedError> {
    let policy_infinite = policy_infinite_states(graph, target, infinite, policy)?;
    let transient = (0..fixed.len())
        .filter(|index| fixed[*index].is_none() && !policy_infinite[*index])
        .collect::<Vec<_>>();
    let mut positions = vec![None; fixed.len()];
    for (position, state) in transient.iter().copied().enumerate() {
        positions[state] = Some(position);
    }
    let mut matrix = dense_system(transient.len(), dense)?;
    for (row, state) in transient.iter().copied().enumerate() {
        matrix[row][row] = one();
        let choice_index = policy[state].ok_or(UnboundedError::MissingAction)?;
        let choice = graph.choices[state]
            .get(choice_index)
            .ok_or(UnboundedError::MissingAction)?;
        for edge in &choice.edges {
            matrix[row][transient.len()] = matrix[row][transient.len()]
                .add(&edge.probability.mul(&reward_value(edge, reward)?));
            if !target[edge.to.index()] && !policy_infinite[edge.to.index()] {
                if let Some(column) = positions[edge.to.index()] {
                    matrix[row][column] = matrix[row][column].sub(&edge.probability);
                }
            }
        }
    }
    let solved = solve_linear(matrix, dense)?;
    let mut values = fixed
        .iter()
        .enumerate()
        .map(|(state, value)| {
            if policy_infinite[state] {
                ExtRational::PlusInfinity
            } else {
                ExtRational::Finite(value.clone().unwrap_or_else(zero))
            }
        })
        .collect::<Vec<_>>();
    for (position, state) in transient.into_iter().enumerate() {
        values[state] = ExtRational::Finite(solved[position].clone());
    }
    Ok(values)
}

fn policy_infinite_states(
    graph: &Graph<'_>,
    target: &[bool],
    globally_infinite: &[bool],
    policy: &[Option<usize>],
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
    for component in restricted_scc(&members, &adjacency) {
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
) -> Result<ExtRational, UnboundedError> {
    let mut total = zero();
    for edge in &choice.edges {
        let continuation = if target[edge.to.index()] {
            ExtRational::Finite(zero())
        } else {
            values[edge.to.index()].clone()
        };
        match continuation {
            ExtRational::Finite(continuation) => {
                total = total.add(
                    &edge
                        .probability
                        .mul(&reward_value(edge, reward)?.add(&continuation)),
                );
            }
            ExtRational::PlusInfinity => return Ok(ExtRational::PlusInfinity),
        }
    }
    Ok(ExtRational::Finite(total))
}

fn compare_ext_rational(left: &ExtRational, right: &ExtRational) -> std::cmp::Ordering {
    match (left, right) {
        (ExtRational::Finite(left), ExtRational::Finite(right)) => left.cmp(right),
        (ExtRational::Finite(_), ExtRational::PlusInfinity) => std::cmp::Ordering::Less,
        (ExtRational::PlusInfinity, ExtRational::Finite(_)) => std::cmp::Ordering::Greater,
        (ExtRational::PlusInfinity, ExtRational::PlusInfinity) => std::cmp::Ordering::Equal,
    }
}

fn evaluate_policy(
    graph: &Graph<'_>,
    fixed: &[Option<Rational>],
    policy: &[Option<usize>],
    dense: Dense<'_>,
) -> Result<Vec<Rational>, UnboundedError> {
    let count = fixed.len();
    let transient = (0..count)
        .filter(|index| fixed[*index].is_none())
        .collect::<Vec<_>>();
    let mut positions = vec![None; count];
    for (position, state) in transient.iter().copied().enumerate() {
        positions[state] = Some(position);
    }
    let mut matrix = dense_system(transient.len(), dense)?;
    for (row, state) in transient.iter().copied().enumerate() {
        matrix[row][row] = one();
        let choice_index = policy[state].ok_or(UnboundedError::MissingAction)?;
        let choice = graph.choices[state]
            .get(choice_index)
            .ok_or(UnboundedError::MissingAction)?;
        for edge in &choice.edges {
            match fixed[edge.to.index()].as_ref() {
                Some(value) => {
                    matrix[row][transient.len()] =
                        matrix[row][transient.len()].add(&edge.probability.mul(value))
                }
                None => {
                    let column = positions[edge.to.index()].ok_or(UnboundedError::InvalidState)?;
                    matrix[row][column] = matrix[row][column].sub(&edge.probability);
                }
            }
        }
    }
    let solved = solve_linear(matrix, dense)?;
    let mut values = fixed
        .iter()
        .map(|value| value.clone().unwrap_or_else(zero))
        .collect::<Vec<_>>();
    for (position, state) in transient.into_iter().enumerate() {
        values[state] = solved[position].clone();
    }
    Ok(values)
}

#[implements("FR-203-AC-28")]
fn solve_linear(
    matrix: Vec<Vec<Rational>>,
    dense: Dense<'_>,
) -> Result<Vec<Rational>, UnboundedError> {
    solve_linear_with_work(matrix, dense, &mut |_, _| Ok(()))
}

/// Use the caller's existing meter inside the numerical solve, before each
/// potentially growing integer or rational intermediate is formed. The same
/// Bareiss implementation serves the older callers with their existing budget.
#[implements("FR-203-AC-29", "FR-204-AC-45", "FR-199-AC-2", "FR-199-AC-6")]
fn solve_linear_accounted(
    matrix: Vec<Vec<Rational>>,
    dense: Dense<'_>,
    max_bits: u64,
    meter: &mut Meter,
) -> Result<Vec<Rational>, UnboundedError> {
    solve_linear_with_work(matrix, dense, &mut |point, bits| {
        dense.check()?;
        if bits > max_bits {
            return Err(UnboundedError::MaxRationalBits);
        }
        meter
            .charge(Charge::new(point).size(filament_exact::LimitKind::IntegerBits, bits))
            .map_err(|error| match dense.cancel.tripped() {
                Some(cause) => UnboundedError::Cancelled(cause),
                None => UnboundedError::Accounting(Box::new(error)),
            })
    })
}

#[implements("FR-203-AC-28", "FR-203-AC-29", "FR-204-AC-45")]
fn solve_linear_with_work(
    matrix: Vec<Vec<Rational>>,
    dense: Dense<'_>,
    work: &mut impl FnMut(ChargePoint, u64) -> Result<(), UnboundedError>,
) -> Result<Vec<Rational>, UnboundedError> {
    let size = matrix.len();
    if matrix.iter().any(|row| row.len() != size + 1) {
        return Err(UnboundedError::Singular);
    }
    let mut integer_matrix = Vec::with_capacity(size);
    for row in matrix {
        dense.check()?;
        let mut common_denominator = BigInt::from(1_u8);
        for value in &row {
            work(
                ChargePoint::RationalArithmeticOperands,
                value.max_part_bits(),
            )?;
            let denominator = value.denominator().as_big();
            // lcm computes a product after gcd reduction. Its unreduced product
            // is bounded here too, before num-bigint can allocate it.
            work(
                ChargePoint::RationalArithmeticNormalize,
                common_denominator.bits().saturating_add(denominator.bits()),
            )?;
            common_denominator = common_denominator.lcm(denominator);
        }
        let mut integer_row = Vec::with_capacity(row.len());
        for value in &row {
            work(
                ChargePoint::IntegerDivisionArithmetic,
                common_denominator.bits(),
            )?;
            let multiplier = &common_denominator / value.denominator().as_big();
            work(
                ChargePoint::IntegerArithmeticArithmetic,
                value
                    .numerator()
                    .magnitude_bits()
                    .saturating_add(multiplier.bits()),
            )?;
            integer_row.push(value.numerator().as_big() * multiplier);
        }
        integer_matrix.push(integer_row);
    }

    // Bareiss elimination keeps every intermediate an integer and limits
    // coefficient growth compared with rational Gaussian elimination.
    let mut previous_pivot = BigInt::from(1_u8);
    for column in 0..size.saturating_sub(1) {
        let mut pivot_row = None;
        for (row, values) in integer_matrix.iter().enumerate().skip(column) {
            work(ChargePoint::GraphEdge, 0)?;
            if !values[column].eq(&BigInt::from(0_u8)) {
                pivot_row = Some(row);
                break;
            }
        }
        let pivot_row = pivot_row.ok_or(UnboundedError::Singular)?;
        integer_matrix.swap(column, pivot_row);
        let pivot = integer_matrix[column][column].clone();
        for row in column + 1..size {
            #[cfg(feature = "test-support")]
            let _poll = PivotPoll::enter();
            dense.check()?;
            for entry in column + 1..=size {
                work(
                    ChargePoint::IntegerArithmeticArithmetic,
                    pivot
                        .bits()
                        .saturating_add(integer_matrix[row][entry].bits()),
                )?;
                let left = &pivot * &integer_matrix[row][entry];
                work(
                    ChargePoint::IntegerArithmeticArithmetic,
                    integer_matrix[row][column]
                        .bits()
                        .saturating_add(integer_matrix[column][entry].bits()),
                )?;
                let right = &integer_matrix[row][column] * &integer_matrix[column][entry];
                work(
                    ChargePoint::IntegerArithmeticArithmetic,
                    left.bits().max(right.bits()).saturating_add(1),
                )?;
                let numerator = left - right;
                work(ChargePoint::IntegerDivisionArithmetic, numerator.bits())?;
                let (quotient, remainder) = numerator.div_rem(&previous_pivot);
                if !remainder.eq(&BigInt::from(0_u8)) {
                    return Err(UnboundedError::Singular);
                }
                integer_matrix[row][entry] = quotient;
            }
            integer_matrix[row][column] = BigInt::from(0_u8);
        }
        previous_pivot = pivot;
    }
    if size > 0 && integer_matrix[size - 1][size - 1].eq(&BigInt::from(0_u8)) {
        return Err(UnboundedError::Singular);
    }
    let mut solution = vec![zero(); size];
    for row in (0..size).rev() {
        let mut value = rational_from_big_integer(integer_matrix[row][size].clone());
        for column in row + 1..size {
            let coefficient = rational_from_big_integer(integer_matrix[row][column].clone());
            let multiply =
                filament_exact::RationalArithmetic::Multiply(&coefficient, &solution[column]);
            work(
                ChargePoint::RationalArithmeticArithmetic,
                filament_exact::rational_arithmetic_bits(multiply)
                    .to_u64()
                    .unwrap_or(u64::MAX),
            )?;
            let product = coefficient.mul(&solution[column]);
            let subtract = filament_exact::RationalArithmetic::Subtract(&value, &product);
            work(
                ChargePoint::RationalArithmeticArithmetic,
                filament_exact::rational_arithmetic_bits(subtract)
                    .to_u64()
                    .unwrap_or(u64::MAX),
            )?;
            value = value.sub(&product);
        }
        let diagonal = rational_from_big_integer(integer_matrix[row][row].clone());
        work(
            ChargePoint::RationalArithmeticArithmetic,
            filament_exact::rational_arithmetic_bits(filament_exact::RationalArithmetic::Divide(
                &value, &diagonal,
            ))
            .to_u64()
            .unwrap_or(u64::MAX),
        )?;
        solution[row] = value.div(&diagonal).ok_or(UnboundedError::Singular)?;
    }
    Ok(solution)
}

#[cfg(feature = "test-support")]
thread_local! {
    static PIVOT_POLL: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether this thread is polling cancellation during a Bareiss pivot row.
#[cfg(feature = "test-support")]
pub fn polling_dense_elimination() -> bool {
    PIVOT_POLL.with(std::cell::Cell::get)
}

#[cfg(feature = "test-support")]
struct PivotPoll;

#[cfg(feature = "test-support")]
impl PivotPoll {
    fn enter() -> Self {
        PIVOT_POLL.with(|polling| polling.set(true));
        Self
    }
}

#[cfg(feature = "test-support")]
impl Drop for PivotPoll {
    fn drop(&mut self) {
        PIVOT_POLL.with(|polling| polling.set(false));
    }
}

fn rational_from_big_integer(value: BigInt) -> Rational {
    Rational::from_integer(Integer::from_big(value))
}

fn choice_value(choice: &Choice<'_>, values: &[Rational]) -> Result<Rational, UnboundedError> {
    choice.edges.iter().try_fold(zero(), |sum, edge| {
        let value = values
            .get(edge.to.index())
            .ok_or(UnboundedError::InvalidState)?;
        Ok(sum.add(&edge.probability.mul(value)))
    })
}

fn interval_sweep(
    graph: &Graph<'_>,
    fixed: &[Option<Rational>],
    lower: &[Rational],
    upper: &[Rational],
    objective: UnboundedObjective,
    precision: u32,
    mecs: &[Vec<usize>],
) -> Result<IntervalStep, UnboundedError> {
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
            lower_values.push(choice_value(choice, lower)?);
            upper_values.push(choice_value(choice, upper)?);
        }
        let selected_lower = select_value(&lower_values, objective);
        let selected_upper = select_value(&upper_values, objective);
        next_lower[index] = round_rational(&selected_lower, precision, false);
        next_upper[index] = round_rational(&selected_upper, precision, true);
        let witness_values = match objective {
            UnboundedObjective::Max => &upper_values,
            UnboundedObjective::Min => &lower_values,
        };
        policy[index] = select_index(witness_values, objective);
    }
    if objective == UnboundedObjective::Max {
        for component in mecs {
            let member = component
                .iter()
                .copied()
                .collect::<std::collections::BTreeSet<_>>();
            let macro_value = component
                .iter()
                .filter_map(|state| upper.get(*state))
                .max()
                .cloned()
                .unwrap_or_else(one);
            let mut best: Option<(usize, usize, Rational)> = None;
            for state in component {
                let state_choices = &graph.choices[*state];
                let lower_action_values = state_choices
                    .iter()
                    .map(|choice| choice_value(choice, lower))
                    .collect::<Result<Vec<_>, _>>()?;
                next_lower[*state] = round_rational(
                    &select_value(&lower_action_values, objective),
                    precision,
                    false,
                );
                for (choice_index, choice) in graph.choices[*state].iter().enumerate() {
                    if choice
                        .edges
                        .iter()
                        .all(|edge| member.contains(&edge.to.index()))
                    {
                        continue;
                    }
                    let value = choice.edges.iter().try_fold(zero(), |sum, edge| {
                        let continuation = if member.contains(&edge.to.index()) {
                            macro_value.clone()
                        } else {
                            upper
                                .get(edge.to.index())
                                .cloned()
                                .ok_or(UnboundedError::InvalidState)?
                        };
                        Ok::<Rational, UnboundedError>(
                            sum.add(&edge.probability.mul(&continuation)),
                        )
                    })?;
                    let replace = best.as_ref().is_none_or(|(_, _, current)| value > *current);
                    if replace {
                        best = Some((*state, choice_index, value));
                    }
                }
            }
            if let Some((owner, owner_choice, best_value)) = best {
                let collapsed = round_rational(&best_value, precision, true);
                for state in component {
                    next_upper[*state] = collapsed.clone();
                }
                expand_one_mec_policy(graph, component, owner, owner_choice, &mut policy)?;
            }
        }
    }
    Ok((next_lower, next_upper, policy))
}

fn select_value(values: &[Rational], objective: UnboundedObjective) -> Rational {
    values
        .iter()
        .min_by(|left, right| match objective {
            UnboundedObjective::Min => left.cmp(right),
            UnboundedObjective::Max => right.cmp(left),
        })
        .cloned()
        .unwrap_or_else(zero)
}

fn select_index(values: &[Rational], objective: UnboundedObjective) -> Option<usize> {
    let mut selected = None;
    for (index, value) in values.iter().enumerate() {
        let replace = selected.is_none_or(|current| match objective {
            UnboundedObjective::Min => value < &values[current],
            UnboundedObjective::Max => value > &values[current],
        });
        if replace {
            selected = Some(index);
        }
    }
    selected
}

fn round_rational(value: &Rational, precision: u32, upward: bool) -> Rational {
    round_dyadic(value, precision, upward).rational()
}

fn round_dyadic(value: &Rational, precision: u32, upward: bool) -> super::Dyadic {
    let scale = BigInt::from(1_u8) << precision;
    let numerator = value.numerator().as_big() * &scale;
    let denominator = value.denominator().as_big();
    let quotient = if upward {
        numerator.div_ceil(denominator)
    } else {
        numerator.div_floor(denominator)
    };
    super::Dyadic {
        mantissa: quotient,
        exponent: precision,
    }
}

fn initial_intervals_decide(
    product: &ProbProduct,
    lower: &[Rational],
    upper: &[Rational],
    threshold: &Rational,
) -> bool {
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
    indices.into_iter().all(|index| {
        lower
            .get(index)
            .zip(upper.get(index))
            .is_some_and(|(low, high)| threshold < low || threshold > high)
    })
}

fn reward_value(edge: &ProbEdge, reward: &str) -> Result<Rational, UnboundedError> {
    let value = edge
        .rewards
        .iter()
        .find(|(name, _)| name.as_str() == reward)
        .map(|(_, value)| value);
    let Some(value) = value else {
        return Ok(zero());
    };
    match value {
        Value::Integer(value) => Ok(Rational::from_integer(value.clone())),
        Value::Quantity(value) => Ok(value.magnitude().clone()),
        _ => Err(UnboundedError::MissingReward),
    }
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

pub(crate) fn maximal_end_components(graph: &Graph<'_>) -> Result<Vec<Vec<usize>>, UnboundedError> {
    maximal_end_components_from(
        graph,
        (0..graph.product.states.len()).collect::<std::collections::BTreeSet<_>>(),
    )
}

pub(crate) fn maximal_end_components_from(
    graph: &Graph<'_>,
    initial: std::collections::BTreeSet<usize>,
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    maximal_end_components_from_with_work(graph, initial, &mut || Ok(()))
}

#[cfg(test)]
pub(crate) fn maximal_end_components_from_with_meter(
    graph: &Graph<'_>,
    initial: std::collections::BTreeSet<usize>,
    meter: &mut Meter,
    cancel: &Cancel,
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    maximal_end_components_from_with_work(graph, initial, &mut || {
        charge_refinement_work(meter, cancel)
    })
}

pub(crate) fn charge_refinement_work(
    meter: &mut Meter,
    cancel: &Cancel,
) -> Result<(), UnboundedError> {
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return Err(UnboundedError::Cancelled(cause));
        }
    }
    meter
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one()))
        .map_err(|_| match cancel.tripped() {
            Some(cause) => UnboundedError::Cancelled(cause),
            None => UnboundedError::WorkLimit,
        })
}

#[implements("FR-1041-AC-6")]
pub(crate) fn maximal_end_components_from_with_work(
    graph: &Graph<'_>,
    initial: std::collections::BTreeSet<usize>,
    work: &mut impl FnMut() -> Result<(), UnboundedError>,
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    let mut pending = vec![initial];
    let mut result = Vec::new();
    while let Some(mut candidate) = pending.pop() {
        work()?;
        loop {
            let mut retained = std::collections::BTreeSet::new();
            for state in candidate.iter().copied() {
                work()?;
                let mut closed = false;
                for choice in &graph.choices[state] {
                    work()?;
                    let mut internal = true;
                    for edge in &choice.edges {
                        work()?;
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
            work()?;
            for choice in &graph.choices[state] {
                work()?;
                let mut internal = true;
                for edge in &choice.edges {
                    work()?;
                    internal &= candidate.contains(&edge.to.index());
                }
                if internal {
                    for edge in &choice.edges {
                        work()?;
                        let target = edge.to.index();
                        adjacency[state].push(target);
                    }
                }
            }
        }
        let components = restricted_scc_with_work(&candidate, &adjacency, work)?;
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
    rho: Rational,
    numerator: Rational,
    denominator: Rational,
    choices: Vec<Option<usize>>,
    recurrent: Vec<usize>,
    rewards: Vec<Rational>,
    weights: Vec<Rational>,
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
                .checked_mul(std::mem::size_of::<Rational>())?,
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
/// Per component state, the choices whose every edge stays in the component.
fn internal_actions(
    graph: &Graph<'_>,
    component: &[usize],
) -> Result<Vec<Vec<usize>>, UnboundedError> {
    let members = component
        .iter()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    component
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
        .collect::<Result<Vec<_>, _>>()
}

pub(crate) fn optimize_mec_fraction(
    graph: &Graph<'_>,
    component: &[usize],
    predicate: &[bool],
    fraction: FractionObjective<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &mut Meter,
) -> Result<MecOptimization, UnboundedError> {
    optimize_mec_fraction_with_budget(
        graph, component, predicate, fraction, limits, cancel, meter, None,
    )
}

pub(crate) fn optimize_mec_fraction_with_budget(
    graph: &Graph<'_>,
    component: &[usize],
    predicate: &[bool],
    fraction: FractionObjective<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &mut Meter,
    shared_budget: Option<&Budget>,
) -> Result<MecOptimization, UnboundedError> {
    let FractionObjective { weight, objective } = fraction;
    let limit = shared_budget.map_or(limits.max_policy_iterations, |budget| {
        budget.bound(Setting::ExactProbMaxPolicyIterations)
    });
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
                    charge_refinement_work(meter, cancel)?;
                    positive |= !edge.probability.is_zero() && !weight.at(edge)?.is_zero();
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
                    charge_refinement_work(meter, cancel)?;
                    if weight.at(edge)?.is_zero() {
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
            route_within_component_with_work(graph, component, &[owner], &mut policy, &mut || {
                charge_refinement_work(meter, cancel)
            })?;
            return Ok((
                if letter == Some(true) { one() } else { zero() },
                policy,
                vec![zero(); component.len()],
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
                    if !reward_value(edge, name)?.is_zero() {
                        all_zero = false;
                    }
                }
            }
        }
        has_internal_edge && all_zero
    } else {
        false
    };
    let mut indices = vec![0_usize; component.len()];
    let mut candidates = Vec::new();
    let mut candidate_bytes = 0_u64;
    let mut examined = 0_u64;
    'policies: loop {
        charge_refinement_work(meter, cancel)?;
        examined = examined.saturating_add(1);
        if examined > limit {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        if let Some(budget) = shared_budget {
            budget
                .admit_size(Setting::ExactProbMaxPolicyIterations, examined)
                .map_err(|stop| match stop {
                    BudgetStop::Cancelled(cause) => UnboundedError::Cancelled(cause),
                    _ => UnboundedError::MaxPolicyIterations,
                })?;
        }
        let policy_bytes = graph
            .product
            .states
            .len()
            .checked_mul(std::mem::size_of::<Option<usize>>())
            .and_then(|bytes| u64::try_from(bytes).ok());
        if policy_bytes
            .and_then(|bytes| bytes.checked_add(candidate_bytes))
            .is_none_or(|bytes| bytes > limits.document.storage_bytes)
        {
            return Err(UnboundedError::MaxWorkingBytes);
        }
        let mut policy = vec![None; graph.product.states.len()];
        for (local, state) in component.iter().copied().enumerate() {
            policy[state] = Some(internal[local][indices[local]]);
        }
        // FR-199 assigns one extremal rho to a communicating MEC. A policy
        // with one bottom class and transient states realizes that scalar
        // from every starting state: the MEC's internal choices can route
        // each state almost surely to the selected recurrent sub-MEC. A
        // policy with multiple bottom classes instead has state-dependent
        // values, so it is not itself a candidate scalar; the enumeration
        // also considers the policies that route all states to either
        // extremal class.
        let bottom_components = policy_bottom_components(graph, component, &policy, meter, cancel)?;
        if bottom_components.len() == 1 {
            let recurrent = &bottom_components[0];
            let stationary = stationary_distribution_with_policy(
                graph,
                recurrent,
                &policy,
                Dense::new(limits, cancel),
            )?;
            if stationary
                .iter()
                .any(|value| value.max_part_bits() > max_rational_bits)
            {
                return Err(UnboundedError::MaxRationalBits);
            }
            let mut numerator = zero();
            let mut denominator = zero();
            let mut rewards = vec![zero(); component.len()];
            let mut weights = vec![zero(); component.len()];
            for (component_local, state) in component.iter().copied().enumerate() {
                charge_refinement_work(meter, cancel)?;
                let action = policy[state].ok_or(UnboundedError::MissingAction)?;
                let choice = graph.choices[state]
                    .get(action)
                    .ok_or(UnboundedError::MissingAction)?;
                let mut step_weight = zero();
                for edge in &choice.edges {
                    let edge_weight = if unweighted_component {
                        one()
                    } else {
                        weight.at(edge)?
                    };
                    step_weight = step_weight.add(&edge.probability.mul(&edge_weight));
                }
                let step_reward = if predicate[state] {
                    step_weight.clone()
                } else {
                    zero()
                };
                if let Some(local) = recurrent.iter().position(|candidate| *candidate == state) {
                    numerator = numerator.add(&stationary[local].mul(&step_reward));
                    denominator = denominator.add(&stationary[local].mul(&step_weight));
                }
                rewards[component_local] = step_reward;
                weights[component_local] = step_weight;
            }
            if denominator.is_zero() {
                if matches!(weight, FractionWeight::Elapsed) {
                    if next_fraction_policy(&mut indices, &internal) {
                        continue 'policies;
                    }
                    break 'policies;
                }
                // If a recurrent policy has no positive reward weight, use
                // its unweighted stationary occupancy. Keep the same
                // numerator/denominator representation so policy
                // improvement and its bias certificate use one objective.
                numerator = zero();
                denominator = zero();
                for (component_local, state) in component.iter().copied().enumerate() {
                    weights[component_local] = one();
                    rewards[component_local] = if predicate[state] { one() } else { zero() };
                    if let Some(local) = recurrent.iter().position(|candidate| *candidate == state)
                    {
                        numerator =
                            numerator.add(&stationary[local].mul(&rewards[component_local]));
                        denominator = denominator.add(&stationary[local]);
                    }
                }
            }
            let rho = numerator
                .div(&denominator)
                .ok_or(UnboundedError::ZeroWeightComponent)?;
            if numerator.max_part_bits() > max_rational_bits
                || denominator.max_part_bits() > max_rational_bits
                || rho.max_part_bits() > max_rational_bits
            {
                return Err(UnboundedError::MaxRationalBits);
            }
            let candidate = FractionPolicy {
                rho,
                numerator,
                denominator,
                choices: policy,
                recurrent: recurrent.clone(),
                rewards,
                weights,
            };
            let retained =
                fraction_policy_bytes(&candidate).ok_or(UnboundedError::MaxWorkingBytes)?;
            if retained
                .checked_add(candidate_bytes)
                .is_none_or(|bytes| bytes > limits.document.storage_bytes)
            {
                return Err(UnboundedError::MaxWorkingBytes);
            }
            if matches!(weight, FractionWeight::Elapsed) {
                // Ratios are already exact. Keep only the extremal scalar;
                // the sharp bias/policy is reconstructed separately below
                // and is allowed to have several recurrent classes.
                let replace =
                    candidates
                        .first()
                        .is_none_or(|best: &FractionPolicy| match objective {
                            UnboundedObjective::Min => candidate.rho < best.rho,
                            UnboundedObjective::Max => candidate.rho > best.rho,
                        });
                let endpoint = match objective {
                    UnboundedObjective::Min => candidate.rho.is_zero(),
                    UnboundedObjective::Max => candidate.rho == one(),
                };
                if replace {
                    candidates.clear();
                    candidate_bytes = retained;
                    candidates.push(candidate);
                }
                // An elapsed Boolean fraction lies in [0, 1]. This
                // positive-denominator policy attains the absolute bound,
                // so later policies cannot improve its exact scalar.
                if endpoint {
                    break 'policies;
                }
            } else {
                candidate_bytes += retained;
                candidates.push(candidate);
            }
        }
        if !next_fraction_policy(&mut indices, &internal) {
            break;
        }
    }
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
            Dense::new(limits, cancel),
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
            cancel,
            meter,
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
            cancel,
            meter,
            examined,
            FractionWeight::Elapsed,
        )?;
        return Ok((rho, policy, bias, examined));
    }
    let mut rho = candidates[0].rho.clone();
    let mut rounds = 0_u64;
    loop {
        charge_refinement_work(meter, cancel)?;
        let mut best: Option<(&FractionPolicy, Rational)> = None;
        for candidate in &candidates {
            let gain = candidate.numerator.sub(&rho.mul(&candidate.denominator));
            let replace = best.as_ref().is_none_or(|(_, current)| match objective {
                UnboundedObjective::Min => gain < *current,
                UnboundedObjective::Max => gain > *current,
            });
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
                Dense::new(limits, cancel),
            )?;
            let linear_weight = if unweighted_component {
                FractionWeight::Positions
            } else {
                weight
            };
            // A mixed zero/positive reward objective additionally uses
            // FR-411's recurrent fallback classification. It is not the
            // elapsed objective's positive-progress linear functional.
            let linear = match linear_weight {
                FractionWeight::Reward(_) => !zero_weight_end_component(
                    graph,
                    component,
                    &internal,
                    linear_weight,
                    limits,
                    cancel,
                    meter,
                )?,
                _ => true,
            };
            if linear
                && !fraction_bias_holds(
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
                    cancel,
                    meter,
                )?
            {
                let (policy, bias, rounds) = fraction_bias(
                    graph,
                    component,
                    predicate,
                    &internal,
                    &candidate.rho,
                    objective,
                    limits,
                    cancel,
                    meter,
                    examined.saturating_add(rounds),
                    linear_weight,
                )?;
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
#[implements("FR-199-AC-6")]
fn zero_weight_end_component(
    graph: &Graph<'_>,
    component: &[usize],
    internal: &[Vec<usize>],
    weight: FractionWeight<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &mut Meter,
) -> Result<bool, UnboundedError> {
    let inline = graph
        .product
        .states
        .len()
        .checked_mul(std::mem::size_of::<Vec<Choice<'_>>>())
        .and_then(|bytes| u64::try_from(bytes).ok());
    if inline.is_none_or(|bytes| bytes > limits.document.storage_bytes) {
        return Err(UnboundedError::MaxWorkingBytes);
    }
    let mut choices = vec![Vec::new(); graph.product.states.len()];
    let mut retained = inline.unwrap_or(0);
    for (local, state) in component.iter().copied().enumerate() {
        for action in &internal[local] {
            charge_refinement_work(meter, cancel)?;
            let choice = &graph.choices[state][*action];
            let mut all_zero = true;
            for edge in &choice.edges {
                charge_refinement_work(meter, cancel)?;
                all_zero &= weight.at(edge)?.is_zero();
            }
            if all_zero {
                let bytes = std::mem::size_of::<Choice<'_>>().saturating_add(
                    choice
                        .edges
                        .len()
                        .saturating_mul(std::mem::size_of::<&ProbEdge>()),
                );
                retained = retained
                    .checked_add(u64::try_from(bytes).unwrap_or(u64::MAX))
                    .ok_or(UnboundedError::MaxWorkingBytes)?;
                if retained > limits.document.storage_bytes {
                    return Err(UnboundedError::MaxWorkingBytes);
                }
                choices[state].push(choice.clone());
            }
        }
    }
    let zero_graph = Graph {
        product: graph.product,
        choices,
    };
    Ok(!maximal_end_components_from_with_work(
        &zero_graph,
        component.iter().copied().collect(),
        &mut || charge_refinement_work(meter, cancel),
    )?
    .is_empty())
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-199-AC-2", "FR-199-AC-6", "FR-204-AC-41")]
fn fraction_bias_holds(
    graph: &Graph<'_>,
    component: &[usize],
    predicate: &[bool],
    internal: &[Vec<usize>],
    rho: &Rational,
    bias: &[Rational],
    policy: &[Option<usize>],
    objective: UnboundedObjective,
    weight: FractionWeight<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    meter: &mut Meter,
) -> Result<bool, UnboundedError> {
    let mut local_of = vec![None; graph.product.states.len()];
    for (local, state) in component.iter().copied().enumerate() {
        local_of[state] = Some(local);
    }
    for (local, state) in component.iter().copied().enumerate() {
        for action in &internal[local] {
            charge_refinement_work(meter, cancel)?;
            let rate = (if predicate[state] { one() } else { zero() }).sub(rho);
            let mut right = zero();
            for edge in &graph.choices[state][*action].edges {
                charge_refinement_work(meter, cancel)?;
                let target = local_of[edge.to.index()].ok_or(UnboundedError::InvalidState)?;
                right = right.add(
                    &edge
                        .probability
                        .mul(&rate.mul(&weight.at(edge)?).add(&bias[target])),
                );
                if right.max_part_bits() > limits.max_rational_bits {
                    return Err(UnboundedError::MaxRationalBits);
                }
            }
            let own = &bias[local];
            if match objective {
                UnboundedObjective::Max => *own < right,
                UnboundedObjective::Min => *own > right,
            } || policy[state] == Some(*action) && *own != right
            {
                return Ok(false);
            }
        }
    }
    Ok(true)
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
    cancel: &Cancel,
    meter: &mut Meter,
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
        charge_refinement_work(meter, cancel)?;
        *examined = (*examined).saturating_add(1);
        if *examined > limits.max_policy_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        for (local, state) in component.iter().copied().enumerate() {
            charge_refinement_work(meter, cancel)?;
            policy[state] = Some(actions[local][indices[local]]);
        }
        let bottoms = policy_bottom_components(graph, component, &policy, meter, cancel)?;
        let mut proper = !bottoms.is_empty();
        for bottom in bottoms {
            let mut positive = false;
            for state in bottom {
                let action = policy[state].ok_or(UnboundedError::MissingAction)?;
                for edge in &graph.choices[state][action].edges {
                    charge_refinement_work(meter, cancel)?;
                    let elapsed = FractionWeight::Elapsed.at(edge)?;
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
/// every inequality and one equality at every state before returning it.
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
    cancel: &Cancel,
    meter: &mut Meter,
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
    let dense = Dense::new(limits, cancel);
    let mut active = (0..rows).collect::<Vec<_>>();
    loop {
        charge_refinement_work(meter, cancel)?;
        examined = examined.saturating_add(1);
        if examined > limits.max_policy_iterations {
            return Err(UnboundedError::MaxPolicyIterations);
        }
        let mut matrix = dense_system(count, dense)?;
        for (row, selected) in active.iter().copied().enumerate() {
            let (local, action) = constraints[selected];
            let state = component[local];
            matrix[row][local] = one();
            let mut elapsed = zero();
            for edge in &graph.choices[state][action].edges {
                charge_refinement_work(meter, cancel)?;
                let target = local_of[edge.to.index()].ok_or(UnboundedError::InvalidState)?;
                matrix[row][target] = matrix[row][target].sub(&edge.probability);
                elapsed = elapsed.add(&edge.probability.mul(&weight.at(edge)?));
            }
            matrix[row][count] = (if predicate[state] { one() } else { zero() })
                .sub(rho)
                .mul(&elapsed);
        }
        matrix[count - 1][0] = one();
        let solution = solve_linear_accounted(matrix, dense, limits.max_rational_bits, meter);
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
                    charge_refinement_work(meter, cancel)?;
                    let state = component[*local];
                    let mut right = zero();
                    let rate = (if predicate[state] { one() } else { zero() }).sub(rho);
                    for edge in &graph.choices[state][*action].edges {
                        charge_refinement_work(meter, cancel)?;
                        let target =
                            local_of[edge.to.index()].ok_or(UnboundedError::InvalidState)?;
                        right = right.add(
                            &edge
                                .probability
                                .mul(&rate.mul(&weight.at(edge)?).add(&bias[target])),
                        );
                        if right.max_part_bits() > limits.max_rational_bits {
                            return Err(UnboundedError::MaxRationalBits);
                        }
                    }
                    let left = &bias[*local];
                    if match objective {
                        UnboundedObjective::Max => *left < right,
                        UnboundedObjective::Min => *left > right,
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
                            cancel,
                            meter,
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
    meter: &mut Meter,
    cancel: &Cancel,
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
        charge_refinement_work(meter, cancel)?;
        let choice_index = policy[*state].ok_or(UnboundedError::MissingAction)?;
        let choice = graph.choices[*state]
            .get(choice_index)
            .ok_or(UnboundedError::MissingAction)?;
        for edge in &choice.edges {
            charge_refinement_work(meter, cancel)?;
            adjacency[*state].push(edge.to.index());
        }
    }
    let mut bottom = restricted_scc_with_work(&members, &adjacency, &mut || {
        charge_refinement_work(meter, cancel)
    })?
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

fn restricted_scc(
    members: &std::collections::BTreeSet<usize>,
    adjacency: &[Vec<usize>],
) -> Vec<Vec<usize>> {
    restricted_scc_with_work(members, adjacency, &mut || Ok(()))
        .expect("unmetered SCC traversal cannot stop")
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
    fixed: &[Option<Rational>],
    objective: UnboundedObjective,
) -> Result<Vec<Option<usize>>, UnboundedError> {
    let mut policy = graph
        .choices
        .iter()
        .map(|choices| (!choices.is_empty()).then_some(0))
        .collect::<Vec<_>>();
    if graph.product.kind != ProductKind::Mdp || objective != UnboundedObjective::Max {
        return Ok(policy);
    }
    for component in maximal_end_components(graph)? {
        let held = component
            .iter()
            .copied()
            .filter(|state| fixed[*state].is_some())
            .collect::<Vec<_>>();
        if !held.is_empty() {
            // The component's other states head for its fixed ones by its
            // own actions.
            route_within_component(graph, &component, &held, &mut policy)?;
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
            expand_one_mec_policy(graph, &component, owner, action, &mut policy)?;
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
) -> Result<(), UnboundedError> {
    policy[owner] = Some(owner_action);
    route_within_component(graph, component, &[owner], policy)
}

/// Give every state of `component` outside `ends` an action that stays in the
/// component and steps nearer to one of `ends`.
fn route_within_component(
    graph: &Graph<'_>,
    component: &[usize],
    ends: &[usize],
    policy: &mut [Option<usize>],
) -> Result<(), UnboundedError> {
    route_within_component_with_work(graph, component, ends, policy, &mut || Ok(()))
}

#[implements("FR-204-AC-45", "FR-924-AC-10", "FR-203-AC-29")]
fn route_within_component_with_work(
    graph: &Graph<'_>,
    component: &[usize],
    ends: &[usize],
    policy: &mut [Option<usize>],
    work: &mut impl FnMut() -> Result<(), UnboundedError>,
) -> Result<(), UnboundedError> {
    let members = component
        .iter()
        .copied()
        .collect::<std::collections::BTreeSet<_>>();
    let mut distance = vec![None; graph.product.states.len()];
    for end in ends {
        work()?;
        distance[*end] = Some(0_usize);
    }
    loop {
        let mut changed = false;
        for state in component {
            work()?;
            if distance[*state].is_some() {
                continue;
            }
            let mut nearest = None;
            for choice in &graph.choices[*state] {
                let mut internal = true;
                let mut candidate = None;
                for edge in &choice.edges {
                    work()?;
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
        work()?;
        if ends.contains(state) {
            continue;
        }
        let current_distance = distance[*state].ok_or(UnboundedError::InvalidState)?;
        let mut action = None;
        for (index, choice) in graph.choices[*state].iter().enumerate() {
            let mut internal = true;
            let mut progresses = false;
            for edge in &choice.edges {
                work()?;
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
    dense: Dense<'_>,
) -> Result<Vec<Rational>, UnboundedError> {
    let policy = graph
        .choices
        .iter()
        .map(|choices| (!choices.is_empty()).then_some(0))
        .collect::<Vec<_>>();
    stationary_distribution_with_policy(graph, states, &policy, dense)
}

fn stationary_distribution_with_policy(
    graph: &Graph<'_>,
    states: &[usize],
    policy: &[Option<usize>],
    dense: Dense<'_>,
) -> Result<Vec<Rational>, UnboundedError> {
    let count = states.len();
    if count == 0 {
        return Err(UnboundedError::InvalidState);
    }
    let mut local = vec![None; graph.product.states.len()];
    for (index, state) in states.iter().copied().enumerate() {
        local[state] = Some(index);
    }
    let mut matrix = dense_system(count, dense)?;
    for (destination, row) in matrix.iter_mut().enumerate().take(count.saturating_sub(1)) {
        row[destination] = one();
        for (source_local, source) in states.iter().copied().enumerate() {
            let choice_index = policy[source].ok_or(UnboundedError::MissingAction)?;
            let choice = graph.choices[source]
                .get(choice_index)
                .ok_or(UnboundedError::MissingAction)?;
            for edge in &choice.edges {
                if local[edge.to.index()] == Some(destination) {
                    row[source_local] = row[source_local].sub(&edge.probability);
                }
            }
        }
    }
    matrix[count - 1][..count].fill(one());
    matrix[count - 1][count] = one();
    solve_linear(matrix, dense)
}

#[allow(clippy::too_many_arguments)]
fn component_bias(
    graph: &Graph<'_>,
    states: &[usize],
    state_reward: &[Rational],
    state_weight: &[Rational],
    gain: &Rational,
    policy: &[Option<usize>],
    reference: usize,
    dense: Dense<'_>,
) -> Result<Vec<Rational>, UnboundedError> {
    let count = states.len();
    if count <= 1 {
        return Ok(vec![zero(); count]);
    }
    let mut local = vec![None; graph.product.states.len()];
    for (index, state) in states.iter().copied().enumerate() {
        local[state] = Some(index);
    }
    let reference_index = local[reference].ok_or(UnboundedError::InvalidState)?;
    let mut matrix = dense_system(count, dense)?;
    let mut row = 0;
    for (state_index, state) in states.iter().copied().enumerate() {
        if state == reference {
            continue;
        }
        let coefficients = &mut matrix[row];
        coefficients[state_index] = one();
        let action = policy[state].ok_or(UnboundedError::MissingAction)?;
        let choice = graph.choices[state]
            .get(action)
            .ok_or(UnboundedError::MissingAction)?;
        for edge in &choice.edges {
            if let Some(column) = local[edge.to.index()] {
                coefficients[column] = coefficients[column].sub(&edge.probability);
            }
        }
        coefficients[count] = state_reward[state_index].sub(&gain.mul(&state_weight[state_index]));
        row += 1;
    }
    matrix[count - 1][reference_index] = one();
    solve_linear(matrix, dense)
}

/// Inline bytes of one cell of a dense system: the rational cell and the integer
/// cell [`solve_linear`] makes from it.
const DENSE_CELL_BYTES: usize = std::mem::size_of::<Rational>() + std::mem::size_of::<BigInt>();

/// A zero `rows x (rows + 1)` augmented system, refused before any row is
/// allocated when its inline cells and those of the integer system
/// [`solve_linear`] builds from it would exceed the `certificate_check.max_working_bytes`
/// ceiling (FR-255; digits a cell holds on the heap are not counted).
fn dense_system(rows: usize, dense: Dense<'_>) -> Result<Vec<Vec<Rational>>, UnboundedError> {
    let bytes = rows
        .checked_mul(rows.saturating_add(1))
        .and_then(|cells| cells.checked_mul(DENSE_CELL_BYTES))
        .and_then(|bytes| u64::try_from(bytes).ok());
    if bytes.is_none_or(|bytes| bytes > dense.max_bytes) {
        return Err(UnboundedError::MaxWorkingBytes);
    }
    Ok(vec![vec![zero(); rows + 1]; rows])
}

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}
fn one() -> Rational {
    Rational::from_integer(Integer::one())
}

#[cfg(test)]
mod tests;
