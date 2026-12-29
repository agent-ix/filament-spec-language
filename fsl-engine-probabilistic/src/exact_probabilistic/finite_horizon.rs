// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-197: exact backward induction for the bounded acyclic product.

use crate::exact_probabilistic::Q;
use std::cmp::Ordering;
use std::collections::{BTreeSet, VecDeque};

use filament_exact::{
    Identifier, Integer, IntegerArithmetic, Rational, StorageBox, StorageLease, Value,
};

use super::item::{is_negative, is_positive, Fail, ItemExec};
use super::rows::{Evaluation, RowsError};
use super::unbounded::{
    maximal_end_components_from, policy_iteration, Choice, Dense, Graph, PolicyBudget,
    UnboundedError, UnboundedObjective,
};
use super::{
    ExactProbLimits, MonitorVerdict, ProbEdge, ProbProduct, ProbStateId, ProductAction, ProductKind,
};
use filament_checked::model::probabilistic::Bound;
use fsl_eval::probabilistic::MonitorState;
use ix_trace_rs::implements;

/// The scheduler objective for a bounded claim over every scheduler.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FhObjective {
    /// Choose the least expected value at every state.
    Min,
    /// Choose the greatest expected value at every state.
    Max,
}

/// An integer multiple of `2^-exponent` (FR-197 AR-2).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Dyadic {
    /// The signed integer multiple.
    pub mantissa: StorageBox<Integer>,
    /// The power-of-two denominator.
    pub exponent: u32,
}

impl Dyadic {
    /// The exact rational denoted by this dyadic endpoint.
    ///
    /// # Errors
    /// [`FhError::Stopped`] when the item stops.
    pub fn rational(&self, item: &ItemExec<'_>) -> Result<Q, FhError> {
        let denominator = power_of_two(self.exponent, item)?;
        Ok(item.ratio(&self.mantissa, &denominator)?)
    }
}

/// A finite-horizon value vector and its memoryless deterministic policy.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FhResult {
    /// Exact rational values, one per product state.
    Exact {
        /// Values in product discovery order.
        values: Vec<Q>,
        /// The selected action-group index for each state, when it has a
        /// choice, then the row choice selected at each row of each
        /// `FreeDelays` state (FR-204; [`super::free_delays_choice`]).
        policy: Vec<Option<usize>>,
    },
    /// Outward-rounded values after the exact rational budget was exceeded.
    Bounds {
        /// Lower bounds in product discovery order.
        lower: Vec<Dyadic>,
        /// Upper bounds in product discovery order.
        upper: Vec<Dyadic>,
        /// The precision used.
        precision_bits: u32,
        /// The selected action-group index for each state, when it has a
        /// choice, then the row choice selected at each row of each
        /// `FreeDelays` state (FR-204; [`super::free_delays_choice`]).
        policy: Vec<Option<usize>>,
    },
    /// Some initial value still straddles the threshold at maximum precision.
    PrecisionBudget {
        /// Lower bounds in product discovery order.
        lower: Vec<Dyadic>,
        /// Upper bounds in product discovery order.
        upper: Vec<Dyadic>,
    },
}

/// Why the graph cannot be evaluated as a finite-horizon product.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum FhError {
    /// The item stopped at a count, a value or storage bound, its deadline or
    /// a cancellation. A stop is never a verdict.
    #[error(transparent)]
    Stopped(super::item::Stopped),
    /// A product state or edge refers outside the state vector.
    #[error("the probabilistic product contains an invalid state reference")]
    InvalidState,
    /// An undecided state has no outgoing action.
    #[error("an undecided probabilistic product state has no action")]
    MissingAction,
    /// A product edge has a negative probability or a choice does not sum to 1.
    #[error("a probabilistic product choice has invalid probability mass")]
    InvalidProbability,
    /// The purported finite-horizon product contains a cycle.
    #[error("the probabilistic product is cyclic")]
    Cycle,
    /// Precision limits are inconsistent or cannot be represented.
    #[error("the precision limits are invalid")]
    InvalidPrecision,
    /// Policy iteration over a zero-time component reached the caller's
    /// iteration bound (`max_policy_iterations`) before settling: a limit
    /// stop, not a cycle.
    #[error("policy iteration reached the iteration limit")]
    PolicyIterationLimit,
    /// A dense linear system would exceed the working-storage ceiling
    /// (`certificate_check.max_working_bytes`): a limit stop, not a cycle.
    #[error("the dense exact linear system exceeds the working-storage limit")]
    MaxWorkingBytes,
    /// An exact value exceeded the caller's rational size bound
    /// (`max_rational_bits`).
    #[error("an exact value exceeds the rational size bound")]
    RationalBits {
        /// The bound, in bits.
        bound: u64,
        /// The larger of the value's numerator and denominator sizes, in bits.
        actual: u64,
    },
}

/// Decide a bounded formula event on an already-built product (FR-197).
///
/// The terminal values come from FR-196's decided monitor states. Under every
/// scheduler, a lower probability bound selects the minimum and an upper
/// probability bound selects the maximum; a workload product has one action.
///
/// # Errors
/// Returns [`FhError`] when the product is malformed or its graph is cyclic.
#[implements("FR-197-AC-1", "FR-197-AC-2", "FR-197-AC-3")]
pub fn decide_bounded_event(
    product: &ProbProduct,
    bound: &Bound,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<FhResult, FhError> {
    decide_event(product, bound, limits, item, RowWork::General)
}

/// Decide an untimed bounded event and optionally report time spent in repeated sparse
/// row-times-vector expectation work. Each reported duration covers one action
/// row and its exact or interval weighted sum; the observer does not affect the
/// solver's budgets or control flow.
#[implements("FR-203-AC-42")]
pub fn decide_bounded_event_observing_sparse_work(
    product: &ProbProduct,
    bound: &Bound,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
    observe_sparse_work: Option<&dyn Fn(std::time::Duration)>,
) -> Result<FhResult, FhError> {
    decide_event(
        product,
        bound,
        limits,
        item,
        RowWork::BoundedEvent(observe_sparse_work),
    )
}

#[implements("FR-197-AC-1", "FR-197-AC-3")]
fn decide_event(
    product: &ProbProduct,
    bound: &Bound,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
    work: RowWork<'_>,
) -> Result<FhResult, FhError> {
    let mut terminal = vec![None; product.states.len()];
    for (state, verdict) in &product.decided {
        let value = match verdict {
            MonitorVerdict::Accept => item.one()?,
            MonitorVerdict::Reject => item.zero()?,
        };
        *terminal
            .get_mut(state.index())
            .ok_or(FhError::InvalidState)? = Some(value);
    }
    let (objective, threshold) = match bound {
        Bound::AtLeast(threshold) => (FhObjective::Min, threshold),
        Bound::AtMost(threshold) => (FhObjective::Max, threshold),
    };
    backward_induction_with_policy_limit(
        product,
        &terminal,
        objective,
        threshold,
        limits.max_rational_bits,
        limits.precision_bits,
        limits.max_precision_bits,
        limits.max_policy_iterations,
        Dense::new(limits),
        item,
        work,
    )
}

/// Decide a terminal-valued measure on an already-built product: `terminal`
/// holds each decided state's value (a time-window fraction's `t/T`, or 0 at
/// a time-lock before its window completes, FR-920), and every other state
/// takes the expectation of its successors, the minimum for a `>=` bound and
/// the maximum for a `<=` bound over any choice a workload leaves.
///
/// # Errors
/// As [`decide_bounded_event`].
pub fn decide_terminal_values(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    bound: &Bound,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<FhResult, FhError> {
    let (objective, threshold) = match bound {
        Bound::AtLeast(threshold) => (FhObjective::Min, threshold),
        Bound::AtMost(threshold) => (FhObjective::Max, threshold),
    };
    backward_induction_with_policy_limit(
        product,
        terminal,
        objective,
        threshold,
        limits.max_rational_bits,
        limits.precision_bits,
        limits.max_precision_bits,
        limits.max_policy_iterations,
        Dense::new(limits),
        item,
        RowWork::General,
    )
}

/// Evaluate a finite-horizon product in exact rationals first, then in
/// outward-rounded dyadic intervals if the rational-size budget is exceeded.
///
/// `terminal` contains a value for each decided state and `None` for each
/// undecided state. `threshold` is used only to decide whether precision must
/// be doubled; exact values are returned regardless of which side they fall on.
/// Product edge order is the canonical tie-break order for the witness policy.
///
/// A `FreeDelays` state is decided by FR-204's row-factored operator: the
/// values are the product's states', and the policy's entries after them
/// select each row's choice ([`super::free_delays_choice`]).
///
/// # Errors
/// Returns [`FhError`] for malformed or cyclic products, or inconsistent
/// precision limits.
#[allow(
    clippy::too_many_arguments,
    reason = "backward induction carries independent rational and precision bounds"
)]
#[implements("FR-197-AC-1", "FR-197-AC-2", "FR-197-AC-3", "FR-197-AC-4")]
pub fn backward_induction(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: FhObjective,
    threshold: &Rational,
    max_rational_bits: u64,
    precision_bits: u32,
    max_precision_bits: u32,
    item: &ItemExec<'_>,
) -> Result<FhResult, FhError> {
    backward_induction_with_policy_limit(
        product,
        terminal,
        objective,
        threshold,
        max_rational_bits,
        precision_bits,
        max_precision_bits,
        u64::MAX,
        Dense::unlimited(),
        item,
        RowWork::General,
    )
}

#[derive(Clone, Copy)]
enum RowWork<'a> {
    General,
    BoundedEvent(Option<&'a dyn Fn(std::time::Duration)>),
}

impl<'a> RowWork<'a> {
    fn observer(self) -> Option<&'a dyn Fn(std::time::Duration)> {
        match self {
            Self::General => None,
            Self::BoundedEvent(observer) => observer,
        }
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "backward induction carries independent rational, precision, and policy iteration bounds"
)]
#[implements("FR-197-AC-4", "FR-203-AC-23", "FR-203-AC-42")]
fn backward_induction_with_policy_limit(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: FhObjective,
    threshold: &Rational,
    max_rational_bits: u64,
    precision_bits: u32,
    max_precision_bits: u32,
    max_policy_iterations: u64,
    dense: Dense,
    item: &ItemExec<'_>,
    work: RowWork<'_>,
) -> Result<FhResult, FhError> {
    if terminal.len() != product.states.len()
        || precision_bits == 0
        || max_precision_bits < precision_bits
    {
        return Err(FhError::InvalidPrecision);
    }
    let evaluation = Evaluation::of(product, item)?;
    let terminal = evaluation.extend(terminal).ok_or(FhError::InvalidState)?;
    if let Some(result) = collapse_zero_time_components(
        &evaluation.product,
        &terminal,
        objective,
        max_rational_bits,
        max_policy_iterations,
        dense,
        item,
    )? {
        return Ok(FhResult::Exact {
            values: evaluation.restrict(result.0),
            policy: result.1,
        });
    }
    let result = induction(
        &evaluation.product,
        &terminal,
        objective,
        threshold,
        max_rational_bits,
        (precision_bits, max_precision_bits),
        item,
        work,
    )?;
    Ok(match result {
        FhResult::Exact { values, policy } => FhResult::Exact {
            values: evaluation.restrict(values),
            policy,
        },
        FhResult::Bounds {
            lower,
            upper,
            precision_bits,
            policy,
        } => FhResult::Bounds {
            lower: evaluation.restrict(lower),
            upper: evaluation.restrict(upper),
            precision_bits,
            policy,
        },
        FhResult::PrecisionBudget { lower, upper } => FhResult::PrecisionBudget {
            lower: evaluation.restrict(lower),
            upper: evaluation.restrict(upper),
        },
    })
}

/// Evaluate zero-time end components before ordinary backward induction.
/// Every component state has the same value: the optimal exact expectation of
/// an exit action after the scheduler uses internal zero-time actions to reach
/// its chosen exit. A component without an exit is a terminal time-lock.
type ComponentPolicy = (Vec<Q>, Vec<Option<usize>>);

#[implements("FR-741-AC-18")]
fn collapse_zero_time_components(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: FhObjective,
    max_rational_bits: u64,
    max_policy_iterations: u64,
    dense: Dense,
    item: &ItemExec<'_>,
) -> Result<Option<ComponentPolicy>, FhError> {
    let graph = Graph::with_terminals(product, terminal, item).map_err(policy_failure)?;
    let zero_choices = graph
        .choices
        .iter()
        .map(|choices| {
            choices
                .iter()
                .filter(|choice| choice.edges.iter().all(|edge| edge.elapsed.is_zero()))
                .cloned()
                .collect()
        })
        .collect();
    let zero_graph = Graph {
        product,
        choices: zero_choices,
    };
    let zero_edge_graph = Graph {
        product,
        choices: graph
            .choices
            .iter()
            .map(|choices| {
                choices
                    .iter()
                    .filter_map(|choice| {
                        let edges = choice
                            .edges
                            .iter()
                            .copied()
                            .filter(|edge| edge.elapsed.is_zero() && !edge.probability.is_zero())
                            .collect::<Vec<_>>();
                        (!edges.is_empty()).then_some(Choice { edges })
                    })
                    .collect()
            })
            .collect(),
    };
    let all_states = (0..product.states.len()).collect::<BTreeSet<_>>();
    let mut found: Vec<Vec<usize>> =
        maximal_end_components_from(&zero_graph, all_states.clone(), item)
            .map_err(policy_failure)?;
    // FR-924: a maximal end component over all actions is progressive when
    // every clock entry of its key is reset, crossed or capped by it. A bounded
    // event over a timed product keeps its deadline clock in the state; that
    // clock is never reset, an end component that returns to its states cannot
    // cross a boundary of it, and an undecided state is below its cap. So no
    // end component of such a product is progressive, and each is one state
    // with its exits, whatever the other clocks do. A time-window measure keeps
    // its window clock there too, also never reset. An undecided window state
    // is below its cap, except a weighted fraction at `w = H + 1` awaiting the
    // step that leaves its last window position: every discrete step from it
    // completes the fraction and leaves the component, and every delay it
    // takes raises a model clock or is no move, so the argument holds.
    let has_deadline = product.states.iter().any(|state| {
        matches!(state.monitor, Some(MonitorState::Deadline { .. }))
            || state.certificate_state.is_some()
                && matches!(
                    (&state.monitor, &state.accumulator),
                    (
                        Some(MonitorState::Fraction { .. }),
                        Some(super::Accumulator::WeightedFraction { .. })
                    )
                )
    });
    if has_deadline {
        found
            .extend(maximal_end_components_from(&graph, all_states, item).map_err(policy_failure)?);
    }
    // A zero-time end component is an end component of the full graph, and
    // maximal end components are disjoint, so every zero-time component nests
    // in exactly one full-graph component and none overlaps another without
    // nesting. An overlap is therefore a broken invariant of the end-component
    // computation, not a property of the model.
    found.sort_by_key(|value| std::cmp::Reverse(value.len()));
    let mut components: Vec<Vec<usize>> = Vec::new();
    for members in found {
        let mut nested = false;
        for other in &components {
            let overlap = members.iter().filter(|state| other.contains(state)).count();
            if overlap == members.len() {
                nested = true;
                break;
            }
            if overlap > 0 {
                return Err(FhError::InvalidState);
            }
        }
        if !nested {
            components.push(members);
        }
    }
    components.sort_by_key(|component| component.iter().min().copied().unwrap_or(usize::MAX));
    if components.is_empty() {
        // A choice can mix a zero-time outcome with a positive-delay exit.
        // Such a choice is absent from `zero_graph` as a whole, but its
        // positive-probability zero-time edges can still form a transient
        // cycle that policy iteration solves on the full action distribution.
        if !has_cycle(&zero_edge_graph)? {
            return Ok(None);
        }
        // This branch is the production path for a product with a zero-delay
        // cycle and no end component, such as the guardless, resetless `Retx`.
        // Reaching it means no closed class exists: a product with a deadline
        // monitor has had every full-graph end component collected, and an
        // untimed product has only zero-delay edges, so its closed classes are
        // the zero-time end components collected. Every policy is then proper,
        // so its linear system is regular and `UnboundedError::Singular`
        // cannot arise.
        let graph = Graph::with_terminals(product, terminal, item).map_err(policy_failure)?;
        let policy = graph
            .choices
            .iter()
            .map(|choices| (!choices.is_empty()).then_some(0))
            .collect();
        let objective = match objective {
            FhObjective::Min => UnboundedObjective::Min,
            FhObjective::Max => UnboundedObjective::Max,
        };
        let (values, policy, _) = policy_iteration(
            &graph,
            terminal,
            objective,
            policy,
            PolicyBudget {
                max_iterations: max_policy_iterations,
                max_rational_bits,
                dense,
            },
            item,
        )
        .map_err(policy_failure)?;
        return Ok(Some((values, policy)));
    }
    let mut solver = ZeroTimeSolver {
        product,
        terminal,
        objective,
        max_rational_bits,
        item,
        component_of: vec![None; product.states.len()],
        components: components.clone(),
        values: vec![None; product.states.len()],
        policy: vec![None; product.states.len()],
        visiting: vec![false; product.states.len()],
        solved_components: vec![false; product.states.len()],
    };
    for (component, states) in solver.components.iter().enumerate() {
        for state in states {
            let Some(slot) = solver.component_of.get_mut(*state) else {
                return Err(FhError::InvalidState);
            };
            *slot = Some(component);
        }
    }
    for state in 0..product.states.len() {
        match solver.value(state) {
            Ok(_) => {}
            // A state outside every component revisits itself through a
            // zero-delay cycle that leaves with positive probability: the
            // depth-first order has no leaf to start from, so the collapsed
            // graph is decided as one policy iteration.
            Err(FhError::Cycle) => {
                return solve_collapsed(
                    product,
                    terminal,
                    objective,
                    max_rational_bits,
                    max_policy_iterations,
                    dense,
                    &components,
                    item,
                )
                .map(Some);
            }
            Err(error) => return Err(error),
        }
    }
    let values = solver
        .values
        .into_iter()
        .map(|value| value.ok_or(FhError::InvalidState))
        .collect::<Result<Vec<_>, _>>()?;
    Ok(Some((values, solver.policy)))
}

#[implements("FR-203-AC-28")]
fn policy_failure(error: UnboundedError) -> FhError {
    match error {
        UnboundedError::InvalidState => FhError::InvalidState,
        UnboundedError::MissingAction => FhError::MissingAction,
        UnboundedError::InvalidProbability | UnboundedError::MaxRationalBits => {
            FhError::InvalidProbability
        }
        UnboundedError::MaxPolicyIterations => FhError::PolicyIterationLimit,
        UnboundedError::MaxWorkingBytes => FhError::MaxWorkingBytes,
        UnboundedError::Stopped(stopped) => FhError::Stopped(stopped),
        UnboundedError::Singular
        | UnboundedError::MissingReward
        | UnboundedError::ZeroWeightComponent => FhError::Cycle,
    }
}

/// FR-196's activated reset process and the terminal value of each of its
/// states.
pub type ResetProcess = (ProbProduct, Vec<Option<Q>>);

/// Build FR-196's reset process from a timed prefix graph. A state with no
/// positive-probability path to activation resets directly to the initial
/// state; every waiting end-component state receives the additional Reset
/// action. Activating states remain terminal copies, whose values are supplied
/// by the independently solved post-activation products.
#[implements("FR-196-AC-16", "FR-204-AC-39")]
pub fn build_reset_process(
    prefix: &ProbProduct,
    active: &[(ProbStateId, Q)],
    item: &ItemExec<'_>,
) -> Result<Option<ResetProcess>, FhError> {
    let count = prefix.states.len();
    let zero = item.zero()?;
    let one = item.one()?;
    let no_rewards = item.boxed(Vec::new())?;
    let Some((_, _, initial_id)) = prefix.initial.first() else {
        return Err(FhError::InvalidState);
    };
    let active_ids = active
        .iter()
        .map(|(state, _)| state.index())
        .collect::<BTreeSet<_>>();
    if active_ids.iter().any(|state| *state >= count) {
        return Err(FhError::InvalidState);
    }
    let mut reaches_activation = vec![false; count];
    let mut reverse = vec![Vec::new(); count];
    for edge in &prefix.edges {
        if is_positive(&edge.probability) {
            reverse
                .get_mut(edge.to.index())
                .ok_or(FhError::InvalidState)?
                .push(edge.from.index());
        }
    }
    let mut pending = active_ids.iter().copied().collect::<VecDeque<_>>();
    for state in &active_ids {
        *reaches_activation
            .get_mut(*state)
            .ok_or(FhError::InvalidState)? = true;
    }
    while let Some(state) = pending.pop_front() {
        for predecessor in reverse.get(state).ok_or(FhError::InvalidState)? {
            let reached = reaches_activation
                .get_mut(*predecessor)
                .ok_or(FhError::InvalidState)?;
            if !*reached {
                *reached = true;
                pending.push_back(*predecessor);
            }
        }
    }
    if !reaches_activation
        .get(initial_id.index())
        .copied()
        .ok_or(FhError::InvalidState)?
    {
        return Ok(None);
    }

    let mut product = prefix.clone();
    let mut reset_at = BTreeSet::new();
    for (state, reaches) in reaches_activation.iter().copied().enumerate() {
        if !active_ids.contains(&state) && !reaches {
            reset_at.insert(state);
        }
    }
    let mut by_state = vec![Vec::new(); count];
    for edge in &product.edges {
        if !reset_at.contains(&edge.from.index()) {
            by_state
                .get_mut(edge.from.index())
                .ok_or(FhError::InvalidState)?
                .push(edge.clone());
        }
    }
    for state in &reset_at {
        by_state
            .get_mut(*state)
            .ok_or(FhError::InvalidState)?
            .push(ProbEdge {
                from: ProbStateId(*state),
                choice: ProductAction::Reset,
                action: None,
                draw: None,
                to: *initial_id,
                probability: one.clone(),
                elapsed: zero.clone(),
                rewards: no_rewards.clone(),
            });
    }
    product.edges = by_state.into_iter().flatten().collect();
    let waiting = (0..count)
        .filter(|state| !active_ids.contains(state))
        .collect::<BTreeSet<_>>();
    let graph = Graph::new(&product, item).map_err(policy_failure)?;
    let components = maximal_end_components_from(&graph, waiting, item).map_err(policy_failure)?;
    for component in components {
        for state in component {
            if reset_at.contains(&state) {
                continue;
            }
            by_state = vec![Vec::new(); count];
            for edge in &product.edges {
                by_state
                    .get_mut(edge.from.index())
                    .ok_or(FhError::InvalidState)?
                    .push(edge.clone());
            }
            by_state
                .get_mut(state)
                .ok_or(FhError::InvalidState)?
                .push(ProbEdge {
                    from: ProbStateId(state),
                    choice: ProductAction::Reset,
                    action: None,
                    draw: None,
                    to: *initial_id,
                    probability: one.clone(),
                    elapsed: zero.clone(),
                    rewards: no_rewards.clone(),
                });
            product.edges = by_state.into_iter().flatten().collect();
            reset_at.insert(state);
        }
    }
    product.kind = ProductKind::Mdp;
    let mut terminal = vec![None; count];
    for (state, value) in active {
        let slot = terminal
            .get_mut(state.index())
            .ok_or(FhError::InvalidState)?;
        if slot.replace(value.clone()).is_some() {
            return Err(FhError::InvalidState);
        }
    }
    Ok(Some((product, terminal)))
}

/// Optimize FR-196's reset process by one proper expected-reward policy.
/// Every edge entering an activation state pays that state's independently
/// checked post-window value. Maximization is reduced to minimizing the
/// complementary payoff, preserving one shared waiting policy.
#[implements("FR-196-AC-16", "FR-204-AC-39")]
pub fn decide_reset_process(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    item: &ItemExec<'_>,
) -> Result<(Vec<Q>, Vec<Option<usize>>), UnboundedError> {
    if terminal.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let one = item.one()?;
    let mut scale = Integer::one();
    for value in terminal.iter().flatten() {
        if is_negative(value) || item.gt(value, &one)? {
            return Err(UnboundedError::InvalidState);
        }
        scale = lcm(&scale, value.denominator(), item)?;
        if scale.magnitude_bits() > limits.max_rational_bits {
            return Err(UnboundedError::MaxRationalBits);
        }
    }
    let reward_name = item.kernel(Identifier::construct(
        "qsl3680_reset_payoff".to_owned(),
        item.bounds(),
        item.storage(),
    ))?;
    let target = terminal.iter().map(Option::is_some).collect::<Vec<_>>();
    let mut reward_product = product.clone();
    // The solve reads only the payoff reward, so each edge carries it alone.
    for edge in &mut reward_product.edges {
        let payoff = match terminal.get(edge.to.index()).and_then(Option::as_ref) {
            Some(value) => {
                let (factor, _) = item.floor_div_mod(&scale, value.denominator())?;
                let scaled = item
                    .integer_arithmetic(IntegerArithmetic::Multiply(value.numerator(), &factor))?;
                if objective == UnboundedObjective::Max {
                    item.integer_arithmetic(IntegerArithmetic::Subtract(&scale, &scaled))?
                } else {
                    scaled
                }
            }
            None => Integer::zero(),
        };
        edge.rewards = item.boxed(vec![(reward_name.clone(), Value::Integer(payoff))])?;
    }
    let solved = super::decide_expected_reward(
        &reward_product,
        &target,
        reward_name.as_str(),
        UnboundedObjective::Min,
        limits,
        item,
    )?;
    let denominator = item.from_integer(&scale)?;
    let mut values = Vec::with_capacity(solved.values.len());
    for (index, result) in solved.values.iter().enumerate() {
        if let Some(Some(post)) = terminal.get(index) {
            values.push(post.clone());
            continue;
        }
        let super::ExtRational::Finite(reward) = result else {
            return Err(UnboundedError::InvalidState);
        };
        let scaled = item
            .div(reward, &denominator)?
            .ok_or(UnboundedError::InvalidState)?;
        values.push(match objective {
            UnboundedObjective::Min => scaled,
            UnboundedObjective::Max => item.sub(&one, &scaled)?,
        });
    }
    Ok((values, solved.policy))
}

/// The greatest common divisor of two positive integers, by Euclid's
/// algorithm over the item's floor division.
fn gcd(left: &Integer, right: &Integer, item: &ItemExec<'_>) -> Result<Integer, Fail> {
    let mut left = item.copy_integer(left)?;
    let mut right = item.copy_integer(right)?;
    while !right.is_zero() {
        let (_, remainder) = item.floor_div_mod(&left, &right)?;
        left = right;
        right = remainder;
    }
    Ok(left)
}

/// The least common multiple of two positive integers.
fn lcm(left: &Integer, right: &Integer, item: &ItemExec<'_>) -> Result<Integer, Fail> {
    let divisor = gcd(left, right, item)?;
    let (quotient, _) = item.floor_div_mod(left, &divisor)?;
    item.integer_arithmetic(IntegerArithmetic::Multiply(&quotient, right))
}

/// Decide the graph in which every end component is one state, by policy
/// iteration. A component's representative (its least member) takes the
/// component's exit actions as its own actions, with every edge into a member
/// retargeted to the representative, so an exit that stays in the component
/// with some probability is a leaking action of one state. A component with
/// no exit is a time lock of value 0. Every other state keeps its actions, so
/// a zero-delay cycle outside the components is solved together with them.
/// No closed class remains: each is inside a component, and every collapsed
/// action leaves with positive probability, so every policy is proper.
#[allow(
    clippy::too_many_arguments,
    reason = "The collapsed solve takes the product, its components, the objective and the item together."
)]
fn solve_collapsed(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: FhObjective,
    max_rational_bits: u64,
    max_policy_iterations: u64,
    dense: Dense,
    components: &[Vec<usize>],
    item: &ItemExec<'_>,
) -> Result<ComponentPolicy, FhError> {
    let count = product.states.len();
    let zero = item.zero()?;
    let graph = Graph::with_terminals(product, terminal, item).map_err(policy_failure)?;
    let mut representative: Vec<usize> = (0..count).collect();
    let mut component_of = vec![None; count];
    for (index, members) in components.iter().enumerate() {
        let least = members.iter().copied().min().ok_or(FhError::InvalidState)?;
        for member in members {
            *representative
                .get_mut(*member)
                .ok_or(FhError::InvalidState)? = least;
            *component_of.get_mut(*member).ok_or(FhError::InvalidState)? = Some(index);
        }
    }
    // The retargeted edges of every kept action, in action order; `origin`
    // names the state and action index each kept action came from.
    let mut store: Vec<super::ProbEdge> = Vec::new();
    let mut kept: Vec<Vec<(usize, usize)>> = vec![Vec::new(); count];
    let mut origin: Vec<Vec<(usize, usize)>> = vec![Vec::new(); count];
    for (state, choices) in graph.choices.iter().enumerate() {
        let owner = *representative.get(state).ok_or(FhError::InvalidState)?;
        let member = component_of.get(state).copied().flatten();
        for (index, choice) in choices.iter().enumerate() {
            let internal = member.is_some()
                && choice
                    .edges
                    .iter()
                    .all(|edge| component_of.get(edge.to.index()).copied().flatten() == member);
            if internal {
                continue;
            }
            let start = store.len();
            for edge in &choice.edges {
                let mut edge = (*edge).clone();
                edge.from = ProbStateId(owner);
                edge.to = ProbStateId(
                    *representative
                        .get(edge.to.index())
                        .ok_or(FhError::InvalidState)?,
                );
                store.push(edge);
            }
            kept.get_mut(owner)
                .ok_or(FhError::InvalidState)?
                .push((start, store.len()));
            origin
                .get_mut(owner)
                .ok_or(FhError::InvalidState)?
                .push((state, index));
        }
    }
    let collapsed = Graph {
        product,
        choices: kept
            .iter()
            .map(|actions| {
                actions
                    .iter()
                    .filter_map(|(start, end)| store.get(*start..*end))
                    .map(|edges| super::unbounded::Choice {
                        edges: edges.iter().collect(),
                    })
                    .collect()
            })
            .collect(),
    };
    let mut fixed = terminal.to_vec();
    for state in 0..count {
        let absorbed = representative.get(state).copied() != Some(state);
        let locked = component_of.get(state).copied().flatten().is_some()
            && collapsed.choices.get(state).is_some_and(Vec::is_empty);
        if absorbed || locked {
            *fixed.get_mut(state).ok_or(FhError::InvalidState)? = Some(zero.clone());
        }
    }
    let policy = fixed
        .iter()
        .zip(&collapsed.choices)
        .map(|(value, choices)| (value.is_none() && !choices.is_empty()).then_some(0))
        .collect();
    let objective = match objective {
        FhObjective::Min => UnboundedObjective::Min,
        FhObjective::Max => UnboundedObjective::Max,
    };
    let (solved, chosen, _) = policy_iteration(
        &collapsed,
        &fixed,
        objective,
        policy,
        PolicyBudget {
            max_iterations: max_policy_iterations,
            max_rational_bits,
            dense,
        },
        item,
    )
    .map_err(policy_failure)?;
    let mut values = Vec::with_capacity(count);
    for state in 0..count {
        let owner = *representative.get(state).ok_or(FhError::InvalidState)?;
        values.push(solved.get(owner).cloned().ok_or(FhError::InvalidState)?);
    }
    let mut policy = vec![None; count];
    for (state, slot) in policy.iter_mut().enumerate() {
        if component_of.get(state).copied().flatten().is_some() {
            continue;
        }
        *slot = chosen.get(state).copied().flatten();
    }
    for members in components {
        let owner = *members.iter().min().ok_or(FhError::InvalidState)?;
        let Some(exit) = chosen.get(owner).copied().flatten() else {
            continue;
        };
        let (exit_state, exit_choice) = origin
            .get(owner)
            .and_then(|actions| actions.get(exit))
            .copied()
            .ok_or(FhError::InvalidState)?;
        *policy.get_mut(exit_state).ok_or(FhError::InvalidState)? = Some(exit_choice);
        expand_zero_time_component_policy(product, members, exit_state, &mut policy, item)?;
    }
    Ok((values, policy))
}

fn has_cycle(graph: &Graph<'_>) -> Result<bool, FhError> {
    let count = graph.product.states.len();
    let mut indegree = vec![0_usize; count];
    for choices in &graph.choices {
        for choice in choices {
            for edge in &choice.edges {
                let degree = indegree
                    .get_mut(edge.to.index())
                    .ok_or(FhError::InvalidState)?;
                *degree = degree.checked_add(1).ok_or(FhError::InvalidState)?;
            }
        }
    }
    let mut ready = VecDeque::new();
    for (state, degree) in indegree.iter().enumerate() {
        if *degree == 0 {
            ready.push_back(state);
        }
    }
    let mut visited = 0_usize;
    while let Some(state) = ready.pop_front() {
        visited = visited.checked_add(1).ok_or(FhError::InvalidState)?;
        for choice in graph.choices.get(state).ok_or(FhError::InvalidState)? {
            for edge in &choice.edges {
                let degree = indegree
                    .get_mut(edge.to.index())
                    .ok_or(FhError::InvalidState)?;
                *degree = degree.checked_sub(1).ok_or(FhError::InvalidState)?;
                if *degree == 0 {
                    ready.push_back(edge.to.index());
                }
            }
        }
    }
    Ok(visited != count)
}

struct ZeroTimeSolver<'p, 'i, 'a> {
    product: &'p ProbProduct,
    terminal: &'p [Option<Q>],
    objective: FhObjective,
    max_rational_bits: u64,
    item: &'i ItemExec<'a>,
    component_of: Vec<Option<usize>>,
    components: Vec<Vec<usize>>,
    values: Vec<Option<Q>>,
    policy: Vec<Option<usize>>,
    visiting: Vec<bool>,
    solved_components: Vec<bool>,
}

impl<'p> ZeroTimeSolver<'p, '_, '_> {
    /// The value of `state`: its expectation under the objective's best
    /// choice, or its component's best exit for a member of a zero-time end
    /// component.
    ///
    /// The depth-first evaluation runs on an explicit stack of [`ZeroTimeCall`]
    /// frames, one per open call of the five steps it is made of (a state's
    /// value, an ordinary state's choices, one choice's expectation, a
    /// component's exits, one exit's expectation), so a zero-time path of any
    /// length is decided in constant native stack. Every state is read, every
    /// value stored and every error raised in the order of the depth-first
    /// recursion over those steps.
    fn value(&mut self, state: usize) -> Result<Q, FhError> {
        let mut calls = vec![ZeroTimeCall::Value {
            state,
            started: false,
        }];
        let mut returned = None;
        loop {
            let Some(call) = calls.last_mut() else {
                return match returned {
                    Some(Returned::Value(value)) => Ok(value),
                    _ => Err(FhError::InvalidState),
                };
            };
            match self.resume(call, returned.take())? {
                Resumed::Call(next) => calls.push(next),
                Resumed::Again => {}
                Resumed::Return(value) => {
                    calls.pop();
                    returned = Some(value);
                }
            }
        }
    }

    /// Run `call` from where it stopped, given the value of the call it made
    /// last (`None` when it starts or resumes without one), up to its next
    /// call, its return, or the end of its set-up.
    fn resume(
        &mut self,
        call: &mut ZeroTimeCall<'p>,
        returned: Option<Returned>,
    ) -> Result<Resumed<'p>, FhError> {
        match call {
            ZeroTimeCall::Value { state, started } => {
                let state = *state;
                if *started {
                    return match returned {
                        // An ordinary state's value is its own call's.
                        Some(Returned::Value(value)) => Ok(Resumed::Return(Returned::Value(value))),
                        // A member's value was stored by its component's call.
                        _ => self
                            .values
                            .get(state)
                            .and_then(Clone::clone)
                            .map(|value| Resumed::Return(Returned::Value(value)))
                            .ok_or(FhError::InvalidState),
                    };
                }
                *started = true;
                if let Some(value) = self.values.get(state).and_then(Clone::clone) {
                    return Ok(Resumed::Return(Returned::Value(value)));
                }
                if self.visiting.get(state).copied().unwrap_or(true) {
                    return Err(FhError::Cycle);
                }
                Ok(Resumed::Call(
                    match self.component_of.get(state).copied().flatten() {
                        None => ZeroTimeCall::Ordinary {
                            state,
                            groups: None,
                            candidates: Vec::new(),
                            next: 0,
                        },
                        Some(component) => ZeroTimeCall::Component {
                            component,
                            members: None,
                            exits: Vec::new(),
                            member: 0,
                            groups: Vec::new(),
                            choice: 0,
                        },
                    },
                ))
            }
            ZeroTimeCall::Ordinary {
                state,
                groups,
                candidates,
                next,
            } => {
                let state = *state;
                let Some(groups) = groups else {
                    if let Some(value) = self.values.get(state).and_then(Clone::clone) {
                        return Ok(Resumed::Return(Returned::Value(value)));
                    }
                    if self.visiting.get(state).copied().unwrap_or(true) {
                        return Err(FhError::Cycle);
                    }
                    if let Some(slot) = self.visiting.get_mut(state) {
                        *slot = true;
                    }
                    if let Some(value) = self.terminal.get(state).cloned().flatten() {
                        return self.ordinary_decided(state, value);
                    }
                    let found = self.groups(state)?;
                    if found.is_empty() {
                        return Err(FhError::MissingAction);
                    }
                    *groups = Some(found);
                    return Ok(Resumed::Again);
                };
                if let Some(Returned::Value(value)) = returned {
                    candidates.push((*next - 1, value));
                }
                if let Some(edges) = groups.get_mut(*next) {
                    let edges = std::mem::take(edges);
                    *next += 1;
                    return Ok(Resumed::Call(ZeroTimeCall::Expectation {
                        edges,
                        mass: self.item.zero()?,
                        value: self.item.zero()?,
                        next: 0,
                    }));
                }
                let (choice, value) = self
                    .extreme(std::mem::take(candidates))?
                    .ok_or(FhError::InvalidState)?;
                if let Some(slot) = self.policy.get_mut(state) {
                    *slot = Some(choice);
                }
                self.ordinary_decided(state, value)
            }
            ZeroTimeCall::Expectation {
                edges,
                mass,
                value,
                next,
            } => {
                if let (Some(Returned::Value(successor)), Some(edge)) =
                    (returned, next.checked_sub(1).and_then(|at| edges.get(at)))
                {
                    let term = self.item.mul(&edge.probability, &successor)?;
                    *value = self.item.add(value, &term)?;
                }
                if let Some(edge) = edges.get(*next) {
                    *mass = self.item.add(mass, &edge.probability)?;
                    *next += 1;
                    return Ok(Resumed::Call(ZeroTimeCall::Value {
                        state: edge.to.index(),
                        started: false,
                    }));
                }
                if !is_one(mass) {
                    return Err(FhError::InvalidProbability);
                }
                Ok(Resumed::Return(Returned::Value(value.clone())))
            }
            ZeroTimeCall::Component {
                component,
                members,
                exits,
                member,
                groups,
                choice,
            } => {
                let component = *component;
                let Some((members, member_set)) = members else {
                    if self
                        .solved_components
                        .get(component)
                        .copied()
                        .unwrap_or(false)
                    {
                        return Ok(Resumed::Return(Returned::Done));
                    }
                    let list = self
                        .components
                        .get(component)
                        .cloned()
                        .ok_or(FhError::InvalidState)?;
                    let set = list.iter().copied().collect::<BTreeSet<_>>();
                    for state in &list {
                        if let Some(slot) = self.visiting.get_mut(*state) {
                            *slot = true;
                        }
                    }
                    *members = Some((list, set));
                    return Ok(Resumed::Again);
                };
                if let Some(Returned::Exit(exit_value, internal_mass)) = returned {
                    let state = members
                        .get(member.checked_sub(1).ok_or(FhError::InvalidState)?)
                        .copied()
                        .ok_or(FhError::InvalidState)?;
                    let one = self.item.one()?;
                    let denominator = self.item.sub(&one, &internal_mass)?;
                    if !denominator.is_zero() {
                        let value = self
                            .item
                            .div(&exit_value, &denominator)?
                            .ok_or(FhError::InvalidProbability)?;
                        if !rational_fits(&value, self.max_rational_bits) {
                            return Err(FhError::InvalidProbability);
                        }
                        exits.push((state, *choice - 1, value));
                    }
                }
                loop {
                    if let Some(edges) = groups.get_mut(*choice) {
                        *choice += 1;
                        let internal = edges.iter().all(|edge| {
                            edge.probability.is_zero() || member_set.contains(&edge.to.index())
                        });
                        if internal {
                            continue;
                        }
                        let edges = std::mem::take(edges)
                            .into_iter()
                            .map(|edge| (edge, member_set.contains(&edge.to.index())))
                            .collect();
                        return Ok(Resumed::Call(ZeroTimeCall::Exit {
                            edges,
                            outside: self.item.zero()?,
                            internal: self.item.zero()?,
                            next: 0,
                        }));
                    }
                    let Some(state) = members.get(*member).copied() else {
                        break;
                    };
                    *member += 1;
                    *groups = self.groups(state)?;
                    *choice = 0;
                }
                let members = std::mem::take(members);
                self.component_decided(component, &members, std::mem::take(exits))?;
                Ok(Resumed::Return(Returned::Done))
            }
            ZeroTimeCall::Exit {
                edges,
                outside,
                internal,
                next,
            } => {
                if let (Some(Returned::Value(successor)), Some((edge, _))) =
                    (returned, next.checked_sub(1).and_then(|at| edges.get(at)))
                {
                    let term = self.item.mul(&edge.probability, &successor)?;
                    *outside = self.item.add(outside, &term)?;
                }
                while let Some(&(edge, member)) = edges.get(*next) {
                    *next += 1;
                    if edge.probability.is_zero() {
                        continue;
                    }
                    if member {
                        *internal = self.item.add(internal, &edge.probability)?;
                    } else {
                        return Ok(Resumed::Call(ZeroTimeCall::Value {
                            state: edge.to.index(),
                            started: false,
                        }));
                    }
                }
                Ok(Resumed::Return(Returned::Exit(
                    outside.clone(),
                    internal.clone(),
                )))
            }
        }
    }

    /// The choices of `state`, grouped by action.
    fn groups(&self, state: usize) -> Result<Vec<Vec<&'p ProbEdge>>, FhError> {
        action_groups(self.product, ProbStateId(state), self.item)
    }

    /// Store `value` as the value of the ordinary state `state`.
    fn ordinary_decided(&mut self, state: usize, value: Q) -> Result<Resumed<'p>, FhError> {
        if !rational_fits(&value, self.max_rational_bits) {
            return Err(FhError::InvalidProbability);
        }
        if let Some(slot) = self.values.get_mut(state) {
            *slot = Some(value.clone());
        }
        if let Some(slot) = self.visiting.get_mut(state) {
            *slot = false;
        }
        Ok(Resumed::Return(Returned::Value(value)))
    }

    /// Give every member of `component` the value of its best exit (zero
    /// when it has none) and record that exit in the policy.
    fn component_decided(
        &mut self,
        component: usize,
        members: &[usize],
        exits: Vec<(usize, usize, Q)>,
    ) -> Result<(), FhError> {
        let best = extreme(
            self.objective,
            exits
                .into_iter()
                .map(|(state, choice, value)| ((state, choice), value))
                .collect(),
            self.item,
        )?;
        let value = match &best {
            Some((_, value)) => value.clone(),
            None => self.item.zero()?,
        };
        for state in members {
            if let Some(slot) = self.values.get_mut(*state) {
                *slot = Some(value.clone());
            }
            if let Some(slot) = self.visiting.get_mut(*state) {
                *slot = false;
            }
        }
        if let Some(((exit_state, exit_choice), _)) = best {
            if let Some(slot) = self.policy.get_mut(exit_state) {
                *slot = Some(exit_choice);
            }
            expand_zero_time_component_policy(
                self.product,
                members,
                exit_state,
                &mut self.policy,
                self.item,
            )?;
        }
        if let Some(slot) = self.solved_components.get_mut(component) {
            *slot = true;
        }
        Ok(())
    }

    fn extreme(&self, candidates: Vec<(usize, Q)>) -> Result<Option<(usize, Q)>, FhError> {
        extreme(self.objective, candidates, self.item)
    }
}

/// The candidate with the least (`Min`) or greatest (`Max`) value. Among equal
/// values `Min` keeps the first and `Max` the last.
fn extreme<T>(
    objective: FhObjective,
    candidates: Vec<(T, Q)>,
    item: &ItemExec<'_>,
) -> Result<Option<(T, Q)>, FhError> {
    let mut best: Option<(T, Q)> = None;
    for candidate in candidates {
        let replace = match &best {
            None => true,
            Some((_, current)) => {
                let order = item.cmp(&candidate.1, current)?;
                match objective {
                    FhObjective::Min => order == Ordering::Less,
                    FhObjective::Max => order != Ordering::Less,
                }
            }
        };
        if replace {
            best = Some(candidate);
        }
    }
    Ok(best)
}

/// One open call of [`ZeroTimeSolver::value`]'s depth-first evaluation.
enum ZeroTimeCall<'p> {
    /// The value of a state: memoized, an ordinary state's, or its
    /// component's. `started` once it made its one call.
    Value { state: usize, started: bool },
    /// An ordinary state: its choices once read, the value of each choice
    /// finished so far, and the next choice to evaluate.
    Ordinary {
        state: usize,
        groups: Option<Vec<Vec<&'p ProbEdge>>>,
        candidates: Vec<(usize, Q)>,
        next: usize,
    },
    /// One choice's expectation: its edges, the mass and value summed so
    /// far, and the next edge.
    Expectation {
        edges: Vec<&'p ProbEdge>,
        mass: Q,
        value: Q,
        next: usize,
    },
    /// A zero-time end component: its members (and as a set) once opened,
    /// the exits found so far, the next member to read, and the choices of
    /// the member being read with the next one to try.
    Component {
        component: usize,
        members: Option<(Vec<usize>, BTreeSet<usize>)>,
        exits: Vec<(usize, usize, Q)>,
        member: usize,
        groups: Vec<Vec<&'p ProbEdge>>,
        choice: usize,
    },
    /// One exit's expectation: its edges with whether each stays in the
    /// component, the value leaving it and the mass staying so far, and the
    /// next edge.
    Exit {
        edges: Vec<(&'p ProbEdge, bool)>,
        outside: Q,
        internal: Q,
        next: usize,
    },
}

/// What a finished [`ZeroTimeCall`] hands to the call that made it.
enum Returned {
    /// A state's or a choice's value.
    Value(Q),
    /// A component is solved; its members' values are stored.
    Done,
    /// An exit's value leaving the component and its mass staying in it.
    Exit(Q, Q),
}

/// What resuming a [`ZeroTimeCall`] decided.
enum Resumed<'p> {
    /// It makes this call next.
    Call(ZeroTimeCall<'p>),
    /// It finished with this result.
    Return(Returned),
    /// It finished its set-up; resume it again.
    Again,
}

/// Expand the selected MEC exit into a proper policy: every other member
/// follows the first canonical internal action on a shortest path to the
/// exit owner (FR-198/ADR-028 UR-7).
fn expand_zero_time_component_policy(
    product: &ProbProduct,
    component: &[usize],
    owner: usize,
    policy: &mut [Option<usize>],
    item: &ItemExec<'_>,
) -> Result<(), FhError> {
    let members = component.iter().copied().collect::<BTreeSet<_>>();
    let mut distance = vec![None; product.states.len()];
    *distance.get_mut(owner).ok_or(FhError::InvalidState)? = Some(0_usize);
    loop {
        let mut changed = false;
        for state in component {
            if distance.get(*state).copied().flatten().is_some() {
                continue;
            }
            let groups = action_groups(product, ProbStateId(*state), item)?;
            let nearest = groups
                .iter()
                .filter(|edges| {
                    edges.iter().all(|edge| {
                        edge.probability.is_zero() || members.contains(&edge.to.index())
                    })
                })
                .flat_map(|edges| {
                    edges
                        .iter()
                        .filter(|edge| !edge.probability.is_zero())
                        .map(|edge| edge.to.index())
                })
                .filter_map(|target| distance.get(target).copied().flatten().map(|d| d + 1))
                .min();
            if let Some(nearest) = nearest {
                *distance.get_mut(*state).ok_or(FhError::InvalidState)? = Some(nearest);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for state in component {
        if *state == owner {
            continue;
        }
        let current = distance
            .get(*state)
            .copied()
            .flatten()
            .ok_or(FhError::InvalidState)?;
        let groups = action_groups(product, ProbStateId(*state), item)?;
        let selected = groups
            .iter()
            .position(|edges| {
                edges
                    .iter()
                    .all(|edge| edge.probability.is_zero() || members.contains(&edge.to.index()))
                    && edges.iter().any(|edge| {
                        !edge.probability.is_zero()
                            && distance
                                .get(edge.to.index())
                                .copied()
                                .flatten()
                                .is_some_and(|next| next < current)
                    })
            })
            .ok_or(FhError::InvalidState)?;
        *policy.get_mut(*state).ok_or(FhError::InvalidState)? = Some(selected);
    }
    Ok(())
}

/// Run the shared exact pass for an untimed acyclic measure product under the
/// item's bounds: every sum is admitted against the item's value bounds, and
/// every state and edge visit counts against the item-wide visit bound.
///
/// # Errors
/// [`FhError::RationalBits`] when a value exceeds `max_rational_bits`;
/// [`FhError::Stopped`] when the item stops; otherwise as
/// [`decide_bounded_event`].
#[implements("FR-197-AC-4")]
pub fn decide_measure_exact(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: FhObjective,
    max_rational_bits: u64,
    item: &ItemExec<'_>,
) -> Result<FhResult, FhError> {
    if terminal.len() != product.states.len() {
        return Err(FhError::InvalidState);
    }
    let (order, _lease) = topological_order(product, item)?;
    let exact = exact_pass(
        product,
        terminal,
        objective,
        &order,
        max_rational_bits,
        item,
        RowWork::General,
    )?;
    Ok(FhResult::Exact {
        values: exact.values,
        policy: exact.policy,
    })
}

#[implements("FR-197-AC-4", "FR-203-AC-23", "FR-203-AC-42")]
fn induction(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: FhObjective,
    threshold: &Rational,
    max_rational_bits: u64,
    (precision_bits, max_precision_bits): (u32, u32),
    item: &ItemExec<'_>,
    work: RowWork<'_>,
) -> Result<FhResult, FhError> {
    let (order, _lease) = topological_order(product, item)?;
    #[cfg(feature = "test-support")]
    if matches!(work, RowWork::BoundedEvent(_)) {
        super::PRODUCT_CONSTRUCTION.with(|counts| {
            let mut next = counts.get();
            next.bounded_passes += 1;
            counts.set(next);
        });
    }
    // An exact value over the rational size bound is not an error here: the
    // pass is redone in outward-rounded dyadic intervals.
    match exact_pass(
        product,
        terminal,
        objective,
        &order,
        max_rational_bits,
        item,
        work,
    ) {
        Ok(exact) => {
            return Ok(FhResult::Exact {
                values: exact.values,
                policy: exact.policy,
            });
        }
        Err(FhError::RationalBits { .. }) => {}
        Err(error) => return Err(error),
    }

    #[cfg(feature = "test-support")]
    if matches!(work, RowWork::BoundedEvent(_)) {
        super::PRODUCT_CONSTRUCTION.with(|counts| {
            let mut next = counts.get();
            next.interval_retries += 1;
            counts.set(next);
        });
    }
    let mut bits = precision_bits;
    loop {
        let intervals = interval_pass(
            product,
            terminal,
            objective,
            &order,
            bits,
            item,
            work.observer(),
        )?;
        let mut ambiguous = false;
        for (_, _, initial) in &product.initial {
            let index = initial.index();
            let lower = intervals.lower.get(index).ok_or(FhError::InvalidState)?;
            let upper = intervals.upper.get(index).ok_or(FhError::InvalidState)?;
            let lower_value = lower.rational(item)?;
            let upper_value = upper.rational(item)?;
            if item.le(&lower_value, threshold)? && item.le(threshold, &upper_value)? {
                ambiguous = true;
                break;
            }
        }
        if ambiguous {
            if bits == max_precision_bits {
                return Ok(FhResult::PrecisionBudget {
                    lower: intervals.lower,
                    upper: intervals.upper,
                });
            }
            bits = bits.saturating_mul(2).min(max_precision_bits);
            continue;
        }
        return Ok(FhResult::Bounds {
            lower: intervals.lower,
            upper: intervals.upper,
            precision_bits: bits,
            policy: intervals.policy,
        });
    }
}

struct ExactValues {
    values: Vec<Q>,
    policy: Vec<Option<usize>>,
}

struct IntervalValues {
    lower: Vec<Dyadic>,
    upper: Vec<Dyadic>,
    policy: Vec<Option<usize>>,
}

#[implements("FR-203-AC-42")]
fn exact_pass(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: FhObjective,
    order: &[ProbStateId],
    max_rational_bits: u64,
    item: &ItemExec<'_>,
    work: RowWork<'_>,
) -> Result<ExactValues, FhError> {
    let observe_sparse_work = work.observer();
    // The vectors are leased while the pass fills them; each stored value is
    // its own lease, held until its last owner drops.
    let _lease = reserve(
        item,
        product
            .states
            .len()
            .saturating_mul(std::mem::size_of::<Q>() + std::mem::size_of::<Option<usize>>()),
    )?;
    let mut values = vec![item.zero()?; product.states.len()];
    let mut policy = vec![None; product.states.len()];
    for state in order.iter().rev().copied() {
        item.visit()?;
        let index = state.index();
        if let Some(value) = terminal.get(index).ok_or(FhError::InvalidState)? {
            check_fits(value, max_rational_bits)?;
            *values.get_mut(index).ok_or(FhError::InvalidState)? = value.clone();
            continue;
        }
        let choices = action_groups(product, state, item)?;
        if choices.is_empty() {
            return Err(FhError::MissingAction);
        }
        let mut selected: Option<(usize, Q)> = None;
        for (choice_index, edges) in choices.iter().enumerate() {
            let started = observe_sparse_work.map(|_| std::time::Instant::now());
            let value = weighted_value(edges, &values, item, work);
            if let (Some(observe), Some(started)) = (observe_sparse_work, started) {
                observe(started.elapsed());
            }
            let value = value?;
            let replace = match selected.as_ref() {
                None => true,
                Some((_, current)) => prefer(objective, &value, current, item)?,
            };
            if replace {
                selected = Some((choice_index, value));
            }
        }
        let (choice_index, value) = selected.ok_or(FhError::MissingAction)?;
        check_fits(&value, max_rational_bits)?;
        *values.get_mut(index).ok_or(FhError::InvalidState)? = value;
        *policy.get_mut(index).ok_or(FhError::InvalidState)? = Some(choice_index);
    }
    Ok(ExactValues { values, policy })
}

/// Whether `value` is strictly better than `current` under `objective`.
fn prefer(
    objective: FhObjective,
    value: &Rational,
    current: &Rational,
    item: &ItemExec<'_>,
) -> Result<bool, FhError> {
    Ok(match objective {
        FhObjective::Min => item.lt(value, current)?,
        FhObjective::Max => item.gt(value, current)?,
    })
}

/// [`FhError::RationalBits`] when `value` is over `bound` bits.
fn check_fits(value: &Rational, bound: u64) -> Result<(), FhError> {
    if rational_fits(value, bound) {
        return Ok(());
    }
    Err(FhError::RationalBits {
        bound,
        actual: value
            .numerator()
            .magnitude_bits()
            .max(value.denominator().magnitude_bits()),
    })
}

/// Reserve `bytes` of the item's builder storage until the lease drops.
fn reserve(item: &ItemExec<'_>, bytes: usize) -> Result<StorageLease, FhError> {
    let bytes = u64::try_from(bytes).map_err(|_| FhError::InvalidState)?;
    Ok(item.kernel(item.storage().reserve(bytes))?)
}

#[implements("FR-203-AC-42")]
fn interval_pass(
    product: &ProbProduct,
    terminal: &[Option<Q>],
    objective: FhObjective,
    order: &[ProbStateId],
    bits: u32,
    item: &ItemExec<'_>,
    observe_sparse_work: Option<&dyn Fn(std::time::Duration)>,
) -> Result<IntervalValues, FhError> {
    // Every endpoint of one pass has the exponent `bits`, so endpoints order
    // exactly as their mantissas do.
    let zero = Dyadic {
        mantissa: item.boxed(Integer::zero())?,
        exponent: bits,
    };
    let mut lower = vec![zero.clone(); product.states.len()];
    let mut upper = vec![zero; product.states.len()];
    let mut policy = vec![None; product.states.len()];
    for state in order.iter().rev().copied() {
        let index = state.index();
        if let Some(value) = terminal.get(index).ok_or(FhError::InvalidState)? {
            *lower.get_mut(index).ok_or(FhError::InvalidState)? = round(value, bits, false, item)?;
            *upper.get_mut(index).ok_or(FhError::InvalidState)? = round(value, bits, true, item)?;
            continue;
        }
        let choices = action_groups(product, state, item)?;
        if choices.is_empty() {
            return Err(FhError::MissingAction);
        }
        let mut action_values = Vec::with_capacity(choices.len());
        for edges in &choices {
            let started = observe_sparse_work.map(|_| std::time::Instant::now());
            let value = weighted_interval(edges, &lower, &upper, bits, item);
            if let (Some(observe), Some(started)) = (observe_sparse_work, started) {
                observe(started.elapsed());
            }
            let (choice_lower, choice_upper) = value?;
            action_values.push((choice_lower, choice_upper));
        }
        let (first_lower, first_upper) = action_values.first().ok_or(FhError::MissingAction)?;
        let (mut value_lower, mut value_upper) = (first_lower.clone(), first_upper.clone());
        for (candidate_lower, candidate_upper) in action_values.iter().skip(1) {
            match objective {
                FhObjective::Min => {
                    if candidate_lower.mantissa < value_lower.mantissa {
                        value_lower = candidate_lower.clone();
                    }
                    if candidate_upper.mantissa < value_upper.mantissa {
                        value_upper = candidate_upper.clone();
                    }
                }
                FhObjective::Max => {
                    if candidate_lower.mantissa > value_lower.mantissa {
                        value_lower = candidate_lower.clone();
                    }
                    if candidate_upper.mantissa > value_upper.mantissa {
                        value_upper = candidate_upper.clone();
                    }
                }
            }
        }
        *policy.get_mut(index).ok_or(FhError::InvalidState)? =
            action_values.iter().enumerate().find_map(
                |(candidate, (candidate_lower, candidate_upper))| {
                    let proven_optimal = action_values.iter().enumerate().all(
                        |(other, (other_lower, other_upper))| {
                            if candidate == other {
                                return true;
                            }
                            match objective {
                                FhObjective::Min => {
                                    candidate_upper.mantissa <= other_lower.mantissa
                                }
                                FhObjective::Max => {
                                    candidate_lower.mantissa >= other_upper.mantissa
                                }
                            }
                        },
                    );
                    proven_optimal.then_some(candidate)
                },
            );
        *lower.get_mut(index).ok_or(FhError::InvalidState)? = value_lower;
        *upper.get_mut(index).ok_or(FhError::InvalidState)? = value_upper;
    }
    Ok(IntervalValues {
        lower,
        upper,
        policy,
    })
}

/// The states in topological order, with the lease on the order's storage.
fn topological_order(
    product: &ProbProduct,
    item: &ItemExec<'_>,
) -> Result<(Vec<ProbStateId>, StorageLease), FhError> {
    let mut lease = reserve(
        item,
        product
            .states
            .len()
            .saturating_mul(std::mem::size_of::<usize>() + 2 * std::mem::size_of::<ProbStateId>()),
    )?;
    let state_count = product.states.len();
    let mut indegree = vec![0_usize; state_count];
    for edge in &product.edges {
        item.visit()?;
        if edge.from.index() >= state_count || edge.to.index() >= state_count {
            return Err(FhError::InvalidState);
        }
        indegree[edge.to.index()] = indegree[edge.to.index()]
            .checked_add(1)
            .ok_or(FhError::InvalidState)?;
    }
    let mut ready = VecDeque::new();
    for (index, degree) in indegree.iter().enumerate() {
        item.visit()?;
        if *degree == 0 {
            ready.push_back(ProbStateId(index));
        }
    }
    let mut order = Vec::with_capacity(state_count);
    while let Some(state) = ready.pop_front() {
        item.visit()?;
        order.push(state);
        for edge in product.outgoing(state) {
            item.visit()?;
            let degree = indegree
                .get_mut(edge.to.index())
                .ok_or(FhError::InvalidState)?;
            *degree = degree.checked_sub(1).ok_or(FhError::InvalidState)?;
            if *degree == 0 {
                ready.push_back(edge.to);
            }
        }
    }
    if order.len() != state_count {
        return Err(FhError::Cycle);
    }
    for (_, _, initial) in &product.initial {
        if initial.index() >= state_count {
            return Err(FhError::InvalidState);
        }
    }
    drop(indegree);
    drop(ready);
    // Only the order outlives the pass that built it.
    let order_bytes = order
        .capacity()
        .saturating_mul(std::mem::size_of::<ProbStateId>());
    item.kernel(lease.resize(u64::try_from(order_bytes).map_err(|_| FhError::InvalidState)?))?;
    Ok((order, lease))
}

fn action_groups<'p>(
    product: &'p ProbProduct,
    state: ProbStateId,
    item: &ItemExec<'_>,
) -> Result<Vec<Vec<&'p ProbEdge>>, FhError> {
    let edges = product.outgoing(state);
    for edge in edges {
        item.poll()?;
        if edge.from != state {
            return Err(FhError::InvalidState);
        }
    }
    if product.kind == ProductKind::Dtmc {
        return if edges.is_empty() {
            Ok(Vec::new())
        } else {
            let mut group = Vec::with_capacity(edges.len());
            for edge in edges {
                item.poll()?;
                group.push(edge);
            }
            Ok(vec![group])
        };
    }
    let mut groups: Vec<(ProductAction, Vec<&ProbEdge>)> = Vec::new();
    for edge in edges {
        item.poll()?;
        if is_negative(&edge.probability) {
            return Err(FhError::InvalidProbability);
        }
        let mut matching = None;
        for (group_index, (action, _)) in groups.iter().enumerate() {
            item.poll()?;
            if action_equal(action, &edge.choice) {
                matching = Some(group_index);
                break;
            }
        }
        match matching.and_then(|index| groups.get_mut(index)) {
            Some((_, group)) => group.push(edge),
            None => groups.push((edge.choice.clone(), vec![edge])),
        }
    }
    for (_, group) in &groups {
        validate_probability_mass(group, item)?;
    }
    Ok(groups.into_iter().map(|(_, edges)| edges).collect())
}

fn action_equal(left: &ProductAction, right: &ProductAction) -> bool {
    match (left, right) {
        (ProductAction::Reset, ProductAction::Reset) => true,
        (ProductAction::Identity(left), ProductAction::Identity(right)) => left == right,
        (ProductAction::PostState(left), ProductAction::PostState(right)) => left == right,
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

#[implements("FR-197-AC-1", "FR-197-AC-3", "FR-203-AC-42")]
fn weighted_value(
    edges: &[&ProbEdge],
    values: &[Q],
    item: &ItemExec<'_>,
    work: RowWork<'_>,
) -> Result<Q, FhError> {
    validate_probability_mass(edges, item)?;
    let mut sum = item.zero()?;
    for edge in edges {
        item.visit()?;
        let value = values.get(edge.to.index()).ok_or(FhError::InvalidState)?;
        sum = match work {
            RowWork::General => {
                let term = item.mul(&edge.probability, value)?;
                item.add(&sum, &term)?
            }
            RowWork::BoundedEvent(_) => {
                let next = item.finish(filament_exact::evaluate_rational_product_prefix(
                    &sum,
                    &edge.probability,
                    value,
                    item.bounds(),
                    item.storage(),
                ))?;
                item.q(next)?
            }
        };
    }
    #[cfg(feature = "test-support")]
    if matches!(work, RowWork::BoundedEvent(_)) {
        super::PRODUCT_CONSTRUCTION.with(|counts| {
            let mut next = counts.get();
            next.prefix_rows += 1;
            next.prefix_edges += edges.len();
            counts.set(next);
        });
    }
    Ok(sum)
}

/// Account the unsummarized Exact sites of one fixed Boolean workload.
/// The only edge slice is the original source row. Keep every result alive
/// through the caller's comparison without constructing time-product keys.
///
/// # Errors
/// Returns the first cancellation, arithmetic or storage stop in row order.
#[doc(hidden)]
#[implements("FR-741-AC-12", "FR-741-AC-18", "FR-203-AC-13")]
pub fn stationary_accounting(
    edges: &[ProbEdge],
    fault: Option<ProbStateId>,
    horizon: u64,
    item: &ItemExec<'_>,
) -> Result<Vec<Q>, FhError> {
    let n = usize::try_from(horizon).map_err(|_| FhError::InvalidState)?;
    if n > 1000 {
        return Err(FhError::InvalidState);
    }
    let (states, row, failed) = match (n, edges, fault) {
        (0, [], None) => (1, None, 0),
        (1.., [a, b, c, d], Some(f)) if matches!(f.index(), 1 | 2) => {
            (n + 2, Some([a, b, c, d]), f.index())
        }
        _ => return Err(FhError::InvalidState),
    };
    // Terminal slots are funded in discovery order, which at n=1 may
    // discover the healthy endpoint before the failed endpoint.
    let (one, zero) = match (n, failed) {
        (0, _) => (item.one()?, None),
        (1, 2) => (item.one()?, Some(item.zero()?)),
        _ => {
            let zero = item.zero()?;
            (item.one()?, Some(zero))
        }
    };
    // Graph::with_terminals checks each row before refining zero-time
    // components. These additions are polled, with no edge visit here.
    for _ in 0..n {
        let mut mass = item.zero()?;
        for edge in edges {
            mass = item.add(&mass, &edge.probability)?;
        }
        if !is_one(&mass) {
            return Err(FhError::InvalidProbability);
        }
    }
    // First scan drops terminal states. The remaining n rows each have a
    // failed draw, so the second scan drops all of them. Each scan charges
    // a state, a choice and its four edges for each nonterminal row.
    let visit = |count: usize| -> Result<(), FhError> {
        for _ in 0..count {
            item.visit()?;
        }
        Ok(())
    };
    visit(1 + states + 5 * n + 6 * n)?;
    let mut topology = reserve(
        item,
        states * (std::mem::size_of::<usize>() + 2 * std::mem::size_of::<ProbStateId>()),
    )?;
    visit(2 * states + 8 * n)?;
    item.kernel(topology.resize((states * std::mem::size_of::<ProbStateId>()) as u64))?;
    let _workspace = reserve(
        item,
        states * (std::mem::size_of::<Q>() + std::mem::size_of::<Option<usize>>()),
    )?;
    let mut retained = vec![item.zero()?; states];
    visit(states - n)?;
    let (Some(row), Some(zero)) = (row, zero) else {
        retained[0] = one;
        return Ok(retained);
    };
    let healthy = 3 - failed;
    retained[failed] = zero;
    retained[healthy] = one;
    // Reuse the two destination indices of the only source row. Old
    // powers move into the unused tail so their leases stay live.
    for remaining in (0..n).rev() {
        item.visit()?;
        let next = weighted_value(&row, &retained, item, RowWork::BoundedEvent(None))?;
        if remaining == 0 {
            retained[0] = next;
        } else {
            retained[remaining + 2] = std::mem::replace(&mut retained[healthy], next);
        }
    }
    Ok(retained)
}

fn weighted_interval(
    edges: &[&ProbEdge],
    lower: &[Dyadic],
    upper: &[Dyadic],
    bits: u32,
    item: &ItemExec<'_>,
) -> Result<(Dyadic, Dyadic), FhError> {
    validate_probability_mass(edges, item)?;
    let scale = item.from_integer(&power_of_two(bits, item)?)?;
    let mut lower_sum = item.zero()?;
    let mut upper_sum = item.zero()?;
    for edge in edges {
        let edge_lower = lower.get(edge.to.index()).ok_or(FhError::InvalidState)?;
        let edge_upper = upper.get(edge.to.index()).ok_or(FhError::InvalidState)?;
        let edge_lower = edge_lower.rational(item)?;
        let lower_term = item.mul(&edge.probability, &edge_lower)?;
        lower_sum = item.add(&lower_sum, &lower_term)?;
        let edge_upper = edge_upper.rational(item)?;
        let upper_term = item.mul(&edge.probability, &edge_upper)?;
        upper_sum = item.add(&upper_sum, &upper_term)?;
    }
    let lower_scaled = item.mul(&lower_sum, &scale)?;
    let upper_scaled = item.mul(&upper_sum, &scale)?;
    Ok((
        round_scaled(&lower_scaled, bits, false, item)?,
        round_scaled(&upper_scaled, bits, true, item)?,
    ))
}

fn validate_probability_mass(edges: &[&ProbEdge], item: &ItemExec<'_>) -> Result<(), FhError> {
    let mut total = item.zero()?;
    for edge in edges {
        item.visit()?;
        if is_negative(&edge.probability) {
            return Err(FhError::InvalidProbability);
        }
        total = item.add(&total, &edge.probability)?;
    }
    if !is_one(&total) {
        return Err(FhError::InvalidProbability);
    }
    Ok(())
}

/// `2^bits`.
fn power_of_two(bits: u32, item: &ItemExec<'_>) -> Result<Integer, FhError> {
    let two = item.integer(2)?;
    let power = item.kernel(two.pow(
        &Integer::from(u64::from(bits)),
        item.bounds(),
        item.storage(),
    ))?;
    Ok(item.copy_integer(power.numerator())?)
}

/// The endpoint of `value` at `2^-bits`, rounded toward positive infinity when
/// `upward` and toward negative infinity otherwise.
///
/// # Errors
/// [`FhError::Stopped`] when the item stops.
pub fn round(
    value: &Rational,
    bits: u32,
    upward: bool,
    item: &ItemExec<'_>,
) -> Result<Dyadic, FhError> {
    let scale = power_of_two(bits, item)?;
    let scaled = item.integer_arithmetic(IntegerArithmetic::Multiply(value.numerator(), &scale))?;
    quotient_endpoint(&scaled, value.denominator(), bits, upward, item)
}

/// As [`round`], for a `value` already multiplied by `2^bits`.
fn round_scaled(
    value: &Rational,
    bits: u32,
    upward: bool,
    item: &ItemExec<'_>,
) -> Result<Dyadic, FhError> {
    quotient_endpoint(value.numerator(), value.denominator(), bits, upward, item)
}

/// The floor or ceiling of `numerator / denominator` as the mantissa at
/// exponent `bits`.
fn quotient_endpoint(
    numerator: &Integer,
    denominator: &Integer,
    bits: u32,
    upward: bool,
    item: &ItemExec<'_>,
) -> Result<Dyadic, FhError> {
    let (floor, remainder) = item.floor_div_mod(numerator, denominator)?;
    let mantissa = if upward && !remainder.is_zero() {
        item.integer_arithmetic(IntegerArithmetic::Add(&floor, &Integer::one()))?
    } else {
        floor
    };
    Ok(Dyadic {
        mantissa: item.boxed(mantissa)?,
        exponent: bits,
    })
}

pub(super) fn rational_fits(value: &Rational, max_bits: u64) -> bool {
    value.numerator().magnitude_bits() <= max_bits
        && value.denominator().magnitude_bits() <= max_bits
}

/// Whether `value` is exactly one.
pub(super) fn is_one(value: &Rational) -> bool {
    value.is_integer() && *value.numerator() == Integer::one()
}

#[cfg(test)]
mod tests {
    use super::super::item::{fixture, Rewards};
    use super::*;
    use filament_exact::Cancel;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-741-AC-18", "FR-203-AC-41")]
    fn stationary_graph_mass_preserves_first_stop_in_ordered_fallback() {
        use super::super::ItemBounds;
        use fsl_foundation::stop_record::StopCause;

        let kit = Kit::new();
        let mut product = kit.product();
        product.decided = vec![
            (ProbStateId(1), MonitorVerdict::Accept),
            (ProbStateId(2), MonitorVerdict::Reject),
        ];
        product.edges = [(1, 9_999_999), (2, 1), (1, 9_999_999), (2, 1)]
            .into_iter()
            .map(|(target, weight)| {
                kit.edge(
                    0,
                    ProductAction::TerminalStutter,
                    target,
                    kit.rational(weight, 20_000_000),
                    kit.rational(0, 1),
                )
            })
            .collect();
        let cancel = Cancel::new();
        let mut limits = ExactProbLimits::default();
        let bounds = ItemBounds::new(&limits, &cancel);
        let owner = bounds.exec();
        // Both terminal values and the initial zero fit. Deny the first
        // mass addition while the previous prefix is still live.
        let terminals = [
            None,
            Some(owner.one().unwrap()),
            Some(owner.zero().unwrap()),
        ];
        let mass = owner.zero().unwrap();
        let cap = owner.storage().live();
        drop(mass);
        drop(terminals);
        assert_eq!(owner.storage().live(), 0);

        limits.document.storage_bytes = cap;
        let tight = ItemBounds::new(&limits, &cancel);
        let item = tight.exec();
        let terminals = [None, Some(item.one().unwrap()), Some(item.zero().unwrap())];
        let mass = item.zero().expect("graph mass starts within cap");
        let Err(Fail::Stopped(expected)) = item.add(&mass, &product.edges[0].probability) else {
            panic!("first mass addition must be denied")
        };
        assert_eq!(expected.cause, StopCause::StorageLimit);
        assert_eq!(expected.bound, Some(cap));
        drop(mass);
        let Err(UnboundedError::Stopped(graph)) =
            Graph::with_terminals(&product, &terminals, &item)
        else {
            panic!("graph construction must reach the mass stop")
        };
        assert_eq!(graph.0, expected);
        drop(terminals);
        let threshold = Bound::AtLeast(kit.bound_value(1, 2));
        let Err(FhError::Stopped(ordered)) =
            decide_bounded_event_observing_sparse_work(&product, &threshold, &limits, &item, None)
        else {
            panic!("ordered fallback lost the graph stop")
        };
        assert_eq!(ordered.0, expected);
        assert_eq!(item.storage().live(), 0);
        let Err(FhError::Stopped(compact)) =
            stationary_accounting(&product.edges, Some(ProbStateId(2)), 1, &item)
        else {
            panic!("compact accounting lost the graph stop")
        };
        assert_eq!(compact.0, expected);
        assert_eq!(item.storage().live(), 0);

        // Interrupt after terminal initialization, immediately before
        // entering the graph, bypassing the earlier command-entry poll.
        let terminals = [None, Some(item.one().unwrap()), Some(item.zero().unwrap())];
        cancel.cancel(filament_exact::CancelCause::Requested);
        let Err(FhError::Stopped(interrupted)) = collapse_zero_time_components(
            &product,
            &terminals,
            FhObjective::Min,
            limits.max_rational_bits,
            limits.max_policy_iterations,
            Dense::new(&limits),
            &item,
        ) else {
            panic!("component collapse lost cancellation")
        };
        assert_eq!(interrupted.0.cause, StopCause::Cancelled);
        drop(terminals);
        assert_eq!(item.storage().live(), 0);
    }

    #[test]
    #[trace("FR-203-AC-13")]
    fn bounded_prefix_matches_ordered_values_and_visit_stops() {
        let kit = Kit::new();
        let product = kit.product();
        let edges = product.edges.iter().collect::<Vec<_>>();
        let values = [kit.rational(0, 1), kit.rational(1, 2), kit.rational(3, 4)];
        for (visits, bits, cancelled) in
            [(4, 64, false), (3, 64, false), (4, 2, false), (4, 64, true)]
        {
            let run = |work| {
                let cancel = Cancel::new();
                let item = fixture::shared_with(cancel.clone(), visits, bits);
                if cancelled {
                    cancel.cancel(filament_exact::CancelCause::Deadline);
                }
                weighted_value(&edges, &values, item, work)
            };
            let reference = run(RowWork::General);
            if visits == 4 && bits == 64 && !cancelled {
                assert_eq!(reference, Ok(kit.rational(2, 3)));
            } else {
                assert!(reference.is_err());
            }
            assert_eq!(run(RowWork::BoundedEvent(None)), reference);
        }
    }

    #[test]
    #[trace("FR-203-AC-13", "FR-741-AC-16")]
    fn nofault_half_term_denies_before_the_reduced_root() {
        let kit = Kit::new();
        let power = |n: u64| {
            let base = kit.rational(9_999_999, 10_000_000);
            kit.item
                .q(base
                    .pow(&Integer::from(n), kit.item.bounds(), kit.item.storage())
                    .expect("reference power"))
                .expect("funded value")
        };
        let values = [power(999), kit.rational(0, 1)];
        let root = power(1000);
        let bits = root.denominator().magnitude_bits();
        assert_eq!(bits, 23_254);
        let edge = |to, weight| {
            kit.edge(
                0,
                ProductAction::TerminalStutter,
                to,
                kit.rational(weight, 20_000_000),
                kit.rational(0, 1),
            )
        };
        let row = [
            edge(0, 9_999_999),
            edge(1, 1),
            edge(0, 9_999_999),
            edge(1, 1),
        ];
        let edges = row.iter().collect::<Vec<_>>();
        let mut reference = None;
        for work in [RowWork::General, RowWork::BoundedEvent(None)] {
            let tight = fixture::shared_with(Cancel::new(), 5, bits);
            let Err(FhError::Stopped(denied)) = weighted_value(&edges, &values, tight, work) else {
                panic!("the first half-term exceeds the reduced root width");
            };
            assert_eq!(denied.0.bound, Some(bits));
            assert_eq!(
                denied.0.needed.as_ref().expect("needed width").amount,
                filament_exact::Needed::Exact(bits + 1)
            );
            if let Some(expected) = reference.as_ref() {
                assert_eq!(&denied.0, expected);
            } else {
                reference = Some(denied.0);
            }
            assert!(
                tight.visit().is_err(),
                "four mass visits plus the first term"
            );
            let fit = fixture::shared_with(Cancel::new(), 8, bits + 1);
            assert_eq!(
                weighted_value(&edges, &values, fit, work).expect("exact fit"),
                root
            );
            assert!(fit.visit().is_err(), "four mass visits plus all four terms");
        }
    }

    /// A shared item and the constants every product edge carries.
    struct Kit {
        item: &'static ItemExec<'static>,
        no_rewards: Rewards,
    }

    impl Kit {
        fn new() -> Self {
            let item = fixture::shared(Cancel::new());
            Self {
                item,
                no_rewards: item.boxed(Vec::new()).expect("an empty reward list"),
            }
        }

        fn rational(&self, numerator: i64, denominator: i64) -> Q {
            self.item
                .small(numerator, denominator)
                .expect("nonzero denominator")
        }

        /// The kernel rational a claim bound carries.
        fn bound_value(&self, numerator: i64, denominator: i64) -> Rational {
            self.item
                .kernel(Rational::from_parts(
                    &Integer::from(numerator),
                    &Integer::from(denominator),
                    self.item.bounds(),
                    self.item.storage(),
                ))
                .expect("nonzero denominator")
        }

        fn edge(
            &self,
            from: usize,
            choice: ProductAction,
            to: usize,
            probability: Q,
            elapsed: Q,
        ) -> ProbEdge {
            ProbEdge {
                from: ProbStateId(from),
                choice,
                action: None,
                draw: None,
                to: ProbStateId(to),
                probability,
                elapsed,
                rewards: self.no_rewards.clone(),
            }
        }

        fn product(&self) -> ProbProduct {
            let key = |model| super::super::ProbKey {
                binding: None,
                activation_binding: None,
                model: vec![model],
                monitor: None,
                accumulator: None,
                pending: None,
                certificate_state: None,
            };
            ProbProduct {
                states: vec![key(0), key(1), key(2)],
                kind: ProductKind::Dtmc,
                edges: vec![
                    self.edge(
                        0,
                        ProductAction::TerminalStutter,
                        1,
                        self.rational(1, 3),
                        self.rational(0, 1),
                    ),
                    self.edge(
                        0,
                        ProductAction::TerminalStutter,
                        2,
                        self.rational(2, 3),
                        self.rational(0, 1),
                    ),
                ],
                initial: vec![(0, None, ProbStateId(0))],
                decided: Vec::new(),
                labels: vec![Vec::new(); 3],
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            }
        }

        fn scheduler_product(&self) -> ProbProduct {
            let key = |model| super::super::ProbKey {
                binding: None,
                activation_binding: None,
                model: vec![model],
                monitor: None,
                accumulator: None,
                pending: None,
                certificate_state: None,
            };
            let target_one = key(1);
            let target_zero = key(2);
            ProbProduct {
                states: vec![key(0), target_one.clone(), target_zero.clone()],
                kind: ProductKind::Mdp,
                edges: vec![
                    self.edge(
                        0,
                        ProductAction::PostState(Box::new(target_one)),
                        1,
                        self.rational(1, 1),
                        self.rational(0, 1),
                    ),
                    self.edge(
                        0,
                        ProductAction::PostState(Box::new(target_zero)),
                        2,
                        self.rational(1, 1),
                        self.rational(0, 1),
                    ),
                ],
                initial: vec![(0, None, ProbStateId(0))],
                decided: Vec::new(),
                labels: vec![Vec::new(); 3],
                fairness_operations: Vec::new(),
                fairness: Vec::new(),
            }
        }
    }

    #[test]
    fn zero_time_mec_collapses_to_the_objectives_best_exit() {
        let kit = Kit::new();
        let key = |model| super::super::ProbKey {
            binding: None,
            activation_binding: None,
            model: vec![model],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
        };
        let zero = key(2);
        let one = key(1);
        let product = ProbProduct {
            states: vec![key(0), one.clone(), zero.clone()],
            kind: ProductKind::Mdp,
            edges: vec![
                kit.edge(
                    0,
                    ProductAction::PostState(Box::new(key(0))),
                    0,
                    kit.rational(1, 1),
                    kit.rational(0, 1),
                ),
                kit.edge(
                    0,
                    ProductAction::PostState(Box::new(one)),
                    1,
                    kit.rational(1, 1),
                    kit.rational(0, 1),
                ),
                kit.edge(
                    0,
                    ProductAction::PostState(Box::new(zero)),
                    2,
                    kit.rational(1, 1),
                    kit.rational(0, 1),
                ),
            ],
            initial: vec![(0, None, ProbStateId(0))],
            decided: vec![
                (ProbStateId(1), MonitorVerdict::Accept),
                (ProbStateId(2), MonitorVerdict::Reject),
            ],
            labels: vec![Vec::new(); 3],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let limits = ExactProbLimits::default();
        let minimum = decide_bounded_event(
            &product,
            &Bound::AtLeast(kit.bound_value(1, 2)),
            &limits,
            kit.item,
        )
        .expect("zero-time MEC min exit is finite");
        let maximum = decide_bounded_event(
            &product,
            &Bound::AtMost(kit.bound_value(1, 2)),
            &limits,
            kit.item,
        )
        .expect("zero-time MEC max exit is finite");
        assert!(matches!(
            minimum,
            FhResult::Exact { values, .. } if values[0] == kit.rational(0, 1)
        ));
        assert!(matches!(
            maximum,
            FhResult::Exact { values, .. } if values[0] == kit.rational(1, 1)
        ));
    }

    #[test]
    fn zero_time_mec_policy_takes_the_canonical_shortest_path_to_its_exit() {
        let kit = Kit::new();
        let key = |model| super::super::ProbKey {
            binding: None,
            activation_binding: None,
            model: vec![model],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
        };
        let product = ProbProduct {
            states: vec![key(0), key(1), key(2), key(3)],
            kind: ProductKind::Mdp,
            edges: vec![
                kit.edge(
                    0,
                    ProductAction::PostState(Box::new(key(1))),
                    1,
                    kit.rational(1, 1),
                    kit.rational(0, 1),
                ),
                kit.edge(
                    1,
                    ProductAction::PostState(Box::new(key(1))),
                    1,
                    kit.rational(1, 1),
                    kit.rational(0, 1),
                ),
                kit.edge(
                    1,
                    ProductAction::PostState(Box::new(key(2))),
                    2,
                    kit.rational(1, 1),
                    kit.rational(0, 1),
                ),
                kit.edge(
                    2,
                    ProductAction::PostState(Box::new(key(3))),
                    3,
                    kit.rational(1, 1),
                    kit.rational(0, 1),
                ),
            ],
            initial: vec![(0, None, ProbStateId(0))],
            decided: Vec::new(),
            labels: vec![Vec::new(); 4],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let mut policy = vec![None; product.states.len()];
        policy[2] = Some(0);
        expand_zero_time_component_policy(&product, &[0, 1, 2], 2, &mut policy, kit.item)
            .expect("every MEC state has a shortest route to the selected exit");
        assert_eq!(policy[0], Some(0));
        assert_eq!(policy[1], Some(1));
        assert_eq!(policy[2], Some(0));
    }

    /// Trace: TC-632
    #[trace("TC-632")]
    #[test]
    fn computes_the_exact_weighted_value() {
        let kit = Kit::new();
        let result = backward_induction(
            &kit.product(),
            &[None, Some(kit.rational(1, 1)), Some(kit.rational(0, 1))],
            FhObjective::Min,
            &kit.rational(1, 3),
            128,
            8,
            64,
            kit.item,
        )
        .expect("valid finite product");

        let FhResult::Exact { values, .. } = result else {
            panic!("small rational result should remain exact");
        };
        assert_eq!(values[0], kit.rational(1, 3));
    }

    /// Trace: TC-632
    #[trace("TC-632")]
    #[test]
    fn records_the_extremal_action_in_canonical_order() {
        let kit = Kit::new();
        let product = kit.scheduler_product();
        let terminal = [None, Some(kit.rational(1, 1)), Some(kit.rational(0, 1))];
        let minimum = backward_induction(
            &product,
            &terminal,
            FhObjective::Min,
            &kit.rational(1, 2),
            128,
            8,
            64,
            kit.item,
        )
        .expect("valid finite product");
        let maximum = backward_induction(
            &product,
            &terminal,
            FhObjective::Max,
            &kit.rational(1, 2),
            128,
            8,
            64,
            kit.item,
        )
        .expect("valid finite product");
        assert!(matches!(minimum, FhResult::Exact { ref policy, .. } if policy[0] == Some(1)));
        assert!(matches!(maximum, FhResult::Exact { ref policy, .. } if policy[0] == Some(0)));
    }

    /// A zero-time cycle that stays reachable but has no end component is solved
    /// by policy iteration; reaching the caller's iteration bound is a typed limit
    /// stop, not a cycle (QSL-2156 FND-006).
    /// Trace: TC-632
    #[trace("TC-632")]
    #[test]
    fn policy_iteration_bound_is_a_limit_stop_not_a_cycle() {
        let kit = Kit::new();
        let mut looping = kit.product();
        looping.kind = ProductKind::Mdp;
        looping.edges[0].to = ProbStateId(0);
        looping.edges[0].probability = kit.rational(1, 2);
        looping.edges[1].to = ProbStateId(1);
        looping.edges[1].probability = kit.rational(1, 2);
        let terminal = [None, Some(kit.rational(1, 1)), Some(kit.rational(0, 1))];
        let result = backward_induction_with_policy_limit(
            &looping,
            &terminal,
            FhObjective::Min,
            &kit.rational(1, 2),
            64,
            4,
            8,
            0,
            Dense::unlimited(),
            kit.item,
            RowWork::General,
        );
        assert_eq!(result.err(), Some(FhError::PolicyIterationLimit));
    }

    /// Trace: TC-632, FR-197-AC-4
    #[trace("TC-632", "FR-197-AC-4")]
    #[test]
    fn precision_budget_contains_an_exact_threshold() {
        let kit = Kit::new();
        let result = backward_induction(
            &kit.product(),
            &[None, Some(kit.rational(1, 1)), Some(kit.rational(0, 1))],
            FhObjective::Min,
            &kit.rational(1, 3),
            0,
            4,
            8,
            kit.item,
        )
        .expect("valid finite product");

        let FhResult::PrecisionBudget { lower, upper } = result else {
            panic!("exact threshold remains inside every outward interval");
        };
        let third = kit.rational(1, 3);
        let lower = lower[0].rational(kit.item).expect("the lower end");
        let upper = upper[0].rational(kit.item).expect("the upper end");
        assert!(kit.item.le(&lower, &third).expect("comparable"));
        assert!(kit.item.le(&third, &upper).expect("comparable"));
    }

    /// A collapsed outward interval still cannot decide equality after the
    /// exact pass exceeded its rational budget.
    #[trace("TC-632", "FR-197-AC-4")]
    #[test]
    fn collapsed_interval_at_threshold_remains_incomplete_after_rational_overflow() {
        let kit = Kit::new();
        let half = kit.rational(1, 2);
        let result = backward_induction(
            &kit.product(),
            &[None, Some(half.clone()), Some(half.clone())],
            FhObjective::Min,
            &half,
            1,
            1,
            1,
            kit.item,
        )
        .expect("valid finite product");
        assert!(matches!(
            result,
            FhResult::PrecisionBudget { ref lower, ref upper }
                if lower[0].rational(kit.item).is_ok_and(|value| value == half)
                    && upper[0].rational(kit.item).is_ok_and(|value| value == half)
        ));
    }

    /// Trace: TC-638, FR-203-AC-2
    #[trace("TC-638", "FR-203-AC-2")]
    #[test]
    fn exact_limits_publish_the_fr203_defaults() {
        let limits = super::super::ExactProbLimits::default();
        assert_eq!(limits.max_iterations, 1_000_000);
        assert_eq!(limits.precision_bits, 64);
        assert_eq!(limits.max_precision_bits, 4_096);
        assert_eq!(limits.max_rational_bits, 65_536);
        assert_eq!(limits.max_policy_iterations, 10_000);
        assert_eq!(limits.max_witness_paths, 1_024);
    }

    /// A product with a zero-delay cycle outside every end component, beside
    /// an end component whose exit leads back to it. States: 0 `s`, 1 and 2 the
    /// end component {a, b}, 3 accepts, 4 rejects. `s` has two actions:
    /// `P` stays with 1/2, enters the component with 1/4, rejects with 1/4;
    /// `Q` stays with 1/4, accepts with 1/2, rejects with 1/4. `a` and `b`
    /// swap at zero delay; `a` exits by `E` (stay 1/2, `s` 1/4, accept 1/4) and
    /// `b` exits by `F` (stay 1/2, reject 1/2).
    fn leaky_cycle_beside_an_end_component(kit: &Kit) -> ProbProduct {
        let key = |model| super::super::ProbKey {
            binding: None,
            activation_binding: None,
            model: vec![model],
            monitor: None,
            accumulator: None,
            pending: None,
            certificate_state: None,
        };
        let mut edges = Vec::new();
        let mut action = |from: usize, name: u8, targets: &[(usize, i64, i64)]| {
            for (to, numerator, denominator) in targets {
                edges.push(kit.edge(
                    from,
                    ProductAction::PostState(Box::new(key(100 + name))),
                    *to,
                    kit.rational(*numerator, *denominator),
                    kit.rational(0, 1),
                ));
            }
        };
        action(0, 0, &[(0, 1, 2), (1, 1, 4), (4, 1, 4)]);
        action(0, 1, &[(0, 1, 4), (3, 1, 2), (4, 1, 4)]);
        action(1, 2, &[(2, 1, 1)]);
        action(1, 3, &[(1, 1, 2), (0, 1, 4), (3, 1, 4)]);
        action(2, 4, &[(1, 1, 1)]);
        action(2, 5, &[(2, 1, 2), (4, 1, 2)]);
        ProbProduct {
            states: (0..5_u8).map(key).collect(),
            kind: ProductKind::Mdp,
            edges,
            initial: vec![(0, None, ProbStateId(0))],
            decided: Vec::new(),
            labels: vec![Vec::new(); 5],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        }
    }

    fn settle_leaky_cycle_beside_an_end_component(
        kit: &Kit,
        objective: FhObjective,
    ) -> (Vec<Q>, Vec<Option<usize>>) {
        let terminal = [
            None,
            None,
            None,
            Some(kit.rational(1, 1)),
            Some(kit.rational(0, 1)),
        ];
        let result = backward_induction_with_policy_limit(
            &leaky_cycle_beside_an_end_component(kit),
            &terminal,
            objective,
            &kit.rational(1, 2),
            64,
            4,
            8,
            10_000,
            Dense::unlimited(),
            kit.item,
            RowWork::General,
        );
        match result {
            Ok(FhResult::Exact { values, policy }) => (values, policy),
            other => panic!("expected an exact result, got {other:?}"),
        }
    }

    /// FR-204-AC-16: a zero-delay cycle outside every end component is decided
    /// beside an end component. With `v` the value of `s` and `c` that of the
    /// component, `E` gives `c = (v/4 + 1/4) / (1/2) = v/2 + 1/2` and `F` gives
    /// 0. Maximum: `Q` gives `v = v/4 + 1/2`, so `v = 2/3`, `c = 5/6` through
    /// `E`; `P` is worse, `v/2 + c/4 = 13/24`. Minimum: `F` gives `c = 0`, then
    /// `P` gives `v = v/2`, so `v = 0`.
    #[trace("TC-2175", "FR-204-AC-16")]
    #[test]
    fn zero_delay_cycle_outside_an_end_component_is_decided_with_it() {
        let kit = Kit::new();
        let (values, policy) = settle_leaky_cycle_beside_an_end_component(&kit, FhObjective::Max);
        assert_eq!(
            values,
            [
                kit.rational(2, 3),
                kit.rational(5, 6),
                kit.rational(5, 6),
                kit.rational(1, 1),
                kit.rational(0, 1)
            ]
        );
        assert_eq!(policy, [Some(1), Some(1), Some(0), None, None]);
        let (values, policy) = settle_leaky_cycle_beside_an_end_component(&kit, FhObjective::Min);
        assert_eq!(
            values,
            [
                kit.rational(0, 1),
                kit.rational(0, 1),
                kit.rational(0, 1),
                kit.rational(1, 1),
                kit.rational(0, 1)
            ]
        );
        assert_eq!(policy, [Some(0), Some(0), Some(1), None, None]);
    }
}

#[cfg(test)]
mod zero_time_tests;

impl From<Fail> for FhError {
    fn from(fail: Fail) -> Self {
        match fail {
            Fail::Stopped(record) => Self::Stopped(record.into()),
            Fail::Kernel(_) => Self::InvalidState,
        }
    }
}

impl From<Box<fsl_foundation::stop_record::StopRecord>> for FhError {
    fn from(record: Box<fsl_foundation::stop_record::StopRecord>) -> Self {
        Self::Stopped(record.into())
    }
}

impl From<RowsError> for FhError {
    fn from(error: RowsError) -> Self {
        match error {
            RowsError::Malformed => Self::InvalidProbability,
            RowsError::Failed(fail) => fail.into(),
        }
    }
}
