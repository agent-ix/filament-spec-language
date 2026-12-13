// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-197: exact backward induction for the bounded acyclic product.

use std::collections::{BTreeSet, VecDeque};

use filament_exact::{Identifier, Integer, Rational, Value};
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::Zero as _;

use super::rows::Evaluation;
use super::unbounded::{
    maximal_end_components_from, policy_iteration, Choice, Dense, Graph, PolicyBudget,
    UnboundedError, UnboundedObjective,
};
use super::{
    ExactProbLimits, MonitorVerdict, ProbEdge, ProbProduct, ProbStateId, ProductAction, ProductKind,
};
use filament_exact::{Cancel, CancelCause};
use fsl_eval::probabilistic::MonitorState;
use filament_checked::model::probabilistic::Bound;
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
    pub mantissa: BigInt,
    /// The power-of-two denominator.
    pub exponent: u32,
}

impl Dyadic {
    /// The exact rational denoted by this dyadic endpoint.
    pub fn rational(&self) -> Rational {
        Rational::from_integer(Integer::from_big(self.mantissa.clone()))
            .divided_by_power_of_two(u64::from(self.exponent))
    }
}

/// A finite-horizon value vector and its memoryless deterministic policy.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FhResult {
    /// Exact rational values, one per product state.
    Exact {
        /// Values in product discovery order.
        values: Vec<Rational>,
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
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum FhError {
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
    /// The run was cancelled during a dense solve.
    #[error("the exact solve was cancelled")]
    Cancelled(CancelCause),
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
    cancel: &Cancel,
) -> Result<FhResult, FhError> {
    let mut terminal = vec![None; product.states.len()];
    for (state, verdict) in &product.decided {
        let value = match verdict {
            MonitorVerdict::Accept => rational_one(),
            MonitorVerdict::Reject => rational_zero(),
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
        Dense::new(limits, cancel),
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
    terminal: &[Option<Rational>],
    bound: &Bound,
    limits: &ExactProbLimits,
    cancel: &Cancel,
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
        Dense::new(limits, cancel),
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
#[implements("FR-197-AC-1", "FR-197-AC-2", "FR-197-AC-3", "FR-197-AC-4")]
pub fn backward_induction(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: FhObjective,
    threshold: &Rational,
    max_rational_bits: u64,
    precision_bits: u32,
    max_precision_bits: u32,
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
        Dense::unlimited(&Cancel::new()),
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "backward induction carries independent rational, precision, and policy iteration bounds"
)]
#[implements("FR-197-AC-4", "FR-203-AC-23")]
fn backward_induction_with_policy_limit(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: FhObjective,
    threshold: &Rational,
    max_rational_bits: u64,
    precision_bits: u32,
    max_precision_bits: u32,
    max_policy_iterations: u64,
    dense: Dense<'_>,
) -> Result<FhResult, FhError> {
    if terminal.len() != product.states.len()
        || precision_bits == 0
        || max_precision_bits < precision_bits
    {
        return Err(FhError::InvalidPrecision);
    }
    let evaluation = Evaluation::of(product).map_err(|_| FhError::InvalidProbability)?;
    let terminal = evaluation.extend(terminal).ok_or(FhError::InvalidState)?;
    if let Some(result) = collapse_zero_time_components(
        &evaluation.product,
        &terminal,
        objective,
        max_rational_bits,
        max_policy_iterations,
        dense,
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
type ComponentPolicy = (Vec<Rational>, Vec<Option<usize>>);

fn collapse_zero_time_components(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: FhObjective,
    max_rational_bits: u64,
    max_policy_iterations: u64,
    dense: Dense<'_>,
) -> Result<Option<ComponentPolicy>, FhError> {
    let graph = Graph::with_terminals(product, terminal).map_err(|error| match error {
        UnboundedError::InvalidState => FhError::InvalidState,
        UnboundedError::MissingAction => FhError::MissingAction,
        _ => FhError::InvalidProbability,
    })?;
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
    let mut found: Vec<Vec<usize>> = maximal_end_components_from(&zero_graph, all_states.clone())
        .map_err(|_| FhError::InvalidState)?;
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
        found.extend(
            maximal_end_components_from(&graph, all_states).map_err(|_| FhError::InvalidState)?,
        );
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
        let graph = Graph::with_terminals(product, terminal).map_err(|error| match error {
            UnboundedError::InvalidState => FhError::InvalidState,
            UnboundedError::MissingAction => FhError::MissingAction,
            _ => FhError::InvalidProbability,
        })?;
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
                shared: None,
            },
        )
        .map_err(policy_failure)?;
        return Ok(Some((values, policy)));
    }
    let mut solver = ZeroTimeSolver {
        product,
        terminal,
        objective,
        max_rational_bits,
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
        UnboundedError::Cancelled(cause) => FhError::Cancelled(cause),
        // Accounting belongs to the fraction-bias entry, not this legacy
        // unbounded reachability policy evaluator; neither stop can arise here.
        UnboundedError::WorkLimit | UnboundedError::Accounting(_) => FhError::InvalidState,
        UnboundedError::Singular
        | UnboundedError::MissingReward
        | UnboundedError::ZeroWeightComponent => FhError::Cycle,
    }
}

/// FR-196's activated reset process and the terminal value of each of its
/// states.
pub type ResetProcess = (ProbProduct, Vec<Option<Rational>>);

/// Build FR-196's reset process from a timed prefix graph. A state with no
/// positive-probability path to activation resets directly to the initial
/// state; every waiting end-component state receives the additional Reset
/// action. Activating states remain terminal copies, whose values are supplied
/// by the independently solved post-activation products.
#[implements("FR-196-AC-16", "FR-204-AC-39")]
pub fn build_reset_process(
    prefix: &ProbProduct,
    active: &[(ProbStateId, Rational)],
) -> Result<Option<ResetProcess>, FhError> {
    let count = prefix.states.len();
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
        if edge.probability > rational_zero() {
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
                probability: rational_one(),
                elapsed: rational_zero(),
                rewards: Vec::new(),
            });
    }
    product.edges = by_state.into_iter().flatten().collect();
    let waiting = (0..count)
        .filter(|state| !active_ids.contains(state))
        .collect::<BTreeSet<_>>();
    let graph = Graph::new(&product).map_err(policy_failure)?;
    let components =
        super::unbounded::maximal_end_components_from(&graph, waiting).map_err(policy_failure)?;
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
                    probability: rational_one(),
                    elapsed: rational_zero(),
                    rewards: Vec::new(),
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
    terminal: &[Option<Rational>],
    objective: UnboundedObjective,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<(Vec<Rational>, Vec<Option<usize>>), UnboundedError> {
    if terminal.len() != product.states.len() {
        return Err(UnboundedError::InvalidState);
    }
    let mut scale = BigInt::from(1_u8);
    for value in terminal.iter().flatten() {
        if value < &rational_zero() || value > &rational_one() {
            return Err(UnboundedError::InvalidState);
        }
        scale = scale.lcm(value.denominator().as_big());
        if scale.bits() > limits.max_rational_bits {
            return Err(UnboundedError::MaxRationalBits);
        }
    }
    let reward_name =
        Identifier::new("qsl3680_reset_payoff").map_err(|_| UnboundedError::MissingReward)?;
    let target = terminal.iter().map(Option::is_some).collect::<Vec<_>>();
    let mut reward_product = product.clone();
    for edge in &mut reward_product.edges {
        let payoff = terminal
            .get(edge.to.index())
            .and_then(Option::as_ref)
            .map(|value| {
                let scaled = value.numerator().as_big() * (&scale / value.denominator().as_big());
                if objective == UnboundedObjective::Max {
                    &scale - scaled
                } else {
                    scaled
                }
            })
            .unwrap_or_else(|| BigInt::from(0_u8));
        edge.rewards.retain(|(name, _)| name != &reward_name);
        edge.rewards.push((
            reward_name.clone(),
            Value::Integer(Integer::from_big(payoff)),
        ));
    }
    let solved = super::decide_expected_reward(
        &reward_product,
        &target,
        reward_name.as_str(),
        UnboundedObjective::Min,
        limits,
        cancel,
    )?;
    let denominator = Integer::from_big(scale);
    let values = solved
        .values
        .iter()
        .enumerate()
        .map(|(index, result)| {
            if let Some(Some(post)) = terminal.get(index) {
                return Ok(post.clone());
            }
            let super::ExtRational::Finite(reward) = result else {
                return Err(UnboundedError::InvalidState);
            };
            let scaled = reward
                .div(&Rational::from_integer(denominator.clone()))
                .ok_or(UnboundedError::InvalidState)?;
            Ok(match objective {
                UnboundedObjective::Min => scaled,
                UnboundedObjective::Max => rational_one().sub(&scaled),
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok((values, solved.policy))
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
fn solve_collapsed(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: FhObjective,
    max_rational_bits: u64,
    max_policy_iterations: u64,
    dense: Dense<'_>,
    components: &[Vec<usize>],
) -> Result<ComponentPolicy, FhError> {
    let count = product.states.len();
    let graph = Graph::with_terminals(product, terminal).map_err(policy_failure)?;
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
            *fixed.get_mut(state).ok_or(FhError::InvalidState)? = Some(rational_zero());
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
            shared: None,
        },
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
        expand_zero_time_component_policy(product, members, exit_state, &mut policy)?;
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

struct ZeroTimeSolver<'p> {
    product: &'p ProbProduct,
    terminal: &'p [Option<Rational>],
    objective: FhObjective,
    max_rational_bits: u64,
    component_of: Vec<Option<usize>>,
    components: Vec<Vec<usize>>,
    values: Vec<Option<Rational>>,
    policy: Vec<Option<usize>>,
    visiting: Vec<bool>,
    solved_components: Vec<bool>,
}

impl<'p> ZeroTimeSolver<'p> {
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
    fn value(&mut self, state: usize) -> Result<Rational, FhError> {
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
                        mass: rational_zero(),
                        value: rational_zero(),
                        next: 0,
                    }));
                }
                let (choice, value) = self
                    .extreme(std::mem::take(candidates))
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
                    *value = value.add(&edge.probability.mul(&successor));
                }
                if let Some(edge) = edges.get(*next) {
                    *mass = mass.add(&edge.probability);
                    *next += 1;
                    return Ok(Resumed::Call(ZeroTimeCall::Value {
                        state: edge.to.index(),
                        started: false,
                    }));
                }
                if *mass != rational_one() {
                    return Err(FhError::InvalidProbability);
                }
                Ok(Resumed::Return(Returned::Value(std::mem::replace(
                    value,
                    rational_zero(),
                ))))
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
                    let denominator = rational_one().sub(&internal_mass);
                    if !denominator.is_zero() {
                        let value = exit_value
                            .div(&denominator)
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
                            outside: rational_zero(),
                            internal: rational_zero(),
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
                    *outside = outside.add(&edge.probability.mul(&successor));
                }
                while let Some(&(edge, member)) = edges.get(*next) {
                    *next += 1;
                    if edge.probability.is_zero() {
                        continue;
                    }
                    if member {
                        *internal = internal.add(&edge.probability);
                    } else {
                        return Ok(Resumed::Call(ZeroTimeCall::Value {
                            state: edge.to.index(),
                            started: false,
                        }));
                    }
                }
                Ok(Resumed::Return(Returned::Exit(
                    std::mem::replace(outside, rational_zero()),
                    std::mem::replace(internal, rational_zero()),
                )))
            }
        }
    }

    /// The choices of `state`, grouped by action.
    fn groups(&self, state: usize) -> Result<Vec<Vec<&'p ProbEdge>>, FhError> {
        action_groups(self.product, ProbStateId(state))
    }

    /// Store `value` as the value of the ordinary state `state`.
    fn ordinary_decided(&mut self, state: usize, value: Rational) -> Result<Resumed<'p>, FhError> {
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
        exits: Vec<(usize, usize, Rational)>,
    ) -> Result<(), FhError> {
        let best = match self.objective {
            FhObjective::Min => exits.iter().min_by(|left, right| left.2.cmp(&right.2)),
            FhObjective::Max => exits.iter().max_by(|left, right| left.2.cmp(&right.2)),
        }
        .cloned();
        let value = best
            .as_ref()
            .map(|exit| exit.2.clone())
            .unwrap_or_else(rational_zero);
        for state in members {
            if let Some(slot) = self.values.get_mut(*state) {
                *slot = Some(value.clone());
            }
            if let Some(slot) = self.visiting.get_mut(*state) {
                *slot = false;
            }
        }
        if let Some((exit_state, exit_choice, _)) = best {
            if let Some(slot) = self.policy.get_mut(exit_state) {
                *slot = Some(exit_choice);
            }
            expand_zero_time_component_policy(self.product, members, exit_state, &mut self.policy)?;
        }
        if let Some(slot) = self.solved_components.get_mut(component) {
            *slot = true;
        }
        Ok(())
    }

    fn extreme(&self, candidates: Vec<(usize, Rational)>) -> Option<(usize, Rational)> {
        match self.objective {
            FhObjective::Min => candidates
                .into_iter()
                .min_by(|left, right| left.1.cmp(&right.1)),
            FhObjective::Max => candidates
                .into_iter()
                .max_by(|left, right| left.1.cmp(&right.1)),
        }
    }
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
        candidates: Vec<(usize, Rational)>,
        next: usize,
    },
    /// One choice's expectation: its edges, the mass and value summed so
    /// far, and the next edge.
    Expectation {
        edges: Vec<&'p ProbEdge>,
        mass: Rational,
        value: Rational,
        next: usize,
    },
    /// A zero-time end component: its members (and as a set) once opened,
    /// the exits found so far, the next member to read, and the choices of
    /// the member being read with the next one to try.
    Component {
        component: usize,
        members: Option<(Vec<usize>, BTreeSet<usize>)>,
        exits: Vec<(usize, usize, Rational)>,
        member: usize,
        groups: Vec<Vec<&'p ProbEdge>>,
        choice: usize,
    },
    /// One exit's expectation: its edges with whether each stays in the
    /// component, the value leaving it and the mass staying so far, and the
    /// next edge.
    Exit {
        edges: Vec<(&'p ProbEdge, bool)>,
        outside: Rational,
        internal: Rational,
        next: usize,
    },
}

/// What a finished [`ZeroTimeCall`] hands to the call that made it.
enum Returned {
    /// A state's or a choice's value.
    Value(Rational),
    /// A component is solved; its members' values are stored.
    Done,
    /// An exit's value leaving the component and its mass staying in it.
    Exit(Rational, Rational),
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
            let groups = action_groups(product, ProbStateId(*state))?;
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
        let groups = action_groups(product, ProbStateId(*state))?;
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

/// An exact bounded-measure pass stopped under its actual caller scope.
#[derive(Debug)]
pub enum QualifiedFhError {
    Graph(FhError),
    Accounting(Box<filament_exact::Incomplete>),
    Storage { bound: u64, actual: u64 },
    RationalBits { bound: u64, actual: u64 },
}
struct Arithmetic<'a> {
    meter: Option<&'a mut filament_exact::Meter>,
    storage: Option<(&'a mut u64, u64)>,
    failure: Option<QualifiedFhError>,
}
impl Arithmetic<'_> {
    fn plain() -> Self {
        Self {
            meter: None,
            storage: None,
            failure: None,
        }
    }
    fn failed(&mut self, error: QualifiedFhError) -> FhError {
        self.failure = Some(error);
        FhError::InvalidState
    }
    fn visit(&mut self) -> Result<(), FhError> {
        if let Some(meter) = self.meter.as_mut() {
            if let Err(error) = meter.charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                    .work(Integer::one()),
            ) {
                return Err(self.failed(QualifiedFhError::Accounting(Box::new(error))));
            }
        }
        Ok(())
    }
    fn reserve(&mut self, bytes: usize) -> Result<(), FhError> {
        if let Some((used, bound)) = self.storage.as_mut() {
            let actual = (**used)
                .checked_add(u64::try_from(bytes).map_err(|_| FhError::InvalidState)?)
                .ok_or(FhError::InvalidState)?;
            if actual > *bound {
                let bound = *bound;
                return Err(self.failed(QualifiedFhError::Storage { bound, actual }));
            }
            **used = actual;
        }
        Ok(())
    }
    fn storage_used(&self) -> Option<u64> {
        self.storage.as_ref().map(|(used, _)| **used)
    }
    fn release_to(&mut self, checkpoint: Option<u64>) {
        if let (Some((used, _)), Some(checkpoint)) = (self.storage.as_mut(), checkpoint) {
            **used = checkpoint;
        }
    }
    fn retain(&mut self, value: &Rational) -> Result<(), FhError> {
        self.reserve(
            usize::try_from(
                value
                    .numerator()
                    .magnitude_bits()
                    .saturating_add(value.denominator().magnitude_bits())
                    .div_ceil(8),
            )
            .map_err(|_| FhError::InvalidState)?,
        )
    }
    fn arithmetic(
        &mut self,
        operation: filament_exact::RationalArithmetic<'_>,
    ) -> Result<Rational, FhError> {
        // Operands and the result coexist during this operation. Their scratch
        // storage is released on return; only exact_pass retains stored values.
        let checkpoint = self.storage_used();
        match &operation {
            filament_exact::RationalArithmetic::Add(a, b)
            | filament_exact::RationalArithmetic::Multiply(a, b)
            | filament_exact::RationalArithmetic::Subtract(a, b)
            | filament_exact::RationalArithmetic::Divide(a, b) => {
                self.retain(a)?;
                self.retain(b)?;
            }
            filament_exact::RationalArithmetic::Negate(a) => self.retain(a)?,
        }
        let value = if let Some(meter) = self.meter.as_mut() {
            match filament_exact::evaluate_rational_arithmetic(operation, None, meter) {
                filament_exact::Outcome::Completed(value) => value,
                filament_exact::Outcome::Incomplete(error) => {
                    return Err(self.failed(QualifiedFhError::Accounting(Box::new(error))));
                }
                filament_exact::Outcome::Undefined(_) | filament_exact::Outcome::Refused(_) => {
                    return Err(FhError::InvalidProbability);
                }
            }
        } else {
            match operation {
                filament_exact::RationalArithmetic::Add(a, b) => a.add(b),
                filament_exact::RationalArithmetic::Multiply(a, b) => a.mul(b),
                filament_exact::RationalArithmetic::Subtract(a, b) => a.sub(b),
                filament_exact::RationalArithmetic::Negate(a) => a.neg(),
                filament_exact::RationalArithmetic::Divide(a, b) => {
                    a.div(b).ok_or(FhError::InvalidProbability)?
                }
            }
        };
        self.retain(&value)?;
        self.release_to(checkpoint);
        Ok(value)
    }
    fn prefer(
        &mut self,
        objective: FhObjective,
        value: &Rational,
        current: &Rational,
    ) -> Result<bool, FhError> {
        if let Some(meter) = self.meter.as_mut() {
            let operator = match objective {
                FhObjective::Min => filament_exact::OrderingOperator::Less,
                FhObjective::Max => filament_exact::OrderingOperator::Greater,
            };
            match filament_exact::order_numbers(
                operator,
                filament_exact::OrderedOperands::Rationals(value, current),
                meter,
            ) {
                filament_exact::Outcome::Completed(value) => Ok(value),
                filament_exact::Outcome::Incomplete(error) => {
                    Err(self.failed(QualifiedFhError::Accounting(Box::new(error))))
                }
                filament_exact::Outcome::Undefined(_) | filament_exact::Outcome::Refused(_) => {
                    Err(FhError::InvalidProbability)
                }
            }
        } else {
            Ok(match objective {
                FhObjective::Min => value < current,
                FhObjective::Max => value > current,
            })
        }
    }
}

/// Run the shared exact pass for an untimed acyclic measure product, retaining
/// the caller's cumulative numeric and working-storage scope through every sum.
#[implements("FR-197-AC-4")]
pub fn decide_measure_exact(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: FhObjective,
    max_rational_bits: u64,
    meter: &mut filament_exact::Meter,
    storage: &mut u64,
    storage_bound: u64,
) -> Result<FhResult, QualifiedFhError> {
    if terminal.len() != product.states.len() {
        return Err(QualifiedFhError::Graph(FhError::InvalidState));
    }
    let mut operations = Arithmetic {
        meter: Some(meter),
        storage: Some((storage, storage_bound)),
        failure: None,
    };
    let result = (|| {
        let order = topological_order(product, &mut operations)?;
        exact_pass(
            product,
            terminal,
            objective,
            &order,
            max_rational_bits,
            &mut operations,
        )
    })();
    match result {
        Ok(Some(exact)) => Ok(FhResult::Exact {
            values: exact.values,
            policy: exact.policy,
        }),
        Ok(None) => Err(operations
            .failure
            .unwrap_or(QualifiedFhError::Graph(FhError::InvalidState))),
        Err(error) => Err(operations.failure.unwrap_or(QualifiedFhError::Graph(error))),
    }
}

#[implements("FR-197-AC-4", "FR-203-AC-23")]
fn induction(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: FhObjective,
    threshold: &Rational,
    max_rational_bits: u64,
    (precision_bits, max_precision_bits): (u32, u32),
) -> Result<FhResult, FhError> {
    let mut operations = Arithmetic::plain();
    let order = topological_order(product, &mut operations)?;
    let exact = exact_pass(
        product,
        terminal,
        objective,
        &order,
        max_rational_bits,
        &mut operations,
    )?;
    if let Some(exact) = exact {
        return Ok(FhResult::Exact {
            values: exact.values,
            policy: exact.policy,
        });
    }

    let mut bits = precision_bits;
    loop {
        let intervals = interval_pass(product, terminal, objective, &order, bits)?;
        let mut ambiguous = false;
        for (_, _, initial) in &product.initial {
            let index = initial.index();
            let lower = intervals.lower.get(index).ok_or(FhError::InvalidState)?;
            let upper = intervals.upper.get(index).ok_or(FhError::InvalidState)?;
            let lower_value = lower.rational();
            let upper_value = upper.rational();
            if lower_value <= *threshold && *threshold <= upper_value {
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
    values: Vec<Rational>,
    policy: Vec<Option<usize>>,
}

struct IntervalValues {
    lower: Vec<Dyadic>,
    upper: Vec<Dyadic>,
    policy: Vec<Option<usize>>,
}

fn exact_pass(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: FhObjective,
    order: &[ProbStateId],
    max_rational_bits: u64,
    operations: &mut Arithmetic<'_>,
) -> Result<Option<ExactValues>, FhError> {
    operations.reserve(
        product
            .states
            .len()
            .saturating_mul(std::mem::size_of::<Rational>() + std::mem::size_of::<Option<usize>>()),
    )?;
    let zero = rational_zero();
    let mut values = vec![zero; product.states.len()];
    let mut policy = vec![None; product.states.len()];
    for state in order.iter().rev().copied() {
        operations.visit()?;
        let index = state.index();
        if let Some(value) = &terminal[index] {
            if !rational_fits(value, max_rational_bits) {
                operations.failure = Some(QualifiedFhError::RationalBits {
                    bound: max_rational_bits,
                    actual: value
                        .numerator()
                        .magnitude_bits()
                        .max(value.denominator().magnitude_bits()),
                });
                return Ok(None);
            }
            operations.retain(value)?;
            values[index] = value.clone();
            continue;
        }
        let choices = action_groups(product, state)?;
        if choices.is_empty() {
            return Err(FhError::MissingAction);
        }
        let mut selected: Option<(usize, Rational)> = None;
        for (choice_index, edges) in choices.iter().enumerate() {
            let checkpoint = operations.storage_used();
            if let Some((_, current)) = &selected {
                operations.retain(current)?;
            }
            let value = weighted_value(edges, &values, operations)?;
            // Both candidate values remain live through selection.
            operations.retain(&value)?;
            let replace = match selected.as_ref() {
                None => true,
                Some((_, current)) => operations.prefer(objective, &value, current)?,
            };
            if replace {
                selected = Some((choice_index, value));
            }
            operations.release_to(checkpoint);
        }
        let (choice_index, value) = selected.ok_or(FhError::MissingAction)?;
        if !rational_fits(&value, max_rational_bits) {
            operations.failure = Some(QualifiedFhError::RationalBits {
                bound: max_rational_bits,
                actual: value
                    .numerator()
                    .magnitude_bits()
                    .max(value.denominator().magnitude_bits()),
            });
            return Ok(None);
        }
        operations.retain(&value)?;
        values[index] = value;
        policy[index] = Some(choice_index);
    }
    Ok(Some(ExactValues { values, policy }))
}

fn interval_pass(
    product: &ProbProduct,
    terminal: &[Option<Rational>],
    objective: FhObjective,
    order: &[ProbStateId],
    bits: u32,
) -> Result<IntervalValues, FhError> {
    let zero = Dyadic {
        mantissa: BigInt::zero(),
        exponent: bits,
    };
    let mut lower = vec![zero.clone(); product.states.len()];
    let mut upper = vec![zero; product.states.len()];
    let mut policy = vec![None; product.states.len()];
    for state in order.iter().rev().copied() {
        let index = state.index();
        if let Some(value) = &terminal[index] {
            lower[index] = round(value, bits, false)?;
            upper[index] = round(value, bits, true)?;
            continue;
        }
        let choices = action_groups(product, state)?;
        if choices.is_empty() {
            return Err(FhError::MissingAction);
        }
        let mut action_values = Vec::with_capacity(choices.len());
        for edges in &choices {
            let (choice_lower, choice_upper) = weighted_interval(edges, &lower, &upper, bits)?;
            action_values.push((choice_lower, choice_upper));
        }
        let (first_lower, first_upper) = action_values.first().ok_or(FhError::MissingAction)?;
        let (mut value_lower, mut value_upper) = (first_lower.clone(), first_upper.clone());
        for (candidate_lower, candidate_upper) in action_values.iter().skip(1) {
            match objective {
                FhObjective::Min => {
                    if candidate_lower.rational() < value_lower.rational() {
                        value_lower = candidate_lower.clone();
                    }
                    if candidate_upper.rational() < value_upper.rational() {
                        value_upper = candidate_upper.clone();
                    }
                }
                FhObjective::Max => {
                    if candidate_lower.rational() > value_lower.rational() {
                        value_lower = candidate_lower.clone();
                    }
                    if candidate_upper.rational() > value_upper.rational() {
                        value_upper = candidate_upper.clone();
                    }
                }
            }
        }
        policy[index] =
            action_values.iter().enumerate().find_map(
                |(candidate, (candidate_lower, candidate_upper))| {
                    let proven_optimal = action_values.iter().enumerate().all(
                        |(other, (other_lower, other_upper))| {
                            if candidate == other {
                                return true;
                            }
                            match objective {
                                FhObjective::Min => {
                                    candidate_upper.rational() <= other_lower.rational()
                                }
                                FhObjective::Max => {
                                    candidate_lower.rational() >= other_upper.rational()
                                }
                            }
                        },
                    );
                    proven_optimal.then_some(candidate)
                },
            );
        lower[index] = value_lower;
        upper[index] = value_upper;
    }
    Ok(IntervalValues {
        lower,
        upper,
        policy,
    })
}

fn topological_order(
    product: &ProbProduct,
    operations: &mut Arithmetic<'_>,
) -> Result<Vec<ProbStateId>, FhError> {
    let checkpoint = operations.storage_used();
    operations.reserve(
        product
            .states
            .len()
            .saturating_mul(std::mem::size_of::<usize>() + 2 * std::mem::size_of::<ProbStateId>()),
    )?;
    let state_count = product.states.len();
    let mut indegree = vec![0_usize; state_count];
    for edge in &product.edges {
        operations.visit()?;
        if edge.from.index() >= state_count || edge.to.index() >= state_count {
            return Err(FhError::InvalidState);
        }
        indegree[edge.to.index()] = indegree[edge.to.index()]
            .checked_add(1)
            .ok_or(FhError::InvalidState)?;
    }
    let mut ready = VecDeque::new();
    for (index, degree) in indegree.iter().enumerate() {
        operations.visit()?;
        if *degree == 0 {
            ready.push_back(ProbStateId(index));
        }
    }
    let mut order = Vec::with_capacity(state_count);
    while let Some(state) = ready.pop_front() {
        operations.visit()?;
        order.push(state);
        for edge in product.outgoing(state) {
            operations.visit()?;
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
    operations.release_to(checkpoint);
    operations.reserve(
        order
            .capacity()
            .saturating_mul(std::mem::size_of::<ProbStateId>()),
    )?;
    Ok(order)
}

fn action_groups(
    product: &ProbProduct,
    state: ProbStateId,
) -> Result<Vec<Vec<&ProbEdge>>, FhError> {
    let edges = product.outgoing(state);
    if edges.iter().any(|edge| edge.from != state) {
        return Err(FhError::InvalidState);
    }
    if product.kind == ProductKind::Dtmc {
        return if edges.is_empty() {
            Ok(Vec::new())
        } else {
            Ok(vec![edges.iter().collect()])
        };
    }
    let mut groups: Vec<(ProductAction, Vec<&ProbEdge>)> = Vec::new();
    for edge in edges {
        if edge.probability < rational_zero() {
            return Err(FhError::InvalidProbability);
        }
        match groups
            .iter_mut()
            .find(|(action, _)| action_equal(action, &edge.choice))
        {
            Some((_, group)) => group.push(edge),
            None => groups.push((edge.choice.clone(), vec![edge])),
        }
    }
    for (_, group) in &groups {
        validate_probability_mass(group, &mut Arithmetic::plain())?;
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

fn weighted_value(
    edges: &[&ProbEdge],
    values: &[Rational],
    operations: &mut Arithmetic<'_>,
) -> Result<Rational, FhError> {
    validate_probability_mass(edges, operations)?;
    let mut sum = rational_zero();
    for edge in edges {
        operations.visit()?;
        let value = values.get(edge.to.index()).ok_or(FhError::InvalidState)?;
        let term = operations.arithmetic(filament_exact::RationalArithmetic::Multiply(
            &edge.probability,
            value,
        ))?;
        sum = operations.arithmetic(filament_exact::RationalArithmetic::Add(&sum, &term))?;
    }
    Ok(sum)
}

fn weighted_interval(
    edges: &[&ProbEdge],
    lower: &[Dyadic],
    upper: &[Dyadic],
    bits: u32,
) -> Result<(Dyadic, Dyadic), FhError> {
    validate_probability_mass(edges, &mut Arithmetic::plain())?;
    let scale = Rational::from_integer(Integer::one().shifted_left(u64::from(bits)));
    let (lower_sum, upper_sum) = edges.iter().try_fold(
        (rational_zero(), rational_zero()),
        |(lower_sum, upper_sum), edge| {
            let edge_lower = lower.get(edge.to.index()).ok_or(FhError::InvalidState)?;
            let edge_upper = upper.get(edge.to.index()).ok_or(FhError::InvalidState)?;
            Ok::<_, FhError>((
                lower_sum.add(&edge.probability.mul(&edge_lower.rational())),
                upper_sum.add(&edge.probability.mul(&edge_upper.rational())),
            ))
        },
    )?;
    let lower_scaled = lower_sum.mul(&scale);
    let upper_scaled = upper_sum.mul(&scale);
    Ok((
        round_scaled(&lower_scaled, bits, false)?,
        round_scaled(&upper_scaled, bits, true)?,
    ))
}

fn validate_probability_mass(
    edges: &[&ProbEdge],
    operations: &mut Arithmetic<'_>,
) -> Result<(), FhError> {
    let mut total = rational_zero();
    for edge in edges {
        operations.visit()?;
        if edge.probability < rational_zero() {
            return Err(FhError::InvalidProbability);
        }
        total = operations.arithmetic(filament_exact::RationalArithmetic::Add(
            &total,
            &edge.probability,
        ))?;
    }
    if total != rational_one() {
        return Err(FhError::InvalidProbability);
    }
    Ok(())
}

pub fn round(value: &Rational, bits: u32, upward: bool) -> Result<Dyadic, FhError> {
    let scale = BigInt::from(1_u8) << bits;
    let numerator = value.numerator().as_big() * &scale;
    let denominator = value.denominator().as_big();
    let mantissa = if upward {
        numerator.div_ceil(denominator)
    } else {
        numerator.div_floor(denominator)
    };
    Ok(Dyadic {
        mantissa,
        exponent: bits,
    })
}

fn round_scaled(value: &Rational, bits: u32, upward: bool) -> Result<Dyadic, FhError> {
    let numerator = value.numerator().as_big();
    let denominator = value.denominator().as_big();
    let mantissa = if upward {
        numerator.div_ceil(denominator)
    } else {
        numerator.div_floor(denominator)
    };
    Ok(Dyadic {
        mantissa,
        exponent: bits,
    })
}

pub(super) fn rational_fits(value: &Rational, max_bits: u64) -> bool {
    value.numerator().as_big().bits() <= max_bits && value.denominator().as_big().bits() <= max_bits
}

fn rational_zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

fn rational_one() -> Rational {
    Rational::from_integer(Integer::one())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn rational(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("nonzero denominator")
    }

    fn product() -> ProbProduct {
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
                ProbEdge {
                    from: ProbStateId(0),
                    choice: ProductAction::TerminalStutter,
                    action: None,
                    draw: None,
                    to: ProbStateId(1),
                    probability: rational(1, 3),
                    elapsed: Rational::from_integer(0_i64.into()),
                    rewards: Vec::new(),
                },
                ProbEdge {
                    from: ProbStateId(0),
                    choice: ProductAction::TerminalStutter,
                    action: None,
                    draw: None,
                    to: ProbStateId(2),
                    probability: rational(2, 3),
                    elapsed: Rational::from_integer(0_i64.into()),
                    rewards: Vec::new(),
                },
            ],
            initial: vec![(0, None, ProbStateId(0))],
            decided: Vec::new(),
            labels: vec![Vec::new(); 3],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        }
    }

    fn scheduler_product() -> ProbProduct {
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
                ProbEdge {
                    from: ProbStateId(0),
                    choice: ProductAction::PostState(Box::new(target_one)),
                    action: None,
                    draw: None,
                    to: ProbStateId(1),
                    probability: rational(1, 1),
                    elapsed: Rational::from_integer(0_i64.into()),
                    rewards: Vec::new(),
                },
                ProbEdge {
                    from: ProbStateId(0),
                    choice: ProductAction::PostState(Box::new(target_zero)),
                    action: None,
                    draw: None,
                    to: ProbStateId(2),
                    probability: rational(1, 1),
                    elapsed: Rational::from_integer(0_i64.into()),
                    rewards: Vec::new(),
                },
            ],
            initial: vec![(0, None, ProbStateId(0))],
            decided: Vec::new(),
            labels: vec![Vec::new(); 3],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        }
    }

    #[test]
    fn zero_time_mec_collapses_to_the_objectives_best_exit() {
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
                ProbEdge {
                    from: ProbStateId(0),
                    choice: ProductAction::PostState(Box::new(key(0))),
                    action: None,
                    draw: None,
                    to: ProbStateId(0),
                    probability: rational(1, 1),
                    elapsed: rational(0, 1),
                    rewards: Vec::new(),
                },
                ProbEdge {
                    from: ProbStateId(0),
                    choice: ProductAction::PostState(Box::new(one)),
                    action: None,
                    draw: None,
                    to: ProbStateId(1),
                    probability: rational(1, 1),
                    elapsed: rational(0, 1),
                    rewards: Vec::new(),
                },
                ProbEdge {
                    from: ProbStateId(0),
                    choice: ProductAction::PostState(Box::new(zero)),
                    action: None,
                    draw: None,
                    to: ProbStateId(2),
                    probability: rational(1, 1),
                    elapsed: rational(0, 1),
                    rewards: Vec::new(),
                },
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
            &Bound::AtLeast(rational(1, 2)),
            &limits,
            &Cancel::new(),
        )
        .expect("zero-time MEC min exit is finite");
        let maximum = decide_bounded_event(
            &product,
            &Bound::AtMost(rational(1, 2)),
            &limits,
            &Cancel::new(),
        )
        .expect("zero-time MEC max exit is finite");
        assert!(matches!(
            minimum,
            FhResult::Exact { values, .. } if values[0] == rational(0, 1)
        ));
        assert!(matches!(
            maximum,
            FhResult::Exact { values, .. } if values[0] == rational(1, 1)
        ));
    }

    #[test]
    fn zero_time_mec_policy_takes_the_canonical_shortest_path_to_its_exit() {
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
                ProbEdge {
                    from: ProbStateId(0),
                    choice: ProductAction::PostState(Box::new(key(1))),
                    action: None,
                    draw: None,
                    to: ProbStateId(1),
                    probability: rational(1, 1),
                    elapsed: rational(0, 1),
                    rewards: Vec::new(),
                },
                ProbEdge {
                    from: ProbStateId(1),
                    choice: ProductAction::PostState(Box::new(key(1))),
                    action: None,
                    draw: None,
                    to: ProbStateId(1),
                    probability: rational(1, 1),
                    elapsed: rational(0, 1),
                    rewards: Vec::new(),
                },
                ProbEdge {
                    from: ProbStateId(1),
                    choice: ProductAction::PostState(Box::new(key(2))),
                    action: None,
                    draw: None,
                    to: ProbStateId(2),
                    probability: rational(1, 1),
                    elapsed: rational(0, 1),
                    rewards: Vec::new(),
                },
                ProbEdge {
                    from: ProbStateId(2),
                    choice: ProductAction::PostState(Box::new(key(3))),
                    action: None,
                    draw: None,
                    to: ProbStateId(3),
                    probability: rational(1, 1),
                    elapsed: rational(0, 1),
                    rewards: Vec::new(),
                },
            ],
            initial: vec![(0, None, ProbStateId(0))],
            decided: Vec::new(),
            labels: vec![Vec::new(); 4],
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let mut policy = vec![None; product.states.len()];
        policy[2] = Some(0);
        expand_zero_time_component_policy(&product, &[0, 1, 2], 2, &mut policy)
            .expect("every MEC state has a shortest route to the selected exit");
        assert_eq!(policy[0], Some(0));
        assert_eq!(policy[1], Some(1));
        assert_eq!(policy[2], Some(0));
    }

    /// Trace: TC-632
    #[trace("TC-632")]
    #[test]
    fn computes_the_exact_weighted_value() {
        let result = backward_induction(
            &product(),
            &[None, Some(rational(1, 1)), Some(rational(0, 1))],
            FhObjective::Min,
            &rational(1, 3),
            128,
            8,
            64,
        )
        .expect("valid finite product");

        let FhResult::Exact { values, .. } = result else {
            panic!("small rational result should remain exact");
        };
        assert_eq!(values[0], rational(1, 3));
    }

    /// Trace: TC-632
    #[trace("TC-632")]
    #[test]
    fn records_the_extremal_action_in_canonical_order() {
        let product = scheduler_product();
        let terminal = [None, Some(rational(1, 1)), Some(rational(0, 1))];
        let minimum = backward_induction(
            &product,
            &terminal,
            FhObjective::Min,
            &rational(1, 2),
            128,
            8,
            64,
        )
        .expect("valid finite product");
        let maximum = backward_induction(
            &product,
            &terminal,
            FhObjective::Max,
            &rational(1, 2),
            128,
            8,
            64,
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
        let mut looping = product();
        looping.kind = ProductKind::Mdp;
        looping.edges[0].to = ProbStateId(0);
        looping.edges[0].probability = rational(1, 2);
        looping.edges[1].to = ProbStateId(1);
        looping.edges[1].probability = rational(1, 2);
        let terminal = [None, Some(rational(1, 1)), Some(rational(0, 1))];
        let result = backward_induction_with_policy_limit(
            &looping,
            &terminal,
            FhObjective::Min,
            &rational(1, 2),
            64,
            4,
            8,
            0,
            Dense::unlimited(&Cancel::new()),
        );
        assert_eq!(result.err(), Some(FhError::PolicyIterationLimit));
    }

    /// Trace: TC-632, FR-197-AC-4
    #[trace("TC-632", "FR-197-AC-4")]
    #[test]
    fn precision_budget_contains_an_exact_threshold() {
        let result = backward_induction(
            &product(),
            &[None, Some(rational(1, 1)), Some(rational(0, 1))],
            FhObjective::Min,
            &rational(1, 3),
            0,
            4,
            8,
        )
        .expect("valid finite product");

        let FhResult::PrecisionBudget { lower, upper } = result else {
            panic!("exact threshold remains inside every outward interval");
        };
        assert!(lower[0].rational() <= rational(1, 3));
        assert!(rational(1, 3) <= upper[0].rational());
    }

    /// A collapsed outward interval still cannot decide equality after the
    /// exact pass exceeded its rational budget.
    #[trace("TC-632", "FR-197-AC-4")]
    #[test]
    fn collapsed_interval_at_threshold_remains_incomplete_after_rational_overflow() {
        let half = rational(1, 2);
        let result = backward_induction(
            &product(),
            &[None, Some(half.clone()), Some(half.clone())],
            FhObjective::Min,
            &half,
            1,
            1,
            1,
        )
        .expect("valid finite product");
        assert!(matches!(
            result,
            FhResult::PrecisionBudget { ref lower, ref upper }
                if lower[0].rational() == half && upper[0].rational() == half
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
    fn leaky_cycle_beside_an_end_component() -> ProbProduct {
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
                edges.push(ProbEdge {
                    from: ProbStateId(from),
                    choice: ProductAction::PostState(Box::new(key(100 + name))),
                    action: None,
                    draw: None,
                    to: ProbStateId(*to),
                    probability: rational(*numerator, *denominator),
                    elapsed: rational(0, 1),
                    rewards: Vec::new(),
                });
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
        objective: FhObjective,
    ) -> (Vec<Rational>, Vec<Option<usize>>) {
        let terminal = [None, None, None, Some(rational(1, 1)), Some(rational(0, 1))];
        let result = backward_induction_with_policy_limit(
            &leaky_cycle_beside_an_end_component(),
            &terminal,
            objective,
            &rational(1, 2),
            64,
            4,
            8,
            10_000,
            Dense::unlimited(&Cancel::new()),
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
        let (values, policy) = settle_leaky_cycle_beside_an_end_component(FhObjective::Max);
        assert_eq!(
            values,
            [
                rational(2, 3),
                rational(5, 6),
                rational(5, 6),
                rational(1, 1),
                rational(0, 1)
            ]
        );
        assert_eq!(policy, [Some(1), Some(1), Some(0), None, None]);
        let (values, policy) = settle_leaky_cycle_beside_an_end_component(FhObjective::Min);
        assert_eq!(
            values,
            [
                rational(0, 1),
                rational(0, 1),
                rational(0, 1),
                rational(1, 1),
                rational(0, 1)
            ]
        );
        assert_eq!(policy, [Some(0), Some(0), Some(1), None, None]);
    }
}

#[cfg(test)]
mod zero_time_tests;
