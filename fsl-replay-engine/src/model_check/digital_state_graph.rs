// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-243's integer-clock reading of a timed state graph.

use filament_exact::{Integer, Rational, Stop};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_eval::simulation::model::{
    ClockValuation, TimedState, TimedStop, TimedSystem, UndecidedReading,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::simulation::{StateKey, StateKeyMap};
use ix_trace_rs::implements;

use crate::exact_numbers::Numbers;

/// A limit that stopped integer-clock graph expansion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DigitalGraphLimit {
    /// The original native construction failed physically, rather than reaching a limit.
    NativeConstruction(fsl_eval::simulation::ExpansionFailure),
    /// Maximum number of states.
    States(u64),
    /// Maximum number of transitions, including one-unit delay edges.
    Transitions(u64),
    /// Maximum live clocks.
    Clocks(u64),
    /// The kernel stopped the exploration under the caller's bounds:
    /// cancellation, a value limit or a storage limit.
    Stopped(fsl_foundation::stop_record::StopRecord),
    /// A state identity could not be encoded.
    StateKey(ModelKeyError),
    /// A state's protocol expression (a join predicate) or step guard that is
    /// not a data contract has no value (ADR-018 UE-6): no graph is built
    /// past it. A data-contract guard with no value is recorded in the
    /// graph's `undefined` list instead.
    UndefinedGuard,
}

impl From<Stop> for DigitalGraphLimit {
    fn from(stop: Stop) -> Self {
        match fsl_eval::simulation::ExpansionFailure::from_stop(stop) {
            fsl_eval::simulation::ExpansionFailure::Stopped(record) => Self::Stopped(record),
            stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
            | fsl_eval::simulation::ExpansionFailure::Fault(_)
            | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
                Self::NativeConstruction(stop)
            }
        }
    }
}

impl From<fsl_foundation::stop_record::StopRecord> for DigitalGraphLimit {
    fn from(stop: fsl_foundation::stop_record::StopRecord) -> Self {
        Self::Stopped(stop)
    }
}

/// One edge of an integer-clock graph; `None` is a unit delay edge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DigitalGraphEdge {
    /// Source node.
    pub from: usize,
    /// Destination node.
    pub to: usize,
    /// Discrete transition, or none for one unit of delay.
    pub transition: Option<ModelTransition>,
}

/// The finite timed graph over whole clock units, with clocks capped one unit
/// above the largest model constant.
#[derive(Debug)]
pub struct DigitalStateGraph {
    /// The timed states in discovery order.
    pub nodes: Vec<TimedState>,
    /// Delay and discrete edges in discovery order.
    pub edges: Vec<DigitalGraphEdge>,
    /// Initial node indices.
    pub initials: Vec<usize>,
    /// Undefined timed evaluations at reachable nodes, in discovery order.
    pub undefined: Vec<DigitalGraphUndefined>,
    /// One exact clock unit in the common denominator scale.
    pub unit: Rational,
}

/// An undefined timed evaluation encountered while exploring a digital node.
#[derive(Clone, Debug)]
pub struct DigitalGraphUndefined {
    /// The graph node where evaluation was undefined.
    pub node: usize,
    /// The timed member, optional transition identity, and cause.
    pub reading: UndecidedReading,
}

/// Explore a closed timed subject on integer clock values.
#[implements(
    "FR-852-AC-12",
    "FR-852-AC-13",
    "FR-852-AC-14",
    "FR-852-AC-15",
    "FR-852-AC-20",
    "FR-852-AC-21",
    "FR-852-AC-22",
    "FR-852-AC-23",
    "FR-852-AC-28",
    "FR-852-AC-29",
    "FR-852-AC-30",
    "FR-852-AC-31"
)]
pub fn explore_digital_state_graph(
    timed: &TimedSystem<'_, '_>,
    max_states: u64,
    max_transitions: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<DigitalStateGraph, DigitalGraphLimit> {
    let mut indices = StateKeyMap::<usize>::default();
    explore_digital_state_graph_with(
        timed,
        max_states,
        max_transitions,
        ctx,
        |key, index, fits| {
            let existing = indices.get(&key).copied();
            if existing.is_none() && fits {
                indices.insert(key, index);
            }
            Ok(existing)
        },
    )
}

/// Explore with a producer-owned discovery index. Return a previously seen
/// index even at the state limit. Install the proposed index only for a new
/// key with a free slot. Replay uses its independent exact index above.
#[implements("FR-126-AC-33", "FR-126-AC-34")]
pub fn explore_digital_state_graph_with<E: From<DigitalGraphLimit>>(
    timed: &TimedSystem<'_, '_>,
    max_states: u64,
    max_transitions: u64,
    ctx: &mut EvalContext<'_>,
    mut discover: impl FnMut(StateKey, usize, bool) -> Result<Option<usize>, E>,
) -> Result<DigitalStateGraph, E> {
    let (unit, cap) = grid(timed, ctx).map_err(DigitalGraphLimit::from)?;
    let mut nodes = Vec::new();
    let mut edges = Vec::new();
    let mut initials = Vec::new();
    let mut undefined = Vec::new();
    for initial in timed
        .initial(ctx)
        .map_err(DigitalGraphLimit::NativeConstruction)?
    {
        let state = capped(initial, &cap, ctx).map_err(DigitalGraphLimit::from)?;
        let index = insert_state(timed, state, max_states, ctx, &mut nodes, &mut discover)?;
        initials.push(index);
    }
    // Nodes are append-only in FIFO discovery order.
    let mut cursor = 0;
    while cursor < nodes.len() {
        let from = cursor;
        cursor += 1;
        ctx.bounds().poll().map_err(DigitalGraphLimit::from)?;
        let state: TimedState = nodes[from].clone();
        if let Some(next) = timed
            .delay(&state, &unit, ctx)
            .map_err(|stop| limit_from_stop(stop, max_states))?
        {
            let next = capped(next, &cap, ctx).map_err(DigitalGraphLimit::from)?;
            if state_key(timed, &next, ctx)? != state_key(timed, &state, ctx)? {
                let to = insert_state(timed, next, max_states, ctx, &mut nodes, &mut discover)?;
                insert_edge(from, to, None, max_transitions, &mut edges)?;
            }
        }
        let steps = match timed.steps(&state, ctx) {
            Ok(steps) => steps,
            Err(TimedStop::Undecided(reading)) if reading.cause.is_some() => {
                undefined.push(DigitalGraphUndefined {
                    node: from,
                    reading: *reading,
                });
                Vec::new()
            }
            Err(stop) => return Err(limit_from_stop(stop, max_states).into()),
        };
        let mut already_undefined = false;
        for reading in &undefined {
            ctx.bounds().poll().map_err(DigitalGraphLimit::from)?;
            if reading.node == from {
                already_undefined = true;
                break;
            }
        }
        if !already_undefined {
            if let Some(reading) = terminal_undefined(timed, &state, ctx)? {
                undefined.push(DigitalGraphUndefined {
                    node: from,
                    reading,
                });
            }
        }
        for (step, next) in steps {
            let next = capped(next, &cap, ctx).map_err(DigitalGraphLimit::from)?;
            let to = insert_state(timed, next, max_states, ctx, &mut nodes, &mut discover)?;
            insert_edge(
                from,
                to,
                Some(step.transition().clone()),
                max_transitions,
                &mut edges,
            )?;
        }
    }
    Ok(DigitalStateGraph {
        nodes,
        edges,
        initials,
        undefined,
        unit,
    })
}

/// The undefined terminal reading of `state`, when its discrete state is a
/// terminal whose classification has no value. An expansion or
/// classification stopped by the kernel is carried.
fn terminal_undefined(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<UndecidedReading>, DigitalGraphLimit> {
    let system = timed.system();
    let carried = |stop: fsl_eval::simulation::ExpansionFailure| match stop {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            Err(DigitalGraphLimit::Stopped(record))
        }
        stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
        | fsl_eval::simulation::ExpansionFailure::Fault(_)
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_)) => {
            Err(DigitalGraphLimit::NativeConstruction(stop))
        }
    };
    let expansion = match system.successors(state.discrete(), ctx) {
        Ok(expansion) => expansion,
        Err(stop) => return carried(stop),
    };
    match system.terminal_class(state.discrete(), !expansion.successors.is_empty(), ctx) {
        Ok(fsl_eval::simulation::model::TerminalClass::Undefined { model, cause }) => {
            Ok(Some(UndecidedReading {
                site: fsl_eval::simulation::model::TimedSite::Terminal {
                    model: model.identity().to_owned(),
                },
                object: None,
                cause: Some(cause),
                transition: None,
                location: system.terminal_locus(&model),
            }))
        }
        Ok(_) => Ok(None),
        Err(stop) => carried(stop),
    }
}

/// The identity of `state`; a kernel stop is carried, an encoding failure
/// is its own limit.
fn state_key(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    ctx: &EvalContext<'_>,
) -> Result<StateKey, DigitalGraphLimit> {
    timed.state_key(state, ctx).map_err(|error| match error {
        ModelKeyError::Stopped(stop) => DigitalGraphLimit::Stopped(stop),
        ModelKeyError::KernelFailure(failure) => DigitalGraphLimit::NativeConstruction(
            fsl_eval::simulation::ExpansionFailure::from_stop(failure.0),
        ),
        other => DigitalGraphLimit::StateKey(other),
    })
}

fn insert_state<E: From<DigitalGraphLimit>>(
    timed: &TimedSystem<'_, '_>,
    state: TimedState,
    max_states: u64,
    ctx: &EvalContext<'_>,
    nodes: &mut Vec<TimedState>,
    discover: &mut impl FnMut(StateKey, usize, bool) -> Result<Option<usize>, E>,
) -> Result<usize, E> {
    let key = state_key(timed, &state, ctx)?;
    let index = nodes.len();
    let fits = u64::try_from(index).unwrap_or(u64::MAX) < max_states;
    if let Some(existing) = discover(key, index, fits)? {
        return Ok(existing);
    }
    if !fits {
        return Err(DigitalGraphLimit::States(max_states).into());
    }
    nodes.push(state);
    Ok(index)
}

fn insert_edge(
    from: usize,
    to: usize,
    transition: Option<ModelTransition>,
    max_transitions: u64,
    edges: &mut Vec<DigitalGraphEdge>,
) -> Result<(), DigitalGraphLimit> {
    if u64::try_from(edges.len()).unwrap_or(u64::MAX) >= max_transitions {
        return Err(DigitalGraphLimit::Transitions(max_transitions));
    }
    edges.push(DigitalGraphEdge {
        from,
        to,
        transition,
    });
    Ok(())
}

/// `state` with every clock capped at `cap`.
fn capped(state: TimedState, cap: &Rational, ctx: &EvalContext<'_>) -> Result<TimedState, Stop> {
    let numbers = Numbers::under(ctx.bounds(), ctx.builder());
    let (discrete, clocks) = state.into_parts();
    let values = clocks.values();
    let clocks = ClockValuation::from_fn(values.len(), ctx.bounds(), ctx.builder(), |place| {
        numbers.min(&values[place], cap)
    })?;
    Ok(TimedState::new(discrete, clocks))
}

/// One whole clock unit in the common denominator scale of the model's
/// constants, and the cap one unit above the largest constant.
fn grid(timed: &TimedSystem<'_, '_>, ctx: &EvalContext<'_>) -> Result<(Rational, Rational), Stop> {
    let numbers = Numbers::under(ctx.bounds(), ctx.builder());
    let constants = model_constants(timed, ctx)?;
    let mut scale = Integer::one();
    let mut largest: Option<&Rational> = None;
    for value in &constants {
        ctx.bounds().poll()?;
        scale = numbers.lcm(&scale, value.denominator())?;
        if largest.map_or(Ok(true), |largest| numbers.less(largest, value))? {
            largest = Some(value);
        }
    }
    let unit = numbers.ratio(&Integer::one(), &scale)?;
    let cap = match largest {
        Some(largest) => numbers.add(largest, &unit)?,
        None => numbers.copy(&unit)?,
    };
    Ok((unit, cap))
}

/// The producer's constants for the closed integer-clock graph, read from
/// its own timed model rather than the checker-side walk.
#[implements("FR-852-AC-6")]
fn model_constants<'a>(
    timed: &'a TimedSystem<'_, '_>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<&'a Rational>, Stop> {
    let model = timed.model();
    let mut parts = Vec::new();
    for guard in model.guards() {
        ctx.bounds().poll()?;
        for part in guard.parts() {
            ctx.bounds().poll()?;
            parts.push(part);
        }
    }
    let mut constants = Vec::new();
    let mut next = 0;
    while let Some(part) = parts.get(next).copied() {
        ctx.bounds().poll()?;
        next += 1;
        for constraint in part.clocks() {
            ctx.bounds().poll()?;
            constants.push(constraint.bound());
        }
        for family in part.families() {
            ctx.bounds().poll()?;
            for child in family.parts() {
                ctx.bounds().poll()?;
                parts.push(child);
            }
        }
    }
    for invariant in model.invariants() {
        ctx.bounds().poll()?;
        for constraint in invariant.bounds() {
            ctx.bounds().poll()?;
            constants.push(constraint.bound());
        }
    }
    for resets in model.resets() {
        ctx.bounds().poll()?;
        for reset in resets.resets() {
            ctx.bounds().poll()?;
            constants.push(reset.value());
        }
    }
    Ok(constants)
}

fn limit_from_stop(stop: TimedStop, max_states: u64) -> DigitalGraphLimit {
    match stop {
        TimedStop::Expansion(stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
        | fsl_eval::simulation::ExpansionFailure::NativePredicateProvider(_))) => {
            DigitalGraphLimit::NativeConstruction(stop)
        }
        TimedStop::Expansion(fsl_eval::simulation::ExpansionFailure::Stopped(stop)) => {
            DigitalGraphLimit::Stopped(stop)
        }
        TimedStop::Expansion(stop @ fsl_eval::simulation::ExpansionFailure::Fault(_)) => {
            DigitalGraphLimit::NativeConstruction(stop)
        }
        TimedStop::PredicateStopped(stop) => DigitalGraphLimit::from(stop),
        TimedStop::PredicateAllocation { requested, .. } => DigitalGraphLimit::NativeConstruction(
            fsl_eval::simulation::ExpansionFailure::allocation(requested),
        ),
        TimedStop::MaxClocks { max_clocks } => DigitalGraphLimit::Clocks(max_clocks),
        TimedStop::Undefined(_) => DigitalGraphLimit::UndefinedGuard,
        TimedStop::Undecided(reading)
            if reading.cause.is_some()
                && matches!(
                    reading.site,
                    fsl_eval::simulation::model::TimedSite::Guard { .. }
                ) =>
        {
            DigitalGraphLimit::UndefinedGuard
        }
        _ => DigitalGraphLimit::States(max_states),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_semantic_value::catalog::UndefinedReason;
    use fsl_eval::simulation::model::{ClauseOutcome, ModelFinding};
    use ix_trace_rs::trace;

    /// A timed state whose protocol expression has no value stops the graph
    /// with the undefined-guard limit, and a state limit does not.
    #[trace("TC-710", "FR-239-AC-11")]
    #[test]
    fn an_undefined_protocol_expression_stops_the_graph_with_the_undefined_guard_limit() {
        let finding = ModelFinding::ProtocolExpressionUndetermined {
            node: "Main/Both".to_owned(),
            evaluation: std::sync::Arc::new(ClauseOutcome::FamilyUndefined(
                UndefinedReason::AbsentKey,
            )),
        };
        assert_eq!(
            limit_from_stop(TimedStop::Undefined(Box::new(finding)), 7),
            DigitalGraphLimit::UndefinedGuard
        );
        assert_eq!(
            limit_from_stop(TimedStop::MaxClocks { max_clocks: 3 }, 7),
            DigitalGraphLimit::Clocks(3)
        );
    }
}
