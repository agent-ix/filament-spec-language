// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-243's integer-clock reading of a timed state graph.

use filament_exact::{Cancel, Integer, Rational};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    ClockValuation, TimedState, TimedStop, TimedSystem, UndecidedReading,
};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::simulation::{StateKey, StateKeyMap};
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;

/// A limit that stopped integer-clock graph expansion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DigitalGraphLimit {
    /// The original native construction failed physically, rather than reaching a limit.
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// Maximum number of states.
    States(u64),
    /// Maximum number of transitions, including one-unit delay edges.
    Transitions(u64),
    /// Maximum live clocks.
    Clocks(u64),
    /// Caller cancellation.
    Cancelled,
    /// A state's protocol expression (a join predicate) or step guard that is
    /// not a data contract has no value (ADR-018 UE-6): no graph is built
    /// past it. A data-contract guard with no value is recorded in the
    /// graph's `undefined` list instead.
    UndefinedGuard,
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
#[derive(Clone, Debug)]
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
    cancel: &Cancel,
) -> Result<DigitalStateGraph, DigitalGraphLimit> {
    let mut indices = StateKeyMap::<usize>::default();
    explore_digital_state_graph_with(
        timed,
        max_states,
        max_transitions,
        cancel,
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
    cancel: &Cancel,
    mut discover: impl FnMut(StateKey, usize, bool) -> Result<Option<usize>, E>,
) -> Result<DigitalStateGraph, E> {
    let (unit, cap) = grid(timed);
    let mut graph = DigitalStateGraph {
        nodes: Vec::new(),
        edges: Vec::new(),
        initials: Vec::new(),
        undefined: Vec::new(),
        unit: unit.clone(),
    };
    for initial in timed
        .initial()
        .map_err(DigitalGraphLimit::NativeConstruction)?
    {
        let state = capped(initial, &cap);
        let index = insert_state(timed, state, max_states, &mut graph, &mut discover)?;
        graph.initials.push(index);
    }
    // Nodes are append-only in FIFO discovery order.
    let mut cursor = 0;
    while cursor < graph.nodes.len() {
        let from = cursor;
        cursor += 1;
        if cancel.poll() {
            return Err(DigitalGraphLimit::Cancelled.into());
        }
        let state = graph.nodes[from].clone();
        if let Some(next) = timed
            .delay(&state, &unit)
            .map_err(|stop| limit_from_stop(stop, max_states))?
        {
            let next = capped(next, &cap);
            if timed
                .state_key(&next)
                .map_err(|_| DigitalGraphLimit::States(max_states))?
                != timed
                    .state_key(&state)
                    .map_err(|_| DigitalGraphLimit::States(max_states))?
            {
                let to = insert_state(timed, next, max_states, &mut graph, &mut discover)?;
                insert_edge(from, to, None, max_transitions, &mut graph.edges)?;
            }
        }
        let steps = match timed.steps(&state) {
            Ok(steps) => steps,
            Err(TimedStop::Undecided(reading)) if reading.cause.is_some() => {
                graph.undefined.push(DigitalGraphUndefined {
                    node: from,
                    reading: *reading,
                });
                Vec::new()
            }
            Err(stop) => return Err(limit_from_stop(stop, max_states).into()),
        };
        if !graph
            .undefined
            .iter()
            .any(|undefined| undefined.node == from)
        {
            let system = timed.system();
            if let Ok(expansion) = system.successors(state.discrete()) {
                if let Ok(fsl_eval::simulation::model::TerminalClass::Undefined { model, cause }) =
                    system.terminal_class(state.discrete(), !expansion.successors.is_empty())
                {
                    graph.undefined.push(DigitalGraphUndefined {
                        node: from,
                        reading: UndecidedReading {
                            site: fsl_eval::simulation::model::TimedSite::Terminal {
                                model: model.identity().to_owned(),
                            },
                            object: None,
                            cause: Some(cause),
                            transition: None,
                            location: system.terminal_locus(&model),
                        },
                    });
                }
            }
        }
        for (step, next) in steps {
            let to = insert_state(
                timed,
                capped(next, &cap),
                max_states,
                &mut graph,
                &mut discover,
            )?;
            insert_edge(
                from,
                to,
                Some(step.transition().clone()),
                max_transitions,
                &mut graph.edges,
            )?;
        }
    }
    Ok(graph)
}

fn insert_state<E: From<DigitalGraphLimit>>(
    timed: &TimedSystem<'_, '_>,
    state: TimedState,
    max_states: u64,
    graph: &mut DigitalStateGraph,
    discover: &mut impl FnMut(StateKey, usize, bool) -> Result<Option<usize>, E>,
) -> Result<usize, E> {
    let key = timed
        .state_key(&state)
        .map_err(|_| DigitalGraphLimit::States(max_states))?;
    let index = graph.nodes.len();
    let fits = u64::try_from(index).unwrap_or(u64::MAX) < max_states;
    if let Some(existing) = discover(key, index, fits)? {
        return Ok(existing);
    }
    if !fits {
        return Err(DigitalGraphLimit::States(max_states).into());
    }
    graph.nodes.push(state);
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

fn capped(state: TimedState, cap: &Rational) -> TimedState {
    let clocks = ClockValuation::new(
        state
            .clocks()
            .values()
            .iter()
            .map(|value| value.clone().min(cap.clone()))
            .collect(),
    );
    TimedState::new(state.discrete().clone(), clocks)
}

fn grid(timed: &TimedSystem<'_, '_>) -> (Rational, Rational) {
    let constants = model_constants(timed);
    let scale = constants.iter().fold(BigInt::from(1), |scale, value| {
        scale.lcm(value.denominator().as_big())
    });
    let unit = Rational::new(Integer::one(), Integer::from_big(scale))
        .unwrap_or_else(|_| Rational::from_integer(Integer::one()));
    let largest = constants
        .into_iter()
        .max()
        .cloned()
        .unwrap_or_else(|| Rational::from_integer(Integer::zero()));
    let cap = largest.add(&unit);
    (unit, cap)
}

/// The producer's constants for the closed integer-clock graph, read from
/// its own timed model rather than the checker-side walk.
#[implements("FR-852-AC-6")]
fn model_constants<'a>(timed: &'a TimedSystem<'_, '_>) -> Vec<&'a Rational> {
    let model = timed.model();
    let mut parts = model
        .guards()
        .iter()
        .flat_map(|guard| guard.parts())
        .collect::<Vec<_>>();
    let mut constants = Vec::new();
    let mut next = 0;
    while let Some(part) = parts.get(next).copied() {
        next += 1;
        constants.extend(part.clocks().iter().map(|constraint| constraint.bound()));
        parts.extend(part.families().iter().flat_map(|family| family.parts()));
    }
    constants.extend(
        model
            .invariants()
            .iter()
            .flat_map(|invariant| invariant.bounds())
            .map(|constraint| constraint.bound()),
    );
    constants.extend(
        model
            .resets()
            .iter()
            .flat_map(|resets| resets.resets())
            .map(|reset| reset.value()),
    );
    constants
}

fn limit_from_stop(stop: TimedStop, max_states: u64) -> DigitalGraphLimit {
    match stop {
        TimedStop::Expansion(stop) if stop.allocation_requested.is_some() => {
            DigitalGraphLimit::NativeConstruction(stop)
        }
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
