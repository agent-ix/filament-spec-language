// SPDX-License-Identifier: AGPL-3.0-or-later

mod relation;
mod solver;
mod terms;

use std::path::Path;

use filament_exact::ValueType;
use fsl_eval::simulation::model::{guard_stop, ModelSimState};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay_base::model_check::counterexample::ModelStep;
use fsl_replay_base::model_check::state_graph::WitnessSource;
use ix_trace_rs::implements;

use super::{
    check_model_bounds, explore, CheckedStateGraphClaim, EvalContext, GraphWitness,
    ModelCheckLimits, ModelPath, ModelSystem, OpenCause, RunEnd, StateGraphInstanceOutcome,
    StateGraphOutcome, StateGraphRun, BOUND_POSITIONS,
};
use relation::{choice, row_matches, Frontier, Relation};
use solver::Solver;
use terms::Formula;

const MAX_DEPTH: usize = 64;
const MAX_INITIALS: usize = 16;
// Native export visits the checked declarations while finding each operation's
// clauses, as well as the nodes it emits into a clause's arena.
const MAX_PREPARATION_VISITS: usize = 16_384;

/// Try exact symbolic Possible for a checked source subject in the admitted
/// finite fragment. Returns no decision to the caller if the route cannot
/// establish the complete obligations for the requested horizon.
#[implements("FR-628-AC-6")]
pub fn check_symbolic_possible(
    system: &ModelSystem<'_>,
    claim: &CheckedStateGraphClaim,
    limits: ModelCheckLimits,
    max_candidates: u64,
    depth: usize,
    cvc5: &Path,
    ctx: &mut EvalContext<'_>,
) -> Option<StateGraphRun> {
    if depth > MAX_DEPTH || limits.witness_samples != 0 || ctx.poll().is_err() {
        return None;
    }
    check_model_bounds(system, BOUND_POSITIONS, ctx).ok()?;
    let over = claim.over()?;
    system
        .identity_conflict(over.object(), ctx.bounds(), ctx.builder())
        .ok()?
        .is_none()
        .then_some(())?;
    let binding = system
        .claim_instances(
            &ValueType::Reference(over.object().clone()),
            ctx.bounds(),
            ctx.builder(),
        )
        .ok()?;
    let [binding] = binding.as_slice() else {
        return None;
    };
    let over = system
        .written_reference(over.object().clone(), binding, ctx.bounds(), ctx.builder())
        .ok()?
        .ok()?;
    let mut remaining = MAX_PREPARATION_VISITS;
    let mut meter = || {
        remaining = remaining.checked_sub(1).ok_or(())?;
        ctx.poll().map_err(|_| ())
    };
    let ir = system.native_model_ir(ctx, &mut meter).ok()??;
    let [object] = ir.layout.objects.as_slice() else {
        return None;
    };
    if object.identity.population != binding.population
        || object.identity.key != binding.key.as_bytes()
    {
        return None;
    }
    let relation = Relation::lower(&ir, limits, max_candidates)?;
    let goal = system
        .native_possible_target(claim, &ir.layout, ctx, &mut meter)
        .ok()??;
    let fields: Vec<_> = relation.fields.iter().map(|field| field.index).collect();
    let goal = Formula::lower(&goal, &fields)?;
    let mut initial = system.initial_distinct_for_mapping(MAX_INITIALS);
    let mut roots = Vec::new();
    let mut starts = Vec::new();
    while let Some(root) = initial.pull(ctx) {
        let root = root.ok()?;
        roots.push(relation.row(&root, system, ctx)?);
        starts.push(root);
    }
    if starts.is_empty() {
        return None;
    }
    let mut witnesses = Vec::new();
    for (index, state) in starts.into_iter().enumerate() {
        let depth = solve_initial(
            &relation, &goal, system, limits, cvc5, &roots, index, state, depth, ctx,
        )?;
        if let Some(path) = depth {
            witnesses.push(path);
        }
    }
    let outcome = if witnesses.len() == roots.len() {
        StateGraphOutcome::WitnessedUnchecked {
            paths: witnesses,
            end: RunEnd::Completed,
            open: [OpenCause::MaxDepth].into(),
        }
    } else {
        StateGraphOutcome::NoDecision {
            end: RunEnd::Completed,
            open: [OpenCause::MaxDepth].into(),
        }
    };
    let mut graph = explore::empty(RunEnd::Completed);
    graph.stats.depth = u64::try_from(depth).ok()?;
    Some(StateGraphRun {
        graph,
        items: vec![vec![StateGraphInstanceOutcome {
            over: Some(over),
            outcome,
            sampled: Vec::new(),
            walks_stopped: 0,
            boundary_states: 0,
        }]],
        deadlock: None,
        seed: super::DEFAULT_WITNESS_SEED,
        phase_zero_started: false,
        exploration_started: false,
        fingerprint_key_inputs: None,
    })
}

#[allow(
    clippy::too_many_arguments,
    reason = "the solver binds one concrete root and the global frontier roots"
)]
fn solve_initial(
    relation: &Relation<'_>,
    goal: &Formula,
    system: &ModelSystem<'_>,
    limits: ModelCheckLimits,
    cvc5: &Path,
    roots: &[Vec<u8>],
    initial: usize,
    state: ModelSimState,
    horizon: usize,
    ctx: &mut EvalContext<'_>,
) -> Option<Option<GraphWitness>> {
    let frontier = relation.frontier(roots, initial, horizon);
    let concrete_open =
        probe_frontier(relation, system, state.clone(), &frontier, horizon, ctx).is_some();
    ctx.poll().ok()?;
    let mut solver = Solver::start(cvc5)?;
    relation.declare_state(&mut solver, 0);
    solver.write(format_args!(
        "(assert {})\n",
        row_matches(0, roots.get(initial)?)
    ));
    for depth in 0..=horizon {
        let target = goal.smt(depth, depth);
        if solver.query(&target, ctx)? {
            if !concrete_open {
                // Find the frontier independently of the target, and keep
                // the shorter target prefix available for witness selection.
                solver.write(format_args!("(push 1)\n"));
                for position in depth..=horizon {
                    relation.step(&mut solver, position);
                }
                validate_frontier(
                    relation,
                    system,
                    limits,
                    state.clone(),
                    horizon,
                    &frontier,
                    &mut solver,
                    ctx,
                )?;
                solver.write(format_args!("(pop 1)\n"));
            }
            solver.write(format_args!("(assert {target})\n"));
            let (steps, _) =
                concrete_prefix(relation, system, limits, state, depth, &mut solver, ctx)?;
            return Some(Some(GraphWitness {
                path: ModelPath {
                    initial: u32::try_from(initial).ok()?,
                    steps,
                },
                source: WitnessSource::Unrolled {
                    depth: u64::try_from(depth).ok()?,
                },
            }));
        }
        if depth < horizon || !concrete_open {
            relation.step(&mut solver, depth);
        }
    }
    if !concrete_open {
        validate_frontier(
            relation,
            system,
            limits,
            state,
            horizon,
            &frontier,
            &mut solver,
            ctx,
        )?;
    }
    Some(None)
}

/// Follow one enabled successor at each depth whose relaxed distance equals
/// that depth. Only a concrete endpoint that passes the global frontier test
/// can establish openness. If the probe stalls, the solver can choose another
/// path to the frontier.
fn probe_frontier(
    relation: &Relation<'_>,
    system: &ModelSystem<'_>,
    mut state: ModelSimState,
    frontier: &Frontier,
    depth: usize,
    ctx: &mut EvalContext<'_>,
) -> Option<()> {
    for position in 1..=depth {
        ctx.poll().ok()?;
        let expansion = system.successors(&state, ctx).ok()?;
        if guard_stop(&expansion.findings).is_some() {
            return None;
        }
        state = expansion.successors.into_iter().find_map(|(_, next)| {
            let row = relation.row(&next, system, ctx)?;
            (frontier.distance_from_initial(&row) == Some(position)).then_some(next)
        })?;
    }
    check_frontier_endpoint(relation, system, &state, frontier, ctx)
}

#[allow(
    clippy::too_many_arguments,
    reason = "frontier validation needs both the concrete and symbolic prefixes"
)]
fn validate_frontier(
    relation: &Relation<'_>,
    system: &ModelSystem<'_>,
    limits: ModelCheckLimits,
    state: ModelSimState,
    depth: usize,
    frontier: &Frontier,
    solver: &mut Solver,
    ctx: &mut EvalContext<'_>,
) -> Option<()> {
    // A SAT answer proposes a reachable frontier. Establish the breadth-first
    // distance on its concrete endpoint and obtain a concrete enabled step.
    let query = frontier.query();
    if !solver.query(&query, ctx)? {
        return None;
    }
    solver.write(format_args!("(assert {query})\n"));
    let (_, endpoint) = concrete_prefix(relation, system, limits, state, depth, solver, ctx)?;
    check_frontier_endpoint(relation, system, &endpoint, frontier, ctx)
}

fn check_frontier_endpoint(
    relation: &Relation<'_>,
    system: &ModelSystem<'_>,
    endpoint: &ModelSimState,
    frontier: &Frontier,
    ctx: &mut EvalContext<'_>,
) -> Option<()> {
    if !frontier.contains(&relation.row(endpoint, system, ctx)?) {
        return None;
    }
    let expansion = system.successors(endpoint, ctx).ok()?;
    (!expansion.successors.is_empty() && guard_stop(&expansion.findings).is_none()).then_some(())
}

fn concrete_prefix(
    relation: &Relation<'_>,
    system: &ModelSystem<'_>,
    limits: ModelCheckLimits,
    mut state: ModelSimState,
    depth: usize,
    solver: &mut Solver,
    ctx: &mut EvalContext<'_>,
) -> Option<(Vec<ModelStep>, ModelSimState)> {
    let mut steps = Vec::new();
    for position in 0..depth {
        ctx.poll().ok()?;
        let expansion = system.successors(&state, ctx).ok()?;
        if guard_stop(&expansion.findings).is_some() {
            return None;
        }
        let mut candidates = Vec::new();
        for (transition, next) in expansion.successors {
            let index = relation
                .actions
                .iter()
                .position(|action| action.operation == transition.operation())?;
            let (key, post_state) = system.state_key(&next, limits.identity, ctx).ok()?;
            let transition_key = system.shared_transition_key(&transition).ok()?;
            candidates.push((transition_key, key, transition, post_state, next, index));
        }
        candidates.sort_unstable_by(|left, right| (&left.0, &left.1).cmp(&(&right.0, &right.1)));
        let mut selected = None;
        for (_, _, transition, post_state, next, index) in candidates {
            let row = relation.row(&next, system, ctx)?;
            let candidate = terms::and([choice(position, index), row_matches(position + 1, &row)]);
            if solver.query(&candidate, ctx)? {
                solver.write(format_args!("(assert {candidate})\n"));
                selected = Some((
                    ModelStep {
                        transition,
                        post_state,
                        delay: None,
                    },
                    next,
                ));
                break;
            }
        }
        let (step, next) = selected?;
        steps.push(step);
        state = next;
    }
    Some((steps, state))
}
