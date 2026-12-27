// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-237's fresh exploration of a replayed timed state's forward closure,
//! unreduced, looking for a time-divergent continuation: a quiescent state,
//! whose idle tail lets time diverge, or a cycle with positive total delay.
//!
//! Under a dense source it explores FR-238's zone successor relation from
//! the state's point zone with the core's own DBMs
//! ([`crate::certificate::zone`], the certificate checker's), never EN-6's. A fresh clock `z`, never compared by the model, is reset by a
//! silent step whenever `z >= 1`, and a cycle of the closure through such a
//! reset is a cycle along which time advances by at least 1 on every
//! repetition (Tripakis's non-Zeno construction, as FR-240 states it).
//! Zones are extrapolated by `Extra_M`, so the closure is finite.
//!
//! Under a tick source it explores the explicit timed states FR-231's
//! steps reach: a terminal state's stutter step is a tick, and a cycle
//! through a tick step advances time.

use std::collections::BTreeMap;

use filament_checked::model::task::ClockOp;
use filament_exact::{Integer, PhysicalStop, Rational, RationalArithmetic, Stop};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelSimState, PlaceConstraint, TimedState, TimedStop, TimedSystem,
};
use fsl_eval::simulation::{ExplorationLimits, StateKeyError};
use fsl_foundation::stop_record::{NotAStop, StopRecord};

use crate::certificate::exact_ops::{copy_integer, growth, order, ratio, rational, whole};
use crate::certificate::zone::{Zone, ZoneError};
use crate::timed::model_constants;
use ix_trace_rs::implements;

/// What the exploration finds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Closure {
    /// A time-divergent continuation exists.
    Divergent,
    /// The closure completed with none: every continuation is time-locked.
    Locked,
    /// A limit stopped it: `max_states` (`true`) or `max_transitions`
    /// (`false`), with the count that passed it.
    Stopped {
        /// Whether `max_states` stopped it.
        states: bool,
        /// The count, one past the limit.
        count: u64,
    },
}

/// Why the exploration completed no value.
#[derive(Debug)]
pub(crate) enum ExploreStop {
    /// The route stopped this exploration: its cancel, its deadline or a bound.
    Stopped(Box<StopRecord>),
    /// An allocation or capacity failure of the kernel: a stop with no
    /// bound record, carried unchanged.
    Physical(Stop),
    /// The timed subject could not decide a step, invariant or urgency.
    Timed,
    /// A state has no canonical key.
    StateKey,
    /// A zone operation named a clock the zone does not have.
    Zone,
    /// The explored graph named a vertex it does not hold.
    Graph,
}

/// The stop of a kernel operation: the route's record of a bound stop, a
/// physical failure unchanged, and a semantic refusal as `otherwise`, which
/// establishes no value.
fn kernel(exec: &EvalContext<'_>, stop: Stop, otherwise: ExploreStop) -> ExploreStop {
    match exec.route().stop_record(stop) {
        Ok(record) => ExploreStop::Stopped(record),
        Err(NotAStop(Stop::Semantic(_))) => otherwise,
        Err(NotAStop(stop)) => ExploreStop::Physical(stop),
    }
}

fn zone_stop(exec: &EvalContext<'_>, error: ZoneError) -> ExploreStop {
    match error {
        ZoneError::Stopped(stop) => kernel(exec, stop, ExploreStop::Zone),
        _ => ExploreStop::Zone,
    }
}

fn timed_stop(exec: &EvalContext<'_>, error: TimedStop) -> ExploreStop {
    match error {
        TimedStop::PredicateStopped(stop) => kernel(exec, stop, ExploreStop::Timed),
        TimedStop::Expansion(fsl_eval::simulation::ExpansionFailure::Stopped(record)) => {
            ExploreStop::Stopped(Box::new(record))
        }
        TimedStop::Expansion(
            fsl_eval::simulation::ExpansionFailure::Allocation { .. }
            | fsl_eval::simulation::ExpansionFailure::Fault(_),
        ) => ExploreStop::Timed,
        TimedStop::PredicateAllocation { requested, .. } => {
            ExploreStop::Physical(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: requested,
            }))
        }
        _ => ExploreStop::Timed,
    }
}

fn key_stop(exec: &EvalContext<'_>, error: StateKeyError) -> ExploreStop {
    match error {
        StateKeyError::Stopped(stop) => ExploreStop::Stopped(Box::new(stop)),
        StateKeyError::NotAStop(failure) => ExploreStop::Physical(failure.0),
        StateKeyError::Encoding(_) => ExploreStop::StateKey,
    }
}

fn model_key_stop(
    exec: &EvalContext<'_>,
    error: fsl_eval::simulation::model::ModelKeyError,
) -> ExploreStop {
    match error {
        fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
            ExploreStop::Stopped(Box::new(stop))
        }
        fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => {
            ExploreStop::Physical(failure.0)
        }
        _ => ExploreStop::StateKey,
    }
}

/// FR-237: explore `start`'s forward closure under `limits`.
#[implements("FR-237-AC-17")]
pub(crate) fn explore(
    timed: &TimedSystem<'_, '_>,
    start: &TimedState,
    limits: &ExplorationLimits,
    exec: &mut EvalContext<'_>,
) -> Result<Closure, ExploreStop> {
    poll(exec)?;
    if timed.is_free_delay() {
        // Every concrete state admits unbounded delay when the concrete
        // model has no time source, clock places, invariants or urgency.
        return Ok(Closure::Divergent);
    }
    match timed.tick_period() {
        Some(_) => explore_ticks(timed, start, limits, exec),
        None => explore_zones(timed, start, limits, exec),
    }
}

/// A node of the explored graph: its model state and its out-edges, each
/// the target and whether time advances along it.
struct Graph<K> {
    keys: BTreeMap<K, usize>,
    out: Vec<Vec<(usize, bool)>>,
    transitions: usize,
}

impl<K: Ord> Graph<K> {
    fn new() -> Self {
        Self {
            keys: BTreeMap::new(),
            out: Vec::new(),
            transitions: 0,
        }
    }

    /// The node of `key`, and whether it is new; the inner `Err` past
    /// `max_states`. A new node is admitted against the route first.
    fn node(
        &mut self,
        key: K,
        limits: &ExplorationLimits,
        exec: &EvalContext<'_>,
    ) -> Result<Result<(usize, bool), Closure>, ExploreStop> {
        if let Some(&node) = self.keys.get(&key) {
            return Ok(Ok((node, false)));
        }
        let node = self.out.len();
        if node >= limits.max_states {
            return Ok(Err(Closure::Stopped {
                states: true,
                count: widen(node + 1),
            }));
        }
        growth(&mut self.out, 1, exec).map_err(|stop| kernel(exec, stop, ExploreStop::Graph))?;
        self.keys.insert(key, node);
        self.out.push(Vec::new());
        Ok(Ok((node, true)))
    }

    /// Record an edge; the inner `Err` past `max_transitions`.
    fn edge(
        &mut self,
        from: usize,
        to: usize,
        advances: bool,
        limits: &ExplorationLimits,
        exec: &EvalContext<'_>,
    ) -> Result<Result<(), Closure>, ExploreStop> {
        self.transitions += 1;
        if self.transitions > limits.max_transitions {
            return Ok(Err(Closure::Stopped {
                states: false,
                count: widen(self.transitions),
            }));
        }
        let leaving = self.out.get_mut(from).ok_or(ExploreStop::Graph)?;
        growth(leaving, 1, exec).map_err(|stop| kernel(exec, stop, ExploreStop::Graph))?;
        leaving.push((to, advances));
        Ok(Ok(()))
    }

    /// Whether some cycle passes through an edge along which time advances:
    /// one whose ends lie in one strongly connected component.
    #[implements("FR-237-AC-17")]
    fn advancing_cycle(&self, exec: &EvalContext<'_>) -> Result<bool, ExploreStop> {
        self.advancing_cycle_with(exec, &mut |_| poll(exec))
    }

    fn advancing_cycle_with(
        &self,
        exec: &EvalContext<'_>,
        visit: &mut impl FnMut(crate::certificate::scc::ComponentPass) -> Result<(), ExploreStop>,
    ) -> Result<bool, ExploreStop> {
        poll(exec)?;
        let grow = |stop| kernel(exec, stop, ExploreStop::Graph);
        let count = self.out.len();
        let mut edges: Vec<Vec<usize>> = Vec::new();
        let mut reverse: Vec<Vec<usize>> = Vec::new();
        growth(&mut edges, count, exec).map_err(grow)?;
        growth(&mut reverse, count, exec).map_err(grow)?;
        edges.resize_with(count, Vec::new);
        reverse.resize_with(count, Vec::new);
        for (from, leaving) in self.out.iter().enumerate() {
            poll(exec)?;
            for &(to, _) in leaving {
                poll(exec)?;
                let predecessors = reverse.get_mut(to).ok_or(ExploreStop::Graph)?;
                growth(predecessors, 1, exec).map_err(grow)?;
                predecessors.push(from);
                growth(&mut edges[from], 1, exec).map_err(grow)?;
                edges[from].push(to);
            }
        }
        let found = crate::certificate::scc::ordered_components(
            &edges,
            &reverse,
            None,
            visit,
            || ExploreStop::Graph,
        )?;
        let mut component: Vec<usize> = Vec::new();
        growth(&mut component, count, exec).map_err(grow)?;
        component.resize(count, usize::MAX);
        for (index, members) in found.iter().enumerate() {
            for &member in members {
                poll(exec)?;
                *component.get_mut(member).ok_or(ExploreStop::Graph)? = index;
            }
        }
        for (from, leaving) in self.out.iter().enumerate() {
            poll(exec)?;
            for &(to, advances) in leaving {
                poll(exec)?;
                if advances && component[from] == component[to] {
                    return Ok(true);
                }
            }
        }
        poll(exec)?;
        Ok(false)
    }
}

#[implements("FR-237-AC-17")]
fn poll(exec: &EvalContext<'_>) -> Result<(), ExploreStop> {
    exec.poll().map_err(ExploreStop::Stopped)
}

pub(crate) fn widen(value: usize) -> u64 {
    u64::try_from(value).unwrap_or(u64::MAX)
}

fn key_of(
    timed: &TimedSystem<'_, '_>,
    state: &ModelSimState,
    exec: &EvalContext<'_>,
) -> Result<Vec<u8>, ExploreStop> {
    timed
        .system()
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            exec,
        )
        .map(|(bytes, _)| bytes)
        .map_err(|error| key_stop(exec, error))
}

/// Under a tick source: explicit timed states.
#[implements("FR-237-AC-17")]
fn explore_ticks(
    timed: &TimedSystem<'_, '_>,
    start: &TimedState,
    limits: &ExplorationLimits,
    exec: &mut EvalContext<'_>,
) -> Result<Closure, ExploreStop> {
    let identity = |state: &TimedState, exec: &EvalContext<'_>| {
        timed
            .state_key(state, exec)
            .map(|key| key.as_bytes().to_vec())
            .map_err(|error| model_key_stop(exec, error))
    };
    let mut graph = Graph::new();
    let mut stack = Vec::new();
    growth(&mut stack, 1, &*exec).map_err(|stop| kernel(exec, stop, ExploreStop::Graph))?;
    stack.push(start.clone());
    if let Err(stopped) = graph.node(identity(start, exec)?, limits, exec)? {
        return Ok(stopped);
    }
    while let Some(state) = stack.pop() {
        poll(exec)?;
        let (from, _) = match graph.node(identity(&state, exec)?, limits, exec)? {
            Ok(found) => found,
            Err(stopped) => return Ok(stopped),
        };
        let steps = timed
            .steps(&state, exec)
            .map_err(|error| timed_stop(exec, error))?;
        if steps.is_empty() {
            // A terminal state's stutter step is a tick (FR-231).
            return Ok(Closure::Divergent);
        }
        for (step, next) in steps {
            poll(exec)?;
            let ticks = timed
                .tick_of(step.operation())
                .is_some_and(super::exact_ops::is_positive);
            let (to, new) = match graph.node(identity(&next, exec)?, limits, exec)? {
                Ok(found) => found,
                Err(stopped) => return Ok(stopped),
            };
            if let Err(stopped) = graph.edge(from, to, ticks, limits, exec)? {
                return Ok(stopped);
            }
            if new {
                growth(&mut stack, 1, &*exec)
                    .map_err(|stop| kernel(exec, stop, ExploreStop::Graph))?;
                stack.push(next);
            }
        }
    }
    Ok(if graph.advancing_cycle(exec)? {
        Closure::Divergent
    } else {
        Closure::Locked
    })
}

/// The scale of a dense exploration: one factor that makes every constant
/// of the model and every clock value of `start` an integer, and each
/// clock's largest scaled constant.
struct Scale {
    factor: Integer,
    /// One per clock place, then `z`'s.
    max: Vec<Option<Integer>>,
}

impl Scale {
    #[implements("FR-237-AC-4")]
    fn of(
        timed: &TimedSystem<'_, '_>,
        start: &TimedState,
        exec: &EvalContext<'_>,
    ) -> Result<Self, Stop> {
        let constants = model_constants(timed);
        // lcm(f, d) = f * den(f / d): the reduced denominator of f / d is
        // d / gcd(f, d).
        let mut factor = Integer::one();
        for value in constants.iter().copied().chain(start.clocks().values()) {
            exec.bounds().poll()?;
            let step = ratio(&factor, value.denominator(), exec)?;
            factor = super::exact_ops::integer(
                filament_exact::IntegerArithmetic::Multiply(&factor, step.denominator()),
                exec,
            )?;
        }
        let mut scaled_max: Option<Integer> = None;
        for value in constants.iter().copied().chain(start.clocks().values()) {
            let candidate = scaled(value, &factor, exec)?;
            scaled_max = Some(match scaled_max {
                Some(held)
                    if order(&whole(&held, exec)?, &whole(&candidate, exec)?, exec)?.is_ge() =>
                {
                    held
                }
                _ => candidate,
            });
        }
        let scaled_max = scaled_max.unwrap_or_else(Integer::zero);
        let mut max = Vec::new();
        growth(&mut max, timed.places().len() + 1, exec)?;
        for _ in timed.places() {
            max.push(Some(copy_integer(&scaled_max, exec)?));
        }
        // `z` is compared with 1 only.
        max.push(Some(copy_integer(&factor, exec)?));
        Ok(Self { factor, max })
    }
}

/// `value` in units of `1 / factor`, which `factor` makes exact.
fn scaled(value: &Rational, factor: &Integer, exec: &EvalContext<'_>) -> Result<Integer, Stop> {
    let product = rational(
        RationalArithmetic::Multiply(value, &whole(factor, exec)?),
        exec,
    )?;
    copy_integer(product.numerator(), exec)
}

/// Intersect `zone` with `constraints`, place `p` the zone's clock `p + 1`.
fn constrain(
    zone: &mut Zone,
    constraints: &[PlaceConstraint],
    factor: &Integer,
    exec: &EvalContext<'_>,
) -> Result<(), ZoneError> {
    for constraint in constraints {
        let clock = constraint.place() + 1;
        let bound = scaled(constraint.bound(), factor, exec)?;
        let below =
            super::exact_ops::integer(filament_exact::IntegerArithmetic::Negate(&bound), exec)?;
        match constraint.op() {
            ClockOp::Less => zone.constrain(clock, 0, &bound, true, exec)?,
            ClockOp::LessOrEqual => zone.constrain(clock, 0, &bound, false, exec)?,
            ClockOp::Equal => {
                zone.constrain(clock, 0, &bound, false, exec)?;
                zone.constrain(0, clock, &below, false, exec)?;
            }
            ClockOp::GreaterOrEqual => zone.constrain(0, clock, &below, false, exec)?,
            ClockOp::Greater => zone.constrain(0, clock, &below, true, exec)?,
        }
    }
    Ok(())
}

/// Under a dense source: zones with the `z` clock.
#[implements("FR-237-AC-17")]
fn explore_zones(
    timed: &TimedSystem<'_, '_>,
    start: &TimedState,
    limits: &ExplorationLimits,
    exec: &mut EvalContext<'_>,
) -> Result<Closure, ExploreStop> {
    let scale =
        Scale::of(timed, start, exec).map_err(|stop| kernel(exec, stop, ExploreStop::Zone))?;
    let factor = &scale.factor;
    let z = timed.places().len() + 1;
    // Let time pass at `state` within its invariants, then extrapolate.
    let settle = |state: &ModelSimState,
                  zone: &mut Zone,
                  exec: &mut EvalContext<'_>|
     -> Result<(), ExploreStop> {
        let invariants = timed
            .invariants(state, exec)
            .map_err(|error| timed_stop(exec, error))?;
        constrain(zone, &invariants, factor, exec).map_err(|error| zone_stop(exec, error))?;
        if !timed
            .is_urgent(state, exec)
            .map_err(|error| timed_stop(exec, error))?
        {
            zone.up();
            constrain(zone, &invariants, factor, exec).map_err(|error| zone_stop(exec, error))?;
        }
        zone.extrapolate(&scale.max, &*exec)
            .map_err(|error| zone_stop(exec, error))?;
        Ok(())
    };
    // The point zone of `start`'s clocks, `z` at 0.
    let mut zone = Zone::zero(z + 1, &*exec).map_err(|error| zone_stop(exec, error))?;
    for (place, value) in start.clocks().values().iter().enumerate() {
        let value =
            scaled(value, factor, exec).map_err(|stop| kernel(exec, stop, ExploreStop::Zone))?;
        zone.reset(place + 1, &value, &*exec)
            .map_err(|error| zone_stop(exec, error))?;
    }
    settle(start.discrete(), &mut zone, exec)?;
    let mut graph: Graph<(Vec<u8>, Zone)> = Graph::new();
    let mut nodes: Vec<(ModelSimState, Zone)> = Vec::new();
    let keyed = zone.copy(&*exec).map_err(|error| zone_stop(exec, error))?;
    match graph.node(
        (key_of(timed, start.discrete(), exec)?, keyed),
        limits,
        exec,
    )? {
        Ok(_) => {
            growth(&mut nodes, 1, &*exec).map_err(|stop| kernel(exec, stop, ExploreStop::Graph))?;
            nodes.push((start.discrete().clone(), zone));
        }
        Err(stopped) => return Ok(stopped),
    }
    let mut next = 0;
    while let Some((state, zone)) = nodes.get(next) {
        poll(exec)?;
        let state = state.clone();
        let zone = zone.copy(&*exec).map_err(|error| zone_stop(exec, error))?;
        let from = next;
        next += 1;
        if timed
            .is_quiescent(&state, exec)
            .map_err(|error| timed_stop(exec, error))?
        {
            return Ok(Closure::Divergent);
        }
        let mut targets: Vec<(ModelSimState, Zone, bool)> = Vec::new();
        let steps = timed
            .guarded_steps(&state, exec)
            .map_err(|error| timed_stop(exec, error))?;
        for step in steps {
            poll(exec)?;
            let target = timed
                .invariants(step.post(), exec)
                .map_err(|error| timed_stop(exec, error))?;
            for part in step.parts() {
                poll(exec)?;
                let mut after = zone.copy(&*exec).map_err(|error| zone_stop(exec, error))?;
                constrain(&mut after, part, factor, exec)
                    .map_err(|error| zone_stop(exec, error))?;
                if after.is_empty() {
                    continue;
                }
                let mut carries = Vec::new();
                growth(&mut carries, step.carries().len(), &*exec)
                    .map_err(|stop| kernel(exec, stop, ExploreStop::Zone))?;
                for (target, source) in step.carries() {
                    carries.push((target + 1, source + 1));
                }
                let mut resets = Vec::new();
                growth(&mut resets, step.resets().len(), &*exec)
                    .map_err(|stop| kernel(exec, stop, ExploreStop::Zone))?;
                for (place, value) in step.resets() {
                    let value = scaled(value, factor, exec)
                        .map_err(|stop| kernel(exec, stop, ExploreStop::Zone))?;
                    resets.push((place + 1, value));
                }
                after
                    .assign_clocks(&carries, &resets, &*exec)
                    .map_err(|error| zone_stop(exec, error))?;
                constrain(&mut after, &target, factor, exec)
                    .map_err(|error| zone_stop(exec, error))?;
                if after.is_empty() {
                    continue;
                }
                settle(step.post(), &mut after, exec)?;
                growth(&mut targets, 1, &*exec)
                    .map_err(|stop| kernel(exec, stop, ExploreStop::Graph))?;
                targets.push((step.post().clone(), after, false));
            }
        }
        // The silent step that resets `z` once a unit of time has passed.
        let mut reset = zone.copy(&*exec).map_err(|error| zone_stop(exec, error))?;
        let unit =
            super::exact_ops::integer(filament_exact::IntegerArithmetic::Negate(factor), &*exec)
                .map_err(|stop| kernel(exec, stop, ExploreStop::Zone))?;
        reset
            .constrain(0, z, &unit, false, &*exec)
            .map_err(|error| zone_stop(exec, error))?;
        if !reset.is_empty() {
            reset
                .reset(z, &Integer::zero(), &*exec)
                .map_err(|error| zone_stop(exec, error))?;
            settle(&state, &mut reset, exec)?;
            growth(&mut targets, 1, &*exec)
                .map_err(|stop| kernel(exec, stop, ExploreStop::Graph))?;
            targets.push((state.clone(), reset, true));
        }
        for (target, after, advances) in targets {
            poll(exec)?;
            if after.is_empty() {
                continue;
            }
            let keyed = after.copy(&*exec).map_err(|error| zone_stop(exec, error))?;
            let (to, new) =
                match graph.node((key_of(timed, &target, exec)?, keyed), limits, exec)? {
                    Ok(found) => found,
                    Err(stopped) => return Ok(stopped),
                };
            if let Err(stopped) = graph.edge(from, to, advances, limits, exec)? {
                return Ok(stopped);
            }
            if new {
                growth(&mut nodes, 1, &*exec)
                    .map_err(|stop| kernel(exec, stop, ExploreStop::Graph))?;
                nodes.push((target, after));
            }
        }
    }
    Ok(if graph.advancing_cycle(exec)? {
        Closure::Divergent
    } else {
        Closure::Locked
    })
}

#[cfg(test)]
mod cancellation_tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};

    use ix_trace_rs::trace;

    use super::{poll, ExploreStop, Graph};
    use crate::exec_fixture::Root;
    use filament_exact::{Cancel, CancelCause};
    use fsl_foundation::stop_record::StopCause;

    #[test]
    #[trace("FR-237-AC-17")]
    fn graph_scan_preserves_each_original_preexisting_cause() {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let other = match cause {
                CancelCause::Requested => CancelCause::Deadline,
                CancelCause::Deadline => CancelCause::Requested,
            };
            cancel.cancel(other);
            let root = Root::with_cancel(&cancel);
            let exec = root.ctx();
            let graph: Graph<usize> = Graph::new();
            assert!(
                matches!(graph.advancing_cycle(&exec), Err(ExploreStop::Stopped(found)) if found.cause == StopCause::from(cause))
            );
            assert_eq!(cancel.tripped(), Some(cause));
        }
    }

    #[test]
    #[trace("FR-237-AC-17")]
    fn graph_scan_observes_the_original_handle_during_traversal() {
        use crate::certificate::scc::ComponentPass;

        let mut graph = Graph::<usize>::new();
        graph.out = vec![vec![(1, true)], vec![(0, false)]];
        let control = Cancel::new();
        let root = Root::with_cancel(&control);
        assert!(matches!(graph.advancing_cycle(&root.ctx()), Ok(true)));

        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let root = Root::with_cancel(&cancel);
            let exec = root.ctx();
            let mut ordered = false;
            let outcome = graph.advancing_cycle_with(&exec, &mut |visit| {
                match visit {
                    ComponentPass::Order => ordered = true,
                    ComponentPass::Assign if cancel.cause().is_none() => {
                        assert!(ordered, "the finishing-order traversal already made progress");
                        cancel.cancel(cause);
                    }
                    ComponentPass::Assign => {}
                }
                poll(&exec)
            });
            assert!(matches!(outcome, Err(ExploreStop::Stopped(found))
                if found.cause == StopCause::from(cause)));
            assert_eq!(cancel.cause(), Some(cause));
        }
    }
}
