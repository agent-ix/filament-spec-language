// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-245 over the time-lock-freedom item's divergence part (FR-244).
//!
//! Each node's witness is checked as `admitted` is, from the node's own
//! zone: its path follows valid edges and ends at a quiescent node, a
//! terminal one under a tick source, or a cycle with recurrent progress along
//! its whole laps. A path shows that some valuation of a node diverges; the item
//! needs every valuation to. So the checker also computes, by its own
//! fixpoint over the model states the certificate reaches, the valuations
//! of each state with a time-divergent continuation, and requires every
//! node's zone to lie within them.
//!
//! Under a dense source the fixpoint reads a divergence clock `z`:
//! `νY. μX.` the valuations of a quiescent state, those from which a delay
//! makes `z` reach 1 and, with `z` reset, lie in `Y`, and those from which
//! a delay and a step reach `X`. Under a tick source, `X` holds a terminal
//! state's valuations, whose stutter ticks, and the predecessors by a tick
//! step of `Y` and by any other step of `X`. A move to a model state no
//! node reaches is left out, which can only shrink the sets. Each round is
//! counted against `max_certificate_edges`.
//!
//! Every zone operation and every copy is admitted against the check's
//! route, and each list is reserved before it grows.

use fsl_eval::simulation::StateKeyMap;
use ix_trace_rs::implements;

use filament_exact::{Integer, IntegerArithmetic, Rational};
use fsl_eval::simulation::model::{GuardedStep, PlaceConstraint};

use super::{
    at_node, malformed, reject, CertificateMember, CertificateRule, Checker, DivergenceWitness,
    Step,
};
use crate::certificate::exact_ops;
use crate::certificate::zone::{Zone, ZoneError};

/// A union of zones.
#[derive(Default)]
struct Federation(Vec<Zone>);

impl Federation {
    /// A copy of the union, each zone admitted against the route.
    fn copy(&self, exec: &(impl exact_ops::Route + ?Sized)) -> Result<Self, ZoneError> {
        Ok(Self(copy_zones(&self.0, exec)?))
    }

    /// Whether the union holds every valuation of `zone`.
    fn covers(
        &self,
        zone: &Zone,
        exec: &(impl exact_ops::Route + ?Sized),
    ) -> Result<bool, ZoneError> {
        let mut rest = Vec::new();
        exact_ops::growth(&mut rest, 1, exec)?;
        rest.push(zone.copy(exec)?);
        for held in &self.0 {
            let mut next = Vec::new();
            for piece in &rest {
                let pieces = piece.minus(held, exec)?;
                exact_ops::growth(&mut next, pieces.len(), exec)?;
                next.extend(pieces);
            }
            rest = next;
            if rest.is_empty() {
                return Ok(true);
            }
        }
        Ok(rest.is_empty())
    }

    /// Add `zone`; whether the union grew.
    fn add(
        &mut self,
        zone: Zone,
        exec: &(impl exact_ops::Route + ?Sized),
    ) -> Result<bool, ZoneError> {
        if zone.is_empty() || self.covers(&zone, exec)? {
            return Ok(false);
        }
        let mut kept = Vec::new();
        exact_ops::growth(&mut kept, self.0.len().saturating_add(1), exec)?;
        for held in self.0.drain(..) {
            if !zone.includes(&held)? {
                kept.push(held);
            }
        }
        kept.push(zone);
        self.0 = kept;
        Ok(true)
    }

    /// Whether the union covers every zone of `other`.
    fn covers_all(
        &self,
        other: &Self,
        exec: &(impl exact_ops::Route + ?Sized),
    ) -> Result<bool, ZoneError> {
        for zone in &other.0 {
            if !self.covers(zone, exec)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

/// A copy of each of `zones`, admitted against the route.
fn copy_zones(
    zones: &[Zone],
    exec: &(impl exact_ops::Route + ?Sized),
) -> Result<Vec<Zone>, ZoneError> {
    let mut copied = Vec::new();
    exact_ops::growth(&mut copied, zones.len(), exec)?;
    for zone in zones {
        copied.push(zone.copy(exec)?);
    }
    Ok(copied)
}

/// `-value`.
fn negated(
    value: &Integer,
    exec: &(impl exact_ops::Route + ?Sized),
) -> Result<Integer, filament_exact::Stop> {
    exact_ops::integer(IntegerArithmetic::Negate(value), exec)
}

/// One step of a model state, as the fixpoint reads it.
struct Move {
    to: usize,
    part: Vec<PlaceConstraint>,
    resets: Vec<(usize, Rational)>,
    carries: Vec<(usize, usize)>,
    target: Vec<PlaceConstraint>,
    tick: bool,
}

/// A model state the certificate reaches.
struct Place {
    invariants: Vec<PlaceConstraint>,
    elapses: bool,
    /// A behaviour may idle here forever.
    idles: bool,
    moves: Vec<Move>,
}

impl<O> Checker<'_, '_, '_, '_, O> {
    /// FR-244's divergence part, each node's zone within the exact
    /// divergent valuations of its state.
    pub(super) fn divergence_part(&self) -> Step<(), O> {
        let exec = self.exec;
        let Some(witnesses) = &self.certificate.divergence else {
            return malformed(CertificateMember::Divergence);
        };
        let divergent = self.divergent_valuations()?;
        for node in 0..self.certificate.nodes.len() {
            self.poll()?;
            let Some(state) = &self.states[node] else {
                continue;
            };
            let fails = || reject(CertificateRule::WitnessFails, at_node(node));
            let Some(witness) = witnesses.get(node) else {
                return fails();
            };
            let mut zone = self.certificate.nodes[node].zone.copy(exec)?;
            self.constrain(&mut zone, &self.invariants(state)?)?;
            if witness.start != node || self.witness_ends(witness, zone.copy(exec)?)?.is_err() {
                return fails();
            }
            let state_key = self.state_key(state)?;
            let point = if self.timed.tick_period().is_none() {
                with_z(&zone, exec)?
            } else {
                zone
            };
            let holds = match divergent.get(&state_key) {
                Some(held) => held.covers(&point, exec)?,
                None => false,
            };
            if !holds {
                return fails();
            }
        }
        Ok(())
    }

    /// Whether `witness`, from the valuations `zone` of its start, follows
    /// valid edges to a divergent target: `Err` with the node it fails at.
    #[implements("FR-245-AC-2", "FSpec-FR-418-AC-5")]
    pub(super) fn witness_ends(
        &self,
        witness: &DivergenceWitness,
        mut zone: Zone,
    ) -> Step<Result<(), usize>, O> {
        let mut at = witness.start;
        for &index in &witness.path {
            let edge = &self.certificate.edges[index];
            if edge.from != at || self.covers[index].is_none() {
                return Ok(Err(at));
            }
            zone = self.post(index, &zone, true)?;
            at = edge.to;
            if zone.is_empty() {
                return Ok(Err(at));
            }
        }
        let holds = match &witness.target {
            super::DivergentTarget::Quiescent(node) => {
                *node == at && self.timed.tick_period().is_none() && self.idles(at)?
            }
            super::DivergentTarget::Terminal(node) => {
                *node == at && self.timed.tick_period().is_some() && self.idles(at)?
            }
            super::DivergentTarget::Cycle(cycle) => {
                self.advancing_cycle(at, cycle)? && self.recurrent_cycle(cycle, &zone)?
            }
        };
        Ok(if holds { Ok(()) } else { Err(at) })
    }

    /// At a cycle boundary, recurrent progress is a greatest fixed point of
    /// finite, nonempty sequences of whole laps. A fresh observer measures
    /// their total delay; it is reset only after at least one scaled unit.
    /// Neither idling without a lap nor an escape outside the named cycle
    /// can satisfy this obligation.
    #[implements("FR-245-AC-2")]
    pub(super) fn recurrent_cycle(&self, cycle: &[usize], reached: &Zone) -> Step<bool, O> {
        let exec = self.exec;
        if self.timed.tick_period().is_some() {
            return self.repeats(cycle, reached);
        }
        let Some(&first) = cycle.first() else {
            return Ok(false);
        };
        let start = self.state(self.certificate.edges[first].from)?;
        let invariants = self.invariants(start)?;
        let observer = self.dim();
        let unit = negated(&self.certificate.scale, exec)?;
        let mut universe = Zone::universe(observer, exec)?;
        self.constrain(&mut universe, &invariants)?;
        let mut outer = Federation(Vec::new());
        exact_ops::growth(&mut outer.0, 1, exec)?;
        outer.0.push(universe);
        loop {
            self.read_edges(1)?;
            // Reset only the observer at the recurrent boundary. Model
            // valuations stay in outer and may drift on every lap.
            let mut goals = Vec::new();
            exact_ops::growth(&mut goals, outer.0.len(), exec)?;
            for zone in &outer.0 {
                self.read_edges(1)?;
                let mut goal = super::extend_with_zero_observer(zone, exec)?;
                goal.free(observer, exec)?;
                goal.constrain(0, observer, &unit, false, exec)?;
                goals.push(goal);
            }
            let mut inner = Federation::default();
            let mut frontier = goals;
            loop {
                self.read_edges(1)?;
                let mut next = Vec::new();
                for mut back in frontier {
                    self.read_edges(u64::try_from(cycle.len()).unwrap_or(u64::MAX))?;
                    for &edge in cycle.iter().rev() {
                        back = self.pre(edge, &back)?;
                        if back.is_empty() {
                            break;
                        }
                    }
                    self.constrain(&mut back, &invariants)?;
                    if self.elapses(start)? && !back.is_empty() {
                        back.down(exec)?;
                        self.constrain(&mut back, &invariants)?;
                    }
                    self.read_edges(u64::try_from(inner.0.len()).unwrap_or(u64::MAX))?;
                    if inner.add(back.copy(exec)?, exec)? {
                        exact_ops::growth(&mut next, 1, exec)?;
                        next.push(back);
                    }
                }
                if next.is_empty() {
                    break;
                }
                frontier = next;
            }
            let mut held = Federation::default();
            for mut zone in inner.0 {
                self.read_edges(1)?;
                zone.constrain(observer, 0, &Integer::zero(), false, exec)?;
                zone.constrain(0, observer, &Integer::zero(), false, exec)?;
                if zone.is_empty() {
                    continue;
                }
                let mut projected = Zone::universe(observer, exec)?;
                for i in 0..observer {
                    for j in 0..observer {
                        if let Some((value, strict)) = zone.bound(i, j, exec)? {
                            projected.constrain(i, j, &value, strict, exec)?;
                        }
                    }
                }
                held.add(projected, exec)?;
            }
            self.read_edges(
                u64::try_from(held.0.len().saturating_mul(outer.0.len())).unwrap_or(u64::MAX),
            )?;
            if held.covers_all(&outer, exec)? {
                for zone in held.0 {
                    let mut common = zone;
                    super::intersect(&mut common, reached, exec)?;
                    if !common.is_empty() {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            outer = held;
        }
    }

    /// The model states the certificate reaches, each once, by state key,
    /// and the index of each key.
    fn reached_states(&self) -> Step<(StateKeyMap<usize>, Vec<usize>), O> {
        let exec = self.exec;
        let mut index: StateKeyMap<usize> = StateKeyMap::default();
        let mut nodes = Vec::new();
        for (node, state) in self.states.iter().enumerate() {
            let Some(state) = state else {
                continue;
            };
            let state_key = self.state_key(state)?;
            if !index.contains_key(&state_key) {
                exact_ops::growth(&mut nodes, 1, exec)?;
                index.insert(state_key, nodes.len());
                nodes.push(node);
            }
        }
        Ok((index, nodes))
    }

    /// The valuations of each model state the certificate reaches with a
    /// time-divergent continuation, by the state's state key; under a dense
    /// source over the clock places and `z`.
    fn divergent_valuations(&self) -> Step<StateKeyMap<Federation>, O> {
        let exec = self.exec;
        let dense = self.timed.tick_period().is_none();
        let (index, nodes) = self.reached_states()?;
        let mut places = Vec::new();
        exact_ops::growth(&mut places, nodes.len(), exec)?;
        let mut moves_count = 0_u64;
        for &node in &nodes {
            let Some(state) = &self.states[node] else {
                continue;
            };
            let mut moves = Vec::new();
            for step in self.steps_at(state)? {
                let Some(&to) = index.get(&self.state_key(step.post())?) else {
                    continue;
                };
                let target = self.invariants(step.post())?;
                let tick = self.ticks_step(&step);
                exact_ops::growth(&mut moves, step.parts().len(), exec)?;
                for part in step.parts() {
                    let mut resets = Vec::new();
                    exact_ops::growth(&mut resets, step.resets().len(), exec)?;
                    for (clock, value) in step.resets() {
                        resets.push((*clock, exact_ops::copy_rational(value, exec)?));
                    }
                    let mut carries = Vec::new();
                    exact_ops::growth(&mut carries, step.carries().len(), exec)?;
                    carries.extend_from_slice(step.carries());
                    moves.push(Move {
                        to,
                        part: exact_ops::copy_place_constraints(part, exec)?,
                        resets,
                        carries,
                        target: exact_ops::copy_place_constraints(&target, exec)?,
                        tick,
                    });
                }
            }
            moves_count =
                moves_count.saturating_add(u64::try_from(moves.len()).unwrap_or(u64::MAX));
            let idles = match self.timed.tick_period() {
                Some(_) => self.steps_at(state)?.is_empty(),
                None => {
                    self.exec
                        .eval(|ctx| self.timed.is_quiescent(state, ctx))
                        .map_err(|stop| super::timed_halt(stop, self.exec))?
                        && self.elapses(state)?
                }
            };
            places.push(Place {
                invariants: self.invariants(state)?,
                elapses: self.elapses(state)?,
                idles,
                moves,
            });
        }
        let dim = self.timed.places().len() + 1 + usize::from(dense);
        let z = dim - 1;
        let unit = negated(&self.certificate.scale, exec)?;
        let within = |place: &Place| -> Step<Zone, O> {
            let mut zone = Zone::universe(dim, exec)?;
            self.constrain(&mut zone, &place.invariants)?;
            Ok(zone)
        };
        let before = |place: &Place, mut zone: Zone| -> Step<Zone, O> {
            self.constrain(&mut zone, &place.invariants)?;
            if place.elapses && !zone.is_empty() {
                zone.down(exec)?;
                self.constrain(&mut zone, &place.invariants)?;
            }
            Ok(zone)
        };
        let pre = |step: &Move, zone: &Zone| -> Step<Zone, O> {
            let mut zone = zone.copy(exec)?;
            self.constrain(&mut zone, &step.target)?;
            let mut carries = Vec::new();
            exact_ops::growth(&mut carries, step.carries.len(), exec)?;
            carries.extend(
                step.carries
                    .iter()
                    .map(|(target, source)| (target + 1, source + 1)),
            );
            let mut resets = Vec::new();
            exact_ops::growth(&mut resets, step.resets.len(), exec)?;
            for (clock, value) in &step.resets {
                resets.push((clock + 1, self.scaled(value)?));
            }
            zone = zone.preimage_clocks(&carries, &resets, exec)?;
            self.constrain(&mut zone, &step.part)?;
            Ok(zone)
        };
        let mut outer: Vec<Federation> = Vec::new();
        exact_ops::growth(&mut outer, places.len(), exec)?;
        for place in &places {
            let zone = within(place)?;
            let mut federation = Federation::default();
            exact_ops::growth(&mut federation.0, 1, exec)?;
            federation.0.push(zone);
            outer.push(federation);
        }
        loop {
            self.read_edges(moves_count.max(1))?;
            let mut inner: Vec<Federation> = Vec::new();
            exact_ops::growth(&mut inner, places.len(), exec)?;
            inner.resize_with(places.len(), Federation::default);
            for (at, place) in places.iter().enumerate() {
                if place.idles {
                    inner[at].add(within(place)?, exec)?;
                }
                if dense {
                    for zone in &outer[at].0 {
                        let mut reset = zone.copy(exec)?;
                        reset.constrain(z, 0, &Integer::zero(), false, exec)?;
                        reset.free(z, exec)?;
                        reset.constrain(0, z, &unit, false, exec)?;
                        inner[at].add(before(place, reset)?, exec)?;
                    }
                }
            }
            loop {
                self.read_edges(moves_count.max(1))?;
                let mut grew = false;
                for (at, place) in places.iter().enumerate() {
                    for step in &place.moves {
                        let source = if !dense && step.tick {
                            outer[step.to].copy(exec)?
                        } else {
                            inner[step.to].copy(exec)?
                        };
                        for zone in source.0 {
                            let back = before(place, pre(step, &zone)?)?;
                            grew |= inner[at].add(back, exec)?;
                        }
                    }
                }
                if !grew {
                    break;
                }
            }
            let mut stable = true;
            for (held, earlier) in inner.iter().zip(&outer) {
                stable &= held.covers_all(earlier, exec)?;
            }
            outer = inner;
            if stable {
                break;
            }
        }
        let mut divergent = StateKeyMap::default();
        for (node, federation) in nodes.into_iter().zip(outer) {
            if let Some(state) = &self.states[node] {
                divergent.insert(self.state_key(state)?, federation);
            }
        }
        Ok(divergent)
    }

    /// Whether `step` is a tick source's tick operation: its tick is
    /// positive, and a rational's denominator is positive.
    fn ticks_step(&self, step: &GuardedStep) -> bool {
        self.timed
            .tick_of(step.operation())
            .is_some_and(exact_ops::is_positive)
    }
}

/// `zone` with one more clock, `z`, at 0.
fn with_z(zone: &Zone, exec: &(impl exact_ops::Route + ?Sized)) -> Result<Zone, ZoneError> {
    let dim = zone.dim();
    let wide = dim + 1;
    let mut bounds = Vec::new();
    exact_ops::growth(&mut bounds, wide.saturating_mul(wide), exec)?;
    for i in 0..wide {
        for j in 0..wide {
            // `z` reads as the reference clock.
            let (ri, rj) = (if i == dim { 0 } else { i }, if j == dim { 0 } else { j });
            bounds.push(if ri == rj {
                Some((Integer::zero(), false))
            } else {
                zone.bound(ri, rj, exec)?
            });
        }
    }
    Zone::from_matrix(wide, bounds, exec)
}
