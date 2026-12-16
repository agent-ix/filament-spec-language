// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dense continuation search for the producer's native negation automata.

use filament_checked::model::task::ClockOp;
use filament_exact::Integer;
use fsl_engine_kernel::zone_check::dbm::{Bound, ConstraintEffect, Dbm};
use fsl_eval::automaton::{
    fund_plan_matrix, plan_clock_bound, AutomatonError, Letter, PolicyStateError, StateId,
    TimedClaim,
};
use fsl_eval::simulation::model::{plan_zone::JointClockZone, PlaceConstraint, PlanRegionFailure};

use super::timed_regions::PlanZones;

type Stop = PlanRegionFailure;

struct Prefix<'a> {
    region: &'a Dbm,
    resets: &'a [usize],
    cut: usize,
}

impl Prefix<'_> {
    fn basis(&self, clock: usize) -> usize {
        clock
            .checked_sub(1)
            .and_then(|slot| self.resets.get(slot))
            .copied()
            .unwrap_or(self.cut)
    }
}

fn broken() -> Stop {
    AutomatonError::Invariant {
        invariant: "native-plan-idle-product-retains-exact-clock-bounds",
    }
    .into()
}

fn matrix(owner: &mut PlanZones<'_, '_>, dim: usize) -> Result<Dbm, Stop> {
    let mut storage = Vec::new();
    owner.reserve(&mut storage, dim.checked_mul(dim).ok_or_else(broken)?)?;
    Dbm::admitted_universe(dim, storage).ok_or_else(broken)
}

fn narrow(
    owner: &mut PlanZones<'_, '_>,
    zone: &mut Dbm,
    left: usize,
    right: usize,
    bound: &Bound,
) -> Result<(), Stop> {
    let effect = zone
        .constraint_effect(left, right, bound)
        .map_err(|_| broken())?;
    match effect {
        ConstraintEffect::Implied => {}
        ConstraintEffect::Empty | ConstraintEffect::Tightens => {
            let dim = zone.dim();
            owner.visit_units(
                dim.checked_mul(dim)
                    .and_then(|cells| cells.checked_mul(2))
                    .ok_or_else(broken)?,
            )?;
            let owned = owner.copy_bound(bound)?;
            zone.constrain(left, right, owned).map_err(|_| broken())?;
        }
    }
    Ok(())
}

fn limit(
    owner: &mut PlanZones<'_, '_>,
    zone: &mut Dbm,
    left: usize,
    right: usize,
    value: Integer,
    strict: bool,
) -> Result<(), Stop> {
    let bytes = usize::try_from(value.magnitude_bits().div_ceil(64).saturating_mul(8))
        .map_err(|_| PolicyStateError::Invalid)?;
    fund_plan_matrix(owner.system, |admission, _| {
        admission.integer(&value)?;
        admission.reserve(bytes)
    })?
    .map_err(|_| PolicyStateError::Invalid)?;
    narrow(
        owner,
        zone,
        left,
        right,
        &Bound::Finite {
            value: value.as_big().clone(),
            strict,
        },
    )
}

/// Carry exact constraints in both directions of the affine reset-origin map.
fn at_cut(owner: &mut PlanZones<'_, '_>, prefix: &Prefix<'_>) -> Result<Dbm, Stop> {
    let dim = prefix.resets.len().checked_add(3).ok_or_else(broken)?;
    let mut ages = matrix(owner, dim)?;
    for left in 0..dim {
        for right in 0..dim {
            owner.visit()?;
            let source = prefix
                .region
                .bound(prefix.basis(right), prefix.basis(left))
                .map_err(|_| broken())?;
            narrow(owner, &mut ages, left, right, source)?;
        }
    }
    Ok(ages)
}

fn on_prefix(
    owner: &mut PlanZones<'_, '_>,
    prefix: &Prefix<'_>,
    ages: &Dbm,
) -> Result<Option<Dbm>, Stop> {
    let mut input = owner.copy_zone(prefix.region)?;
    for left in 0..ages.dim() {
        for right in 0..ages.dim() {
            owner.visit()?;
            let bound = ages.bound(left, right).map_err(|_| broken())?;
            narrow(
                owner,
                &mut input,
                prefix.basis(right),
                prefix.basis(left),
                bound,
            )?;
            if input.is_empty() {
                return Ok(None);
            }
        }
    }
    Ok(Some(input))
}

struct Piece {
    region: Dbm,
    intersection: Dbm,
}

struct Bin {
    lower: Option<(Integer, bool)>,
    upper: Option<(Integer, bool)>,
}

impl Bin {
    fn restrict(
        &self,
        owner: &mut PlanZones<'_, '_>,
        zone: &mut Dbm,
        left: usize,
        right: usize,
    ) -> Result<(), Stop> {
        if let Some((value, strict)) = &self.lower {
            limit(owner, zone, right, left, value.neg(), *strict)?;
        }
        if let Some((value, strict)) = &self.upper {
            limit(owner, zone, left, right, value.clone(), *strict)?;
        }
        Ok(())
    }

    fn include(
        &self,
        owner: &mut PlanZones<'_, '_>,
        piece: &Piece,
        left: usize,
        right: usize,
        output: &mut Vec<Piece>,
    ) -> Result<(), Stop> {
        owner.visit()?;
        let mut intersection = owner.copy_zone(&piece.intersection)?;
        self.restrict(owner, &mut intersection, left, right)?;
        if !intersection.is_empty() {
            let mut region = owner.copy_zone(&piece.region)?;
            self.restrict(owner, &mut region, left, right)?;
            owner.reserve(output, 1)?;
            output.push(Piece {
                region,
                intersection,
            });
        }
        Ok(())
    }
}

/// The producer uses the complete capped integer grid of clock differences.
/// The grid classifies exact rational valuations. It supplies no tail delay.
fn grid(owner: &mut PlanZones<'_, '_>, original: Dbm, max: &Integer) -> Result<Vec<Dbm>, Stop> {
    let dim = original.dim();
    let mut pieces = Vec::new();
    owner.reserve(&mut pieces, 1)?;
    pieces.push(Piece {
        region: matrix(owner, dim)?,
        intersection: original,
    });
    let bottom = max.neg();
    for left in 0..dim {
        for right in left + 1..dim {
            let mut next = Vec::new();
            for piece in &pieces {
                Bin {
                    lower: None,
                    upper: Some((bottom.clone(), true)),
                }
                .include(owner, piece, left, right, &mut next)?;
                let lower = match piece
                    .intersection
                    .bound(right, left)
                    .map_err(|_| broken())?
                {
                    Bound::Finite { value, .. } => bottom.clone().max(Integer::from_big(-value)),
                    Bound::Infinite => bottom.clone(),
                };
                let upper = match piece
                    .intersection
                    .bound(left, right)
                    .map_err(|_| broken())?
                {
                    Bound::Finite { value, .. } => {
                        max.clone().min(Integer::from_big(value.clone()))
                    }
                    Bound::Infinite => max.clone(),
                };
                let mut point = lower;
                while point <= upper {
                    owner.visit()?;
                    Bin {
                        lower: Some((point.clone(), false)),
                        upper: Some((point.clone(), false)),
                    }
                    .include(owner, piece, left, right, &mut next)?;
                    let successor = point.add(&Integer::one());
                    if &point < max {
                        Bin {
                            lower: Some((point, true)),
                            upper: Some((successor.clone(), true)),
                        }
                        .include(owner, piece, left, right, &mut next)?;
                    }
                    point = successor;
                }
                Bin {
                    lower: Some((max.clone(), true)),
                    upper: None,
                }
                .include(owner, piece, left, right, &mut next)?;
            }
            pieces = next;
        }
    }
    let mut result = Vec::new();
    owner.reserve(&mut result, pieces.len())?;
    result.extend(pieces.into_iter().map(|piece| piece.region));
    Ok(result)
}

fn clock_guard(
    owner: &mut PlanZones<'_, '_>,
    zone: &mut Dbm,
    guard: &PlaceConstraint,
    later: usize,
    earlier: usize,
) -> Result<(), Stop> {
    let (_, _, value) = plan_clock_bound(owner.system, owner.scale, 0, 0, 0, guard.bound())?;
    match guard.op() {
        ClockOp::Less => limit(owner, zone, later, earlier, value, true),
        ClockOp::LessOrEqual => limit(owner, zone, later, earlier, value, false),
        ClockOp::Equal => {
            limit(owner, zone, earlier, later, value.neg(), false)?;
            limit(owner, zone, later, earlier, value, false)
        }
        ClockOp::GreaterOrEqual => limit(owner, zone, earlier, later, value.neg(), false),
        ClockOp::Greater => limit(owner, zone, earlier, later, value.neg(), true),
    }
}

/// Reindex the already closed result to the exact image of zero resets.
fn reset(
    owner: &mut PlanZones<'_, '_>,
    zone: &Dbm,
    resets: &[usize],
    pulse: usize,
    delay: usize,
    progress: bool,
) -> Result<Dbm, Stop> {
    let mut indexes = Vec::new();
    owner.reserve(&mut indexes, zone.dim())?;
    indexes.extend(0..zone.dim());
    for &clock in resets {
        let native = clock
            .checked_add(1)
            .filter(|&clock| clock < pulse)
            .ok_or_else(broken)?;
        indexes[native] = 0;
    }
    indexes[delay] = 0;
    if progress {
        indexes[pulse] = 0;
    }
    let mut image = matrix(owner, zone.dim())?;
    for (left, &from) in indexes.iter().enumerate() {
        for (right, &to) in indexes.iter().enumerate() {
            owner.visit()?;
            narrow(
                owner,
                &mut image,
                left,
                right,
                zone.bound(from, to).map_err(|_| broken())?,
            )?;
        }
    }
    Ok(image)
}

struct Entry {
    state: StateId,
    region: Dbm,
    edges: Vec<(usize, bool)>,
}

fn divergent_run(
    owner: &mut PlanZones<'_, '_>,
    native: &mut TimedClaim,
    final_letter: Letter,
    state: StateId,
    region: Dbm,
    max: &Integer,
) -> Result<bool, Stop> {
    let pulse = native.clock_count() + 1;
    let delay = pulse + 1;
    let progress_bound = owner.scale.neg();
    let mut entries = Vec::new();
    owner.reserve(&mut entries, 1)?;
    entries.push(Entry {
        state,
        region,
        edges: Vec::new(),
    });
    let mut cursor = 0;
    while cursor < entries.len() {
        owner.visit()?;
        let mut after_delay = owner.copy_zone(&entries[cursor].region)?;
        after_delay.up();
        limit(owner, &mut after_delay, 0, delay, Integer::zero(), true)?;
        for transition in native.successors(entries[cursor].state, final_letter)? {
            let mut held = owner.copy_zone(&after_delay)?;
            for guard in &transition.guard {
                owner.visit()?;
                let clock = guard.place().checked_add(1).ok_or_else(broken)?;
                clock_guard(owner, &mut held, guard, clock, 0)?;
            }
            if held.is_empty() {
                continue;
            }
            for progress in [false, true] {
                let mut candidate = owner.copy_zone(&held)?;
                if progress {
                    limit(
                        owner,
                        &mut candidate,
                        0,
                        pulse,
                        progress_bound.clone(),
                        false,
                    )?;
                }
                if candidate.is_empty() {
                    continue;
                }
                let image = reset(
                    owner,
                    &candidate,
                    &transition.resets,
                    pulse,
                    delay,
                    progress,
                )?;
                for region in grid(owner, image, max)? {
                    let mut target = None;
                    for (index, entry) in entries.iter().enumerate() {
                        owner.visit()?;
                        if entry.state == transition.target && entry.region == region {
                            target = Some(index);
                            break;
                        }
                    }
                    let target = if let Some(existing) = target {
                        existing
                    } else {
                        let next = entries.len();
                        owner.reserve(&mut entries, 1)?;
                        entries.push(Entry {
                            state: transition.target,
                            region,
                            edges: Vec::new(),
                        });
                        next
                    };
                    owner.reserve(&mut entries[cursor].edges, 1)?;
                    entries[cursor].edges.push((target, progress));
                }
            }
        }
        cursor += 1;
    }
    accepting_component(owner, native, &entries)
}

/// Return the exact prefix pieces that give this native branch an admitted
/// divergent violating continuation. Callers union these pieces across branches.
pub(super) fn bad_prefixes(
    owner: &mut PlanZones<'_, '_>,
    native: &mut TimedClaim,
    final_letter: Letter,
    state: StateId,
    resets: &[usize],
    schedules: &Dbm,
    maximum: &Integer,
) -> Result<Vec<Dbm>, Stop> {
    if resets.len() != native.clock_count() {
        return Err(broken());
    }
    let maximum = maximum.max(owner.scale);
    let prefix = Prefix {
        region: schedules,
        resets,
        cut: owner.cut,
    };
    let ages = at_cut(owner, &prefix)?;
    let mut bad = Vec::new();
    for region in grid(owner, ages, maximum)? {
        let initial = owner.copy_zone(&region)?;
        if divergent_run(owner, native, final_letter, state, initial, maximum)? {
            if let Some(piece) = on_prefix(owner, &prefix, &region)? {
                owner.reserve(&mut bad, 1)?;
                bad.push(piece);
            }
        }
    }
    Ok(bad)
}

struct LivePrefix {
    state: StateId,
    resets: Vec<usize>,
    schedules: Dbm,
}

/// Enter the producer automaton at each real model position in its authored
/// order. Substitute original timestamp coordinates for its clock guards.
pub(super) fn word_violations(
    owner: &mut PlanZones<'_, '_>,
    native: &mut TimedClaim,
    letters: &[Letter],
    schedules: &Dbm,
    maximum: &Integer,
) -> Result<Vec<Dbm>, Stop> {
    if schedules.dim() != letters.len() || letters.len().checked_sub(1) != Some(owner.cut) {
        return Err(broken());
    }
    let final_letter = *letters.last().ok_or_else(broken)?;
    let mut resets = Vec::new();
    owner.reserve(&mut resets, native.clock_count())?;
    resets.resize(native.clock_count(), 0);
    let initial = LivePrefix {
        state: native.initial()?,
        resets,
        schedules: owner.copy_zone(schedules)?,
    };
    let mut frontier = Vec::new();
    owner.reserve(&mut frontier, 1)?;
    frontier.push(initial);
    for (position, &letter) in letters.iter().enumerate() {
        let mut next = Vec::new();
        for prefix in frontier {
            owner.visit()?;
            for edge in native.successors(prefix.state, letter)? {
                let mut piece = owner.copy_zone(&prefix.schedules)?;
                for guard in &edge.guard {
                    owner.visit()?;
                    let reset = prefix
                        .resets
                        .get(guard.place())
                        .copied()
                        .ok_or_else(broken)?;
                    clock_guard(owner, &mut piece, guard, position, reset)?;
                }
                if piece.is_empty() {
                    continue;
                }
                let mut resets = Vec::new();
                owner.reserve(&mut resets, prefix.resets.len())?;
                resets.extend_from_slice(&prefix.resets);
                for clock in edge.resets {
                    *resets.get_mut(clock).ok_or_else(broken)? = position;
                }
                owner.reserve(&mut next, 1)?;
                next.push(LivePrefix {
                    state: edge.target,
                    resets,
                    schedules: piece,
                });
            }
        }
        frontier = next;
    }
    let mut result = Vec::new();
    for prefix in frontier {
        let pieces = bad_prefixes(
            owner,
            native,
            final_letter,
            prefix.state,
            &prefix.resets,
            &prefix.schedules,
            maximum,
        )?;
        owner.reserve(&mut result, pieces.len())?;
        result.extend(pieces);
    }
    Ok(result)
}

/// Subtract a union of violating prefix cells from one undecided producer
/// cell. Return the matching parts as they are removed so all labels are
/// disjoint even when several counterexamples share schedules.
pub(super) fn partition(
    owner: &mut PlanZones<'_, '_>,
    mut undecided: Vec<Dbm>,
    violations: &[Dbm],
    rejected: &mut Vec<Dbm>,
) -> Result<Vec<Dbm>, Stop> {
    for violation in violations {
        let mut pending = Vec::new();
        for cell in undecided {
            let mut matching = cell;
            for left in 0..violation.dim() {
                for right in 0..violation.dim() {
                    owner.visit()?;
                    if matching.is_empty() {
                        break;
                    }
                    let constraint = violation.bound(left, right).map_err(|_| broken())?;
                    if let Bound::Finite { strict, .. } = constraint {
                        let mut outside = owner.copy_zone(&matching)?;
                        let negation = owner.copy_bound(constraint)?;
                        let Bound::Finite {
                            value: negation, ..
                        } = negation
                        else {
                            return Err(broken());
                        };
                        let opposite = Bound::Finite {
                            value: -negation,
                            strict: !strict,
                        };
                        narrow(owner, &mut outside, right, left, &opposite)?;
                        if !outside.is_empty() {
                            owner.reserve(&mut pending, 1)?;
                            pending.push(outside);
                        }
                        narrow(owner, &mut matching, left, right, constraint)?;
                    }
                }
            }
            if !matching.is_empty() {
                owner.reserve(rejected, 1)?;
                rejected.push(matching);
            }
        }
        undecided = pending;
    }
    Ok(undecided)
}

#[derive(Clone, Copy)]
struct Tarjan {
    arrival: usize,
    low: usize,
    active: bool,
}

fn accepting_component(
    owner: &mut PlanZones<'_, '_>,
    native: &TimedClaim,
    graph: &[Entry],
) -> Result<bool, Stop> {
    let mut marks = Vec::new();
    let mut stack = Vec::new();
    let mut walk = Vec::new();
    let mut member = Vec::new();
    let mut group = Vec::new();
    owner.reserve(&mut marks, graph.len())?;
    owner.reserve(&mut stack, graph.len())?;
    owner.reserve(&mut walk, graph.len())?;
    owner.reserve(&mut member, graph.len())?;
    owner.reserve(&mut group, graph.len())?;
    marks.resize(graph.len(), None);
    member.resize(graph.len(), false);
    let mut sequence = 0;
    for root in 0..graph.len() {
        owner.visit()?;
        if marks[root].is_some() {
            continue;
        }
        sequence = open_node(&mut marks, &mut stack, &mut walk, root, sequence);
        while let Some(&(source, offset)) = walk.last() {
            owner.visit()?;
            if let Some(&(target, _)) = graph[source].edges.get(offset) {
                walk.last_mut().ok_or_else(broken)?.1 += 1;
                if let Some(next) = marks[target] {
                    if next.active {
                        let current = marks[source].as_mut().ok_or_else(broken)?;
                        current.low = current.low.min(next.arrival);
                    }
                } else {
                    sequence = open_node(&mut marks, &mut stack, &mut walk, target, sequence);
                }
                continue;
            }
            walk.pop();
            let current = marks[source].ok_or_else(broken)?;
            if current.low == current.arrival {
                loop {
                    owner.visit()?;
                    let node = stack.pop().ok_or_else(broken)?;
                    marks[node].as_mut().ok_or_else(broken)?.active = false;
                    member[node] = true;
                    group.push(node);
                    if node == source {
                        break;
                    }
                }
                if accepting_marks(owner, native, graph, &group, &member)? {
                    return Ok(true);
                }
                for node in group.drain(..) {
                    owner.visit()?;
                    member[node] = false;
                }
            }
            if let Some(&(parent, _)) = walk.last() {
                let prior = marks[parent].as_mut().ok_or_else(broken)?;
                prior.low = prior.low.min(current.low);
            }
        }
    }
    Ok(false)
}

fn open_node(
    marks: &mut [Option<Tarjan>],
    stack: &mut Vec<usize>,
    walk: &mut Vec<(usize, usize)>,
    target: usize,
    arrival: usize,
) -> usize {
    marks[target] = Some(Tarjan {
        arrival,
        low: arrival,
        active: true,
    });
    stack.push(target);
    walk.push((target, 0));
    arrival + 1
}

fn accepting_marks(
    owner: &mut PlanZones<'_, '_>,
    native: &TimedClaim,
    graph: &[Entry],
    group: &[usize],
    member: &[bool],
) -> Result<bool, Stop> {
    let mut progress = false;
    for &source in group {
        for &(target, marked) in &graph[source].edges {
            owner.visit()?;
            progress |= marked && member[target];
        }
    }
    if !progress {
        return Ok(false);
    }
    for label in 0..native.acceptance_set_count() {
        let mut accepted = false;
        for &source in group {
            owner.visit()?;
            accepted |= native.is_accepting_in(label, graph[source].state);
        }
        if !accepted {
            return Ok(false);
        }
    }
    Ok(true)
}
