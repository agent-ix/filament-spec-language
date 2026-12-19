// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dense continuation search for the producer's native negation automata.

use super::plan_matrix::{Matrix, PlanClockBound};
use filament_checked::model::task::ClockOp;
use filament_exact::Integer;
use fsl_eval::automaton::{
    plan_clock_bound, AutomatonError, ClockedEdge, Letter, PolicyStateError, StateId, TimedClaim,
};
use fsl_eval::simulation::model::{plan_zone::JointClockZone, PlaceConstraint, PlanRegionFailure};
use ix_trace_rs::implements;

use super::timed_regions::PlanZones;

type Stop = PlanRegionFailure;

fn native_edges(
    owner: &PlanZones<'_, '_>,
    native: &mut TimedClaim,
    state: StateId,
    letter: Letter,
) -> Result<Vec<ClockedEdge>, Stop> {
    native
        .plan_successors(
            state,
            letter,
            owner.system.exec().bounds(),
            owner.system.exec().storage().budget(),
        )
        .map_err(PolicyStateError::from)
        .map_err(Into::into)
}

struct Prefix<'a> {
    region: &'a Matrix,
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

fn limit(
    owner: &mut PlanZones<'_, '_>,
    zone: &mut Matrix,
    left: usize,
    right: usize,
    value: Integer,
    strict: bool,
) -> Result<(), Stop> {
    zone.narrow(owner, left, right, &PlanClockBound::Finite { value, strict })
}

/// Carry exact constraints in both directions of the affine reset-origin map.
fn at_cut(owner: &mut PlanZones<'_, '_>, prefix: &Prefix<'_>) -> Result<Matrix, Stop> {
    let dim = prefix.resets.len().checked_add(3).ok_or_else(broken)?;
    let mut ages = Matrix::universe(owner, dim)?;
    for left in 0..dim {
        for right in 0..dim {
            owner.visit()?;
            let source = prefix
                .region
                .bound(prefix.basis(right), prefix.basis(left))?;
            ages.narrow(owner, left, right, source)?;
        }
    }
    Ok(ages)
}

fn on_prefix(
    owner: &mut PlanZones<'_, '_>,
    prefix: &Prefix<'_>,
    ages: &Matrix,
) -> Result<Option<Matrix>, Stop> {
    let mut input = prefix.region.copied(owner)?;
    for left in 0..ages.dim() {
        for right in 0..ages.dim() {
            owner.visit()?;
            let bound = ages.bound(left, right)?;
            input.narrow(owner, prefix.basis(right), prefix.basis(left), bound)?;
            if input.is_empty() {
                return Ok(None);
            }
        }
    }
    Ok(Some(input))
}

struct Piece {
    region: Matrix,
    intersection: Matrix,
}

struct Bin<'a> {
    lower: Option<(&'a Integer, bool)>,
    upper: Option<(&'a Integer, bool)>,
}

impl Bin<'_> {
    fn restrict(
        &self,
        owner: &mut PlanZones<'_, '_>,
        zone: &mut Matrix,
        left: usize,
        right: usize,
    ) -> Result<(), Stop> {
        if let Some((value, strict)) = self.lower {
            let complement = owner.difference(&Integer::zero(), value)?;
            limit(owner, zone, right, left, complement, strict)?;
        }
        if let Some((value, strict)) = self.upper {
            let copied = owner.sum(value, &Integer::zero())?;
            limit(owner, zone, left, right, copied, strict)?;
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
        let mut intersection = piece.intersection.copied(owner)?;
        self.restrict(owner, &mut intersection, left, right)?;
        if !intersection.is_empty() {
            let mut region = piece.region.copied(owner)?;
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
fn grid(
    owner: &mut PlanZones<'_, '_>,
    original: Matrix,
    max: &Integer,
) -> Result<Vec<Matrix>, Stop> {
    let dim = original.dim();
    let mut pieces = Vec::new();
    owner.reserve(&mut pieces, 1)?;
    pieces.push(Piece {
        region: Matrix::universe(owner, dim)?,
        intersection: original,
    });
    let bottom = owner.difference(&Integer::zero(), max)?;
    for left in 0..dim {
        for right in left + 1..dim {
            let mut next = Vec::new();
            for piece in &pieces {
                Bin {
                    lower: None,
                    upper: Some((&bottom, true)),
                }
                .include(owner, piece, left, right, &mut next)?;
                let lower = match piece.intersection.bound(right, left)? {
                    PlanClockBound::Finite { value, .. } => owner.difference(&Integer::zero(), value)?,
                    PlanClockBound::Infinite => owner.sum(&bottom, &Integer::zero())?,
                };
                let upper = match piece.intersection.bound(left, right)? {
                    PlanClockBound::Finite { value, .. } if owner.order(value, max)?.is_lt() => value,
                    _ => max,
                };
                let mut point = if owner.order(&lower, &bottom)?.is_lt() {
                    owner.sum(&bottom, &Integer::zero())?
                } else {
                    lower
                };
                while !owner.order(&point, upper)?.is_gt() {
                    owner.visit()?;
                    Bin {
                        lower: Some((&point, false)),
                        upper: Some((&point, false)),
                    }
                    .include(owner, piece, left, right, &mut next)?;
                    let successor = owner.sum(&point, &Integer::one())?;
                    if owner.order(&point, max)?.is_lt() {
                        Bin {
                            lower: Some((&point, true)),
                            upper: Some((&successor, true)),
                        }
                        .include(owner, piece, left, right, &mut next)?;
                    }
                    point = successor;
                }
                Bin {
                    lower: Some((max, true)),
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
    zone: &mut Matrix,
    guard: &PlaceConstraint,
    later: usize,
    earlier: usize,
) -> Result<(), Stop> {
    let (_, _, value) = plan_clock_bound(owner.system, owner.scale, 0, 0, 0, guard.bound())?;
    match guard.op() {
        ClockOp::Less => limit(owner, zone, later, earlier, value, true),
        ClockOp::LessOrEqual => limit(owner, zone, later, earlier, value, false),
        ClockOp::Equal => {
            let negative = owner.difference(&Integer::zero(), &value)?;
            limit(owner, zone, earlier, later, negative, false)?;
            limit(owner, zone, later, earlier, value, false)
        }
        ClockOp::GreaterOrEqual | ClockOp::Greater => {
            let negative = owner.difference(&Integer::zero(), &value)?;
            limit(
                owner,
                zone,
                earlier,
                later,
                negative,
                guard.op() == ClockOp::Greater,
            )
        }
    }
}

/// Reindex the already closed result to the exact image of zero resets.
fn reset(
    owner: &mut PlanZones<'_, '_>,
    zone: &Matrix,
    resets: &[usize],
    pulse: usize,
    delay: usize,
    progress: bool,
) -> Result<Matrix, Stop> {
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
    let mut image = Matrix::universe(owner, zone.dim())?;
    for (left, &from) in indexes.iter().enumerate() {
        for (right, &to) in indexes.iter().enumerate() {
            owner.visit()?;
            image.narrow(owner, left, right, zone.bound(from, to)?)?;
        }
    }
    Ok(image)
}

struct Entry {
    state: StateId,
    region: Matrix,
    edges: Vec<(usize, bool)>,
}

fn divergent_run(
    owner: &mut PlanZones<'_, '_>,
    native: &mut TimedClaim,
    final_letter: Letter,
    state: StateId,
    region: Matrix,
    max: &Integer,
) -> Result<bool, Stop> {
    let pulse = native.clock_count() + 1;
    let delay = pulse + 1;
    let progress_bound = PlanClockBound::closed(owner.difference(&Integer::zero(), owner.scale)?);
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
        let mut after_delay = entries[cursor].region.copied(owner)?;
        after_delay.elapse(owner)?;
        limit(owner, &mut after_delay, 0, delay, Integer::zero(), true)?;
        for transition in native_edges(owner, native, entries[cursor].state, final_letter)? {
            let mut held = after_delay.copied(owner)?;
            for guard in &transition.guard {
                owner.visit()?;
                let clock = guard.place().checked_add(1).ok_or_else(broken)?;
                clock_guard(owner, &mut held, guard, clock, 0)?;
            }
            if held.is_empty() {
                continue;
            }
            for progress in [false, true] {
                let mut candidate = held.copied(owner)?;
                if progress {
                    candidate.narrow(owner, 0, pulse, &progress_bound)?;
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
                        if entry.state == transition.target
                            && entry.region.agrees(owner, &region)?
                        {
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
    schedules: &Matrix,
    maximum: &Integer,
) -> Result<Vec<Matrix>, Stop> {
    if resets.len() != native.clock_count() {
        return Err(broken());
    }
    let maximum = if owner.order(maximum, owner.scale)?.is_lt() {
        owner.scale
    } else {
        maximum
    };
    let prefix = Prefix {
        region: schedules,
        resets,
        cut: owner.cut,
    };
    let ages = at_cut(owner, &prefix)?;
    let mut bad = Vec::new();
    for region in grid(owner, ages, maximum)? {
        let initial = region.copied(owner)?;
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
    schedules: Matrix,
}

/// Enter the producer automaton at each real model position in its authored
/// order. Substitute original timestamp coordinates for its clock guards.
#[implements("FR-1012-AC-19", "FR-1012-AC-24")]
pub(super) fn word_violations(
    owner: &mut PlanZones<'_, '_>,
    native: &mut TimedClaim,
    letters: &[Letter],
    schedules: &Matrix,
    maximum: Option<&Integer>,
) -> Result<Vec<Matrix>, Stop> {
    if letters.is_empty() || schedules.dim() != owner.cut + 1 || letters.len() > schedules.dim()
        || (maximum.is_some() && schedules.dim() != letters.len())
    {
        return Err(broken());
    }
    let final_letter = *letters.last().ok_or_else(broken)?;
    let mut resets = Vec::new();
    owner.reserve(&mut resets, native.clock_count())?;
    resets.resize(native.clock_count(), 0);
    let initial = LivePrefix {
        state: native.reached_state(0).ok_or_else(broken)?,
        resets,
        schedules: schedules.copied(owner)?,
    };
    let mut frontier = Vec::new();
    owner.reserve(&mut frontier, 1)?;
    frontier.push(initial);
    for (position, &letter) in letters.iter().enumerate() {
        let mut next = Vec::new();
        for prefix in frontier {
            owner.visit()?;
            for edge in native_edges(owner, native, prefix.state, letter)? {
                let mut piece = prefix.schedules.copied(owner)?;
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
        let Some(maximum) = maximum else {
            if native.refutes_plan_prefix(prefix.state) {
                owner.reserve(&mut result, 1)?;
                result.push(prefix.schedules);
            }
            continue;
        };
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
    mut undecided: Vec<Matrix>,
    violations: &[Matrix],
    rejected: &mut Vec<Matrix>,
) -> Result<Vec<Matrix>, Stop> {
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
                    let constraint = violation.bound(left, right)?;
                    if let PlanClockBound::Finite { value, strict } = constraint {
                        let mut outside = matching.copied(owner)?;
                        let opposite = PlanClockBound::Finite {
                            value: owner.difference(&Integer::zero(), value)?,
                            strict: !strict,
                        };
                        outside.narrow(owner, right, left, &opposite)?;
                        if !outside.is_empty() {
                            owner.reserve(&mut pending, 1)?;
                            pending.push(outside);
                        }
                        matching.narrow(owner, left, right, constraint)?;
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
