// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dense continuation search for the producer's native negation automata.

use filament_checked::model::task::ClockOp;
use filament_exact::{Integer, Rational};
use fsl_engine_kernel::zone_check::dbm::{Bound, ConstraintEffect, Dbm};
use fsl_eval::automaton::{
    fund_plan_matrix, plan_clock_bound, AutomatonError, Letter, PolicyStateError, StateId,
    TimedClaim,
};
use fsl_eval::fairness::{components, EdgeLabel, Graph, Vertex};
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

fn native_guard(
    owner: &mut PlanZones<'_, '_>,
    zone: &mut Dbm,
    guard: &PlaceConstraint,
) -> Result<(), Stop> {
    let (_, _, value) = plan_clock_bound(owner.system, owner.scale, 0, 0, 0, guard.bound())?;
    let clock = guard.place().checked_add(1).ok_or_else(broken)?;
    match guard.op() {
        ClockOp::Less => limit(owner, zone, clock, 0, value, true),
        ClockOp::LessOrEqual => limit(owner, zone, clock, 0, value, false),
        ClockOp::Equal => {
            limit(owner, zone, 0, clock, value.neg(), false)?;
            limit(owner, zone, clock, 0, value, false)
        }
        ClockOp::GreaterOrEqual => limit(owner, zone, 0, clock, value.neg(), false),
        ClockOp::Greater => limit(owner, zone, 0, clock, value.neg(), true),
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
    let mut graph = Graph::new();
    let mut entries = Vec::new();
    let mut progress_edges = Vec::new();
    owner.reserve(&mut entries, 1)?;
    entries.push(Entry { state, region });
    graph.add_vertex([]);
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
                native_guard(owner, &mut held, guard)?;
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
                        });
                        graph.add_vertex([]);
                        next
                    };
                    owner.visit()?;
                    graph
                        .add_edge(Vertex::new(cursor), Vertex::new(target), EdgeLabel::Stutter)
                        .map_err(|_| broken())?;
                    if progress {
                        owner.reserve(&mut progress_edges, 1)?;
                        progress_edges.push((Vertex::new(cursor), Vertex::new(target)));
                    }
                }
            }
        }
        cursor += 1;
    }
    let within = (0..entries.len()).map(Vertex::new).collect();
    let components = components(&graph, &within, owner.cancel()).map_err(|_| {
        owner
            .cancel()
            .cause()
            .map_or_else(broken, |cause| AutomatonError::Cancelled(cause).into())
    })?;
    for component in components {
        owner.visit()?;
        let vertices = component.vertices();
        let mut progress = false;
        for &(from, to) in &progress_edges {
            owner.visit()?;
            if vertices.contains(&from) && vertices.contains(&to) {
                progress = true;
                break;
            }
        }
        if !progress {
            continue;
        }
        let mut all = true;
        for label in 0..native.acceptance_set_count() {
            let mut visited = false;
            for &vertex in vertices {
                owner.visit()?;
                visited |= native.is_accepting_in(label, entries[vertex.index()].state);
            }
            if !visited {
                all = false;
                break;
            }
        }
        if all {
            return Ok(true);
        }
    }
    Ok(false)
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
