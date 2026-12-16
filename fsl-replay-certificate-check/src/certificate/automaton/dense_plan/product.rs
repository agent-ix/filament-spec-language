// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent symbolic projection of divergent policy-counterexample tails.

use filament_exact::Integer;
use fsl_eval::automaton::{fund_plan_matrix, AutomatonError, PolicyStateError};
use fsl_eval::simulation::model::{plan_zone::JointClockZone, PlanRegionFailure};

use super::PlanZones;
use crate::certificate::{automaton::Letter, plan::timed_regions::reservation_stop, zone::Zone};

type Stop = PlanRegionFailure;
type Cell = Zone<Integer>;

/// An upper difference bound in the policy's scaled time unit.
pub(super) struct Test {
    pub(super) left: usize,
    pub(super) right: usize,
    pub(super) bound: Integer,
    pub(super) strict: bool,
}

pub(super) struct Edge<S> {
    pub(super) target: S,
    pub(super) guards: Vec<Test>,
    pub(super) resets: Vec<usize>,
}

/// The independently lowered negation over original native letters.
/// Zero is the reference clock. The product adds two clocks of its own.
pub(super) trait IdleNegation {
    type State: Eq;

    fn clock_count(&self) -> usize;
    fn copy_state(
        &self,
        source: &Self::State,
        owner: &mut PlanZones<'_, '_>,
    ) -> Result<Self::State, Stop>;
    fn acceptance_sets(&self) -> usize;
    fn accepting(&self, state: &Self::State, set: usize) -> bool;
    fn completed_witness(&self, state: &Self::State, owner: &mut PlanZones<'_, '_>) -> Result<bool, Stop>;
    fn successors(
        &mut self,
        state: &Self::State,
        letter: Letter,
        owner: &mut PlanZones<'_, '_>,
    ) -> Result<Vec<Edge<Self::State>>, Stop>;
}

/// A reachable cut configuration of the checker-owned prefix automaton.
pub(super) struct Cut<'a, S> {
    pub(super) state: &'a S,
    pub(super) resets: &'a [usize],
    pub(super) schedules: &'a Cell,
}

impl<S> Cut<'_, S> {
    fn origin(&self, clock: usize, cut: usize) -> usize {
        clock
            .checked_sub(1)
            .and_then(|index| self.resets.get(index))
            .copied()
            .unwrap_or(cut)
    }
}

struct Region {
    class: Cell,
    possible: Cell,
}

struct Node<S> {
    state: S,
    zone: Cell,
    out: Vec<(usize, bool)>,
}

fn broken() -> Stop {
    AutomatonError::Invariant {
        invariant: "independent-idle-product-has-valid-clock-indices",
    }
    .into()
}

fn universe(owner: &PlanZones<'_, '_>, dim: usize) -> Result<Cell, Stop> {
    fund_plan_matrix(owner.system, |admission, cancel| {
        Zone::universe_with_budget(dim, admission, cancel)
    })?
    .map_err(|original| PolicyStateError::NativeKey(original).into())
}

fn reindex(owner: &PlanZones<'_, '_>, zone: &Cell, clocks: &[usize]) -> Result<Cell, Stop> {
    fund_plan_matrix(owner.system, |admission, cancel| {
        zone.reindex_with_budget(clocks, admission, cancel)
    })?
    .map_err(PolicyStateError::NativeKey)?
    .map_err(|_| broken())
}

/// Exact projection from timestamps to clock ages at the original cut.
fn ages<S>(owner: &mut PlanZones<'_, '_>, cut: &Cut<'_, S>) -> Result<Cell, Stop> {
    let dim = cut.resets.len().checked_add(3).ok_or_else(broken)?;
    let mut zone = universe(owner, dim)?;
    for left in 0..dim {
        for right in 0..dim {
            owner.visit()?;
            let earlier = cut.origin(right, owner.cut);
            let later = cut.origin(left, owner.cut);
            if let Some((bound, strict)) = owner.bound(cut.schedules, earlier, later)? {
                owner.constrain_dense(&mut zone, left, right, &bound, strict)?;
            }
        }
    }
    Ok(zone)
}

/// Substitution in the opposite direction preserves the timestamp coordinates.
fn pull_back<S>(
    owner: &mut PlanZones<'_, '_>,
    cut: &Cut<'_, S>,
    clock_region: &Cell,
) -> Result<Option<Cell>, Stop> {
    let mut schedules = owner.copy_zone(cut.schedules)?;
    for left in 0..clock_region.dim() {
        for right in 0..clock_region.dim() {
            owner.visit()?;
            let earlier = cut.origin(right, owner.cut);
            let later = cut.origin(left, owner.cut);
            if let Some((bound, strict)) = owner.bound(clock_region, left, right)? {
                owner.constrain_dense(&mut schedules, earlier, later, &bound, strict)?;
                if schedules.is_empty() {
                    return Ok(None);
                }
            }
        }
    }
    Ok(Some(schedules))
}

fn restrict(
    owner: &mut PlanZones<'_, '_>,
    zone: &Cell,
    left: usize,
    right: usize,
    bound: &Integer,
    strict: bool,
) -> Result<Option<Cell>, Stop> {
    let mut child = owner.copy_zone(zone)?;
    owner.constrain_dense(&mut child, left, right, bound, strict)?;
    Ok((!child.is_empty()).then_some(child))
}

fn region_split(
    owner: &mut PlanZones<'_, '_>,
    cell: &Region,
    left: usize,
    right: usize,
    bound: &Integer,
    strict: bool,
) -> Result<Option<Region>, Stop> {
    let Some(possible) = restrict(owner, &cell.possible, left, right, bound, strict)? else {
        return Ok(None);
    };
    let class = restrict(owner, &cell.class, left, right, bound, strict)?.ok_or_else(broken)?;
    Ok(Some(Region { class, possible }))
}

/// Enumerate full clock classes. The companion DBM contains the portion
/// actually available, which determines which classes to emit.
fn classes(
    owner: &mut PlanZones<'_, '_>,
    possible: Cell,
    ceiling: &Integer,
) -> Result<Vec<Cell>, Stop> {
    let dim = possible.dim();
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push(Region {
        class: universe(owner, dim)?,
        possible,
    });
    for left in 0..dim {
        for right in left + 1..dim {
            let mut refined = Vec::new();
            for cell in cells {
                // Keep integral equalities and open gaps of x_left-x_right,
                // plus both saturated rays. The reverse differences carry
                // the same information.
                let mut threshold = owner.subtract_dense(&Integer::zero(), ceiling)?;
                if let Some((opposite, _)) = owner.bound(&cell.possible, right, left)? {
                    let lower = owner.subtract_dense(&Integer::zero(), &opposite)?;
                    if owner.order_dense(&lower, &threshold)?.is_gt() {
                        threshold = lower;
                    }
                }
                // If thresholds were skipped, establish the lower edge
                // of the first possible region before opening its gap.
                if owner.order_dense(&threshold, ceiling)?.is_gt() {
                    let opposite = owner.subtract_dense(&Integer::zero(), ceiling)?;
                    if let Some(saturated) =
                        region_split(owner, &cell, right, left, &opposite, true)?
                    {
                        owner.reserve(&mut refined, 1)?;
                        refined.push(saturated);
                    }
                    continue;
                }
                let mut current = Some(cell);
                while !owner.order_dense(&threshold, ceiling)?.is_gt() {
                    owner.visit()?;
                    let Some(cell) = current.take() else {
                        break;
                    };
                    if let Some(below) = region_split(owner, &cell, left, right, &threshold, true)?
                    {
                        owner.reserve(&mut refined, 1)?;
                        refined.push(below);
                    }
                    let opposite = owner.subtract_dense(&Integer::zero(), &threshold)?;
                    if let Some(lower) = region_split(owner, &cell, right, left, &opposite, false)?
                    {
                        if let Some(equal) =
                            region_split(owner, &lower, left, right, &threshold, false)?
                        {
                            owner.reserve(&mut refined, 1)?;
                            refined.push(equal);
                        }
                    }
                    current = region_split(owner, &cell, right, left, &opposite, true)?;
                    threshold = owner.add_dense(&threshold, &Integer::one())?;
                }
                if let Some(cell) = current {
                    owner.reserve(&mut refined, 1)?;
                    refined.push(cell);
                }
            }
            cells = refined;
        }
    }
    let mut result = Vec::new();
    owner.reserve(&mut result, cells.len())?;
    result.extend(cells.into_iter().map(|entry| entry.class));
    Ok(result)
}

/// Require the negation's acceptance sets and time progress on one run.
/// The two auxiliary clocks start at zero, and neither adds a word position.
fn accepting<S: Eq>(
    owner: &mut PlanZones<'_, '_>,
    machine: &mut impl IdleNegation<State = S>,
    state: &S,
    final_letter: Letter,
    initial: Cell,
    ceiling: &Integer,
) -> Result<bool, Stop> {
    let progress = machine.clock_count().checked_add(1).ok_or_else(broken)?;
    let delay = progress.checked_add(1).ok_or_else(broken)?;
    let one = owner.subtract_dense(&Integer::zero(), owner.scale)?;
    let mut nodes = Vec::new();
    owner.reserve(&mut nodes, 1)?;
    nodes.push(Node {
        state: machine.copy_state(state, owner)?,
        zone: initial,
        out: Vec::new(),
    });
    let mut index = 0;
    while index < nodes.len() {
        owner.visit()?;
        let mut at_letter = owner.copy_zone(&nodes[index].zone)?;
        fund_plan_matrix(owner.system, |admission, _| {
            admission.work(at_letter.dim() as u64)
        })?
        .map_err(reservation_stop)?;
        at_letter.up();
        // This measures the actual delay to the next letter. Prefix steps
        // instead read their independently derived timestamps.
        owner.constrain_dense(&mut at_letter, 0, delay, &Integer::zero(), true)?;
        for edge in machine.successors(&nodes[index].state, final_letter, owner)? {
            let mut after_guard = owner.copy_zone(&at_letter)?;
            for test in &edge.guards {
                owner.constrain_dense(
                    &mut after_guard,
                    test.left,
                    test.right,
                    &test.bound,
                    test.strict,
                )?;
                if after_guard.is_empty() {
                    break;
                }
            }
            if after_guard.is_empty() {
                continue;
            }
            for advance in [false, true] {
                let restricted;
                let ready = if advance {
                    restricted = restrict(owner, &after_guard, 0, progress, &one, false)?;
                    let Some(ready) = restricted.as_ref() else {
                        continue;
                    };
                    ready
                } else {
                    &after_guard
                };
                let mut clocks = Vec::new();
                owner.reserve(&mut clocks, ready.dim())?;
                clocks.extend(0..ready.dim());
                for &clock in &edge.resets {
                    if !(1..progress).contains(&clock) {
                        return Err(broken());
                    }
                    clocks[clock] = 0;
                }
                clocks[delay] = 0;
                if advance {
                    clocks[progress] = 0;
                }
                let reset = reindex(owner, ready, &clocks)?;
                for region in classes(owner, reset, ceiling)? {
                    let mut recorded = None;
                    for (existing, node) in nodes.iter().enumerate() {
                        owner.visit()?;
                        if node.state == edge.target
                            && fund_plan_matrix(owner.system, |admission, cancel| {
                                node.zone.same_dense_zone(&region, admission, cancel)
                            })?
                            .map_err(PolicyStateError::NativeKey)?
                        {
                            recorded = Some(existing);
                            break;
                        }
                    }
                    let target = if let Some(existing) = recorded {
                        existing
                    } else {
                        let next = nodes.len();
                        owner.reserve(&mut nodes, 1)?;
                        nodes.push(Node {
                            state: machine.copy_state(&edge.target, owner)?,
                            zone: region,
                            out: Vec::new(),
                        });
                        next
                    };
                    owner.reserve(&mut nodes[index].out, 1)?;
                    nodes[index].out.push((target, advance));
                }
            }
        }
        index += 1;
    }
    components(owner, machine, &nodes)
}

fn components<S: Eq>(
    owner: &mut PlanZones<'_, '_>,
    machine: &impl IdleNegation<State = S>,
    nodes: &[Node<S>],
) -> Result<bool, Stop> {
    let mut incoming = Vec::new();
    owner.reserve(&mut incoming, nodes.len())?;
    incoming.resize_with(nodes.len(), Vec::new);
    for (from, node) in nodes.iter().enumerate() {
        for &(to, _) in &node.out {
            owner.visit()?;
            owner.reserve(&mut incoming[to], 1)?;
            incoming[to].push(from);
        }
    }
    for (source, node) in nodes.iter().enumerate() {
        owner.visit()?;
        if !node.out.iter().any(|(_, progress)| *progress) {
            continue;
        }
        let backward = reachable(owner, nodes.len(), source, |index| {
            incoming[index].iter().copied()
        })?;
        if !node
            .out
            .iter()
            .any(|&(target, progress)| progress && backward[target])
        {
            continue;
        }
        let forward = reachable(owner, nodes.len(), source, |index| {
            nodes[index].out.iter().map(|&(target, _)| target)
        })?;
        let mut all = true;
        for set in 0..machine.acceptance_sets() {
            let mut seen = false;
            for (member, node) in nodes.iter().enumerate() {
                owner.visit()?;
                seen |= backward[member] && forward[member] && machine.accepting(&node.state, set);
            }
            all &= seen;
            if !all {
                break;
            }
        }
        if all {
            return Ok(true);
        }
    }
    Ok(false)
}

fn reachable<I: Iterator<Item = usize>>(
    owner: &mut PlanZones<'_, '_>,
    size: usize,
    start: usize,
    edges: impl Fn(usize) -> I,
) -> Result<Vec<bool>, Stop> {
    let mut seen = Vec::new();
    let mut pending = Vec::new();
    owner.reserve(&mut seen, size)?;
    owner.reserve(&mut pending, size)?;
    seen.resize(size, false);
    seen[start] = true;
    pending.push(start);
    while let Some(from) = pending.pop() {
        owner.visit()?;
        for to in edges(from) {
            owner.visit()?;
            if !seen[to] {
                seen[to] = true;
                pending.push(to);
            }
        }
    }
    Ok(seen)
}

/// Every rational schedule in a returned piece admits a divergent
/// counterexample from this original cut configuration. Outside the union
/// this configuration has no such counterexample.
pub(super) fn violating<S: Eq>(
    owner: &mut PlanZones<'_, '_>,
    machine: &mut impl IdleNegation<State = S>,
    cut: &Cut<'_, S>,
    final_letter: Letter,
    maximum: &Integer,
) -> Result<Vec<Cell>, Stop> {
    if cut.resets.len() != machine.clock_count() || cut.schedules.dim() != owner.cut + 1 {
        return Err(broken());
    }
    let ceiling = if owner.order_dense(maximum, owner.scale)?.is_lt() {
        owner.scale
    } else {
        maximum
    };
    let initial = ages(owner, cut)?;
    let mut violating = Vec::new();
    for region in classes(owner, initial, ceiling)? {
        let start = owner.copy_zone(&region)?;
        if accepting(owner, machine, cut.state, final_letter, start, ceiling)? {
            if let Some(cell) = pull_back(owner, cut, &region)? {
                owner.reserve(&mut violating, 1)?;
                violating.push(cell);
            }
        }
    }
    Ok(violating)
}

struct Frontier<S> {
    state: S,
    resets: Vec<usize>,
    schedules: Cell,
}

impl<S> Frontier<S> {
    fn clock_origin(&self, clock: usize, position: usize) -> Result<usize, Stop> {
        match clock.checked_sub(1) {
            Some(index) => self.resets.get(index).copied().ok_or_else(broken),
            None => Ok(position),
        }
    }
}

/// Read a single original instance and fixed activation environment. Every
/// branch keeps an exact restriction of the same input timestamp vector.
pub(super) fn violating_word<S: Eq>(
    owner: &mut PlanZones<'_, '_>,
    machine: &mut impl IdleNegation<State = S>,
    initial: S,
    letters: &[Letter],
    timestamps: &Cell,
    maximum: Option<&Integer>,
) -> Result<Vec<Cell>, Stop> {
    if letters.is_empty() || timestamps.dim() != owner.cut + 1 || letters.len() > timestamps.dim()
        || (maximum.is_some() && timestamps.dim() != letters.len())
    {
        return Err(broken());
    }
    let mut resets = Vec::new();
    owner.reserve(&mut resets, machine.clock_count())?;
    resets.resize(machine.clock_count(), 0);
    let mut frontier = Vec::new();
    owner.reserve(&mut frontier, 1)?;
    frontier.push(Frontier {
        state: initial,
        resets,
        schedules: owner.copy_zone(timestamps)?,
    });
    for (position, &letter) in letters.iter().enumerate() {
        let mut next = Vec::new();
        for branch in frontier {
            owner.visit()?;
            for edge in machine.successors(&branch.state, letter, owner)? {
                let mut schedules = owner.copy_zone(&branch.schedules)?;
                for test in &edge.guards {
                    owner.visit()?;
                    let left = branch.clock_origin(test.left, position)?;
                    let right = branch.clock_origin(test.right, position)?;
                    owner.constrain_dense(&mut schedules, right, left, &test.bound, test.strict)?;
                    if schedules.is_empty() {
                        break;
                    }
                }
                if schedules.is_empty() {
                    continue;
                }
                let mut resets = Vec::new();
                owner.reserve(&mut resets, branch.resets.len())?;
                resets.extend_from_slice(&branch.resets);
                for clock in edge.resets {
                    let index = clock.checked_sub(1).ok_or_else(broken)?;
                    *resets.get_mut(index).ok_or_else(broken)? = position;
                }
                owner.reserve(&mut next, 1)?;
                next.push(Frontier {
                    state: edge.target,
                    resets,
                    schedules,
                });
            }
        }
        frontier = next;
    }
    let final_letter = *letters.last().ok_or_else(broken)?;
    let mut bad = Vec::new();
    for branch in frontier {
        let Some(maximum) = maximum else {
            if machine.completed_witness(&branch.state, owner)? {
                owner.reserve(&mut bad, 1)?;
                bad.push(branch.schedules);
            }
            continue;
        };
        let pieces = violating(
            owner,
            machine,
            &Cut {
                state: &branch.state,
                resets: &branch.resets,
                schedules: &branch.schedules,
            },
            final_letter,
            maximum,
        )?;
        owner.reserve(&mut bad, pieces.len())?;
        bad.extend(pieces);
    }
    Ok(bad)
}
