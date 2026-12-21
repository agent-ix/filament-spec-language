// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent position transitions for the dense policy negation.

use filament_exact::Integer;
use fsl_eval::automaton::{Atom, AutomatonError};
use fsl_eval::simulation::model::{plan_zone::JointClockZone, PlanRegionFailure};

use super::{
    layout::{Formula, Occurrence, Program, TimedWindow},
    product::{Edge, IdleNegation, Test},
    Letter, PlanZones,
};

mod future;
use future::Future;

type Stop = PlanRegionFailure;

#[derive(Eq, PartialEq)]
pub(super) struct Control {
    started: bool,
    chosen: bool,
    marks: Vec<bool>,
    live: Vec<Vec<usize>>,
}

#[derive(Clone, Copy)]
enum Demand {
    Unread,
    True,
    False,
}

struct Branch {
    control: Control,
    tests: Vec<Test>,
    resets: Vec<usize>,
    demand: Vec<Demand>,
    values: Vec<bool>,
}

impl Program {
    pub(super) fn initial(&self, owner: &mut PlanZones<'_, '_, '_>) -> Result<Control, Stop> {
        let mut live = Vec::new();
        owner.reserve(&mut live, self.expressions.len())?;
        live.resize_with(self.expressions.len(), Vec::new);
        Ok(Control {
            started: false,
            chosen: false,
            marks: filled(owner, self.acceptance, false)?,
            live,
        })
    }
}

impl IdleNegation for Program {
    type State = Control;

    fn copy_state(
        &self,
        source: &Control,
        owner: &mut PlanZones<'_, '_, '_>,
    ) -> Result<Control, Stop> {
        source.copy(owner)
    }

    fn clock_count(&self) -> usize {
        self.next_clock - 1
    }

    fn acceptance_sets(&self) -> usize {
        self.acceptance
    }

    fn accepting(&self, state: &Control, set: usize) -> bool {
        state.marks[set]
    }

    fn completed_witness(
        &self,
        state: &Control,
        owner: &mut PlanZones<'_, '_, '_>,
    ) -> Result<bool, Stop> {
        if !state.started || (self.each && !state.chosen) {
            return Ok(false);
        }
        for (expression, slots) in self.expressions.iter().zip(&state.live) {
            owner.visit()?;
            if matches!(expression, Formula::Future { .. }) && !slots.is_empty() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn successors(
        &mut self,
        state: &Control,
        letter: Letter,
        owner: &mut PlanZones<'_, '_, '_>,
    ) -> Result<Vec<Edge<Control>>, Stop> {
        let origin = !state.started;
        let mut branch = Branch {
            control: state.copy(owner)?,
            tests: Vec::new(),
            resets: Vec::new(),
            demand: filled(owner, self.expressions.len(), Demand::Unread)?,
            values: filled(owner, self.expressions.len(), false)?,
        };
        branch.control.started = true;
        branch.control.marks.fill(false);
        let mut branches = Vec::new();
        if self.each {
            let gate = Atom::new(self.atoms.len())?;
            if !state.chosen && letter.holds(gate) {
                let mut start = branch.copy(owner)?;
                start.control.chosen = true;
                start.demand[0] = Demand::True;
                append(owner, &mut branches, start)?;
            }
            branch.control.marks[0] = state.chosen;
        } else if origin {
            branch.demand[0] = Demand::True;
        }
        append(owner, &mut branches, branch)?;

        // Past operands are state formulas. Their truth and trackers are
        // established before any future obligation reads the current position.
        for (id, expression) in self.expressions.iter().enumerate().rev() {
            let mut next = Vec::new();
            for mut branch in branches {
                owner.visit()?;
                match expression {
                    Formula::Past {
                        layout,
                        left,
                        right,
                    } => {
                        let operands = Operands {
                            held: left.is_none_or(|i| branch.values[i]),
                            witness: branch.values[*right],
                        };
                        past(owner, branch, id, layout, origin, operands, &mut next)?;
                    }
                    _ => {
                        branch.values[id] = match *expression {
                            Formula::Constant(value) => value,
                            Formula::Atom(atom) => letter.holds(atom),
                            Formula::Not(inner) => !branch.values[inner],
                            Formula::And(left, right) => {
                                branch.values[left] && branch.values[right]
                            }
                            Formula::Or(left, right) => branch.values[left] || branch.values[right],
                            Formula::Future { .. } => false,
                            Formula::Past { .. } => unreachable!(),
                        };
                        append(owner, &mut next, branch)?;
                    }
                }
            }
            branches = next;
        }
        for (id, expression) in self.expressions.iter().enumerate() {
            let mut next = Vec::new();
            for branch in branches {
                owner.visit()?;
                advance(owner, branch, id, expression, &mut next)?;
            }
            branches = next;
        }
        let mut edges = Vec::new();
        owner.reserve(&mut edges, branches.len())?;
        edges.extend(branches.into_iter().map(|branch| Edge {
            target: branch.control,
            guards: branch.tests,
            resets: branch.resets,
        }));
        Ok(edges)
    }
}

fn filled<T: Copy>(
    owner: &mut PlanZones<'_, '_, '_>,
    length: usize,
    value: T,
) -> Result<Vec<T>, Stop> {
    let mut values = Vec::new();
    owner.reserve(&mut values, length)?;
    values.resize(length, value);
    Ok(values)
}

fn copy<T: Copy>(owner: &mut PlanZones<'_, '_, '_>, values: &[T]) -> Result<Vec<T>, Stop> {
    let mut result = Vec::new();
    owner.reserve(&mut result, values.len())?;
    result.extend_from_slice(values);
    Ok(result)
}

fn append<T>(owner: &mut PlanZones<'_, '_, '_>, values: &mut Vec<T>, value: T) -> Result<(), Stop> {
    owner.reserve(values, 1)?;
    values.push(value);
    Ok(())
}

impl Control {
    fn copy(&self, owner: &mut PlanZones<'_, '_, '_>) -> Result<Self, Stop> {
        let mut live = Vec::new();
        owner.reserve(&mut live, self.live.len())?;
        for slots in &self.live {
            live.push(copy(owner, slots)?);
        }
        Ok(Self {
            started: self.started,
            chosen: self.chosen,
            marks: copy(owner, &self.marks)?,
            live,
        })
    }
}

impl Branch {
    fn copy(&self, owner: &mut PlanZones<'_, '_, '_>) -> Result<Self, Stop> {
        let mut tests = Vec::new();
        owner.reserve(&mut tests, self.tests.len())?;
        for test in &self.tests {
            tests.push(Test::owned(
                owner,
                test.left,
                test.right,
                &test.bound,
                test.strict,
            )?);
        }
        Ok(Self {
            control: self.control.copy(owner)?,
            tests,
            resets: copy(owner, &self.resets)?,
            demand: copy(owner, &self.demand)?,
            values: copy(owner, &self.values)?,
        })
    }

    fn require(&mut self, id: Occurrence, value: bool) -> bool {
        let slot = &mut self.demand[id];
        match (*slot, value) {
            (Demand::False, true) | (Demand::True, false) => false,
            (_, value) => {
                *slot = if value { Demand::True } else { Demand::False };
                true
            }
        }
    }

    fn require_optional(&mut self, id: Option<Occurrence>, value: bool) -> bool {
        id.map_or(value, |id| self.require(id, value))
    }

    fn reset(&mut self, owner: &mut PlanZones<'_, '_, '_>, clock: usize) -> Result<(), Stop> {
        if clock != 0 && !self.resets.contains(&clock) {
            append(owner, &mut self.resets, clock)?;
        }
        Ok(())
    }

    fn age(&self, clock: usize) -> usize {
        if self.resets.contains(&clock) {
            0
        } else {
            clock
        }
    }
}

impl Test {
    fn owned(
        owner: &PlanZones<'_, '_, '_>,
        left: usize,
        right: usize,
        bound: &Integer,
        strict: bool,
    ) -> Result<Self, Stop> {
        Ok(Self {
            left,
            right,
            bound: owner.add_dense(bound, &Integer::zero())?,
            strict,
        })
    }
}

/// Split an exact bound and its logical complement. A clock reset in the
/// current transition is read at age zero by a newly started obligation.
fn split(
    owner: &mut PlanZones<'_, '_, '_>,
    mut branch: Branch,
    left: usize,
    right: usize,
    bound: &Integer,
    strict: bool,
) -> Result<(Option<Branch>, Option<Branch>), Stop> {
    let left = branch.age(left);
    let right = branch.age(right);
    if left == right {
        let order = owner.order_dense(&Integer::zero(), bound)?;
        let holds = order.is_lt() || (!strict && order.is_eq());
        return Ok(if holds {
            (Some(branch), None)
        } else {
            (None, Some(branch))
        });
    }
    let mut rejected = branch.copy(owner)?;
    let test = Test::owned(owner, left, right, bound, strict)?;
    let negated = owner.subtract_dense(&Integer::zero(), bound)?;
    let opposite = Test {
        left: right,
        right: left,
        bound: negated,
        strict: !strict,
    };
    append(owner, &mut branch.tests, test)?;
    append(owner, &mut rejected.tests, opposite)?;
    Ok((Some(branch), Some(rejected)))
}

#[derive(Clone, Copy)]
enum WindowPosition {
    Before,
    Within,
    After,
}

fn window(
    owner: &mut PlanZones<'_, '_, '_>,
    branch: Branch,
    layout: &TimedWindow,
    slot: usize,
    intersection: bool,
) -> Result<Vec<(Branch, WindowPosition)>, Stop> {
    let mut result = Vec::new();
    let Some(boundary) = &layout.boundary else {
        append(owner, &mut result, (branch, WindowPosition::Within))?;
        return Ok(result);
    };
    let (first, last) = layout.slot(slot).ok_or_else(invalid)?;
    let (lower, upper) = if intersection {
        (last, first)
    } else {
        (first, last)
    };
    let (not_after, after) = if let Some(bound) = &boundary.upper {
        split(owner, branch, upper, 0, bound, !boundary.upper_closed)?
    } else {
        (Some(branch), None)
    };
    if let Some(branch) = after {
        append(owner, &mut result, (branch, WindowPosition::After))?;
    }
    if let Some(branch) = not_after {
        let bound = owner.subtract_dense(&Integer::zero(), &boundary.lower)?;
        let (within, before) = split(owner, branch, 0, lower, &bound, !boundary.lower_closed)?;
        if let Some(branch) = within {
            append(owner, &mut result, (branch, WindowPosition::Within))?;
        }
        if let Some(branch) = before {
            append(owner, &mut result, (branch, WindowPosition::Before))?;
        }
    }
    Ok(result)
}

fn invalid() -> Stop {
    AutomatonError::Invariant {
        invariant: "independent-dense-transition-has-valid-occurrence-storage",
    }
    .into()
}

fn open(
    owner: &mut PlanZones<'_, '_, '_>,
    branch: &mut Branch,
    id: Occurrence,
    layout: &TimedWindow,
) -> Result<bool, Stop> {
    let Some(slot) = (0..layout.slots).find(|slot| !branch.control.live[id].contains(slot)) else {
        return Ok(false);
    };
    append(owner, &mut branch.control.live[id], slot)?;
    if let Some((first, last)) = layout.slot(slot) {
        branch.reset(owner, first)?;
        branch.reset(owner, last)?;
    }
    Ok(true)
}

fn retire(branch: &mut Branch, id: Occurrence, slot: usize) {
    branch.control.live[id].retain(|index| *index != slot);
}

/// The truth of a past operator's operands at the current position: whether
/// its left operand still holds and whether its right operand witnesses.
#[derive(Clone, Copy)]
struct Operands {
    held: bool,
    witness: bool,
}

fn past(
    owner: &mut PlanZones<'_, '_, '_>,
    mut branch: Branch,
    id: Occurrence,
    layout: &TimedWindow,
    origin: bool,
    operands: Operands,
    output: &mut Vec<Branch>,
) -> Result<(), Stop> {
    let Operands { held, witness } = operands;
    if layout.origin_only && !origin {
        return append(owner, output, branch);
    }
    if !held {
        branch.control.live[id].clear();
    }
    let mut survivors = Vec::new();
    branch.values[id] = false;
    let slots = copy(owner, &branch.control.live[id])?;
    append(owner, &mut survivors, branch)?;
    for slot in slots {
        let mut next = Vec::new();
        for branch in survivors {
            for (mut branch, position) in window(owner, branch, layout, slot, false)? {
                match position {
                    WindowPosition::Within => branch.values[id] = true,
                    WindowPosition::Before => {}
                    WindowPosition::After => retire(&mut branch, id, slot),
                }
                append(owner, &mut next, branch)?;
            }
        }
        survivors = next;
    }
    for mut branch in survivors {
        if !witness {
            append(owner, output, branch)?;
            continue;
        }
        match &layout.boundary {
            None => {
                branch.values[id] = true;
                if branch.control.live[id].is_empty() {
                    let _ = open(owner, &mut branch, id, layout)?;
                }
                append(owner, output, branch)?;
            }
            Some(bounds) if bounds.starts_at_zero() => {
                branch.values[id] = true;
                branch.control.live[id].clear();
                let _ = open(owner, &mut branch, id, layout)?;
                append(owner, output, branch)?;
            }
            Some(bounds) if bounds.upper.is_none() || layout.origin_only => {
                if branch.control.live[id].is_empty() {
                    let _ = open(owner, &mut branch, id, layout)?;
                }
                append(owner, output, branch)?;
            }
            Some(_) => {
                for branch in merge_union(owner, branch, id, layout)? {
                    append(owner, output, branch)?;
                }
            }
        }
    }
    Ok(())
}

/// Introduce a fresh window or merge into the last union block exactly when
/// the translated intervals cover their meeting point.
fn merge_union(
    owner: &mut PlanZones<'_, '_, '_>,
    mut branch: Branch,
    id: Occurrence,
    layout: &TimedWindow,
) -> Result<Vec<Branch>, Stop> {
    let mut output = Vec::new();
    if let Some(last_slot) = branch.control.live[id].last().copied() {
        let boundary = layout.boundary.as_ref().ok_or_else(invalid)?;
        let width = boundary.width.as_ref().ok_or_else(invalid)?;
        let (_, last) = layout.slot(last_slot).ok_or_else(invalid)?;
        let strict = !boundary.lower_closed && !boundary.upper_closed;
        let (join, fresh) = split(owner, branch, last, 0, width, strict)?;
        if let Some(mut join) = join {
            join.reset(owner, last)?;
            append(owner, &mut output, join)?;
        }
        if let Some(mut fresh) = fresh {
            if open(owner, &mut fresh, id, layout)? {
                append(owner, &mut output, fresh)?;
            }
        }
    } else if open(owner, &mut branch, id, layout)? {
        append(owner, &mut output, branch)?;
    }
    Ok(output)
}

fn advance(
    owner: &mut PlanZones<'_, '_, '_>,
    mut branch: Branch,
    id: Occurrence,
    expression: &Formula,
    output: &mut Vec<Branch>,
) -> Result<(), Stop> {
    let demand = branch.demand[id];
    let value = matches!(demand, Demand::True);
    match expression {
        Formula::Future {
            until,
            left,
            right,
            layout,
            acceptance,
        } => {
            if matches!(demand, Demand::False) {
                return Err(invalid());
            }
            let task = Future {
                id,
                left: *left,
                right: *right,
                layout,
                acceptance: *acceptance,
            };
            if *until {
                return task.until(owner, branch, value, output);
            }
            return task.release(owner, branch, value, output);
        }
        _ if matches!(demand, Demand::Unread) => {}
        Formula::Not(inner) => {
            if !branch.require(*inner, !value) {
                return Ok(());
            }
        }
        Formula::And(left, right) | Formula::Or(left, right) => {
            let conjunctive = matches!(expression, Formula::And(_, _)) == value;
            if conjunctive {
                if !(branch.require(*left, value) && branch.require(*right, value)) {
                    return Ok(());
                }
            } else {
                let mut alternative = branch.copy(owner)?;
                if alternative.require(*left, value) {
                    append(owner, output, alternative)?;
                }
                if !branch.require(*right, value) {
                    return Ok(());
                }
            }
        }
        Formula::Constant(_) | Formula::Atom(_) | Formula::Past { .. } => {
            if branch.values[id] != value {
                return Ok(());
            }
        }
    }
    append(owner, output, branch)
}
