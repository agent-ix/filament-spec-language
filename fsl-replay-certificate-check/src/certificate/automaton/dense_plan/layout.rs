// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clock layout for each occurrence of the checker's dense policy negation.

use filament_checked::model::temporal::{
    Activation, CheckedInterval, CheckedTemporalClause, FormulaNodeId, TemporalProfile,
};
use filament_exact::{Integer, NonZeroInteger, Rational};
use fsl_eval::automaton::{
    fund_plan_matrix, plan_clock_bound, Atom, AutomatonError, PolicyStateError,
};
use fsl_eval::simulation::model::{plan_zone::JointClockZone, PlanRegionFailure};

use super::super::formula::{lower_plan, AutomatonNodeId, FutureKind, Ir, Node};
use super::PlanZones;

type Stop = PlanRegionFailure;

pub(super) type Occurrence = usize;

#[derive(Debug)]
pub(super) enum Formula {
    Constant(bool),
    Atom(Atom),
    Not(Occurrence),
    And(Occurrence, Occurrence),
    Or(Occurrence, Occurrence),
    Past {
        left: Option<Occurrence>,
        right: Occurrence,
        layout: TimedWindow,
    },
    Future {
        until: bool,
        left: Option<Occurrence>,
        right: Occurrence,
        layout: TimedWindow,
        acceptance: Option<usize>,
    },
}

#[derive(Debug)]
pub(super) struct TimedWindow {
    pub(super) boundary: Option<Boundary>,
    pub(super) origin_only: bool,
    /// First real zone clock, followed by indexed slots. A two-clock
    /// slot stores a block's first and last reset origins.
    pub(super) first_clock: usize,
    pub(super) slots: usize,
    pub(super) clocks_per_slot: usize,
}

impl TimedWindow {
    pub(super) fn slot(&self, index: usize) -> Option<(usize, usize)> {
        if self.clocks_per_slot == 0 || index >= self.slots {
            return None;
        }
        let first = self.first_clock + index * self.clocks_per_slot;
        let last = first + self.clocks_per_slot - 1;
        Some((first, last))
    }
}

#[derive(Debug)]
pub(super) struct Boundary {
    pub(super) lower: Integer,
    pub(super) lower_closed: bool,
    pub(super) upper: Option<Integer>,
    pub(super) upper_closed: bool,
}

impl Boundary {
    pub(super) fn from_zero(&self) -> bool {
        self.lower_closed && self.lower.is_zero()
    }
}

pub(super) struct Program {
    /// Parents precede their operand occurrences, with the body at index 0.
    pub(super) expressions: Vec<Formula>,
    pub(super) atoms: Vec<FormulaNodeId>,
    pub(super) each: bool,
    pub(super) next_clock: usize,
    pub(super) acceptance: usize,
    pub(super) maximum: Integer,
}

#[derive(Clone, Copy)]
struct Pending {
    node: AutomatonNodeId,
    repeated: bool,
    after_origin: bool,
}

struct Layout<'a, 'b, 's, 'm> {
    clause: &'a CheckedTemporalClause,
    ir: Ir<usize>,
    program: Program,
    pending: Vec<Pending>,
    owner: &'b mut PlanZones<'s, 'm>,
}

fn invalid() -> Stop {
    AutomatonError::Invariant {
        invariant: "dense-policy-occurrence-is-in-its-checked-formula",
    }
    .into()
}

pub(super) fn compile(
    clause: &CheckedTemporalClause,
    owner: &mut PlanZones<'_, '_>,
) -> Result<Program, Stop> {
    if clause.profile() != TemporalProfile::Timed || !clause.fairness().is_empty() {
        return Err(AutomatonError::ProfileNotTranslated {
            profile: clause.profile(),
        }
        .into());
    }
    let lowered = lower_plan(clause.formula(), false, |index, _| Ok(index))?;
    let each = matches!(clause.activation(), Activation::Each { .. });
    if each {
        Atom::new(lowered.atoms.len())?;
    }
    let mut compiler = Layout {
        clause,
        ir: lowered.ir,
        program: Program {
            expressions: Vec::new(),
            atoms: lowered.atoms,
            each,
            next_clock: 1,
            acceptance: usize::from(each),
            maximum: Integer::zero(),
        },
        pending: Vec::new(),
        owner,
    };
    compiler.push(lowered.negative, false, each)?;
    let mut position = 0;
    while let Some(&pending) = compiler.pending.get(position) {
        compiler.owner.visit()?;
        let expression = compiler.expression(pending)?;
        compiler
            .owner
            .reserve(&mut compiler.program.expressions, 1)?;
        compiler.program.expressions.push(expression);
        position += 1;
    }
    Ok(compiler.program)
}

impl Layout<'_, '_, '_, '_> {
    /// Interning the Boolean arena does not merge independent timed starts.
    /// A child is opened at every use in this occurrence tree.
    fn push(
        &mut self,
        node: AutomatonNodeId,
        repeated: bool,
        after_origin: bool,
    ) -> Result<Occurrence, Stop> {
        self.owner.reserve(&mut self.pending, 1)?;
        let id = self.pending.len();
        self.pending.push(Pending {
            node,
            repeated,
            after_origin,
        });
        Ok(id)
    }

    fn expression(&mut self, pending: Pending) -> Result<Formula, Stop> {
        let same =
            |owner: &mut Self, child| owner.push(child, pending.repeated, pending.after_origin);
        Ok(match self.ir.node(pending.node)? {
            Node::Constant(value) => Formula::Constant(value),
            Node::Atom(atom) => Formula::Atom(atom),
            Node::Not(inner) => Formula::Not(same(self, inner)?),
            Node::And(left, right) => Formula::And(same(self, left)?, same(self, right)?),
            Node::Or(left, right) => Formula::Or(same(self, left)?, same(self, right)?),
            Node::Past {
                window,
                left,
                right,
                ..
            } => Formula::Past {
                left: left.map(|child| same(self, child)).transpose()?,
                right: same(self, right)?,
                layout: self.window(window, pending.after_origin, false, !pending.after_origin)?,
            },
            Node::Future {
                kind,
                window,
                left,
                right,
            } => {
                let until = matches!(kind, FutureKind::Eventually | FutureKind::Until);
                let layout = self.window(window, pending.repeated, until, false)?;
                let acceptance = if until
                    && layout
                        .boundary
                        .as_ref()
                        .is_none_or(|bound| bound.upper.is_none())
                {
                    let id = self.program.acceptance;
                    self.program.acceptance = id.checked_add(1).ok_or_else(invalid)?;
                    Some(id)
                } else {
                    None
                };
                Formula::Future {
                    until,
                    left: left
                        .map(|child| self.push(child, pending.repeated || until, true))
                        .transpose()?,
                    right: self.push(right, pending.repeated || !until, true)?,
                    layout,
                    acceptance,
                }
            }
        })
    }

    fn scaled(&self, value: &Rational) -> Result<Integer, Stop> {
        let (_, _, scaled) = plan_clock_bound(self.owner.system, self.owner.scale, 0, 0, 0, value)?;
        Ok(scaled)
    }

    fn window(
        &mut self,
        index: usize,
        repeated: bool,
        until: bool,
        origin_only: bool,
    ) -> Result<TimedWindow, Stop> {
        use filament_checked::model::temporal::FormulaNode;
        let source = self
            .clause
            .formula()
            .nodes()
            .get(index)
            .ok_or_else(invalid)?;
        let interval = match source {
            FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => interval,
            _ => return Err(invalid()),
        };
        let Some(CheckedInterval::Timed(interval)) = interval else {
            if interval.is_some() {
                return Err(invalid());
            }
            return Ok(TimedWindow {
                boundary: None,
                origin_only,
                first_clock: self.program.next_clock,
                slots: 1,
                clocks_per_slot: 0,
            });
        };
        let boundary = Boundary {
            lower: self.scaled(interval.lower())?,
            lower_closed: interval.lower_closed(),
            upper: interval
                .upper()
                .map(|value| self.scaled(value))
                .transpose()?,
            upper_closed: interval.upper_closed(),
        };
        self.program.maximum = self
            .program
            .maximum
            .clone()
            .max(boundary.upper.as_ref().unwrap_or(&boundary.lower).clone());
        let (slots, clocks_per_slot) = match &boundary.upper {
            Some(upper) if repeated && !boundary.from_zero() => {
                let width = upper.sub(&boundary.lower);
                if width.is_zero() {
                    return Err(AutomatonError::RepeatedPunctualInterval.into());
                }
                let spread = self.spread(&boundary, &width)?;
                let slots = if until {
                    spread.saturating_mul(2)
                } else {
                    spread
                };
                (slots.saturating_add(1), 2)
            }
            _ => (1, 1),
        };
        let first_clock = self.program.next_clock;
        let next = first_clock.saturating_add(slots.saturating_mul(clocks_per_slot));
        if next > 65 {
            return Err(AutomatonError::ClockLimit {
                clocks: next - 1,
                limit: 64,
            }
            .into());
        }
        self.program.next_clock = next;
        Ok(TimedWindow {
            boundary: Some(boundary),
            origin_only,
            first_clock,
            slots,
            clocks_per_slot,
        })
    }

    fn spread(&self, boundary: &Boundary, width: &Integer) -> Result<usize, Stop> {
        fund_plan_matrix(self.owner.system, |admission, _| {
            admission.integer(&boundary.lower)?;
            admission.integer(width)?;
            admission.work(
                boundary
                    .lower
                    .magnitude_bits()
                    .div_ceil(32)
                    .max(1)
                    .saturating_mul(width.magnitude_bits().div_ceil(32).max(1)),
            )
        })?
        .map_err(|_| PolicyStateError::Invalid)?;
        let width = NonZeroInteger::try_from(width).map_err(|_| invalid())?;
        let (floor, remainder) = boundary.lower.div_mod_floor(width);
        let floor = floor
            .to_u64()
            .and_then(|value| usize::try_from(value).ok())
            .unwrap_or(usize::MAX);
        let closed = boundary.lower_closed || boundary.upper_closed;
        Ok(if closed && remainder.is_zero() {
            floor.max(1)
        } else {
            floor.saturating_add(1)
        })
    }
}
