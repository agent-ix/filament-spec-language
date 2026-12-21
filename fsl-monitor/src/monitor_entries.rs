// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-251 "Transitions": the four state-passing entries of a tick-monitor
//! plan, written as complete-V1 source over the ordinary checked expression
//! contract, so that the one checker, lowering and emitter give them their
//! types, node keys and wire form, and `fsl-eval`'s function evaluator runs
//! them (FR-251-AC-7). No statement vocabulary is used: an assignment is a
//! record construction, a branch an `if`, a loop a `fold` over a sequence
//! bounded by its capacity premise, a push `flatten(sequence[s, sequence[x]])`.
//!
//! Two record fields FR-487 names are reserved words of the complete-V1
//! surface (`origin`, `value`), so no record declaration can spell them
//! (FSpec shared-grammar "reserved words"); until the surface admits them
//! as field names the generated records spell them `origin_tick` and
//! `amount`. [`WIRE_FIELD_NAMES`] is the one place that records the
//! correspondence.
//!
//! The program covers the whole formula language. Every interval operator, at
//! any depth, owns a buffer (`buffer_<n>` of the state, `n` its position in
//! the plan's buffer table) whose entries carry the global event position
//! and the atoms of one event; the value of an operator at a position is a
//! pure function that folds its buffer and reads the operators below it at
//! the entry's position. An unbounded operator keeps one `activations`
//! element per live instance: its accumulators and its position, which is
//! `State.event_position` when the instance was created (FSpec FR-487
//! "status" is any record; the position is the field `position` of the
//! status). A root that is not an interval operator is such an instance too,
//! carrying the atoms of its activating event.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use crate::exact::ExactContext;
use filament_checked::model::temporal::{Activation, FormulaNode, FormulaNodeId};
use filament_exact::{Bounds, Rational, Stop, StorageBudget};
use filament_walk::drop_children;
use fsl_eval::temporal::{operator_parts, temporal_leaves, TickBound, TickShape};
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use fsl_replay::{MonitorPlanRefusal, TimedMonitorPlan};
use ix_trace_rs::implements;

/// A Boolean expression over `holds` atoms and the temporal operators below
/// an operator, as the operand of that operator (or the clause root).
///
/// Its nesting is the formula's, so it is as deep as the clause author
/// wrote it. `Clone`, `PartialEq`, `Debug` and `Drop` walk it on a heap
/// stack, so an expression of any depth uses a small fixed native stack;
/// `Debug` writes the text the derived form would.
#[derive(Eq)]
pub enum Expr {
    /// `true` or `false`.
    Const(bool),
    /// An aggregate atom: the program carries no admitted window for it, so
    /// it is unknown at every position, as the reference evaluator has it.
    Unknown,
    /// The `holds` atom with this formula arena index.
    Atom(usize),
    /// The temporal operator with this formula arena index.
    Leaf(usize),
    /// `not`.
    Not(Box<Expr>),
    /// `and`.
    And(Box<Expr>, Box<Expr>),
    /// `or`.
    Or(Box<Expr>, Box<Expr>),
    /// `implies`.
    Implies(Box<Expr>, Box<Expr>),
}

/// The operator of a compound [`Expr`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Op {
    Not,
    And,
    Or,
    Implies,
}

impl Op {
    /// The compound expression of this operator over `operands` (one for
    /// `not`, two otherwise), moving them out.
    fn build(self, operands: &mut [Expr]) -> Expr {
        let mut take = |at: usize| Box::new(std::mem::replace(&mut operands[at], Expr::Unknown));
        match self {
            Self::Not => Expr::Not(take(0)),
            Self::And => Expr::And(take(0), take(1)),
            Self::Or => Expr::Or(take(0), take(1)),
            Self::Implies => Expr::Implies(take(0), take(1)),
        }
    }
}

impl Expr {
    /// The operator and operands of a compound expression; `None` for a
    /// leaf.
    fn compound(&self) -> Option<(Op, &Expr, Option<&Expr>)> {
        match self {
            Self::Not(a) => Some((Op::Not, a, None)),
            Self::And(a, b) => Some((Op::And, a, Some(b))),
            Self::Or(a, b) => Some((Op::Or, a, Some(b))),
            Self::Implies(a, b) => Some((Op::Implies, a, Some(b))),
            Self::Const(_) | Self::Unknown | Self::Atom(_) | Self::Leaf(_) => None,
        }
    }

    /// A copy of a leaf; `None` for a compound expression.
    fn leaf(&self) -> Option<Self> {
        match self {
            Self::Const(value) => Some(Self::Const(*value)),
            Self::Unknown => Some(Self::Unknown),
            Self::Atom(index) => Some(Self::Atom(*index)),
            Self::Leaf(index) => Some(Self::Leaf(*index)),
            Self::Not(_) | Self::And(..) | Self::Or(..) | Self::Implies(..) => None,
        }
    }

    /// Push the temporal operators this expression reads onto `out`, left
    /// operand first, in the order they occur.
    fn leaves(&self, out: &mut Vec<usize>) {
        let mut pending = vec![self];
        while let Some(expr) = pending.pop() {
            if let Self::Leaf(node) = expr {
                out.push(*node);
            } else if let Some((_, a, b)) = expr.compound() {
                pending.extend(b);
                pending.push(a);
            }
        }
    }
}

/// The copy [`Expr::clone`] builds, bottom-up.
struct Copying<'e>(std::marker::PhantomData<&'e Expr>);

impl<'e> Fold for Copying<'e> {
    type Node = &'e Expr;
    type Frame = Op;
    type Out = Expr;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        expr: &'e Expr,
        kids: &mut Kids<'_, '_, &'e Expr>,
    ) -> Result<Entered<Op, Expr>, Self::Err> {
        Ok(match expr.compound() {
            Some((op, a, b)) => {
                kids.push(a);
                kids.extend(b);
                Entered::Open(op)
            }
            None => Entered::Done(expr.leaf().unwrap_or(Expr::Unknown)),
        })
    }

    fn exit(&mut self, op: Op, kids: &mut [Expr]) -> Result<Expr, Self::Err> {
        Ok(op.build(kids))
    }
}

impl Clone for Expr {
    fn clone(&self) -> Self {
        let Ok(copy) = fold(&mut Copying(std::marker::PhantomData), self);
        copy
    }
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        let mut pairs = vec![(self, other)];
        while let Some((left, right)) = pairs.pop() {
            match (left.compound(), right.compound()) {
                (None, None) => {
                    let same = match (left, right) {
                        (Self::Const(a), Self::Const(b)) => a == b,
                        (Self::Unknown, Self::Unknown) => true,
                        (Self::Atom(a), Self::Atom(b)) | (Self::Leaf(a), Self::Leaf(b)) => a == b,
                        _ => false,
                    };
                    if !same {
                        return false;
                    }
                }
                (Some((left_op, la, lb)), Some((right_op, ra, rb))) if left_op == right_op => {
                    pairs.push((la, ra));
                    if let (Some(lb), Some(rb)) = (lb, rb) {
                        pairs.push((lb, rb));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl std::fmt::Debug for Expr {
    /// The derived form, written from a heap stack.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        debug_tree(f, self, |expr| match expr {
            Self::Unknown => DebugNode::unit("Unknown"),
            Self::Const(value) => DebugNode::tuple("Const", [DebugField::Value(value)]),
            Self::Atom(index) => DebugNode::tuple("Atom", [DebugField::Value(index)]),
            Self::Leaf(index) => DebugNode::tuple("Leaf", [DebugField::Value(index)]),
            Self::Not(a) => DebugNode::tuple("Not", [DebugField::Node(&**a)]),
            Self::And(a, b) => {
                DebugNode::tuple("And", [DebugField::Node(&**a), DebugField::Node(&**b)])
            }
            Self::Or(a, b) => {
                DebugNode::tuple("Or", [DebugField::Node(&**a), DebugField::Node(&**b)])
            }
            Self::Implies(a, b) => {
                DebugNode::tuple("Implies", [DebugField::Node(&**a), DebugField::Node(&**b)])
            }
        })
    }
}

impl Drop for Expr {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |expr, out| match expr {
            Self::Not(a) => out.push(std::mem::replace(&mut **a, Self::Unknown)),
            Self::And(a, b) | Self::Or(a, b) | Self::Implies(a, b) => {
                out.push(std::mem::replace(&mut **a, Self::Unknown));
                out.push(std::mem::replace(&mut **b, Self::Unknown));
            }
            Self::Const(_) | Self::Unknown | Self::Atom(_) | Self::Leaf(_) => {}
        });
    }
}

/// The integer thresholds that decide a pair of ticks against an interval
/// under the widened cover (FSpec FR-160 "Counter-tick intervals and
/// endpoints"), derived exactly by the producer from the rational bounds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Thresholds {
    /// Smallest offset every point of which is at or above the lower bound.
    pub all_lo: i128,
    /// Largest offset every point of which is at or below the upper bound.
    pub all_hi: i128,
    /// Largest offset that lies wholly below the lower bound.
    pub none_lo: i128,
    /// Smallest offset that lies wholly above the upper bound.
    pub none_hi: i128,
    /// Whether the offset 0 of an event with itself is in the interval.
    pub zero_in: bool,
    /// Smallest offset every point of which is at or above the lower bound,
    /// for the left operand of a binary operator (ADR-018 IV-2: it ranges
    /// over distances from the lower bound on, the bound's closedness aside).
    pub guard_lo: i128,
    /// Largest offset that lies wholly below the lower bound, for the same.
    pub guard_none: i128,
    /// Whether the lower bound is above 0, so the left operand is bounded below.
    pub guarded: bool,
}

/// Whether one interval endpoint includes its boundary value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EndpointClosure {
    /// The endpoint value belongs to the interval.
    Closed,
    /// The endpoint value does not belong to the interval.
    Open,
}

/// The timing interpretation used to derive tick thresholds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PositionAccuracy {
    /// Positions are exact instants.
    Exact,
    /// Positions use the widened uncertainty cover.
    Cover,
}

/// What an interval operator adds to a temporal operator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IntervalSpec {
    /// The decision thresholds.
    pub thresholds: Thresholds,
    /// The buffer capacity premise.
    pub capacity: u64,
    /// The ticks an entry is retained for (`ceil` of the exact retention).
    pub retention: i128,
    /// The ticks after which an instance is settled by time, if it is.
    pub lookahead: Option<i128>,
}

/// One temporal operator of the clause.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NodeSpec {
    /// The formula arena index, the instance's `subformula`.
    pub id: usize,
    /// Whether the operator looks to later events.
    pub future: bool,
    /// Whether the operator is the dual (`always`, `historically`,
    /// `release`, `triggered`).
    pub dual: bool,
    /// The left operand of a binary operator.
    pub phi: Option<Expr>,
    /// The (right) operand.
    pub psi: Expr,
    /// The interval and buffer of an interval operator; `None` on an
    /// unbounded one.
    pub interval: Option<IntervalSpec>,
    /// For an unbounded operator, the interval operator whose buffer carries
    /// its operands' events.
    pub carrier: Option<usize>,
    /// Whether the operator is an unbounded past operator: its buffer holds a
    /// summary cell as its first element (FR-251 "Summary cell").
    pub summary: bool,
    /// For an unbounded future operator with a lower bound (`[a, *]`), the
    /// thresholds that decide whether an event is at a distance of at least
    /// `a` from the instance's origin.
    pub start: Option<Thresholds>,
}

/// How the clause activates its root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ActivationKind {
    /// At the first event only.
    Origin,
    /// At every event.
    Each,
    /// At every event at which the guard holds.
    EachGuarded,
}

/// The clause text the atoms are evaluated from: the entries call one
/// helper per atom over the clause's own parameters, with the atom's
/// expression exactly as authored.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClauseSource {
    /// The clause parameters as `(name, type text)`; they are the fields of
    /// the `Inputs` record, one per admitted value.
    pub parameters: Vec<(String, String)>,
    /// The authored expression of each `holds` atom, by formula index.
    pub atoms: Vec<(usize, String)>,
    /// The authored activation guard, if the clause has one.
    pub guard: Option<String>,
    /// The unit's profile alias that admits the clause's model reads.
    pub profile: String,
}

/// Everything the source generator needs.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EntrySpec {
    /// The atoms' formula indices, in input-field order.
    pub atoms: Vec<usize>,
    /// The temporal operators, by ascending formula index.
    pub nodes: Vec<NodeSpec>,
    /// The formula root's arena index.
    pub root: usize,
    /// The root as an expression when it is not a temporal operator.
    pub root_expr: Option<Expr>,
    /// The clause activation.
    pub activation: ActivationKind,
    /// The subject text each result carries.
    pub subject: String,
    /// The plan's `max_reading_gap`.
    pub max_reading_gap: u64,
    /// The plan's `activation_capacity`.
    pub activation_capacity: u64,
    /// The clause's own parameters and `holds` expressions, when the atoms
    /// are evaluated by the entries (FSL FR-251 "Entry bindings").
    pub clause: Option<ClauseSource>,
    /// The `holds` atoms with no admitted projection (FSpec FR-487-AC-12),
    /// by formula index: an instance that reads one settles
    /// `Incomplete(LimitReached{atom_projection})`.
    pub unprojectable: Vec<usize>,
    /// The declared tick unit, which the generated unit mentions so the
    /// graph holds its node (the plan root's `tick_unit` binding).
    pub tick_unit: Option<String>,
}

/// Why the entries cannot be generated for a clause.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EntryRefusal {
    /// An unbounded operator whose operands hold another unbounded operator.
    #[error("unbounded operator {node} has an unbounded operator in its operands")]
    UnboundedOverUnbounded {
        /// The formula arena index.
        node: usize,
    },
    /// A tick threshold does not fit the generated integers.
    #[error("the ticks of operator {node} do not fit the generated integers")]
    TickRange {
        /// The formula arena index.
        node: usize,
    },
    /// An interval operator has no row in the plan's buffer table.
    #[error("interval operator {node} has no buffer capacity")]
    MissingBuffer {
        /// The formula arena index.
        node: usize,
    },
}

/// A refusal or bounded stop while deriving a monitor entry specification.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EntryError {
    /// The plan contains a construct the entry generator cannot represent.
    #[error(transparent)]
    Refused(#[from] EntryRefusal),
    /// A bounded exact operation stopped while deriving the specification.
    #[error("bounded exact operation stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for EntryError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<EntryRefusal> for MonitorPlanRefusal {
    fn from(refusal: EntryRefusal) -> Self {
        match refusal {
            EntryRefusal::UnboundedOverUnbounded { node } => Self::UnboundedOverUnbounded { node },
            EntryRefusal::TickRange { node } => Self::TickRange { node },
            EntryRefusal::MissingBuffer { node } => Self::MissingBuffer { node },
        }
    }
}

/// The record fields FR-487 names that the surface cannot spell yet:
/// `(source spelling, wire spelling)`.
pub const WIRE_FIELD_NAMES: [(&str, &str); 2] = [("origin_tick", "origin"), ("amount", "value")];

fn floor_of(value: &Rational, exact: &ExactContext) -> Result<Option<i128>, Stop> {
    exact.floor(value)
}

fn ceil_of(value: &Rational, exact: &ExactContext) -> Result<Option<i128>, Stop> {
    exact.ceil(value)
}

impl Thresholds {
    /// The body of the generated guard function: the left operand `phi` counted
    /// only at distances from the lower bound on, uncertain between.
    fn guard_body(&self) -> String {
        if !self.guarded {
            return "phi".to_owned();
        }
        format!(
            "if same then vTrue() else if dmin >= {} then phi else if dmax <= {} then vTrue() else vOr(phi, vUnknown())",
            sig(self.guard_lo),
            sig(self.guard_none)
        )
    }

    /// The thresholds of the tick interval `[lower, upper]` (with the given
    /// endpoint flags) under the cover width `1 + 2 * uncertainty`.
    pub(crate) fn of(
        lower: &Rational,
        lower_endpoint: EndpointClosure,
        upper: Option<&Rational>,
        upper_endpoint: EndpointClosure,
        uncertainty: &Rational,
        position: PositionAccuracy,
        exact: &ExactContext,
    ) -> Result<Option<Self>, Stop> {
        let int = |value: i64| exact.integer(value);
        // A position reading is the exact instant (FR-251 "Exact position
        // readings"): the cover has no width, and closedness decides.
        let width = if position == PositionAccuracy::Exact {
            int(0)?
        } else {
            exact.add(&int(1)?, &exact.multiply(&int(2)?, uncertainty)?)?
        };
        let zero = int(0)?;
        let above = exact.compare(&zero, lower, filament_exact::OrderingOperator::Greater)?
            || (exact.equal(&zero, lower)? && lower_endpoint == EndpointClosure::Closed);
        let below = match upper {
            None => true,
            Some(upper) => {
                exact.compare(&zero, upper, filament_exact::OrderingOperator::Less)?
                    || (exact.equal(&zero, upper)? && upper_endpoint == EndpointClosure::Closed)
            }
        };
        // An interval with no upper bound is never passed: its upper
        // thresholds are beyond every tick the generated integers hold.
        let (all_hi, none_hi) = match upper {
            Some(upper) if position == PositionAccuracy::Exact => {
                let last = if upper_endpoint == EndpointClosure::Closed {
                    let Some(value) = floor_of(upper, exact)? else {
                        return Ok(None);
                    };
                    value
                } else {
                    let Some(value) = ceil_of(upper, exact)? else {
                        return Ok(None);
                    };
                    let Some(value) = value.checked_sub(1) else {
                        return Ok(None);
                    };
                    value
                };
                let Some(next) = last.checked_add(1) else {
                    return Ok(None);
                };
                (last, next)
            }
            Some(upper) => {
                let low = exact.subtract(upper, &width)?;
                let high = exact.add(upper, &width)?;
                let (Some(low), Some(high)) = (floor_of(&low, exact)?, ceil_of(&high, exact)?)
                else {
                    return Ok(None);
                };
                (low, high)
            }
            None => (NO_UPPER, NO_UPPER),
        };
        let (all_lo, none_lo, guard_lo, guard_none) = if position == PositionAccuracy::Exact {
            let first = if lower_endpoint == EndpointClosure::Closed {
                let Some(value) = ceil_of(lower, exact)? else {
                    return Ok(None);
                };
                value
            } else {
                let Some(value) = floor_of(lower, exact)? else {
                    return Ok(None);
                };
                let Some(value) = value.checked_add(1) else {
                    return Ok(None);
                };
                value
            };
            let Some(guard_first) = ceil_of(lower, exact)? else {
                return Ok(None);
            };
            let (Some(none), Some(guard_none)) = (first.checked_sub(1), guard_first.checked_sub(1))
            else {
                return Ok(None);
            };
            (first, none, guard_first, guard_none)
        } else {
            let all = exact.add(lower, &width)?;
            let none = exact.subtract(lower, &width)?;
            let (Some(all_lo), Some(none_lo)) = (ceil_of(&all, exact)?, floor_of(&none, exact)?)
            else {
                return Ok(None);
            };
            (all_lo, none_lo, all_lo, none_lo)
        };
        Ok(Some(Self {
            all_lo,
            all_hi,
            none_lo,
            none_hi,
            zero_in: above && below,
            guard_lo,
            guard_none,
            guarded: exact.compare(lower, &zero, filament_exact::OrderingOperator::Greater)?,
        }))
    }
}

/// The expression of the formula node at `index`: its Boolean structure
/// down to atoms and temporal operators, built bottom-up on a heap stack.
fn expr_of(nodes: &[FormulaNode], index: usize) -> Expr {
    let Ok(expr) = fold(&mut Lowering(nodes), index);
    expr
}

/// The walk of [`expr_of`] over the formula arena.
struct Lowering<'n>(&'n [FormulaNode]);

impl Fold for Lowering<'_> {
    type Node = usize;
    type Frame = Op;
    type Out = Expr;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        index: usize,
        kids: &mut Kids<'_, '_, usize>,
    ) -> Result<Entered<Op, Expr>, Self::Err> {
        let mut open = |op: Op, operands: &[FormulaNodeId]| -> Entered<Op, Expr> {
            kids.extend(operands.iter().map(|id| id.index()));
            Entered::Open(op)
        };
        Ok(match &self.0[index] {
            FormulaNode::Constant(value) => Entered::Done(Expr::Const(*value)),
            FormulaNode::Holds => Entered::Done(Expr::Atom(index)),
            FormulaNode::Aggregate => Entered::Done(Expr::Unknown),
            FormulaNode::Not(a) => open(Op::Not, &[*a]),
            FormulaNode::And(a, b) => open(Op::And, &[*a, *b]),
            FormulaNode::Or(a, b) => open(Op::Or, &[*a, *b]),
            FormulaNode::Implies(a, b) => open(Op::Implies, &[*a, *b]),
            FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => {
                Entered::Done(Expr::Leaf(index))
            }
        })
    }

    fn exit(&mut self, op: Op, kids: &mut [Expr]) -> Result<Expr, Self::Err> {
        Ok(op.build(kids))
    }
}

/// Derive the generator input from a produced plan, or name the construct
/// the generator does not cover.
pub fn spec_from_plan(
    plan: &TimedMonitorPlan,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<EntrySpec, EntryError> {
    let exact = ExactContext::new(bounds, storage);
    let formula = plan.program().evaluator_formula();
    let arena = formula.nodes();
    let root = plan.program().root().index();
    let tick_bounds: BTreeMap<usize, TickBound> = plan
        .intervals()
        .iter()
        .map(|(id, interval)| {
            Ok((
                id.index(),
                TickBound {
                    lower: exact
                        .boxed(exact.copy(interval.lower()).map_err(EntryError::Stopped)?)
                        .map_err(EntryError::Stopped)?,
                    lower_closed: interval.lower_closed(),
                    upper: interval
                        .upper()
                        .map(|upper| exact.copy(upper).and_then(|upper| exact.boxed(upper)))
                        .transpose()
                        .map_err(EntryError::Stopped)?,
                    upper_closed: interval.upper_closed(),
                },
            ))
        })
        .collect::<Result<BTreeMap<_, _>, EntryError>>()?;
    let shape = TickShape::of(formula, &tick_bounds, plan.uncertainty(), bounds, storage)
        .map_err(EntryError::Stopped)?;
    let mut nodes = Vec::new();
    for (index, info) in shape.nodes() {
        bounds.poll().map_err(EntryError::Stopped)?;
        // An unbounded past operator written with no interval is `[0, *]`.
        let bound = match (&info.bound, info.future) {
            (Some(bound), _) => Some(bound.clone()),
            (None, false) => Some(TickBound {
                lower: exact
                    .boxed(exact.integer(0).map_err(EntryError::Stopped)?)
                    .map_err(EntryError::Stopped)?,
                lower_closed: true,
                upper: None,
                upper_closed: false,
            }),
            (None, true) => None,
        };
        let thresholds = match &bound {
            Some(bound) => Some(
                Thresholds::of(
                    &bound.lower,
                    if bound.lower_closed {
                        EndpointClosure::Closed
                    } else {
                        EndpointClosure::Open
                    },
                    bound.upper.as_ref().map(|value| &**value),
                    if bound.upper_closed {
                        EndpointClosure::Closed
                    } else {
                        EndpointClosure::Open
                    },
                    plan.uncertainty(),
                    if plan.exact_positions() {
                        PositionAccuracy::Exact
                    } else {
                        PositionAccuracy::Cover
                    },
                    &exact,
                )
                .map_err(EntryError::Stopped)?
                .ok_or(EntryRefusal::TickRange { node: *index })?,
            ),
            None => None,
        };
        let interval = match thresholds.filter(|_| info.buffered) {
            Some(thresholds) => {
                let capacity = plan
                    .buffers()
                    .iter()
                    .find(|(id, _)| id.index() == *index)
                    .map(|(_, capacity)| *capacity)
                    .ok_or(EntryRefusal::MissingBuffer { node: *index })?;
                Some(IntervalSpec {
                    thresholds,
                    capacity,
                    retention: ceil_of(&info.retention, &exact)
                        .map_err(EntryError::Stopped)?
                        .ok_or(EntryRefusal::TickRange { node: *index })?,
                    lookahead: match &info.lookahead {
                        Some(look) => Some(
                            ceil_of(look, &exact)
                                .map_err(EntryError::Stopped)?
                                .ok_or(EntryRefusal::TickRange { node: *index })?,
                        ),
                        None => None,
                    },
                })
            }
            None => None,
        };
        let leaves: Vec<usize> = info
            .left
            .into_iter()
            .chain([info.right])
            .flat_map(|operand| temporal_leaves(formula, operand))
            .collect();
        let carrier = if interval.is_none() {
            if leaves
                .iter()
                .any(|leaf| !shape.node(*leaf).is_some_and(|node| node.buffered))
            {
                return Err(EntryRefusal::UnboundedOverUnbounded { node: *index }.into());
            }
            leaves.first().copied()
        } else {
            None
        };
        nodes.push(NodeSpec {
            id: *index,
            future: info.future,
            dual: info.dual,
            phi: info.left.map(|left| expr_of(arena, left)),
            psi: expr_of(arena, info.right),
            interval,
            carrier,
            summary: info.buffered
                && !info.future
                && bound.as_ref().is_none_or(|bound| bound.upper.is_none()),
            start: if info.buffered { None } else { thresholds },
        });
    }
    let root_is_temporal = operator_parts(&arena[root]).is_some();
    Ok(EntrySpec {
        atoms: (0..arena.len())
            .filter(|index| matches!(arena[*index], FormulaNode::Holds))
            .collect(),
        nodes,
        root,
        root_expr: (!root_is_temporal).then(|| expr_of(arena, root)),
        activation: match plan.program().activation() {
            Activation::Origin => ActivationKind::Origin,
            Activation::Each { guarded: false } => ActivationKind::Each,
            Activation::Each { guarded: true } => ActivationKind::EachGuarded,
        },
        subject: plan.subject().clause_name().to_owned(),
        max_reading_gap: plan.max_reading_gap(),
        activation_capacity: plan.activation_capacity(),
        clause: None,
        unprojectable: Vec::new(),
        tick_unit: Some(plan.binding().unit().to_owned()),
    })
}

/// The outcome codes the entries keep in a cell's `rep` and an activation's
/// status.
pub(crate) mod code {
    /// `True`.
    pub(crate) const TRUE: i64 = 1;
    /// `False`.
    pub(crate) const FALSE: i64 = 2;
    /// `Pending`.
    pub(crate) const PENDING: i64 = 3;
    /// `Indeterminate`.
    pub(crate) const INDETERMINATE: i64 = 4;
    /// `Incomplete(LimitReached{activation})`.
    pub(crate) const ACTIVATION: i64 = 7;
    /// An `Incomplete(LimitReached{atom_projection})` outcome is this plus
    /// the atom's formula index (FSpec FR-487-AC-12).
    pub(crate) const ATOM_BASE: i64 = 1_000;
    /// An `Incomplete(LimitReached{event_buffer})` outcome is this plus the
    /// buffer capacity.
    pub(crate) const BUFFER_BASE: i64 = 2_000;
}

/// The identifiers of the generated declarations.
pub mod names {
    /// The state record.
    pub const STATE: &str = "State";
    /// The inputs record.
    pub const INPUTS: &str = "Inputs";
    /// The record of atom truths a cell keeps.
    pub(crate) const ATOMS: &str = "Atoms";
    /// The scope record.
    pub const SCOPE: &str = "Scope";
    /// The result record.
    pub const RESULT: &str = "Result";
    /// The outcome union.
    pub(crate) const OUTCOME: &str = "Outcome";
    /// The `init` entry.
    pub const INIT: &str = "monitorInit";
    /// The `on_event` entry.
    pub const ON_EVENT: &str = "monitorOnEvent";
    /// The `on_watermark` entry.
    pub const ON_WATERMARK: &str = "monitorOnWatermark";
    /// The `on_gap` entry.
    pub const ON_GAP: &str = "monitorOnGap";
}

/// The threshold of an interval with no upper bound: far above any tick.
const NO_UPPER: i128 = i128::MAX / 4;

/// The sentinel `lost` marker of a value that depends on an instance the
/// activation capacity refused; a buffer overflow of operator `n` is `n + 1`.
const ACTIVATION_LOST: i64 = 1_000_000;

/// Fill `@NAME@` placeholders.
fn tpl(template: &str, pairs: &[(&str, String)]) -> String {
    let mut out = template.to_owned();
    for (name, value) in pairs {
        out = out.replace(&format!("@{name}@"), value);
    }
    out
}

fn sig(value: i128) -> String {
    if value < 0 {
        format!("(0 - {})", -value)
    } else {
        value.to_string()
    }
}

/// One field of the generated monitor `State` record.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StateField {
    Now,
    HistoryStart,
    Buffer(usize),
    Activations,
    EventPosition,
}

impl StateField {
    /// The source type of the field.
    fn state_type(self) -> &'static str {
        match self {
            Self::Buffer(_) => "Cells",
            Self::Activations => "Sequence<Activation>",
            Self::Now | Self::HistoryStart | Self::EventPosition => "Integer",
        }
    }
}

impl std::fmt::Display for StateField {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Now => f.write_str("now"),
            Self::HistoryStart => f.write_str("history_start"),
            Self::Buffer(n) => write!(f, "buffer_{n}"),
            Self::Activations => f.write_str("activations"),
            Self::EventPosition => f.write_str("event_position"),
        }
    }
}

/// The walk of [`Gen::render`]: an operator's text is built from its
/// operands' texts after they are finished.
struct Rendering<'g, 'a, 'e>(&'g Gen<'a>, std::marker::PhantomData<&'e Expr>);

impl<'e> Fold for Rendering<'_, '_, 'e> {
    type Node = &'e Expr;
    type Frame = Op;
    type Out = String;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        expr: &'e Expr,
        kids: &mut Kids<'_, '_, &'e Expr>,
    ) -> Result<Entered<Op, String>, Self::Err> {
        Ok(match expr.compound() {
            Some((op, a, b)) => {
                kids.push(a);
                kids.extend(b);
                Entered::Open(op)
            }
            None => Entered::Done(self.0.render_leaf(expr).unwrap_or_default()),
        })
    }

    fn exit(&mut self, op: Op, kids: &mut [String]) -> Result<String, Self::Err> {
        Ok(match (op, &*kids) {
            (Op::Not, [a]) => format!("vNot({a})"),
            (Op::And, [a, b]) => format!("vAnd({a}, {b})"),
            (Op::Or, [a, b]) => format!("vOr({a}, {b})"),
            (Op::Implies, [a, b]) => format!("vOr(vNot({a}), {b})"),
            _ => unreachable!("an operator has its operands' texts"),
        })
    }
}

struct Gen<'a> {
    spec: &'a EntrySpec,
    /// The interval operators, ascending: the buffer table.
    buffers: Vec<usize>,
}

impl<'a> Gen<'a> {
    fn new(spec: &'a EntrySpec) -> Self {
        Self {
            spec,
            buffers: spec
                .nodes
                .iter()
                .filter(|node| node.interval.is_some())
                .map(|node| node.id)
                .collect(),
        }
    }

    fn is_summary(&self, node: usize) -> bool {
        self.node(node).is_some_and(|spec| spec.summary)
    }

    fn buffer_of(&self, node: usize) -> usize {
        self.buffers.iter().position(|id| *id == node).unwrap_or(0)
    }

    fn node(&self, id: usize) -> Option<&NodeSpec> {
        self.spec.nodes.iter().find(|node| node.id == id)
    }

    fn unbounded(&self) -> impl Iterator<Item = &NodeSpec> {
        self.spec
            .nodes
            .iter()
            .filter(|node| node.interval.is_none())
    }

    fn intervals(&self) -> impl Iterator<Item = &NodeSpec> {
        self.spec
            .nodes
            .iter()
            .filter(|node| node.interval.is_some())
    }

    fn cap(&self, node: &NodeSpec) -> u64 {
        node.interval.map_or(1, |interval| interval.capacity.max(1))
    }

    /// The expression in the value algebra; `s`, `a`, `p`, `uv` and `hz` are
    /// the state, the atoms, the position, the finished unbounded values and
    /// the horizon of the frame it is read in.
    fn render(&self, expr: &Expr) -> String {
        let Ok(text) = fold(&mut Rendering(self, std::marker::PhantomData), expr);
        text
    }

    /// The text of a leaf expression; `None` for a compound one.
    fn render_leaf(&self, expr: &Expr) -> Option<String> {
        Some(match expr {
            Expr::Unknown => "vUnknown()".to_owned(),
            Expr::Const(true) => "vTrue()".to_owned(),
            Expr::Const(false) => "vFalse()".to_owned(),
            Expr::Atom(index) if self.spec.unprojectable.contains(index) => {
                format!("vAtomLost({})", index + 1)
            }
            Expr::Atom(index) => format!("vOf(a.a{index})"),
            Expr::Leaf(node) => match self.node(*node) {
                Some(spec) if spec.interval.is_some() => format!("val_{node}(s, p, hz)"),
                _ => format!("uleaf_{node}(s, uv, p, hz)"),
            },
            Expr::Not(_) | Expr::And(..) | Expr::Or(..) | Expr::Implies(..) => return None,
        })
    }

    fn state_fields(&self) -> Vec<StateField> {
        let mut fields = vec![StateField::Now, StateField::HistoryStart];
        fields.extend((0..self.buffers.len()).map(StateField::Buffer));
        fields.push(StateField::Activations);
        fields.push(StateField::EventPosition);
        fields
    }

    fn state_types(&self) -> String {
        let mut text = String::from("now: Integer; history_start: Integer; ");
        for n in 0..self.buffers.len() {
            let _ = write!(text, "buffer_{n}: Cells; ");
        }
        text.push_str("activations: Sequence<Activation>; event_position: Integer;");
        text
    }

    /// One `with_<field>` setter per state field.
    fn setters(&self) -> String {
        let fields = self.state_fields();
        let mut out = String::new();
        for field in &fields {
            let ty = field.state_type();
            let body = fields
                .iter()
                .map(|f| {
                    if f == field {
                        format!("{f}: x")
                    } else {
                        format!("{f}: s.{f}")
                    }
                })
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(
                out,
                "function with_{field} using v(s: State, x: {ty}): State pure {{ State {{ {body} }} }}"
            );
        }
        out
    }

    fn atoms_expr(&self) -> String {
        let fields = self
            .spec
            .atoms
            .iter()
            .map(|atom| match &self.spec.clause {
                _ if self.spec.unprojectable.contains(atom) => format!("a{atom}: false"),
                None => format!("a{atom}: i.a{atom}"),
                Some(clause) => format!(
                    "a{atom}: atom{atom}({})",
                    clause
                        .parameters
                        .iter()
                        .map(|(name, _)| format!("i.{name}"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            })
            .collect::<Vec<_>>()
            .join(", ");
        format!("{} {{ {fields} }}", names::ATOMS)
    }

    fn guard_expr(&self) -> String {
        match &self.spec.clause {
            Some(clause) if clause.guard.is_some() => format!(
                "guardFn({})",
                clause
                    .parameters
                    .iter()
                    .map(|(name, _)| format!("i.{name}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            _ => "i.guard".to_owned(),
        }
    }

    fn node_functions(&self, node: &NodeSpec) -> String {
        let id = node.id;
        let mut out = String::new();
        let psi = self.render(&node.psi);
        let _ = writeln!(
            out,
            "function psiX_{id} using v(s: State, a: Atoms, p: Integer, uv: Sequence<UVal>, hz: Integer): V pure {{ {psi} }}"
        );
        let phi = node.phi.as_ref().map(|phi| self.render(phi));
        if let Some(phi) = &phi {
            let _ = writeln!(
                out,
                "function phiX_{id} using v(s: State, a: Atoms, p: Integer, uv: Sequence<UVal>, hz: Integer): V pure {{ {phi} }}"
            );
        }
        match &node.interval {
            Some(interval) => out.push_str(&self.interval_functions(node, interval, phi.is_some())),
            None => out.push_str(&self.unbounded_functions(node, phi.is_some())),
        }
        out
    }

    fn interval_functions(&self, node: &NodeSpec, interval: &IntervalSpec, binary: bool) -> String {
        let id = node.id;
        let t = interval.thresholds;
        let pol = if node.dual { "vNot" } else { "vId" };
        let psi = format!("{pol}(psiX_{id}(s, x.inputs, x.pf, x.uv, hz))");
        let phi = if binary {
            format!("{pol}(phiX_{id}(s, x.inputs, x.pf, x.uv, hz))")
        } else {
            "vTrue()".to_owned()
        };
        let elapsed = match interval.lookahead {
            Some(look) => format!("hz - x.tf >= {}", sig(look)),
            None => "false".to_owned(),
        };
        let (instance, needed, lost_results) = if node.future {
            (
                "let r = fold<Acc>(a, x in cells: \
                    if x.pf < ip then a \
                    else Acc { acc: vOr(a.acc, vAnd(vAnd(member_@N@(x.tf - it, x.tl - it, x.pf = ip and x.pl = ip), psi_@N@(s, x, hz)), a.pfx)), \
                               pfx: vAnd(a.pfx, guard_@N@(phi_@N@(s, x, hz), x.tf - it, x.tl - it, x.pf = ip and x.pl = ip)) }, \
                    identity: Acc { acc: vFalse(), pfx: vTrue() }) in \
                 @POL@(if hz - it >= @OWN@ then r.acc else vOr(r.acc, vAnd(vFuture(), r.pfx)))",
                "z.pf < x.pf and memberKind_@N@(x.tf - z.tf, x.tl - z.tf, false) > 0",
                "let buf = sb.buffer_@B@ in \
                 if size(buf) < @CAP@ then noResults() \
                 else let last = lastOf(buf) in \
                      let code = codeOf(vLostBy(@N@ + 1)) in \
                      flatten(pairResults(\
                          if not last.lost and not last.hasSet then oneResult(resultOf(@N@, last.tf, code)) else noResults(), \
                          oneResult(resultOf(@N@, now2, code))))",
            )
        } else {
            (
                "let r = fold<Acc>(a, x in cells: \
                    if x.pl < 0 then Acc { acc: x.fv, pfx: a.pfx } \
                    else if x.pl > ip then a \
                    else Acc { acc: vOr(vAnd(a.acc, guard_@N@(phi_@N@(s, x, hz), it - x.tl, it - x.tf, x.pf = ip and x.pl = ip)), vAnd(member_@N@(it - x.tl, it - x.tf, x.pf = ip and x.pl = ip), psi_@N@(s, x, hz))), \
                               pfx: a.pfx }, \
                    identity: Acc { acc: vFalse(), pfx: vTrue() }) in \
                 let early = not @SUMMARY@ and s.history_start >= 0 and memberKind_@N@(it - (s.history_start - 1), it - (s.history_start - 1), false) > 0 in \
                 @POL@(if early then vOr(r.acc, vUnknown()) else r.acc)",
                "z.pf > x.pf and memberKind_@N@(z.tf - x.tl, z.tf - x.tf, false) > 0",
                "let f = findCell(sa.buffer_@B@, pos) in \
                 if f.found and f.c.lost and f.c.pl = pos and f.c.pf < pos \
                 then oneResult(resultOf(@N@, now2, codeOf(inst_@N@(sa, sa.buffer_@B@, pos, now2, hz)))) \
                 else noResults()",
            )
        };
        let pairs: Vec<(&str, String)> = vec![
            ("N", id.to_string()),
            ("B", self.buffer_of(id).to_string()),
            ("OWN", sig(t.none_hi)),
            ("POL", pol.to_owned()),
            ("ZERO", t.zero_in.to_string()),
            ("GUARD", t.guard_body()),
            ("ALL_LO", sig(t.all_lo)),
            ("ALL_HI", sig(t.all_hi)),
            ("NONE_LO", sig(t.none_lo)),
            ("NONE_HI", sig(t.none_hi)),
            ("RETAIN", sig(interval.retention)),
            ("CAP", self.cap(node).to_string()),
            (
                "CAPB",
                (self.cap(node) + u64::from(node.summary)).to_string(),
            ),
            ("SUMMARY", node.summary.to_string()),
            ("ELAPSED", elapsed),
            ("PSI", psi),
            (
                "PHIBODY",
                if binary {
                    format!("if x.lost then vLostBy({id} + 1) else {phi}")
                } else {
                    "vTrue()".to_owned()
                },
            ),
        ];
        let mut pairs = pairs;
        let (gone, kept, extra) = self.drop_functions(node, binary);
        pairs.push(("GONE", gone));
        pairs.push(("KEPT", kept));
        pairs.push(("EXTRA", extra));
        let expand = |text: &str| tpl(text, &pairs);
        let mut pairs = pairs.clone();
        pairs.push(("INSTANCE", expand(instance)));
        pairs.push(("NEEDED", expand(needed)));
        pairs.push(("LOSTRESULTS", expand(lost_results)));
        tpl(
            "function memberKind_@N@ using v(dmin: Integer, dmax: Integer, same: Boolean): Integer pure { \
                if same then (if @ZERO@ then 2 else 0) \
                else if dmin >= @ALL_LO@ and dmax <= @ALL_HI@ then 2 \
                else if dmax <= @NONE_LO@ or dmin >= @NONE_HI@ then 0 \
                else 1 }\n\
             function member_@N@ using v(dmin: Integer, dmax: Integer, same: Boolean): V pure { \
                let k = memberKind_@N@(dmin, dmax, same) in \
                if k = 2 then vTrue() else if k = 0 then vFalse() else vUnknown() }\n             function guard_@N@ using v(phi: V, dmin: Integer, dmax: Integer, same: Boolean): V pure { @GUARD@ }\n\
             function phi_@N@ using v(s: State, x: Cell, hz: Integer): V pure { @PHIBODY@ }\n\
             function psi_@N@ using v(s: State, x: Cell, hz: Integer): V pure { \
                if x.lost then vLostBy(@N@ + 1) else @PSI@ }\n\
             function inst_@N@ using v(s: State, cells: Cells, ip: Integer, it: Integer, hz: Integer): V pure { @INSTANCE@ }\n\
             function val_@N@ using v(s: State, p: Integer, hz: Integer): V pure { \
                let f = findCell(s.buffer_@B@, p) in \
                if not f.found then vUnknown() \
                else if f.c.lost then vLostBy(@N@ + 1) \
                else if f.c.hasSet then f.c.fv \
                else inst_@N@(s, s.buffer_@B@, f.c.pf, f.c.tf, hz) }\n\
             function settle_@N@ using v(s: State, hz: Integer): State pure { \
                with_buffer_@B@(s, fold<CellsAcc>(a, x in s.buffer_@B@: \
                    if x.hasSet or x.lost then CellsAcc { cells: push(a.cells, x) } \
                    else let v = inst_@N@(s, s.buffer_@B@, x.pf, x.tf, hz) in \
                         let ok = isFinal(v) or (@ELAPSED@) in \
                         CellsAcc { cells: push(a.cells, if ok then setCell(x, v) else x) }, \
                    identity: CellsAcc { cells: noCells() }).cells) }\n\
             function inert_@N@ using v(s: State, x: Cell, hz: Integer): Boolean pure { \
                x.hasSet and not x.lost and vIsFalse(psi_@N@(s, x, hz)) and vIsTrue(phi_@N@(s, x, hz)) }\n\
             function needed_@N@ using v(s: State, cells: Cells, x: Cell, hz: Integer): Boolean pure { \
                not inert_@N@(s, x, hz) and fold<Flag>(a, z in cells: \
                    Flag { b: a.b or (not z.hasSet and not z.lost and @NEEDED@) }, \
                    identity: Flag { b: false }).b }\n\
             function droppable_@N@ using v(s: State, cells: Cells, x: Cell, hz: Integer): Boolean pure { \
                x.hasSet and x.rep = codeOf(x.fv) and hz - x.tl >= @RETAIN@ and not needed_@N@(s, cells, x, hz) }\n\
             function gone_@N@ using v(s: State, hz: Integer): Cells pure { @GONE@ }\n\
             function kept_@N@ using v(s: State, hz: Integer): Cells pure { @KEPT@ }\n\
             @EXTRA@\
             function report_@N@ using v(s: State, wm: Boolean, hz: Integer): StepR pure { \
                let r = fold<RepAcc>(a, x in s.buffer_@B@: \
                    if x.lost or x.pl < 0 then RepAcc { cells: push(a.cells, x), results: a.results } \
                    else let v = if x.hasSet then x.fv else inst_@N@(s, s.buffer_@B@, x.pf, x.tf, hz) in \
                         let c = codeOf(v) in \
                         let rep = if c = 3 then wm else c != x.rep in \
                         RepAcc { cells: push(a.cells, repCell(x, c)), \
                                  results: if rep then push2(a.results, resultOf(@N@, x.tf, c)) else a.results }, \
                    identity: RepAcc { cells: noCells(), results: noResults() }) in \
                mk(with_buffer_@B@(s, r.cells), r.results) }\n\
             function merge_@N@ using v(s: State, now2: Integer, pos: Integer, atoms: Atoms): State pure { \
                let buf = s.buffer_@B@ in \
                with_buffer_@B@(s, (if size(buf) < @CAPB@ \
                    then push(buf, Cell { pf: pos, pl: pos, tf: now2, tl: now2, lost: false, hasSet: false, fv: vUnknown(), rep: 0, inputs: atoms, uv: noUv() }) \
                    else let last = lastOf(buf) in \
                         push(dropLast(buf), Cell { pf: last.pf, pl: pos, tf: last.tf, tl: now2, lost: true, hasSet: true, fv: vLostBy(@N@ + 1), rep: codeOf(vLostBy(@N@ + 1)), inputs: zeroAtoms(), uv: noUv() }))) }\n\
             function newLost_@N@ using v(sb: State, sa: State, now2: Integer, pos: Integer, hz: Integer): Results pure { @LOSTRESULTS@ }\n\
             function leafSettled_@N@ using v(s: State, p: Integer): Boolean pure { \
                let f = findCell(s.buffer_@B@, p) in not f.found or f.c.lost or f.c.hasSet }\n",
            &pairs,
        )
    }

    /// The bodies of `gone_n` and `kept_n` and any extra declarations of an
    /// interval operator. A bounded operator drops the entries nothing reads
    /// any more; an unbounded past one folds the aged entries of a prefix whose
    /// operands have settled into its summary cell (FR-251 "Folding").
    fn drop_functions(&self, node: &NodeSpec, binary: bool) -> (String, String, String) {
        let id = node.id;
        let b = self.buffer_of(id);
        if !node.summary {
            return (
                format!("filter(x in s.buffer_{b}: droppable_{id}(s, s.buffer_{b}, x, hz))"),
                format!("filter(x in s.buffer_{b}: not droppable_{id}(s, s.buffer_{b}, x, hz))"),
                String::new(),
            );
        }
        let retain = node.interval.map_or(0, |interval| interval.retention);
        let mut leaves = Vec::new();
        if let Some(phi) = &node.phi {
            phi.leaves(&mut leaves);
        }
        node.psi.leaves(&mut leaves);
        leaves.sort_unstable();
        leaves.dedup();
        let settled: Vec<String> = leaves
            .iter()
            .map(|leaf| match self.node(*leaf) {
                Some(spec) if spec.interval.is_some() => format!("leafSettled_{leaf}(s, x.pf)"),
                _ => format!("not findAct(s.activations, {leaf}, x.pf).found"),
            })
            .collect();
        let settled = if settled.is_empty() {
            "true".to_owned()
        } else {
            settled.join(" and ")
        };
        let pol_phi = if binary {
            format!("phi_{id}(s, x, hz)")
        } else {
            "vTrue()".to_owned()
        };
        let extra = format!(
            "function foldable_{id} using v(s: State, x: Cell, hz: Integer): Boolean pure {{ \
                x.pl >= 0 and not x.lost and x.hasSet and x.rep = codeOf(x.fv) and hz - x.tl >= {retain} and {settled} }}\n\
             function foldInto_{id} using v(s: State, m: Cell, x: Cell, hz: Integer): Cell pure {{ \
                summaryCell(vOr(vAnd(m.fv, {pol_phi}), psi_{id}(s, x, hz)), m.tf) }}\n\
             function sticky_{id} using v(s: State, now2: Integer, pos: Integer): State pure {{ \
                let f = findCell(s.buffer_{b}, pos) in \
                if f.found and f.c.lost then with_buffer_{b}(s, oneCell(summaryCell(vUnknown(), now2))) else s }}\n"
        );
        let gone = format!(
            "fold<GoneAcc>(a, x in s.buffer_{b}: \
                if x.pl < 0 then a \
                else if not a.stop and foldable_{id}(s, x, hz) then GoneAcc {{ gone: push(a.gone, x), stop: false }} \
                else GoneAcc {{ gone: a.gone, stop: true }}, \
                identity: GoneAcc {{ gone: noCells(), stop: false }}).gone"
        );
        let kept = format!(
            "let r = fold<SumAcc>(a, x in s.buffer_{b}: \
                if x.pl < 0 then SumAcc {{ sm: x, kept: a.kept, stop: a.stop }} \
                else if not a.stop and foldable_{id}(s, x, hz) then SumAcc {{ sm: foldInto_{id}(s, a.sm, x, hz), kept: a.kept, stop: false }} \
                else SumAcc {{ sm: a.sm, kept: push(a.kept, x), stop: true }}, \
                identity: SumAcc {{ sm: zeroCell(), kept: noCells(), stop: false }}) in \
             flatten(pairCells(oneCell(r.sm), r.kept))"
        );
        (gone, kept, extra)
    }

    fn unbounded_functions(&self, node: &NodeSpec, binary: bool) -> String {
        let id = node.id;
        let pol = if node.dual { "vNot" } else { "vId" };
        let phi_event = if binary {
            format!("{pol}(phiX_{id}(s, atoms, pos, noUv(), hz))")
        } else {
            "vTrue()".to_owned()
        };
        let mut out = String::new();
        let acc0 = "Acc { acc: e.status.acc, pfx: e.status.pfx }";
        // An unbounded future operator with a lower bound (`[a, *]`) reads an
        // event as a witness only at a distance of at least `a` from its
        // origin (FR-943).
        let (member_fns, mem_cell, mem_event, guard_cell, guard_event) = match node.start {
            Some(t) => (
                tpl(
                    "function memberKind_@N@ using v(dmin: Integer, dmax: Integer, same: Boolean): Integer pure { \
                        if same then (if @ZERO@ then 2 else 0) \
                        else if dmin >= @ALL_LO@ and dmax <= @ALL_HI@ then 2 \
                        else if dmax <= @NONE_LO@ or dmin >= @NONE_HI@ then 0 \
                        else 1 }\n\
                     function member_@N@ using v(dmin: Integer, dmax: Integer, same: Boolean): V pure { \
                        let k = memberKind_@N@(dmin, dmax, same) in \
                        if k = 2 then vTrue() else if k = 0 then vFalse() else vUnknown() }\n             function guard_@N@ using v(phi: V, dmin: Integer, dmax: Integer, same: Boolean): V pure { @GUARD@ }\n",
                    &[
                        ("N", id.to_string()),
                        ("ZERO", t.zero_in.to_string()),
                        ("GUARD", t.guard_body()),
                        ("ALL_LO", sig(t.all_lo)),
                        ("ALL_HI", sig(t.all_hi)),
                        ("NONE_LO", sig(t.none_lo)),
                        ("NONE_HI", sig(t.none_hi)),
                    ],
                ),
                format!("vAnd(member_{id}(x.tf - e.origin_tick, x.tl - e.origin_tick, x.pf = e.status.position and x.pl = e.status.position), psi)"),
                format!("vAnd(member_{id}(hz - e.origin_tick, hz - e.origin_tick, e.status.position = pos), psi)"),
                format!("guard_{id}(phi, x.tf - e.origin_tick, x.tl - e.origin_tick, x.pf = e.status.position and x.pl = e.status.position)"),
                format!("guard_{id}(phi, hz - e.origin_tick, hz - e.origin_tick, e.status.position = pos)"),
            ),
            None => (
                String::new(),
                "psi".to_owned(),
                "psi".to_owned(),
                "phi".to_owned(),
                "phi".to_owned(),
            ),
        };
        out.push_str(&member_fns);
        match node.carrier {
            Some(carrier) => {
                let cb = self.buffer_of(carrier);
                let phi_cell = if binary {
                    format!("{pol}(phiX_{id}(s, x.inputs, x.pf, x.uv, hz))")
                } else {
                    "vTrue()".to_owned()
                };
                out.push_str(&tpl(
                    "function foldStep_@N@ using v(s: State, e: Activation, a: Acc, x: Cell, hz: Integer): Acc pure { \
                        let psi = if x.lost then vLostBy(@C@ + 1) else @POL@(psiX_@N@(s, x.inputs, x.pf, x.uv, hz)) in \
                        let phi = if x.lost then vLostBy(@C@ + 1) else @PHI@ in \
                        Acc { acc: vOr(a.acc, vAnd(@MEMPSI@, a.pfx)), pfx: vAnd(a.pfx, @GUARDCELL@) } }\n\
                     function foldCellAct_@N@ using v(s: State, e: Activation, x: Cell, hz: Integer): Activation pure { \
                        let r = foldStep_@N@(s, e, @ACC0@, x, hz) in actAcc(e, r.acc, r.pfx) }\n\
                     function elemVal_@N@ using v(s: State, e: Activation, hz: Integer): V pure { \
                        let r = fold<Acc>(a, x in s.buffer_@CB@: \
                            if x.pl < e.status.position then a else foldStep_@N@(s, e, a, x, hz), \
                            identity: @ACC0@) in \
                        @POL@(vOr(r.acc, vAnd(vFuture(), r.pfx))) }\n",
                    &[
                        ("N", id.to_string()),
                        ("C", carrier.to_string()),
                        ("CB", cb.to_string()),
                        ("POL", pol.to_owned()),
                        ("PHI", phi_cell),
                        ("ACC0", acc0.to_owned()),
                        ("MEMPSI", mem_cell),
                        ("GUARDCELL", guard_cell),
                    ],
                ));
            }
            None => {
                out.push_str(&tpl(
                    "function foldEvt_@N@ using v(s: State, e: Activation, atoms: Atoms, pos: Integer, hz: Integer): Activation pure { \
                        let psi = @POL@(psiX_@N@(s, atoms, pos, noUv(), hz)) in \
                        let phi = @PHI@ in \
                        actAcc(e, vOr(e.status.acc, vAnd(@MEMPSI@, e.status.pfx)), vAnd(e.status.pfx, @GUARDEVT@)) }\n\
                     function elemVal_@N@ using v(s: State, e: Activation, hz: Integer): V pure { \
                        @POL@(vOr(e.status.acc, vAnd(vFuture(), e.status.pfx))) }\n",
                    &[
                        ("N", id.to_string()),
                        ("POL", pol.to_owned()),
                        ("PHI", phi_event),
                        ("MEMPSI", mem_event),
                        ("GUARDEVT", guard_event),
                    ],
                ));
            }
        }
        out.push_str(&tpl(
            "function uleaf_@N@ using v(s: State, uv: Sequence<UVal>, p: Integer, hz: Integer): V pure { \
                let f = findAct(s.activations, @N@, p) in \
                if f.found then elemVal_@N@(s, f.a, hz) \
                else let g = uvFind(uv, @N@) in if g.found then g.v else vUnknown() }\n\
",
            &[("N", id.to_string())],
        ));
        out
    }

    /// The leaves of the clause root that the root instance waits for.
    fn root_leaves_settled(&self) -> String {
        let Some(expr) = &self.spec.root_expr else {
            return "false".to_owned();
        };
        let mut leaves = Vec::new();
        expr.leaves(&mut leaves);
        leaves.sort_unstable();
        leaves.dedup();
        let parts: Vec<String> = leaves
            .iter()
            .map(|leaf| match self.node(*leaf) {
                Some(node) if node.interval.is_some() => format!("leafSettled_{leaf}(s, p)"),
                _ => format!("not findAct(s.activations, {leaf}, p).found"),
            })
            .collect();
        if parts.is_empty() {
            "true".to_owned()
        } else {
            parts.join(" and ")
        }
    }

    /// `if e.subformula = n then f_n(args) else ... else fallback`.
    fn chain(ids: &[usize], f: impl Fn(usize) -> String, fallback: &str) -> String {
        let mut text = String::new();
        for id in ids {
            let _ = write!(text, "if e.subformula = {id} then {} else ", f(*id));
        }
        text.push_str(fallback);
        text
    }

    fn sequential(
        &self,
        ids: &[usize],
        f: impl Fn(usize, &str, &str) -> String,
        last: &str,
    ) -> String {
        let mut text = String::new();
        let mut prev = "s0".to_owned();
        for (n, id) in ids.iter().enumerate() {
            let name = format!("s{}", n + 1);
            let _ = write!(text, "let {name} = {} in ", f(*id, &prev, &name));
            prev = name;
        }
        let _ = write!(text, "{}", last.replace("@LAST@", &prev));
        text
    }

    fn entries(&self) -> String {
        let spec = self.spec;
        let mut desc: Vec<usize> = self.intervals().map(|node| node.id).collect();
        desc.reverse();
        let asc: Vec<usize> = self.intervals().map(|node| node.id).collect();
        let unb: Vec<usize> = self.unbounded().map(|node| node.id).collect();
        let carrierless: Vec<usize> = self
            .unbounded()
            .filter(|node| node.carrier.is_none())
            .map(|node| node.id)
            .collect();
        let mut out = String::new();
        // Dispatchers.
        let elem_val = Self::chain(
            &unb,
            |id| format!("elemVal_{id}(s, e, hz)"),
            if spec.root_expr.is_some() {
                "rootX(s, e.status.atoms, e.status.position, e.status.uv, hz)"
            } else {
                "vUnknown()"
            },
        );
        let fold_evt = Self::chain(
            &carrierless,
            |id| format!("foldEvt_{id}(s, e, atoms, pos, hz)"),
            "e",
        );
        let _ = writeln!(
            out,
            "function elemVal using v(s: State, e: Activation, hz: Integer): V pure {{ {elem_val} }}\n\
             function foldEvtOne using v(s: State, e: Activation, atoms: Atoms, pos: Integer, hz: Integer): Activation pure {{ {fold_evt} }}\n\
             function isUnb using v(sub: Integer): Boolean pure {{ {unb_test} }}",
            unb_test = if unb.is_empty() {
                "false".to_owned()
            } else {
                unb.iter()
                    .map(|id| format!("sub = {id}"))
                    .collect::<Vec<_>>()
                    .join(" or ")
            }
        );
        if let Some(root) = &spec.root_expr {
            let _ = writeln!(
                out,
                "function rootX using v(s: State, a: Atoms, p: Integer, uv: Sequence<UVal>, hz: Integer): V pure {{ {} }}\n\
                 function rootSettled using v(s: State, p: Integer): Boolean pure {{ {} }}",
                self.render(root),
                self.root_leaves_settled()
            );
        } else {
            let _ = writeln!(
                out,
                "function rootSettled using v(s: State, p: Integer): Boolean pure {{ false }}"
            );
        }
        // Carried drops: each interval operator's dropped entries folded into
        // the instances that read them.
        for id in &asc {
            let carried: Vec<usize> = self
                .unbounded()
                .filter(|node| node.carrier == Some(*id))
                .map(|node| node.id)
                .collect();
            let body = Self::chain(
                &carried,
                |u| {
                    format!(
                        "(if x.pl >= e.status.position then foldCellAct_{u}(s, e, x, hz) else e)"
                    )
                },
                "e",
            );
            let _ = writeln!(
                out,
                "function foldCarried_{id} using v(s: State, e: Activation, x: Cell, hz: Integer): Activation pure {{ {body} }}\n\
                 function foldGone_{id} using v(s: State, acts: Sequence<Activation>, hz: Integer): Sequence<Activation> pure {{ \
                    fold<ActsAcc>(a, x in gone_{id}(s, hz): ActsAcc {{ acts: map(e in a.acts: foldCarried_{id}(s, e, x, hz)) }}, \
                        identity: ActsAcc {{ acts: acts }}).acts }}"
            );
        }
        let fold_acts = {
            let mut text = String::from("let a0 = s.activations in ");
            let mut prev = "a0".to_owned();
            for (n, id) in asc.iter().enumerate() {
                let name = format!("a{}", n + 1);
                let _ = write!(text, "let {name} = foldGone_{id}(s, {prev}, hz) in ");
                prev = name;
            }
            let _ = write!(text, "{prev}");
            text
        };
        let drop_state = {
            let mut text = format!("let t0 = with_activations(s, ({fold_acts})) in ");
            let mut prev = "t0".to_owned();
            for (n, id) in asc.iter().enumerate() {
                let name = format!("t{}", n + 1);
                let b = self.buffer_of(*id);
                let _ = write!(
                    text,
                    "let {name} = with_buffer_{b}({prev}, kept_{id}(s, hz)) in "
                );
                prev = name;
            }
            let _ = write!(text, "{prev}");
            text
        };
        let _ = writeln!(
            out,
            "function dropAll using v(s: State, hz: Integer): State pure {{ {drop_state} }}"
        );
        let settle_all = self.sequential(
            &desc,
            |id, prev, _| format!("settle_{id}({prev}, hz)"),
            "@LAST@",
        );
        let _ = writeln!(
            out,
            "function settleAll using v(s0: State, hz: Integer): State pure {{ {settle_all} }}"
        );
        let push_all = self.sequential(
            &asc,
            |id, prev, _| format!("merge_{id}({prev}, now2, pos, atoms)"),
            "@LAST@",
        );
        let _ = writeln!(
            out,
            "function pushAll using v(s0: State, now2: Integer, pos: Integer, atoms: Atoms, hz: Integer): State pure {{ {push_all} }}"
        );
        let sticky_all = self.sequential(
            &asc.iter()
                .copied()
                .filter(|id| self.is_summary(*id))
                .collect::<Vec<_>>(),
            |id, prev, _| format!("sticky_{id}({prev}, now2, pos)"),
            "@LAST@",
        );
        let _ = writeln!(
            out,
            "function stickyAll using v(s0: State, now2: Integer, pos: Integer): State pure {{ {sticky_all} }}"
        );
        let lost_all = {
            let mut text = String::from("let r0 = noResults() in ");
            let mut prev = "r0".to_owned();
            for (n, id) in asc.iter().enumerate() {
                let name = format!("r{}", n + 1);
                let _ = write!(
                    text,
                    "let {name} = flatten(pairResults({prev}, newLost_{id}(sb, sa, now2, pos, hz))) in "
                );
                prev = name;
            }
            let _ = write!(text, "{prev}");
            text
        };
        let _ = writeln!(
            out,
            "function lostAll using v(sb: State, sa: State, now2: Integer, pos: Integer, hz: Integer): Results pure {{ {lost_all} }}"
        );
        let attach = {
            let mut text = String::from("let t0 = s in ");
            let mut prev = "t0".to_owned();
            for (n, id) in asc.iter().enumerate() {
                let name = format!("t{}", n + 1);
                let b = self.buffer_of(*id);
                let _ = write!(
                    text,
                    "let {name} = with_buffer_{b}({prev}, map(x in s.buffer_{b}: if x.pf <= p and p <= x.pl then uvCell(x, u, w) else x)) in "
                );
                prev = name;
            }
            let _ = write!(
                text,
                "with_activations({prev}, map(e in s.activations: if e.status.position = p then actUv(e, u, w) else e))"
            );
            text
        };
        let _ = writeln!(
            out,
            "function attach using v(s: State, u: Integer, p: Integer, w: V): State pure {{ {attach} }}\n\
             function startAct using v(s: State, u: Integer, now2: Integer, pos: Integer, atoms: Atoms): StepR pure {{ \
                if size(s.activations) >= {acap} \
                then mk(attach(s, u, pos, vLostBy({lost})), oneResult(resultOf(u, now2, {act}))) \
                else mk(with_activations(s, pushA(s.activations, Activation {{ subformula: u, origin_tick: now2, \
                    status: ActStatus {{ position: pos, rep: 0, acc: vFalse(), pfx: vTrue(), atoms: atoms, uv: noUv() }} }})), noResults()) }}",
            acap = spec.activation_capacity,
            lost = ACTIVATION_LOST,
            act = code::ACTIVATION,
        );
        // Start the instances at this position, ascending.
        let mut starting: Vec<(usize, bool)> = unb.iter().map(|id| (*id, false)).collect();
        if self.node(spec.root).is_none_or(|n| n.interval.is_none()) {
            if !unb.contains(&spec.root) {
                starting.push((spec.root, true));
            } else if let Some(entry) = starting.iter_mut().find(|(id, _)| *id == spec.root) {
                entry.1 = true;
            }
        }
        starting.sort_unstable();
        let start_all = {
            let mut text = String::from("let q0 = mk(s, noResults()) in ");
            let mut prev = "q0".to_owned();
            for (n, (id, is_root)) in starting.iter().enumerate() {
                let name = format!("q{}", n + 1);
                let call = format!("startAct({prev}.state, {id}, now2, pos, atoms)");
                let step = if *is_root {
                    format!("if active then joinR({prev}, {call}) else {prev}")
                } else {
                    format!("joinR({prev}, {call})")
                };
                let _ = write!(text, "let {name} = {step} in ");
                prev = name;
            }
            let _ = write!(text, "{prev}");
            text
        };
        let _ = writeln!(
            out,
            "function startAll using v(s: State, now2: Integer, pos: Integer, atoms: Atoms, active: Boolean): StepR pure {{ {start_all} }}"
        );
        let report_cells = {
            let mut text = String::from("let q0 = mk(s, noResults()) in ");
            let mut prev = "q0".to_owned();
            for (n, id) in asc.iter().enumerate() {
                let name = format!("q{}", n + 1);
                let _ = write!(
                    text,
                    "let {name} = joinR({prev}, report_{id}({prev}.state, wm, hz)) in "
                );
                prev = name;
            }
            let _ = write!(text, "{prev}");
            text
        };
        let fin_cond = if spec.root_expr.is_some() {
            format!(
                "isFinal(v) or (e.subformula = {} and rootSettled(s, e.status.position))",
                spec.root
            )
        } else {
            "isFinal(v)".to_owned()
        };
        let _ = writeln!(
            out,
            "function reportActs using v(s: State, wm: Boolean, hz: Integer): StepR pure {{ \
                let r = fold<ActRep>(a, e in s.activations: \
                    let v = elemVal(s, e, hz) in \
                    let c = codeOf(v) in \
                    let rep = if c = 3 then wm else c != e.status.rep in \
                    let fin = {fin_cond} in \
                    ActRep {{ acts: if fin then a.acts else pushA(a.acts, actRep(e, c)), \
                              results: if rep then push2(a.results, resultOf(e.subformula, e.origin_tick, c)) else a.results, \
                              fins: if fin and isUnb(e.subformula) then pushF(a.fins, Fin {{ u: e.subformula, p: e.status.position, w: v }}) else a.fins }}, \
                    identity: ActRep {{ acts: noActs(), results: noResults(), fins: noFins() }}) in \
                let s2 = with_activations(s, r.acts) in \
                mk(fold<StateAcc>(a, f in r.fins: StateAcc {{ s: attach(a.s, f.u, f.p, f.w) }}, identity: StateAcc {{ s: s2 }}).s, r.results) }}\n\
             function reportAll using v(s: State, wm: Boolean, hz: Integer): StepR pure {{ \
                let c = {report_cells} in \
                joinR(c, reportActs(c.state, wm, hz)) }}"
        );
        // Entries.
        let zero_buffers = |s: &str| {
            let mut text = s.to_owned();
            for n in 0..self.buffers.len() {
                text = if self.is_summary(self.buffers[n]) {
                    format!("with_buffer_{n}({text}, oneCell(summaryCell(vUnknown(), now2)))")
                } else {
                    format!("with_buffer_{n}({text}, noCells())")
                };
            }
            text
        };
        let gap_results = {
            let mut text = String::from("let g0 = noResults() in ");
            let mut prev = "g0".to_owned();
            for (n, id) in asc.iter().enumerate() {
                let b = self.buffer_of(*id);
                let name = format!("g{}", n + 1);
                let _ = write!(
                    text,
                    "let {name} = flatten(pairResults({prev}, map(x in filter(x in s.buffer_{b}: not x.lost and x.rep = {pending}): failedOf({id}, x.tf, gap)))) in ",
                    pending = code::PENDING
                );
                prev = name;
            }
            let _ = write!(text, "{prev}");
            text
        };
        let init_buffers = (0..self.buffers.len())
            .map(|n| {
                if self.is_summary(self.buffers[n]) {
                    format!("buffer_{n}: oneCell(summaryCell(vUnknown(), 0 - 1))")
                } else {
                    format!("buffer_{n}: noCells()")
                }
            })
            .collect::<Vec<_>>()
            .join(", ");
        let init_buffers = if init_buffers.is_empty() {
            String::new()
        } else {
            format!("{init_buffers}, ")
        };
        let zero_state = zero_buffers("s");
        let gap_results_text = format!(
            "let gcells = {gap_results} in \
             let gacts = map(e in filter(e in s.activations: e.status.rep = {pending}): failedOf(e.subformula, e.origin_tick, gap)) in ",
            pending = code::PENDING
        );
        let _ = writeln!(
            out,
            "function {init} using v(): State pure {{ \
                let initial = State {{ now: 0, history_start: 0 - 1, {init_buffers}activations: noActs(), event_position: 0 }} in initial }}\n\
             function onEventR using v(s: State, delta: Integer, i: {inputs}): StepR pure {{ \
                let now2 = s.now + delta in \
                let pos = s.event_position + 1 in \
                let atoms = {atoms} in \
                let active = {active} in \
                let hz = now2 in \
                let sA = dropAll(settleAll(s, hz), hz) in \
                let sB = pushAll(sA, now2, pos, atoms, hz) in \
                let lost = lostAll(sA, sB, now2, pos, hz) in \
                let sB2 = stickyAll(sB, now2, pos) in \
                let sC = settleAll(sB2, hz) in \
                let st = startAll(sC, now2, pos, atoms, active) in \
                let sD = with_activations(st.state, map(e in st.state.activations: foldEvtOne(st.state, e, atoms, pos, hz))) in \
                let rp = reportAll(sD, false, hz) in \
                mk(with_event_position(with_now(rp.state, now2), pos), sortRes(flatten(tripleResults(lost, st.results, rp.results)))) }}\n\
             function onWatermarkR using v(s: State, boundary: Integer, scope_in: Scope): StepR pure {{ \
                let hz = if s.now > boundary then s.now else boundary + 1 in \
                let rp = reportAll(settleAll(s, hz), true, hz) in \
                mk(dropAll(rp.state, hz), sortRes(rp.results)) }}\n\
             function onGapR using v(s: State, gap: Integer): StepR pure {{ \
                let now2 = s.now + gap in \
                {gap_results_text}\
                mk(with_history_start(with_now(with_activations({zero_state}, noActs()), now2), now2), sortRes(flatten(tripleResults(gcells, gacts, noResults())))) }}\n\
             function {on_event} using v(s: State, delta: Integer, i: {inputs}): Step pure {{ let r = onEventR(s, delta, i) in Step(r.state, r.results) }}\n\
             function {on_watermark} using v(s: State, boundary: Integer, scope_in: {scope}): Step pure {{ let r = onWatermarkR(s, boundary, scope_in) in Step(r.state, r.results) }}\n\
             function {on_gap} using v(s: State, gap: Integer): Step pure {{ let r = onGapR(s, gap) in Step(r.state, r.results) }}",
            init = names::INIT,
            on_event = names::ON_EVENT,
            on_watermark = names::ON_WATERMARK,
            on_gap = names::ON_GAP,
            inputs = names::INPUTS,
            scope = names::SCOPE,
            atoms = self.atoms_expr(),
            active = match spec.activation {
                ActivationKind::Origin => "pos = 1".to_owned(),
                ActivationKind::Each => "true".to_owned(),
                ActivationKind::EachGuarded => self.guard_expr(),
            },
            gap_results_text = gap_results_text,
        );
        out
    }
}

/// The complete-V1 declarations of the plan's types and entries.
pub fn render(spec: &EntrySpec) -> String {
    let gen = Gen::new(spec);
    let mut out = String::new();
    let w = &mut out;
    let atom_fields = spec
        .atoms
        .iter()
        .map(|atom| format!("a{atom}: Boolean;"))
        .collect::<Vec<_>>()
        .join(" ");
    let inputs_fields = match &spec.clause {
        Some(clause) => clause
            .parameters
            .iter()
            .map(|(name, ty)| format!("{name}: {ty};"))
            .collect::<Vec<_>>()
            .join(" "),
        None => {
            let mut fields = atom_fields.clone();
            if spec.activation == ActivationKind::EachGuarded {
                fields.push_str(" guard: Boolean;");
            }
            fields
        }
    };
    let _ = writeln!(
        w,
        "record V {{ oT: Boolean; oF: Boolean; cT: Boolean; cF: Boolean; lost: Integer; atomLost: Integer; }}\n\
         record UVal {{ u: Integer; v: V; }}\n\
         record {atoms} {{ {atom_fields} }}\n\
         record Cell {{ pf: Integer; pl: Integer; tf: Integer; tl: Integer; lost: Boolean; hasSet: Boolean; fv: V; rep: Integer; inputs: {atoms}; uv: Sequence<UVal>; }}\n\
         type Cells = Sequence<Cell>;\n\
         record ActStatus {{ position: Integer; rep: Integer; acc: V; pfx: V; atoms: {atoms}; uv: Sequence<UVal>; }}\n\
         record Activation {{ subformula: Integer; origin_tick: Integer; status: ActStatus; }}\n\
         record {state} {{ {state_types} }}\n\
         record {inputs} {{ {inputs_fields} }}\n\
         record {scope} {{ subject: Integer; }}\n\
         record Instance {{ subject: String; subformula: Integer; origin_tick: Integer; }}\n\
         record ReadingGapExceeded {{ gap: Integer; max_reading_gap: Integer; }}\n\
         record LimitReached {{ limit: String; amount: Integer; setting: String; }}\n\
         union {outcome} {{ Failed(ReadingGapExceeded), False, Incomplete(LimitReached), Indeterminate, Pending, True }}\n\
         record {result} {{ instance: Instance; outcome: {outcome}; }}\n\
         type Results = Sequence<{result}>;\n\
         tuple Step({state}, Results);\n\
         record StepR {{ state: {state}; results: Results; }}\n\
         record Acc {{ acc: V; pfx: V; }}\n\
         record Flag {{ b: Boolean; }}\n\
         record CellsAcc {{ cells: Cells; }}\n\
         record GoneAcc {{ gone: Cells; stop: Boolean; }}\n\
         record SumAcc {{ sm: Cell; kept: Cells; stop: Boolean; }}\n\
         record RepAcc {{ cells: Cells; results: Results; }}\n\
         record ActsAcc {{ acts: Sequence<Activation>; }}\n\
         record Fin {{ u: Integer; p: Integer; w: V; }}\n\
         record ActRep {{ acts: Sequence<Activation>; results: Results; fins: Sequence<Fin>; }}\n\
         record StateAcc {{ s: {state}; }}\n\
         record FoundCell {{ found: Boolean; c: Cell; }}\n\
         record FoundAct {{ found: Boolean; a: Activation; }}\n\
         record FoundUv {{ found: Boolean; v: V; }}",
        atoms = names::ATOMS,
        state = names::STATE,
        state_types = gen.state_types(),
        inputs = names::INPUTS,
        scope = names::SCOPE,
        result = names::RESULT,
        outcome = names::OUTCOME,
    );
    // The value algebra.
    let _ = writeln!(
        w,
        "function vTrue using v(): V pure {{ V {{ oT: true, oF: false, cT: true, cF: false, lost: 0, atomLost: 0 }} }}\n\
         function vFalse using v(): V pure {{ V {{ oT: false, oF: true, cT: false, cF: true, lost: 0, atomLost: 0 }} }}\n\
         function vUnknown using v(): V pure {{ V {{ oT: true, oF: true, cT: true, cF: true, lost: 0, atomLost: 0 }} }}\n\
         function vLostBy using v(k: Integer): V pure {{ V {{ oT: true, oF: true, cT: true, cF: true, lost: k, atomLost: 0 }} }}\n\
         function vFuture using v(): V pure {{ V {{ oT: true, oF: true, cT: false, cF: true, lost: 0, atomLost: 0 }} }}\n\
         function vId using v(a: V): V pure {{ a }}\n\
         function vNot using v(a: V): V pure {{ V {{ oT: a.oF, oF: a.oT, cT: a.cF, cF: a.cT, lost: a.lost, atomLost: a.atomLost }} }}\n\
         function minPos using v(a: Integer, b: Integer): Integer pure {{ if a = 0 then b else if b = 0 then a else if a < b then a else b }}\n\
         function vAnd using v(a: V, b: V): V pure {{ V {{ oT: a.oT and b.oT, oF: a.oF or b.oF, cT: a.cT and b.cT, cF: a.cF or b.cF, \
            lost: if a.lost != 0 then a.lost else b.lost, atomLost: minPos(a.atomLost, b.atomLost) }} }}\n\
         function vAtomLost using v(k: Integer): V pure {{ V {{ oT: true, oF: true, cT: true, cF: true, lost: 0, atomLost: k }} }}\n\
         function vOr using v(a: V, b: V): V pure {{ vNot(vAnd(vNot(a), vNot(b))) }}\n\
         function vOf using v(b: Boolean): V pure {{ if b then vTrue() else vFalse() }}\n\
         function isFinal using v(a: V): Boolean pure {{ a.oT != a.oF }}\n\
         function vIsFalse using v(a: V): Boolean pure {{ not a.oT and a.oF and not a.cT and a.cF and a.lost = 0 and a.atomLost = 0 }}\n\
         function vIsTrue using v(a: V): Boolean pure {{ a.oT and not a.oF and a.cT and not a.cF and a.lost = 0 and a.atomLost = 0 }}"
    );
    // Outcome codes.
    let cap_of = {
        let mut text = String::new();
        for node in gen.intervals() {
            let _ = write!(text, "if k = {} then {} else ", node.id, gen.cap(node));
        }
        text.push('0');
        text
    };
    let _ = writeln!(
        w,
        "function capOf using v(k: Integer): Integer pure {{ {cap_of} }}\n\
         function codeOf using v(a: V): Integer pure {{ \
            if a.oT and not a.oF then {t} \
            else if not a.oT then {f} \
            else if a.atomLost > 0 then {atom_base} + a.atomLost - 1 \
            else if a.lost > 0 then (if a.lost = {act_lost} then {act} else {buf_base} + capOf(a.lost - 1)) \
            else if a.cT != a.cF then {pend} \
            else {ind} }}\n\
         function outcomeOf using v(c: Integer): {outcome} pure {{ \
            if c >= {buf_base} then {outcome}::Incomplete(LimitReached {{ limit: \"event_buffer\", amount: c - {buf_base}, setting: \"monitor.max_event_rate\" }}) \
            else if c >= {atom_base} then {outcome}::Incomplete(LimitReached {{ limit: \"atom_projection\", amount: c - {atom_base}, setting: \"monitor.atom_projection\" }}) \
            else if c = {t} then {outcome}::True \
            else if c = {f} then {outcome}::False \
            else if c = {pend} then {outcome}::Pending \
            else if c = {act} then {outcome}::Incomplete(LimitReached {{ limit: \"activation\", amount: {acap}, setting: \"monitor.max_activations\" }}) \
            else {outcome}::Indeterminate }}\n\
         function resultOf using v(node: Integer, tick: Integer, c: Integer): {result} pure {{ \
            {result} {{ instance: Instance {{ subject: \"{subject}\", subformula: node, origin_tick: tick }}, outcome: outcomeOf(c) }} }}\n\
         function failedOf using v(node: Integer, tick: Integer, gap: Integer): {result} pure {{ \
            {result} {{ instance: Instance {{ subject: \"{subject}\", subformula: node, origin_tick: tick }}, \
                outcome: {outcome}::Failed(ReadingGapExceeded {{ gap: gap, max_reading_gap: {gapmax} }}) }} }}",
        t = code::TRUE,
        f = code::FALSE,
        pend = code::PENDING,
        ind = code::INDETERMINATE,
        act = code::ACTIVATION,
        act_lost = ACTIVATION_LOST,
        atom_base = code::ATOM_BASE,
        buf_base = code::BUFFER_BASE,
        outcome = names::OUTCOME,
        result = names::RESULT,
        subject = spec.subject,
        gapmax = spec.max_reading_gap,
        acap = spec.activation_capacity,
    );
    if let Some(clause) = &spec.clause {
        let parameters = clause
            .parameters
            .iter()
            .map(|(name, ty)| format!("{name}: {ty}"))
            .collect::<Vec<_>>()
            .join(", ");
        for (atom, expression) in clause
            .atoms
            .iter()
            .filter(|(atom, _)| !spec.unprojectable.contains(atom))
        {
            let _ = writeln!(
                w,
                "function atom{atom} using {profile}({parameters}): Boolean pure {{ {expression} }}",
                profile = clause.profile
            );
        }
        if let Some(guard) = &clause.guard {
            let _ = writeln!(
                w,
                "function guardFn using {profile}({parameters}): Boolean pure {{ {guard} }}",
                profile = clause.profile
            );
        }
    }
    if let Some(unit) = &spec.tick_unit {
        let _ = writeln!(w, "record TickUnit {{ elapsed: Quantity<{unit}>; }}");
    }
    let zero_atoms = format!(
        "{} {{ {} }}",
        names::ATOMS,
        spec.atoms
            .iter()
            .map(|atom| format!("a{atom}: false"))
            .collect::<Vec<_>>()
            .join(", ")
    );
    let zero_status = "ActStatus { position: 0, rep: 0, acc: vFalse(), pfx: vTrue(), atoms: zeroAtoms(), uv: noUv() }"
        .to_owned();
    let _ = writeln!(
        w,
        "function pairCells using v(a: Cells, b: Cells): Sequence<Cells> pure {{ sequence[a, b] }}\n\
         function pairResults using v(a: Results, b: Results): Sequence<Results> pure {{ sequence[a, b] }}\n\
         function tripleResults using v(a: Results, b: Results, c: Results): Sequence<Results> pure {{ sequence[a, b, c] }}\n\
         function pairActs using v(a: Sequence<Activation>, b: Sequence<Activation>): Sequence<Sequence<Activation>> pure {{ sequence[a, b] }}\n\
         function pairFins using v(a: Sequence<Fin>, b: Sequence<Fin>): Sequence<Sequence<Fin>> pure {{ sequence[a, b] }}\n\
         function pairUv using v(a: Sequence<UVal>, b: Sequence<UVal>): Sequence<Sequence<UVal>> pure {{ sequence[a, b] }}\n\
         function noActs using v(): Sequence<Activation> pure {{ sequence[] }}\n\
         function noFins using v(): Sequence<Fin> pure {{ sequence[] }}\n\
         function noUv using v(): Sequence<UVal> pure {{ sequence[] }}\n\
         function noCells using v(): Cells pure {{ sequence[] }}\n\
         function oneCell using v(c: Cell): Cells pure {{ sequence[c] }}\n\
         function noResults using v(): Results pure {{ sequence[] }}\n\
         function oneResult using v(r: {result}): Results pure {{ sequence[r] }}\n\
         function zeroAtoms using v(): {atoms} pure {{ {zero_atoms} }}\n\
         function zeroCell using v(): Cell pure {{ Cell {{ pf: 0, pl: 0, tf: 0, tl: 0, lost: false, hasSet: false, fv: vUnknown(), rep: 0, inputs: zeroAtoms(), uv: noUv() }} }}\n\
         function summaryCell using v(acc: V, hs: Integer): Cell pure {{ \
            Cell {{ pf: 0 - 1, pl: 0 - 1, tf: hs, tl: hs, lost: false, hasSet: true, fv: acc, rep: 0, inputs: zeroAtoms(), uv: noUv() }} }}\n\
         function zeroAct using v(): Activation pure {{ Activation {{ subformula: 0, origin_tick: 0, status: {zero_status} }} }}\n\
         function push using v(s: Cells, c: Cell): Cells pure {{ flatten(pairCells(s, oneCell(c))) }}\n\
         function push2 using v(s: Results, r: {result}): Results pure {{ flatten(pairResults(s, oneResult(r))) }}\n\
         function pushA using v(s: Sequence<Activation>, a: Activation): Sequence<Activation> pure {{ flatten(pairActs(s, sequence[a])) }}\n\
         function pushF using v(s: Sequence<Fin>, f: Fin): Sequence<Fin> pure {{ flatten(pairFins(s, sequence[f])) }}\n\
         function joinR using v(a: StepR, b: StepR): StepR pure {{ mk(b.state, flatten(pairResults(a.results, b.results))) }}\n\
         function mk using v(s: {state}, r: Results): StepR pure {{ StepR {{ state: s, results: r }} }}\n\
         function lastOf using v(s: Cells): Cell pure {{ fold<CellsLast>(a, x in s: CellsLast {{ c: x }}, identity: CellsLast {{ c: zeroCell() }}).c }}\n\
         record CellsLast {{ c: Cell; }}\n\
         function dropLast using v(s: Cells): Cells pure {{ \
            fold<Keep>(k, x in s: \
                if k.j + 1 < size(s) then Keep {{ j: k.j + 1, kept: push(k.kept, x) }} \
                else Keep {{ j: k.j + 1, kept: k.kept }}, \
                identity: Keep {{ j: 0, kept: noCells() }}).kept }}\n\
         record Keep {{ j: Integer; kept: Cells; }}\n\
         function findCell using v(s: Cells, p: Integer): FoundCell pure {{ \
            fold<FoundCell>(a, x in s: if x.pf <= p and p <= x.pl then FoundCell {{ found: true, c: x }} else a, \
                identity: FoundCell {{ found: false, c: zeroCell() }}) }}\n\
         function findAct using v(s: Sequence<Activation>, u: Integer, p: Integer): FoundAct pure {{ \
            fold<FoundAct>(a, e in s: if e.subformula = u and e.status.position = p then FoundAct {{ found: true, a: e }} else a, \
                identity: FoundAct {{ found: false, a: zeroAct() }}) }}\n\
         function uvFind using v(uv: Sequence<UVal>, u: Integer): FoundUv pure {{ \
            fold<FoundUv>(a, x in uv: if x.u = u then FoundUv {{ found: true, v: x.v }} else a, \
                identity: FoundUv {{ found: false, v: vUnknown() }}) }}\n\
         function setCell using v(x: Cell, w: V): Cell pure {{ \
            Cell {{ pf: x.pf, pl: x.pl, tf: x.tf, tl: x.tl, lost: x.lost, hasSet: true, fv: w, rep: x.rep, inputs: x.inputs, uv: x.uv }} }}\n\
         function repCell using v(x: Cell, c: Integer): Cell pure {{ \
            Cell {{ pf: x.pf, pl: x.pl, tf: x.tf, tl: x.tl, lost: x.lost, hasSet: x.hasSet, fv: x.fv, rep: c, inputs: x.inputs, uv: x.uv }} }}\n\
         function uvCell using v(x: Cell, u: Integer, w: V): Cell pure {{ \
            Cell {{ pf: x.pf, pl: x.pl, tf: x.tf, tl: x.tl, lost: x.lost, hasSet: x.hasSet, fv: x.fv, rep: x.rep, inputs: x.inputs, uv: flatten(pairUv(x.uv, sequence[UVal {{ u: u, v: w }}])) }} }}\n\
         function actAcc using v(e: Activation, acc: V, pfx: V): Activation pure {{ \
            Activation {{ subformula: e.subformula, origin_tick: e.origin_tick, status: ActStatus {{ position: e.status.position, rep: e.status.rep, acc: acc, pfx: pfx, atoms: e.status.atoms, uv: e.status.uv }} }} }}\n\
         function actRep using v(e: Activation, c: Integer): Activation pure {{ \
            Activation {{ subformula: e.subformula, origin_tick: e.origin_tick, status: ActStatus {{ position: e.status.position, rep: c, acc: e.status.acc, pfx: e.status.pfx, atoms: e.status.atoms, uv: e.status.uv }} }} }}\n\
         function actUv using v(e: Activation, u: Integer, w: V): Activation pure {{ \
            Activation {{ subformula: e.subformula, origin_tick: e.origin_tick, status: ActStatus {{ position: e.status.position, rep: e.status.rep, acc: e.status.acc, pfx: e.status.pfx, atoms: e.status.atoms, uv: flatten(pairUv(e.status.uv, sequence[UVal {{ u: u, v: w }}])) }} }} }}\n\
         function resKey using v(r: {result}): Integer pure {{ r.instance.subformula * 1000000000000 + r.instance.origin_tick }}\n\
         function insertRes using v(rs: Results, r: {result}): Results pure {{ \
            flatten(tripleResults(filter(x in rs: resKey(x) <= resKey(r)), oneResult(r), filter(x in rs: resKey(x) > resKey(r)))) }}\n\
         function sortRes using v(rs: Results): Results pure {{ fold<Results>(a, x in rs: insertRes(a, x), identity: noResults()) }}\n\
         {setters}",
        result = names::RESULT,
        atoms = names::ATOMS,
        state = names::STATE,
        setters = gen.setters(),
    );
    for node in &spec.nodes {
        let _ = writeln!(w, "{}", gen.node_functions(node));
    }
    let _ = writeln!(w, "{}", gen.entries());
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_checked::model::temporal::UnaryTemporal;
    use ix_trace_rs::trace;

    const DEPTH: usize = 100_000;
    const DROP_DEPTH: usize = 1_000_000;

    fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("spawns")
            .join()
            .expect("no overflow or panic on a 512 KiB stack")
    }

    /// The derived form of [`Expr`], kept to compare the hand impls with.
    #[derive(Clone, Debug, PartialEq)]
    enum Derived {
        Const(bool),
        Unknown,
        Atom(usize),
        Leaf(usize),
        Not(Box<Derived>),
        And(Box<Derived>, Box<Derived>),
        Or(Box<Derived>, Box<Derived>),
        Implies(Box<Derived>, Box<Derived>),
    }

    fn derived(expr: &Expr) -> Derived {
        let pair = |a: &Expr, b: &Expr| (Box::new(derived(a)), Box::new(derived(b)));
        match expr {
            Expr::Const(value) => Derived::Const(*value),
            Expr::Unknown => Derived::Unknown,
            Expr::Atom(index) => Derived::Atom(*index),
            Expr::Leaf(index) => Derived::Leaf(*index),
            Expr::Not(a) => Derived::Not(Box::new(derived(a))),
            Expr::And(a, b) => {
                let (a, b) = pair(a, b);
                Derived::And(a, b)
            }
            Expr::Or(a, b) => {
                let (a, b) = pair(a, b);
                Derived::Or(a, b)
            }
            Expr::Implies(a, b) => {
                let (a, b) = pair(a, b);
                Derived::Implies(a, b)
            }
        }
    }

    /// The recursive body [`expr_of`] replaces.
    fn expr_of_recursive(nodes: &[FormulaNode], index: usize) -> Derived {
        let child = |id: FormulaNodeId| Box::new(expr_of_recursive(nodes, id.index()));
        match &nodes[index] {
            FormulaNode::Constant(value) => Derived::Const(*value),
            FormulaNode::Holds => Derived::Atom(index),
            FormulaNode::Aggregate => Derived::Unknown,
            FormulaNode::Not(a) => Derived::Not(child(*a)),
            FormulaNode::And(a, b) => Derived::And(child(*a), child(*b)),
            FormulaNode::Or(a, b) => Derived::Or(child(*a), child(*b)),
            FormulaNode::Implies(a, b) => Derived::Implies(child(*a), child(*b)),
            FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => Derived::Leaf(index),
        }
    }

    /// The recursive body [`Gen::render`] replaces.
    fn render_recursive(gen: &Gen<'_>, expr: &Expr) -> String {
        match expr {
            Expr::Unknown => "vUnknown()".to_owned(),
            Expr::Const(true) => "vTrue()".to_owned(),
            Expr::Const(false) => "vFalse()".to_owned(),
            Expr::Atom(index) if gen.spec.unprojectable.contains(index) => {
                format!("vAtomLost({})", index + 1)
            }
            Expr::Atom(index) => format!("vOf(a.a{index})"),
            Expr::Leaf(node) => match gen.node(*node) {
                Some(spec) if spec.interval.is_some() => format!("val_{node}(s, p, hz)"),
                _ => format!("uleaf_{node}(s, uv, p, hz)"),
            },
            Expr::Not(a) => format!("vNot({})", render_recursive(gen, a)),
            Expr::And(a, b) => format!(
                "vAnd({}, {})",
                render_recursive(gen, a),
                render_recursive(gen, b)
            ),
            Expr::Or(a, b) => format!(
                "vOr({}, {})",
                render_recursive(gen, a),
                render_recursive(gen, b)
            ),
            Expr::Implies(a, b) => format!(
                "vOr(vNot({}), {})",
                render_recursive(gen, a),
                render_recursive(gen, b)
            ),
        }
    }

    /// The recursive leaf collection the two `collect` bodies did.
    fn leaves_recursive(expr: &Expr, out: &mut Vec<usize>) {
        match expr {
            Expr::Leaf(node) => out.push(*node),
            Expr::Not(a) => leaves_recursive(a, out),
            Expr::And(a, b) | Expr::Or(a, b) | Expr::Implies(a, b) => {
                leaves_recursive(a, out);
                leaves_recursive(b, out);
            }
            Expr::Const(_) | Expr::Unknown | Expr::Atom(_) => {}
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    fn id(index: usize) -> FormulaNodeId {
        FormulaNodeId::from_arena_index(index)
    }

    /// A random formula arena node of at most `depth` Boolean levels; an
    /// operand is sometimes an earlier node, so the arena is a DAG.
    fn random(rng: &mut Rng, nodes: &mut Vec<FormulaNode>, depth: usize) -> usize {
        let operand = |rng: &mut Rng, nodes: &mut Vec<FormulaNode>| {
            if !nodes.is_empty() && rng.below(5) == 0 {
                id(rng.below(nodes.len()))
            } else {
                id(random(rng, nodes, depth - 1))
            }
        };
        let choice = if depth == 0 {
            rng.below(4)
        } else {
            rng.below(8)
        };
        let node = match choice {
            0 => FormulaNode::Constant(rng.below(2) == 0),
            1 => FormulaNode::Holds,
            2 => FormulaNode::Aggregate,
            3 => FormulaNode::Unary {
                operator: UnaryTemporal::Eventually,
                interval: None,
                operand: id(0),
            },
            4 => FormulaNode::Not(operand(rng, nodes)),
            5 => FormulaNode::And(operand(rng, nodes), operand(rng, nodes)),
            6 => FormulaNode::Or(operand(rng, nodes), operand(rng, nodes)),
            _ => FormulaNode::Implies(operand(rng, nodes), operand(rng, nodes)),
        };
        nodes.push(node);
        nodes.len() - 1
    }

    fn thresholds() -> Thresholds {
        Thresholds {
            all_lo: 0,
            all_hi: 1,
            none_lo: -1,
            none_hi: 2,
            zero_in: true,
            guard_lo: 0,
            guard_none: -1,
            guarded: false,
        }
    }

    /// A spec whose even formula indices below 64 are interval operators
    /// and whose atoms divisible by 3 are unprojectable, so every leaf form
    /// of the rendering is reached.
    fn spec() -> EntrySpec {
        EntrySpec {
            atoms: Vec::new(),
            nodes: (0..64)
                .step_by(2)
                .map(|id| NodeSpec {
                    id,
                    future: true,
                    dual: false,
                    phi: None,
                    psi: Expr::Unknown,
                    interval: Some(IntervalSpec {
                        thresholds: thresholds(),
                        capacity: 1,
                        retention: 1,
                        lookahead: None,
                    }),
                    carrier: None,
                    summary: false,
                    start: None,
                })
                .collect(),
            root: 0,
            root_expr: None,
            activation: ActivationKind::Origin,
            subject: String::new(),
            max_reading_gap: 1,
            activation_capacity: 1,
            clause: None,
            unprojectable: (0..64).step_by(3).collect(),
            tick_unit: None,
        }
    }

    #[derive(Debug)]
    #[allow(
        dead_code,
        reason = "the fields are read only through the derived Debug"
    )]
    struct Holder<T> {
        expr: T,
        after: usize,
    }

    /// TC-902: on random formula arenas up to 40 levels deep, the heap-stack
    /// lowering, rendering and leaf collection equal the recursive bodies,
    /// and `Clone`, `PartialEq` and both `Debug` forms (also nested in a
    /// derived struct) equal the derived ones.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn walks_and_traits_match_the_recursive_and_derived_forms() {
        let spec = spec();
        let gen = Gen::new(&spec);
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let mut compounds = 0;
        for _ in 0..2000 {
            let mut nodes = Vec::new();
            let depth = 1 + rng.below(40);
            let root = random(&mut rng, &mut nodes, depth);
            let expr = expr_of(&nodes, root);
            let expected = expr_of_recursive(&nodes, root);
            assert_eq!(derived(&expr), expected);
            compounds += usize::from(expr.compound().is_some());

            assert_eq!(gen.render(&expr), render_recursive(&gen, &expr));
            let (mut leaves, mut expected_leaves) = (Vec::new(), Vec::new());
            expr.leaves(&mut leaves);
            leaves_recursive(&expr, &mut expected_leaves);
            assert_eq!(leaves, expected_leaves);

            let copy = expr.clone();
            assert_eq!(derived(&copy), expected);
            assert!(copy == expr);
            assert_eq!(format!("{expr:?}"), format!("{expected:?}"));
            assert_eq!(format!("{expr:#?}"), format!("{expected:#?}"));
            assert_eq!(format!("{expr:x?}"), format!("{expected:x?}"));
            let held = Holder {
                expr: expr.clone(),
                after: 1,
            };
            let derived_held = Holder {
                expr: expected.clone(),
                after: 1,
            };
            assert_eq!(format!("{held:#?}"), format!("{derived_held:#?}"));

            let mut other_nodes = Vec::new();
            let other_depth = 1 + rng.below(4);
            let other_root = random(&mut rng, &mut other_nodes, other_depth);
            let other = expr_of(&other_nodes, other_root);
            assert_eq!(
                other == expr,
                expr_of_recursive(&other_nodes, other_root) == expected
            );
        }
        assert!(
            compounds > 1000,
            "the generator builds compounds: {compounds}"
        );
    }

    /// `not` and `and` alternating `depth` levels over an atom, with a
    /// temporal operator as the other operand of each `and`.
    fn chain(depth: usize) -> Expr {
        let mut expr = Expr::Atom(1);
        for level in 0..depth {
            expr = if level % 2 == 0 {
                Expr::Not(Box::new(expr))
            } else {
                Expr::And(Box::new(expr), Box::new(Expr::Leaf(2)))
            };
        }
        expr
    }

    /// FR-356-AC-8 (TC-902): a 1,000,000-deep expression drops on a 512 KiB
    /// stack.
    #[trace("FR-356-AC-8", "TC-902")]
    #[test]
    fn a_deep_expression_drops_on_a_small_stack() {
        let expr = chain(DROP_DEPTH);
        on_small_stack(move || drop(expr));
    }

    /// TC-902: a 100,000-deep expression is lowered from its arena,
    /// rendered, cloned, compared, printed and its leaves collected on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_expression_walks_on_a_small_stack() {
        on_small_stack(|| {
            let mut nodes: Vec<FormulaNode> = (0..DEPTH)
                .map(|level| {
                    if level % 2 == 0 {
                        FormulaNode::Not(id(level + 1))
                    } else {
                        FormulaNode::And(id(level + 1), id(DEPTH + 1))
                    }
                })
                .collect();
            nodes.push(FormulaNode::Holds);
            nodes.push(FormulaNode::Unary {
                operator: UnaryTemporal::Eventually,
                interval: None,
                operand: id(DEPTH),
            });
            let expr = expr_of(&nodes, 0);
            let copy = expr.clone();
            assert!(copy == expr);
            let mut changed: Vec<FormulaNode> = nodes
                .iter()
                .map(|node| match node {
                    FormulaNode::Not(child) => FormulaNode::Not(*child),
                    FormulaNode::And(left, right) => FormulaNode::And(*left, *right),
                    FormulaNode::Holds => FormulaNode::Holds,
                    FormulaNode::Unary {
                        operator,
                        interval: None,
                        operand,
                    } => FormulaNode::Unary {
                        operator: *operator,
                        interval: None,
                        operand: *operand,
                    },
                    _ => unreachable!("the deep fixture contains only these node kinds"),
                })
                .collect();
            changed[DEPTH] = FormulaNode::Constant(true);
            assert!(expr_of(&changed, 0) != expr);

            let spec = spec();
            let text = Gen::new(&spec).render(&expr);
            assert!(text.starts_with("vNot(vAnd(vNot(vAnd("));
            assert_eq!(text.matches("uleaf_").count(), DEPTH / 2);

            let printed = format!("{expr:?}");
            assert!(printed.starts_with("Not(And(Not(And("));
            assert_eq!(printed.matches("Leaf(").count(), DEPTH / 2);

            let mut leaves = Vec::new();
            expr.leaves(&mut leaves);
            assert_eq!(leaves.len(), DEPTH / 2);
        });
    }
}
