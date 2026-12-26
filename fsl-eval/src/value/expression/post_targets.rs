// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "Directly solved assignments" and FR-851 "Eligible conjuncts": what
//! the top-level conjuncts of a postcondition say about object fields,
//! with each conjunct's pre-state side evaluated once.
//!
//! A conjunct is an *equation* `self.f = e` or `p.f = e` (either side), or the Boolean
//! field literal `self.b` or `not self.b`; or a *bound* `self.f op e` (either
//! side) with `op` one of `<`, `<=`, `>=`, `>`. In both, `e` reads only
//! `pre(...)` terms, the operation's arguments and literals. Every other
//! conjunct says nothing here and is left to the clause's own evaluation on
//! each candidate. A *guarded* conjunct `G implies C`, `G or C` or `C or G`
//! whose `G` reads no post-state has one `G` for the application, so it is
//! read as the conjuncts of `C` or, when `G` decides it, says nothing.
//! Only the clause's defined prefix is read (FR-851
//! "Defined prefix"): the targets stop at the first conjunct that may be
//! undefined on some candidate, so narrowing never skips a candidate whose
//! clause enumeration would leave undefined. Both routes read their clause through
//! [`NodeSource`], so they find the same conjuncts.

use filament_checked::node::{Connective, NodeKind};
use filament_eval::FamilyOutcome;
use filament_exact::{
    ObjectReference, OrderingOperator, Outcome, SemanticStop, Stop, Value, ValueType,
};
use filament_semantic_value::declaration::{EqualityOperator, FieldRef};
use ix_trace_rs::implements;

use super::evaluate::node_source::NodeSource;
use super::evaluate::short_circuit;
use super::CallFailure;

/// A direct field read on the receiver or a bound operation argument.
#[derive(Debug)]
pub struct PostField {
    /// The object argument when the read is through a parameter.
    pub argument: Option<ObjectReference>,
    /// The declaration used to check the read.
    pub declaration: FieldRef,
}

/// What one conjunct of a postcondition says about an object field.
#[derive(Debug)]
pub enum PostTarget {
    /// `self.field = e`: `value` is `e`'s value, `None` when its evaluation
    /// was not `Completed`.
    Equation {
        /// The field read.
        field: PostField,
        /// The value of `e`.
        value: Option<Value>,
    },
    /// `self.field = e` where `e` is a decimal whose exact value lies outside
    /// the decimal type it is read at, which is the field's own type: no value
    /// of the field's domain equals it, so the solved candidate set is empty.
    OutsideDomain {
        /// The field read.
        field: PostField,
    },
    /// `self.field operator e`, the field on the left: `value` is `e`'s
    /// value, `None` when its evaluation was not `Completed`.
    Bound {
        /// The field read.
        field: PostField,
        /// The comparison, read with the field as its left operand.
        operator: OrderingOperator,
        /// The value of `e`.
        value: Option<Value>,
    },
}

/// What a postcondition says about the application's object fields.
#[derive(Debug, Default)]
pub struct PostTargets {
    /// Whether the clause names `result`: an application with such a clause
    /// is enumerated (FR-120 "Eligible").
    pub names_result: bool,
    /// The clause's equation and bound conjuncts, in conjunct order.
    pub targets: Vec<PostTarget>,
}

/// The targets of the postcondition `body`, whose slot 0 is `self` and whose
/// slot 1 is `result` when `binds_result`. `evaluate` computes one `e` or
/// guard; it is called only for one that reads no post-state.
#[implements(
    "FR-851-AC-6",
    "FR-851-AC-7",
    "FR-851-AC-8",
    "FR-851-AC-9",
    "FR-120-AC-44"
)]
pub(super) fn targets<'a, N: NodeSource<'a>>(
    body: N,
    binds_result: bool,
    frame: &[Option<Value>],
    admitted: &dyn Fn(&PostField) -> bool,
    mut evaluate: impl FnMut(N) -> Result<FamilyOutcome<Value>, CallFailure>,
) -> Result<PostTargets, CallFailure> {
    if binds_result && reads_slot(body, 1) {
        return Ok(PostTargets {
            names_result: true,
            targets: Vec::new(),
        });
    }
    // Set when the last `completed` call was refused as a decimal outside its
    // own target type (`PostTarget::OutsideDomain`).
    let out_of_domain = std::cell::Cell::new(false);
    let mut completed = |node: N| -> Result<Option<Value>, CallFailure> {
        out_of_domain.set(false);
        Ok(match evaluate(node)? {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Some(value),
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                filament_exact::Refusal::DecimalOutOfDomain { .. },
            )))) => {
                out_of_domain.set(true);
                None
            }
            // An interruption is no verdict about the conjunct.
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Cancelled { cause })) => {
                return Err(CallFailure::Cancelled(cause));
            }
            _ => None,
        })
    };
    let mut targets = Vec::new();
    // FR-851 "Defined prefix": a conjunct narrows only while every conjunct
    // before it is defined on every candidate, so each candidate narrowing
    // skips has its clause `Completed(false)` under enumeration.
    let mut pending = vec![body];
    while let Some(conjunct) = pending.pop() {
        let target = match conjunct.kind() {
            NodeKind::Connective(Connective::And, _, left, right) => {
                pending.push(conjunct.at(*right));
                pending.push(conjunct.at(*left));
                continue;
            }
            NodeKind::Literal(_) => continue,
            // The guard has one value on every candidate, and the conjunct is
            // then decided or has the value of its other operand.
            NodeKind::Connective(connective, _, left, right) => {
                let (left, right) = (conjunct.at(*left), conjunct.at(*right));
                let Some(side) = guard_of(left, right) else {
                    break;
                };
                let guard = match side {
                    Guard::Left => left,
                    Guard::Right => right,
                };
                let Some(Value::Boolean(value)) = completed(guard)? else {
                    break;
                };
                match side {
                    Guard::Left if short_circuit(connective, value).is_none() => {
                        pending.push(right);
                    }
                    Guard::Right if matches!(connective, Connective::Or) && !value => {
                        pending.push(left);
                    }
                    // The left operand is evaluated first, so its own fault
                    // on some candidate is the conjunct's.
                    Guard::Right if !operands_defined(left, frame, admitted, &mut completed)? => {
                        break
                    }
                    Guard::Left | Guard::Right => {}
                }
                continue;
            }
            NodeKind::Attribute { .. } if is_boolean(conjunct) => {
                self_field(conjunct).map(|field| PostTarget::Equation {
                    field,
                    value: Some(Value::Boolean(true)),
                })
            }
            NodeKind::Not(operand) => {
                let operand = conjunct.at(*operand);
                self_field(operand)
                    .filter(|_| is_boolean(operand))
                    .map(|field| PostTarget::Equation {
                        field,
                        value: Some(Value::Boolean(false)),
                    })
            }
            NodeKind::Equality(EqualityOperator::Equal, _, left, right) => {
                let left = conjunct.at(*left);
                let right = conjunct.at(*right);
                let equation = if let Some(equation) = oriented(left, right) {
                    Some(equation)
                } else {
                    admitted_argument_equation(left, right, frame, admitted, &mut completed)?
                };
                match equation {
                    Some((field, e)) => {
                        let value = completed(e)?;
                        Some(if value.is_none() && out_of_domain.get() {
                            PostTarget::OutsideDomain { field }
                        } else {
                            PostTarget::Equation { field, value }
                        })
                    }
                    None => None,
                }
            }
            NodeKind::IeeeNumericEquality(left, right) => {
                match oriented(conjunct.at(*left), conjunct.at(*right)) {
                    Some((field, e)) => Some(PostTarget::Equation {
                        field,
                        value: completed(e)?,
                    }),
                    None => None,
                }
            }
            NodeKind::Order(operator, _, left, right) => {
                let (left, right) = (conjunct.at(*left), conjunct.at(*right));
                if let (Some(field), true) = (self_field(left), pre_only(right)) {
                    Some(PostTarget::Bound {
                        field,
                        operator: *operator,
                        value: completed(right)?,
                    })
                } else if let (Some(field), true) = (self_field(right), pre_only(left)) {
                    Some(PostTarget::Bound {
                        field,
                        operator: flipped(*operator),
                        value: completed(left)?,
                    })
                } else {
                    None
                }
            }
            _ => None,
        };
        match target {
            Some(target) => {
                // A target whose `e` has no value is not defined on every
                // candidate: it ends the prefix, and the application is
                // enumerated (FR-120 "Value").
                let undecided = matches!(
                    &target,
                    PostTarget::Equation { value: None, .. }
                        | PostTarget::Bound { value: None, .. }
                );
                targets.push(target);
                if undecided {
                    break;
                }
            }
            None if always_defined(conjunct) => {}
            None => break,
        }
    }
    Ok(PostTargets {
        names_result: false,
        targets,
    })
}

/// FR-851 "Defined prefix": whether `conjunct`, no equation or bound, is
/// defined on every candidate: a comparison whose operands are each a
/// literal, an operation argument, or `self.g` or `pre(self.g)` of a
/// required Boolean, enumeration or integer field, or `not` of one.
#[implements("FR-356-AC-11")]
fn always_defined<'a, N: NodeSource<'a>>(mut conjunct: N) -> bool {
    #[cfg(feature = "test-support")]
    if super::chain_oracle::is_recursive() {
        super::chain_oracle::note("always_defined");
        return always_defined_recursive(conjunct);
    }
    loop {
        #[cfg(feature = "test-support")]
        super::chain_oracle::note("always_defined");
        match conjunct.kind() {
            NodeKind::Not(operand) => conjunct = conjunct.at(*operand),
            NodeKind::Equality(_, _, left, right) | NodeKind::Order(_, _, left, right) => {
                return plain_operand(conjunct.at(*left)) && plain_operand(conjunct.at(*right));
            }
            _ => return false,
        }
    }
}

/// A literal, an operation argument, or a read `self.g` or `pre(self.g)`
/// of a required Boolean, enumeration or integer field.
fn plain_operand<'a, N: NodeSource<'a>>(node: N) -> bool {
    let field = |node: N| {
        self_field(node).is_some()
            && matches!(
                node.value_type(),
                ValueType::Boolean | ValueType::Enum(_) | ValueType::Int(_) | ValueType::Integer
            )
    };
    match node.kind() {
        NodeKind::Literal(_) => true,
        NodeKind::Local(slot) => *slot != 0,
        NodeKind::Pre(operand) => field(node.at(*operand)),
        _ => field(node),
    }
}

/// Whether `node`, a tree of connectives and `not`, has a value on every
/// candidate: each of its leaves does, `completed` giving the value of a part
/// that reads no post-state.
#[implements("FR-851-AC-9")]
fn operands_defined<'a, N: NodeSource<'a>>(
    node: N,
    frame: &[Option<Value>],
    admitted: &dyn Fn(&PostField) -> bool,
    completed: &mut impl FnMut(N) -> Result<Option<Value>, CallFailure>,
) -> Result<bool, CallFailure> {
    let mut pending = vec![node];
    while let Some(next) = pending.pop() {
        let read_once = match next.kind() {
            NodeKind::Connective(_, _, left, right) => {
                pending.push(next.at(*right));
                pending.push(next.at(*left));
                continue;
            }
            NodeKind::Not(operand) => {
                pending.push(next.at(*operand));
                continue;
            }
            _ if pre_only(next) => Some(next),
            NodeKind::Equality(EqualityOperator::Equal, _, left, right) => {
                let left = next.at(*left);
                let right = next.at(*right);
                if let Some((_, e)) = oriented(left, right) {
                    Some(e)
                } else {
                    admitted_argument_equation(left, right, frame, admitted, completed)?
                        .map(|(_, e)| e)
                }
            }
            NodeKind::Equality(_, _, left, right)
            | NodeKind::IeeeNumericEquality(left, right)
            | NodeKind::Order(_, _, left, right) => {
                oriented(next.at(*left), next.at(*right)).map(|(_, e)| e)
            }
            _ => None,
        };
        let defined = match read_once {
            Some(part) => completed(part)?.is_some(),
            None => always_defined(next) || (is_boolean(next) && plain_operand(next)),
        };
        if !defined {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The operand of a connective that reads no post-state.
#[derive(Clone, Copy)]
enum Guard {
    Left,
    Right,
}

/// The operand among `left` and `right` that is [`pre_only`], if one is. Both
/// are scanned in turn, one node at a time, so the cost at each level of a
/// chain is its smaller operand's when that one is the guard.
fn guard_of<'a, N: NodeSource<'a>>(left: N, right: N) -> Option<Guard> {
    let mut left = Some(vec![left]);
    let mut right = Some(vec![right]);
    while left.is_some() || right.is_some() {
        for (scan, guard) in [(&mut left, Guard::Left), (&mut right, Guard::Right)] {
            let Some(pending) = scan else {
                continue;
            };
            let Some(node) = pending.pop() else {
                return Some(guard);
            };
            if !pre_only_operands(node, pending) {
                *scan = None;
            }
        }
    }
    None
}

/// The field and `e` of `left = right` or `right = left`, when one side is
/// a field of `self` and the other reads no post-state.
fn oriented<'a, N: NodeSource<'a>>(left: N, right: N) -> Option<(PostField, N)> {
    match (self_field(left), self_field(right)) {
        (Some(field), _) if pre_only(right) => Some((field, right)),
        (_, Some(field)) if pre_only(left) => Some((field, left)),
        _ => None,
    }
}

/// An equation whose direct post-state field read is through a parameter
/// bound to an object reference. Result-slot reads are excluded by the caller.
#[implements("FR-120-AC-44")]
fn argument_equation<'a, N: NodeSource<'a>>(
    left: N,
    right: N,
    frame: &[Option<Value>],
) -> Option<(PostField, N, N)> {
    [(left, right), (right, left)]
        .into_iter()
        .find_map(|(read, e)| {
            let (slot, declaration) = direct_field(read)?;
            let Some(Some(Value::Reference(argument))) = frame.get(slot) else {
                return None;
            };
            (slot != 0 && pre_only(e)).then(|| {
                (
                    PostField {
                        argument: Some(argument.clone()),
                        declaration: declaration.clone(),
                    },
                    read,
                    e,
                )
            })
        })
}

/// Confirm the argument field against the application's live slots and the
/// clause's observation before using it to prove an equation is defined.
#[implements("FR-851-AC-9", "FR-120-AC-44")]
fn admitted_argument_equation<'a, N: NodeSource<'a>>(
    left: N,
    right: N,
    frame: &[Option<Value>],
    admitted: &dyn Fn(&PostField) -> bool,
    completed: &mut impl FnMut(N) -> Result<Option<Value>, CallFailure>,
) -> Result<Option<(PostField, N)>, CallFailure> {
    let Some((field, read, e)) = argument_equation(left, right, frame) else {
        return Ok(None);
    };
    if admitted(&field) && completed(read)?.is_some() {
        return Ok(Some((field, e)));
    }
    Ok(None)
}

/// `op` read with its operands swapped: `e < self.f` is `self.f > e`.
const fn flipped(operator: OrderingOperator) -> OrderingOperator {
    match operator {
        OrderingOperator::Less => OrderingOperator::Greater,
        OrderingOperator::LessOrEqual => OrderingOperator::GreaterOrEqual,
        OrderingOperator::Greater => OrderingOperator::Less,
        OrderingOperator::GreaterOrEqual => OrderingOperator::LessOrEqual,
    }
}

fn is_boolean<'a, N: NodeSource<'a>>(node: N) -> bool {
    matches!(node.value_type(), ValueType::Boolean)
}

/// The name of the required field `self.f` that `node` reads in the
/// post-state.
fn self_field<'a, N: NodeSource<'a>>(node: N) -> Option<PostField> {
    let (slot, declaration) = direct_field(node)?;
    (slot == 0).then(|| PostField {
        argument: None,
        declaration: declaration.clone(),
    })
}

fn direct_field<'a, N: NodeSource<'a>>(node: N) -> Option<(usize, &'a FieldRef)> {
    match node.kind() {
        NodeKind::Attribute {
            reference,
            field,
            optional: false,
            ..
        } => match node.at(*reference).kind() {
            NodeKind::Local(slot) => Some((*slot, field)),
            _ => None,
        },
        _ => None,
    }
}

/// Whether `node` reads only `pre(...)` terms, the operation's arguments
/// and literals, combined by pure operators: never `self` outside
/// `pre(...)`, a post-state read or a call.
/// A `pre(...)` term may call a function or a dispatched query (FR-120
/// "Eligible"): the call reads the pre-state, so it has one value for the
/// application.
fn pre_only<'a, N: NodeSource<'a>>(node: N) -> bool {
    let mut pending = vec![node];
    while let Some(next) = pending.pop() {
        if !pre_only_operands(next, &mut pending) {
            return false;
        }
    }
    true
}

/// Whether `node` itself may stand in a [`pre_only`] expression, pushing the
/// operands that must be too.
fn pre_only_operands<'a, N: NodeSource<'a>>(node: N, pending: &mut Vec<N>) -> bool {
    match node.kind() {
        NodeKind::Pre(_) | NodeKind::Literal(_) => true,
        NodeKind::Local(slot) => *slot != 0,
        NodeKind::Coerce(..)
        | NodeKind::Negate(_)
        | NodeKind::Not(_)
        | NodeKind::Arithmetic(..)
        | NodeKind::IntegerDivision { .. }
        | NodeKind::Divide { .. }
        | NodeKind::Rational { .. }
        | NodeKind::RationalNegate(..)
        | NodeKind::Decimal { .. }
        | NodeKind::DecimalNegate(..)
        | NodeKind::Order(..)
        | NodeKind::Equality(..)
        | NodeKind::Connective(..)
        | NodeKind::If { .. }
        | NodeKind::Let { .. } => {
            pending.extend(node.children());
            true
        }
        _ => false,
    }
}

/// Whether `node` reads the local `slot` anywhere.
fn reads_slot<'a, N: NodeSource<'a>>(node: N, slot: usize) -> bool {
    let mut pending = vec![node];
    while let Some(next) = pending.pop() {
        if matches!(next.kind(), NodeKind::Local(read) if *read == slot) {
            return true;
        }
        pending.extend(next.children());
    }
    false
}

/// FR-356 Behavior 11 (TC-902), E16: the recursive body [`always_defined`]
/// replaced (#4539), kept verbatim (adapted only to compile) as the oracle
/// the loop is compared with while
/// [`chain_oracle::recursive`](super::chain_oracle::recursive) is in force.
#[cfg(feature = "test-support")]
fn always_defined_recursive<'a, N: NodeSource<'a>>(conjunct: N) -> bool {
    match conjunct.kind() {
        NodeKind::Not(operand) => always_defined_recursive(conjunct.at(*operand)),
        NodeKind::Equality(_, _, left, right) | NodeKind::Order(_, _, left, right) => {
            plain_operand(conjunct.at(*left)) && plain_operand(conjunct.at(*right))
        }
        _ => false,
    }
}
