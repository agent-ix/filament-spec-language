// SPDX-License-Identifier: AGPL-3.0-or-later
//! The expansion of a `HybridTerm` into the expression both replays
//! evaluate: every `Call` of a function that is not recursive is replaced by
//! its checked body over the argument expressions (FR-450 "Exact replay":
//! "after expanding every `Call` whose function is not recursive"), each
//! argument wrapped by its parameter's value range and the body by the
//! result type's (FSpec FR-193 "Continuous values and expressions": an
//! argument or result outside its range has no value). A call of a
//! recursive function stays a call, which static replay evaluates over
//! intervals and exact replay refuses as `NotExact`.

use filament_checked::node::{Arithmetic, Connective, NodeKind};
use std::collections::BTreeMap;
use std::{fmt, marker::PhantomData};

use filament_checked::model::function::CheckedFunctions;
use filament_checked::CheckedNode;
use filament_exact::{ArithmeticOperator, Integer, OrderingOperator, Rational, Value, ValueType};
use filament_semantic_value::declaration::EqualityOperator;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{ArithmeticOp, CheckedFunctionRef, CompareOp, HybridTerm, LogicOp};
use ix_trace_rs::implements;

use super::{HybridReplayMeter, HybridReplayRefusal};

/// Where, inside one expression of the model or claim, an evaluation is:
/// the path of child positions from the expression's root `HybridTerm`
/// (`Negate`, `Not`: 0; `Arithmetic`, `Compare`, `Logic`: 0 and 1;
/// `Conditional`: 0 to 2; `Call`: the argument's position), and, inside a
/// called function's checked body, each called function and the node's
/// index in its body, outermost first.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct TermLocus {
    /// The path from the expression's root to the outermost `Call`, or to
    /// the node itself when it is outside every call.
    pub term: Vec<usize>,
    /// Each called function entered and the node's index in its checked
    /// body, outermost first.
    pub body: Vec<(CheckedFunctionRef, usize)>,
}

impl TermLocus {
    fn child(&self, position: usize) -> Self {
        let mut child = self.clone();
        if child.body.is_empty() {
            child.term.push(position);
        }
        child
    }

    fn in_body(&self, function: CheckedFunctionRef, node: usize) -> Self {
        let mut inner = self.clone();
        inner.body.push((function, node));
        inner
    }

    fn at_node(&self, node: usize) -> Self {
        let mut at = self.clone();
        if let Some(last) = at.body.last_mut() {
            last.1 = node;
        }
        at
    }
}

/// The value range of a numeric type, either end absent when unbounded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ValueRange {
    pub(crate) lower: Option<Rational>,
    pub(crate) upper: Option<Rational>,
}

impl ValueRange {
    fn unbounded() -> Self {
        Self {
            lower: None,
            upper: None,
        }
    }

    fn is_unbounded(&self) -> bool {
        self.lower.is_none() && self.upper.is_none()
    }
}

/// Whose range a [`Exp::Ranged`] checks.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum RangeRole {
    /// A call's argument against its parameter's type.
    Parameter {
        function: CheckedFunctionRef,
        parameter: usize,
    },
    /// A call's result against its result type.
    Result { function: CheckedFunctionRef },
}

/// What a value of a type ranges over: a Boolean, or a number in a range.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ResultKind {
    Boolean,
    Number(ValueRange),
}

/// A call of a recursive function, kept unexpanded.
pub(crate) struct RecursiveCall {
    pub(crate) function: CheckedFunctionRef,
    pub(crate) arguments: Vec<Exp>,
    /// Whether each parameter is `Integer` or `Int`: the parameters a
    /// `decreases` measure (FR-146) can name, since a hybrid term passes no
    /// collection or composite value.
    pub(crate) measured: Vec<bool>,
    pub(crate) result: ResultKind,
    pub(crate) locus: TermLocus,
}

/// An expanded expression.
pub(crate) enum Exp {
    Variable(usize),
    Activation(usize),
    Capture(usize),
    /// A parameter of a recursive function's body, bound by its evaluator.
    Parameter(usize),
    Number(Rational),
    Boolean(bool),
    Negate(Box<Exp>),
    Arithmetic(ArithmeticOp, Box<Exp>, Box<Exp>, TermLocus),
    Compare(CompareOp, Box<Exp>, Box<Exp>),
    Not(Box<Exp>),
    Logic(LogicOp, Box<Exp>, Box<Exp>),
    Conditional(Box<Exp>, Box<Exp>, Box<Exp>, TermLocus),
    Ranged {
        value: Box<Exp>,
        range: ValueRange,
        role: RangeRole,
        locus: TermLocus,
    },
    Recursive(RecursiveCall),
}

impl Exp {
    #[implements("FR-356-AC-14")]
    fn operands(&self) -> Vec<&Self> {
        match self {
            Self::Variable(_)
            | Self::Activation(_)
            | Self::Capture(_)
            | Self::Parameter(_)
            | Self::Number(_)
            | Self::Boolean(_) => Vec::new(),
            Self::Negate(operand) | Self::Not(operand) | Self::Ranged { value: operand, .. } => {
                vec![operand]
            }
            Self::Arithmetic(_, left, right, _)
            | Self::Compare(_, left, right)
            | Self::Logic(_, left, right) => vec![left, right],
            Self::Conditional(condition, then, otherwise, _) => vec![condition, then, otherwise],
            Self::Recursive(call) => call.arguments.iter().collect(),
        }
    }
}

struct CopyExp<'a>(PhantomData<&'a Exp>);

impl<'a> Fold for CopyExp<'a> {
    type Node = &'a Exp;
    type Frame = &'a Exp;
    type Out = Exp;
    type Err = std::convert::Infallible;

    #[implements("FR-356-AC-14")]
    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, Self::Err> {
        kids.extend(node.operands());
        Ok(Entered::Open(node))
    }

    #[implements("FR-356-AC-14")]
    fn exit(&mut self, node: Self::Frame, kids: &mut [Self::Out]) -> Result<Self::Out, Self::Err> {
        let mut kids = kids
            .iter_mut()
            .map(|kid| std::mem::replace(kid, Exp::Boolean(false)));
        let mut next = || Box::new(kids.next().expect("each expression operand was copied"));
        Ok(match node {
            Exp::Variable(index) => Exp::Variable(*index),
            Exp::Activation(index) => Exp::Activation(*index),
            Exp::Capture(index) => Exp::Capture(*index),
            Exp::Parameter(index) => Exp::Parameter(*index),
            Exp::Number(value) => Exp::Number(value.clone()),
            Exp::Boolean(value) => Exp::Boolean(*value),
            Exp::Negate(_) => Exp::Negate(next()),
            Exp::Not(_) => Exp::Not(next()),
            Exp::Arithmetic(op, .., locus) => Exp::Arithmetic(*op, next(), next(), locus.clone()),
            Exp::Compare(op, ..) => Exp::Compare(*op, next(), next()),
            Exp::Logic(op, ..) => Exp::Logic(*op, next(), next()),
            Exp::Conditional(_, _, _, locus) => {
                Exp::Conditional(next(), next(), next(), locus.clone())
            }
            Exp::Ranged {
                range, role, locus, ..
            } => Exp::Ranged {
                value: next(),
                range: range.clone(),
                role: *role,
                locus: locus.clone(),
            },
            Exp::Recursive(call) => Exp::Recursive(RecursiveCall {
                function: call.function,
                arguments: kids.collect(),
                measured: call.measured.clone(),
                result: call.result.clone(),
                locus: call.locus.clone(),
            }),
        })
    }
}

impl Clone for Exp {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        let Ok(copy) = fold(&mut CopyExp(PhantomData), self);
        copy
    }
}

impl Clone for RecursiveCall {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        Self {
            function: self.function,
            arguments: self.arguments.clone(),
            measured: self.measured.clone(),
            result: self.result.clone(),
            locus: self.locus.clone(),
        }
    }
}

enum Shown<'a> {
    Exp(&'a Exp),
    Call(&'a RecursiveCall),
}

#[implements("FR-356-AC-14")]
fn describe(node: Shown<'_>) -> DebugNode<'_, Shown<'_>> {
    match node {
        Shown::Call(call) => DebugNode::record(
            "RecursiveCall",
            [
                ("function", DebugField::Value(&call.function)),
                (
                    "arguments",
                    DebugField::Nodes(call.arguments.iter().map(Shown::Exp).collect()),
                ),
                ("measured", DebugField::Value(&call.measured)),
                ("result", DebugField::Value(&call.result)),
                ("locus", DebugField::Value(&call.locus)),
            ],
        ),
        Shown::Exp(node) => {
            let child = |child| DebugField::Node(Shown::Exp(child));
            match node {
                Exp::Variable(index) => DebugNode::tuple("Variable", [DebugField::Value(index)]),
                Exp::Activation(index) => {
                    DebugNode::tuple("Activation", [DebugField::Value(index)])
                }
                Exp::Capture(index) => DebugNode::tuple("Capture", [DebugField::Value(index)]),
                Exp::Parameter(index) => DebugNode::tuple("Parameter", [DebugField::Value(index)]),
                Exp::Number(value) => DebugNode::tuple("Number", [DebugField::Value(value)]),
                Exp::Boolean(value) => DebugNode::tuple("Boolean", [DebugField::Value(value)]),
                Exp::Negate(operand) => DebugNode::tuple("Negate", [child(operand)]),
                Exp::Not(operand) => DebugNode::tuple("Not", [child(operand)]),
                Exp::Arithmetic(op, left, right, locus) => DebugNode::tuple(
                    "Arithmetic",
                    [
                        DebugField::Value(op),
                        child(left),
                        child(right),
                        DebugField::Value(locus),
                    ],
                ),
                Exp::Compare(op, left, right) => DebugNode::tuple(
                    "Compare",
                    [DebugField::Value(op), child(left), child(right)],
                ),
                Exp::Logic(op, left, right) => {
                    DebugNode::tuple("Logic", [DebugField::Value(op), child(left), child(right)])
                }
                Exp::Conditional(condition, then, otherwise, locus) => DebugNode::tuple(
                    "Conditional",
                    [
                        child(condition),
                        child(then),
                        child(otherwise),
                        DebugField::Value(locus),
                    ],
                ),
                Exp::Ranged {
                    value,
                    range,
                    role,
                    locus,
                } => DebugNode::record(
                    "Ranged",
                    [
                        ("value", child(value)),
                        ("range", DebugField::Value(range)),
                        ("role", DebugField::Value(role)),
                        ("locus", DebugField::Value(locus)),
                    ],
                ),
                Exp::Recursive(call) => {
                    DebugNode::tuple("Recursive", [DebugField::Node(Shown::Call(call))])
                }
            }
        }
    }
}

impl fmt::Debug for Exp {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, Shown::Exp(self), describe)
    }
}

impl fmt::Debug for RecursiveCall {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, Shown::Call(self), describe)
    }
}

#[cfg(test)]
mod owned_operation_tests;

impl Drop for Exp {
    fn drop(&mut self) {
        filament_walk::drop_children(self, Self::take_children);
    }
}

impl Exp {
    /// Move the expressions nested directly under `self` onto `out`, leaving
    /// a leaf in their place (the iterative drop of FR-356-AC-8).
    fn take_children(&mut self, out: &mut Vec<Self>) {
        let mut take =
            |child: &mut Box<Self>| out.push(std::mem::replace(&mut **child, Self::Boolean(false)));
        match self {
            Self::Negate(a) | Self::Not(a) | Self::Ranged { value: a, .. } => take(a),
            Self::Arithmetic(_, a, b, _) | Self::Compare(_, a, b) | Self::Logic(_, a, b) => {
                take(a);
                take(b);
            }
            Self::Conditional(a, b, c, _) => {
                take(a);
                take(b);
                take(c);
            }
            Self::Recursive(call) => out.append(&mut call.arguments),
            Self::Variable(_)
            | Self::Activation(_)
            | Self::Capture(_)
            | Self::Parameter(_)
            | Self::Number(_)
            | Self::Boolean(_) => {}
        }
    }

    /// Whether a recursive call occurs anywhere in `self`.
    pub(crate) fn calls_recursive(&self) -> bool {
        self.any_node(|node| matches!(node, Self::Recursive(_)))
    }

    /// Whether `self` reads a capture or an activation variable.
    pub(crate) fn reads_activation(&self) -> bool {
        self.any_node(|node| matches!(node, Self::Activation(_) | Self::Capture(_)))
    }

    pub(crate) fn any_node(&self, predicate: impl Fn(&Self) -> bool) -> bool {
        let mut pending = vec![self];
        while let Some(node) = pending.pop() {
            if predicate(node) {
                return true;
            }
            match node {
                Self::Negate(a) | Self::Not(a) | Self::Ranged { value: a, .. } => pending.push(a),
                Self::Arithmetic(_, a, b, _) | Self::Compare(_, a, b) | Self::Logic(_, a, b) => {
                    pending.extend([a.as_ref(), b.as_ref()])
                }
                Self::Conditional(a, b, c, _) => {
                    pending.extend([a.as_ref(), b.as_ref(), c.as_ref()]);
                }
                Self::Recursive(call) => pending.extend(call.arguments.iter()),
                Self::Variable(_)
                | Self::Activation(_)
                | Self::Capture(_)
                | Self::Parameter(_)
                | Self::Number(_)
                | Self::Boolean(_) => {}
            }
        }
        false
    }

    /// Whether `self` reads the variable `variable`.
    pub(crate) fn reads_variable(&self, variable: usize) -> bool {
        self.any_node(|node| matches!(node, Self::Variable(i) if *i == variable))
    }

    /// `self` with each variable read replaced by `replace`'s expression,
    /// where it gives one.
    pub(crate) fn map_variables(&self, replace: &impl Fn(usize) -> Option<Self>) -> Self {
        let map = |e: &Self| Box::new(e.map_variables(replace));
        match self {
            Self::Variable(i) => replace(*i).unwrap_or_else(|| self.clone()),
            Self::Activation(_)
            | Self::Capture(_)
            | Self::Parameter(_)
            | Self::Number(_)
            | Self::Boolean(_) => self.clone(),
            Self::Negate(a) => Self::Negate(map(a)),
            Self::Not(a) => Self::Not(map(a)),
            Self::Arithmetic(op, a, b, locus) => {
                Self::Arithmetic(*op, map(a), map(b), locus.clone())
            }
            Self::Compare(op, a, b) => Self::Compare(*op, map(a), map(b)),
            Self::Logic(op, a, b) => Self::Logic(*op, map(a), map(b)),
            Self::Conditional(a, b, c, locus) => {
                Self::Conditional(map(a), map(b), map(c), locus.clone())
            }
            Self::Ranged {
                value,
                range,
                role,
                locus,
            } => Self::Ranged {
                value: map(value),
                range: range.clone(),
                role: *role,
                locus: locus.clone(),
            },
            Self::Recursive(call) => Self::Recursive(RecursiveCall {
                arguments: call
                    .arguments
                    .iter()
                    .map(|argument| argument.map_variables(replace))
                    .collect(),
                ..call.clone()
            }),
        }
    }

    /// `self` with each variable, activation variable and capture read
    /// replaced by `replace`'s expression, where it gives one.
    #[implements("FR-356-AC-5")]
    pub(crate) fn map_reads(&self, replace: &impl Fn(&Self) -> Option<Self>) -> Self {
        use fsl_foundation::walk::{fold, Entered, Fold, Kids};
        use std::convert::Infallible;

        struct MapReads<'e, F>(F, std::marker::PhantomData<&'e Exp>);

        impl<'e, F: Fn(&Exp) -> Option<Exp>> Fold for MapReads<'e, F> {
            type Node = &'e Exp;
            type Frame = &'e Exp;
            type Out = Exp;
            type Err = Infallible;

            fn enter(
                &mut self,
                node: Self::Node,
                kids: &mut Kids<'_, '_, Self::Node>,
            ) -> Result<Entered<Self::Frame, Exp>, Infallible> {
                match node {
                    Exp::Negate(a) | Exp::Not(a) | Exp::Ranged { value: a, .. } => kids.push(a),
                    Exp::Arithmetic(_, a, b, _) | Exp::Compare(_, a, b) | Exp::Logic(_, a, b) => {
                        kids.extend([a.as_ref(), b.as_ref()]);
                    }
                    Exp::Conditional(a, b, c, _) => {
                        kids.extend([a.as_ref(), b.as_ref(), c.as_ref()]);
                    }
                    Exp::Recursive(call) => kids.extend(call.arguments.iter()),
                    Exp::Variable(_) | Exp::Activation(_) | Exp::Capture(_) => {
                        return Ok(Entered::Done(
                            (self.0)(node).unwrap_or_else(|| node.clone()),
                        ));
                    }
                    Exp::Parameter(_) | Exp::Number(_) | Exp::Boolean(_) => {
                        return Ok(Entered::Done(node.clone()));
                    }
                }
                Ok(Entered::Open(node))
            }

            fn exit(&mut self, node: Self::Frame, kids: &mut [Exp]) -> Result<Exp, Infallible> {
                let mut children = kids.iter_mut();
                let mut next = || {
                    Box::new(std::mem::replace(
                        children.next().expect("each named child has a result"),
                        Exp::Boolean(false),
                    ))
                };
                Ok(match node {
                    Exp::Negate(_) => Exp::Negate(next()),
                    Exp::Not(_) => Exp::Not(next()),
                    Exp::Arithmetic(op, _, _, locus) => {
                        Exp::Arithmetic(*op, next(), next(), locus.clone())
                    }
                    Exp::Compare(op, _, _) => Exp::Compare(*op, next(), next()),
                    Exp::Logic(op, _, _) => Exp::Logic(*op, next(), next()),
                    Exp::Conditional(_, _, _, locus) => {
                        Exp::Conditional(next(), next(), next(), locus.clone())
                    }
                    Exp::Ranged {
                        range, role, locus, ..
                    } => Exp::Ranged {
                        value: next(),
                        range: range.clone(),
                        role: *role,
                        locus: locus.clone(),
                    },
                    Exp::Recursive(call) => Exp::Recursive(RecursiveCall {
                        function: call.function,
                        arguments: kids
                            .iter_mut()
                            .map(|child| std::mem::replace(child, Exp::Boolean(false)))
                            .collect(),
                        measured: call.measured.clone(),
                        result: call.result.clone(),
                        locus: call.locus.clone(),
                    }),
                    Exp::Variable(_)
                    | Exp::Activation(_)
                    | Exp::Capture(_)
                    | Exp::Parameter(_)
                    | Exp::Number(_)
                    | Exp::Boolean(_) => unreachable!("leaves finish on entry"),
                })
            }
        }

        match fold(&mut MapReads(replace, std::marker::PhantomData), self) {
            Ok(mapped) => mapped,
            Err(never) => match never {},
        }
    }

    /// `self` with every activation variable read as the current variable.
    pub(crate) fn activation_as_current(&self) -> Self {
        let map = |e: &Self| Box::new(e.activation_as_current());
        match self {
            Self::Activation(i) => Self::Variable(*i),
            Self::Variable(_)
            | Self::Capture(_)
            | Self::Parameter(_)
            | Self::Number(_)
            | Self::Boolean(_) => self.clone(),
            Self::Negate(a) => Self::Negate(map(a)),
            Self::Not(a) => Self::Not(map(a)),
            Self::Ranged {
                value,
                range,
                role,
                locus,
            } => Self::Ranged {
                value: map(value),
                range: range.clone(),
                role: *role,
                locus: locus.clone(),
            },
            Self::Arithmetic(op, a, b, locus) => {
                Self::Arithmetic(*op, map(a), map(b), locus.clone())
            }
            Self::Compare(op, a, b) => Self::Compare(*op, map(a), map(b)),
            Self::Logic(op, a, b) => Self::Logic(*op, map(a), map(b)),
            Self::Conditional(a, b, c, locus) => {
                Self::Conditional(map(a), map(b), map(c), locus.clone())
            }
            Self::Recursive(call) => Self::Recursive(RecursiveCall {
                arguments: call
                    .arguments
                    .iter()
                    .map(Self::activation_as_current)
                    .collect(),
                ..call.clone()
            }),
        }
    }
}

#[cfg(test)]
mod map_reads_tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::cell::RefCell;

    // The former recursive mapping body is an oracle only for shallow trees.
    fn recursive_map(exp: &Exp, replace: &impl Fn(&Exp) -> Option<Exp>) -> Exp {
        let map = |child: &Exp| Box::new(recursive_map(child, replace));
        match exp {
            Exp::Variable(_) | Exp::Activation(_) | Exp::Capture(_) => {
                replace(exp).unwrap_or_else(|| exp.clone())
            }
            Exp::Parameter(_) | Exp::Number(_) | Exp::Boolean(_) => exp.clone(),
            Exp::Negate(a) => Exp::Negate(map(a)),
            Exp::Not(a) => Exp::Not(map(a)),
            Exp::Arithmetic(op, a, b, locus) => Exp::Arithmetic(*op, map(a), map(b), locus.clone()),
            Exp::Compare(op, a, b) => Exp::Compare(*op, map(a), map(b)),
            Exp::Logic(op, a, b) => Exp::Logic(*op, map(a), map(b)),
            Exp::Conditional(a, b, c, locus) => {
                Exp::Conditional(map(a), map(b), map(c), locus.clone())
            }
            Exp::Ranged {
                value,
                range,
                role,
                locus,
            } => Exp::Ranged {
                value: map(value),
                range: range.clone(),
                role: *role,
                locus: locus.clone(),
            },
            Exp::Recursive(call) => Exp::Recursive(RecursiveCall {
                arguments: call
                    .arguments
                    .iter()
                    .map(|arg| recursive_map(arg, replace))
                    .collect(),
                ..call.clone()
            }),
        }
    }

    fn call(arguments: Vec<Exp>) -> Exp {
        Exp::Recursive(RecursiveCall {
            function: CheckedFunctionRef::new(7),
            arguments,
            measured: vec![true, false],
            result: ResultKind::Number(ValueRange {
                lower: Some(Rational::from_integer(3_i64.into())),
                upper: None,
            }),
            locus: TermLocus {
                term: vec![2, 1],
                body: vec![(CheckedFunctionRef::new(4), 9)],
            },
        })
    }

    #[test]
    #[trace("FR-356-AC-5")]
    fn map_reads_preserves_recursive_results_callback_order_and_replacement_leaves() {
        let locus = TermLocus {
            term: vec![1, 0],
            body: vec![],
        };
        let condition = Exp::Logic(
            LogicOp::Implies,
            Box::new(Exp::Not(Box::new(Exp::Activation(1)))),
            Box::new(Exp::Boolean(false)),
        );
        let then_value = Exp::Arithmetic(
            ArithmeticOp::Sub,
            Box::new(Exp::Negate(Box::new(Exp::Variable(2)))),
            Box::new(Exp::Number(Rational::from_integer(5_i64.into()))),
            locus.clone(),
        );
        let else_value = Exp::Compare(
            CompareOp::Lt,
            Box::new(Exp::Capture(3)),
            Box::new(Exp::Parameter(4)),
        );
        let input = call(vec![
            Exp::Conditional(
                Box::new(condition),
                Box::new(then_value),
                Box::new(else_value),
                locus.clone(),
            ),
            Exp::Ranged {
                value: Box::new(Exp::Variable(5)),
                range: ValueRange {
                    lower: None,
                    upper: Some(Rational::from_integer(8_i64.into())),
                },
                role: RangeRole::Parameter {
                    function: CheckedFunctionRef::new(7),
                    parameter: 1,
                },
                locus,
            },
            call(vec![]),
        ]);
        let map = |seen: &RefCell<Vec<String>>, read: &Exp| {
            seen.borrow_mut().push(format!("{read:?}"));
            match read {
                Exp::Activation(_) => Some(Exp::Variable(91)),
                Exp::Variable(2) => Some(Exp::Not(Box::new(Exp::Capture(92)))),
                Exp::Capture(_) => Some(Exp::Boolean(true)),
                _ => None,
            }
        };
        let oracle_reads = RefCell::new(Vec::new());
        let expected = recursive_map(&input, &|read| map(&oracle_reads, read));
        let actual_reads = RefCell::new(Vec::new());
        let actual = input.map_reads(&|read| map(&actual_reads, read));
        assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
        assert_eq!(*actual_reads.borrow(), *oracle_reads.borrow());
        assert_eq!(
            *actual_reads.borrow(),
            ["Activation(1)", "Variable(2)", "Capture(3)", "Variable(5)"]
        );
    }

    #[test]
    #[trace("FR-356-AC-5")]
    fn map_reads_rebuilds_deep_recursive_arguments_on_small_stack() {
        use super::super::deep::{on_small_stack, DEPTH};

        on_small_stack(|| {
            let mut argument = Exp::Activation(17);
            for _ in 0..DEPTH {
                argument = Exp::Not(Box::new(argument));
            }
            let input = call(vec![argument]);
            let visits = RefCell::new(Vec::new());
            let mapped = input.map_reads(&|read| {
                if let Exp::Activation(i) = read {
                    visits.borrow_mut().push(*i);
                    Some(Exp::Variable(*i + 1))
                } else {
                    None
                }
            });
            let Exp::Recursive(mapped_call) = &mapped else {
                panic!("the recursive call is retained")
            };
            assert_eq!(mapped_call.function, CheckedFunctionRef::new(7));
            let mut leaf = &mapped_call.arguments[0];
            let mut depth = 0;
            while let Exp::Not(child) = leaf {
                depth += 1;
                leaf = child;
            }
            assert_eq!(depth, DEPTH);
            assert!(matches!(leaf, Exp::Variable(18)));
            assert_eq!(*visits.borrow(), [17]);
        });
    }
}

/// Why a term cannot be expanded from the checked package.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ExpansionGap {
    /// The package holds no callable function at this index.
    #[error("the package holds no callable function {0:?}")]
    UnreachableFunction(CheckedFunctionRef),
    /// A called function's checked body holds a node outside the hybrid
    /// expression forms.
    #[error(
        "function {function:?} holds a form outside the hybrid expression forms at node {node}"
    )]
    UnsupportedBodyForm {
        /// The function.
        function: CheckedFunctionRef,
        /// The node's index in its checked body.
        node: usize,
    },
}

struct Frame {
    slots: Vec<Option<Exp>>,
}

enum Build {
    Negate,
    Not,
    Arithmetic(ArithmeticOp, TermLocus),
    Compare(CompareOp),
    Logic(LogicOp),
    Conditional(TermLocus),
}

/// The explicit work stack for expanding source and checked-body terms.
enum Task<'t, 'g> {
    Term {
        term: &'t HybridTerm,
        locus: TermLocus,
    },
    Node {
        function: CheckedFunctionRef,
        node: CheckedNode<'g>,
        frame: usize,
        locus: TermLocus,
    },
    Build(Build),
    Call {
        function: CheckedFunctionRef,
        count: usize,
        locus: TermLocus,
    },
    WrapRange {
        range: ValueRange,
        function: CheckedFunctionRef,
        locus: TermLocus,
    },
    BindLet {
        function: CheckedFunctionRef,
        body: CheckedNode<'g>,
        frame: usize,
        slot: usize,
        locus: TermLocus,
    },
    RestoreLet {
        frame: usize,
        slot: usize,
        saved: Box<Option<Exp>>,
    },
    FinishBody,
}

/// Expands terms against one checked package, remembering which functions
/// are recursive.
pub(crate) struct Expander<'g> {
    functions: &'g CheckedFunctions,
    recursive: BTreeMap<usize, bool>,
}

impl<'g> Expander<'g> {
    pub(crate) fn new(graph: &'g SourceCheckedGraph) -> Self {
        Self {
            functions: graph.checked().functions(),
            recursive: BTreeMap::new(),
        }
    }

    fn charge(meter: &mut HybridReplayMeter) -> Result<(), HybridReplayRefusal> {
        meter.charge()
    }

    fn expand<'t>(
        &mut self,
        initial: Task<'t, 'g>,
        meter: &mut HybridReplayMeter,
        mut frames: Vec<Frame>,
    ) -> Result<Exp, HybridReplayRefusal> {
        let mut pending = vec![initial];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            match task {
                Task::Term { term, locus } => {
                    Self::charge(meter)?;
                    match term {
                        HybridTerm::Variable(index) => values.push(Exp::Variable(index.get())),
                        HybridTerm::ActivationVariable(index) => {
                            values.push(Exp::Activation(index.get()));
                        }
                        HybridTerm::Capture(index) => values.push(Exp::Capture(index.get())),
                        HybridTerm::Constant(value) => values.push(Exp::Number(value.clone())),
                        HybridTerm::Boolean(value) => values.push(Exp::Boolean(*value)),
                        HybridTerm::Negate(child) | HybridTerm::Not(child) => {
                            pending.push(Task::Build(if matches!(term, HybridTerm::Negate(_)) {
                                Build::Negate
                            } else {
                                Build::Not
                            }));
                            pending.push(Task::Term {
                                term: child,
                                locus: locus.child(0),
                            });
                        }
                        HybridTerm::Arithmetic(op, left, right) => {
                            pending.push(Task::Build(Build::Arithmetic(*op, locus.clone())));
                            for (position, child) in
                                [(0, left.as_ref()), (1, right.as_ref())].into_iter().rev()
                            {
                                pending.push(Task::Term {
                                    term: child,
                                    locus: locus.child(position),
                                });
                            }
                        }
                        HybridTerm::Compare(op, left, right) => {
                            pending.push(Task::Build(Build::Compare(*op)));
                            for (position, child) in
                                [(0, left.as_ref()), (1, right.as_ref())].into_iter().rev()
                            {
                                pending.push(Task::Term {
                                    term: child,
                                    locus: locus.child(position),
                                });
                            }
                        }
                        HybridTerm::Logic(op, left, right) => {
                            pending.push(Task::Build(Build::Logic(*op)));
                            for (position, child) in
                                [(0, left.as_ref()), (1, right.as_ref())].into_iter().rev()
                            {
                                pending.push(Task::Term {
                                    term: child,
                                    locus: locus.child(position),
                                });
                            }
                        }
                        HybridTerm::Conditional(condition, yes, no) => {
                            pending.push(Task::Build(Build::Conditional(locus.clone())));
                            for (position, child) in
                                [(0, condition.as_ref()), (1, yes.as_ref()), (2, no.as_ref())]
                                    .into_iter()
                                    .rev()
                            {
                                pending.push(Task::Term {
                                    term: child,
                                    locus: locus.child(position),
                                });
                            }
                        }
                        HybridTerm::Call(function, arguments) => {
                            pending.push(Task::Call {
                                function: *function,
                                count: arguments.len(),
                                locus: locus.clone(),
                            });
                            for (position, argument) in arguments.iter().enumerate().rev() {
                                pending.push(Task::Term {
                                    term: argument,
                                    locus: locus.child(position),
                                });
                            }
                        }
                    }
                }
                Task::Node {
                    function,
                    node,
                    frame,
                    locus,
                } => {
                    Self::charge(meter)?;
                    let locus = locus.at_node(node.id().index());
                    let unsupported = ExpansionGap::UnsupportedBodyForm {
                        function,
                        node: node.id().index(),
                    };
                    match node.kind() {
                        NodeKind::Literal(literal) => values.push(match &literal.0 {
                            Value::Boolean(value) => Exp::Boolean(*value),
                            Value::Integer(value) => {
                                Exp::Number(Rational::from_integer(value.clone()))
                            }
                            Value::Rational(value) => Exp::Number(value.clone()),
                            Value::Decimal(value) => Exp::Number(value.normalized().to_rational()),
                            _ => return Err(unsupported.into()),
                        }),
                        NodeKind::Local(slot) => {
                            let value = frames
                                .get(frame)
                                .and_then(|frame| frame.slots.get(*slot))
                                .and_then(Option::as_ref)
                                .ok_or(unsupported)?;
                            values.push(value.clone());
                        }
                        NodeKind::Let {
                            slot, value, body, ..
                        } => {
                            pending.push(Task::BindLet {
                                function,
                                body: node.at(*body),
                                frame,
                                slot: *slot,
                                locus: locus.clone(),
                            });
                            pending.push(Task::Node {
                                function,
                                node: node.at(*value),
                                frame,
                                locus,
                            });
                        }
                        kind => {
                            let build = match kind {
                                NodeKind::If { .. } => Some(Build::Conditional(locus.clone())),
                                NodeKind::Arithmetic(op, _, _) => Some(Build::Arithmetic(
                                    match op {
                                        Arithmetic::Add => ArithmeticOp::Add,
                                        Arithmetic::Subtract => ArithmeticOp::Sub,
                                        Arithmetic::Multiply => ArithmeticOp::Mul,
                                    },
                                    locus.clone(),
                                )),
                                NodeKind::Rational { operator, .. }
                                | NodeKind::Decimal { operator, .. } => Some(Build::Arithmetic(
                                    match operator {
                                        ArithmeticOperator::Add => ArithmeticOp::Add,
                                        ArithmeticOperator::Subtract => ArithmeticOp::Sub,
                                        ArithmeticOperator::Multiply => ArithmeticOp::Mul,
                                        ArithmeticOperator::Divide => ArithmeticOp::Div,
                                    },
                                    locus.clone(),
                                )),
                                NodeKind::Divide { .. } => {
                                    Some(Build::Arithmetic(ArithmeticOp::Div, locus.clone()))
                                }
                                NodeKind::Negate(_)
                                | NodeKind::RationalNegate(_, _)
                                | NodeKind::DecimalNegate(_, _) => Some(Build::Negate),
                                NodeKind::Order(op, _, _, _) => Some(Build::Compare(match op {
                                    OrderingOperator::Less => CompareOp::Lt,
                                    OrderingOperator::LessOrEqual => CompareOp::Le,
                                    OrderingOperator::Greater => CompareOp::Gt,
                                    OrderingOperator::GreaterOrEqual => CompareOp::Ge,
                                })),
                                NodeKind::Equality(op, _, _, _) => Some(Build::Compare(match op {
                                    EqualityOperator::Equal => CompareOp::Eq,
                                    EqualityOperator::NotEqual => CompareOp::Ne,
                                })),
                                NodeKind::Connective(op, _, _, _) => Some(Build::Logic(match op {
                                    Connective::And => LogicOp::And,
                                    Connective::Or => LogicOp::Or,
                                    Connective::Implies => LogicOp::Implies,
                                })),
                                NodeKind::Not(_) => Some(Build::Not),
                                NodeKind::Coerce(_, _)
                                | NodeKind::ConvertScalar(_, _)
                                | NodeKind::ConvertDecimal(_, _) => None,
                                NodeKind::Call {
                                    function: callee,
                                    arguments,
                                } => {
                                    pending.push(Task::Call {
                                        function: CheckedFunctionRef::new(*callee),
                                        count: arguments.len(),
                                        locus: locus.clone(),
                                    });
                                    None
                                }
                                _ => return Err(unsupported.into()),
                            };
                            if let Some(build) = build {
                                pending.push(Task::Build(build));
                            }
                            for child in node.children().into_iter().rev() {
                                pending.push(Task::Node {
                                    function,
                                    node: child,
                                    frame,
                                    locus: locus.clone(),
                                });
                            }
                        }
                    }
                }
                Task::Build(build) => {
                    let value = match build {
                        Build::Negate => Exp::Negate(Box::new(values.pop().expect("operand"))),
                        Build::Not => Exp::Not(Box::new(values.pop().expect("operand"))),
                        Build::Arithmetic(op, locus) => {
                            let right = values.pop().expect("right operand");
                            let left = values.pop().expect("left operand");
                            Exp::Arithmetic(op, Box::new(left), Box::new(right), locus)
                        }
                        Build::Compare(op) => {
                            let right = values.pop().expect("right operand");
                            let left = values.pop().expect("left operand");
                            Exp::Compare(op, Box::new(left), Box::new(right))
                        }
                        Build::Logic(op) => {
                            let right = values.pop().expect("right operand");
                            let left = values.pop().expect("left operand");
                            Exp::Logic(op, Box::new(left), Box::new(right))
                        }
                        Build::Conditional(locus) => {
                            let no = values.pop().expect("otherwise branch");
                            let yes = values.pop().expect("then branch");
                            let condition = values.pop().expect("condition");
                            Exp::Conditional(
                                Box::new(condition),
                                Box::new(yes),
                                Box::new(no),
                                locus,
                            )
                        }
                    };
                    values.push(value);
                }
                Task::Call {
                    function,
                    count,
                    locus,
                } => {
                    let start = values.len().checked_sub(count).expect("call arguments");
                    let arguments = values.split_off(start);
                    let unreachable = ExpansionGap::UnreachableFunction(function);
                    let state = self
                        .functions
                        .function_state(function.get())
                        .ok_or_else(|| unreachable.clone())?;
                    let signature = self
                        .functions
                        .callable(state.name())
                        .filter(|signature| signature.parameters().len() == arguments.len())
                        .ok_or_else(|| unreachable.clone())?;
                    let arguments = arguments
                        .into_iter()
                        .zip(signature.parameters())
                        .enumerate()
                        .map(|(parameter, (argument, (_, ty)))| match result_kind(ty) {
                            Some(ResultKind::Number(range)) if !range.is_unbounded() => {
                                Exp::Ranged {
                                    value: Box::new(argument),
                                    range,
                                    role: RangeRole::Parameter {
                                        function,
                                        parameter,
                                    },
                                    locus: locus.clone(),
                                }
                            }
                            _ => argument,
                        })
                        .collect::<Vec<_>>();
                    let result = result_kind(signature.result()).ok_or(
                        ExpansionGap::UnsupportedBodyForm {
                            function,
                            node: state.body().id().index(),
                        },
                    )?;
                    if self.is_recursive(function.get()) {
                        let measured = signature
                            .parameters()
                            .iter()
                            .map(|(_, ty)| matches!(ty, ValueType::Integer | ValueType::Int(_)))
                            .collect();
                        values.push(Exp::Recursive(RecursiveCall {
                            function,
                            arguments,
                            measured,
                            result,
                            locus,
                        }));
                        continue;
                    }
                    let slots = state.slots().max(arguments.len());
                    let mut frame_slots = vec![None; slots];
                    for (slot, argument) in frame_slots.iter_mut().zip(arguments) {
                        *slot = Some(argument);
                    }
                    let frame = frames.len();
                    frames.push(Frame { slots: frame_slots });
                    if let ResultKind::Number(range) = result {
                        if !range.is_unbounded() {
                            pending.push(Task::WrapRange {
                                range,
                                function,
                                locus: locus.clone(),
                            });
                        }
                    }
                    pending.push(Task::FinishBody);
                    pending.push(Task::Node {
                        function,
                        node: state.body(),
                        frame,
                        locus: locus.in_body(function, state.body().id().index()),
                    });
                }
                Task::WrapRange {
                    range,
                    function,
                    locus,
                } => {
                    let value = values.pop().expect("function body");
                    values.push(Exp::Ranged {
                        value: Box::new(value),
                        range,
                        role: RangeRole::Result { function },
                        locus,
                    });
                }
                Task::BindLet {
                    function,
                    body,
                    frame,
                    slot,
                    locus,
                } => {
                    let bound = values.pop().expect("let value");
                    let entry = frames
                        .get_mut(frame)
                        .and_then(|frame| frame.slots.get_mut(slot))
                        .ok_or(ExpansionGap::UnsupportedBodyForm {
                            function,
                            node: body.id().index(),
                        })?;
                    let saved = entry.replace(bound);
                    pending.push(Task::RestoreLet {
                        frame,
                        slot,
                        saved: Box::new(saved),
                    });
                    pending.push(Task::Node {
                        function,
                        node: body,
                        frame,
                        locus,
                    });
                }
                Task::RestoreLet { frame, slot, saved } => {
                    let entry = frames
                        .get_mut(frame)
                        .and_then(|frame| frame.slots.get_mut(slot))
                        .expect("let slot exists until body finishes");
                    *entry = *saved;
                }
                Task::FinishBody => {
                    frames
                        .pop()
                        .expect("function frame exists until body finishes");
                }
            }
        }
        Ok(values.pop().expect("expansion produced a value"))
    }

    /// The functions `function`'s body calls.
    fn callees(&self, function: usize) -> Vec<usize> {
        let Some(state) = self.functions.function_state(function) else {
            return Vec::new();
        };
        let mut callees = Vec::new();
        let mut pending = vec![state.body()];
        while let Some(node) = pending.pop() {
            if let NodeKind::Call { function, .. } = node.kind() {
                callees.push(*function);
            }
            pending.extend(node.children());
        }
        callees
    }

    /// Whether `function` reaches itself through the calls of the bodies.
    pub(crate) fn is_recursive(&mut self, function: usize) -> bool {
        if let Some(known) = self.recursive.get(&function) {
            return *known;
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut pending = self.callees(function);
        let mut recursive = false;
        while let Some(next) = pending.pop() {
            if next == function {
                recursive = true;
                break;
            }
            if seen.insert(next) {
                pending.extend(self.callees(next));
            }
        }
        self.recursive.insert(function, recursive);
        recursive
    }

    /// Expand a source term using caller-supplied work fuel.
    pub(crate) fn term(
        &mut self,
        term: &HybridTerm,
        meter: &mut HybridReplayMeter,
    ) -> Result<Exp, HybridReplayRefusal> {
        self.expand(
            Task::Term {
                term,
                locus: TermLocus::default(),
            },
            meter,
            Vec::new(),
        )
    }

    /// Expand a checked function body over its arguments.
    pub(crate) fn body(
        &mut self,
        function: CheckedFunctionRef,
        arguments: Vec<Exp>,
        locus: &TermLocus,
        meter: &mut HybridReplayMeter,
    ) -> Result<Exp, HybridReplayRefusal> {
        let state = self
            .functions
            .function_state(function.get())
            .ok_or(ExpansionGap::UnreachableFunction(function))?;
        let mut slots = vec![None; state.slots().max(arguments.len())];
        for (slot, argument) in slots.iter_mut().zip(arguments) {
            *slot = Some(argument);
        }
        self.expand(
            Task::Node {
                function,
                node: state.body(),
                frame: 0,
                locus: locus.in_body(function, state.body().id().index()),
            },
            meter,
            vec![Frame { slots }],
        )
    }
}

/// What a value of `ty` ranges over; `None` for a type that is neither
/// Boolean nor numeric. A numeric type's value range is the interval between
/// its least and greatest members; its precision components do not apply
/// (FSpec FR-193 "Continuous values and expressions").
pub(crate) fn result_kind(ty: &ValueType) -> Option<ResultKind> {
    let ratio = |numerator: &Integer, denominator: &Integer| {
        Rational::new(numerator.clone(), denominator.clone()).ok()
    };
    let range = match ty {
        ValueType::Boolean => return Some(ResultKind::Boolean),
        ValueType::Integer | ValueType::Float(_) => ValueRange::unbounded(),
        ValueType::Int(interval) => ValueRange {
            lower: Some(Rational::from_integer(interval.lower().clone())),
            upper: Some(Rational::from_integer(interval.upper().clone())),
        },
        ValueType::Rational(domain) => {
            let (numerator, denominator) = (domain.numerator(), domain.denominator());
            let lower = if numerator.lower().is_negative() {
                denominator.lower()
            } else {
                denominator.upper()
            };
            let upper = if numerator.upper().is_negative() || numerator.upper().is_zero() {
                denominator.upper()
            } else {
                denominator.lower()
            };
            ValueRange {
                lower: ratio(numerator.lower(), lower),
                upper: ratio(numerator.upper(), upper),
            }
        }
        ValueType::Decimal(decimal) => {
            let scaled = |coefficient: &Integer, scale: u32| {
                Rational::from_integer(coefficient.clone())
                    .divided_by_power_of_ten(u64::from(scale))
            };
            let lower_scale = if decimal.lower().is_negative() {
                decimal.min_scale()
            } else {
                decimal.max_scale()
            };
            let upper_scale = if decimal.upper().is_negative() || decimal.upper().is_zero() {
                decimal.max_scale()
            } else {
                decimal.min_scale()
            };
            ValueRange {
                lower: Some(scaled(decimal.lower(), lower_scale)),
                upper: Some(scaled(decimal.upper(), upper_scale)),
            }
        }
        _ => return None,
    };
    Some(ResultKind::Number(range))
}
