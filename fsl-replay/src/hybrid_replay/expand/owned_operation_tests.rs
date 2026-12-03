// SPDX-License-Identifier: AGPL-3.0-or-later
//! Expanded-expression and recursive-call native owned operations.

use super::{
    ArithmeticOp, CheckedFunctionRef, CompareOp, Exp, LogicOp, RangeRole, RecursiveCall,
    ResultKind, TermLocus, ValueRange,
};
use filament_exact::Rational;
use ix_trace_rs::trace;
use std::fmt;

#[derive(Debug)]
#[allow(
    dead_code,
    reason = "fields are read through the prior derived Debug oracle"
)]
enum Derived {
    Variable(usize),
    Activation(usize),
    Capture(usize),
    Parameter(usize),
    Number(Rational),
    Boolean(bool),
    Negate(Box<Derived>),
    Arithmetic(ArithmeticOp, Box<Derived>, Box<Derived>, TermLocus),
    Compare(CompareOp, Box<Derived>, Box<Derived>),
    Not(Box<Derived>),
    Logic(LogicOp, Box<Derived>, Box<Derived>),
    Conditional(Box<Derived>, Box<Derived>, Box<Derived>, TermLocus),
    Ranged {
        value: Box<Derived>,
        range: ValueRange,
        role: RangeRole,
        locus: TermLocus,
    },
    Recursive(prior::RecursiveCall),
}

mod prior {
    use super::*;
    #[derive(Debug)]
    #[allow(
        dead_code,
        reason = "fields are read through the prior derived Debug oracle"
    )]
    pub(super) struct RecursiveCall {
        pub(super) function: CheckedFunctionRef,
        pub(super) arguments: Vec<Derived>,
        pub(super) measured: Vec<bool>,
        pub(super) result: ResultKind,
        pub(super) locus: TermLocus,
    }
}

fn old_call(call: &RecursiveCall) -> prior::RecursiveCall {
    prior::RecursiveCall {
        function: call.function,
        arguments: call.arguments.iter().map(derived).collect(),
        measured: call.measured.clone(),
        result: call.result.clone(),
        locus: call.locus.clone(),
    }
}

fn derived(node: &Exp) -> Derived {
    let child = |child: &Exp| Box::new(derived(child));
    match node {
        Exp::Variable(index) => Derived::Variable(*index),
        Exp::Activation(index) => Derived::Activation(*index),
        Exp::Capture(index) => Derived::Capture(*index),
        Exp::Parameter(index) => Derived::Parameter(*index),
        Exp::Number(value) => Derived::Number(value.clone()),
        Exp::Boolean(value) => Derived::Boolean(*value),
        Exp::Negate(value) => Derived::Negate(child(value)),
        Exp::Not(value) => Derived::Not(child(value)),
        Exp::Arithmetic(op, left, right, locus) => {
            Derived::Arithmetic(*op, child(left), child(right), locus.clone())
        }
        Exp::Compare(op, left, right) => Derived::Compare(*op, child(left), child(right)),
        Exp::Logic(op, left, right) => Derived::Logic(*op, child(left), child(right)),
        Exp::Conditional(condition, then, otherwise, locus) => Derived::Conditional(
            child(condition),
            child(then),
            child(otherwise),
            locus.clone(),
        ),
        Exp::Ranged {
            value,
            range,
            role,
            locus,
        } => Derived::Ranged {
            value: child(value),
            range: range.clone(),
            role: *role,
            locus: locus.clone(),
        },
        Exp::Recursive(call) => Derived::Recursive(old_call(call)),
    }
}

fn recursive_copy(node: &Exp) -> Exp {
    let child = |child: &Exp| Box::new(recursive_copy(child));
    match node {
        Exp::Variable(index) => Exp::Variable(*index),
        Exp::Activation(index) => Exp::Activation(*index),
        Exp::Capture(index) => Exp::Capture(*index),
        Exp::Parameter(index) => Exp::Parameter(*index),
        Exp::Number(value) => Exp::Number(value.clone()),
        Exp::Boolean(value) => Exp::Boolean(*value),
        Exp::Negate(value) => Exp::Negate(child(value)),
        Exp::Not(value) => Exp::Not(child(value)),
        Exp::Arithmetic(op, left, right, locus) => {
            Exp::Arithmetic(*op, child(left), child(right), locus.clone())
        }
        Exp::Compare(op, left, right) => Exp::Compare(*op, child(left), child(right)),
        Exp::Logic(op, left, right) => Exp::Logic(*op, child(left), child(right)),
        Exp::Conditional(condition, then, otherwise, locus) => Exp::Conditional(
            child(condition),
            child(then),
            child(otherwise),
            locus.clone(),
        ),
        Exp::Ranged {
            value,
            range,
            role,
            locus,
        } => Exp::Ranged {
            value: child(value),
            range: range.clone(),
            role: *role,
            locus: locus.clone(),
        },
        Exp::Recursive(call) => Exp::Recursive(RecursiveCall {
            function: call.function,
            arguments: call.arguments.iter().map(recursive_copy).collect(),
            measured: call.measured.clone(),
            result: call.result.clone(),
            locus: call.locus.clone(),
        }),
    }
}

fn locus() -> TermLocus {
    TermLocus {
        term: vec![17, 255],
        body: vec![(CheckedFunctionRef::new(31), 256)],
    }
}

fn call(arguments: Vec<Exp>) -> RecursiveCall {
    RecursiveCall {
        function: CheckedFunctionRef::new(17),
        arguments,
        measured: vec![false, true],
        result: ResultKind::Number(ValueRange {
            lower: Some(Rational::from_integer((-17_i64).into())),
            upper: None,
        }),
        locus: locus(),
    }
}

fn mixed(depth: usize) -> Exp {
    let mut node = Exp::Variable(17);
    for level in 0..depth {
        let child = Box::new(node);
        let leaf = || Box::new(Exp::Variable(255));
        node = match level % 15 {
            0 => Exp::Negate(child),
            1 => Exp::Not(child),
            2 => Exp::Arithmetic(ArithmeticOp::Add, child, leaf(), locus()),
            3 => Exp::Arithmetic(ArithmeticOp::Div, leaf(), child, locus()),
            4 => Exp::Compare(CompareOp::Le, child, leaf()),
            5 => Exp::Compare(CompareOp::Ne, leaf(), child),
            6 => Exp::Logic(LogicOp::And, child, leaf()),
            7 => Exp::Logic(LogicOp::Implies, leaf(), child),
            8 => Exp::Conditional(child, leaf(), leaf(), locus()),
            9 => Exp::Conditional(leaf(), child, leaf(), locus()),
            10 => Exp::Conditional(leaf(), leaf(), child, locus()),
            11 => Exp::Ranged {
                value: child,
                range: ValueRange {
                    lower: None,
                    upper: Some(Rational::from_integer(31_i64.into())),
                },
                role: RangeRole::Result {
                    function: CheckedFunctionRef::new(255),
                },
                locus: locus(),
            },
            12 => Exp::Recursive(call(vec![*child, *leaf(), *leaf()])),
            13 => Exp::Recursive(call(vec![*leaf(), *leaf(), *child])),
            _ => Exp::Recursive(call(vec![*leaf(), *child, *leaf()])),
        };
    }
    node
}

fn target(node: &mut Exp, depth: usize) -> &mut usize {
    let mut at = node;
    for level in (0..depth).rev() {
        at = match at {
            Exp::Negate(child) | Exp::Not(child) | Exp::Ranged { value: child, .. } => child,
            Exp::Arithmetic(_, left, right, _)
            | Exp::Compare(_, left, right)
            | Exp::Logic(_, left, right) => {
                if level % 15 % 2 == 0 {
                    left
                } else {
                    right
                }
            }
            Exp::Conditional(condition, then, otherwise, _) => match level % 15 {
                8 => condition,
                9 => then,
                _ => otherwise,
            },
            Exp::Recursive(call) => {
                &mut call.arguments[match level % 15 {
                    12 => 0,
                    13 => 2,
                    _ => 1,
                }]
            }
            _ => panic!("fixture ended before its declared depth"),
        };
    }
    let Exp::Variable(index) = at else {
        panic!("fixture terminates in a variable")
    };
    index
}

struct RefusedSink;
impl fmt::Write for RefusedSink {
    fn write_str(&mut self, _: &str) -> fmt::Result {
        Err(fmt::Error)
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn expanded_owned_operations_match_the_prior_shallow_forms() {
    let mut samples: Vec<_> = (0..25).map(mixed).collect();
    samples.extend([
        Exp::Activation(17),
        Exp::Capture(255),
        Exp::Parameter(31),
        Exp::Number(Rational::from_integer((-17_i64).into())),
        Exp::Boolean(false),
        Exp::Recursive(call(vec![])),
        Exp::Recursive(RecursiveCall {
            measured: vec![],
            result: ResultKind::Boolean,
            locus: TermLocus::default(),
            ..call(vec![])
        }),
        Exp::Ranged {
            value: Box::new(Exp::Boolean(true)),
            range: ValueRange {
                lower: None,
                upper: None,
            },
            role: RangeRole::Parameter {
                function: CheckedFunctionRef::new(17),
                parameter: 31,
            },
            locus: TermLocus::default(),
        },
    ]);
    for node in samples {
        let expected = derived(&node);
        assert_eq!(
            format!("{:?}", derived(&node.clone())),
            format!("{:?}", derived(&recursive_copy(&node)))
        );
        assert_eq!(format!("{node:?}"), format!("{expected:?}"));
        assert_eq!(format!("{node:#?}"), format!("{expected:#?}"));
        assert_eq!(format!("{node:x?}"), format!("{expected:x?}"));
        assert_eq!(format!("{node:X?}"), format!("{expected:X?}"));
        assert_eq!(format!("{node:#x?}"), format!("{expected:#x?}"));
        assert_eq!(format!("{node:#X?}"), format!("{expected:#X?}"));
        assert!(fmt::write(&mut RefusedSink, format_args!("{node:#x?}")).is_err());
        if let Exp::Recursive(call) = &node {
            let expected = old_call(call);
            assert_eq!(
                format!("{:?}", old_call(&call.clone())),
                format!("{expected:?}")
            );
            assert_eq!(format!("{call:?}"), format!("{expected:?}"));
            assert_eq!(format!("{call:#?}"), format!("{expected:#?}"));
            assert_eq!(format!("{call:x?}"), format!("{expected:x?}"));
            assert_eq!(format!("{call:X?}"), format!("{expected:X?}"));
            assert_eq!(format!("{call:#x?}"), format!("{expected:#x?}"));
            assert_eq!(format!("{call:#X?}"), format!("{expected:#X?}"));
            assert!(fmt::write(&mut RefusedSink, format_args!("{call:#X?}")).is_err());
        }
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn expanded_and_recursive_call_deep_clone_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            let mut original = mixed(DEPTH);
            let mut copy = original.clone();
            assert_eq!(*target(&mut original, DEPTH), 17);
            assert_eq!(*target(&mut copy, DEPTH), 17);
            *target(&mut copy, DEPTH) = 18;
            assert_eq!(*target(&mut original, DEPTH), 17);
            let mut original_call = call(vec![copy]);
            let mut copy_call = original_call.clone();
            assert_eq!(*target(&mut copy_call.arguments[0], DEPTH), 18);
            *target(&mut copy_call.arguments[0], DEPTH) = 19;
            assert_eq!(*target(&mut original_call.arguments[0], DEPTH), 18);
        })
        .expect("thread starts")
        .join()
        .expect("actual expression/call Clone and normal Drop fit the small stack");
}

#[test]
#[trace("FR-356-AC-14")]
fn expanded_and_recursive_call_deep_debug_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            let node = mixed(DEPTH);
            let text = format!("{node:?}");
            assert_eq!(text.matches("Variable(17)").count(), 1);
            let calls = (0..DEPTH).filter(|level| level % 15 >= 12).count();
            assert_eq!(text.matches("Recursive(RecursiveCall {").count(), calls);
            let root = call(vec![node]);
            let printed = format!("{root:?}");
            assert!(printed
                .starts_with("RecursiveCall { function: CheckedFunctionRef(17), arguments: ["));
            assert_eq!(printed.matches("Variable(17)").count(), 1);
            assert_eq!(printed.matches("Recursive(RecursiveCall {").count(), calls);
        })
        .expect("thread starts")
        .join()
        .expect("actual expression/call Debug and normal Drop fit the small stack");
}
