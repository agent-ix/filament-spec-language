// SPDX-License-Identifier: AGPL-3.0-or-later
//! Formula's native Clone/Debug contract against the prior recursive form.

use super::{Formula, LogicOp, Window};
use crate::hybrid_replay::{HybridCheck, HybridReplayBounds};
use ix_trace_rs::trace;
use std::fmt;

#[derive(Debug)]
#[allow(dead_code, reason = "the prior fields are read through derived Debug")]
enum Derived {
    Atom(usize),
    Not(Box<Derived>),
    Logic(LogicOp, Box<Derived>, Box<Derived>),
    Unary {
        window: Window,
        past: bool,
        universal: bool,
        operand: Box<Derived>,
    },
    Binary {
        window: Window,
        past: bool,
        dual: bool,
        left: Box<Derived>,
        right: Box<Derived>,
    },
}

fn derived(node: &Formula) -> Derived {
    match node {
        Formula::Atom(index) => Derived::Atom(*index),
        Formula::Not(child) => Derived::Not(Box::new(derived(child))),
        Formula::Logic(op, left, right) => {
            Derived::Logic(*op, Box::new(derived(left)), Box::new(derived(right)))
        }
        Formula::Unary {
            window,
            past,
            universal,
            operand,
        } => Derived::Unary {
            window: copy_window(window),
            past: *past,
            universal: *universal,
            operand: Box::new(derived(operand)),
        },
        Formula::Binary {
            window,
            past,
            dual,
            left,
            right,
        } => Derived::Binary {
            window: copy_window(window),
            past: *past,
            dual: *dual,
            left: Box::new(derived(left)),
            right: Box::new(derived(right)),
        },
    }
}

fn copy_window(window: &Window) -> Window {
    Window {
        lower: crate::exec_fixture::copy_rational(&window.lower),
        lower_open: window.lower_open,
        upper: window
            .upper
            .as_ref()
            .map(crate::exec_fixture::copy_rational),
        upper_open: window.upper_open,
    }
}

fn recursive_copy(node: &Formula) -> Formula {
    match node {
        Formula::Atom(index) => Formula::Atom(*index),
        Formula::Not(child) => Formula::Not(Box::new(recursive_copy(child))),
        Formula::Logic(op, left, right) => Formula::Logic(
            *op,
            Box::new(recursive_copy(left)),
            Box::new(recursive_copy(right)),
        ),
        Formula::Unary {
            window,
            past,
            universal,
            operand,
        } => Formula::Unary {
            window: copy_window(window),
            past: *past,
            universal: *universal,
            operand: Box::new(recursive_copy(operand)),
        },
        Formula::Binary {
            window,
            past,
            dual,
            left,
            right,
        } => Formula::Binary {
            window: copy_window(window),
            past: *past,
            dual: *dual,
            left: Box::new(recursive_copy(left)),
            right: Box::new(recursive_copy(right)),
        },
    }
}

fn window(level: usize) -> Window {
    Window {
        lower: crate::hybrid_replay::check::q(-17),
        lower_open: level.is_multiple_of(2),
        upper: (!level.is_multiple_of(3)).then(|| crate::hybrid_replay::check::q(31)),
        upper_open: !level.is_multiple_of(2),
    }
}

fn mixed(depth: usize) -> Formula {
    let mut node = Formula::Atom(17);
    for level in 0..depth {
        let child = Box::new(node);
        node = match level % 6 {
            0 => Formula::Not(child),
            1 => Formula::Logic(LogicOp::And, child, Box::new(Formula::Atom(255))),
            2 => Formula::Logic(LogicOp::Implies, Box::new(Formula::Atom(255)), child),
            3 => Formula::Unary {
                window: window(level),
                past: level % 2 == 0,
                universal: level % 3 == 0,
                operand: child,
            },
            4 => Formula::Binary {
                window: window(level),
                past: false,
                dual: true,
                left: child,
                right: Box::new(Formula::Atom(255)),
            },
            _ => Formula::Binary {
                window: window(level),
                past: true,
                dual: false,
                left: Box::new(Formula::Atom(255)),
                right: child,
            },
        };
    }
    node
}

fn target(node: &mut Formula, depth: usize) -> &mut usize {
    let mut at = node;
    for level in (0..depth).rev() {
        at = match at {
            Formula::Not(child) | Formula::Unary { operand: child, .. } => child,
            Formula::Logic(_, left, right) | Formula::Binary { left, right, .. } => {
                if matches!(level % 6, 1 | 4) {
                    left
                } else {
                    right
                }
            }
            Formula::Atom(_) => panic!("fixture ended before its declared depth"),
        };
    }
    let Formula::Atom(index) = at else {
        panic!("fixture ends in an atom")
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
fn formula_owned_operations_match_the_prior_shallow_form() {
    let meter_bounds = HybridReplayBounds::unlimited();
    let meter = HybridCheck::replay(&meter_bounds);
    let mut samples: Vec<_> = (0..30).map(mixed).collect();
    for past in [false, true] {
        for universal in [false, true] {
            samples.push(Formula::Unary {
                window: window(4),
                past,
                universal,
                operand: Box::new(Formula::Atom(255)),
            });
        }
    }
    samples.push(Formula::Logic(
        LogicOp::Or,
        Box::new(Formula::Atom(16)),
        Box::new(Formula::Atom(255)),
    ));
    for node in samples {
        let copy = node.copy(&meter).expect("bounded formula copy");
        let expected = derived(&node);
        assert_eq!(
            format!("{:?}", derived(&copy)),
            format!("{:?}", derived(&recursive_copy(&node)))
        );
        assert_eq!(format!("{node:?}"), format!("{expected:?}"));
        assert_eq!(format!("{node:#?}"), format!("{expected:#?}"));
        assert_eq!(format!("{node:x?}"), format!("{expected:x?}"));
        assert_eq!(format!("{node:X?}"), format!("{expected:X?}"));
        assert_eq!(format!("{node:#x?}"), format!("{expected:#x?}"));
        assert_eq!(format!("{node:#X?}"), format!("{expected:#X?}"));
        assert!(fmt::write(&mut RefusedSink, format_args!("{node:#X?}")).is_err());
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn formula_deep_clone_preserves_owned_children_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            let mut original = mixed(DEPTH);
            let meter_bounds = HybridReplayBounds::unlimited();
            let meter = HybridCheck::replay(&meter_bounds);
            let mut copy = original.copy(&meter).expect("bounded deep formula copy");
            assert_eq!(*target(&mut original, DEPTH), 17);
            assert_eq!(*target(&mut copy, DEPTH), 17);
            *target(&mut copy, DEPTH) = 18;
            assert_eq!(*target(&mut original, DEPTH), 17);
            assert_eq!(*target(&mut copy, DEPTH), 18);
        })
        .expect("thread starts")
        .join()
        .expect("Formula Clone and normal Drop fit the small stack");
}

#[test]
#[trace("FR-356-AC-14")]
fn formula_deep_debug_preserves_the_leaf_and_mixed_operators_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            let node = mixed(DEPTH);
            let text = format!("{node:?}");
            assert_eq!(text.matches("Atom(17)").count(), 1);
            assert_eq!(text.matches("Not(").count(), (DEPTH - 1) / 6 + 1);
            assert_eq!(
                text.matches("Binary {").count(),
                (0..DEPTH).filter(|level| level % 6 >= 4).count()
            );
        })
        .expect("thread starts")
        .join()
        .expect("Formula Debug and normal Drop fit the small stack");
}
