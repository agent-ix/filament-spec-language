// SPDX-License-Identifier: AGPL-3.0-or-later
//! The window-shape walks of [`super::window_shape`],
//! [`super::WindowShape::constants`] and [`super::WindowShape::source`]
//! against the recursive bodies they replaced, and on a deep formula.

use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::UnaryTemporal;
use filament_exact::{Cancel, Rational};
use filament_semantic_value::bound::TimedInterval;

use ix_trace_rs::trace;

use super::{
    residual, units, window_shape, Bounds, ProductRefusal, ShapeFailure, UndefinedRead,
    WindowShape, Q,
};
use crate::exact_probabilistic::item::fixture::shared;
use crate::exact_probabilistic::item::ItemExec;

thread_local! {
    static ITEM: &'static ItemExec<'static> = shared(Cancel::new());
}

/// This thread's item over the test bounds, built once per thread.
fn item() -> &'static ItemExec<'static> {
    ITEM.with(|item| *item)
}

/// The retained copy of an interval end, as `window_shape` copies it.
fn copy(value: &Rational) -> Result<Q, ProductRefusal> {
    item().copy(value).map_err(ProductRefusal::from)
}

/// The recursive [`window_shape`] body replaced, kept as its oracle: the
/// shape of the node at the end of `chain`, or the chain of the node refused.
fn shape_recursive<'c, P>(
    nodes: &[FormulaNode],
    condition: &dyn Fn(usize) -> Option<&'c P>,
    chain: &mut Vec<usize>,
    reads: &mut Vec<(UndefinedRead, &'c P)>,
) -> Result<WindowShape, Vec<usize>> {
    let at = *chain.last().ok_or_else(Vec::new)?;
    let operand =
        |id: FormulaNodeId, chain: &mut Vec<usize>, reads: &mut Vec<(UndefinedRead, &'c P)>| {
            chain.push(id.index());
            let shape = shape_recursive(nodes, condition, chain, reads)?;
            chain.pop();
            Ok::<_, Vec<usize>>(Box::new(shape))
        };
    let bounds = |interval: &Option<CheckedInterval>| match interval {
        Some(CheckedInterval::Timed(interval)) => interval.upper().map(|upper| Bounds {
            lower: copy(interval.lower()).expect("the oracle copies an interval end"),
            lower_closed: interval.lower_closed(),
            upper: copy(upper).expect("the oracle copies an interval end"),
            upper_closed: interval.upper_closed(),
        }),
        _ => None,
    };
    let here = chain.clone();
    let refused = move || here.clone();
    Ok(match nodes.get(at).ok_or_else(&refused)? {
        FormulaNode::Constant(value) => WindowShape::Constant(*value),
        FormulaNode::Holds => {
            let predicate = condition(at).ok_or_else(&refused)?;
            reads.push((
                UndefinedRead::Atom(FormulaNodeId::from_arena_index(at)),
                predicate,
            ));
            WindowShape::Atom(reads.len() - 1)
        }
        FormulaNode::Aggregate => return Err(refused()),
        FormulaNode::Not(inner) => WindowShape::Not(operand(*inner, chain, reads)?),
        FormulaNode::And(left, right) => WindowShape::And(
            operand(*left, chain, reads)?,
            operand(*right, chain, reads)?,
        ),
        FormulaNode::Or(left, right) => WindowShape::Or(
            operand(*left, chain, reads)?,
            operand(*right, chain, reads)?,
        ),
        FormulaNode::Implies(left, right) => WindowShape::Implies(
            operand(*left, chain, reads)?,
            operand(*right, chain, reads)?,
        ),
        FormulaNode::Unary {
            operator,
            interval,
            operand: inner,
        } => {
            let bounds = bounds(interval).ok_or_else(&refused)?;
            match operator {
                UnaryTemporal::Eventually => {
                    WindowShape::Eventually(bounds, operand(*inner, chain, reads)?)
                }
                UnaryTemporal::Always => {
                    WindowShape::Always(bounds, operand(*inner, chain, reads)?)
                }
                UnaryTemporal::Once | UnaryTemporal::Historically => return Err(refused()),
            }
        }
        FormulaNode::Binary {
            operator,
            interval,
            left,
            right,
        } => {
            let bounds = bounds(interval).ok_or_else(&refused)?;
            match operator {
                BinaryTemporal::Until => WindowShape::Until(
                    bounds,
                    operand(*left, chain, reads)?,
                    operand(*right, chain, reads)?,
                ),
                BinaryTemporal::Release => WindowShape::Release(
                    bounds,
                    operand(*left, chain, reads)?,
                    operand(*right, chain, reads)?,
                ),
                BinaryTemporal::Since | BinaryTemporal::Triggered => return Err(refused()),
            }
        }
    })
}

/// The recursive [`WindowShape::constants`] body replaced.
fn constants_recursive<'s>(shape: &'s WindowShape, found: &mut Vec<&'s Q>) {
    match shape {
        WindowShape::Constant(_) | WindowShape::Atom(_) => {}
        WindowShape::Not(operand) => constants_recursive(operand, found),
        WindowShape::And(left, right)
        | WindowShape::Or(left, right)
        | WindowShape::Implies(left, right) => {
            constants_recursive(left, found);
            constants_recursive(right, found);
        }
        WindowShape::Eventually(bounds, operand) | WindowShape::Always(bounds, operand) => {
            found.push(&bounds.lower);
            found.push(&bounds.upper);
            constants_recursive(operand, found);
        }
        WindowShape::Until(bounds, left, right) | WindowShape::Release(bounds, left, right) => {
            found.push(&bounds.lower);
            found.push(&bounds.upper);
            constants_recursive(left, found);
            constants_recursive(right, found);
        }
    }
}

/// The recursive [`WindowShape::source`] body replaced.
fn source_recursive(shape: &WindowShape, scale: u64) -> Option<residual::Source> {
    let window = |bounds: &Bounds| {
        Some(residual::Window {
            lower: units(item(), &bounds.lower, scale).expect("exact units")?,
            lower_closed: bounds.lower_closed,
            upper: units(item(), &bounds.upper, scale).expect("exact units")?,
            upper_closed: bounds.upper_closed,
        })
    };
    let boxed = |shape: &WindowShape| source_recursive(shape, scale).map(Box::new);
    Some(match shape {
        WindowShape::Constant(value) => residual::Source::Constant(*value),
        WindowShape::Atom(atom) => residual::Source::Atom {
            atom: *atom,
            clocked: false,
        },
        WindowShape::Not(operand) => residual::Source::Not(boxed(operand)?),
        WindowShape::And(left, right) => residual::Source::And(boxed(left)?, boxed(right)?),
        WindowShape::Or(left, right) => residual::Source::Or(boxed(left)?, boxed(right)?),
        WindowShape::Implies(left, right) => residual::Source::Implies(boxed(left)?, boxed(right)?),
        WindowShape::Eventually(bounds, operand) => {
            residual::Source::Eventually(window(bounds)?, boxed(operand)?)
        }
        WindowShape::Always(bounds, operand) => {
            residual::Source::Always(window(bounds)?, boxed(operand)?)
        }
        WindowShape::Until(bounds, left, right) => {
            residual::Source::Until(window(bounds)?, boxed(left)?, boxed(right)?)
        }
        WindowShape::Release(bounds, left, right) => {
            residual::Source::Not(Box::new(residual::Source::Until(
                window(bounds)?,
                Box::new(residual::Source::Not(boxed(left)?)),
                Box::new(residual::Source::Not(boxed(right)?)),
            )))
        }
    })
}

/// The whole structure of a small shape as text, bounds included, so two
/// shapes compare equal exactly when they are the same tree.
fn describe(shape: &WindowShape) -> String {
    let bounds = |bounds: &Bounds| {
        format!(
            "{}{:?},{:?}{}",
            if bounds.lower_closed { '[' } else { '(' },
            bounds.lower,
            bounds.upper,
            if bounds.upper_closed { ']' } else { ')' },
        )
    };
    match shape {
        WindowShape::Constant(value) => format!("{value}"),
        WindowShape::Atom(atom) => format!("a{atom}"),
        WindowShape::Not(operand) => format!("!({})", describe(operand)),
        WindowShape::And(left, right) => format!("({}&{})", describe(left), describe(right)),
        WindowShape::Or(left, right) => format!("({}|{})", describe(left), describe(right)),
        WindowShape::Implies(left, right) => {
            format!("({}=>{})", describe(left), describe(right))
        }
        WindowShape::Eventually(window, operand) => {
            format!("F{}({})", bounds(window), describe(operand))
        }
        WindowShape::Always(window, operand) => {
            format!("G{}({})", bounds(window), describe(operand))
        }
        WindowShape::Until(window, left, right) => {
            format!("({}U{}{})", describe(left), bounds(window), describe(right))
        }
        WindowShape::Release(window, left, right) => {
            format!("({}R{}{})", describe(left), bounds(window), describe(right))
        }
    }
}

fn id(index: usize) -> FormulaNodeId {
    FormulaNodeId::from_arena_index(index)
}

/// `numerator / 2` as the owned rational a checked interval holds.
fn half(numerator: i64) -> Rational {
    half_q(numerator)
        .checked_copy(item().bounds(), item().storage())
        .expect("a half copies under the test bounds")
}

/// `numerator / 2` as the retained value a window shape holds.
fn half_q(numerator: i64) -> Q {
    item()
        .small(numerator, 2)
        .expect("a half fits the test bounds")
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

/// A timed interval with an upper end in halves, an unbounded one, or none.
fn interval(rng: &mut Rng) -> Option<CheckedInterval> {
    match rng.below(8) {
        0 => None,
        1 => Some(CheckedInterval::Timed(
            TimedInterval::unbounded(half(0), true, item().bounds()).expect("a zero lower end"),
        )),
        _ => {
            let lower = i64::try_from(rng.below(4)).expect("small");
            let upper = lower + 1 + i64::try_from(rng.below(4)).expect("small");
            Some(CheckedInterval::Timed(
                TimedInterval::new(
                    half(lower),
                    rng.below(2) == 0,
                    half(upper),
                    rng.below(2) == 0,
                    item().bounds(),
                    item().storage(),
                )
                .expect("a nonempty interval"),
            ))
        }
    }
}

/// A random formula of at most `depth` levels, children before their
/// parent; one reference in about fifty names no node.
fn random(rng: &mut Rng, nodes: &mut Vec<FormulaNode>, depth: usize) -> usize {
    let child = |rng: &mut Rng, nodes: &mut Vec<FormulaNode>| {
        if rng.below(50) == 0 {
            usize::MAX
        } else {
            random(rng, nodes, depth - 1)
        }
    };
    let choice = if depth == 0 {
        rng.below(3)
    } else {
        rng.below(15)
    };
    let node = match choice {
        0 => FormulaNode::Constant(rng.below(2) == 0),
        1 => FormulaNode::Holds,
        2 if rng.below(10) == 0 => FormulaNode::Aggregate,
        2 => FormulaNode::Holds,
        3 => FormulaNode::Not(id(child(rng, nodes))),
        4 => FormulaNode::And(id(child(rng, nodes)), id(child(rng, nodes))),
        5 => FormulaNode::Or(id(child(rng, nodes)), id(child(rng, nodes))),
        6 => FormulaNode::Implies(id(child(rng, nodes)), id(child(rng, nodes))),
        7..=10 => {
            let operator = [
                UnaryTemporal::Eventually,
                UnaryTemporal::Always,
                UnaryTemporal::Eventually,
                UnaryTemporal::Always,
                UnaryTemporal::Once,
            ][rng.below(5)];
            let operand = id(child(rng, nodes));
            FormulaNode::Unary {
                operator,
                interval: interval(rng),
                operand,
            }
        }
        _ => {
            let operator = [
                BinaryTemporal::Until,
                BinaryTemporal::Release,
                BinaryTemporal::Until,
                BinaryTemporal::Release,
                BinaryTemporal::Since,
            ][rng.below(5)];
            let left = id(child(rng, nodes));
            let right = id(child(rng, nodes));
            FormulaNode::Binary {
                operator,
                interval: interval(rng),
                left,
                right,
            }
        }
    };
    nodes.push(node);
    nodes.len() - 1
}

/// The heap-stack walks equal the recursive bodies on random formulas: the
/// same shape and reads in the same order, or the same refused chain; the
/// same interval ends in the same order; the same source formula at a scale
/// that fits every end and the same `None` at one that does not.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn the_window_walks_match_the_recursive_bodies() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let predicates: Vec<usize> = (0..64).collect();
    // Every third `holds` atom has no predicate, so its read is refused.
    let condition = |at: usize| predicates.get(at).filter(|_| at % 3 != 2);
    let (mut shaped, mut refused, mut scaled, mut unscaled) = (0, 0, 0, 0);
    for _ in 0..4000 {
        let mut nodes = Vec::new();
        let depth = 1 + rng.below(6);
        let root = random(&mut rng, &mut nodes, depth);
        let mut expected_reads = Vec::new();
        let expected = shape_recursive(&nodes, &condition, &mut vec![root], &mut expected_reads);
        let mut reads = Vec::new();
        let actual =
            window_shape(&nodes, condition, root, &mut reads, &copy).map_err(
                |failure| match failure {
                    ShapeFailure::Chain(chain) => chain,
                    ShapeFailure::Refused(_) => {
                        panic!("an interval end copies under the test bounds")
                    }
                },
            );
        assert_eq!(reads, expected_reads);
        let (shape, expected) = match (actual, expected) {
            (Ok(shape), Ok(expected)) => (shape, expected),
            (Err(chain), Err(expected)) => {
                assert_eq!(chain, expected);
                refused += 1;
                continue;
            }
            (actual, expected) => panic!(
                "walk {:?} against recursion {:?}",
                actual.map(|shape| describe(&shape)),
                expected.map(|shape| describe(&shape))
            ),
        };
        shaped += 1;
        assert_eq!(describe(&shape), describe(&expected));
        let (mut found, mut oracle) = (Vec::new(), Vec::new());
        shape.constants(&mut found);
        constants_recursive(&expected, &mut oracle);
        assert_eq!(found, oracle);
        for scale in [1, 2] {
            let source = shape
                .source(item(), scale)
                .expect("exact units")
                .map(|source| format!("{source:?}"));
            let oracle = source_recursive(&expected, scale).map(|source| format!("{source:?}"));
            assert_eq!(source, oracle);
            if oracle.is_some() {
                scaled += 1;
            } else {
                unscaled += 1;
            }
        }
    }
    assert!(shaped > 500, "the generator builds shapes: {shaped}");
    assert!(refused > 500, "the generator exercises refusals: {refused}");
    assert!(scaled > 500, "the generator scales sources: {scaled}");
    assert!(
        unscaled > 100,
        "the generator exercises unscaled ends: {unscaled}"
    );
}

/// A window formula 100,000 deep is shaped, has its interval ends listed and
/// its source written, and its shape dropped, on a 512 KiB stack: a chain of
/// timed `eventually`, `always`, `until`, `release`, `not`, `and` and `or`
/// over one `holds` atom. The recursive bodies used one or more native
/// frames per level.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn a_deep_window_formula_is_shaped_on_a_small_stack() {
    const DEPTH: usize = 100_000;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let window = || {
                Some(CheckedInterval::Timed(
                    TimedInterval::new(
                        half(0),
                        true,
                        half(2),
                        true,
                        item().bounds(),
                        item().storage(),
                    )
                    .expect("[0, 1]"),
                ))
            };
            let mut nodes = vec![FormulaNode::Holds];
            for level in 0..DEPTH {
                let previous = id(nodes.len() - 1);
                nodes.push(match level % 7 {
                    0 => FormulaNode::Unary {
                        operator: UnaryTemporal::Eventually,
                        interval: window(),
                        operand: previous,
                    },
                    1 => FormulaNode::Unary {
                        operator: UnaryTemporal::Always,
                        interval: window(),
                        operand: previous,
                    },
                    2 => FormulaNode::Binary {
                        operator: BinaryTemporal::Until,
                        interval: window(),
                        left: id(0),
                        right: previous,
                    },
                    3 => FormulaNode::Binary {
                        operator: BinaryTemporal::Release,
                        interval: window(),
                        left: previous,
                        right: id(0),
                    },
                    4 => FormulaNode::Not(previous),
                    5 => FormulaNode::And(previous, id(0)),
                    _ => FormulaNode::Or(id(0), previous),
                });
            }
            let root = nodes.len() - 1;
            let predicate = ();
            let mut reads = Vec::new();
            let shape = window_shape(&nodes, |_| Some(&predicate), root, &mut reads, &copy)
                .unwrap_or_else(|failure| match failure {
                    ShapeFailure::Chain(chain) => panic!("refused at depth {}", chain.len()),
                    ShapeFailure::Refused(_) => {
                        panic!("an interval end copies under the test bounds")
                    }
                });
            // One read per `holds` occurrence: the bottom atom and the one
            // operand of each binary level.
            let binary = (0..DEPTH)
                .filter(|level| level % 7 >= 2 && level % 7 != 4)
                .count();
            assert_eq!(reads.len(), 1 + binary);
            let mut found = Vec::new();
            shape.constants(&mut found);
            let timed = (0..DEPTH).filter(|level| level % 7 <= 3).count();
            assert_eq!(found.len(), 2 * timed);
            assert!(found
                .iter()
                .all(|end| **end == half_q(0) || **end == half_q(2)));
            // The ends 0/2 and 2/2 are whole units at scale 1.
            let source = shape
                .source(item(), 1)
                .expect("exact units")
                .expect("every end is a whole unit");
            drop(source);
            drop(shape);
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack");
}

/// A window shape nested 1,000,000 deep drops on a 512 KiB stack, through
/// every operator's operands.
#[trace("FR-356-AC-8", "TC-902")]
#[test]
fn a_deep_window_shape_drops_on_a_small_stack() {
    const DEPTH: usize = 1_000_000;
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let bounds = || Bounds {
                lower: half_q(0),
                lower_closed: true,
                upper: half_q(2),
                upper_closed: true,
            };
            let mut shape = WindowShape::Atom(0);
            for level in 0..DEPTH {
                let inner = Box::new(shape);
                let leaf = || Box::new(WindowShape::Constant(true));
                shape = match level % 9 {
                    0 => WindowShape::Not(inner),
                    1 => WindowShape::And(inner, leaf()),
                    2 => WindowShape::Or(leaf(), inner),
                    3 => WindowShape::Implies(inner, leaf()),
                    4 => WindowShape::Eventually(bounds(), inner),
                    5 => WindowShape::Always(bounds(), inner),
                    6 => WindowShape::Until(bounds(), leaf(), inner),
                    7 => WindowShape::Release(bounds(), inner, leaf()),
                    _ => WindowShape::Not(inner),
                };
            }
            drop(shape);
        })
        .expect("the thread starts")
        .join()
        .expect("no overflow on a 512 KiB stack");
}
