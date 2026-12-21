// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-420 "Windows on an idle tail": a reading over every completion
//! of a dense idle tail, which holds any number `m >= 0` of stutter
//! positions of the idle state before the window's end.

use filament_checked::model::probabilistic::Bound;
use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::CheckedFormula;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::UnaryTemporal;
use filament_exact::{Integer, OrderingOperator, Rational};

use ix_trace_rs::implements;

use super::numbers::{sort_by, Numbers};
use super::outcome::TemporalRefusal;
use crate::context::EvalContext;

/// Whether every completion of a dense idle tail gives the unweighted
/// fraction of `held` window positions out of `positions` one value, or its
/// `event` one truth: `(held + m * tail) / (positions + m)` over every
/// `m >= 0`, where `tail` is whether the predicate holds in the idle state.
///
/// Returns the value at `m = 0` where every completion reads alike, and
/// `None` where two completions differ or there is no position.
///
/// # Errors
///
/// [`TemporalRefusal::Stopped`] where the arithmetic stops at a bound or an
/// interruption.
#[implements("FR-254-AC-7")]
#[implements("FR-254-AC-8")]
pub fn idle_tail_fraction(
    held: u64,
    positions: u64,
    tail: bool,
    event: Option<&Bound>,
    ctx: &EvalContext<'_>,
) -> Result<Option<Rational>, TemporalRefusal> {
    let numbers = Numbers::of(ctx);
    fraction(held, positions, tail, event, &numbers)
        .map_err(|stop| super::visit::refusal(ctx, stop))
}

fn fraction(
    held: u64,
    positions: u64,
    tail: bool,
    event: Option<&Bound>,
    numbers: &Numbers<'_>,
) -> Result<Option<Rational>, filament_exact::Stop> {
    if positions == 0 {
        return Ok(None);
    }
    let first = numbers.ratio(&Integer::from(held), &Integer::from(positions))?;
    // The value moves monotonically from `first` towards `limit` and never
    // reaches it, unless the two are equal.
    let limit = numbers.count(u64::from(tail))?;
    if first == limit {
        return Ok(Some(first));
    }
    let Some(event) = event else {
        return Ok(None);
    };
    let rising = numbers.holds(OrderingOperator::Greater, &limit, &first)?;
    // Whether the event holds of the values near the limit, and of `first`.
    // Values just under a rising limit are at most `c` exactly when the limit
    // is; just over a falling one, only when the limit is below `c`.
    let (eventually, at_first) = match event {
        Bound::AtMost(c) => (
            numbers.holds(
                if rising {
                    OrderingOperator::LessOrEqual
                } else {
                    OrderingOperator::Less
                },
                &limit,
                c,
            )?,
            numbers.holds(OrderingOperator::LessOrEqual, &first, c)?,
        ),
        Bound::AtLeast(c) => (
            numbers.holds(
                if rising {
                    OrderingOperator::Greater
                } else {
                    OrderingOperator::GreaterOrEqual
                },
                &limit,
                c,
            )?,
            numbers.holds(OrderingOperator::GreaterOrEqual, &first, c)?,
        ),
    };
    Ok((at_first == eventually).then_some(first))
}

/// The most interval pieces a completion search enumerates: `2^12` readings.
const MAX_PIECES: usize = 12;

/// Stutter stamps of a dense idle tail over `(from, to]`, one for each piece
/// the interval bounds of `formula` cut it into: every stutter stamp of a
/// piece lies in the same intervals, so a completion reads as the choice of
/// which pieces hold a stutter, and the completions are the subsets of the
/// returned stamps.
///
/// `None` where that is not so, for a formula with a temporal operator inside
/// another, an operator other than `eventually`, `always`, `until` and
/// `release`, or an unbounded interval, and where there are more than
/// `MAX_PIECES` pieces.
///
/// # Errors
///
/// [`TemporalRefusal::Stopped`] where the arithmetic stops at a bound or an
/// interruption.
#[implements("FR-254-AC-7")]
#[implements("FR-254-AC-8")]
pub fn idle_tail_stutters(
    formula: &CheckedFormula,
    from: &Rational,
    to: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<Option<Vec<Rational>>, TemporalRefusal> {
    let Some(bounds) = flat_interval_bounds(formula) else {
        return Ok(None);
    };
    piece_stamps(&bounds, from, to, &Numbers::of(ctx))
        .map_err(|stop| super::visit::refusal(ctx, stop))
}

/// The cut points of a formula whose temporal operators each have a bounded
/// time interval and no temporal operator inside them, or `None` for any
/// other formula.
fn flat_interval_bounds(formula: &CheckedFormula) -> Option<Vec<&Rational>> {
    let nodes = formula.nodes();
    let mut bounds = Vec::new();
    for found in nodes {
        let interval = match found {
            FormulaNode::Constant(_)
            | FormulaNode::Holds
            | FormulaNode::Not(_)
            | FormulaNode::And(..)
            | FormulaNode::Or(..)
            | FormulaNode::Implies(..) => continue,
            FormulaNode::Unary {
                operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                interval,
                operand,
            } if is_state(nodes, *operand) => interval,
            FormulaNode::Binary {
                operator: BinaryTemporal::Until | BinaryTemporal::Release,
                interval,
                left,
                right,
            } if is_state(nodes, *left) && is_state(nodes, *right) => interval,
            _ => return None,
        };
        let Some(CheckedInterval::Timed(interval)) = interval else {
            return None;
        };
        bounds.push(interval.lower());
        bounds.push(interval.upper()?);
    }
    Some(bounds)
}

/// Whether every node under `id` is a constant, an atom or a boolean
/// connective: a conjunction over the subtree, read from a work stack, left
/// operand first.
fn is_state(nodes: &[FormulaNode], id: FormulaNodeId) -> bool {
    let mut pending = vec![id];
    while let Some(id) = pending.pop() {
        match nodes.get(id.index()) {
            Some(FormulaNode::Constant(_) | FormulaNode::Holds) => {}
            Some(FormulaNode::Not(operand)) => pending.push(*operand),
            Some(
                FormulaNode::And(left, right)
                | FormulaNode::Or(left, right)
                | FormulaNode::Implies(left, right),
            ) => pending.extend([*right, *left]),
            _ => return false,
        }
    }
    true
}

fn piece_stamps(
    bounds: &[&Rational],
    from: &Rational,
    to: &Rational,
    numbers: &Numbers<'_>,
) -> Result<Option<Vec<Rational>>, filament_exact::Stop> {
    let mut cuts: Vec<&Rational> = Vec::new();
    for bound in bounds {
        if numbers.holds(OrderingOperator::Greater, bound, from)?
            && numbers.holds(OrderingOperator::Less, bound, to)?
        {
            cuts.push(bound);
        }
    }
    cuts.push(to);
    sort_by(
        &mut cuts,
        || numbers.bounds().poll(),
        |left, right| numbers.order(left, right),
    )?;
    cuts.dedup_by(|right, left| **right == **left);
    if cuts.len().saturating_mul(2) > MAX_PIECES {
        return Ok(None);
    }
    let two = numbers.count(2)?;
    let mut previous = from;
    let mut pieces = Vec::with_capacity(cuts.len() * 2);
    for cut in cuts {
        let sum = numbers.add(previous, cut)?;
        let Some(middle) = numbers.div(&sum, &two)? else {
            return Ok(None);
        };
        pieces.push(middle);
        pieces.push(numbers.copy(cut)?);
        previous = cut;
    }
    Ok(Some(pieces))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::temporal::testing::{bounds, with_context};
    use filament_exact::{StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    fn rational(numerator: i64, denominator: i64) -> Rational {
        let (bounds, storage) = (bounds(), StorageBudget::new(StorageClass::Builder, 1 << 20));
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            &bounds,
            &storage,
        )
        .expect("a ratio")
    }

    /// One position of two holds and the idle state does not, so the value is
    /// `1 / (2 + m)`, falling from `1/2` towards 0 and never reaching it.
    #[trace("FR-254-AC-7", "FR-254-AC-8")]
    #[test]
    fn a_falling_fraction_is_decided_only_where_every_completion_agrees() {
        let bounds = bounds();
        with_context(&bounds, |ctx| {
            let read = |event: Bound| {
                idle_tail_fraction(1, 2, false, Some(&event), &*ctx).expect("within bounds")
            };
            let first = Some(rational(1, 2));
            // True for every `m`.
            assert_eq!(read(Bound::AtMost(rational(3, 5))), first);
            assert_eq!(read(Bound::AtLeast(rational(0, 1))), first);
            // False for every `m`: the value never reaches 0.
            assert_eq!(read(Bound::AtMost(rational(0, 1))), first);
            assert_eq!(read(Bound::AtLeast(rational(3, 5))), first);
            // The truth changes with `m`.
            assert_eq!(read(Bound::AtMost(rational(2, 5))), None);
            assert_eq!(read(Bound::AtLeast(rational(2, 5))), None);
            // A mean reads the value itself, which changes with `m`.
            assert_eq!(
                idle_tail_fraction(1, 2, false, None, &*ctx).expect("within bounds"),
                None
            );
        });
    }

    /// The recursive `is_state` the work stack replaced, kept as its oracle.
    fn is_state_recursive(nodes: &[FormulaNode], id: FormulaNodeId) -> bool {
        match nodes.get(id.index()) {
            Some(FormulaNode::Constant(_) | FormulaNode::Holds) => true,
            Some(FormulaNode::Not(operand)) => is_state_recursive(nodes, *operand),
            Some(
                FormulaNode::And(left, right)
                | FormulaNode::Or(left, right)
                | FormulaNode::Implies(left, right),
            ) => is_state_recursive(nodes, *left) && is_state_recursive(nodes, *right),
            _ => false,
        }
    }

    /// `is_state` agrees with the recursive body on every node of random
    /// arenas over constants, connectives, a temporal operator and a node
    /// outside the arena.
    #[trace("FR-254-AC-7", "TC-902")]
    #[test]
    fn is_state_matches_the_recursive_body() {
        let mut seed = 0x9E37_79B9_7F4A_7C15_u64;
        let mut below = |bound: usize| {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            usize::try_from(seed % u64::try_from(bound).expect("fits")).expect("fits")
        };
        let (mut states, mut others) = (0, 0);
        for _ in 0..2000 {
            let mut nodes = Vec::new();
            for at in 0..1 + below(12) {
                let choice = below(8);
                // Operands come earlier in the arena; the first node's is
                // outside it.
                let mut operand =
                    || FormulaNodeId::from_arena_index(if at == 0 { 99 } else { below(at) });
                let node = match choice {
                    0 | 1 => FormulaNode::Constant(true),
                    2 => FormulaNode::Not(operand()),
                    3 => FormulaNode::And(operand(), operand()),
                    4 => FormulaNode::Or(operand(), operand()),
                    5 => FormulaNode::Implies(operand(), operand()),
                    6 => FormulaNode::Unary {
                        operator: UnaryTemporal::Eventually,
                        interval: None,
                        operand: operand(),
                    },
                    _ => FormulaNode::Not(FormulaNodeId::from_arena_index(usize::MAX)),
                };
                nodes.push(node);
            }
            for index in 0..nodes.len() {
                let id = FormulaNodeId::from_arena_index(index);
                let expected = is_state_recursive(&nodes, id);
                assert_eq!(is_state(&nodes, id), expected);
                states += usize::from(expected);
                others += usize::from(!expected);
            }
        }
        assert!(
            states > 500 && others > 500,
            "{states} states, {others} others"
        );
    }

    /// A 100,000-deep state predicate, and one with a temporal operator at
    /// its bottom, are read on a 512 KiB stack.
    #[trace("FR-254-AC-7", "TC-902")]
    #[test]
    fn is_state_reads_a_deep_predicate_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                for bottom in [
                    FormulaNode::Constant(false),
                    FormulaNode::Unary {
                        operator: UnaryTemporal::Always,
                        interval: None,
                        operand: FormulaNodeId::from_arena_index(0),
                    },
                ] {
                    let state = matches!(bottom, FormulaNode::Constant(_));
                    let mut nodes = vec![FormulaNode::Constant(true), bottom];
                    for level in 0..100_000 {
                        let inner = FormulaNodeId::from_arena_index(nodes.len() - 1);
                        let truth = FormulaNodeId::from_arena_index(0);
                        nodes.push(match level % 4 {
                            0 => FormulaNode::Not(inner),
                            1 => FormulaNode::And(truth, inner),
                            2 => FormulaNode::Or(inner, truth),
                            _ => FormulaNode::Implies(truth, inner),
                        });
                    }
                    let root = FormulaNodeId::from_arena_index(nodes.len() - 1);
                    assert_eq!(is_state(&nodes, root), state);
                }
            })
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack");
    }
}
