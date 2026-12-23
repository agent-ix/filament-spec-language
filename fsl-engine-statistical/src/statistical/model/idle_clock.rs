// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-420 "Windows on an idle tail" for a claim whose predicate reads a
//! clock: the closed-form rules that read a sample over every completion of
//! a dense idle tail without choosing stutter stamps.
//!
//! A completion of an idle tail adds any number of stutter positions at any
//! strictly increasing stamps (FSpec FR-416 "Idle tail"). These rules never
//! enumerate them: each decides from the readings at the tail's first
//! position and the delays after which a clock-reading predicate holds.

use filament_checked::model::temporal::CheckedFormula;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::UnaryTemporal;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use fsl_replay_base::statistical::claim::MeasureValue;

use ix_trace_rs::implements;

use super::{judged, HorizonOf, MeasureJudge};
use crate::statistical::numbers::Numbers;
use crate::statistical::{Sample, SampleHalt};

/// The reading of a completion that activates a measure at a stutter
/// position where `B`, constant on the tail, holds or does not: the value 0
/// where it holds (no time passes and no step is taken between `A` and `B`,
/// and a stutter has reward 0), censored where it does not.
#[implements("FSpec-FR-410-AC-7")]
pub(super) fn activated_reading(
    judge: &MeasureJudge<'_>,
    until: bool,
    horizon: HorizonOf<'_>,
    n: &Numbers<'_>,
) -> Result<Sample, SampleHalt> {
    if until {
        judged(
            judge,
            Some(MeasureValue::Value(n.int(0)?)),
            true,
            horizon,
            n,
        )
    } else {
        judged(judge, None, true, horizon, n)
    }
}

/// The one reading of a measure whose completions either activate it, each
/// reading `activated`, or activate it nowhere: the empty completion, which
/// adds no stutter position, is always one of the latter. `None` where the
/// two differ, so the sample is not stochastic on its idle tail.
#[implements("FSpec-FR-410-AC-7")]
pub(super) fn settled_over(
    judge: &MeasureJudge<'_>,
    activated: Sample,
    horizon: HorizonOf<'_>,
    n: &Numbers<'_>,
) -> Result<Option<Sample>, SampleHalt> {
    Ok((judged(judge, None, false, horizon, n)? == activated).then_some(activated))
}

test_support_public!(pub(crate),
/// Which way a formula's truth can move as positions are appended to a
/// trace whose earlier positions are unchanged.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Monotone {
    /// Every temporal operator is a bounded `eventually`, under `and` and
    /// `or` only: a later position can only add a witness, so a formula
    /// that holds keeps holding.
    Rising,
    /// Every temporal operator is a bounded `always`, under `and` and `or`
    /// only: a later position can only add a counterexample, so a formula
    /// that fails keeps failing.
    Falling,
}
);

test_support_public!(pub(crate),
/// The direction `formula`'s truth moves in as positions are appended, or
/// `None` where it can move both ways, or holds no temporal operator.
fn monotone(formula: &CheckedFormula) -> Option<Monotone> {
    direction(formula.nodes(), formula.root()).ok().flatten()
}
);

/// `Ok(None)` for a node with no temporal operator below it, `Ok(Some(d))`
/// for one whose operators all move one way, `Err(())` otherwise.
fn direction(nodes: &[FormulaNode], id: FormulaNodeId) -> Result<Option<Monotone>, ()> {
    fold(&mut Direction { nodes }, id)
}

/// [`direction`] on an explicit heap stack: a formula of any depth is read
/// on a small fixed native stack, operands left before right, and the first
/// operand that moves both ways ends the read.
struct Direction<'f> {
    nodes: &'f [FormulaNode],
}

/// What an operator does with its operands' directions.
enum Combine {
    /// `not`: no temporal operator below.
    Not,
    /// `implies`: no temporal operator on either side.
    Implies,
    /// `and` and `or`: both sides move the same way, or one has none.
    Join,
    /// A timed unary operator over an operand with no temporal operator.
    Timed(UnaryTemporal),
}

impl Fold for Direction<'_> {
    type Node = FormulaNodeId;
    type Frame = Combine;
    type Out = Option<Monotone>;
    type Err = ();

    fn enter(
        &mut self,
        id: FormulaNodeId,
        kids: &mut Kids<'_, '_, FormulaNodeId>,
    ) -> Result<Entered<Combine, Option<Monotone>>, ()> {
        let node = self.nodes.get(id.index()).ok_or(())?;
        Ok(Entered::Open(match node {
            FormulaNode::Constant(_) | FormulaNode::Holds => return Ok(Entered::Done(None)),
            FormulaNode::Not(operand) => {
                kids.push(*operand);
                Combine::Not
            }
            FormulaNode::Implies(left, right) => {
                kids.extend([*left, *right]);
                Combine::Implies
            }
            FormulaNode::And(left, right) | FormulaNode::Or(left, right) => {
                kids.extend([*left, *right]);
                Combine::Join
            }
            FormulaNode::Unary {
                operator,
                interval: Some(CheckedInterval::Timed(_)),
                operand,
            } => {
                kids.push(*operand);
                Combine::Timed(*operator)
            }
            FormulaNode::Unary { .. } | FormulaNode::Binary { .. } | FormulaNode::Aggregate => {
                return Err(())
            }
        }))
    }

    fn exit(
        &mut self,
        combine: Combine,
        kids: &mut [Option<Monotone>],
    ) -> Result<Option<Monotone>, ()> {
        match (combine, kids) {
            (Combine::Not, [None]) => Ok(None),
            (Combine::Implies, [None, None]) => Ok(None),
            (Combine::Join, [None, other] | [other, None]) => Ok(*other),
            (Combine::Join, [Some(left), Some(right)]) if left == right => Ok(Some(*left)),
            (Combine::Timed(UnaryTemporal::Eventually), [None]) => Ok(Some(Monotone::Rising)),
            (Combine::Timed(UnaryTemporal::Always), [None]) => Ok(Some(Monotone::Falling)),
            _ => Err(()),
        }
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use filament_checked::model::probabilistic::Bound;
    use fsl_replay_base::statistical::claim::MeasureHorizon;

    use super::*;
    use crate::statistical::claim::{Comparison, MeasureEvent};
    use crate::statistical::numbers::fixture::Run;

    fn three_halves_ms(n: &Numbers<'_>) -> Option<MeasureHorizon> {
        Some(MeasureHorizon::Time {
            value: n
                .div(&n.int(3).expect("3"), &n.int(2).expect("2"))
                .expect("a ratio")
                .expect("nonzero denominator"),
            unit: "ms".to_owned(),
        })
    }

    /// The bound `M <= 1 ms` of `probability op 0.5 [M <= 1 ms]`.
    fn at_most_one(n: &Numbers<'_>) -> Bound {
        Bound::AtMost(n.int(1).expect("1"))
    }

    /// `quantile 0.5 of (M) <= 1 ms`.
    fn quantile(n: &Numbers<'_>) -> MeasureJudge<'static> {
        MeasureJudge::Quantile(MeasureEvent {
            strict: false,
            threshold: n.boxed(n.int(1).expect("1")).expect("boxed"),
        })
    }

    /// FR-254-AC-11's quantile on `Wake`: `x >= 2 ms` can start the window
    /// on the tail and `phase = 0` is false there. The empty completion is
    /// not counted; an activated one is counted and censored. They differ.
    #[trace("TC-709")]
    #[test]
    fn a_quantile_activated_on_the_tail_is_not_stochastic() {
        let run = Run::new();
        let n = run.numbers();
        let judge = quantile(&n);
        let horizon = || Ok(three_halves_ms(&n));
        let activated = activated_reading(&judge, false, &horizon, &n).expect("a reading");
        assert_eq!(
            activated,
            Sample::Measured {
                holds: false,
                value: MeasureValue::Censored {
                    horizon: three_halves_ms(&n),
                }
            }
        );
        assert_eq!(
            settled_over(&judge, activated, &horizon, &n).expect("a reading"),
            None
        );
    }

    /// The ticket's model, `probability >= 0.5 [elapsed from holds(c.x >=
    /// 2 ms) until holds(c.phase = 0) within 2 ms <= 1 ms]`: a comparison
    /// that never activates counts against a `>=` bound, false, and the
    /// censored completion is false too, so every sample reads false.
    #[trace("TC-709")]
    #[test]
    fn an_unconditioned_comparison_activated_and_censored_reads_false_on_every_completion() {
        let run = Run::new();
        let n = run.numbers();
        let threshold = at_most_one(&n);
        let judge = MeasureJudge::Compare {
            threshold: &threshold,
            claim: Comparison::AtLeast,
        };
        let horizon = || Ok(three_halves_ms(&n));
        let activated = activated_reading(&judge, false, &horizon, &n).expect("a reading");
        assert_eq!(
            settled_over(&judge, activated, &horizon, &n).expect("a reading"),
            Some(Sample::Event(false))
        );
    }

    /// `x > 1 ms` starts the window at every stutter after `Wake`'s tail
    /// begins and `phase = 1` holds there, so an activated completion reads
    /// elapsed 0, true; the empty one reads false under `>=` and true under
    /// `<=`.
    #[trace("TC-709")]
    #[test]
    fn an_activated_value_decides_only_where_it_matches_the_unactivated_side() {
        let run = Run::new();
        let n = run.numbers();
        let threshold = at_most_one(&n);
        let horizon = || Ok(three_halves_ms(&n));
        let at_least = MeasureJudge::Compare {
            threshold: &threshold,
            claim: Comparison::AtLeast,
        };
        let activated = activated_reading(&at_least, true, &horizon, &n).expect("a reading");
        assert_eq!(
            settled_over(&at_least, activated, &horizon, &n).expect("a reading"),
            None
        );
        let at_most = MeasureJudge::Compare {
            threshold: &threshold,
            claim: Comparison::AtMost,
        };
        let activated = activated_reading(&at_most, true, &horizon, &n).expect("a reading");
        assert_eq!(
            settled_over(&at_most, activated, &horizon, &n).expect("a reading"),
            Some(Sample::Event(true))
        );
    }
}

#[cfg(test)]
mod direction_tests {
    use filament_semantic_value::bound::TimedInterval;
    use ix_trace_rs::trace;

    use super::*;

    /// The recursive read [`direction`] replaces, kept as its oracle:
    /// `Ok(None)` for a node with no temporal operator below it, `Ok(Some(d))`
    /// for one whose operators all move one way, `Err(())` otherwise.
    fn direction_recursive(
        formula: &[FormulaNode],
        id: FormulaNodeId,
    ) -> Result<Option<Monotone>, ()> {
        let node = formula.get(id.index()).ok_or(())?;
        match node {
            FormulaNode::Constant(_) | FormulaNode::Holds => Ok(None),
            FormulaNode::Not(operand) => match direction_recursive(formula, *operand)? {
                None => Ok(None),
                Some(_) => Err(()),
            },
            FormulaNode::Implies(left, right) => {
                match (
                    direction_recursive(formula, *left)?,
                    direction_recursive(formula, *right)?,
                ) {
                    (None, None) => Ok(None),
                    _ => Err(()),
                }
            }
            FormulaNode::And(left, right) | FormulaNode::Or(left, right) => {
                match (
                    direction_recursive(formula, *left)?,
                    direction_recursive(formula, *right)?,
                ) {
                    (None, other) | (other, None) => Ok(other),
                    (Some(left), Some(right)) if left == right => Ok(Some(left)),
                    _ => Err(()),
                }
            }
            FormulaNode::Unary {
                operator,
                interval: Some(CheckedInterval::Timed(_)),
                operand,
            } => {
                if direction_recursive(formula, *operand)?.is_some() {
                    return Err(());
                }
                match operator {
                    UnaryTemporal::Eventually => Ok(Some(Monotone::Rising)),
                    UnaryTemporal::Always => Ok(Some(Monotone::Falling)),
                    _ => Err(()),
                }
            }
            FormulaNode::Unary { .. } | FormulaNode::Binary { .. } | FormulaNode::Aggregate => {
                Err(())
            }
        }
    }

    fn id(index: usize) -> FormulaNodeId {
        FormulaNodeId::from_arena_index(index)
    }

    fn from_zero() -> TimedInterval {
        let run = crate::statistical::numbers::fixture::Run::new();
        let zero = run.numbers().int(0).expect("zero");
        TimedInterval::unbounded(zero, true, run.bounds()).expect("a zero lower bound is admitted")
    }

    fn timed(operator: UnaryTemporal, operand: usize) -> FormulaNode {
        FormulaNode::Unary {
            operator,
            interval: Some(CheckedInterval::Timed(from_zero())),
            operand: id(operand),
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

    /// A random formula of at most `depth` levels, children before their
    /// parent; one reference in about forty names no node.
    fn random(rng: &mut Rng, nodes: &mut Vec<FormulaNode>, depth: usize) -> usize {
        let child = |rng: &mut Rng, nodes: &mut Vec<FormulaNode>| {
            if rng.below(40) == 0 {
                usize::MAX
            } else {
                random(rng, nodes, depth - 1)
            }
        };
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(12)
        };
        let node = match choice {
            0 => FormulaNode::Constant(rng.below(2) == 0),
            1 => FormulaNode::Holds,
            2 => FormulaNode::Aggregate,
            3 => FormulaNode::Not(id(child(rng, nodes))),
            4 => FormulaNode::Implies(id(child(rng, nodes)), id(child(rng, nodes))),
            5 | 6 => FormulaNode::And(id(child(rng, nodes)), id(child(rng, nodes))),
            7 => FormulaNode::Or(id(child(rng, nodes)), id(child(rng, nodes))),
            8 | 9 => {
                let operator = [
                    UnaryTemporal::Eventually,
                    UnaryTemporal::Always,
                    UnaryTemporal::Once,
                    UnaryTemporal::Historically,
                ][rng.below(4)];
                timed(operator, child(rng, nodes))
            }
            _ => FormulaNode::Unary {
                operator: UnaryTemporal::Eventually,
                interval: None,
                operand: id(child(rng, nodes)),
            },
        };
        nodes.push(node);
        nodes.len() - 1
    }

    /// The heap-stack read equals the recursive one on random formulas,
    /// refusals included.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn direction_matches_the_recursive_read() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let mut seen = [0_usize; 4];
        for _ in 0..10000 {
            let mut nodes = Vec::new();
            let depth = 1 + rng.below(6);
            let root = random(&mut rng, &mut nodes, depth);
            let expected = direction_recursive(&nodes, id(root));
            assert_eq!(direction(&nodes, id(root)), expected);
            seen[match expected {
                Ok(None) => 0,
                Ok(Some(Monotone::Rising)) => 1,
                Ok(Some(Monotone::Falling)) => 2,
                Err(()) => 3,
            }] += 1;
        }
        assert!(seen.iter().all(|count| *count > 100), "{seen:?}");
    }

    /// `and`, `or` and `not` nested 100,000 deep over timed `eventually`s are
    /// read on a 512 KiB stack: a chain of `and`/`or` over rising operators
    /// rises, and one `not` above a temporal operator moves both ways.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_formula_is_read_on_a_small_stack() {
        const DEPTH: usize = 100_000;
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                // Node 0 is a `holds` atom and node 1 `eventually` over it;
                // each later node joins the previous one with node 1.
                let mut nodes = vec![FormulaNode::Holds, timed(UnaryTemporal::Eventually, 0)];
                for level in 0..DEPTH {
                    let previous = nodes.len() - 1;
                    nodes.push(if level % 2 == 0 {
                        FormulaNode::And(id(previous), id(1))
                    } else {
                        FormulaNode::Or(id(1), id(previous))
                    });
                }
                let root = nodes.len() - 1;
                assert_eq!(direction(&nodes, id(root)), Ok(Some(Monotone::Rising)));
                nodes.push(FormulaNode::Not(id(root)));
                assert_eq!(direction(&nodes, id(root + 1)), Err(()));
            })
            .expect("the thread starts")
            .join()
            .expect("no overflow or panic on a 512 KiB stack");
    }
}
