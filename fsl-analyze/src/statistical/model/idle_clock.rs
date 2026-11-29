// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-420 "Windows on an idle tail" for a claim whose predicate reads a
//! clock: the closed-form rules that read a sample over every completion of
//! a dense idle tail without choosing stutter stamps.
//!
//! A completion of an idle tail adds any number of stutter positions at any
//! strictly increasing stamps (FSpec FR-416 "Idle tail"). These rules never
//! enumerate them: each decides from the readings at the tail's first
//! position and the delays after which a clock-reading predicate holds.

use filament_exact::{Integer, Rational};
use fsl_replay::statistical::MeasureValue;
use fsl_semantics::check::{
    CheckedFormula, CheckedInterval, FormulaNode, FormulaNodeId, UnaryTemporal,
};

use super::{judged, MeasureJudge};
use crate::statistical::Sample;

/// How the completions of an idle tail read a measured sample.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum TailReading {
    /// Every completion reads the same: the sample.
    Settled(Sample),
    /// Two completions read differently.
    NotStochastic,
}

/// The reading of a completion that activates a measure at a stutter
/// position where `B`, constant on the tail, holds or does not: the value 0
/// where it holds (no time passes and no step is taken between `A` and `B`,
/// and a stutter has reward 0), censored where it does not.
pub(super) fn activated_reading(judge: &MeasureJudge, until: bool) -> Sample {
    if until {
        judged(
            judge,
            Some(MeasureValue::Value(Rational::from_integer(Integer::zero()))),
            true,
        )
    } else {
        judged(judge, None, true)
    }
}

/// A measure whose completions either activate it, each reading
/// `activated`, or activate it nowhere: the empty completion, which adds no
/// stutter position, is always one of the latter.
pub(super) fn settled_over(judge: &MeasureJudge, activated: Sample) -> TailReading {
    if judged(judge, None, false) == activated {
        TailReading::Settled(activated)
    } else {
        TailReading::NotStochastic
    }
}

/// Which way a formula's truth can move as positions are appended to a
/// trace whose earlier positions are unchanged.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Monotone {
    /// Every temporal operator is a bounded `eventually`, under `and` and
    /// `or` only: a later position can only add a witness, so a formula
    /// that holds keeps holding.
    Rising,
    /// Every temporal operator is a bounded `always`, under `and` and `or`
    /// only: a later position can only add a counterexample, so a formula
    /// that fails keeps failing.
    Falling,
}

/// The direction `formula`'s truth moves in as positions are appended, or
/// `None` where it can move both ways, or holds no temporal operator.
pub(super) fn monotone(formula: &CheckedFormula) -> Option<Monotone> {
    direction(formula, formula.root()).ok().flatten()
}

/// `Ok(None)` for a node with no temporal operator below it, `Ok(Some(d))`
/// for one whose operators all move one way, `Err(())` otherwise.
fn direction(formula: &CheckedFormula, id: FormulaNodeId) -> Result<Option<Monotone>, ()> {
    let node = formula.nodes().get(id.index()).ok_or(())?;
    match node {
        FormulaNode::Constant(_) | FormulaNode::Holds { .. } => Ok(None),
        FormulaNode::Not(operand) => match direction(formula, *operand)? {
            None => Ok(None),
            Some(_) => Err(()),
        },
        FormulaNode::Implies(left, right) => {
            match (direction(formula, *left)?, direction(formula, *right)?) {
                (None, None) => Ok(None),
                _ => Err(()),
            }
        }
        FormulaNode::And(left, right) | FormulaNode::Or(left, right) => {
            match (direction(formula, *left)?, direction(formula, *right)?) {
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
            if direction(formula, *operand)?.is_some() {
                return Err(());
            }
            match operator {
                UnaryTemporal::Eventually => Ok(Some(Monotone::Rising)),
                UnaryTemporal::Always => Ok(Some(Monotone::Falling)),
                _ => Err(()),
            }
        }
        FormulaNode::Unary { .. } | FormulaNode::Binary { .. } | FormulaNode::Aggregate { .. } => {
            Err(())
        }
    }
}

#[cfg(test)]
mod tests {
    use fsl_semantics::check::Bound;

    use super::*;
    use crate::statistical::claim::{Comparison, MeasureEvent};

    fn ms(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    /// `probability op 0.5 [M <= 1 ms]`.
    fn compare(claim: Comparison) -> MeasureJudge {
        MeasureJudge::Compare {
            threshold: Bound::AtMost(ms(1)),
            claim,
        }
    }

    /// `quantile 0.5 of (M) <= 1 ms`.
    fn quantile() -> MeasureJudge {
        MeasureJudge::Quantile(MeasureEvent {
            strict: false,
            threshold: ms(1),
        })
    }

    /// FR-254-AC-11's quantile on `Wake`: `x >= 2 ms` can start the window
    /// on the tail and `phase = 0` is false there. The empty completion is
    /// not counted; an activated one is counted and censored. They differ.
    #[test]
    fn a_quantile_activated_on_the_tail_is_not_stochastic() {
        let judge = quantile();
        assert_eq!(
            activated_reading(&judge, false),
            Sample::Measured {
                holds: false,
                value: MeasureValue::Censored
            }
        );
        assert_eq!(
            settled_over(&judge, activated_reading(&judge, false)),
            TailReading::NotStochastic
        );
    }

    /// The ticket's model, `probability >= 0.5 [elapsed from holds(c.x >=
    /// 2 ms) until holds(c.phase = 0) within 2 ms <= 1 ms]`: a comparison
    /// that never activates counts against a `>=` bound, false, and the
    /// censored completion is false too, so every sample reads false.
    #[test]
    fn an_unconditioned_comparison_activated_and_censored_reads_false_on_every_completion() {
        let judge = compare(Comparison::AtLeast);
        assert_eq!(
            settled_over(&judge, activated_reading(&judge, false)),
            TailReading::Settled(Sample::Event(false))
        );
    }

    /// `x > 1 ms` starts the window at every stutter after `Wake`'s tail
    /// begins and `phase = 1` holds there, so an activated completion reads
    /// elapsed 0, true; the empty one reads false under `>=` and true under
    /// `<=`.
    #[test]
    fn an_activated_value_decides_only_where_it_matches_the_unactivated_side() {
        let at_least = compare(Comparison::AtLeast);
        assert_eq!(
            settled_over(&at_least, activated_reading(&at_least, true)),
            TailReading::NotStochastic
        );
        let at_most = compare(Comparison::AtMost);
        assert_eq!(
            settled_over(&at_most, activated_reading(&at_most, true)),
            TailReading::Settled(Sample::Event(true))
        );
    }
}
