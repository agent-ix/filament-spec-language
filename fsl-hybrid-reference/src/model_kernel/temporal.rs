// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rational cell evaluation of an original finite flowpipe claim.
//!
//! Flowpipe readings have rational ends. No algebraic root or expanded
//! temporal AST is needed: each raw formula node folds its operands' cells,
//! including separate endpoint cells so open windows retain their meaning.

use super::interval;
use super::resources::{Resources, Stop};
use filament_exact::{Integer, OrderingOperator, Rational, RationalArithmetic};
use fsl_replay::HybridTri;
use fsl_semantics::check::{HybridFormula, HybridInterval, LogicOp};
use ix_trace_rs::implements;

pub(super) struct Cell {
    pub(super) low: Rational,
    pub(super) high: Rational,
    pub(super) point: bool,
    pub(super) value: HybridTri,
}

pub(super) type Signal = Vec<Vec<Cell>>;
pub(super) type Spans = Vec<(Rational, Rational)>;

fn zero(resources: &Resources<'_>) -> Result<Rational, Stop> {
    Ok(resources.numbers().from_integer(&Integer::zero())?)
}

fn middle(low: &Rational, high: &Rational, resources: &Resources<'_>) -> Result<Rational, Stop> {
    let numbers = resources.numbers();
    let sum = numbers.rational_arithmetic(RationalArithmetic::Add(low, high))?;
    let half = numbers.ratio(&Integer::one(), &Integer::from(2_i64))?;
    Ok(numbers.rational_arithmetic(RationalArithmetic::Multiply(&sum, &half))?)
}

/// The endpoint points and open cells of a closed finite span.
pub(super) fn partition(
    span: &(Rational, Rational),
    mut cuts: Vec<Rational>,
    resources: &Resources<'_>,
) -> Result<Vec<(Rational, Rational, bool)>, Stop> {
    let numbers = resources.numbers();
    let mut retained = Vec::new();
    for value in cuts {
        resources.poll()?;
        if numbers.compare(&value, &span.0, OrderingOperator::GreaterOrEqual)?
            && numbers.compare(&value, &span.1, OrderingOperator::LessOrEqual)?
        {
            retained.push(value);
        }
    }
    retained.push(numbers.copy_rational(&span.0)?);
    retained.push(numbers.copy_rational(&span.1)?);
    for index in 1..retained.len() {
        let mut at = index;
        while at > 0 && numbers.compare(&retained[at], &retained[at - 1], OrderingOperator::Less)? {
            retained.swap(at, at - 1);
            at -= 1;
        }
    }
    let mut unique = Vec::new();
    for value in retained {
        resources.poll()?;
        let duplicate = match unique.last() {
            Some(previous) => numbers.equal(previous, &value)?,
            None => false,
        };
        if !duplicate {
            unique.push(value);
        }
    }
    let mut result = Vec::new();
    for (index, value) in unique.iter().enumerate() {
        resources.poll()?;
        result.push((
            numbers.copy_rational(value)?,
            numbers.copy_rational(value)?,
            true,
        ));
        if let Some(next) = unique.get(index + 1) {
            if numbers.compare(value, next, OrderingOperator::Less)? {
                result.push((
                    numbers.copy_rational(value)?,
                    numbers.copy_rational(next)?,
                    false,
                ));
            }
        }
    }
    Ok(result)
}

fn at(cells: &[Cell], point: &Rational, resources: &Resources<'_>) -> Result<HybridTri, Stop> {
    for cell in cells {
        resources.poll()?;
        let contains = if cell.point {
            resources.numbers().equal(&cell.low, point)?
        } else {
            resources
                .numbers()
                .compare(&cell.low, point, OrderingOperator::Less)?
                && resources
                    .numbers()
                    .compare(&cell.high, point, OrderingOperator::Greater)?
        };
        if contains {
            return Ok(cell.value);
        }
    }
    Ok(HybridTri::Unknown)
}

fn ends(signal: &[Vec<Cell>], resources: &Resources<'_>) -> Result<Vec<Rational>, Stop> {
    let mut result = Vec::new();
    for cell in signal.iter().flatten() {
        resources.poll()?;
        result.push(resources.numbers().copy_rational(&cell.low)?);
        result.push(resources.numbers().copy_rational(&cell.high)?);
    }
    Ok(result)
}

fn sample(
    low: &Rational,
    high: &Rational,
    point: bool,
    resources: &Resources<'_>,
) -> Result<Rational, Stop> {
    if point {
        Ok(resources.numbers().copy_rational(low)?)
    } else {
        middle(low, high, resources)
    }
}

fn copy_signal(signal: &Signal, resources: &Resources<'_>) -> Result<Signal, Stop> {
    signal
        .iter()
        .map(|segment| {
            segment
                .iter()
                .map(|cell| {
                    Ok(Cell {
                        low: resources.numbers().copy_rational(&cell.low)?,
                        high: resources.numbers().copy_rational(&cell.high)?,
                        point: cell.point,
                        value: cell.value,
                    })
                })
                .collect()
        })
        .collect()
}

fn negated(signal: &Signal, resources: &Resources<'_>) -> Result<Signal, Stop> {
    signal
        .iter()
        .map(|segment| {
            segment
                .iter()
                .map(|cell| {
                    resources.poll()?;
                    Ok(Cell {
                        low: resources.numbers().copy_rational(&cell.low)?,
                        high: resources.numbers().copy_rational(&cell.high)?,
                        point: cell.point,
                        value: interval::not(cell.value),
                    })
                })
                .collect()
        })
        .collect()
}

fn logic(
    left: &Signal,
    right: &Signal,
    spans: &Spans,
    op: LogicOp,
    resources: &Resources<'_>,
) -> Result<Signal, Stop> {
    if spans.is_empty() {
        return Ok(Vec::new());
    }
    spans
        .iter()
        .enumerate()
        .map(|(segment, span)| {
            resources.poll()?;
            let mut cuts = ends(&left[segment..=segment], resources)?;
            cuts.extend(ends(&right[segment..=segment], resources)?);
            partition(span, cuts, resources)?
                .into_iter()
                .map(|(low, high, point)| {
                    resources.poll()?;
                    let here = sample(&low, &high, point, resources)?;
                    Ok(Cell {
                        low,
                        high,
                        point,
                        value: interval::logic(
                            op,
                            at(&left[segment], &here, resources)?,
                            at(&right[segment], &here, resources)?,
                        ),
                    })
                })
                .collect()
        })
        .collect()
}

type WindowBounds = (Option<(Rational, bool)>, Option<(Rational, bool)>);

struct Window<'a> {
    interval: Option<&'a HybridInterval>,
    past: bool,
}

impl Window<'_> {
    fn bounds(&self, origin: &Rational, resources: &Resources<'_>) -> Result<WindowBounds, Stop> {
        let lower = match self.interval {
            Some(window) => resources.numbers().copy_rational(&window.lower)?,
            None => zero(resources)?,
        };
        let lower_open = self.interval.is_some_and(|window| window.lower_open);
        let upper = self.interval.and_then(|window| window.upper.as_ref());
        let upper_open = self.interval.is_some_and(|window| window.upper_open);
        if self.past {
            Ok((
                upper
                    .map(|upper| {
                        resources
                            .numbers()
                            .rational_arithmetic(RationalArithmetic::Subtract(origin, upper))
                            .map(|value| (value, upper_open))
                    })
                    .transpose()?,
                Some((
                    resources
                        .numbers()
                        .rational_arithmetic(RationalArithmetic::Subtract(origin, &lower))?,
                    lower_open,
                )),
            ))
        } else {
            Ok((
                Some((
                    resources
                        .numbers()
                        .rational_arithmetic(RationalArithmetic::Add(origin, &lower))?,
                    lower_open,
                )),
                upper
                    .map(|upper| {
                        resources
                            .numbers()
                            .rational_arithmetic(RationalArithmetic::Add(origin, upper))
                            .map(|value| (value, upper_open))
                    })
                    .transpose()?,
            ))
        }
    }

    fn intersects(
        &self,
        origin: &Rational,
        low: &Rational,
        high: &Rational,
        point: bool,
        resources: &Resources<'_>,
    ) -> Result<bool, Stop> {
        let (start, end) = self.bounds(origin, resources)?;
        // A cell is either a closed point or an open interval. Tied bounds
        // therefore include a point only if both ends include it.
        let (mut low, mut low_open) = (resources.numbers().copy_rational(low)?, !point);
        let (mut high, mut high_open) = (resources.numbers().copy_rational(high)?, !point);
        if let Some((start, open)) = start {
            if resources
                .numbers()
                .compare(&start, &low, OrderingOperator::Greater)?
            {
                low = start;
                low_open = open;
            } else if resources.numbers().equal(&start, &low)? {
                low_open |= open;
            }
        }
        if let Some((end, open)) = end {
            if resources
                .numbers()
                .compare(&end, &high, OrderingOperator::Less)?
            {
                high = end;
                high_open = open;
            } else if resources.numbers().equal(&end, &high)? {
                high_open |= open;
            }
        }
        Ok(resources
            .numbers()
            .compare(&low, &high, OrderingOperator::Less)?
            || (resources.numbers().equal(&low, &high)? && !low_open && !high_open))
    }
}

#[derive(Clone, Copy)]
enum Temporal {
    Unary { universal: bool },
    Until,
}

/// Evaluate one temporal node. Query cells split wherever an operand's end
/// meets either window end. Until additionally retains the prefix from the
/// original query position, excluding its target point.
fn temporal(
    left: &Signal,
    right: &Signal,
    spans: &Spans,
    window: Window<'_>,
    operation: Temporal,
    resources: &Resources<'_>,
) -> Result<Signal, Stop> {
    if spans.is_empty() {
        return Ok(Vec::new());
    }
    let mut base = ends(left, resources)?;
    base.extend(ends(right, resources)?);
    for (low, high) in spans {
        resources.poll()?;
        base.push(resources.numbers().copy_rational(low)?);
        base.push(resources.numbers().copy_rational(high)?);
    }
    let base = partition(
        &(
            resources.numbers().copy_rational(&spans[0].0)?,
            resources
                .numbers()
                .copy_rational(&spans[spans.len() - 1].1)?,
        ),
        base,
        resources,
    )?
    .into_iter()
    .flat_map(|(low, high, _)| [low, high])
    .collect::<Vec<_>>();
    let lower = match window.interval {
        Some(window) => resources.numbers().copy_rational(&window.lower)?,
        None => zero(resources)?,
    };
    let mut cuts = Vec::new();
    for value in &base {
        resources.poll()?;
        cuts.push(resources.numbers().copy_rational(value)?);
    }
    for end in &base {
        resources.poll()?;
        cuts.push(if window.past {
            resources
                .numbers()
                .rational_arithmetic(RationalArithmetic::Add(end, &lower))?
        } else {
            resources
                .numbers()
                .rational_arithmetic(RationalArithmetic::Subtract(end, &lower))?
        });
        if let Some(upper) = window.interval.and_then(|window| window.upper.as_ref()) {
            cuts.push(if window.past {
                resources
                    .numbers()
                    .rational_arithmetic(RationalArithmetic::Add(end, upper))?
            } else {
                resources
                    .numbers()
                    .rational_arithmetic(RationalArithmetic::Subtract(end, upper))?
            });
        }
    }
    let mut result = Vec::with_capacity(spans.len());
    for span in spans {
        resources.poll()?;
        let mut segment_result = Vec::new();
        let mut span_cuts = Vec::new();
        for cut in &cuts {
            resources.poll()?;
            span_cuts.push(resources.numbers().copy_rational(cut)?);
        }
        for (low, high, point) in partition(span, span_cuts, resources)? {
            resources.poll()?;
            let origin = sample(&low, &high, point, resources)?;
            let mut value = match operation {
                Temporal::Unary { universal: true } => HybridTri::True,
                _ => HybridTri::False,
            };
            let mut prefix = HybridTri::True;
            let segments: Box<dyn Iterator<Item = usize>> = if window.past {
                Box::new((0..spans.len()).rev())
            } else {
                Box::new(0..spans.len())
            };
            for segment in segments {
                resources.poll()?;
                let mut points = ends(&left[segment..=segment], resources)?;
                points.extend(ends(&right[segment..=segment], resources)?);
                points.push(resources.numbers().copy_rational(&origin)?);
                let mut pieces = partition(&spans[segment], points, resources)?;
                if window.past {
                    pieces.reverse();
                }
                for (from, to, instant) in pieces {
                    resources.poll()?;
                    let here = sample(&from, &to, instant, resources)?;
                    if (window.past
                        && resources.numbers().compare(
                            &here,
                            &origin,
                            OrderingOperator::Greater,
                        )?)
                        || (!window.past
                            && resources.numbers().compare(
                                &here,
                                &origin,
                                OrderingOperator::Less,
                            )?)
                    {
                        continue;
                    }
                    let p = at(&left[segment], &here, resources)?;
                    let q = at(&right[segment], &here, resources)?;
                    if window.intersects(&origin, &from, &to, instant, resources)? {
                        value = match operation {
                            Temporal::Unary { universal: true } => {
                                interval::logic(LogicOp::And, value, q)
                            }
                            Temporal::Unary { universal: false } => {
                                interval::logic(LogicOp::Or, value, q)
                            }
                            Temporal::Until => {
                                let target = interval::logic(LogicOp::And, q, prefix);
                                let target = if instant {
                                    target
                                } else {
                                    interval::logic(LogicOp::And, target, p)
                                };
                                interval::logic(LogicOp::Or, value, target)
                            }
                        };
                    }
                    prefix = interval::logic(LogicOp::And, prefix, p);
                }
            }
            segment_result.push(Cell {
                low,
                high,
                point,
                value,
            });
        }
        result.push(segment_result);
    }
    Ok(result)
}

enum Task<'a> {
    Enter(&'a HybridFormula),
    Leave(&'a HybridFormula),
}

/// Fold the original temporal formula without building a second AST. Atoms
/// are consumed in the same left-to-right occurrence order as source reads.
#[implements("FSpec-FR-193-AC-14", "FSpec-FR-416-AC-2")]
pub(super) fn evaluate(
    formula: &HybridFormula,
    atoms: &[Signal],
    spans: &Spans,
    resources: &Resources<'_>,
) -> Result<HybridTri, Stop> {
    let mut pending = vec![Task::Enter(formula)];
    let mut values = Vec::new();
    let mut atom = 0;
    while let Some(task) = pending.pop() {
        resources.poll()?;
        match task {
            Task::Enter(formula) => match formula {
                HybridFormula::Holds(_) => {
                    values.push(copy_signal(&atoms[atom], resources)?);
                    atom += 1;
                }
                HybridFormula::Not(value)
                | HybridFormula::Always(_, value)
                | HybridFormula::Eventually(_, value)
                | HybridFormula::Historically(_, value)
                | HybridFormula::Once(_, value) => {
                    pending.push(Task::Leave(formula));
                    pending.push(Task::Enter(value));
                }
                HybridFormula::Logic(_, left, right)
                | HybridFormula::Until(_, left, right)
                | HybridFormula::Release(_, left, right)
                | HybridFormula::Since(_, left, right)
                | HybridFormula::Triggered(_, left, right) => {
                    pending.push(Task::Leave(formula));
                    pending.push(Task::Enter(right));
                    pending.push(Task::Enter(left));
                }
            },
            Task::Leave(formula) => match formula {
                HybridFormula::Holds(_) => unreachable!("atoms have no leave continuation"),
                HybridFormula::Not(_) => {
                    let value = values.pop().expect("not operand");
                    values.push(negated(&value, resources)?);
                }
                HybridFormula::Logic(op, ..) => {
                    let right = values.pop().expect("right signal");
                    let left = values.pop().expect("left signal");
                    values.push(logic(&left, &right, spans, *op, resources)?);
                }
                HybridFormula::Always(window, _)
                | HybridFormula::Eventually(window, _)
                | HybridFormula::Historically(window, _)
                | HybridFormula::Once(window, _) => {
                    let value = values.pop().expect("temporal operand");
                    let past = matches!(
                        formula,
                        HybridFormula::Historically(..) | HybridFormula::Once(..)
                    );
                    let universal = matches!(
                        formula,
                        HybridFormula::Always(..) | HybridFormula::Historically(..)
                    );
                    values.push(temporal(
                        &value,
                        &value,
                        spans,
                        Window {
                            interval: window.as_ref(),
                            past,
                        },
                        Temporal::Unary { universal },
                        resources,
                    )?);
                }
                HybridFormula::Until(window, ..)
                | HybridFormula::Release(window, ..)
                | HybridFormula::Since(window, ..)
                | HybridFormula::Triggered(window, ..) => {
                    let right = values.pop().expect("right temporal signal");
                    let left = values.pop().expect("left temporal signal");
                    let past = matches!(
                        formula,
                        HybridFormula::Since(..) | HybridFormula::Triggered(..)
                    );
                    let dual = matches!(
                        formula,
                        HybridFormula::Release(..) | HybridFormula::Triggered(..)
                    );
                    let (left, right) = if dual {
                        (negated(&left, resources)?, negated(&right, resources)?)
                    } else {
                        (left, right)
                    };
                    let result = temporal(
                        &left,
                        &right,
                        spans,
                        Window {
                            interval: window.as_ref(),
                            past,
                        },
                        Temporal::Until,
                        resources,
                    )?;
                    values.push(if dual {
                        negated(&result, resources)?
                    } else {
                        result
                    });
                }
            },
        }
    }
    let result = values.pop().expect("one original formula result");
    Ok(match (result.first(), spans.first()) {
        (Some(cells), Some((origin, _))) => at(cells, origin, resources)?,
        _ => HybridTri::Unknown,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use fsl_replay_base::test_support::prelude::*;
    use fsl_semantics::check::HybridTerm;
    use ix_trace_rs::trace;

    fn q(value: i64) -> Rational {
        fixture_rational(value, 1)
    }
    fn atom() -> HybridFormula {
        HybridFormula::Holds(HybridTerm::Boolean(true))
    }
    fn window(low: i64, high: i64, upper_open: bool) -> Option<HybridInterval> {
        Some(HybridInterval {
            lower: q(low),
            lower_open: false,
            upper: Some(q(high)),
            upper_open,
            source: None,
        })
    }
    fn piece(low: Rational, high: Rational, point: bool, value: HybridTri) -> Cell {
        Cell {
            low,
            high,
            point,
            value,
        }
    }

    #[trace("FSpec-FR-416-AC-2")]
    #[test]
    fn reply_at_three_belongs_only_to_the_closed_eventually_window() {
        let spans = vec![(q(0), q(3))];
        let signal = vec![vec![
            piece(q(0), q(0), true, HybridTri::False),
            piece(q(0), q(3), false, HybridTri::False),
            piece(q(3), q(3), true, HybridTri::True),
        ]];
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let closed = HybridFormula::Eventually(window(0, 3, false), Box::new(atom()));
        let open = HybridFormula::Eventually(window(0, 3, true), Box::new(atom()));
        assert_eq!(
            evaluate(&closed, core::slice::from_ref(&signal), &spans, &resources).unwrap(),
            HybridTri::True
        );
        assert_eq!(
            evaluate(&open, &[signal], &spans, &resources).unwrap(),
            HybridTri::False
        );
    }

    #[trace("FSpec-FR-193-AC-14")]
    #[test]
    fn braking_zero_implies_a_recent_velocity_below_one_at_each_instant() {
        let spans = vec![(q(0), q(10))];
        let half = fixture_rational(19, 2);
        let zero_at_ten = vec![vec![
            piece(q(0), q(0), true, HybridTri::False),
            piece(q(0), q(10), false, HybridTri::False),
            piece(q(10), q(10), true, HybridTri::True),
        ]];
        let below_one = vec![vec![
            piece(q(0), q(0), true, HybridTri::False),
            piece(q(0), half.fixture_copy(), false, HybridTri::False),
            piece(
                half.fixture_copy(),
                half.fixture_copy(),
                true,
                HybridTri::True,
            ),
            piece(half, q(10), false, HybridTri::True),
            piece(q(10), q(10), true, HybridTri::True),
        ]];
        let formula = HybridFormula::Always(
            window(0, 10, false),
            Box::new(HybridFormula::Logic(
                LogicOp::Implies,
                Box::new(atom()),
                Box::new(HybridFormula::Once(window(0, 2, false), Box::new(atom()))),
            )),
        );
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        assert_eq!(
            evaluate(&formula, &[zero_at_ten, below_one], &spans, &resources).unwrap(),
            HybridTri::True
        );
    }
}
