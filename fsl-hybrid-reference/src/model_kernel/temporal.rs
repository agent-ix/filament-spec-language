// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rational cell evaluation of an original finite flowpipe claim.
//!
//! Flowpipe readings have rational ends. No algebraic root or expanded
//! temporal AST is needed: each raw formula node folds its operands' cells,
//! including separate endpoint cells so open windows retain their meaning.

use super::interval;
use super::resources::{Resources, Stop};
use filament_exact::{Integer, Rational};
use fsl_replay::HybridTri;
use fsl_semantics::check::{HybridFormula, HybridInterval, LogicOp};
use ix_trace_rs::implements;

#[derive(Clone)]
pub(super) struct Cell {
    pub(super) low: Rational,
    pub(super) high: Rational,
    pub(super) point: bool,
    pub(super) value: HybridTri,
}

pub(super) type Signal = Vec<Vec<Cell>>;
pub(super) type Spans = Vec<(Rational, Rational)>;

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

fn middle(low: &Rational, high: &Rational) -> Rational {
    low.add(high)
        .div(&Rational::from_integer(Integer::from(2_i64)))
        .expect("two is nonzero")
}

/// The endpoint points and open cells of a closed finite span.
pub(super) fn partition(
    span: &(Rational, Rational),
    mut cuts: Vec<Rational>,
) -> Vec<(Rational, Rational, bool)> {
    cuts.retain(|value| *value >= span.0 && *value <= span.1);
    cuts.extend([span.0.clone(), span.1.clone()]);
    cuts.sort();
    cuts.dedup();
    let mut result = Vec::new();
    for (index, value) in cuts.iter().enumerate() {
        result.push((value.clone(), value.clone(), true));
        if let Some(next) = cuts.get(index + 1) {
            if value < next {
                result.push((value.clone(), next.clone(), false));
            }
        }
    }
    result
}

fn at(cells: &[Cell], point: &Rational) -> HybridTri {
    cells
        .iter()
        .find(|cell| {
            if cell.point {
                cell.low == *point
            } else {
                cell.low < *point && cell.high > *point
            }
        })
        .map_or(HybridTri::Unknown, |cell| cell.value)
}

fn ends(signal: &Signal) -> Vec<Rational> {
    signal
        .iter()
        .flatten()
        .flat_map(|cell| [cell.low.clone(), cell.high.clone()])
        .collect()
}

fn sample(low: &Rational, high: &Rational, point: bool) -> Rational {
    if point {
        low.clone()
    } else {
        middle(low, high)
    }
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
                        value: interval::not(cell.value),
                        ..cell.clone()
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
    spans
        .iter()
        .enumerate()
        .map(|(segment, span)| {
            let cuts = left[segment]
                .iter()
                .chain(&right[segment])
                .flat_map(|cell| [cell.low.clone(), cell.high.clone()])
                .collect();
            partition(span, cuts)
                .into_iter()
                .map(|(low, high, point)| {
                    resources.poll()?;
                    let here = sample(&low, &high, point);
                    Ok(Cell {
                        low,
                        high,
                        point,
                        value: interval::logic(
                            op,
                            at(&left[segment], &here),
                            at(&right[segment], &here),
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
    fn bounds(&self, origin: &Rational) -> WindowBounds {
        let lower = self
            .interval
            .map_or_else(zero, |window| window.lower.clone());
        let lower_open = self.interval.is_some_and(|window| window.lower_open);
        let upper = self.interval.and_then(|window| window.upper.as_ref());
        let upper_open = self.interval.is_some_and(|window| window.upper_open);
        if self.past {
            (
                upper.map(|upper| (origin.sub(upper), upper_open)),
                Some((origin.sub(&lower), lower_open)),
            )
        } else {
            (
                Some((origin.add(&lower), lower_open)),
                upper.map(|upper| (origin.add(upper), upper_open)),
            )
        }
    }

    fn intersects(&self, origin: &Rational, low: &Rational, high: &Rational, point: bool) -> bool {
        let (start, end) = self.bounds(origin);
        // A cell is either a closed point or an open interval. Tied bounds
        // therefore include a point only if both ends include it.
        let (mut low, mut low_open) = (low.clone(), !point);
        let (mut high, mut high_open) = (high.clone(), !point);
        if let Some((start, open)) = start {
            if start > low {
                low = start;
                low_open = open;
            } else if start == low {
                low_open |= open;
            }
        }
        if let Some((end, open)) = end {
            if end < high {
                high = end;
                high_open = open;
            } else if end == high {
                high_open |= open;
            }
        }
        low < high || (low == high && !low_open && !high_open)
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
    let mut base = ends(left);
    base.extend(ends(right));
    base.extend(
        spans
            .iter()
            .flat_map(|(low, high)| [low.clone(), high.clone()]),
    );
    base.sort();
    base.dedup();
    let mut cuts = base.clone();
    let lower = window
        .interval
        .map_or_else(zero, |window| window.lower.clone());
    for end in &base {
        resources.poll()?;
        cuts.push(if window.past {
            end.add(&lower)
        } else {
            end.sub(&lower)
        });
        if let Some(upper) = window.interval.and_then(|window| window.upper.as_ref()) {
            cuts.push(if window.past {
                end.add(upper)
            } else {
                end.sub(upper)
            });
        }
    }
    let mut result = Vec::with_capacity(spans.len());
    for span in spans {
        let mut segment_result = Vec::new();
        for (low, high, point) in partition(span, cuts.clone()) {
            resources.poll()?;
            let origin = sample(&low, &high, point);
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
                let mut points = left[segment]
                    .iter()
                    .chain(&right[segment])
                    .flat_map(|cell| [cell.low.clone(), cell.high.clone()])
                    .collect::<Vec<_>>();
                points.push(origin.clone());
                let mut pieces = partition(&spans[segment], points);
                if window.past {
                    pieces.reverse();
                }
                for (from, to, instant) in pieces {
                    resources.poll()?;
                    let here = sample(&from, &to, instant);
                    if (window.past && here > origin) || (!window.past && here < origin) {
                        continue;
                    }
                    let p = at(&left[segment], &here);
                    let q = at(&right[segment], &here);
                    if window.intersects(&origin, &from, &to, instant) {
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
                    values.push(atoms[atom].clone());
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
        (Some(cells), Some((origin, _))) => at(cells, origin),
        _ => HybridTri::Unknown,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use fsl_replay::HybridReplayMeter;
    use fsl_semantics::check::HybridTerm;
    use ix_trace_rs::trace;

    fn q(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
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
        let mut meter = HybridReplayMeter {
            work_units: 9,
            consumed: 5,
        };
        let resources = Resources {
            meter: &mut meter,
            cancel: &cancel,
            deadline: None,
        };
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
        assert_eq!(resources.meter.consumed, 5);
    }

    #[trace("FSpec-FR-193-AC-14")]
    #[test]
    fn braking_zero_implies_a_recent_velocity_below_one_at_each_instant() {
        let spans = vec![(q(0), q(10))];
        let half = q(19).div(&q(2)).unwrap();
        let zero_at_ten = vec![vec![
            piece(q(0), q(0), true, HybridTri::False),
            piece(q(0), q(10), false, HybridTri::False),
            piece(q(10), q(10), true, HybridTri::True),
        ]];
        let below_one = vec![vec![
            piece(q(0), q(0), true, HybridTri::False),
            piece(q(0), half.clone(), false, HybridTri::False),
            piece(half.clone(), half.clone(), true, HybridTri::True),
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
        let mut meter = HybridReplayMeter {
            work_units: 8,
            consumed: 7,
        };
        let resources = Resources {
            meter: &mut meter,
            cancel: &cancel,
            deadline: None,
        };
        assert_eq!(
            evaluate(&formula, &[zero_at_ten, below_one], &spans, &resources).unwrap(),
            HybridTri::True
        );
        assert_eq!(resources.meter.consumed, 7);
    }
}
