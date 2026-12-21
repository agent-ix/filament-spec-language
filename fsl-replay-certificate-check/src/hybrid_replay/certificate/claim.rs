// SPDX-License-Identifier: AGPL-3.0-or-later
//! A claim read over a set of box readings (FSpec FR-652 "Reading the
//! claim"): each claim atom's three-valued reading over a box, the per-instant
//! meet of the readings holding at an instant, and FR-416's pointwise meaning
//! lifted to three values by [`Timeline`].
//!
//! A reading's box is extended to `[variables, activation variables,
//! captures]`, so an activation variable and a capture read as ordinary
//! variables of the extended box.

use std::cmp::Ordering;

use filament_exact::Rational;
use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;
use fsl_semantics::check::{CheckedHybridClaim, CompareOp, HybridActivation};
use ix_trace_rs::implements;

use super::super::counterexample::TermLocus;
use super::super::exact::{signal_of, Converter, Formula};
use super::super::expand::{result_kind, Exp, ResultKind};
use super::super::interval::{Interval, Tri};
use super::super::poly::one;
use super::super::real::ExactReal;
use super::super::signal::{partition, Piece, Signal, Span, Timeline};
use super::super::trace::zero;
use super::super::{HybridCheck, HybridReplayRefusal, UndefinedCause};
use super::machine::{copy_box, Bx, Def, Machine, Stop, Undefined};

pub(super) struct ClaimEval {
    pub(super) formula: Formula,
    /// The claim's atoms in the extended layout.
    pub(super) atoms: Vec<Exp>,
    /// The `on each` guard, in the extended layout.
    pub(super) guard: Option<Exp>,
    pub(super) captures: Vec<(Exp, ResultKind)>,
    pub(super) n: usize,
    pub(super) each: bool,
}

/// What an activation's captures read as.
pub(super) struct Ctx {
    /// The activation variables, then the captures.
    pub(super) tail: Vec<Interval>,
}

pub(super) enum CapStatus {
    Ok,
    /// Some capture is not definitely defined or not definitely in range.
    Maybe,
    /// A capture is definitely without value or outside its range.
    Undefined(Undefined),
}

/// One reading of the claim's atoms over a box, holding at the instants
/// `lo` to `hi` (no upper end: every later instant) of a segment.
pub(super) struct Reading {
    /// The certificate's step the reading is over, in list order.
    pub(super) step: usize,
    /// The timeline segment the reading belongs to.
    pub(super) segment: usize,
    pub(super) lo: Rational,
    pub(super) hi: Option<Rational>,
    /// Whether `hi` is part of this reading. At a certified mandatory jump,
    /// the post-jump reading owns the shared model-time endpoint.
    pub(super) hi_closed: bool,
    pub(super) vals: Vec<(Tri, Def)>,
}

fn rewrite(
    exp: &Exp,
    n: usize,
    boolean: &[bool],
    meter: &HybridCheck<'_>,
) -> Result<Exp, HybridReplayRefusal> {
    exp.map_reads(
        &|read| {
            Ok(match read {
                Exp::Activation(i) => Some(Exp::Variable(n + i)),
                Exp::Capture(j) => Some(if boolean.get(*j).copied().unwrap_or(false) {
                    Exp::Compare(
                        CompareOp::Eq,
                        Box::new(Exp::Variable(2 * n + j)),
                        Box::new(Exp::Number(one())),
                    )
                } else {
                    Exp::Variable(2 * n + j)
                }),
                _ => None,
            })
        },
        meter,
    )
}

impl ClaimEval {
    pub(super) fn build(
        machine: &mut Machine<'_, '_>,
        claim: &CheckedHybridClaim,
        n: usize,
    ) -> Result<Self, Stop> {
        let meter = machine.meter();
        let mut converter = Converter::new(&mut machine.expander, meter);
        let (formula, _) = converter.convert(&claim.formula)?;
        let raw_atoms = converter.into_atoms();
        let mut kinds: Vec<ResultKind> = Vec::new();
        meter.growth(&mut kinds, claim.captures.len())?;
        for capture in &claim.captures {
            kinds.push(result_kind(&capture.ty, meter)?.unwrap_or(ResultKind::Boolean));
        }
        let boolean: Vec<bool> = kinds
            .iter()
            .map(|kind| matches!(kind, ResultKind::Boolean))
            .collect();
        let mut atoms = Vec::new();
        meter.growth(&mut atoms, raw_atoms.len())?;
        for atom in &raw_atoms {
            atoms.push(rewrite(atom, n, &boolean, meter)?);
        }
        let mut captures = Vec::new();
        for (capture, kind) in claim.captures.iter().zip(kinds) {
            let init = machine.expand(&capture.value)?;
            captures.push((rewrite(&init, n, &boolean, meter)?, kind));
        }
        let (guard, each) = match &claim.activation {
            HybridActivation::Origin => (None, false),
            HybridActivation::Each { guard, .. } => {
                let guard = match guard {
                    Some(term) => Some(rewrite(&machine.expand(term)?, n, &boolean, meter)?),
                    None => None,
                };
                (guard, true)
            }
        };
        Ok(Self {
            formula,
            atoms,
            guard,
            captures,
            n,
            each,
        })
    }

    /// The captures of an activation at `state` with activation variables
    /// `activation`.
    pub(super) fn context(
        &self,
        machine: &mut Machine<'_, '_>,
        state: &Bx,
        activation: &Bx,
    ) -> Result<(Ctx, CapStatus), Stop> {
        let n = self.n;
        let meter = machine.meter();
        let mut tail: Vec<Interval> = copy_box(activation, meter)?;
        meter.growth(&mut tail, self.captures.len())?;
        tail.extend(std::iter::repeat_with(Interval::whole).take(self.captures.len()));
        let mut status = CapStatus::Ok;
        for (j, (init, kind)) in self.captures.iter().enumerate() {
            let ext = Self::ext(state, &tail, meter)?;
            match machine.defined(init, &ext)? {
                Def::No(undefined) => return Ok((Ctx { tail }, CapStatus::Undefined(undefined))),
                Def::Maybe => status = CapStatus::Maybe,
                Def::Yes => {}
            }
            match kind {
                ResultKind::Boolean => {
                    tail[n + j] = match machine.tri(init, &ext)? {
                        Tri::True => Interval::point(one(), meter)?,
                        Tri::False => Interval::point(zero(), meter)?,
                        Tri::Unknown => Interval {
                            lower: Some(zero()),
                            upper: Some(one()),
                        },
                    };
                }
                ResultKind::Number(range) => {
                    let value = machine.num(init, &ext)?;
                    let below = match (&range.lower, &value.upper) {
                        (Some(l), Some(u)) => meter.compare(u, l)? == Ordering::Less,
                        _ => false,
                    };
                    let above = match (&range.upper, &value.lower) {
                        (Some(u), Some(l)) => meter.compare(l, u)? == Ordering::Greater,
                        _ => false,
                    };
                    if below || above {
                        return Ok((
                            Ctx { tail },
                            CapStatus::Undefined(Undefined {
                                locus: TermLocus::default(),
                                cause: UndefinedCause::OutsideCaptureRange { capture: j },
                            }),
                        ));
                    }
                    let low_inside = match (&range.lower, &value.lower) {
                        (None, _) => true,
                        (Some(l), Some(v)) => meter.compare(v, l)? != Ordering::Less,
                        (Some(_), None) => false,
                    };
                    let high_inside = match (&range.upper, &value.upper) {
                        (None, _) => true,
                        (Some(u), Some(v)) => meter.compare(v, u)? != Ordering::Greater,
                        (Some(_), None) => false,
                    };
                    let inside = low_inside && high_inside;
                    if !inside && matches!(status, CapStatus::Ok) {
                        status = CapStatus::Maybe;
                    }
                    tail[n + j] = value;
                }
            }
        }
        Ok((Ctx { tail }, status))
    }

    pub(super) fn ext(
        state: &Bx,
        tail: &[Interval],
        meter: &HybridCheck<'_>,
    ) -> Result<Bx, HybridReplayRefusal> {
        let mut ext = Vec::new();
        meter.growth(&mut ext, state.len() + tail.len())?;
        for interval in state.iter().chain(tail) {
            ext.push(interval.copy(meter)?);
        }
        Ok(ext)
    }

    /// Every atom's reading over `state` in `ctx`.
    pub(super) fn atoms_over(
        &self,
        machine: &mut Machine<'_, '_>,
        state: &Bx,
        ctx: &Ctx,
    ) -> Result<Vec<(Tri, Def)>, Stop> {
        let ext = Self::ext(state, &ctx.tail, machine.meter())?;
        let mut readings = Vec::new();
        machine.meter().growth(&mut readings, self.atoms.len())?;
        for atom in &self.atoms {
            readings.push(machine.reading(atom, &ext)?);
        }
        Ok(readings)
    }

    /// The claim's value at the first position of segment `origin`'s start,
    /// over the readings `include` selects.
    pub(super) fn value(
        &self,
        readings: &[Reading],
        include: &[usize],
        spans: &[Span],
        tail: Option<ExactReal>,
        meter: &HybridCheck<'_>,
    ) -> Result<(Timeline, Vec<Signal>, Tri), HybridReplayRefusal> {
        let mut copied = Vec::new();
        meter.growth(&mut copied, spans.len())?;
        for span in spans {
            copied.push(span.copy(meter)?);
        }
        let timeline = Timeline {
            spans: copied,
            tail,
        };
        let signals = self.signals(readings, include, spans, meter)?;
        let signal = signal_of(&self.formula, &signals, &timeline, meter)?;
        let value = timeline.at_origin(&signal, meter)?;
        Ok((timeline, signals, value))
    }

    /// The signal of each atom: at every instant of a segment the meet of
    /// the readings of the segment holding there.
    #[implements("FSpec-FR-652-AC-14")]
    pub(super) fn signals(
        &self,
        readings: &[Reading],
        include: &[usize],
        spans: &[Span],
        meter: &HybridCheck<'_>,
    ) -> Result<Vec<Signal>, HybridReplayRefusal> {
        let mut signals = Vec::with_capacity(self.atoms.len());
        for atom in 0..self.atoms.len() {
            let mut signal = Vec::with_capacity(spans.len());
            for (segment, span) in spans.iter().enumerate() {
                let here: Vec<&Reading> = include
                    .iter()
                    .map(|&i| &readings[i])
                    .filter(|reading| reading.segment == segment)
                    .collect();
                let mut points: Vec<ExactReal> = Vec::new();
                for reading in &here {
                    points.push(meter.copy(&reading.lo)?.into());
                    if let Some(hi) = &reading.hi {
                        points.push(meter.copy(hi)?.into());
                    }
                }
                let mut pieces = Vec::new();
                for (low, high, point) in partition(span, points, meter)? {
                    let at: Rational = match (point, low.as_rational()) {
                        (true, Some(exact)) => meter.copy(exact)?,
                        _ => low.between(&high, meter)?,
                    };
                    let mut all: Vec<Tri> = Vec::new();
                    for reading in &here {
                        let from = meter.compare(&reading.lo, &at)? != Ordering::Greater;
                        let until = match &reading.hi {
                            None => true,
                            Some(hi) => match meter.compare(&at, hi)? {
                                Ordering::Less => true,
                                Ordering::Equal => reading.hi_closed,
                                Ordering::Greater => false,
                            },
                        };
                        if from && until {
                            all.push(reading.vals[atom].0);
                        }
                    }
                    let value = if all.is_empty() {
                        Tri::Unknown
                    } else {
                        if all.iter().all(|v| *v == Tri::True) {
                            Tri::True
                        } else if all.iter().all(|v| *v == Tri::False) {
                            Tri::False
                        } else {
                            Tri::Unknown
                        }
                    };
                    pieces.push(Piece {
                        low,
                        high,
                        point,
                        value,
                    });
                }
                signal.push(pieces);
            }
            signals.push(signal);
        }
        Ok(signals)
    }
}

/// The span `[low, high]`.
pub(super) fn span(
    low: &Rational,
    high: &Rational,
    meter: &HybridCheck<'_>,
) -> Result<Span, HybridReplayRefusal> {
    Ok(Span {
        low: meter.copy(low)?.into(),
        high: meter.copy(high)?.into(),
        high_closed: true,
    })
}

impl ClaimEval {
    /// The formula's signal over the readings `include` selects.
    pub(super) fn formula_signal(
        &self,
        readings: &[Reading],
        include: &[usize],
        spans: &[Span],
        tail: Option<ExactReal>,
        meter: &HybridCheck<'_>,
    ) -> Result<(Timeline, Signal), HybridReplayRefusal> {
        let mut copied = Vec::new();
        meter.growth(&mut copied, spans.len())?;
        for span in spans {
            copied.push(span.copy(meter)?);
        }
        let timeline = Timeline {
            spans: copied,
            tail,
        };
        let signals = self.signals(readings, include, spans, meter)?;
        let signal = signal_of(&self.formula, &signals, &timeline, meter)?;
        Ok((timeline, signal))
    }
}
