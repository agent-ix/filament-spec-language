// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-450 "Exact replay": an `on each` claim under `model-time` whose
//! captures or atoms read the activation position's state. The activation
//! instant `tau` is a second real variable: along a pair of dwells (the
//! activation's and the one an atom is read in) every activation-state read,
//! capture and atom is a rational function of `(tau, t)`. The activation
//! instants of a dwell are cut at the roots of the projection onto `tau` of
//! every polynomial an evaluation of an obligation reads, so the obligation's
//! truth, and the instants at which an expression has no value, are constant
//! over each open cell and are read at one rational sample of it; each
//! cut is read at the cut itself, a rational one directly and an algebraic
//! one through the section `t = tau` ([`super::super::section::Section`]):
//! the cells of an atom along a dwell are cut at the roots of the resultant
//! with `tau`'s polynomial of every polynomial read, and each polynomial's
//! sign is read at a point `(tau, x)` of the plane by a Sturm-Tarski query. The cuts are found by the same
//! lazy fixpoint as the quantifier elimination of [`super::super::section`]:
//! a cell is evaluated, the polynomials the evaluation read are projected,
//! and the roots found cut the dwell until a pass finds none.
//!
//! Nested windows cut a second kind of critical value: where two root curves
//! of atoms are a window width apart, a region of positions a universal window
//! fits in appears or vanishes. Every polynomial the evaluation reads is also
//! read shifted by each difference of the window offsets, so the projection
//! holds their resultants.
//!
//! Counting: the check counts a visit before every pass of the fixpoint,
//! every sample of `tau`, every capture read and every segment read
//! bivariately; every arithmetic step runs under the coefficient cap and
//! polls the caller's cancellation and deadline.
use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;
use std::cmp::Ordering;

use filament_exact::Rational;
use ix_trace_rs::implements;

use super::super::eval::{
    ceiling_bound, cells, cells_of, eval_in, floor_bound, Algebra, Bi, Constant, Env, Ev, Evaluate,
    Probe,
};
use super::super::expand::{result_kind, Exp, ResultKind};
use super::super::interval::Tri;
use super::super::poly::{one, Poly};
use super::super::poly2::{eliminate, projection, stationary, Poly2};
use super::super::real::ExactReal;
use super::super::section::{Sample, Section};
use super::super::signal::{partition, Span, Timeline};
use super::super::trace::zero;
use super::super::{ExactGap, ExpressionSite, HybridCheck, HybridReplayRefusal};
use super::{
    Claim, ClaimSegment, ExpressionLocus, Formula, Period, Record, Records, UndefinedCause,
};

/// The activation instants of an `on each` claim read by activation state.
pub(super) struct Obligations {
    /// The last activation instant decided on a lasso: the obligation
    /// activated later than it agrees with the one a period earlier. `None`
    /// on a finite trace, every activation instant of which is decided.
    pub(super) until: Option<Rational>,
}

/// The point `(tau, t)` of the plane: the activation instant and the
/// instant an expression is read at.
struct Instant<'a> {
    tau: &'a Rational,
    t: &'a ExactReal,
}

impl Probe<Bi> for Instant<'_> {
    fn sign(&self, poly: &Poly2, meter: &HybridCheck<'_>) -> Result<Ordering, HybridReplayRefusal> {
        self.t.sign_of(&poly.at_t(self.tau, meter)?, meter)
    }
}

/// The point `(tau, x)` of the plane at the activation instant `tau` of the
/// section the polynomials are read through, a real algebraic number.
struct SectionAt<'a, 'u, 'm> {
    section: &'a Section<'u, 'm>,
    at: &'a Sample,
}

impl Probe<Bi> for SectionAt<'_, '_, '_> {
    fn sign(
        &self,
        poly: &Poly2,
        _meter: &HybridCheck<'_>,
    ) -> Result<Ordering, HybridReplayRefusal> {
        self.section.sign_of(poly, self.at)
    }
}

/// The atoms read along a dwell at an algebraic activation instant: each
/// polynomial in `(tau, x)` a decision reads is split at the roots of its
/// resultant with `tau`'s polynomial, which hold its roots in `x` at `tau`.
struct Atoms<'a, 'u, 'm> {
    section: &'a Section<'u, 'm>,
    tau: &'a ExactReal,
    minimal: &'a Poly,
    atoms: &'a [Exp],
    env: &'a Env<'a, Bi>,
    /// Every polynomial read, and each one's resultant with `tau`'s
    /// polynomial.
    read: Vec<Poly2>,
    eliminated: Vec<Poly>,
}

impl Evaluate for Atoms<'_, '_, '_> {
    fn at(&mut self, at: &ExactReal) -> Result<(Vec<Ev>, Vec<Poly>), HybridReplayRefusal> {
        self.section.visit()?;
        let meter = self.section.meter();
        let sample = Sample::of(at);
        let probe = SectionAt {
            section: self.section,
            at: &sample,
        };
        let mut decisions: Vec<Poly2> = Vec::new();
        let mut values = Vec::with_capacity(self.atoms.len());
        for atom in self.atoms {
            let value = eval_in::<Bi, _>(atom, self.env, &probe, &mut decisions, meter)?;
            values.push(match value {
                Ev::Boolean(value) => Ev::Boolean(value),
                Ev::Undefined { locus, cause } => Ev::Undefined { locus, cause },
                Ev::Number(_) => return Err(ExactGap::IllKindedTerm.into()),
            });
        }
        let mut splits: Vec<Poly> = Vec::new();
        for decision in decisions {
            let known = self.read.iter().position(|known| *known == decision);
            let eliminated = match known {
                Some(index) => self.eliminated[index].clone(),
                None => {
                    let eliminated = if decision.degree().is_some_and(|degree| degree > 0) {
                        // `tau`'s polynomial is square-free, not irreducible:
                        // a factor it shares with every coefficient of the
                        // decision makes the resultant vanish. If `tau` is a
                        // root of that factor the decision vanishes at `tau`
                        // for every `x` and has no roots there; else `tau` is
                        // a root of the cofactor, which shares none.
                        let mut content = Poly::zero();
                        for c in decision.coefficients() {
                            content = content.gcd(c, meter)?;
                        }
                        let shared = self.minimal.gcd(&content, meter)?;
                        if shared.degree().is_some_and(|degree| degree > 0) {
                            if self.tau.sign_of(&shared, meter)? == Ordering::Equal {
                                Poly::zero()
                            } else {
                                eliminate(
                                    &self.minimal.exact_div(&shared, meter)?,
                                    &decision,
                                    meter,
                                )?
                            }
                        } else {
                            eliminate(self.minimal, &decision, meter)?
                        }
                    } else {
                        Poly::zero()
                    };
                    self.read.push(decision);
                    self.eliminated.push(eliminated.clone());
                    eliminated
                }
            };
            if eliminated.degree().is_some_and(|degree| degree > 0) && !splits.contains(&eliminated)
            {
                splits.push(eliminated);
            }
        }
        Ok((values, splits))
    }
}

/// The past reach of `formula` (FR-450 "Exact replay"): how far back from
/// an activation instant it reads, a past operator with upper bound `b`
/// adding `b`, an unbounded one with lower bound `a` adding `a + period`,
/// a future operator nothing, nested operators adding up.
#[implements("FR-356-AC-5")]
fn past_reach(
    formula: &Formula,
    period: &Rational,
    meter: &HybridCheck<'_>,
) -> Result<Rational, HybridReplayRefusal> {
    let mut done: Vec<Rational> = Vec::new();
    for node in formula.post_order() {
        let value = match node {
            Formula::Atom(_) => zero(),
            Formula::Not(_) => done.pop().expect("an operand"),
            Formula::Logic(..) => {
                let (b, a) = (done.pop().expect("right"), done.pop().expect("left"));
                a.max(b)
            }
            Formula::Unary { window, past, .. } => {
                let inner = done.pop().expect("an operand");
                if *past {
                    let reach = bound(window.upper.as_ref(), &window.lower, period, meter)?;
                    meter.add(&reach, &inner)?
                } else {
                    inner
                }
            }
            Formula::Binary { window, past, .. } => {
                let (right, left) = (done.pop().expect("right"), done.pop().expect("left"));
                let inner = left.max(right);
                if *past {
                    let reach = bound(window.upper.as_ref(), &window.lower, period, meter)?;
                    meter.add(&reach, &inner)?
                } else {
                    inner
                }
            }
        };
        done.push(value);
    }
    Ok(done.pop().expect("the root's reach"))
}

fn bound(
    upper: Option<&Rational>,
    lower: &Rational,
    period: &Rational,
    meter: &HybridCheck<'_>,
) -> Result<Rational, HybridReplayRefusal> {
    match upper {
        Some(upper) => Ok(upper.clone()),
        None => meter.add(lower, period),
    }
}

/// The last activation instant of a lasso replay decides: `onset` plus
/// `1 + ceil(R / P)` periods, `R` the past reach and `P` the period. The
/// ceiling is taken one charged period at a time.
pub(super) fn decided_until(
    formula: &Formula,
    period: &Period,
    meter: &HybridCheck<'_>,
) -> Result<Rational, HybridReplayRefusal> {
    if period.period <= zero() {
        return Ok(period.onset.clone());
    }
    let reach = past_reach(formula, &period.period, meter)?;
    let mut covered = zero();
    let mut periods = one();
    while covered < reach {
        meter.visit()?;
        covered = meter.add(&covered, &period.period)?;
        periods = meter.add(&periods, &one())?;
    }
    meter.add(&period.onset, &meter.mul(&period.period, &periods)?)
}

/// The clock offsets `c` at which an atom's change of truth, read through
/// `formula`'s windows, meets the activation instant `tau`: `tau + c`.
#[implements("FR-356-AC-5")]
fn offsets(
    formula: &Formula,
    meter: &HybridCheck<'_>,
) -> Result<Vec<Rational>, HybridReplayRefusal> {
    let shifted = |inner: Vec<Rational>,
                   window: &super::Window,
                   past: bool|
     -> Result<Vec<Rational>, HybridReplayRefusal> {
        let mut out = inner.clone();
        let ends = std::iter::once(&window.lower).chain(window.upper.as_ref());
        for end in ends {
            for offset in &inner {
                out.push(if past {
                    meter.sub(offset, end)?
                } else {
                    meter.add(offset, end)?
                });
            }
        }
        Ok(out)
    };
    let mut done: Vec<Vec<Rational>> = Vec::new();
    for node in formula.post_order() {
        let value = match node {
            Formula::Atom(_) => vec![zero()],
            Formula::Not(_) => done.pop().expect("an operand"),
            Formula::Logic(..) => {
                let b = done.pop().expect("right");
                let mut out = done.pop().expect("left");
                out.extend(b);
                out
            }
            Formula::Unary { window, past, .. } => {
                shifted(done.pop().expect("an operand"), window, *past)?
            }
            Formula::Binary { window, past, .. } => {
                let b = done.pop().expect("right");
                let mut inner = done.pop().expect("left");
                inner.extend(b);
                shifted(inner, window, *past)?
            }
        };
        done.push(value);
    }
    let mut out = done.pop().expect("the root's offsets");
    out.sort();
    out.dedup();
    Ok(out)
}

/// What one cell of activation instants decides.
#[derive(Clone)]
struct Outcome {
    /// The obligation's truth.
    value: Tri,
    /// The earliest expression with no value.
    record: Option<Record>,
}

/// One cell of a dwell's activation instants: the instant `low` when
/// `point`, else the open interval `(low, high)`.
type Cell = (ExactReal, ExactReal, bool);

/// Whether `list` holds a real equal to `value`.
fn holds_real(
    list: &[ExactReal],
    value: &ExactReal,
    meter: &HybridCheck<'_>,
) -> Result<bool, HybridReplayRefusal> {
    for known in list {
        if known.compare(value, meter)? == Ordering::Equal {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether `a` and `b` are the same cell.
fn same_cell(a: &Cell, b: &Cell, meter: &HybridCheck<'_>) -> Result<bool, HybridReplayRefusal> {
    Ok(a.2 == b.2
        && a.0.compare(&b.0, meter)? == Ordering::Equal
        && a.1.compare(&b.1, meter)? == Ordering::Equal)
}

/// What placing an expression with no value over a cell settles.
enum Over {
    /// The earliest expression with no value over the cell.
    Record(Option<Box<Record>>),
    /// The polynomials in `tau` whose roots cut the cell first.
    Cuts(Vec<Poly>),
}

/// The activation instant an open cell was read at, and the polynomials the
/// reading held.
type Reading = Option<(Rational, Vec<Poly2>)>;

/// A polynomial of the dwell's solution as a polynomial in `x`, the instant
/// an atom is read at.
fn in_x(poly: &Poly) -> Poly2 {
    Poly2::new(
        poly.coefficients()
            .iter()
            .cloned()
            .map(Poly::constant)
            .collect(),
    )
}

/// The activation instants of `segment`, cut at `until`.
fn activations(
    segment: &ClaimSegment,
    until: Option<&Rational>,
    meter: &HybridCheck<'_>,
) -> Result<Option<Span>, HybridReplayRefusal> {
    let Some(until) = until else {
        return Ok(Some(segment.span.clone()));
    };
    let until: ExactReal = until.clone().into();
    if segment.span.low.compare(&until, meter)? == Ordering::Greater {
        return Ok(None);
    }
    let high = segment.span.high.compare(&until, meter)?;
    if high == Ordering::Greater || (high == Ordering::Equal && !segment.span.high_closed) {
        return Ok(Some(Span {
            low: segment.span.low.clone(),
            high: until,
            high_closed: true,
        }));
    }
    Ok(Some(segment.span.clone()))
}

/// The obligations' expressions read at the activation position, and the
/// lines the projection is taken with.
struct Decider<'a, 'c> {
    claim: &'a Claim<'c>,
    segments: &'a [ClaimSegment],
    timeline: &'a Timeline,
    /// Each capture, in terms of the activation position's state.
    captures: Vec<Exp>,
    /// Each atom with its captures replaced by their expressions.
    atoms: Vec<Exp>,
    /// The nonzero differences of the window offsets: the distances at
    /// which two root curves of atoms, read through nested windows, change
    /// the truth of an obligation (a region of positions that a universal
    /// window fits in appears or vanishes where two roots are a window
    /// width apart).
    shifts: Vec<Rational>,
    /// `x - tau - c` for each window offset `c`, and `x - s` for each end
    /// `s` of a segment: where an atom's change of truth can meet the
    /// instant `tau` reads, or a dwell's end.
    lines: Vec<Poly2>,
}

impl<'a, 'c> Decider<'a, 'c> {
    fn new(
        claim: &'a Claim<'c>,
        segments: &'a [ClaimSegment],
        timeline: &'a Timeline,
        meter: &HybridCheck<'_>,
    ) -> Result<Self, HybridReplayRefusal> {
        let mut captures: Vec<Exp> = Vec::with_capacity(claim.captures.len());
        for capture in &claim.captures {
            let inlined = capture.map_reads(&|read| match read {
                Exp::Variable(i) => Some(Exp::Activation(*i)),
                Exp::Capture(i) => captures.get(*i).cloned(),
                _ => None,
            });
            captures.push(inlined);
        }
        let atoms = claim
            .atoms
            .iter()
            .map(|atom| {
                atom.map_reads(&|read| match read {
                    Exp::Capture(i) => captures.get(*i).cloned(),
                    _ => None,
                })
            })
            .collect();
        let line = |constant: Poly| Poly2::new(vec![constant, Poly::constant(one())]);
        let window_offsets = offsets(&claim.formula, meter)?;
        let mut shifts: Vec<Rational> = Vec::new();
        for a in &window_offsets {
            for b in &window_offsets {
                let difference = meter.sub(a, b)?;
                if difference != zero() && !shifts.contains(&difference) {
                    shifts.push(difference);
                }
            }
        }
        let minus_one = meter.neg(&one())?;
        let mut lines: Vec<Poly2> = Vec::with_capacity(window_offsets.len());
        for c in &window_offsets {
            lines.push(line(Poly::new(vec![meter.neg(c)?, minus_one.clone()])));
        }
        for segment in segments {
            for end in [&segment.span.low, &segment.span.high] {
                if let Some(end) = end.as_rational() {
                    let end = line(Poly::constant(meter.neg(end)?));
                    if !lines.contains(&end) {
                        lines.push(end);
                    }
                }
            }
        }
        Ok(Self {
            claim,
            segments,
            timeline,
            captures,
            atoms,
            shifts,
            lines,
        })
    }

    /// The polynomials in `tau` whose roots bound the cells the obligation
    /// activated at `tau` has one truth and one record over: the projection
    /// of every polynomial in `(tau, t)` the obligation's expressions read
    /// at the cell of `tau`, with the lines of [`Self::lines`].
    fn reads(
        &self,
        segment: &ClaimSegment,
        tau: &Rational,
        state: &[Poly],
        captures: Option<&[Constant]>,
        meter: &HybridCheck<'_>,
    ) -> Result<(Vec<Poly>, Vec<Poly2>), HybridReplayRefusal> {
        let mut read: Vec<Poly2> = Vec::new();
        let activation: Vec<Poly2> = segment
            .values
            .iter()
            .cloned()
            .map(Poly2::constant)
            .collect();
        let origin: ExactReal = zero().into();
        let here = Instant { tau, t: &origin };
        let env = Env::<Bi> {
            variables: &activation,
            captures: &[],
            activation: &activation,
        };
        if let Some(guard) = &self.claim.guard {
            eval_in::<Bi, _>(guard, &env, &here, &mut read, meter)?;
        }
        for (index, capture) in self.captures.iter().enumerate() {
            meter.visit()?;
            let Ev::Number(value) = eval_in::<Bi, _>(capture, &env, &here, &mut read, meter)?
            else {
                continue;
            };
            let range = self
                .claim
                .claim
                .captures
                .get(index)
                .and_then(|c| result_kind(&c.ty));
            if let Some(ResultKind::Number(range)) = range {
                if let Some(lower) = &range.lower {
                    let end = Bi::sub(&value, &Bi::constant(lower), meter)?;
                    read.push(Bi::sign_poly(&end, meter)?);
                }
                if let Some(upper) = &range.upper {
                    let end = Bi::sub(&Bi::constant(upper), &value, meter)?;
                    read.push(Bi::sign_poly(&end, meter)?);
                }
            }
        }
        if let Some(captures) = captures {
            for k in self.segments {
                meter.visit()?;
                let found = cells(
                    &self.claim.atoms,
                    &Env {
                        variables: &k.values,
                        captures,
                        activation: state,
                    },
                    &k.span.low,
                    &k.span.high,
                    k.span.high_closed,
                    meter,
                )?;
                let variables: Vec<Poly2> = k.values.iter().map(in_x).collect();
                let env = Env::<Bi> {
                    variables: &variables,
                    captures: &[],
                    activation: &activation,
                };
                for cell in found {
                    let t = if cell.point {
                        cell.low.clone()
                    } else {
                        ExactReal::Rational(cell.low.between(&cell.high, meter)?)
                    };
                    meter.poll()?;
                    let at = Instant { tau, t: &t };
                    for atom in &self.atoms {
                        eval_in::<Bi, _>(atom, &env, &at, &mut read, meter)?;
                    }
                }
            }
        }
        self.project(read, meter)
    }

    /// The projection onto `tau` of `read` and the lines, with the shifted
    /// copies of `read`, and the polynomials `read` held.
    fn project(
        &self,
        read: Vec<Poly2>,
        meter: &HybridCheck<'_>,
    ) -> Result<(Vec<Poly>, Vec<Poly2>), HybridReplayRefusal> {
        let mut set = self.lines.clone();
        let mut fresh: Vec<Poly2> = Vec::new();
        let mut held: Vec<Poly2> = Vec::new();
        for poly in read {
            if held.contains(&poly) {
                continue;
            }
            held.push(poly.clone());
            if !set.contains(&poly) {
                fresh.push(poly);
            }
        }
        // The shifted copies are of the polynomials read, never of the
        // lines: a shifted line is a line already present.
        let mut moved: Vec<Poly2> = Vec::new();
        for poly in fresh
            .iter()
            .filter(|poly| poly.degree().is_some_and(|degree| degree > 0))
        {
            for shift in &self.shifts {
                moved.push(poly.shifted(shift, meter)?);
            }
        }
        set.extend(fresh);
        for poly in moved {
            if !set.contains(&poly) {
                set.push(poly);
            }
        }
        Ok((projection(&set, meter)?, held))
    }

    /// The obligation activated at `tau` in `segment` (position `j`), its
    /// truth and earliest expression with no value, and the polynomials in
    /// `tau` that bound the cell it is read in.
    fn at(
        &self,
        j: usize,
        segment: &ClaimSegment,
        tau: &Rational,
        meter: &HybridCheck<'_>,
    ) -> Result<(Outcome, Vec<Poly>, Vec<Poly2>), HybridReplayRefusal> {
        let at: ExactReal = tau.clone().into();
        let state: Vec<Poly> = segment
            .values
            .iter()
            .map(|p| Ok(Poly::constant(p.eval(tau, meter)?)))
            .collect::<Result<_, HybridReplayRefusal>>()?;
        let here = ClaimSegment {
            span: Span {
                low: at.clone(),
                high: at.clone(),
                high_closed: true,
            },
            values: state.clone(),
            segment: segment.segment,
            state: segment.state,
            time: None,
        };
        let mut records = Records::default();
        // The guard precedes the captures and cannot read them: a capture
        // is evaluated only where the guard does not fail.
        let guard = match &self.claim.guard {
            None => Tri::True,
            Some(guard) => self.claim.point_truth(
                guard,
                &here,
                &[],
                &state,
                &mut records,
                ExpressionSite::Activation,
                meter,
            )?,
        };
        let mut value = Tri::True;
        let mut captures = None;
        if guard != Tri::False {
            captures = self.claim.captures(&here, &state, &mut records, meter)?;
            if let Some(captures) = &captures {
                for _ in self.segments {
                    meter.visit()?;
                }
                let signal = self.claim.formula_signal(
                    self.timeline,
                    self.segments,
                    captures,
                    &state,
                    &mut records,
                    meter,
                )?;
                value = guard.not().or(Timeline::value(&signal, j, &at, meter)?);
            }
        }
        let (bounds, read) = self.reads(segment, tau, &state, captures.as_deref(), meter)?;
        Ok((
            Outcome {
                value,
                record: records.0,
            },
            bounds,
            read,
        ))
    }

    /// [`Self::at`] at the activation instant `tau`, a real algebraic
    /// number: every expression is read at the point `(tau, x)` of the
    /// plane, through the section `t = tau` (FR-450 "Exact replay"). The
    /// atoms' cells over each dwell are cut at the roots of the resultant
    /// with `tau`'s polynomial of every polynomial an evaluation read,
    /// which holds the roots of each at `tau` and the roots of its
    /// conjugates, and each cell is read at one sample of it.
    fn at_algebraic(
        &self,
        j: usize,
        segment: &ClaimSegment,
        tau: &ExactReal,
        meter: &HybridCheck<'_>,
    ) -> Result<(Outcome, Vec<Poly>, Vec<Poly2>), HybridReplayRefusal> {
        let root = match tau {
            ExactReal::Rational(tau) => return self.at(j, segment, tau, meter),
            ExactReal::Root(root) => root,
        };
        let minimal = Poly::new(root.coefficients().to_vec());
        let section = Section::new(tau, meter);
        let activation: Vec<Poly2> = segment
            .values
            .iter()
            .cloned()
            .map(Poly2::constant)
            .collect();
        let env = Env::<Bi> {
            variables: &activation,
            captures: &[],
            activation: &activation,
        };
        let origin = Sample::Rational(zero());
        let probe = SectionAt {
            section: &section,
            at: &origin,
        };
        let mut read: Vec<Poly2> = Vec::new();
        let mut records = Records::default();
        let keep = |records: &mut Records,
                    value: Ev<_>,
                    site: ExpressionSite|
         -> Result<(), HybridReplayRefusal> {
            if let Ev::Undefined { locus, cause } = value {
                records.keep(
                    Record {
                        segment: segment.segment,
                        time: tau.clone(),
                        open: false,
                        state: segment.state,
                        locus: ExpressionLocus { site, term: locus },
                        cause,
                    },
                    meter,
                )?;
            }
            Ok(())
        };
        let guard = match &self.claim.guard {
            None => Tri::True,
            Some(guard) => {
                let value = eval_in::<Bi, _>(guard, &env, &probe, &mut read, meter)?;
                match value {
                    Ev::Boolean(value) => Tri::from_bool(value),
                    Ev::Number(_) => return Err(ExactGap::IllKindedTerm.into()),
                    undefined => {
                        keep(&mut records, undefined, ExpressionSite::Activation)?;
                        Tri::Unknown
                    }
                }
            }
        };
        let mut value = Tri::True;
        if guard != Tri::False {
            let mut valid = true;
            for (capture, exp) in self.captures.iter().enumerate() {
                section.visit()?;
                let site = ExpressionSite::Capture { capture };
                let found = eval_in::<Bi, _>(exp, &env, &probe, &mut read, meter)?;
                match found {
                    Ev::Boolean(_) => {}
                    Ev::Number(number) => {
                        let range = self
                            .claim
                            .claim
                            .captures
                            .get(capture)
                            .and_then(|c| result_kind(&c.ty));
                        let mut inside = true;
                        if let Some(ResultKind::Number(range)) = range {
                            let mut ends = Vec::new();
                            if let Some(lower) = &range.lower {
                                ends.push(Bi::sub(&number, &Bi::constant(lower), meter)?);
                            }
                            if let Some(upper) = &range.upper {
                                ends.push(Bi::sub(&Bi::constant(upper), &number, meter)?);
                            }
                            for end in ends {
                                let poly = Bi::sign_poly(&end, meter)?;
                                inside &= probe.sign(&poly, meter)? != Ordering::Less;
                                read.push(poly);
                            }
                        }
                        if !inside && valid {
                            records.keep(
                                Record {
                                    segment: segment.segment,
                                    time: tau.clone(),
                                    open: false,
                                    state: segment.state,
                                    locus: ExpressionLocus {
                                        site,
                                        term: super::super::TermLocus::default(),
                                    },
                                    cause: UndefinedCause::OutsideCaptureRange { capture },
                                },
                                meter,
                            )?;
                        }
                        valid &= inside;
                    }
                    undefined => {
                        if valid {
                            keep(&mut records, undefined, site)?;
                        }
                        valid = false;
                    }
                }
            }
            if valid {
                for _ in self.segments {
                    section.visit()?;
                }
                let signal = self.claim.formula_signal_over(
                    self.timeline,
                    self.segments,
                    &mut records,
                    meter,
                    &mut |k| {
                        let variables: Vec<Poly2> = k.values.iter().map(in_x).collect();
                        let env = Env::<Bi> {
                            variables: &variables,
                            captures: &[],
                            activation: &activation,
                        };
                        let mut atoms = Atoms {
                            section: &section,
                            tau,
                            minimal: &minimal,
                            atoms: &self.atoms,
                            env: &env,
                            read: Vec::new(),
                            eliminated: Vec::new(),
                        };
                        let found = cells_of(
                            &mut atoms,
                            &k.span.low,
                            &k.span.high,
                            k.span.high_closed,
                            meter,
                        )?;
                        for poly in atoms.read {
                            if !read.contains(&poly) {
                                read.push(poly);
                            }
                        }
                        Ok(found)
                    },
                )?;
                value = guard.not().or(Timeline::value(&signal, j, tau, meter)?);
            }
        }
        let (bounds, held) = self.project(read, meter)?;
        Ok((
            Outcome {
                value,
                record: records.0,
            },
            bounds,
            held,
        ))
    }

    /// `record`, an expression with no value at every activation instant
    /// of the open cell `cell` (`tau` one of them), as the one earliest over
    /// the cell. At an activation instant it is the cell's start, not
    /// attained. At a claim atom it is the instant the atom has no value at:
    /// when that is the same instant for every activation instant of the
    /// cell it is the record itself; when it moves with the activation
    /// instant `tau` along `x = tau + c` it is the cell's start shifted by
    /// `c`, not attained; along any other root curve of a polynomial it is
    /// the infimum of the curve over the cell, the lesser of its two limits at
    /// the cell's ends (the curve is monotone between the roots of the
    /// stationary polynomial, which cut the cell first, [`Over::Cuts`]), not
    /// attained. The instant is the root of a polynomial in
    /// `(tau, x)` that the evaluation read (or the end of a dwell, which is
    /// the same for every `tau`), and no root of another read polynomial
    /// meets it inside the cell (the projection cuts the cell where two
    /// meet), so the root curve it lies on is the whole of it.
    fn over(
        &self,
        record: Option<Record>,
        (cell, tau): (&Cell, &Rational),
        read: &[Poly2],
        segment: &ClaimSegment,
        requested: &[Poly],
        meter: &HybridCheck<'_>,
    ) -> Result<Over, HybridReplayRefusal> {
        let Some(mut record) = record else {
            return Ok(Over::Record(None));
        };
        if matches!(
            record.locus.site,
            ExpressionSite::Activation | ExpressionSite::Capture { .. }
        ) {
            record.time = cell.0.clone();
            record.open = true;
            return Ok(Over::Record(Some(Box::new(record))));
        }
        let time = record.time.clone();
        let ends = self
            .segments
            .iter()
            .chain(std::iter::once(segment))
            .flat_map(|k| [&k.span.low, &k.span.high]);
        for end in ends {
            if end.compare(&time, meter)? == Ordering::Equal {
                return Ok(Over::Record(Some(Box::new(record))));
            }
        }
        let mut curved: Option<&Poly2> = None;
        for poly in read {
            meter.poll()?;
            if (Instant { tau, t: &time }).sign(poly, meter)? != Ordering::Equal {
                continue;
            }
            // The instant is the same for every `tau`: `poly(tau, time)`
            // is zero as a polynomial in `tau`, that is every coefficient of
            // a power of `tau` vanishes at `time`.
            let width = poly
                .coefficients()
                .iter()
                .filter_map(|c| c.degree())
                .max()
                .map_or(0, |degree| degree + 1);
            let mut stationary = true;
            for power in 0..width {
                let part = Poly::new(
                    poly.coefficients()
                        .iter()
                        .map(|c| c.coefficients().get(power).cloned().unwrap_or_else(zero))
                        .collect(),
                );
                if time.sign_of(&part, meter)? != Ordering::Equal {
                    stationary = false;
                    break;
                }
            }
            if stationary {
                return Ok(Over::Record(Some(Box::new(record))));
            }
            // The instant moves along `x = tau + c`, `c` rational, when
            // `poly(tau, tau + c)` is zero.
            let Some(time) = time.as_rational() else {
                curved = curved.or(Some(poly));
                continue;
            };
            let shift = meter.sub(time, tau)?;
            let moving = Poly::new(vec![shift.clone(), one()]);
            let mut along = Poly::zero();
            for (power, coefficient) in poly.coefficients().iter().enumerate() {
                let mut factor = Poly::constant(one());
                for _ in 0..power {
                    factor = factor.mul(&moving, meter)?;
                }
                along = along.add(&coefficient.mul(&factor, meter)?, meter)?;
            }
            if along.is_zero() {
                record.time = cell.0.shifted(&shift, meter)?;
                record.open = true;
                return Ok(Over::Record(Some(Box::new(record))));
            }
            curved = curved.or(Some(poly));
        }
        // No read polynomial holds the instant: it moves along a curve.
        let Some(poly) = curved else {
            return Err(ExactGap::IllKindedTerm.into());
        };
        self.curve(record, cell, tau, poly, requested, meter)
    }

    /// `record`, an expression with no value at an instant that moves with
    /// the activation instant along a root curve of `poly`, as the one
    /// earliest over the open `cell`: the infimum of the instant, the lesser
    /// of the limits of the curve at the cell's two ends, not attained.
    ///
    /// The curve is a root of the primitive squarefree part `g` of `poly`
    /// without its vertical factors, in `x`. Its roots keep their number and
    /// order across the cell (the projection of #3155), and it is monotone
    /// where the resultant of `g` and its derivative in `tau` has no root, so
    /// the first call asks the scan to cut there (`Over::Cuts`) and the next
    /// takes the limits. The limit at an end `e` is the root of `g(e, .)` the
    /// branch tends to: the branch is the one of the same rank among the real
    /// roots of `g` at a rational activation instant so near `e` that none
    /// of the rationals separating the roots of `g(e, .)` is crossed on the
    /// way.
    fn curve(
        &self,
        mut record: Record,
        cell: &Cell,
        tau: &Rational,
        poly: &Poly2,
        requested: &[Poly],
        meter: &HybridCheck<'_>,
    ) -> Result<Over, HybridReplayRefusal> {
        meter.poll()?;
        let g = poly
            .primitive_t(meter)?
            .without_vertical_factors(meter)?
            .squarefree_x(meter)?;
        let critical = stationary(&g, meter)?;
        if critical.degree().is_some_and(|degree| degree > 0) && !requested.contains(&critical) {
            return Ok(Over::Cuts(vec![critical]));
        }
        let mut rank = 0;
        for root in g.at_t(tau, meter)?.real_roots(meter)? {
            if root.compare(&record.time, meter)? == Ordering::Less {
                rank += 1;
            }
        }
        let start = self.limit(&g, &cell.0, true, cell, rank, meter)?;
        let end = self.limit(&g, &cell.1, false, cell, rank, meter)?;
        record.time = if end.compare(&start, meter)? == Ordering::Less {
            end
        } else {
            start
        };
        record.open = true;
        Ok(Over::Record(Some(Box::new(record))))
    }

    /// The limit of the `rank`th real root of `g` as the activation instant
    /// tends to `end`, an end of the open `cell`, from above when `above`.
    fn limit(
        &self,
        g: &Poly2,
        end: &ExactReal,
        above: bool,
        cell: &Cell,
        rank: usize,
        meter: &HybridCheck<'_>,
    ) -> Result<ExactReal, HybridReplayRefusal> {
        let minimal = match end {
            ExactReal::Rational(q) => Poly::new(vec![meter.neg(q)?, one()]),
            ExactReal::Root(root) => Poly::new(root.coefficients().to_vec()),
        };
        let section = Section::new(end, meter);
        let roots = section.roots(g)?;
        let separators = section.separators(&roots)?;
        let (floor, ceiling) = (floor_bound(&cell.0), ceiling_bound(&cell.1));
        // The activation instants no farther than the nearest of the
        // rationals' crossings inside the cell.
        let mut bound = if above {
            cell.1.clone()
        } else {
            cell.0.clone()
        };
        for separator in &separators {
            for crossing in g
                .at_x(separator, meter)?
                .roots_in(&floor, &ceiling, meter)?
            {
                let nearer = if above {
                    crossing.compare(end, meter)? == Ordering::Greater
                        && crossing.compare(&bound, meter)? == Ordering::Less
                } else {
                    crossing.compare(end, meter)? == Ordering::Less
                        && crossing.compare(&bound, meter)? == Ordering::Greater
                };
                if nearer {
                    bound = crossing;
                }
            }
        }
        let near = if above {
            end.between(&bound, meter)?
        } else {
            bound.between(end, meter)?
        };
        let at = g.at_t(&near, meter)?;
        let branch = at.real_roots(meter)?.into_iter().nth(rank);
        let (Some(branch), false) = (branch, roots.is_empty()) else {
            return Err(ExactGap::IllKindedTerm.into());
        };
        let mut gap = None;
        for (index, separator) in separators.iter().enumerate() {
            if branch.compare(&ExactReal::Rational(separator.clone()), meter)? == Ordering::Less {
                gap = index.checked_sub(1);
                break;
            }
        }
        let Some(gap) = gap else {
            return Err(ExactGap::IllKindedTerm.into());
        };
        let eliminated = eliminate(&minimal, g, meter)?;
        section.real_root(&roots[gap], &eliminated)
    }

    /// The cells of `span`, each decided, in order, once the cuts at the
    /// roots of every polynomial read are in.
    fn scan(
        &self,
        j: usize,
        segment: &ClaimSegment,
        span: &Span,
        meter: &HybridCheck<'_>,
    ) -> Result<Vec<(Cell, Outcome)>, HybridReplayRefusal> {
        let mut cuts: Vec<ExactReal> = Vec::new();
        let mut requested: Vec<Poly> = Vec::new();
        let mut done: Vec<(Cell, Outcome, Reading)> = Vec::new();
        let (floor, ceiling) = (floor_bound(&span.low), ceiling_bound(&span.high));
        loop {
            meter.visit()?;
            let mut results = Vec::new();
            let mut grew = false;
            for cell in partition(span, cuts.clone(), meter)? {
                let mut known = None;
                for (candidate, outcome, sample) in &done {
                    if same_cell(candidate, &cell, meter)? {
                        known = Some((outcome, sample));
                        break;
                    }
                }
                if let Some((outcome, sample)) = known {
                    results.push((cell, outcome.clone(), sample.clone()));
                    continue;
                }
                let tau: ExactReal = if cell.2 {
                    cell.0.clone()
                } else {
                    ExactReal::Rational(cell.0.between(&cell.1, meter)?)
                };
                meter.visit()?;
                let (outcome, bounds, read) = match &tau {
                    ExactReal::Rational(tau) => self.at(j, segment, tau, meter)?,
                    ExactReal::Root(_) => self.at_algebraic(j, segment, &tau, meter)?,
                };
                for poly in bounds {
                    meter.visit()?;
                    let found = poly.roots_in(&floor, &ceiling, meter)?;
                    for root in found {
                        if root.compare(&span.low, meter)? == Ordering::Greater
                            && root.compare(&span.high, meter)? == Ordering::Less
                            && !holds_real(&cuts, &root, meter)?
                        {
                            cuts.push(root);
                            grew = true;
                        }
                    }
                }
                let sample = match (&tau, cell.2) {
                    (ExactReal::Rational(tau), false) => Some((tau.clone(), read)),
                    _ => None,
                };
                done.push((cell.clone(), outcome.clone(), sample.clone()));
                results.push((cell, outcome, sample));
            }
            if !grew {
                // The cells are final: an expression with no value over an
                // open one is placed only now, for a cell cut later may
                // decide without it. Placing one may ask for more cuts.
                let mut cells = Vec::with_capacity(results.len());
                let mut again = false;
                for (cell, mut outcome, sample) in results {
                    if let Some((tau, read)) = sample {
                        match self.over(
                            outcome.record,
                            (&cell, &tau),
                            &read,
                            segment,
                            &requested,
                            meter,
                        )? {
                            Over::Record(record) => outcome.record = record.map(|found| *found),
                            Over::Cuts(polys) => {
                                again = true;
                                for poly in polys {
                                    meter.visit()?;
                                    let found = poly.roots_in(&floor, &ceiling, meter)?;
                                    for root in found {
                                        if root.compare(&span.low, meter)? == Ordering::Greater
                                            && root.compare(&span.high, meter)? == Ordering::Less
                                            && !holds_real(&cuts, &root, meter)?
                                        {
                                            cuts.push(root);
                                        }
                                    }
                                    requested.push(poly);
                                }
                                outcome.record = None;
                            }
                        }
                    }
                    cells.push((cell, outcome));
                }
                if !again {
                    return Ok(cells);
                }
            }
        }
    }
}

impl Claim<'_> {
    /// The claim's value over `segments`: the conjunction of the
    /// obligations activated at every activation instant (FR-450 "Exact
    /// replay": `tau` as a second real variable), keeping the earliest
    /// expression with no value in `records`.
    pub(super) fn each_time(
        &self,
        obligations: &Obligations,
        segments: &[ClaimSegment],
        tail: &ExactReal,
        meter: &HybridCheck<'_>,
        records: &mut Records,
    ) -> Result<Tri, HybridReplayRefusal> {
        let timeline = Timeline {
            spans: segments.iter().map(|s| s.span.clone()).collect(),
            tail: Some(tail.clone()),
        };
        let decider = Decider::new(self, segments, &timeline, meter)?;
        let mut claim = Tri::True;
        for (j, segment) in segments.iter().enumerate() {
            let Some(span) = activations(segment, obligations.until.as_ref(), meter)? else {
                continue;
            };
            for (_, outcome) in decider.scan(j, segment, &span, meter)? {
                claim = claim.and(outcome.value);
                if let Some(record) = outcome.record {
                    records.keep(record, meter)?;
                }
            }
        }
        Ok(claim)
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::super::deep::{not_chain, on_small_stack, unary_chain, DEPTH};
    use super::*;

    /// TC-902: the offsets and the past reach of a 100,000-deep formula are
    /// read on a 512 KiB stack.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn offsets_and_past_reach_of_a_deep_formula_finish_on_a_small_stack() {
        on_small_stack(|| {
            let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
            let meter = HybridCheck::replay(&meter_bounds);
            let formula = not_chain(DEPTH);
            assert_eq!(offsets(&formula, &meter), Ok(vec![zero()]));
            assert_eq!(past_reach(&formula, &one(), &meter), Ok(zero()));
            let formula = unary_chain(DEPTH, true);
            let depth = i64::try_from(DEPTH).expect("the depth fits");
            assert_eq!(
                past_reach(&formula, &one(), &meter),
                Ok(crate::hybrid_replay::check::q(depth))
            );
            // Each operator shifts every offset by its window ends 0 and 1.
            assert_eq!(
                offsets(&unary_chain(3, true), &meter)
                    .expect("offsets")
                    .len(),
                4
            );
        });
    }
}
