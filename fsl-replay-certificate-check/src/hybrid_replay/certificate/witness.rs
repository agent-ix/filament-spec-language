// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rules of `validated-witness` (FSpec FR-652 "Rules of
//! `validated-witness`"): `box-shape`, `witness-start`, `witness-picard`,
//! `witness-unique`, `witness-guard`, `witness-violation`, and the decisive
//! reading an accepted witness returns.

use std::cmp::Ordering;

use filament_exact::Rational;
use fsl_semantics::check::{
    CheckedHybridClaim, CheckedHybridModel, CompareOp, HybridClock, HybridHorizon,
};

use super::super::interval::{compare, Interval, Tri};
use super::super::real::ExactReal;
use super::super::signal::Span;
use super::super::trace::zero;
use super::super::{
    ExactInterval, ExpressionLocus, ExpressionSite, HybridCheck, HybridCounterexampleKind,
    HybridReplayRefusal, HybridTrace, UndefinedInstant,
};
use super::claim::{span, CapStatus, ClaimEval, Reading};
use super::machine::{
    advance, copy_box, tube, whole_box, within, Bx, Def, Machine, ModelX, Undefined,
};
use super::wire::WireStep;
use super::{names, reject, shaped, At, Decisive, Fail, Rule};

struct Ws {
    mode: usize,
    h: Rational,
    time: (Rational, Rational),
    bx: Bx,
    ap: Bx,
}

fn pointer(d: usize, k: usize) -> String {
    format!("/certificate/dwells/{d}/{k}")
}

fn iv(interval: &ExactInterval, meter: &HybridCheck<'_>) -> Result<Interval, HybridReplayRefusal> {
    Ok(Interval {
        lower: Some(meter.copy(&interval.lower)?),
        upper: Some(meter.copy(&interval.upper)?),
    })
}

fn exact(bx: &Bx, meter: &HybridCheck<'_>) -> Result<Vec<ExactInterval>, HybridReplayRefusal> {
    let end = |end: &Option<Rational>| match end {
        Some(q) => meter.copy(q),
        None => Ok(zero()),
    };
    let mut exact = Vec::new();
    meter.growth(&mut exact, bx.len())?;
    for x in bx {
        exact.push(ExactInterval::new(end(&x.lower)?, end(&x.upper)?));
    }
    Ok(exact)
}

fn pair(
    time: &(Rational, Rational),
    meter: &HybridCheck<'_>,
) -> Result<(Rational, Rational), HybridReplayRefusal> {
    Ok((meter.copy(&time.0)?, meter.copy(&time.1)?))
}

fn natural(value: usize, meter: &HybridCheck<'_>) -> Result<Rational, HybridReplayRefusal> {
    meter.rational_usize(value)
}

/// The instant a reading ends at: a `box` reading's instant, an a-priori
/// reading's step end.
fn reading_end(m: &Meta) -> &Rational {
    if m.at_box {
        &m.time.0
    } else {
        &m.time.1
    }
}

/// The readings in timeline order: by dwell, then by the instant the
/// reading ends at, a `box` reading before an a-priori one, then by step.
fn reading_order(
    metas: &[Meta],
    meter: &HybridCheck<'_>,
) -> Result<Vec<usize>, HybridReplayRefusal> {
    let before = |a: &Meta, b: &Meta| -> Result<bool, HybridReplayRefusal> {
        let order = a
            .dwell
            .cmp(&b.dwell)
            .then(meter.compare(reading_end(a), reading_end(b))?)
            .then_with(|| b.at_box.cmp(&a.at_box))
            .then_with(|| a.step.cmp(&b.step));
        Ok(order == Ordering::Less)
    };
    let mut order: Vec<usize> = Vec::new();
    meter.growth(&mut order, metas.len())?;
    // A stable insertion sort: the comparison is fallible.
    for index in 0..metas.len() {
        let mut at = order.len();
        while at > 0 && before(&metas[index], &metas[order[at - 1]])? {
            at -= 1;
        }
        order.insert(at, index);
    }
    Ok(order)
}

/// One reading of a witness, with where it is.
struct Meta {
    dwell: usize,
    step: usize,
    /// A `box` reading at one instant; otherwise an a-priori box reading.
    at_box: bool,
    time: (Rational, Rational),
    state: Bx,
}

/// An activation of the claim: the reading it is at (`None` for the origin),
/// its captures and its atom readings over every reading.
struct Activation {
    at: Option<usize>,
    status: CapStatus,
    vals: Vec<Vec<(Tri, Def)>>,
}

pub(super) fn check(
    machine: &mut Machine<'_, '_>,
    mx: &ModelX,
    model: &CheckedHybridModel,
    claim: &CheckedHybridClaim,
    dwells: &[Vec<WireStep>],
    trace: &HybridTrace,
) -> Result<Decisive, Fail> {
    let variable_names = names(model);
    let n = mx.n;
    let meter = machine.meter();
    // 1: box-shape
    let mut ws: Vec<Vec<Ws>> = Vec::with_capacity(dwells.len());
    for (d, steps) in dwells.iter().enumerate() {
        let mut list = Vec::with_capacity(steps.len());
        for (k, step) in steps.iter().enumerate() {
            machine.visit_witness().at(&pointer(d, k))?;
            let Some(bx) = shaped(&step.bx, &variable_names, meter)? else {
                return reject(Rule::BoxShape, format!("{}/box", pointer(d, k)));
            };
            let Some(ap) = shaped(&step.apriori, &variable_names, meter)? else {
                return reject(Rule::BoxShape, format!("{}/apriori", pointer(d, k)));
            };
            list.push(Ws {
                mode: step.mode,
                h: meter.copy(&step.step)?,
                time: (meter.copy(&step.time.lower)?, meter.copy(&step.time.upper)?),
                bx,
                ap,
            });
        }
        ws.push(list);
    }
    let last_dwell = ws.len() - 1;
    let last_step = |d: usize| ws[d].len() - 1;
    let end_pointer = pointer(last_dwell, last_step(last_dwell));

    // 2: witness-start
    let start_at = pointer(0, 0);
    let start = &trace.start;
    let mut point: Option<Bx> = Some(Vec::new());
    for x in &start.enclosure {
        match (x.as_point(), point.as_mut()) {
            (Some(q), Some(bx)) => {
                meter.growth(bx, 1)?;
                bx.push(Interval::point(meter.copy(q)?, meter)?);
            }
            _ => point = None,
        }
    }
    let started = start.time.lower.is_zero() && start.time.upper.is_zero();
    let Some(p) = point.filter(|_| started) else {
        return reject(Rule::WitnessStart, start_at);
    };
    let mut satisfied = false;
    for (mode, condition) in &mx.initial {
        if *mode != start.mode.get() {
            continue;
        }
        let invariant = &mx.modes[*mode].invariant;
        let (c, dc) = machine.reading(condition, &p).at(&start_at)?;
        let (i, di) = machine.reading(invariant, &p).at(&start_at)?;
        if c == Tri::True && i == Tri::True && dc.is_yes() && di.is_yes() {
            satisfied = true;
            break;
        }
    }
    if !satisfied || !ws[0][0].time.0.is_zero() || !within(&p, &ws[0][0].bx, meter)? {
        return reject(Rule::WitnessStart, start_at);
    }

    // 3: witness-picard
    for d in 0..ws.len() {
        for k in 0..ws[d].len() {
            let at = pointer(d, k);
            let step = &ws[d][k];
            let mode = &mx.modes[step.mode];
            let start_instant = if k > 0 {
                meter.copy(&ws[d][k - 1].time.1)?
            } else if d > 0 {
                meter.copy(&ws[d - 1][last_step(d - 1)].time.1)?
            } else {
                zero()
            };
            let end_instant = meter.add(&start_instant, &step.h)?;
            if step.time != (start_instant, end_instant) {
                return reject(Rule::WitnessPicard, at);
            }
            for exp in mode.rates.iter().chain(std::iter::once(&mode.invariant)) {
                if !machine.defined(exp, &step.ap).at(&at)?.is_yes() {
                    return reject(Rule::WitnessPicard, at);
                }
            }
            let rates = machine.rates(mode, &step.ap).at(&at)?;
            if !within(&tube(&step.bx, &step.h, &rates, meter)?, &step.ap, meter)? {
                return reject(Rule::WitnessPicard, at);
            }
            if machine.tri(&mode.invariant, &step.bx).at(&at)? != Tri::True {
                return reject(Rule::WitnessPicard, at);
            }
            let last = d == last_dwell && k == last_step(d);
            if !last && machine.tri(&mode.invariant, &step.ap).at(&at)? != Tri::True {
                return reject(Rule::WitnessPicard, at);
            }
            if k > 0 {
                let before = &ws[d][k - 1];
                let before_rates = machine.rates(&mx.modes[before.mode], &before.ap).at(&at)?;
                let advanced = advance(&before.bx, &before.h, &before_rates, meter)?;
                if !within(&advanced, &step.bx, meter)? {
                    return reject(Rule::WitnessPicard, at);
                }
            }
        }
    }

    // 4: witness-unique
    for (d, list) in ws.iter().enumerate() {
        for (k, step) in list.iter().enumerate() {
            let at = pointer(d, k);
            for rate in &mx.modes[step.mode].rates {
                if !machine.strictly_decided(rate, &step.ap, true).at(&at)? {
                    return reject(Rule::WitnessUnique, at);
                }
            }
        }
    }

    // 5: witness-guard
    for d in 0..last_dwell {
        let k = last_step(d);
        let at = pointer(d, k);
        let jump = &ws[d][k];
        if !jump.h.is_zero() || jump.time.0 != jump.time.1 {
            return reject(Rule::WitnessGuard, at);
        }
        let tau = meter.copy(&jump.time.0)?;
        let mode = &mx.modes[jump.mode];
        let transition_position = trace.jumps[d].transition;
        let Some(transition) = usize::try_from(transition_position)
            .ok()
            .and_then(|t| mode.transitions.get(t))
        else {
            return reject(Rule::WitnessGuard, at);
        };
        let x = &jump.bx;
        let y = &ws[d + 1][0].bx;
        let target = &mx.modes[transition.target];
        if !machine.defined(&transition.guard, x).at(&at)?.is_yes()
            || machine.tri(&transition.guard, x).at(&at)? != Tri::True
        {
            return reject(Rule::WitnessGuard, at);
        }
        for (_, _, reset) in &transition.resets {
            if !machine.defined(reset, x).at(&at)?.is_yes() {
                return reject(Rule::WitnessGuard, at);
            }
        }
        for (i, slot) in y.iter().enumerate() {
            let named = transition
                .resets
                .iter()
                .any(|(variable, _, _)| *variable == i);
            if !named
                && !within(
                    std::slice::from_ref(&x[i]),
                    std::slice::from_ref(slot),
                    meter,
                )?
            {
                return reject(Rule::WitnessGuard, at);
            }
        }
        for (variable, op, bound) in &transition.resets {
            let value = machine.num(bound, x).at(&at)?;
            let holds = match op {
                CompareOp::Eq => within(
                    std::slice::from_ref(&value),
                    std::slice::from_ref(&y[*variable]),
                    meter,
                )?,
                other => compare(*other, &y[*variable], &value, &zero(), meter)? == Tri::True,
            };
            if !holds {
                return reject(Rule::WitnessGuard, at);
            }
        }
        if machine.tri(&target.invariant, y).at(&at)? != Tri::True {
            return reject(Rule::WitnessGuard, at);
        }
        let state = &trace.jumps[d].state;
        let meets = |enclosure: &[ExactInterval], bx: &Bx| -> Result<bool, HybridReplayRefusal> {
            for (e, b) in enclosure.iter().zip(bx) {
                if iv(e, meter)?.intersect(b, meter)?.is_none() {
                    return Ok(false);
                }
            }
            Ok(true)
        };
        let holds_tau = |time: &ExactInterval| -> Result<bool, HybridReplayRefusal> {
            Ok(meter.compare(&time.lower, &tau)? != Ordering::Greater
                && meter.compare(&tau, &time.upper)? != Ordering::Greater)
        };
        if !holds_tau(&state.time)? || !meets(&state.enclosure, y)? {
            return reject(Rule::WitnessGuard, at);
        }
        if let Some(before) = &trace.jumps[d].before {
            if !holds_tau(&before.time)? || !meets(&before.enclosure, x)? {
                return reject(Rule::WitnessGuard, at);
            }
        }
    }

    // 6: witness-violation
    let eval = ClaimEval::build(machine, claim, n).at(&end_pointer)?;
    let steps_clock = claim.clock == HybridClock::ModelSteps;
    let mut metas: Vec<Meta> = Vec::new();
    for (d, list) in ws.iter().enumerate() {
        for (k, step) in list.iter().enumerate() {
            if steps_clock && k > 0 {
                continue;
            }
            metas.push(Meta {
                dwell: d,
                step: k,
                at_box: true,
                time: (meter.copy(&step.time.0)?, meter.copy(&step.time.0)?),
                state: copy_box(&step.bx, meter)?,
            });
            if steps_clock {
                continue;
            }
            let last = d == last_dwell && k == last_step(d);
            let usable = if last {
                machine
                    .tri(&mx.modes[step.mode].invariant, &step.ap)
                    .at(&pointer(d, k))?
                    == Tri::True
            } else {
                true
            };
            if usable {
                metas.push(Meta {
                    dwell: d,
                    step: k,
                    at_box: false,
                    time: pair(&step.time, meter)?,
                    state: copy_box(&step.ap, meter)?,
                });
            }
        }
    }
    let order = reading_order(&metas, meter)?;
    let (spans, tail): (Vec<Span>, Option<ExactReal>) = if steps_clock {
        let mut spans = Vec::with_capacity(ws.len());
        for d in 0..ws.len() {
            let at = natural(d, meter)?;
            spans.push(span(&at, &at, meter)?);
        }
        (spans, Some(natural(ws.len(), meter)?.into()))
    } else {
        let mut spans = Vec::new();
        meter.growth(&mut spans, ws.len())?;
        for list in &ws {
            spans.push(span(&list[0].time.0, &list[list.len() - 1].time.1, meter)?);
        }
        (
            spans,
            Some(
                meter
                    .copy(&ws[last_dwell][last_step(last_dwell)].time.1)?
                    .into(),
            ),
        )
    };
    let reading_time = |m: &Meta| -> Result<(Rational, Option<Rational>), HybridReplayRefusal> {
        if steps_clock {
            let at = natural(m.dwell, meter)?;
            Ok((meter.copy(&at)?, Some(at)))
        } else {
            Ok((meter.copy(&m.time.0)?, Some(meter.copy(&m.time.1)?)))
        }
    };
    let whole = whole_box(n, meter)?;
    // The activations: the origin, or each box reading the guard admits.
    let mut activations: Vec<Activation> = Vec::new();
    let mut guard_undefined: Vec<(usize, Undefined)> = Vec::new();
    let candidates: Vec<Option<usize>> = if eval.each {
        let mut found = Vec::new();
        for (position, meta) in metas.iter().enumerate() {
            if !meta.at_box {
                continue;
            }
            let at = pointer(meta.dwell, meta.step);
            let admitted = match &eval.guard {
                None => true,
                Some(guard) => {
                    let mut tail = copy_box(&meta.state, meter)?;
                    meter.growth(&mut tail, eval.captures.len())?;
                    tail.extend(std::iter::repeat_with(Interval::whole).take(eval.captures.len()));
                    let ext = ClaimEval::ext(&meta.state, &tail, meter)?;
                    let (tri, def) = machine.reading(guard, &ext).at(&at)?;
                    if let Def::No(undefined) = def {
                        guard_undefined.push((position, undefined));
                    }
                    tri == Tri::True
                }
            };
            if admitted {
                found.push(Some(position));
            }
        }
        found
    } else {
        vec![None]
    };
    for at in candidates {
        let (state, act) = match at {
            None => (copy_box(&p, meter)?, copy_box(&whole, meter)?),
            Some(position) => (
                copy_box(&metas[position].state, meter)?,
                copy_box(&metas[position].state, meter)?,
            ),
        };
        let place = at.map_or_else(
            || pointer(0, 0),
            |position| pointer(metas[position].dwell, metas[position].step),
        );
        let (ctx, status) = eval.context(machine, &state, &act).at(&place)?;
        let mut vals = Vec::with_capacity(metas.len());
        for meta in &metas {
            vals.push(
                eval.atoms_over(machine, &meta.state, &ctx)
                    .at(&pointer(meta.dwell, meta.step))?,
            );
        }
        activations.push(Activation { at, status, vals });
    }
    let horizon_end = |origin: &Rational| -> Result<Option<Rational>, HybridReplayRefusal> {
        match (&claim.horizon, claim.clock) {
            (Some(HybridHorizon::Seconds(h)), HybridClock::ModelTime) => {
                meter.add(origin, h).map(Some)
            }
            (Some(HybridHorizon::Positions(c)), HybridClock::ModelSteps) => {
                let count = natural(usize::try_from(*c).unwrap_or(usize::MAX), meter)?;
                meter.add(origin, &count).map(Some)
            }
            _ => Ok(None),
        }
    };
    let decisive_of =
        |meta: &Meta, kind: HybridCounterexampleKind| -> Result<Decisive, HybridReplayRefusal> {
            let (low, high) = pair(&meta.time, meter)?;
            Ok(Decisive {
                position: meta.dwell,
                time: ExactInterval::new(low, high),
                enclosure: exact(&meta.state, meter)?,
                kind,
            })
        };
    let undefined_kind = |meta: &Meta,
                          site: ExpressionSite,
                          undefined: &Undefined|
     -> Result<HybridCounterexampleKind, HybridReplayRefusal> {
        let time_interval = if meta.at_box {
            None
        } else {
            let (low, high) = pair(&meta.time, meter)?;
            Some(ExactInterval::new(low, high))
        };
        Ok(HybridCounterexampleKind::UndefinedEvaluation {
            at: Box::new(UndefinedInstant {
                state: meta.dwell,
                time: ExactReal::Rational(meter.copy(&meta.time.0)?),
                time_interval,
                locus: ExpressionLocus {
                    site,
                    term: undefined.locus.clone(),
                },
            }),
            cause: undefined.cause,
        })
    };
    let mut found: Option<Decisive> = None;
    'search: for (position, &index) in order.iter().enumerate() {
        let meta = &metas[index];
        let included: Vec<usize> = order[..=position].to_vec();
        for (a, activation) in activations.iter().enumerate() {
            let origin_time = match activation.at {
                None => zero(),
                Some(reading) => reading_time(&metas[reading])?.0,
            };
            let activation_position = activation.at.map(|reading| {
                order
                    .iter()
                    .position(|o| *o == reading)
                    .unwrap_or(usize::MAX)
            });
            if activation_position.is_some_and(|ap| ap > position) {
                continue;
            }
            let in_region = match horizon_end(&origin_time)? {
                None => true,
                Some(end) => meter.compare(&reading_time(meta)?.0, &end)? != Ordering::Greater,
            };
            if let CapStatus::Undefined(undefined) = &activation.status {
                let at_reading = activation
                    .at
                    .map_or(position == 0, |reading| reading == index);
                if at_reading {
                    let site = ExpressionSite::Capture { capture: 0 };
                    found = Some(decisive_of(meta, undefined_kind(meta, site, undefined)?)?);
                    break 'search;
                }
            }
            if let Some((_, undefined)) = guard_undefined
                .iter()
                .find(|(reading, _)| *reading == index && activation.at == Some(*reading))
            {
                found = Some(decisive_of(
                    meta,
                    undefined_kind(meta, ExpressionSite::Activation, undefined)?,
                )?);
                break 'search;
            }
            if in_region {
                for (atom, (_, def)) in activation.vals[index].iter().enumerate() {
                    if let Def::No(undefined) = def {
                        found = Some(decisive_of(
                            meta,
                            undefined_kind(meta, ExpressionSite::ClaimAtom { atom }, undefined)?,
                        )?);
                        break 'search;
                    }
                }
            }
            let mut readings: Vec<Reading> = Vec::with_capacity(metas.len());
            for (i, m) in metas.iter().enumerate() {
                let (lo, hi) = reading_time(m)?;
                readings.push(Reading {
                    step: m.step,
                    segment: m.dwell,
                    lo,
                    hi,
                    hi_closed: true,
                    vals: activations[a].vals[i].clone(),
                });
            }
            let (timeline, signal) = eval.formula_signal(
                &readings,
                &included,
                &spans,
                tail.as_ref().map(|t| t.copy(meter)).transpose()?,
                meter,
            )?;
            let value = match activation.at {
                None => timeline.at_origin(&signal, meter)?,
                Some(reading) => {
                    let m = &metas[reading];
                    super::super::signal::Timeline::value(
                        &signal,
                        m.dwell,
                        &ExactReal::Rational(reading_time(m)?.0),
                        meter,
                    )?
                }
            };
            if value == Tri::False {
                found = Some(decisive_of(meta, HybridCounterexampleKind::Formula)?);
                break 'search;
            }
        }
    }
    let Some(decisive) = found else {
        return reject(Rule::WitnessViolation, end_pointer);
    };
    if let Some(end) = &trace.end {
        if end.time != decisive.time || end.enclosure != decisive.enclosure {
            return reject(Rule::WitnessViolation, end_pointer);
        }
    }
    Ok(decisive)
}
