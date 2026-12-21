// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rules of `flowpipe` (FSpec FR-652 "Rules of `flowpipe`"):
//! `box-shape`, `initial`, `picard`, `successor`, `jump`, `coverage`,
//! `claim`.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use filament_exact::Rational;
use fsl_semantics::check::{
    CheckedHybridClaim, CheckedHybridModel, CompareOp, HybridActivation, HybridClock, HybridHorizon,
};
use ix_trace_rs::implements;

use super::super::expand::Exp;
use super::super::interval::{Interval, Tri};
use super::super::trace::zero;
use super::super::{HybridCheck, HybridReplayRefusal};
use super::claim::{span, CapStatus, ClaimEval, Reading};
use super::machine::{
    advance, bound_form, conjuncts, copy_box, hull_boxes, tube, whole_box, within, Bx, Machine,
    ModeX, ModelX, Stop,
};
use super::wire::WireStep;
use super::{names, reject, shaped, step_pointer, At, Fail, ProofCoverage, Rule};
use fsl_replay_base::proof_result::bound_dimension::BoundDimension;

struct St {
    mode: usize,
    h: Rational,
    time: (Rational, Rational),
    bx: Bx,
    ap: Bx,
    from: Option<(usize, usize)>,
}

struct Dwell {
    first: usize,
    last: usize,
    mode: usize,
    depth: usize,
    from: Option<(usize, usize)>,
}

struct Layout {
    st: Vec<St>,
    dw: Vec<Dwell>,
    /// `S`, the start instants of each step.
    s: Vec<(Rational, Rational)>,
    /// The jump dwell leaving `(dwell, transition)`.
    jump_dwell: BTreeMap<(usize, usize), usize>,
}

impl Layout {
    fn new(steps: Vec<St>, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        let mut dw: Vec<Dwell> = Vec::new();
        for (k, step) in steps.iter().enumerate() {
            let starts = k == 0 || step.from.is_some() || step.mode != steps[k - 1].mode;
            if starts {
                let depth = step.from.map_or(0, |(parent, _)| dw[parent].depth + 1);
                dw.push(Dwell {
                    first: k,
                    last: k,
                    mode: step.mode,
                    depth,
                    from: step.from,
                });
            } else if let Some(current) = dw.last_mut() {
                current.last = k;
            }
        }
        let mut s: Vec<(Rational, Rational)> = Vec::with_capacity(steps.len());
        for dwell in &dw {
            for k in dwell.first..=dwell.last {
                let start = if k == dwell.first {
                    match dwell.from {
                        None => (zero(), zero()),
                        Some(_) => (meter.copy(&steps[k].time.0)?, meter.copy(&steps[k].time.1)?),
                    }
                } else {
                    let (lo, hi) = &s[k - 1];
                    (
                        meter.add(lo, &steps[k - 1].h)?,
                        meter.add(hi, &steps[k - 1].h)?,
                    )
                };
                s.push(start);
            }
        }
        let jump_dwell = dw
            .iter()
            .enumerate()
            .filter_map(|(d, dwell)| dwell.from.map(|from| (from, d)))
            .collect();
        Ok(Self {
            st: steps,
            dw,
            s,
            jump_dwell,
        })
    }

    /// The covered instants `C` of step `k`: `[S.lower, S.upper + h]`, no
    /// upper end for the last step of a closing dwell.
    fn covered(
        &self,
        k: usize,
        closing: bool,
        meter: &HybridCheck<'_>,
    ) -> Result<(Rational, Option<Rational>), HybridReplayRefusal> {
        let (lo, hi) = &self.s[k];
        let last = self.dw.iter().any(|d| d.last == k);
        if closing && last {
            Ok((meter.copy(lo)?, None))
        } else {
            Ok((meter.copy(lo)?, Some(meter.add(hi, &self.st[k].h)?)))
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Ending {
    reaches: bool,
    empties: bool,
    closes: bool,
}

fn interval_of(
    time: &(Rational, Rational),
    meter: &HybridCheck<'_>,
) -> Result<Interval, HybridReplayRefusal> {
    Ok(Interval {
        lower: Some(meter.copy(&time.0)?),
        upper: Some(meter.copy(&time.1)?),
    })
}

/// The contracted advance of step `k`: `None` when empty.
fn next_box(
    machine: &mut Machine<'_, '_>,
    mx: &ModelX,
    lay: &Layout,
    k: usize,
) -> Result<Option<Bx>, Stop> {
    let step = &lay.st[k];
    let mode: &ModeX = &mx.modes[step.mode];
    let rates = machine.rates(mode, &step.ap)?;
    let advanced = advance(&step.bx, &step.h, &rates, machine.meter())?;
    machine.contract(&[&mode.invariant], advanced)
}

fn endings(
    machine: &mut Machine<'_, '_>,
    mx: &ModelX,
    lay: &Layout,
    horizon: &Rational,
) -> Result<Vec<Ending>, Fail> {
    let meter = machine.meter();
    let mut out = Vec::new();
    for dwell in &lay.dw {
        let pointer = step_pointer(dwell.last);
        let last = &lay.st[dwell.last];
        let reaches =
            meter.compare(&meter.add(&lay.s[dwell.last].0, &last.h)?, horizon)? != Ordering::Less;
        let next = next_box(machine, mx, lay, dwell.last).at(&pointer)?;
        let (empties, closes) = match next {
            None => (true, false),
            Some(next) => (
                false,
                meter.compare(&last.h, &zero())? == Ordering::Greater
                    && within(&next, &last.bx, meter)?,
            ),
        };
        out.push(Ending {
            reaches,
            empties,
            closes,
        });
    }
    Ok(out)
}

fn contains(
    time: &(Rational, Rational),
    need: &Interval,
    meter: &HybridCheck<'_>,
) -> Result<bool, HybridReplayRefusal> {
    Ok(match (&need.lower, &need.upper) {
        (Some(l), Some(u)) => {
            meter.compare(&time.0, l)? != Ordering::Greater
                && meter.compare(&time.1, u)? != Ordering::Less
        }
        _ => false,
    })
}

/// Prove that every endpoint lies on a fixed invariant face with strictly
/// outward flow. Bounds depending on moving coordinates cannot prove this.
#[implements("FR-751-AC-9")]
fn forced_flow_end(
    machine: &mut Machine<'_, '_>,
    mode: &ModeX,
    endpoint: &Bx,
    region: &Bx,
) -> Result<bool, Stop> {
    if machine.tri(&mode.invariant, endpoint)? != Tri::True {
        return Ok(false);
    }
    let mut bounds = Vec::new();
    conjuncts(&mode.invariant, &mut bounds);
    for conjunct in bounds {
        let Some((i, bound, op)) = bound_form(conjunct) else {
            continue;
        };
        if bound.any_node(|node| matches!(node, Exp::Conditional(..) | Exp::Recursive(_)))
            || (0..endpoint.len()).any(|j| {
                bound.reads_variable(j)
                    && !matches!(&mode.rates[j], Exp::Number(rate) if rate.is_zero())
            })
        {
            continue;
        }
        if !machine.defined(bound, endpoint)?.is_yes()
            || !machine.defined(&mode.rates[i], region)?.is_yes()
            || !machine.strictly_decided(&mode.rates[i], region, false)?
        {
            continue;
        }
        let limit = machine.num(bound, endpoint)?;
        let rate = machine.num(&mode.rates[i], region)?;
        let meter = machine.meter();
        let at_least = |a: Option<&Rational>, b: Option<&Rational>, order: Ordering| match (a, b) {
            (Some(a), Some(b)) => Ok::<bool, HybridReplayRefusal>(meter.compare(a, b)? != order),
            _ => Ok(false),
        };
        let zero = zero();
        let upper = matches!(op, CompareOp::Le | CompareOp::Eq)
            && at_least(
                endpoint[i].lower.as_ref(),
                limit.upper.as_ref(),
                Ordering::Less,
            )?
            && match rate.lower.as_ref() {
                Some(r) => meter.compare(r, &zero)? == Ordering::Greater,
                None => false,
            };
        let lower = matches!(op, CompareOp::Ge | CompareOp::Eq)
            && at_least(
                endpoint[i].upper.as_ref(),
                limit.lower.as_ref(),
                Ordering::Greater,
            )?
            && match rate.upper.as_ref() {
                Some(r) => meter.compare(r, &zero)? == Ordering::Less,
                None => false,
            };
        if upper || lower {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The narrowed jump time `N` of the transition `t` of dwell `dwell`
/// (FSpec FR-652 "Following transitions").
pub(super) fn narrowed_over(
    machine: &mut Machine<'_, '_>,
    mx: &ModelX,
    mode_index: usize,
    transition: usize,
    first_bx: &Bx,
    s_first: &(Rational, Rational),
    horizon: &Rational,
) -> Result<Option<Option<Interval>>, Stop> {
    let mode = &mx.modes[mode_index];
    let guard = &mode.transitions[transition].guard;
    let mut list = Vec::new();
    conjuncts(guard, &mut list);
    for conjunct in list {
        let Some((x, c, CompareOp::Eq)) = bound_form(conjunct) else {
            continue;
        };
        let constant = !c.any_node(|node| {
            matches!(
                node,
                Exp::Variable(_)
                    | Exp::Activation(_)
                    | Exp::Capture(_)
                    | Exp::Conditional(..)
                    | Exp::Recursive(_)
                    | Exp::Parameter(_)
            )
        });
        if !constant || x >= mode.rates.len() {
            continue;
        }
        let rate = &mode.rates[x];
        let reads_fixed = (0..mx.n).all(|j| {
            !rate.reads_variable(j) || matches!(&mode.rates[j], Exp::Number(q) if q.is_zero())
        });
        if !reads_fixed
            || rate.any_node(|node| matches!(node, Exp::Conditional(..) | Exp::Recursive(_)))
        {
            continue;
        }
        let r = machine.num(rate, first_bx)?;
        if r.contains_zero() {
            continue;
        }
        let value = machine.num(c, first_bx)?;
        let meter = machine.meter();
        let numerator = value.add(&first_bx[x].neg(meter)?, meter)?;
        let quotient = numerator.div(&r, meter)?;
        let shifted = quotient.add(&interval_of(s_first, meter)?, meter)?;
        let window = Interval {
            lower: Some(zero()),
            upper: Some(meter.copy(horizon)?),
        };
        return Ok(Some(shifted.intersect(&window, meter)?));
    }
    Ok(None)
}

/// The narrowed jump time of dwell `dwell`'s transition `transition`.
fn narrowed(
    machine: &mut Machine<'_, '_>,
    mx: &ModelX,
    lay: &Layout,
    dwell: &Dwell,
    transition: usize,
    horizon: &Rational,
) -> Result<Option<Option<Interval>>, Stop> {
    narrowed_over(
        machine,
        mx,
        dwell.mode,
        transition,
        &lay.st[dwell.first].bx,
        &lay.s[dwell.first],
        horizon,
    )
}

#[implements("FR-751-AC-9", "FR-751-AC-10")]
pub(super) fn check(
    machine: &mut Machine<'_, '_>,
    mx: &ModelX,
    model: &CheckedHybridModel,
    claim: &CheckedHybridClaim,
    steps: &[WireStep],
    coverage: Option<&ProofCoverage>,
    initial_containment: bool,
) -> Result<(), Fail> {
    let variable_names = names(model);
    let n = mx.n;
    let meter = machine.meter();
    // 1: box-shape
    let mut typed = Vec::with_capacity(steps.len());
    for (k, step) in steps.iter().enumerate() {
        machine.visit_box().at(&step_pointer(k))?;
        let Some(bx) = shaped(&step.bx, &variable_names, meter)? else {
            return reject(Rule::BoxShape, format!("{}/box", step_pointer(k)));
        };
        let Some(ap) = shaped(&step.apriori, &variable_names, meter)? else {
            return reject(Rule::BoxShape, format!("{}/apriori", step_pointer(k)));
        };
        typed.push(St {
            mode: step.mode,
            h: meter.copy(&step.step)?,
            time: (meter.copy(&step.time.lower)?, meter.copy(&step.time.upper)?),
            bx,
            ap,
            from: step.from,
        });
    }
    let lay = Layout::new(typed, meter)?;
    let Some(coverage) = coverage else {
        return reject(Rule::Coverage, step_pointer(0));
    };
    let horizon = &coverage.horizon;
    let jumps = usize::try_from(coverage.jumps).unwrap_or(usize::MAX);

    // 2: initial
    for dwell in lay.dw.iter().filter(|dwell| dwell.from.is_none()) {
        let first = &lay.st[dwell.first];
        if !first.time.0.is_zero() || first.time.1 != first.h {
            return reject(Rule::Initial, step_pointer(dwell.first));
        }
    }
    for (mode, condition) in mx.initial.iter().filter(|_| initial_containment) {
        let invariant = &mx.modes[*mode].invariant;
        let dwell = lay
            .dw
            .iter()
            .find(|dwell| dwell.from.is_none() && dwell.mode == *mode);
        let at = dwell.map_or_else(|| step_pointer(0), |dwell| step_pointer(dwell.first));
        let Some(hull) = machine.hull(&[condition, invariant], n).at(&at)? else {
            continue;
        };
        let defined = machine.defined(condition, &hull).at(&at)?.is_yes()
            && machine.defined(invariant, &hull).at(&at)?.is_yes();
        match dwell {
            Some(dwell) if defined && within(&hull, &lay.st[dwell.first].bx, meter)? => {}
            _ => return reject(Rule::Initial, at),
        }
    }

    // 3: picard
    for (k, step) in lay.st.iter().enumerate() {
        let at = step_pointer(k);
        let mode = &mx.modes[step.mode];
        if !machine
            .picard_holds(mode, &step.bx, &step.ap, &step.h)
            .at(&at)?
        {
            return reject(Rule::Picard, at);
        }
    }

    // 4: successor
    for dwell in &lay.dw {
        for k in dwell.first + 1..=dwell.last {
            let at = step_pointer(k);
            let expected = meter.add(&lay.s[k].1, &lay.st[k].h)?;
            if lay.st[k].time.0 != lay.s[k].0 || lay.st[k].time.1 != expected {
                return reject(Rule::Successor, at);
            }
            let next = next_box(machine, mx, &lay, k - 1).at(&at)?;
            if let Some(next) = next {
                if !within(&next, &lay.st[k].bx, meter)? {
                    return reject(Rule::Successor, at);
                }
            }
        }
    }

    let ends = endings(machine, mx, &lay, horizon)?;
    // 5: jump
    for (d, dwell) in lay.dw.iter().enumerate() {
        if dwell.depth >= jumps {
            continue;
        }
        let mode = &mx.modes[dwell.mode];
        for (t, transition) in mode.transitions.iter().enumerate() {
            let target = &mx.modes[transition.target];
            let mut scope: Vec<usize> = Vec::new();
            for (k, sample) in lay
                .s
                .iter()
                .enumerate()
                .take(dwell.last + 1)
                .skip(dwell.first)
            {
                if meter.compare(&sample.0, horizon)? != Ordering::Greater {
                    meter.growth(&mut scope, 1)?;
                    scope.push(k);
                }
            }
            for k in &scope {
                let at = step_pointer(*k);
                if !machine
                    .defined(&transition.guard, &lay.st[*k].ap)
                    .at(&at)?
                    .is_yes()
                {
                    return reject(Rule::Jump, at);
                }
            }
            let mut fired: Vec<(usize, Bx)> = Vec::new();
            for k in &scope {
                let at = step_pointer(*k);
                if let Some((g, post)) = machine
                    .fire(transition, &lay.st[*k].ap, &target.invariant)
                    .at(&at)?
                {
                    for (_, _, reset) in &transition.resets {
                        if !machine.defined(reset, &g).at(&at)?.is_yes() {
                            return reject(Rule::Jump, at);
                        }
                    }
                    meter.growth(&mut fired, 1)?;
                    fired.push((*k, post));
                }
            }
            let Some((first_fired, _)) = fired.first() else {
                continue;
            };
            let Some(jump_dwell) = lay.jump_dwell.get(&(d, t)) else {
                return reject(Rule::Jump, step_pointer(*first_fired));
            };
            let j = lay.dw[*jump_dwell].first;
            let at = step_pointer(j);
            let mut posts = fired.iter().map(|(_, post)| post);
            let mut hull = match posts.next() {
                Some(seed) => copy_box(seed, meter)?,
                None => Vec::new(),
            };
            for post in posts {
                hull = hull_boxes(&hull, post, meter)?;
            }
            if !within(&hull, &lay.st[j].bx, meter)? {
                return reject(Rule::Jump, at);
            }
            let need = match narrowed(machine, mx, &lay, dwell, t, horizon).at(&at)? {
                Some(window) => window,
                None => {
                    let mut low: Option<Rational> = None;
                    let mut high: Option<Rational> = Some(zero());
                    for (k, _) in &fired {
                        let (lo, hi) = lay.covered(*k, ends[d].closes, meter)?;
                        low = Some(match low {
                            None => lo,
                            Some(l) => meter.min(&l, &lo)?,
                        });
                        high = match (high, hi) {
                            (Some(a), Some(b)) => Some(meter.max(&a, &b)?),
                            _ => None,
                        };
                    }
                    Some(Interval {
                        lower: low,
                        upper: Some(match high {
                            None => meter.copy(horizon)?,
                            Some(h) => meter.min(&h, horizon)?,
                        }),
                    })
                }
            };
            if let Some(need) = need {
                if !contains(&lay.st[j].time, &need, meter)? {
                    return reject(Rule::Jump, at);
                }
            }
        }
    }

    // 6: coverage
    for (d, dwell) in lay.dw.iter().enumerate() {
        if dwell.depth > jumps {
            return reject(Rule::Coverage, step_pointer(dwell.first));
        }
        let end = ends[d];
        if !(end.reaches || end.empties || end.closes) {
            return reject(Rule::Coverage, step_pointer(dwell.last));
        }
        let mode = &mx.modes[dwell.mode];
        let can_fire = |machine: &mut Machine<'_, '_>, k: usize| -> Result<bool, Fail> {
            let at = step_pointer(k);
            for transition in &mode.transitions {
                let target = &mx.modes[transition.target];
                if machine
                    .fire(transition, &lay.st[k].ap, &target.invariant)
                    .at(&at)?
                    .is_some()
                {
                    return Ok(true);
                }
            }
            Ok(false)
        };
        if coverage.exhaustive.contains(&BoundDimension::Time) && dwell.depth == jumps {
            for (offset, step) in lay.s[dwell.first..=dwell.last].iter().enumerate() {
                let k = dwell.first + offset;
                if meter.compare(&step.0, horizon)? != Ordering::Greater && can_fire(machine, k)? {
                    return reject(Rule::Coverage, step_pointer(k));
                }
            }
        }
        if coverage.exhaustive.contains(&BoundDimension::Jumps) && dwell.depth < jumps {
            if !(end.empties || end.closes) {
                return reject(Rule::Coverage, step_pointer(dwell.last));
            }
            for k in dwell.first..=dwell.last {
                if can_fire(machine, k)? {
                    let (_, upper) = lay.covered(k, end.closes, meter)?;
                    let beyond = match &upper {
                        None => true,
                        Some(u) => meter.compare(u, horizon)? == Ordering::Greater,
                    };
                    if beyond {
                        return reject(Rule::Coverage, step_pointer(k));
                    }
                }
            }
        }
    }

    // 7: claim
    claim_rule(machine, mx, claim, coverage, &lay, &ends)
}

#[implements("FSpec-FR-652-AC-5", "FSpec-FR-819-AC-1")]
#[implements("FR-751-AC-9", "FR-751-AC-10")]
fn claim_rule(
    machine: &mut Machine<'_, '_>,
    mx: &ModelX,
    claim: &CheckedHybridClaim,
    coverage: &ProofCoverage,
    lay: &Layout,
    ends: &[Ending],
) -> Result<(), Fail> {
    let root = "/certificate";
    let n = mx.n;
    let meter = machine.meter();
    let Some(horizon) = &claim.horizon else {
        return reject(Rule::Claim, root);
    };
    if !matches!(claim.activation, HybridActivation::Origin) {
        return reject(Rule::Claim, root);
    }
    if !coverage.covers_horizon(claim.clock, horizon, meter)? {
        return reject(Rule::Coverage, step_pointer(0));
    }
    let eval = ClaimEval::build(machine, claim, n).at(root)?;
    // The initial states: the hull of the initial entries' hulls.
    let mut initial: Option<Bx> = None;
    for (mode, condition) in &mx.initial {
        let invariant = &mx.modes[*mode].invariant;
        if let Some(hull) = machine.hull(&[condition, invariant], n).at(root)? {
            initial = Some(match initial {
                None => hull,
                Some(previous) => hull_boxes(&previous, &hull, meter)?,
            });
        }
    }
    let Some(initial) = initial else {
        return reject(Rule::Claim, root);
    };
    let (ctx, status) = eval
        .context(machine, &initial, &whole_box(n, meter)?)
        .at(root)?;
    if !matches!(status, CapStatus::Ok) {
        return reject(Rule::Claim, root);
    }
    let mut closing = vec![false; lay.dw.len()];
    for (d, end) in ends.iter().enumerate() {
        closing[d] = end.closes;
    }
    // may-end flags
    let mut may_end = vec![false; lay.st.len()];
    let mut mandatory_jump = vec![false; lay.st.len()];
    for (k, step) in lay.st.iter().enumerate() {
        let at = step_pointer(k);
        let mode = &mx.modes[step.mode];
        let rates = machine.rates(mode, &step.ap).at(&at)?;
        let region = tube(&step.bx, &step.h, &rates, meter)?;
        let inside = machine.tri(&mode.invariant, &region).at(&at)? == Tri::True;
        let last_of = lay.dw.iter().position(|d| d.last == k);
        let ending = last_of.is_some_and(|d| ends[d].empties || ends[d].closes);
        let reaches = last_of.is_some_and(|d| ends[d].reaches);
        let is_last_of_dwell = last_of.is_some_and(|d| lay.dw[d].last == k);
        let has_jump_child_at_endpoint = if let Some(dwell) = last_of.filter(|_| is_last_of_dwell) {
            let endpoint = meter.add(&lay.s[k].0, &step.h)?;
            let source_end_is_exact = lay.s[k].0 == lay.s[k].1;
            lay.jump_dwell.get(&(dwell, 0)).is_some_and(|child_index| {
                let child = &lay.dw[*child_index];
                let (child_low, child_high) = &lay.s[child.first];
                source_end_is_exact && *child_low == endpoint && *child_high == endpoint
            })
        } else {
            false
        };
        let has_mandatory_successor = if (ending || reaches)
            && inside
            && is_last_of_dwell
            && mode.transitions.len() == 1
            && has_jump_child_at_endpoint
        {
            let endpoint = next_box(machine, mx, lay, k).at(&at)?;
            if let Some(endpoint) = endpoint {
                let transition = &mode.transitions[0];
                let target = &mx.modes[transition.target];
                forced_flow_end(machine, mode, &endpoint, &step.ap).at(&at)?
                    && machine
                        .definitely_enabled(transition, &endpoint, &target.invariant)
                        .at(&at)?
            } else {
                false
            }
        } else {
            false
        };
        // FR-193 reads finite maximal behaviours by repeating their last
        // state. Only a boundary that forces flow to stop, together with an
        // enabled sole successor, rules out a source reading at this instant.
        // A checked child must also start at the exact shared endpoint.
        mandatory_jump[k] = has_mandatory_successor;
        may_end[k] = !inside || (ending && !has_mandatory_successor);
    }
    let mut readings: Vec<Reading> = Vec::new();
    let region_end: Rational;
    let spans = match (claim.clock, horizon) {
        (HybridClock::ModelTime, HybridHorizon::Seconds(r)) => {
            region_end = meter.copy(r)?;
            for (k, step) in lay.st.iter().enumerate() {
                let at = step_pointer(k);
                let vals = eval.atoms_over(machine, &step.ap, &ctx).at(&at)?;
                let d = lay
                    .dw
                    .iter()
                    .position(|d| d.first <= k && k <= d.last)
                    .unwrap_or(0);
                let (lo, hi) = lay.covered(k, closing[d] && !mandatory_jump[k], meter)?;
                meter.growth(&mut readings, 1)?;
                readings.push(Reading {
                    step: k,
                    segment: 0,
                    lo,
                    hi: if may_end[k] { None } else { hi },
                    hi_closed: !mandatory_jump[k],
                    vals,
                });
            }
            vec![span(&zero(), r, meter)?]
        }
        (HybridClock::ModelSteps, HybridHorizon::Positions(count)) => {
            let positions = usize::try_from(*count).unwrap_or(usize::MAX);
            region_end = meter.rational_u64(*count)?;
            let mut spans = Vec::new();
            for p in 0..=positions {
                let at = meter.rational_usize(p)?;
                meter.growth(&mut spans, 1)?;
                spans.push(span(&at, &at, meter)?);
            }
            for p in 0..=positions {
                let instant = meter.rational_usize(p)?;
                for (d, dwell) in lay.dw.iter().enumerate() {
                    let first = dwell.first;
                    let mut sources: Vec<(usize, bool)> = Vec::new();
                    if dwell.depth == p {
                        sources.push((first, false));
                    }
                    if dwell.depth < p {
                        for (k, may_end_here) in may_end
                            .iter()
                            .enumerate()
                            .take(dwell.last + 1)
                            .skip(dwell.first)
                        {
                            if *may_end_here {
                                sources.push((k, true));
                            }
                        }
                        if closing[d] {
                            sources.push((first, false));
                        }
                    }
                    for (k, apriori) in sources {
                        let at = step_pointer(k);
                        let state = if apriori {
                            &lay.st[k].ap
                        } else {
                            &lay.st[k].bx
                        };
                        let vals = eval.atoms_over(machine, state, &ctx).at(&at)?;
                        meter.growth(&mut readings, 1)?;
                        readings.push(Reading {
                            step: k,
                            segment: p,
                            lo: meter.copy(&instant)?,
                            hi: Some(meter.copy(&instant)?),
                            hi_closed: true,
                            vals,
                        });
                    }
                }
            }
            spans
        }
        _ => return reject(Rule::Claim, root),
    };
    let all: Vec<usize> = (0..readings.len()).collect();
    let (_, _, value) = eval.value(&readings, &all, &spans, None, meter)?;
    let bad = |reading: &Reading| {
        reading
            .vals
            .iter()
            .any(|(tri, def)| !def.is_yes() || *tri != Tri::True)
    };
    let mut defined = true;
    let mut first_bad: Option<usize> = None;
    let mut first_read: Option<usize> = None;
    for reading in &readings {
        if meter.compare(&reading.lo, &region_end)? == Ordering::Greater {
            continue;
        }
        defined &= reading.vals.iter().all(|(_, def)| def.is_yes());
        first_read = Some(first_read.map_or(reading.step, |step| step.min(reading.step)));
        if bad(reading) {
            first_bad = Some(first_bad.map_or(reading.step, |step| step.min(reading.step)));
        }
    }
    if value == Tri::True && defined {
        return Ok(());
    }
    reject(
        Rule::Claim,
        step_pointer(first_bad.or(first_read).unwrap_or(0)),
    )
}
