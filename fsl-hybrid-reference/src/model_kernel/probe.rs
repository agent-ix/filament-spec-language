// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-only search probe over the original admitted native flowpipe.
//!
//! This is never evidence acceptance. Initial containment is deliberately
//! omitted, while every preceding flowpipe rule still gates claim rejection.

use filament_checked::model::function::CheckedFunctions;
use filament_exact::{Integer, OrderingOperator, Rational, RationalArithmetic};
use fsl_replay::{
    BoundDimension, HybridBox, HybridCertificate, HybridCertificateBody, HybridCertificateBox,
    HybridCertificateStep, HybridInterval, HybridProbeOutcome, HybridProofCoverage, HybridTri,
};
use fsl_semantics::check::CheckedHybridModel;
use fsl_semantics::check::{
    CheckedHybridClaim, HybridActivation, HybridClock, HybridFormula, HybridHorizon,
};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::ops::ControlFlow;

use super::captures::{self, Status};
use super::definedness::{self, Def};
use super::expression::{self, Reads};
use super::interval;
use super::reader::Reader;
use super::resources::{Resources, Stop};
use super::source::{Cursor, Source};
use super::temporal::{self, Cell, Signal, Spans};

fn zero(resources: &Resources<'_>) -> Result<Rational, Stop> {
    Ok(resources.numbers().from_integer(&Integer::zero())?)
}
fn position(index: usize, resources: &Resources<'_>) -> Result<Rational, Stop> {
    Ok(resources
        .numbers()
        .from_integer(&Integer::from(u64::try_from(index).unwrap_or(u64::MAX)))?)
}

/// Only algorithm indices and derived clock starts are retained here. Native
/// certificate steps and their fields remain in their sole stored owner.
struct Dwell {
    first: usize,
    last: usize,
    depth: usize,
}
struct Layout {
    boxes: Vec<HybridBox>,
    apriori: Vec<HybridBox>,
    starts: Vec<(Rational, Rational)>,
    dwells: Vec<Dwell>,
    jump: BTreeMap<(usize, usize), usize>,
}

fn shaped(bx: &HybridCertificateBox, reader: &Reader<'_, '_>) -> Result<Option<HybridBox>, Stop> {
    if bx.0.len() != reader.model.variables.len() {
        return Ok(None);
    }
    let mut result = Vec::with_capacity(reader.model.variables.len());
    for variable in &reader.model.variables {
        reader.resources.poll()?;
        let mut found = None;
        for (name, value) in &bx.0 {
            reader.resources.poll()?;
            if name == variable.name.as_str() {
                found = Some(value);
                break;
            }
        }
        let Some(value) = found else {
            return Ok(None);
        };
        if !reader.resources.numbers().compare(
            &value.lower,
            &value.upper,
            OrderingOperator::LessOrEqual,
        )? {
            return Ok(None);
        }
        result.push(HybridInterval {
            lower: Some(reader.resources.numbers().copy_rational(&value.lower)?),
            upper: Some(reader.resources.numbers().copy_rational(&value.upper)?),
        });
    }
    Ok(Some(result))
}

impl Layout {
    fn derive(
        steps: &[HybridCertificateStep],
        reader: &Reader<'_, '_>,
    ) -> Result<Option<Self>, Stop> {
        let mut boxes = Vec::with_capacity(steps.len());
        let mut apriori = Vec::with_capacity(steps.len());
        for step in steps {
            reader.resources.poll()?;
            let Some(bx) = shaped(&step.bx, reader)? else {
                return Ok(None);
            };
            let Some(ap) = shaped(&step.apriori, reader)? else {
                return Ok(None);
            };
            boxes.push(bx);
            apriori.push(ap);
        }
        let mut dwells: Vec<Dwell> = Vec::new();
        for (index, step) in steps.iter().enumerate() {
            reader.resources.poll()?;
            if index == 0 || step.from.is_some() || step.mode != steps[index - 1].mode {
                let depth = step.from.map_or(0, |(parent, _)| dwells[parent].depth + 1);
                dwells.push(Dwell {
                    first: index,
                    last: index,
                    depth,
                });
            } else if let Some(dwell) = dwells.last_mut() {
                dwell.last = index;
            }
        }
        let mut starts: Vec<(Rational, Rational)> = Vec::with_capacity(steps.len());
        let mut jump = BTreeMap::new();
        for (index, dwell) in dwells.iter().enumerate() {
            if let Some(from) = steps[dwell.first].from {
                jump.insert(from, index);
            }
            for at in dwell.first..=dwell.last {
                reader.resources.poll()?;
                starts.push(if at == dwell.first {
                    if steps[at].from.is_some() {
                        (
                            reader
                                .resources
                                .numbers()
                                .copy_rational(&steps[at].time.lower)?,
                            reader
                                .resources
                                .numbers()
                                .copy_rational(&steps[at].time.upper)?,
                        )
                    } else {
                        let zero = zero(&reader.resources)?;
                        (reader.resources.numbers().copy_rational(&zero)?, zero)
                    }
                } else {
                    (
                        reader
                            .resources
                            .numbers()
                            .rational_arithmetic(RationalArithmetic::Add(
                                &starts[at - 1].0,
                                &steps[at - 1].step,
                            ))?,
                        reader
                            .resources
                            .numbers()
                            .rational_arithmetic(RationalArithmetic::Add(
                                &starts[at - 1].1,
                                &steps[at - 1].step,
                            ))?,
                    )
                });
            }
        }
        Ok(Some(Self {
            boxes,
            apriori,
            starts,
            dwells,
            jump,
        }))
    }

    fn covered(
        &self,
        steps: &[HybridCertificateStep],
        index: usize,
        closing: bool,
        resources: &Resources<'_>,
    ) -> Result<(Rational, Option<Rational>), Stop> {
        let mut last = false;
        for dwell in &self.dwells {
            resources.poll()?;
            if dwell.last == index {
                last = true;
                break;
            }
        }
        Ok((
            resources.numbers().copy_rational(&self.starts[index].0)?,
            if closing && last {
                None
            } else {
                Some(
                    resources
                        .numbers()
                        .rational_arithmetic(RationalArithmetic::Add(
                            &self.starts[index].1,
                            &steps[index].step,
                        ))?,
                )
            },
        ))
    }
}

#[derive(Clone, Copy)]
struct Ending {
    reaches: bool,
    empty: bool,
    closes: bool,
}

#[implements("FSpec-FR-652-AC-20")]
fn endings(
    reader: &mut Reader<'_, '_>,
    steps: &[HybridCertificateStep],
    layout: &Layout,
    horizon: &Rational,
) -> Result<Vec<Ending>, Stop> {
    let mut result = Vec::with_capacity(layout.dwells.len());
    for dwell in &layout.dwells {
        reader.resources.poll()?;
        let at = dwell.last;
        let step = &steps[at];
        let finish = reader
            .resources
            .numbers()
            .rational_arithmetic(RationalArithmetic::Add(&layout.starts[at].0, &step.step))?;
        let reaches = reader.resources.numbers().compare(
            &finish,
            horizon,
            OrderingOperator::GreaterOrEqual,
        )?;
        let next = reader.next_box(
            step.mode,
            &layout.boxes[at],
            &layout.apriori[at],
            &step.step,
        )?;
        let (empty, closes) = match next {
            None => (true, false),
            Some(next) => {
                let positive = reader.resources.numbers().compare(
                    &step.step,
                    &zero(&reader.resources)?,
                    OrderingOperator::Greater,
                )?;
                (
                    false,
                    positive
                        && crate::box_arithmetic::box_within(
                            &next,
                            &layout.boxes[at],
                            &reader.resources,
                        )?,
                )
            }
        };
        result.push(Ending {
            reaches,
            empty,
            closes,
        });
    }
    Ok(result)
}

fn can_fire(
    reader: &mut Reader<'_, '_>,
    steps: &[HybridCertificateStep],
    layout: &Layout,
    at: usize,
) -> Result<bool, Stop> {
    for transition in 0..reader.transitions(steps[at].mode) {
        reader.resources.poll()?;
        if reader
            .fire(steps[at].mode, transition, &layout.apriori[at])?
            .is_some()
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// All non-claim rules, in their original refusal and charged-read order.
#[implements(
    "FSpec-FR-652-AC-5",
    "FSpec-FR-652-AC-10",
    "FSpec-FR-652-AC-11",
    "FSpec-FR-652-AC-12",
    "FSpec-FR-652-AC-13",
    "FSpec-FR-652-AC-19",
    "FSpec-FR-652-AC-22"
)]
fn prefix(
    reader: &mut Reader<'_, '_>,
    steps: &[HybridCertificateStep],
    coverage: &HybridProofCoverage,
    layout: &Layout,
) -> Result<Option<Vec<Ending>>, Stop> {
    let horizon = &coverage.horizon;
    let jumps = usize::try_from(coverage.jumps).unwrap_or(usize::MAX);
    for dwell in &layout.dwells {
        reader.resources.poll()?;
        let first = &steps[dwell.first];
        let initial_zero = zero(&reader.resources)?;
        if first.from.is_none()
            && (!reader
                .resources
                .numbers()
                .equal(&first.time.lower, &initial_zero)?
                || !reader
                    .resources
                    .numbers()
                    .equal(&first.time.upper, &first.step)?)
        {
            return Ok(None);
        }
    }
    // The producer search probe deliberately does not establish that its
    // first boxes contain every original initial state.
    for (index, step) in steps.iter().enumerate() {
        reader.resources.poll()?;
        if !reader.picard_holds(
            step.mode,
            &layout.boxes[index],
            &layout.apriori[index],
            &step.step,
        )? {
            return Ok(None);
        }
    }
    for dwell in &layout.dwells {
        reader.resources.poll()?;
        for index in dwell.first + 1..=dwell.last {
            reader.resources.poll()?;
            let step = &steps[index];
            let upper = reader
                .resources
                .numbers()
                .rational_arithmetic(RationalArithmetic::Add(
                    &layout.starts[index].1,
                    &step.step,
                ))?;
            if !reader
                .resources
                .numbers()
                .equal(&step.time.lower, &layout.starts[index].0)?
                || !reader.resources.numbers().equal(&step.time.upper, &upper)?
            {
                return Ok(None);
            }
            if let Some(next) = reader.next_box(
                steps[index - 1].mode,
                &layout.boxes[index - 1],
                &layout.apriori[index - 1],
                &steps[index - 1].step,
            )? {
                if !crate::box_arithmetic::box_within(
                    &next,
                    &layout.boxes[index],
                    &reader.resources,
                )? {
                    return Ok(None);
                }
            }
        }
    }
    let endings = endings(reader, steps, layout, horizon)?;
    for (dwell_index, dwell) in layout.dwells.iter().enumerate() {
        reader.resources.poll()?;
        if dwell.depth >= jumps {
            continue;
        }
        let mode = steps[dwell.first].mode;
        for transition in 0..reader.transitions(mode) {
            reader.resources.poll()?;
            let mut scope = Vec::new();
            for index in dwell.first..=dwell.last {
                reader.resources.poll()?;
                if reader.resources.numbers().compare(
                    &layout.starts[index].0,
                    horizon,
                    OrderingOperator::LessOrEqual,
                )? {
                    scope.push(index);
                }
            }
            for index in &scope {
                reader.resources.poll()?;
                if !reader.guard_defined(mode, transition, &layout.apriori[*index])? {
                    return Ok(None);
                }
            }
            let mut fired = Vec::new();
            for index in scope {
                reader.resources.poll()?;
                if let Some(value) = reader.fire(mode, transition, &layout.apriori[index])? {
                    if !reader.resets_defined(mode, transition, &value.guarded)? {
                        return Ok(None);
                    }
                    fired.push((index, value.post));
                }
            }
            if fired.is_empty() {
                continue;
            }
            let Some(jump) = layout.jump.get(&(dwell_index, transition)) else {
                return Ok(None);
            };
            let target = layout.dwells[*jump].first;
            let mut hull = reader.resources.numbers().copy_box(&fired[0].1)?;
            for (_, post) in fired.iter().skip(1) {
                reader.resources.poll()?;
                hull = crate::box_arithmetic::box_hull(&hull, post, &reader.resources)?;
            }
            if !crate::box_arithmetic::box_within(&hull, &layout.boxes[target], &reader.resources)?
            {
                return Ok(None);
            }
            let need = match reader.narrowed_time(
                mode,
                transition,
                &layout.boxes[dwell.first],
                &layout.starts[dwell.first],
                horizon,
            )? {
                Some(window) => window,
                None => {
                    let mut low: Option<Rational> = None;
                    let mut high = Some(zero(&reader.resources)?);
                    for (at, _) in &fired {
                        reader.resources.poll()?;
                        let (from, to) = layout.covered(
                            steps,
                            *at,
                            endings[dwell_index].closes,
                            &reader.resources,
                        )?;
                        low = Some(match low {
                            Some(old)
                                if reader.resources.numbers().compare(
                                    &old,
                                    &from,
                                    OrderingOperator::LessOrEqual,
                                )? =>
                            {
                                old
                            }
                            _ => from,
                        });
                        high = match (high, to) {
                            (Some(old), Some(to))
                                if reader.resources.numbers().compare(
                                    &old,
                                    &to,
                                    OrderingOperator::GreaterOrEqual,
                                )? =>
                            {
                                Some(old)
                            }
                            (Some(_), Some(to)) => Some(to),
                            _ => None,
                        };
                    }
                    let upper = match high {
                        Some(high)
                            if reader.resources.numbers().compare(
                                &high,
                                horizon,
                                OrderingOperator::LessOrEqual,
                            )? =>
                        {
                            high
                        }
                        _ => reader.resources.numbers().copy_rational(horizon)?,
                    };
                    Some(HybridInterval {
                        lower: low,
                        upper: Some(upper),
                    })
                }
            };
            if let Some(need) = need {
                let covered = match (&need.lower, &need.upper) {
                    (Some(lower), Some(upper)) => {
                        reader.resources.numbers().compare(
                            &steps[target].time.lower,
                            lower,
                            OrderingOperator::LessOrEqual,
                        )? && reader.resources.numbers().compare(
                            &steps[target].time.upper,
                            upper,
                            OrderingOperator::GreaterOrEqual,
                        )?
                    }
                    _ => false,
                };
                if !covered {
                    return Ok(None);
                }
            }
        }
    }
    for (dwell_index, dwell) in layout.dwells.iter().enumerate() {
        reader.resources.poll()?;
        let ending = endings[dwell_index];
        if dwell.depth > jumps || !(ending.reaches || ending.empty || ending.closes) {
            return Ok(None);
        }
        if coverage.exhaustive.contains(&BoundDimension::Time) && dwell.depth == jumps {
            for at in dwell.first..=dwell.last {
                reader.resources.poll()?;
                if reader.resources.numbers().compare(
                    &layout.starts[at].0,
                    horizon,
                    OrderingOperator::LessOrEqual,
                )? && can_fire(reader, steps, layout, at)?
                {
                    return Ok(None);
                }
            }
        }
        if coverage.exhaustive.contains(&BoundDimension::Jumps) && dwell.depth < jumps {
            if !(ending.empty || ending.closes) {
                return Ok(None);
            }
            for at in dwell.first..=dwell.last {
                reader.resources.poll()?;
                if can_fire(reader, steps, layout, at)? {
                    let (_, upper) = layout.covered(steps, at, ending.closes, &reader.resources)?;
                    if match upper {
                        Some(upper) => reader.resources.numbers().compare(
                            &upper,
                            horizon,
                            OrderingOperator::Greater,
                        )?,
                        None => true,
                    } {
                        return Ok(None);
                    }
                }
            }
        }
    }
    Ok(Some(endings))
}

struct Atoms<'s, 'g, 'r, 'm> {
    source: &'s mut Source<'g>,
    resources: &'r Resources<'m>,
    cursors: Vec<Cursor<'g>>,
}

impl<'g> filament_walk::Walk for Atoms<'_, 'g, '_, '_> {
    type Node = &'g HybridFormula;
    type Frame = ();
    type Stop = Stop;
    fn enter(
        &mut self,
        formula: Self::Node,
        below: &mut filament_walk::Children<'_, Self::Node>,
    ) -> ControlFlow<Self::Stop, Self::Frame> {
        if let Err(stop) = self.resources.poll() {
            return ControlFlow::Break(stop);
        }
        match formula {
            HybridFormula::Holds(term) => {
                let root = self.source.root(term);
                if let Err(stop) = self.source.validate(root, self.resources) {
                    return ControlFlow::Break(stop);
                }
                self.cursors.push(root);
            }
            HybridFormula::Not(value)
            | HybridFormula::Always(_, value)
            | HybridFormula::Eventually(_, value)
            | HybridFormula::Historically(_, value)
            | HybridFormula::Once(_, value) => below.push(value),
            HybridFormula::Logic(_, left, right)
            | HybridFormula::Until(_, left, right)
            | HybridFormula::Release(_, left, right)
            | HybridFormula::Since(_, left, right)
            | HybridFormula::Triggered(_, left, right) => {
                below.push(left);
                below.push(right);
            }
        }
        ControlFlow::Continue(())
    }
    fn exit(&mut self, (): Self::Frame) -> ControlFlow<Self::Stop> {
        ControlFlow::Continue(())
    }
}

struct Reading {
    segment: usize,
    low: Rational,
    high: Option<Rational>,
    values: Vec<(HybridTri, Def)>,
}

fn atoms_over<'g>(
    reader: &mut Reader<'g, '_>,
    atoms: &[Cursor<'g>],
    state: &HybridBox,
    context: &captures::Context<'_>,
) -> Result<Vec<(HybridTri, Def)>, Stop> {
    atoms
        .iter()
        .map(|atom| {
            definedness::reading(
                &mut reader.source,
                *atom,
                &context.reads(state),
                &zero(&reader.resources)?,
                &mut reader.resources,
            )
        })
        .collect()
}

fn signals(
    readings: &[Reading],
    spans: &Spans,
    count: usize,
    resources: &Resources<'_>,
) -> Result<Vec<Signal>, Stop> {
    let mut result = Vec::with_capacity(count);
    for atom in 0..count {
        resources.poll()?;
        let mut signal = Vec::with_capacity(spans.len());
        for (segment, span) in spans.iter().enumerate() {
            resources.poll()?;
            let here = readings
                .iter()
                .filter(|reading| reading.segment == segment)
                .collect::<Vec<_>>();
            let mut cuts = Vec::new();
            for reading in &here {
                resources.poll()?;
                cuts.push(resources.numbers().copy_rational(&reading.low)?);
                if let Some(high) = &reading.high {
                    cuts.push(resources.numbers().copy_rational(high)?);
                }
            }
            let mut cells = Vec::new();
            for (low, high, point) in temporal::partition(span, cuts, resources)? {
                resources.poll()?;
                let at = if point {
                    resources.numbers().copy_rational(&low)?
                } else {
                    let sum = resources
                        .numbers()
                        .rational_arithmetic(RationalArithmetic::Add(&low, &high))?;
                    let half = resources
                        .numbers()
                        .ratio(&Integer::one(), &Integer::from(2_i64))?;
                    resources
                        .numbers()
                        .rational_arithmetic(RationalArithmetic::Multiply(&sum, &half))?
                };
                let mut included = Vec::new();
                for reading in &here {
                    resources.poll()?;
                    let after_low = resources.numbers().compare(
                        &reading.low,
                        &at,
                        OrderingOperator::LessOrEqual,
                    )?;
                    let before_high = match &reading.high {
                        Some(high) => {
                            resources
                                .numbers()
                                .compare(&at, high, OrderingOperator::LessOrEqual)?
                        }
                        None => true,
                    };
                    if after_low && before_high {
                        included.push(reading.values[atom].0);
                    }
                }
                let mut all_true = !included.is_empty();
                for value in &included {
                    resources.poll()?;
                    if *value != HybridTri::True {
                        all_true = false;
                        break;
                    }
                }
                let mut all_false = !included.is_empty();
                if !all_true {
                    for value in &included {
                        resources.poll()?;
                        if *value != HybridTri::False {
                            all_false = false;
                            break;
                        }
                    }
                }
                let value = if all_true {
                    HybridTri::True
                } else if all_false {
                    HybridTri::False
                } else {
                    HybridTri::Unknown
                };
                cells.push(Cell {
                    low,
                    high,
                    point,
                    value,
                });
            }
            signal.push(cells);
        }
        result.push(signal);
    }
    Ok(result)
}

#[implements("FSpec-FR-652-AC-14")]
fn claim_rule<'g>(
    reader: &mut Reader<'g, '_>,
    claim: &'g CheckedHybridClaim,
    steps: &[HybridCertificateStep],
    layout: &Layout,
    endings: &[Ending],
) -> Result<bool, Stop> {
    let Some(horizon) = &claim.horizon else {
        return Ok(false);
    };
    if !matches!(claim.activation, HybridActivation::Origin) {
        return Ok(false);
    }
    let mut walk = Atoms {
        source: &mut reader.source,
        resources: &reader.resources,
        cursors: Vec::new(),
    };
    if let ControlFlow::Break(stop) = filament_walk::walk(&mut walk, &claim.formula) {
        return Err(stop);
    }
    let atoms = walk.cursors;
    captures::validate(&mut reader.source, claim, &reader.resources)?;
    let mut initial: Option<HybridBox> = None;
    for entry in &reader.model.initial {
        reader.resources.poll()?;
        let condition = reader.source.root(&entry.condition);
        let invariant = reader
            .source
            .root(&reader.model.modes[entry.mode.get()].invariant);
        if let Some(hull) = reader.contract(
            &[condition, invariant],
            std::iter::repeat_with(interval::whole)
                .take(reader.variables())
                .collect(),
        )? {
            initial = Some(match initial {
                None => hull,
                Some(previous) => {
                    crate::box_arithmetic::box_hull(&previous, &hull, &reader.resources)?
                }
            });
        }
    }
    let Some(initial) = initial else {
        return Ok(false);
    };
    let activation = std::iter::repeat_with(interval::whole)
        .take(reader.variables())
        .collect();
    let (context, status) = captures::context(
        &mut reader.source,
        claim,
        &initial,
        &activation,
        &mut reader.resources,
    )?;
    if !matches!(status, Status::Ready) {
        return Ok(false);
    }
    let mut may_end = Vec::with_capacity(steps.len());
    for (at, step) in steps.iter().enumerate() {
        reader.resources.poll()?;
        let rates = reader.rates(step.mode, &layout.apriori[at])?;
        let region = crate::box_arithmetic::box_tube(
            &layout.boxes[at],
            &step.step,
            &rates,
            &reader.resources,
        )?;
        let invariant = reader.source.root(&reader.model.modes[step.mode].invariant);
        let inside = expression::read(
            &mut reader.source,
            invariant,
            &Reads {
                current: &region,
                activation: &[],
                captures: &[],
            },
            &zero(&reader.resources)?,
            &mut reader.resources,
        )?
        .truth()
            == HybridTri::True;
        let ending = layout
            .dwells
            .iter()
            .position(|dwell| dwell.last == at)
            .is_some_and(|dwell| endings[dwell].empty || endings[dwell].closes);
        may_end.push(!inside || ending);
    }
    let mut readings = Vec::new();
    let spans;
    let region_end;
    match (claim.clock, horizon) {
        (HybridClock::ModelTime, HybridHorizon::Seconds(horizon)) => {
            region_end = reader.resources.numbers().copy_rational(horizon)?;
            spans = vec![(
                zero(&reader.resources)?,
                reader.resources.numbers().copy_rational(horizon)?,
            )];
            for (at, _) in steps.iter().enumerate() {
                reader.resources.poll()?;
                let values = atoms_over(reader, &atoms, &layout.apriori[at], &context)?;
                let dwell = layout
                    .dwells
                    .iter()
                    .position(|dwell| dwell.first <= at && at <= dwell.last)
                    .unwrap_or(0);
                let (low, high) =
                    layout.covered(steps, at, endings[dwell].closes, &reader.resources)?;
                readings.push(Reading {
                    segment: 0,
                    low,
                    high: if may_end[at] { None } else { high },
                    values,
                });
            }
        }
        (HybridClock::ModelSteps, HybridHorizon::Positions(count)) => {
            let positions = usize::try_from(*count).unwrap_or(usize::MAX);
            region_end = reader
                .resources
                .numbers()
                .from_integer(&Integer::from(i64::try_from(*count).unwrap_or(i64::MAX)))?;
            let mut points = Vec::new();
            for at in 0..=positions {
                reader.resources.poll()?;
                let point = position(at, &reader.resources)?;
                points.push((reader.resources.numbers().copy_rational(&point)?, point));
            }
            spans = points;
            for at in 0..=positions {
                reader.resources.poll()?;
                for (dwell_index, dwell) in layout.dwells.iter().enumerate() {
                    reader.resources.poll()?;
                    let mut sources = Vec::new();
                    if dwell.depth == at {
                        sources.push((dwell.first, false));
                    }
                    if dwell.depth < at {
                        for (index, value) in may_end
                            .iter()
                            .enumerate()
                            .take(dwell.last + 1)
                            .skip(dwell.first)
                        {
                            reader.resources.poll()?;
                            if *value {
                                sources.push((index, true));
                            }
                        }
                        if endings[dwell_index].closes {
                            sources.push((dwell.first, false));
                        }
                    }
                    for (index, apriori) in sources {
                        reader.resources.poll()?;
                        let state = if apriori {
                            &layout.apriori[index]
                        } else {
                            &layout.boxes[index]
                        };
                        let values = atoms_over(reader, &atoms, state, &context)?;
                        readings.push(Reading {
                            segment: at,
                            low: position(at, &reader.resources)?,
                            high: Some(position(at, &reader.resources)?),
                            values,
                        });
                    }
                }
            }
        }
        _ => return Ok(false),
    }
    let signals = signals(&readings, &spans, atoms.len(), &reader.resources)?;
    let truth = temporal::evaluate(&claim.formula, &signals, &spans, &reader.resources)?;
    let mut defined = true;
    for reading in &readings {
        if reader.resources.numbers().compare(
            &reading.low,
            &region_end,
            OrderingOperator::LessOrEqual,
        )? {
            defined &= reading
                .values
                .iter()
                .all(|(_, definition)| definition.is_yes());
        }
    }
    Ok(truth == HybridTri::True && defined)
}

/// A producer search result only; the independent checker remains the sole
/// authority that accepts a certificate as evidence.
pub(super) fn flowpipe<'g>(
    model: &'g CheckedHybridModel,
    functions: Option<&'g CheckedFunctions>,
    claim: &'g CheckedHybridClaim,
    certificate: &HybridCertificate,
    coverage: &HybridProofCoverage,
    resources: &mut super::resources::Resources<'_>,
) -> Result<HybridProbeOutcome, Stop> {
    let mut reader =
        Reader::with_functions(functions, model, resources.cancel, resources.deadline)?;
    let HybridCertificateBody::Flowpipe(steps) = certificate.body() else {
        return Ok(HybridProbeOutcome::NotRejected);
    };
    let Some(layout) = Layout::derive(steps, &reader)? else {
        return Ok(HybridProbeOutcome::NotRejected);
    };
    let Some(endings) = prefix(&mut reader, steps, coverage, &layout)? else {
        return Ok(HybridProbeOutcome::NotRejected);
    };
    Ok(
        if claim_rule(&mut reader, claim, steps, &layout, &endings)? {
            HybridProbeOutcome::NotRejected
        } else {
            HybridProbeOutcome::ClaimRejected
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_checked::model::temporal::TemporalProfile;
    use filament_exact::Cancel;
    use fsl_replay_base::test_support::prelude::*;
    use fsl_semantics::check::{
        CheckedHybridModel, CheckedMode, CompareOp, ContinuousVariable, HybridModelIndex,
        HybridTerm, InitialEntry, ModeIndex, VariableClass, VariableIndex,
    };
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::collections::BTreeSet;

    fn q(value: i64) -> Rational {
        fixture_rational(value, 1)
    }
    fn comparison(op: CompareOp, bound: i64) -> HybridTerm {
        HybridTerm::Compare(
            op,
            Box::new(HybridTerm::Variable(VariableIndex::new(0))),
            Box::new(HybridTerm::Constant(q(bound))),
        )
    }
    fn and(left: HybridTerm, right: HybridTerm) -> HybridTerm {
        HybridTerm::Logic(
            fsl_semantics::check::LogicOp::And,
            Box::new(left),
            Box::new(right),
        )
    }
    fn model() -> CheckedHybridModel {
        CheckedHybridModel {
            name: fsl_replay_base::test_support::fixture_identifier("Hold"),
            variables: vec![ContinuousVariable {
                name: fsl_replay_base::test_support::fixture_identifier("v"),
                class: VariableClass::Hybrid,
            }],
            initial: vec![InitialEntry {
                mode: ModeIndex::new(0),
                condition: and(comparison(CompareOp::Ge, 40), comparison(CompareOp::Le, 50)),
            }],
            modes: vec![CheckedMode {
                name: fsl_replay_base::test_support::fixture_identifier("H"),
                invariant: and(comparison(CompareOp::Ge, 0), comparison(CompareOp::Le, 50)),
                rates: vec![HybridTerm::Constant(q(0))],
                transitions: vec![],
            }],
        }
    }
    fn claim(formula: HybridFormula) -> CheckedHybridClaim {
        CheckedHybridClaim {
            model: HybridModelIndex::new(0),
            profile: TemporalProfile::InfiniteTrace,
            over: fsl_replay_base::test_support::fixture_identifier("h"),
            clock: HybridClock::ModelTime,
            activation: HybridActivation::Origin,
            captures: vec![],
            fairness: vec![],
            formula,
            horizon: Some(HybridHorizon::Seconds(q(10))),
        }
    }
    fn always(value: HybridFormula) -> HybridFormula {
        HybridFormula::Always(
            Some(fsl_semantics::check::HybridInterval {
                lower: q(0),
                upper: Some(q(10)),
                lower_open: false,
                upper_open: false,
                source: None,
            }),
            Box::new(value),
        )
    }
    fn certificate(model: &CheckedHybridModel, apriori_upper: i64) -> HybridCertificate {
        let rational = |value: i64| json!({"numerator": value.to_string(), "denominator": "1"});
        let interval = |low, high| json!({"lower": rational(low), "upper": rational(high)});
        fsl_replay::read_hybrid_certificate(model, fsl_replay::HybridCertificateExpect::Bounded, &json!({"type": "flowpipe", "steps": [{"mode": "H", "time": interval(0,10), "box": {"v": interval(40,50)}, "apriori": {"v": interval(40,apriori_upper)}, "step": rational(10)}]})).unwrap().expect("certificate fixture")
    }

    #[trace("FSpec-FR-652-AC-14")]
    #[test]
    fn hold_claim_reads_not_and_implies_pointwise_after_the_complete_prefix() {
        let graph = super::super::test_support::graph();
        let model = model();
        let admitted = certificate(&model, 50);
        let HybridCertificateBody::Flowpipe(steps) = admitted.body() else {
            panic!("flowpipe");
        };
        let coverage = HybridProofCoverage {
            horizon: q(10),
            jumps: 0,
            exhaustive: BTreeSet::from([BoundDimension::Time]),
        };
        let positive = claim(always(HybridFormula::Holds(comparison(CompareOp::Ge, 30))));
        let negative = claim(always(HybridFormula::Not(Box::new(HybridFormula::Holds(
            comparison(CompareOp::Ge, 30),
        )))));
        let implication = claim(always(HybridFormula::Logic(
            fsl_semantics::check::LogicOp::Implies,
            Box::new(HybridFormula::Holds(comparison(CompareOp::Lt, 45))),
            Box::new(HybridFormula::Holds(comparison(CompareOp::Lt, 30))),
        )));
        for (claim, expected) in [(&positive, true), (&negative, false), (&implication, false)] {
            let cancel = Cancel::new();
            let mut reader = Reader::new(&graph, &model, &cancel, None).unwrap();
            let layout = Layout::derive(steps, &reader).unwrap().unwrap();
            let endings = prefix(&mut reader, steps, &coverage, &layout)
                .unwrap()
                .expect("all non-claim rules hold");
            assert_eq!(
                claim_rule(&mut reader, claim, steps, &layout, &endings).unwrap(),
                expected
            );
        }
        let invalid = certificate(&model, 44);
        let HybridCertificateBody::Flowpipe(steps) = invalid.body() else {
            panic!("flowpipe");
        };
        let cancel = Cancel::new();
        let mut reader = Reader::new(&graph, &model, &cancel, None).unwrap();
        let layout = Layout::derive(steps, &reader).unwrap().unwrap();
        assert!(prefix(&mut reader, steps, &coverage, &layout)
            .unwrap()
            .is_none());
    }
}
