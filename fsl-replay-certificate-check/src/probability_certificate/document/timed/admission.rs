// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-921-AC-5, ADR-038 RL-7: the route a timed certificate may claim.
//!
//! The checker establishes every condition of the route admission table with
//! its own code, and its own time-lock search over the region graph of the
//! model, then looks the row up in the one declared table
//! ([`fsl_eval::simulation::model::en5_route`]). The producer's reading
//! and its zone search are not read, and the document's route member is
//! never authoritative.

use std::collections::{BTreeMap, VecDeque};

use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::CheckedTemporalFormula;
use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::FractionMeasure;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ReachTarget;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::UnaryTemporal;
use fsl_eval::simulation::model::{
    en5_route, workload_mean_time, ClaimForm, DelayClass, PredicateReading, ReadFrom, RegionCause,
    RouteChoice, RouteConditions,
};

use super::region::CheckerRegion;
use super::*;
use crate::ClockPlace;

/// The route a certificate for `claim` must name: `region` for a strict
/// constraint, interval or `M < c`, and `digital` where the table admits the
/// claim.
///
/// # Errors
///
/// `ObjectiveMismatch` when the table admits no certificate for the claim,
/// `Unsupported` for a continuous delay, and the time-lock search's limit,
/// cancellation or reading failure.
#[implements("FR-921-AC-5", "FSpec-FR-421-AC-8")]
#[implements("FR-877-AC-7", "FR-877-AC-8", "FR-877-AC-10", "FR-877-AC-15")]
pub(super) fn certificate_route(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<TimedProbabilityRoute, ProbabilityDocumentError> {
    // Route selection runs before any check of the document, so it counts
    // under its own check over the caller's cancellation and the limits.
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let meter = ProbabilityCheck::start(&own_bounds);
    let meter = &meter;
    let (form, takes_event_maximum) = claimed_form(claim);
    let evaluator_claim = system
        .input()
        .probabilistic
        .claims()
        .iter()
        .find(|candidate| candidate.name() == claim.name())
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    let conditions = RouteConditions {
        closed: !super::region_route(timed, claim),
        delays: delays_of(system, claim)?,
        fairness: !claim.fairness().is_empty(),
        form,
        elapsed_quantile: matches!(
            claim.form(),
            ProbForm::Quantile {
                measure: BoundedMeasure::Elapsed { .. },
                ..
            }
        ),
        read_from: position_of(system, timed, claim, meter)?,
        takes_event_maximum,
        workload_mean_time: workload_mean_time(evaluator_claim),
        workload: matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        ),
    };
    let lock = || time_lock_reachable(system, timed, limits, cancel, meter);
    let mut choice = en5_route(conditions, lock)?;
    if matches!(choice, RouteChoice::NotBuilt(RegionCause::Fairness))
        && matches!(claim.form(), ProbForm::MeanTime { .. })
    {
        // FR-921: the fairness set is the only reason the route is unbuilt. Once
        // this checker's own scan establishes the premises, the claim takes the
        // route of its fairness-free twin.
        if !super::super::reset_long_run::fairness_premises_hold(
            system, claim, limits, cancel, None,
        )? {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        choice = en5_route(
            RouteConditions {
                fairness: false,
                ..conditions
            },
            lock,
        )?;
    }
    match choice {
        RouteChoice::Digital => Ok(TimedProbabilityRoute::Digital),
        RouteChoice::Region => Ok(TimedProbabilityRoute::Region),
        RouteChoice::NotBuilt(_) if super::elapsed::symbolic_eligible(system, timed, claim) => {
            Ok(TimedProbabilityRoute::Region)
        }
        RouteChoice::NotBuilt(_) => Err(ProbabilityDocumentError::ObjectiveMismatch),
    }
}

/// Classify this subject's actual declared delay families independently.
#[implements("FR-921-AC-5")]
pub(super) fn delays_of(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
) -> Result<DelayClass, ProbabilityDocumentError> {
    let declared: Vec<_> = system
        .input()
        .probabilistic
        .delays()
        .iter()
        .filter(|delay| {
            let operation = delay.operation();
            claim
                .subject()
                .owns(operation.model(), &operation.key().package)
        })
        .collect();
    if declared
        .iter()
        .any(|delay| !matches!(delay.distribution(), DelayDistribution::Discrete(_)))
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let (mut given, mut free) = (false, false);
    for (declaring, name, _) in system.operations() {
        let has_delay = declared.iter().any(|delay| {
            delay.operation().declaring() == &declaring && delay.operation().name() == name
        });
        given |= has_delay;
        free |= !has_delay;
    }
    Ok(match (given, free) {
        (true, true) => DelayClass::Mixed,
        (true, false) => DelayClass::Given,
        (false, _) => DelayClass::Free,
    })
}

/// The position the claim is read from: a later one for `on each`, and for an
/// elapsed measure whose `from` is false at some initial state.
#[implements("FR-921-AC-5")]
fn position_of(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    meter: &ProbabilityCheck<'_>,
) -> Result<ReadFrom, ProbabilityDocumentError> {
    if claim.activation().is_each() {
        return Ok(ReadFrom::Later);
    }
    let measure = match &claim.form() {
        ProbForm::Quantile { measure, .. }
        | ProbForm::Probability {
            event: Event::Compare { measure, .. },
            ..
        } => measure,
        _ => return Ok(ReadFrom::Origin),
    };
    let BoundedMeasure::Elapsed { from, .. } = measure else {
        return Ok(ReadFrom::Origin);
    };
    let binding = claim_binding(system, claim, meter.bounds(), meter.storage())?
        .map(|binding| binding.reference);
    let initials = timed
        .initial(&meter.ctx())
        .map_err(|stop| expansion_stop(meter, stop))?;
    for initial in initials {
        poll(meter.bounds().cancel())?;
        let readings = system
            .state_predicates(
                initial.discrete(),
                &[(&**from, binding.as_ref())],
                &mut meter.ctx_mut(),
            )
            .map_err(|stop| expansion_stop(meter, stop))?;
        if readings
            .iter()
            .any(|reading| matches!(reading, PredicateReading::False))
        {
            return Ok(ReadFrom::Later);
        }
    }
    Ok(ReadFrom::Origin)
}

/// The claim's form, and whether its bound reads the maximum probability of a
/// reach, until or deadline event: `<=` on `eventually` or `until`, `>=` on
/// `always`.
fn claimed_form(claim: &CheckedProbabilisticClaim) -> (ClaimForm, bool) {
    let upper = |bound: &Bound| matches!(bound, Bound::AtMost(_));
    let form = match &claim.form() {
        ProbForm::Reach { bound, target } => {
            let reads_maximum = match target {
                ReachTarget::Always(_) => !upper(bound),
                ReachTarget::Eventually(_) | ReachTarget::Until(..) => upper(bound),
            };
            return (ClaimForm::Reachability, reads_maximum);
        }
        ProbForm::Probability {
            bound,
            event: Event::Formula { formula, .. },
        } => {
            return match single_event(formula) {
                Some((form, SingleEvent::Always)) => (form, !upper(bound)),
                Some((form, SingleEvent::Eventual)) => (form, upper(bound)),
                None if nested_window(formula) || window_combination(formula) => {
                    (ClaimForm::NestedWindow, false)
                }
                None if steps_only(formula) => (ClaimForm::DiscreteStepMeasure, false),
                None => (ClaimForm::OtherFormula, false),
            };
        }
        ProbForm::ExpectedReward { .. } => ClaimForm::ExpectedAccumulate,
        ProbForm::MeanTime { .. } => ClaimForm::ExpectedElapsed,
        ProbForm::LongRunFraction {
            weight: Some(Weighting::Delay),
            ..
        } => ClaimForm::DelayWeightedFraction,
        ProbForm::LongRunFraction { .. } => ClaimForm::DiscreteStepMeasure,
        ProbForm::MeanOfFraction { fraction, .. } => windowed_fraction(fraction),
        ProbForm::Quantile {
            measure, threshold, ..
        } => compared_measure(measure, threshold),
        ProbForm::Probability {
            event: Event::Compare { measure, bound },
            ..
        } => compared_measure(measure, bound),
    };
    (form, false)
}

fn compared_measure(measure: &BoundedMeasure, compared: &Bound) -> ClaimForm {
    match measure {
        BoundedMeasure::Elapsed { .. } if matches!(compared, Bound::AtMost(_)) => {
            ClaimForm::ElapsedAtMost
        }
        BoundedMeasure::Elapsed { .. } => ClaimForm::OtherElapsed,
        BoundedMeasure::Fraction(fraction) => windowed_fraction(fraction),
        BoundedMeasure::Accumulate {
            timed_within: Some(_),
            ..
        }
        | BoundedMeasure::Steps {
            timed_within: Some(_),
            ..
        } => ClaimForm::TimeHorizonMeasure,
        BoundedMeasure::Accumulate { .. } | BoundedMeasure::Steps { .. } => {
            ClaimForm::DiscreteStepMeasure
        }
    }
}

fn windowed_fraction(fraction: &FractionMeasure) -> ClaimForm {
    if fraction.weight() == Some(&Weighting::Delay) {
        ClaimForm::DelayWeightedFraction
    } else if fraction.timed_window().is_none() {
        ClaimForm::DiscreteStepMeasure
    } else if fraction.weight().is_some() {
        ClaimForm::TimeHorizonMeasure
    } else {
        ClaimForm::UnweightedTimeFraction
    }
}

enum SingleEvent {
    Eventual,
    Always,
}

/// One `eventually`, `until` or `always` over state predicates, unbounded
/// (reachability) or over `[0, D]` (a deadline event).
fn single_event(formula: &CheckedTemporalFormula) -> Option<(ClaimForm, SingleEvent)> {
    let formula = formula.formula();
    let nodes = formula.nodes();
    let (event, interval, operands) = match nodes.get(formula.root().index())? {
        FormulaNode::Unary {
            operator: UnaryTemporal::Eventually,
            interval,
            operand,
        } => (SingleEvent::Eventual, interval, vec![*operand]),
        FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            interval,
            operand,
        } => (SingleEvent::Always, interval, vec![*operand]),
        FormulaNode::Binary {
            operator: BinaryTemporal::Until,
            interval,
            left,
            right,
        } => (SingleEvent::Eventual, interval, vec![*left, *right]),
        _ => return None,
    };
    if !operands
        .iter()
        .all(|id| matches!(nodes.get(id.index()), Some(FormulaNode::Holds)))
    {
        return None;
    }
    let form = match interval {
        None => ClaimForm::Reachability,
        Some(CheckedInterval::Timed(window)) => {
            let from_zero = window.lower().is_zero();
            window.upper()?;
            if from_zero {
                ClaimForm::DeadlineEvent
            } else {
                ClaimForm::SingleWindow
            }
        }
        Some(CheckedInterval::Steps(_)) => return None,
    };
    Some((form, event))
}

/// Whether the formula's intervals, at least one, all count discrete steps.
fn steps_only(formula: &CheckedTemporalFormula) -> bool {
    let mut counted = false;
    for node in formula.formula().nodes() {
        if let FormulaNode::Unary {
            interval: Some(interval),
            ..
        }
        | FormulaNode::Binary {
            interval: Some(interval),
            ..
        } = node
        {
            if matches!(interval, CheckedInterval::Timed(_)) {
                return false;
            }
            counted = true;
        }
    }
    counted
}

/// A timed `eventually` or `always` with an upper end whose operand is
/// another such operator, nested to any depth over one `holds` atom: the
/// nested windows FR-196's window monitor reads (QSL-3324).
#[implements("FR-921-AC-5")]
fn nested_window(formula: &CheckedTemporalFormula) -> bool {
    let checked = formula.formula();
    let mut at = checked.root().index();
    let mut depth = 0_usize;
    loop {
        match checked.nodes().get(at) {
            Some(FormulaNode::Unary {
                operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                interval: Some(CheckedInterval::Timed(interval)),
                operand,
            }) if interval.upper().is_some() => {
                depth += 1;
                at = operand.index();
            }
            Some(FormulaNode::Holds) => return depth >= 2,
            _ => return false,
        }
    }
}

/// Whether the formula is a Boolean combination of bounded timed windows:
/// state predicates, constants, `not`, `and`, `or` and `implies` over timed
/// `eventually`, `always` and `until` operators with upper ends, with at
/// least one window. These are the formulas FR-196's window monitor reads
/// (FR-204-AC-58, FR-921-AC-5). The checker's own reading of the shape.
#[implements("FR-204-AC-58", "FR-921-AC-5")]
fn window_combination(formula: &CheckedTemporalFormula) -> bool {
    let checked = formula.formula();
    let nodes = checked.nodes();
    let upper = |interval: &Option<CheckedInterval>| matches!(interval, Some(CheckedInterval::Timed(window)) if window.upper().is_some());
    let mut pending = vec![checked.root().index()];
    let mut windows = 0_usize;
    while let Some(at) = pending.pop() {
        match nodes.get(at) {
            Some(FormulaNode::Holds | FormulaNode::Constant(_)) => {}
            Some(FormulaNode::Not(inner)) => pending.push(inner.index()),
            Some(
                FormulaNode::And(left, right)
                | FormulaNode::Or(left, right)
                | FormulaNode::Implies(left, right),
            ) => pending.extend([left.index(), right.index()]),
            Some(FormulaNode::Unary {
                operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                interval,
                operand,
            }) if upper(interval) => {
                windows += 1;
                pending.push(operand.index());
            }
            Some(FormulaNode::Binary {
                operator: BinaryTemporal::Until,
                interval,
                left,
                right,
            }) if upper(interval) => {
                windows += 1;
                pending.extend([left.index(), right.index()]);
            }
            _ => return false,
        }
    }
    windows > 0
}

/// The integer grid of one model's region partition: constants are
/// multiples of `1 / scale`, and no clock is compared above `largest` such
/// units. The regions themselves are the checker's [`CheckerRegion`].
struct Grid {
    scale: u64,
    largest: u64,
}

impl Grid {
    /// The grid of the model's clock constants. Exact in native integers: a
    /// canonical constant whose parts leave u64 has a scale or a unit count
    /// that leaves u64 too, which is unsupported as before.
    fn of(timed: &TimedSystem<'_, '_>) -> Result<Self, ProbabilityDocumentError> {
        let parts = |value: &Rational| {
            value
                .numerator()
                .to_u64()
                .zip(value.denominator().to_u64())
                .filter(|(_, denominator)| *denominator > 0)
                .ok_or(ProbabilityDocumentError::Unsupported)
        };
        let mut constants: Vec<(u64, u64)> = Vec::new();
        for constraint in super::clock_constraints(timed) {
            constants.push(parts(constraint.bound())?);
        }
        for resets in timed.model().resets() {
            for reset in resets.resets() {
                constants.push(parts(reset.value())?);
            }
        }
        let mut scale = 1_u64;
        for (_, denominator) in &constants {
            scale = (scale / num_integer::gcd(scale, *denominator))
                .checked_mul(*denominator)
                .ok_or(ProbabilityDocumentError::Unsupported)?;
        }
        let mut largest = 0;
        for (numerator, denominator) in &constants {
            let units = u128::from(*numerator) * u128::from(scale) / u128::from(*denominator);
            largest = largest
                .max(u64::try_from(units).map_err(|_| ProbabilityDocumentError::Unsupported)?);
        }
        Ok(Self { scale, largest })
    }

    /// The caps of `count` clocks: the model clocks cap one above the largest
    /// constant, the divergence clock (the last) at two, for its constant 1.
    fn caps(&self, count: usize) -> Vec<u64> {
        (0..count)
            .map(|index| {
                if index + 1 == count {
                    2
                } else {
                    self.largest.saturating_add(1)
                }
            })
            .collect()
    }

    /// The region of the clock `values`, the divergence clock last: the
    /// checker's own region of the valuation on this grid.
    fn region_of(
        &self,
        values: &[Rational],
        meter: &ProbabilityCheck<'_>,
    ) -> Result<CheckerRegion, ProbabilityDocumentError> {
        let caps = self.caps(values.len());
        CheckerRegion::from_valuation(values, &caps, self.scale, meter)?
            .ok_or(ProbabilityDocumentError::Unsupported)
    }

    /// The number of fraction classes of `places`.
    fn classes(places: &[ClockPlace]) -> u32 {
        places
            .iter()
            .filter_map(|place| match place {
                ClockPlace::Open { class, .. } => Some(*class),
                _ => None,
            })
            .max()
            .unwrap_or(0)
    }

    /// A clock valuation inside `region`: fraction class `k` of `K` reads
    /// `k / (K + 1)` of a unit, and a saturated clock reads its cap.
    fn representative(
        &self,
        region: &CheckerRegion,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Vec<Rational>, ProbabilityDocumentError> {
        region
            .representative(self.scale, meter)?
            .ok_or(ProbabilityDocumentError::Unsupported)
    }

    /// A delay from the representative of `region` into its successor, or
    /// `None` when every clock is saturated.
    fn successor_delay(
        &self,
        region: &CheckerRegion,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Option<Rational>, ProbabilityDocumentError> {
        let places = region.places();
        let live = places
            .iter()
            .any(|place| !matches!(place, ClockPlace::Saturated));
        if !live {
            return Ok(None);
        }
        let on_boundary = places
            .iter()
            .any(|place| matches!(place, ClockPlace::Integer(_)));
        let halves = if on_boundary { 2_u128 } else { 1 };
        let parts = u128::from(Self::classes(&places)) + 1;
        // At most 2^32 parts, two halves and a u64 scale: within i128.
        let denominator = i128::try_from(parts * halves * u128::from(self.scale))
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        meter
            .ratio(&Integer::from(1_i64), &Integer::from(denominator))
            .map(Some)
    }
}

/// One edge of the region graph, and whether it marks that a further unit of
/// time has passed.
struct RegionEdge {
    from: usize,
    to: usize,
    tick: bool,
}

/// Whether a state from which time cannot diverge is reachable over the
/// model's dense runs (FSpec FR-416 "Time-locks"), decided on the region
/// graph with one added clock that is reset each time it reaches a unit
/// (Tripakis). A state diverges when it has a path with ticks for ever:
/// the greatest set from whose states a tick back into the set is reachable.
/// The regions are the checker's own [`CheckerRegion`].
#[implements("FR-921-AC-5")]
#[implements("FR-1042-AC-11", "FR-921-AC-5")]
fn time_lock_reachable(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    poll(cancel)?;
    // This is a fact of the checked declarations, independent of the
    // producer's product and of the goal or offered numerical rows.
    if timed.timed_model().is_some_and(|model| {
        matches!(
            *timed.source().source(),
            filament_checked::model::temporal::TimeSourceKind::Dense
        ) && model.invariants().is_empty()
            && model.urgency().is_empty()
    }) {
        return Ok(false);
    }
    let grid = Grid::of(timed)?;
    let zero = meter.integer(0)?;
    let unit = meter.ratio(&Integer::from(1_i64), &Integer::from(grid.scale))?;
    let mut index = BTreeMap::<(Vec<u8>, String), usize>::new();
    let mut states = Vec::<(ModelSimState, CheckerRegion)>::new();
    let mut edges = Vec::<RegionEdge>::new();
    let mut visit = |discrete: &ModelSimState,
                     region: CheckerRegion,
                     states: &mut Vec<(ModelSimState, CheckerRegion)>|
     -> Result<usize, ProbabilityDocumentError> {
        let key = super::discrete_key(system, discrete, meter)?;
        let node = (key.to_vec(), format!("{:?}", region.places()));
        if let Some(found) = index.get(&node) {
            return Ok(*found);
        }
        if states.len() >= limits.states {
            return Err(exceeded(
                ProbabilityDocumentLimit::States,
                u64::try_from(limits.states).unwrap_or(u64::MAX),
                u64::try_from(states.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(1),
            ));
        }
        index.insert(node, states.len());
        states.push((discrete.clone(), region));
        Ok(states.len() - 1)
    };
    let initials = timed
        .initial(&meter.ctx())
        .map_err(|stop| expansion_stop(meter, stop))?;
    for initial in initials {
        let mut values = copies(meter, initial.clocks().values())?;
        values.push(meter.copy(&zero)?);
        visit(
            initial.discrete(),
            grid.region_of(&values, meter)?,
            &mut states,
        )?;
    }
    let mut next = 0;
    while let Some((discrete, region)) = states.get(next).cloned() {
        poll(cancel)?;
        let from = next;
        next += 1;
        let values = grid.representative(&region, meter)?;
        let (tick, clocks) = values
            .split_last()
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let state = TimedState::new(
            discrete.clone(),
            ClockValuation::new(copies(meter, clocks)?, meter.bounds(), meter.storage())
                .map_err(|stop| meter.stop_error(stop))?,
        );
        let mut push = |to: usize, tick: bool| {
            if edges.len() >= limits.edges {
                return Err(exceeded(
                    ProbabilityDocumentLimit::Edges,
                    u64::try_from(limits.edges).unwrap_or(u64::MAX),
                    u64::try_from(edges.len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                ));
            }
            edges.push(RegionEdge { from, to, tick });
            Ok(())
        };
        // The divergence clock has reached a unit: it is reset.
        if meter.ge(tick, &unit)? {
            let reset = region.reset(clocks.len(), 0);
            push(visit(&discrete, reset, &mut states)?, true)?;
        }
        if !region.is_unbounded() {
            if let Some(delay) = grid.successor_delay(&region, meter)? {
                let delayed = timed
                    .delay(&state, &delay, &mut meter.ctx_mut())
                    .map_err(|stop| timed_stop_error(meter, stop))?;
                if let Some(delayed) = delayed {
                    push(
                        visit(delayed.discrete(), region.successor(), &mut states)?,
                        false,
                    )?;
                }
            }
        }
        let steps = timed
            .steps(&state, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?;
        for (_, post) in steps {
            let mut after = copies(meter, post.clocks().values())?;
            after.push(meter.copy(tick)?);
            push(
                visit(post.discrete(), grid.region_of(&after, meter)?, &mut states)?,
                false,
            )?;
        }
    }
    let mut before = vec![Vec::new(); states.len()];
    for edge in &edges {
        if let Some(list) = before.get_mut(edge.to) {
            list.push(edge.from);
        }
    }
    let mut divergent = vec![true; states.len()];
    loop {
        poll(cancel)?;
        let mut kept = vec![false; states.len()];
        let mut queue = VecDeque::new();
        let ticking = edges
            .iter()
            .filter(|edge| edge.tick && divergent.get(edge.to) == Some(&true))
            .map(|edge| edge.from);
        for from in ticking {
            if kept
                .get_mut(from)
                .is_some_and(|slot| !std::mem::replace(slot, true))
            {
                queue.push_back(from);
            }
        }
        while let Some(state) = queue.pop_front() {
            for from in before.get(state).into_iter().flatten() {
                if kept
                    .get_mut(*from)
                    .is_some_and(|slot| !std::mem::replace(slot, true))
                {
                    queue.push_back(*from);
                }
            }
        }
        if kept == divergent {
            return Ok(divergent.contains(&false));
        }
        divergent = kept;
    }
}

/// The route a `timed-product/v1` certificate for `claim` must name, as the
/// checker establishes it from the checked model alone.
///
/// # Errors
///
/// `ObjectiveMismatch` when the table admits no certificate for the claim,
/// `Unsupported` for a subject with no timed reading or a continuous delay,
/// and the time-lock search's limit, cancellation or reading failure.
#[implements("FR-921-AC-5")]
#[cfg(feature = "test-support")]
pub(crate) fn timed_certificate_route(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<TimedProbabilityRoute, ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    let meter = ProbabilityCheck::start(&own_bounds);
    let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx())
        .map_err(|refusal| super::timed_refusal(&meter, refusal))?;
    certificate_route(system, &timed, claim, limits, cancel)
}
