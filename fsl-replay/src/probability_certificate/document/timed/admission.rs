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
        read_from: position_of(system, timed, claim, cancel)?,
        takes_event_maximum,
        workload_mean_time: workload_mean_time(evaluator_claim),
        workload: matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        ),
    };
    let lock = || time_lock_reachable(system, timed, limits, cancel);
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
    cancel: &Cancel,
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
    let binding = claim_binding(system, claim)?.map(|binding| binding.reference);
    for initial in timed.initial()? {
        poll(cancel)?;
        let readings = system
            .state_predicates_with_cancel(
                initial.discrete(),
                &[(&**from, binding.as_ref())],
                cancel,
            )
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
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
        .all(|id| matches!(nodes.get(id.index()), Some(FormulaNode::Holds { .. })))
    {
        return None;
    }
    let form = match interval {
        None => ClaimForm::Reachability,
        Some(CheckedInterval::Timed(window)) => {
            let from_zero = window.lower() == &Rational::from_integer(Integer::from(0_i64));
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
            Some(FormulaNode::Holds { .. }) => return depth >= 2,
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
            Some(FormulaNode::Holds { .. } | FormulaNode::Constant(_)) => {}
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
    fn of(timed: &TimedSystem<'_, '_>) -> Result<Self, ProbabilityDocumentError> {
        let mut constants: Vec<Rational> = super::clock_constraints(timed)
            .into_iter()
            .map(|constraint| constraint.bound().clone())
            .collect();
        for resets in timed.model().resets() {
            constants.extend(resets.resets().iter().map(|reset| reset.value().clone()));
        }
        let scale = constants
            .iter()
            .fold(BigInt::one(), |scale, value| {
                scale.lcm(value.denominator().as_big())
            })
            .to_u64()
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let mut largest = 0;
        for value in &constants {
            let units =
                value.numerator().as_big() * BigInt::from(scale) / value.denominator().as_big();
            largest = largest.max(
                units
                    .to_u64()
                    .ok_or(ProbabilityDocumentError::Unsupported)?,
            );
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

    /// The region of the clock `values`, the divergence clock last.
    fn region_of(&self, values: &[Rational]) -> Result<CheckerRegion, ProbabilityDocumentError> {
        let caps = self.caps(values.len());
        let mut split = Vec::with_capacity(values.len());
        let mut fractions = Vec::new();
        for (value, cap) in values.iter().zip(&caps) {
            let numerator = value.numerator().as_big() * BigInt::from(self.scale);
            let denominator = value.denominator().as_big().clone();
            let (whole, rest) = numerator.div_mod_floor(&denominator);
            let saturated = numerator > BigInt::from(cap - 1) * &denominator;
            if !saturated && rest != BigInt::from(0) {
                fractions.push(rational(rest.clone(), denominator.clone())?);
            }
            split.push((whole, rest, saturated));
        }
        fractions.sort();
        fractions.dedup();
        let mut places = Vec::with_capacity(values.len());
        for ((value, (whole, rest, saturated)), _) in values.iter().zip(split).zip(&caps) {
            places.push(if saturated {
                ClockPlace::Saturated
            } else {
                let whole = whole
                    .to_u64()
                    .ok_or(ProbabilityDocumentError::Unsupported)?;
                if rest == BigInt::from(0) {
                    ClockPlace::Integer(whole)
                } else {
                    let fraction = rational(rest, value.denominator().as_big().clone())?;
                    let class = fractions
                        .iter()
                        .position(|held| held == &fraction)
                        .and_then(|position| u32::try_from(position + 1).ok())
                        .ok_or(ProbabilityDocumentError::Unsupported)?;
                    ClockPlace::Open {
                        integer: whole,
                        class,
                    }
                }
            });
        }
        CheckerRegion::from_places(&caps, &places).ok_or(ProbabilityDocumentError::Unsupported)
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
    /// `k / (K + 1)` of a unit.
    fn representative(
        &self,
        region: &CheckerRegion,
    ) -> Result<Vec<Rational>, ProbabilityDocumentError> {
        let places = region.places();
        let caps = self.caps(places.len());
        let parts = BigInt::from(Self::classes(&places) + 1);
        places
            .iter()
            .zip(&caps)
            .map(|(place, cap)| match place {
                ClockPlace::Integer(whole) => {
                    rational(BigInt::from(*whole), BigInt::from(self.scale))
                }
                ClockPlace::Open { integer, class } => rational(
                    BigInt::from(*integer) * &parts + BigInt::from(*class),
                    &parts * BigInt::from(self.scale),
                ),
                ClockPlace::Saturated => rational(BigInt::from(*cap), BigInt::from(self.scale)),
            })
            .collect()
    }

    /// A delay from the representative of `region` into its successor, or
    /// `None` when every clock is saturated.
    fn successor_delay(
        &self,
        region: &CheckerRegion,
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
        let halves = if on_boundary { 2 } else { 1 };
        let parts = BigInt::from(Self::classes(&places) + 1);
        rational(
            BigInt::one(),
            parts * BigInt::from(halves) * BigInt::from(self.scale),
        )
        .map(Some)
    }
}

fn rational(numerator: BigInt, denominator: BigInt) -> Result<Rational, ProbabilityDocumentError> {
    Rational::new(Integer::from_big(numerator), Integer::from_big(denominator))
        .map_err(|_| ProbabilityDocumentError::Unsupported)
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
    let zero = Rational::from_integer(Integer::from(0_i64));
    let mut index = BTreeMap::<(Vec<u8>, String), usize>::new();
    let mut states = Vec::<(ModelSimState, CheckerRegion)>::new();
    let mut edges = Vec::<RegionEdge>::new();
    let mut visit = |discrete: &ModelSimState,
                     region: CheckerRegion,
                     states: &mut Vec<(ModelSimState, CheckerRegion)>|
     -> Result<usize, ProbabilityDocumentError> {
        let key = system
            .state_key(
                discrete,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(ProbabilityDocumentError::KeyEncoding)?
            .0;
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
    for initial in timed.initial()? {
        let mut values = initial.clocks().values().to_vec();
        values.push(zero.clone());
        visit(initial.discrete(), grid.region_of(&values)?, &mut states)?;
    }
    let stopped = |_| ProbabilityDocumentError::Unsupported;
    let mut next = 0;
    while let Some((discrete, region)) = states.get(next).cloned() {
        poll(cancel)?;
        let from = next;
        next += 1;
        let values = grid.representative(&region)?;
        let (tick, clocks) = values
            .split_last()
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let state = TimedState::new(discrete.clone(), ClockValuation::new(clocks.to_vec()));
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
        let unit = rational(BigInt::one(), BigInt::from(grid.scale))?;
        if tick >= &unit {
            let reset = region.reset(clocks.len(), 0);
            push(visit(&discrete, reset, &mut states)?, true)?;
        }
        if !region.is_unbounded() {
            if let Some(delay) = grid.successor_delay(&region)? {
                if let Some(delayed) = timed.delay(&state, &delay).map_err(stopped)? {
                    push(
                        visit(delayed.discrete(), region.successor(), &mut states)?,
                        false,
                    )?;
                }
            }
        }
        for (_, post) in timed.steps(&state).map_err(stopped)? {
            let mut after = post.clocks().values().to_vec();
            after.push(tick.clone());
            push(
                visit(post.discrete(), grid.region_of(&after)?, &mut states)?,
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
    let timed = TimedSystem::for_subject(system, &claim.subject())
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    certificate_route(system, &timed, claim, limits, cancel)
}
