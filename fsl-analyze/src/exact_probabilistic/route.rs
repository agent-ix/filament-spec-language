// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-038 RL-7 "Declared data": EN-5's own reading of the conditions the
//! route admission table tests, and its own time-lock search. The table is
//! [`fsl_eval::simulation::model::en5_admission`]; the certificate checker
//! establishes the same conditions with its own code.

use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::UnaryTemporal;
use std::collections::BTreeSet;

use filament_checked::model::probabilistic::DelayDistribution;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::temporal::BinaryTemporal;
use filament_checked::model::temporal::CheckedInterval;
use filament_exact::{Cancel, CancelCause, IntegerDecimalBudget, ValueType};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_eval::simulation::model::{
    en5_route, workload_mean_time, ClaimForm, DelayClass, ModelSystem, PredicateReading, ReadFrom,
    RegionCause, RouteChoice, RouteConditions, TimedSystem,
};
use fsl_replay::{ModelCheckLimit, ProbabilityKeyAdmission};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::{ObligationReductions, Reductions};
use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::CheckedProbabilisticClaim;
use filament_checked::model::probabilistic::CheckedTemporalFormula;
use filament_checked::model::probabilistic::ClaimActivation;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::FractionMeasure;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::ReachTarget;
use ix_trace_rs::implements;
use num_traits::Zero;

use super::{digital, ExactProbLimits, ProductStop};
use crate::zone_check::{
    check_timed_model, ZoneCheckItem, ZoneCheckLimit, ZoneCheckLimits, ZoneCheckOutcome,
    ZoneCheckRequest, ZoneStop, ZoneUndecided,
};

/// How EN-5 reads one claim over a timed subject.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TimedRoute {
    /// The timed product builds it: digital clocks where the table admits
    /// the claim, and for a strict constraint, interval or `M < c` the
    /// refined grid walk of FR-922-AC-4.
    Product {
        /// Whether the table chose the region process, read once so that the
        /// product's scale, the certificate's scale and the build share it.
        region: bool,
    },
    /// The claim needs a region process that is not built.
    RegionNotBuilt(RegionCause),
    /// A budget or the cancellation stopped the time-lock search.
    Stopped(ProductStop),
}

/// The route of `claim` over `timed`, or `None` where the table does not
/// apply: a continuous delay, which the product refuses as
/// `DelayDistribution`.
#[implements("FSpec-FR-421-AC-8", "FR-921-AC-5")]
pub(crate) fn timed_route(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Option<TimedRoute> {
    timed_route_with_limits(system, timed, claim, limits, cancel, &mut |_, _, _| {})
}

/// The route of `claim` read as its fairness-free twin: FR-198 settles a
/// fairness-set claim whose premises hold on the route its twin takes, with the
/// twin's own unbuilt causes.
#[implements("FR-198-AC-11")]
pub(crate) fn fairness_free_route(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Option<TimedRoute> {
    route_of(
        system,
        timed,
        claim,
        limits,
        cancel,
        true,
        &mut |_, _, _| {},
    )
}

/// Preserve the actual optional time-lock search configuration and typed stop.
#[implements("FR-286-AC-31")]
pub(crate) fn timed_route_with_limits(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
) -> Option<TimedRoute> {
    route_of(system, timed, claim, limits, cancel, false, observe)
}

fn route_of(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    fairness_free: bool,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
) -> Option<TimedRoute> {
    let conditions = match conditions(system, timed, claim, cancel) {
        Ok(Some(mut conditions)) => {
            conditions.fairness &= !fairness_free;
            conditions
        }
        Ok(None) => return None,
        Err(stop) => return Some(TimedRoute::Stopped(ProductStop::NativeConstruction(stop))),
    };
    let lock = || match time_lock(timed, limits, cancel, observe) {
        TimeLockFact::None => Ok(false),
        TimeLockFact::ReachableOrUnknown => Ok(true),
        TimeLockFact::Stopped(stop) => Err(stop),
    };
    Some(match en5_route(conditions, lock) {
        Ok(RouteChoice::Digital) => TimedRoute::Product { region: false },
        Ok(RouteChoice::Region) => TimedRoute::Product { region: true },
        Ok(RouteChoice::NotBuilt(cause)) => TimedRoute::RegionNotBuilt(cause),
        Err(stop) => TimedRoute::Stopped(stop),
    })
}

/// Whether the region process builds `claim`: the table's route is
/// [`RouteChoice::Region`]. Where no region route is chosen the strict
/// reading decides, as before the table named the other causes. The one
/// reading of the route the product's scale and the certificate's scale share
/// (QSL-3495 6.4).
///
/// # Errors
///
/// The stop of the time-lock search, where the table asks for it.
#[implements("FSpec-FR-421-AC-8", "FR-921-AC-5")]
pub(crate) fn region_product(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
) -> Result<bool, ProductStop> {
    region_product_with_limits(system, timed, claim, limits, cancel, &mut |_, _, _| {})
}

/// Preserve the actual optional time-lock search configuration and typed stop.
#[implements("FR-286-AC-31")]
pub(crate) fn region_product_with_limits(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
) -> Result<bool, ProductStop> {
    let strict = digital::region_route(timed, claim);
    let Some(conditions) =
        conditions(system, timed, claim, cancel).map_err(ProductStop::NativeConstruction)?
    else {
        return Ok(strict);
    };
    let lock = || match time_lock(timed, limits, cancel, observe) {
        TimeLockFact::None => Ok(false),
        TimeLockFact::ReachableOrUnknown => Ok(true),
        TimeLockFact::Stopped(stop) => Err(stop),
    };
    Ok(match en5_route(conditions, lock)? {
        RouteChoice::Region => true,
        RouteChoice::Digital => false,
        RouteChoice::NotBuilt(_) => strict,
    })
}

/// Each condition a row of the table tests, as EN-5 reads it.
#[implements("FR-877-AC-7", "FR-877-AC-10", "FR-877-AC-15")]
pub(crate) fn conditions(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    cancel: &Cancel,
) -> Result<Option<RouteConditions>, fsl_eval::simulation::ExpansionStop> {
    let Some(delays) = delay_class(system, claim) else {
        return Ok(None);
    };
    let (form, takes_event_maximum) = claim_form(claim);
    let read_from = match claim.activation().is_each() {
        false => match elapsed_from(claim.claim()) {
            Some(from) if !holds_at_every_initial(system, timed, claim, from, cancel)? => {
                ReadFrom::Later
            }
            _ => ReadFrom::Origin,
        },
        true => ReadFrom::Later,
    };
    let Some(evaluator_claim) = system
        .input()
        .probabilistic
        .claims()
        .iter()
        .find(|candidate| candidate.name() == claim.name())
    else {
        return Ok(None);
    };
    Ok(Some(RouteConditions {
        // FR-204 "Strict constraints" and FR-877 (`M < c`): strictness only,
        // as the certificate checker reads it. A closed formula the region
        // process alone reads is named by `form`.
        closed: !digital::strict_reading(timed, claim),
        delays,
        fairness: !claim.fairness().is_empty(),
        form,
        read_from,
        takes_event_maximum,
        workload_mean_time: workload_mean_time(evaluator_claim),
        workload: matches!(claim.scheduler(), ProbScheduler::Workload(_)),
        elapsed_quantile: matches!(
            claim.form(),
            ProbForm::Quantile {
                measure: BoundedMeasure::Elapsed { .. },
                ..
            }
        ),
    }))
}

/// Whether every operation of `claim`'s subject has a `discrete` delay, so
/// that no delay is the scheduler's (FR-204 "Admission").
pub(crate) fn every_delay_given(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
) -> bool {
    matches!(delay_class(system, claim), Some(DelayClass::Given))
}

/// Whether no operation of the subject has a delay line (every delay is free).
pub(crate) fn every_delay_free(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
) -> bool {
    matches!(delay_class(system, claim), Some(DelayClass::Free))
}

/// `given` when every operation of the subject has a `discrete` delay,
/// `free` when none has a delay, `mixed` otherwise; `None` for a continuous
/// delay.
#[implements("FR-877-AC-20", "FR-877-AC-21")]
pub(super) fn delay_class(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
) -> Option<DelayClass> {
    delay_class_in(system, claim, None).expect("the unbudgeted classifier has no admission refusal")
}

/// The existing route classification on the original constructor prefix.
/// No new delay law, operation set or source eligibility is inferred here.
#[implements("FR-204-AC-45")]
pub(super) fn delay_class_with_admission(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    admission: &mut ProbabilityKeyAdmission<'_>,
) -> Result<Option<DelayClass>, super::ProductRefusal> {
    delay_class_in(system, claim, Some(admission))
}

#[implements("FR-204-AC-45")]
fn delay_class_in(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    mut admission: Option<&mut ProbabilityKeyAdmission<'_>>,
) -> Result<Option<DelayClass>, super::ProductRefusal> {
    if let Some(admission) = admission.as_deref_mut() {
        admission.work(1).map_err(|_| {
            super::digital::source_admission_refusal(admission.refusal(ModelKeyError::Denied))
        })?;
    }
    let mut given = BTreeSet::new();
    for delay in system.input().probabilistic.delays() {
        if let Some(admission) = admission.as_deref_mut() {
            admission.work(1).map_err(|_| {
                super::digital::source_admission_refusal(admission.refusal(ModelKeyError::Denied))
            })?;
        }
        let operation = delay.operation();
        if !claim
            .subject()
            .owns_operation(operation.model(), operation.key())
        {
            continue;
        }
        if !matches!(delay.distribution(), DelayDistribution::Discrete(_)) {
            return Ok(None);
        }
        let text = match admission.as_deref_mut() {
            Some(admission) => {
                let cancel = admission.cancel();
                system
                    .operation_text_with_budget(
                        operation.declaring(),
                        operation.name(),
                        IdentityLimits::default(),
                        admission,
                        cancel,
                    )
                    .map_err(|error| {
                        super::digital::source_admission_refusal(admission.refusal(error))
                    })?
            }
            None => system.operation_text(operation.declaring().clone(), operation.name()),
        };
        if let Some(text) = text {
            if let Some(admission) = admission.as_deref_mut() {
                let work = u64::try_from(given.len().saturating_add(1))
                    .unwrap_or(u64::MAX)
                    .saturating_mul(
                        u64::try_from(text.len())
                            .unwrap_or(u64::MAX)
                            .saturating_add(17),
                    )
                    .saturating_mul(2);
                admission.work(work).map_err(|_| {
                    super::digital::source_admission_refusal(
                        admission.refusal(ModelKeyError::Denied),
                    )
                })?;
                if given.contains(text) {
                    continue;
                }
                // This set only grows. One complete branching node per new
                // name bounds every allocation prefix, including splits.
                let node = std::mem::size_of::<&str>()
                    .saturating_mul(16)
                    .saturating_add(256);
                admission
                    .reserve_storage(u64::try_from(node).unwrap_or(u64::MAX))
                    .map_err(|_| {
                        super::digital::source_admission_refusal(
                            admission.refusal(ModelKeyError::Denied),
                        )
                    })?;
            }
            given.insert(text);
        }
    }
    if given.is_empty() {
        return Ok(Some(DelayClass::Free));
    }
    let operations = match admission.as_deref_mut() {
        Some(admission) => {
            let cancel = admission.cancel();
            system
                .operations_with_budget(IdentityLimits::default(), admission, cancel)
                .map_err(|error| {
                    super::digital::source_admission_refusal(admission.refusal(error))
                })?
        }
        None => system.operations(),
    };
    for (_, _, text) in operations {
        if let Some(admission) = admission.as_deref_mut() {
            let work = u64::try_from(given.len().saturating_add(1))
                .unwrap_or(u64::MAX)
                .saturating_mul(
                    u64::try_from(text.len())
                        .unwrap_or(u64::MAX)
                        .saturating_add(1),
                );
            admission.work(work).map_err(|_| {
                super::digital::source_admission_refusal(admission.refusal(ModelKeyError::Denied))
            })?;
        }
        if !given.contains(text) {
            return Ok(Some(DelayClass::Mixed));
        }
    }
    Ok(Some(DelayClass::Given))
}

/// The form of `claim` and whether its value is the maximum of a reach,
/// until or deadline event (the minimum of the matching `always`).
fn claim_form(claim: fsl_replay::ClaimRef<'_>) -> (ClaimForm, bool) {
    let at_most = |bound: &Bound| matches!(bound, Bound::AtMost(_));
    match &claim.form() {
        ProbForm::Reach { bound, target } => {
            let always = matches!(target, ReachTarget::Always(_));
            (ClaimForm::Reachability, at_most(bound) != always)
        }
        ProbForm::ExpectedReward { .. } => (ClaimForm::ExpectedAccumulate, false),
        ProbForm::MeanTime { .. } => (ClaimForm::ExpectedElapsed, false),
        ProbForm::LongRunFraction { weight, .. } => (
            match weight {
                Some(Weighting::Delay) => ClaimForm::DelayWeightedFraction,
                Some(Weighting::Reward(_)) | None => ClaimForm::DiscreteStepMeasure,
            },
            false,
        ),
        ProbForm::MeanOfFraction { fraction, .. } => (fraction_form(fraction), false),
        ProbForm::Quantile {
            measure, threshold, ..
        } => (measure_form(measure, threshold), false),
        ProbForm::Probability { bound, event } => match event {
            Event::Compare {
                measure,
                bound: compared,
            } => (measure_form(measure, compared), false),
            Event::Formula { formula, .. } => match event_shape(formula) {
                Some((form, always)) => (form, at_most(bound) != always),
                None if nested_window(formula) || window_combination(formula) => {
                    (ClaimForm::NestedWindow, false)
                }
                None => (untimed_or_other(formula), false),
            },
        },
    }
}

fn measure_form(measure: &BoundedMeasure, compared: &Bound) -> ClaimForm {
    let horizon = |timed: bool| {
        if timed {
            ClaimForm::TimeHorizonMeasure
        } else {
            ClaimForm::DiscreteStepMeasure
        }
    };
    match measure {
        BoundedMeasure::Elapsed { .. } => match compared {
            Bound::AtMost(_) => ClaimForm::ElapsedAtMost,
            Bound::AtLeast(_) => ClaimForm::OtherElapsed,
        },
        BoundedMeasure::Accumulate { timed_within, .. }
        | BoundedMeasure::Steps { timed_within, .. } => horizon(timed_within.is_some()),
        BoundedMeasure::Fraction(fraction) => fraction_form(fraction),
    }
}

fn fraction_form(fraction: &FractionMeasure) -> ClaimForm {
    match (&fraction.weight(), fraction.timed_window().is_some()) {
        (Some(Weighting::Delay), _) => ClaimForm::DelayWeightedFraction,
        (Some(Weighting::Reward(_)), true) => ClaimForm::TimeHorizonMeasure,
        (None, true) => ClaimForm::UnweightedTimeFraction,
        (_, false) => ClaimForm::DiscreteStepMeasure,
    }
}

/// A reachability or until event over state predicates, or a bounded
/// deadline event, and whether it is an `always`; `None` for any other formula.
#[implements("FR-921-AC-5")]
pub(super) fn event_shape(formula: &CheckedTemporalFormula) -> Option<(ClaimForm, bool)> {
    let formula = formula.formula();
    let nodes = formula.nodes();
    let holds = |id: filament_checked::model::temporal::FormulaNodeId| {
        matches!(nodes.get(id.index()), Some(FormulaNode::Holds { .. }))
    };
    let shape = |interval: &Option<CheckedInterval>| match interval {
        None => Some(ClaimForm::Reachability),
        Some(CheckedInterval::Timed(interval)) if interval.upper().is_some() => {
            // A window opening later has no plain-deadline tail (FR-196): the
            // table reads it as one window the region process builds.
            Some(if interval.lower().numerator().as_big().is_zero() {
                ClaimForm::DeadlineEvent
            } else {
                ClaimForm::SingleWindow
            })
        }
        Some(_) => None,
    };
    match nodes.get(formula.root().index())? {
        FormulaNode::Unary {
            operator,
            interval,
            operand,
        } if holds(*operand) => match operator {
            UnaryTemporal::Eventually => Some((shape(interval)?, false)),
            UnaryTemporal::Always => Some((shape(interval)?, true)),
            UnaryTemporal::Once | UnaryTemporal::Historically => None,
        },
        FormulaNode::Binary {
            operator: BinaryTemporal::Until,
            interval,
            left,
            right,
        } if holds(*left) && holds(*right) => Some((shape(interval)?, false)),
        _ => None,
    }
}

/// Whether a timed formula is not one of EN-5's origin deadline-event forms.
/// FR-204 sends every other bounded-window formula through the region route.
#[implements("FR-921-AC-5")]
pub(super) fn requires_region(formula: &CheckedTemporalFormula) -> bool {
    let has_timed_interval = formula.formula().nodes().iter().any(|node| {
        matches!(
            node,
            FormulaNode::Unary {
                interval: Some(CheckedInterval::Timed(_)),
                ..
            } | FormulaNode::Binary {
                interval: Some(CheckedInterval::Timed(_)),
                ..
            }
        )
    });
    has_timed_interval && event_shape(formula).is_none()
}

/// Whether the root is a timed `eventually` or `always` whose operand is a
/// timed `eventually` or `always`, nested to any depth over one `holds` atom
/// (FR-922: a nested timed window, read by FR-196's window monitor), such as
/// `always[0, 0] eventually[2, 2] P` or `always[0, 4] always[2, 2] P`.
#[implements("FR-921-AC-5", "FR-204-AC-21")]
fn nested_window(formula: &CheckedTemporalFormula) -> bool {
    let formula = formula.formula();
    let nodes = formula.nodes();
    let timed = |index: usize| match nodes.get(index) {
        Some(FormulaNode::Unary {
            operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
            interval: Some(CheckedInterval::Timed(interval)),
            operand,
        }) if interval.upper().is_some() => Some(operand.index()),
        _ => None,
    };
    let Some(mut at) = timed(formula.root().index()) else {
        return false;
    };
    let mut depth = 1_usize;
    while let Some(operand) = timed(at) {
        at = operand;
        depth += 1;
    }
    depth >= 2 && matches!(nodes.get(at), Some(FormulaNode::Holds { .. }))
}

/// Whether the formula is a Boolean combination of bounded timed windows:
/// every node under the root is a state predicate, a constant, `not`, `and`,
/// `or`, `implies`, or a timed `eventually`, `always` or `until` with an
/// upper end, and at least one node is such a window. That covers `and` and
/// `or` of windows, `not` and `implies` over windows, and a window over a
/// combination, all read by the same FR-196 window monitor as a nested window
/// (FR-204-AC-21, FR-204-AC-58). A step-bounded, past, unbounded or `release`
/// operand is no window, so the formula is not a combination. The walk keeps
/// its stack on the heap, so a formula of any depth is read.
#[implements("FR-204-AC-58")]
fn window_combination(formula: &CheckedTemporalFormula) -> bool {
    let formula = formula.formula();
    let nodes = formula.nodes();
    let bounded = |interval: &Option<CheckedInterval>| matches!(interval, Some(CheckedInterval::Timed(interval)) if interval.upper().is_some());
    let mut pending = vec![formula.root().index()];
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
            }) if bounded(interval) => {
                windows += 1;
                pending.push(operand.index());
            }
            Some(FormulaNode::Binary {
                operator: BinaryTemporal::Until,
                interval,
                left,
                right,
            }) if bounded(interval) => {
                windows += 1;
                pending.extend([left.index(), right.index()]);
            }
            _ => return false,
        }
    }
    windows > 0
}

/// A formula that is no single event: a step-bounded one reads only the
/// discrete steps; any other, a timed window included, does not.
fn untimed_or_other(formula: &CheckedTemporalFormula) -> ClaimForm {
    let nodes = formula.formula().nodes();
    let interval = |node: &FormulaNode| match node {
        FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
            interval.clone()
        }
        _ => None,
    };
    let step_bounded = nodes
        .iter()
        .filter_map(interval)
        .all(|interval| matches!(interval, CheckedInterval::Steps(_)))
        && nodes.iter().filter_map(interval).next().is_some();
    if step_bounded {
        ClaimForm::DiscreteStepMeasure
    } else {
        ClaimForm::OtherFormula
    }
}

/// `A` of an elapsed measure, whose first position the measure starts at.
fn elapsed_from(
    claim: &filament_checked::model::probabilistic::CheckedProbabilisticClaim,
) -> Option<&CheckedPredicate> {
    match &claim.form() {
        ProbForm::Quantile {
            measure: BoundedMeasure::Elapsed { from, .. },
            ..
        }
        | ProbForm::Probability {
            event:
                Event::Compare {
                    measure: BoundedMeasure::Elapsed { from, .. },
                    ..
                },
            ..
        } => Some(from),
        _ => None,
    }
}

/// Whether `from` is not false at any initial state, for any `over` binding,
/// so the measure starts at position 0 on every run. An initial state where
/// it has no value ends the run there, which the product reports; any
/// failure to read it counts as a later start.
fn holds_at_every_initial(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    from: &CheckedPredicate,
    cancel: &Cancel,
) -> Result<bool, fsl_eval::simulation::ExpansionStop> {
    let bindings = match &claim.over() {
        None => vec![None],
        Some(over) => {
            let ValueType::Reference(object) = over.1 else {
                return Ok(false);
            };
            let Ok(instances) = system.instances(over.1) else {
                return Ok(false);
            };
            let mut bindings = Vec::with_capacity(instances.len());
            for instance in instances {
                let Ok(reference) = system.written_reference(object.clone(), &instance) else {
                    return Ok(false);
                };
                bindings.push(Some(reference));
            }
            bindings
        }
    };
    for initial in timed.initial()? {
        for binding in &bindings {
            match system.state_predicates_with_cancel(
                initial.discrete(),
                &[(from, binding.as_ref())],
                cancel,
            ) {
                Ok(readings)
                    if !readings
                        .iter()
                        .any(|reading| matches!(reading, PredicateReading::False)) => {}
                Err(stop) if stop.allocation_requested.is_some() => return Err(stop),
                _ => return Ok(false),
            }
        }
    }
    Ok(true)
}

enum TimeLockFact {
    /// No time-lock is reachable over the dense runs.
    None,
    /// One is, or the search did not establish that none is.
    ReachableOrUnknown,
    Stopped(ProductStop),
}

/// Whether a time-lock is reachable over the subject's dense runs, by
/// EN-6's time-lock-freedom search on zones (never by the digital product).
#[implements("FR-1042-AC-11", "FR-921-AC-5")]
fn time_lock(
    timed: &TimedSystem<'_, '_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
) -> TimeLockFact {
    if cancel.poll() {
        if let Some(cause) = cancel.tripped() {
            return TimeLockFact::Stopped(ProductStop::Cancelled(cause));
        }
    }
    // With dense time and no invariant or urgency, every positive delay is
    // enabled at every valuation; no auxiliary graph is needed for this fact.
    if timed.timed_model().is_some_and(|model| {
        matches!(
            timed.source().source,
            filament_checked::model::temporal::TimeSourceKind::Dense
        ) && model.invariants().is_empty()
            && model.urgency().is_empty()
    }) {
        return TimeLockFact::None;
    }
    let max_states = u64::try_from(limits.model.limits.max_states).unwrap_or(u64::MAX);
    let max_transitions = u64::try_from(limits.model.limits.max_transitions).unwrap_or(u64::MAX);
    let search_limits = ZoneCheckLimits {
        max_symbolic_states: max_states,
        max_symbolic_transitions: max_transitions,
        ..ZoneCheckLimits::default()
    };
    observe(&search_limits, timed.max_clocks().get(), None);
    let outcome = check_timed_model(
        ZoneCheckRequest {
            subject: timed,
            item: ZoneCheckItem::TimeLockFreedom,
            obligation: ItemObligation {
                subject: (),
                kind: ObligationKind::TimeLockFreedom,
                reductions: ObligationReductions::default(),
            },
            limits: search_limits,
            reductions: &Reductions::default(),
        },
        cancel,
    );
    if let Ok(ZoneCheckOutcome::Stopped { cause, .. }) = &outcome {
        observe(&search_limits, timed.max_clocks().get(), Some(*cause));
    }
    let stopped = |limit, value| TimeLockFact::Stopped(ProductStop::Limit { limit, value });
    match outcome {
        Err(crate::zone_check::ZoneCheckRefusal::NativeConstruction(stop)) => {
            TimeLockFact::Stopped(ProductStop::NativeConstruction(stop))
        }
        Ok(
            ZoneCheckOutcome::Holds { .. }
            | ZoneCheckOutcome::Undecided {
                cause: ZoneUndecided::NoInitialState,
                ..
            },
        ) => TimeLockFact::None,
        Ok(ZoneCheckOutcome::Stopped { cause, .. }) => match cause {
            ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicStates(value)) => {
                stopped(ModelCheckLimit::ExactProbMaxStates, value)
            }
            ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicTransitions(value)) => {
                stopped(ModelCheckLimit::ExactProbMaxTransitions, value)
            }
            ZoneStop::LimitReached(_) => TimeLockFact::ReachableOrUnknown,
            ZoneStop::Cancelled => TimeLockFact::Stopped(ProductStop::Cancelled(
                cancel.tripped().unwrap_or(CancelCause::Requested),
            )),
        },
        _ => TimeLockFact::ReachableOrUnknown,
    }
}

#[cfg(test)]
mod paid_delay_class_tests;
