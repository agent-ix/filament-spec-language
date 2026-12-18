// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5's route choice over a timed subject (ADR-038 RL-7): the admission
//! table of `fsl_eval::simulation::model` read with EN-5's own conditions,
//! and the time-lock fact from EN-6's zone search. It names two engines, so
//! it lives in the adapter (ADR-040 D-2).

use filament_exact::{Cancel, CancelCause};
use fsl_eval::simulation::model::{en5_route, ModelSystem, RegionCause, RouteChoice, TimedSystem};
use fsl_foundation::budget::SearchPolicy;
use fsl_replay::ModelCheckLimit;
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::{ObligationReductions, Reductions};
use ix_trace_rs::implements;

use crate::exact_probabilistic::route::conditions;
use crate::exact_probabilistic::{timed_region_route, ExactProbLimits, ProductStop};
use crate::zone_check::{
    check_timed_model_under, ZoneCheckItem, ZoneCheckLimit, ZoneCheckLimits, ZoneCheckOutcome,
    ZoneCheckRefusal, ZoneCheckRequest, ZoneStop, ZoneUndecided,
};

/// How EN-5 reads one claim over a timed subject.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum TimedRoute {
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
pub(super) fn timed_route(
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
pub(super) fn fairness_free_route(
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
        SearchPolicy::V1,
    )
}

/// Preserve the actual optional time-lock search configuration and typed stop.
#[implements("FR-286-AC-31")]
pub(super) fn timed_route_with_limits(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
) -> Option<TimedRoute> {
    timed_route_under(
        system,
        timed,
        claim,
        limits,
        cancel,
        observe,
        SearchPolicy::V1,
    )
}

pub(super) fn timed_route_under(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
    policy: SearchPolicy,
) -> Option<TimedRoute> {
    route_of(system, timed, claim, limits, cancel, false, observe, policy)
}

#[expect(
    clippy::too_many_arguments,
    reason = "the EN-5 route and its fairness-free projection share the EN-6 policy"
)]
fn route_of(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    fairness_free: bool,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
    policy: SearchPolicy,
) -> Option<TimedRoute> {
    let conditions = match conditions(system, timed, claim, cancel) {
        Ok(Some(mut conditions)) => {
            conditions.fairness &= !fairness_free;
            conditions
        }
        Ok(None) => return None,
        Err(stop) => return Some(TimedRoute::Stopped(ProductStop::NativeConstruction(stop))),
    };
    let lock = || match time_lock(timed, limits, cancel, observe, policy) {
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
pub(super) fn region_product(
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
pub(super) fn region_product_with_limits(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
) -> Result<bool, ProductStop> {
    region_product_under(
        system,
        timed,
        claim,
        limits,
        cancel,
        observe,
        SearchPolicy::V1,
    )
}

pub(super) fn region_product_under(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: fsl_replay::ClaimRef<'_>,
    limits: &ExactProbLimits,
    cancel: &Cancel,
    observe: &mut dyn FnMut(&ZoneCheckLimits, u64, Option<ZoneStop>),
    policy: SearchPolicy,
) -> Result<bool, ProductStop> {
    let strict = timed_region_route(timed, claim);
    let Some(conditions) =
        conditions(system, timed, claim, cancel).map_err(ProductStop::NativeConstruction)?
    else {
        return Ok(strict);
    };
    let lock = || match time_lock(timed, limits, cancel, observe, policy) {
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
    policy: SearchPolicy,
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
            timed.source().source().clone(),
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
    let outcome = check_timed_model_under(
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
        policy,
    );
    if let Ok(ZoneCheckOutcome::Stopped { cause, .. }) = &outcome {
        observe(&search_limits, timed.max_clocks().get(), Some(*cause));
    }
    let stopped = |limit, value| TimeLockFact::Stopped(ProductStop::Limit { limit, value });
    match outcome {
        Err(ZoneCheckRefusal::NativeConstruction(stop)) => {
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
