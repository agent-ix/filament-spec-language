// SPDX-License-Identifier: AGPL-3.0-or-later
//! The execution contexts of the explicit-state routes.
//!
//! A route root builds the shared [`Bounds`] once, from the run's value limits
//! and cancellation handle, and then one route-level [`Exec`] over it for the
//! discrete visits its own search bounds count. The evaluator's context (step
//! counter, frame stack, stop-at-step) is built from the same bounds by the
//! system the route evaluates, and is passed to every evaluator call. Nothing
//! here counts work: a visit is one state, edge or permutation step admitted
//! against the run's `max_transitions`.

use filament_exact::{
    Bounds, Cancel, CancelCause, LimitKind, StorageBudget, StorageClass, ValueLimits,
};
use fsl_foundation::exec::{Exec, StorageOwner};
use fsl_foundation::setting::Setting;
use fsl_foundation::stop_record::{RoutePosition, StopCause, StopRecord};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;

/// The shared bounds of one route: the value limits and the run's
/// cancellation handle.
#[must_use]
pub(crate) fn bounds(limits: ValueLimits, cancel: &Cancel) -> Bounds {
    Bounds::new(limits, cancel.clone())
}

/// The route-level context over `bounds`, owning the retained bytes the route
/// holds for `analysis.retained_bytes`.
pub(crate) fn route<'b>(bounds: &'b Bounds) -> Exec<'b> {
    let retained = Setting::AnalysisRetainedBytes
        .default_bound()
        .unwrap_or(u64::MAX);
    Exec::route_root(
        bounds,
        StorageOwner::new(
            StorageBudget::new(StorageClass::Retained, retained),
            Setting::AnalysisRetainedBytes.name(),
        ),
    )
}

/// Admit one graph visit (a state, an edge or a permutation step) against
/// `max_transitions`, observing cancellation first.
///
/// # Errors
///
/// The stop record of a cancellation, a deadline or the exhausted bound.
pub(crate) fn visit(exec: &Exec<'_>, max_transitions: u64) -> Result<(), Box<StopRecord>> {
    exec.poll()?;
    exec.visit(Setting::ModelCheckMaxTransitions.name(), max_transitions)
}

/// Record the search position a later stop reports.
pub(crate) fn at(exec: &Exec<'_>, kind: &'static str, index: u64) {
    exec.set_position(RoutePosition { kind, index });
}

/// What a stop record means to an engine outcome.
pub(crate) enum Reached {
    /// A cancellation or the deadline: never a verdict.
    Interrupted(CancelCause),
    /// A named bound and its configured value.
    Limit(ModelCheckLimit, u64),
    /// A bound this engine reports without a named limit.
    Unnamed,
}

/// Read a stop record for an engine outcome.
pub(crate) fn reached(record: &StopRecord) -> Reached {
    let bound = record.bound.unwrap_or(0);
    match record.cause {
        StopCause::Cancelled => Reached::Interrupted(CancelCause::Requested),
        StopCause::Deadline => Reached::Interrupted(CancelCause::Deadline),
        StopCause::ValueLimit => record
            .setting
            .and_then(|setting| setting.strip_prefix("value."))
            .and_then(LimitKind::from_code)
            .map_or(Reached::Unnamed, |counter| {
                Reached::Limit(ModelCheckLimit::ValueLimit { counter }, bound)
            }),
        StopCause::SearchLimit => match record.setting {
            Some(name) if name == Setting::ModelCheckMaxTransitions.name() => {
                Reached::Limit(ModelCheckLimit::MaxTransitions, bound)
            }
            Some(name) if name == Setting::ModelCheckMaxStates.name() => {
                Reached::Limit(ModelCheckLimit::MaxStates, bound)
            }
            _ => Reached::Unnamed,
        },
        StopCause::StorageLimit | StopCause::LiveFrames | StopCause::InputLimit => Reached::Unnamed,
    }
}

/// Bounds no value reaches, for test worlds that exercise a route and not a
/// limit.
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn unlimited() -> Bounds {
    bounds(
        ValueLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
        },
        &Cancel::new(),
    )
}
