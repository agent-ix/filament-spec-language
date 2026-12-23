// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original caller admission for the ordinary timed initial constructor.

use super::*;
use filament_exact::{Bounds, CancelCause};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};

/// A route context over `bounds` whose builder holds no byte.
pub(super) fn starved(bounds: &Bounds) -> EvalContext<'_> {
    crate::support::route::root_with_storage(bounds, 0)
}

/// Whether `error` is the builder's own workspace refusal.
pub(super) fn workspace_refused(error: &ModelKeyError) -> bool {
    matches!(
        error,
        ModelKeyError::Stopped(record)
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    )
}

#[trace("FR-204-AC-45", "FR-230-AC-48")]
#[test]
fn paid_timed_initial_preserves_count_distribution_order_and_bound_sentinel() {
    let fields = ["u", "v"]
        .into_iter()
        .map(|name| {
            (
                name,
                "ix://filament/native/Clock".to_owned(),
                Some(json!({"lower": 0, "ordered": true, "unique": false})),
            )
        })
        .collect();
    let world = world_holding(
        cells_document(vec![], fields, &[], &[]),
        "",
        &only(&["work"], ""),
        json!({"t": {"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}}}),
    );
    let held = system(&world);
    let ctx = crate::ctx();
    let timed =
        TimedSystem::with_max_clocks(&held, "M", std::num::NonZeroU64::new(5).unwrap(), &ctx)
            .expect("the two unbounded clock counts share the original bound");
    let legacy = timed
        .initial(&ctx)
        .expect("the fixture initial domain constructs");
    let admitted = timed
        .initial_with_budget(IdentityLimits::default(), &ctx)
        .expect("the original constructor is admitted");
    let keys = |states: &[TimedState]| {
        states
            .iter()
            .map(|state| timed.state_key(state, &ctx).unwrap())
            .collect::<Vec<_>>()
    };
    assert_eq!(
        keys(&admitted),
        keys(&legacy),
        "stable original distribution order and sentinel"
    );
    assert!(admitted.len() > 3, "both count holders actually expand");
    assert!(
        timed
            .live_clocks(admitted.last().unwrap().discrete(), &ctx)
            .unwrap()
            > 5
    );

    let bounds = crate::support::route::bounds();
    let refused = timed.initial_with_budget(IdentityLimits::default(), &starved(&bounds));
    assert!(initial_refused(&refused, false), "{refused:?}");

    let bounds = crate::support::route::cancelled(CancelCause::Deadline);
    let cancelled = timed.initial_with_budget(
        IdentityLimits::default(),
        &crate::support::route::root(&bounds),
    );
    assert!(initial_refused(&cancelled, true), "{cancelled:?}");
}

#[trace("FR-204-AC-45", "FR-230-AC-48")]
#[test]
fn paid_timed_initial_and_state_copy_preserve_optional_presence_and_provenance() {
    let world = world_over(option_clock_document(), "", &only(&["work"], ""));
    let held = system(&world);
    let ctx = crate::ctx();
    let timed = TimedSystem::new(&held, "M", &ctx).unwrap();
    let legacy = timed
        .initial(&ctx)
        .expect("the fixture initial domain constructs");
    let initial = timed
        .initial_with_budget(IdentityLimits::default(), &ctx)
        .unwrap();
    assert_eq!(initial.len(), 2, "both original optional-clock presences");
    let bounds = crate::support::route::bounds();
    for (state, expected) in initial.into_iter().zip(&legacy) {
        assert_eq!(
            timed.state_key(&state, &ctx).unwrap(),
            timed.state_key(expected, &ctx).unwrap()
        );
        let (model, clocks) = state.into_parts();
        let copy = held
            .clone_state_with_budget(&model, IdentityLimits::default(), &ctx)
            .unwrap();
        assert_eq!(copy.anchor(), model.anchor());
        assert_eq!(copy.reached_by(), model.reached_by());
        assert_eq!(
            timed
                .state_key(&TimedState::new(copy, clocks), &ctx)
                .unwrap(),
            timed.state_key(expected, &ctx).unwrap()
        );
        let refused =
            held.clone_state_with_budget(&model, IdentityLimits::default(), &starved(&bounds));
        assert!(
            matches!(&refused, Err(error) if workspace_refused(error)),
            "{refused:?}"
        );
    }
}

/// Whether `stop` is the builder's workspace refusal, or with `cancelled`
/// the deadline the route was cancelled with.
pub(super) fn kernel_refused(
    stop: Option<&fsl_foundation::stop_record::StopRecord>,
    cancelled: bool,
) -> bool {
    match stop.map(|record| record.cause) {
        Some(fsl_foundation::stop_record::StopCause::Deadline) => cancelled,
        Some(fsl_foundation::stop_record::StopCause::StorageLimit) => !cancelled,
        _ => false,
    }
}

/// Whether a paid initial construction refused with the builder's workspace
/// or, with `cancelled`, the deadline; the refusal surfaces either as the
/// identity error or as the expansion's kernel stop.
pub(super) fn initial_refused<T>(
    result: &Result<T, ModelKeyExpansionError>,
    cancelled: bool,
) -> bool {
    match result {
        Err(ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop))) => {
            kernel_refused(Some(stop), cancelled)
        }
        Err(ModelKeyExpansionError::Expansion(stop)) => {
            kernel_refused(stop.stop_record(), cancelled)
        }
        _ => false,
    }
}
