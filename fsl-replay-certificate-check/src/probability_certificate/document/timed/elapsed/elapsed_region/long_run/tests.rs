// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::probability_certificate::ProbabilityBounds;
use crate::probability_certificate::document::general_long_run::NativeGeneralLongRunControl;
use ix_trace_rs::trace;

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn native_guarded_query_uses_original_spent_prefix_and_cancel_owner() {
    let document = crate::timed_world::document(&["x"], &[("pulse", &[])]);
    let body = format!(
        "{}\n\
            pre Pulse using v on M::Call::pulse {{ true }}\n\
            probabilistic Q using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
    let system = world.system();
    let claim = &world.package.checked().probabilistic_model().claims()[0];
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    let cancel = crate::Cancel::new();
    let mut limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let initial = budget.initial_states(&timed).unwrap().remove(0);
    let frame = Frame::initial(&timed, &initial, &[2], &mut budget).unwrap();
    let expansion = physical_expansion(&frame, &timed, &mut budget).unwrap();
    assert!(!expansion.steps.is_empty());
    let spent = *budget.storage;
    let repeated = physical_expansion(&frame, &timed, &mut budget)
        .expect("the repeated native pulse remains defined");
    assert_eq!(repeated.steps.len(), expansion.steps.len());
    for (original, repeated) in expansion.steps.iter().zip(&repeated.steps) {
        assert_eq!(repeated.transition(), original.transition());
        assert_eq!(repeated.parts(), original.parts());
        assert_eq!(repeated.resets(), original.resets());
        assert_eq!(repeated.carries(), original.carries());
        assert_eq!(repeated.post().reached_by(), original.post().reached_by());
    }
    assert!(
        *budget.storage >= spent,
        "the repeated native query preserves its consumed prefix"
    );
    let spent = *budget.storage;
    budget.limits.storage_bytes = spent;
    cancel.cancel(filament_exact::CancelCause::Deadline);
    cancel.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        physical_expansion(&frame, &timed, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    assert_eq!(
        *budget.storage, spent,
        "the original query cancellation retains its cause and spent prefix"
    );
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn native_undefined_post_candidate_key_keeps_first_storage_stop_and_cancel() {
    let document = crate::timed_world::document(&["x"], &[("pulse", &[])]);
    let body = format!(
        "{}\n\
            function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
            pre Pulse using v on M::Call::pulse {{ true }}\n\
            post Ratio using v on M::Call::pulse {{ quotient(self.phase) > 0 }}\n\
            probabilistic Q using inf on M under every scheduler on origin {{\n\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
        crate::timed_world::DENSE
    );
    let profiles = format!(
        "{}profile d = \"filament.value.integer-division.truncating/v1\";\n",
        crate::timed_hand_models::PROFILES
    );
    let world = crate::timed_world::world_with_mode(
        &document,
        &profiles,
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let system = world.system();
    let claim = &world.package.checked().probabilistic_model().claims()[0];
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    let cancel = crate::Cancel::new();
    let mut limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 23;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
    let initial = budget.initial_states(&timed).unwrap().remove(0);
    let frame = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
    let finding = {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        timed
            .guarded_expansion_with_budget(
                &frame.state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                budget.cancel,
            )
            .unwrap()
            .unwrap()
    };
    assert!(
        finding.undefined.is_some(),
        "real undefined post reaches the native contract candidate-key writer"
    );
    assert!(finding.refused.is_none());
    let spent = *budget.storage;
    budget.limits.storage_bytes = spent;
    let error = match physical_expansion(&frame, &timed, &mut budget) {
        Err(error) => error,
        Ok(_) => panic!("candidate-key acquisition must stop at its original spent ceiling"),
    };
    assert!(
        matches!(&error, Error::Limit {
            limit: crate::ProbabilityDocumentLimit::StorageBytes, bound, actual
        } if *bound == spent && *actual > spent),
        "native candidate-key first stop: {error:?}"
    );
    assert_eq!(*budget.storage, spent, "denied key buffer is not retained");
    cancel.cancel(filament_exact::CancelCause::Deadline);
    cancel.cancel(filament_exact::CancelCause::Requested);
    assert!(matches!(
        physical_expansion(&frame, &timed, &mut budget),
        Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
    ));
    assert_eq!(*budget.storage, spent);
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
#[test]
fn general_actual_ready_frame_keeps_fraction_order_and_original_physical_clocks() {
    let document = crate::timed_world::document(&["x", "y"], &[("reset", &["x"])]);
    let body = format!(
        "{}\
            pre Reset using v on M::Call::reset {{ true }}\n\
            post ResetX using v on M::Call::reset {{ self.x = 0 ms }}\n\
            time invariant BoundX when {{ true }} {{ self.x <= 2 ms }}\n\
            time invariant BoundY when {{ true }} {{ self.y <= 2 ms }}\n\
            probabilistic Law using inf on M under every scheduler on origin {{\
            long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
        crate::timed_world::DENSE,
    );
    let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
    let system = world.system();
    let claim = &world.package.checked().probabilistic_model().claims()[0];
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    let cancel = crate::Cancel::new();
    let limits = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let fraction = |n, d| Rational::new(Integer::from(n), Integer::from(d)).unwrap();
    let initial = budget.initial_states(&timed).unwrap().remove(0);
    let delayed = timed
        .delay(&initial, &fraction(1_u64, 2_u64))
        .unwrap()
        .unwrap();
    let reset = timed.steps(&delayed).unwrap().remove(0).1;
    let actual = timed
        .delay(&reset, &fraction(1_u64, 4_u64))
        .unwrap()
        .unwrap();
    let caps = [3, 3];
    let frame = Frame::at_point(&timed, &actual, &caps, 1, &mut budget).unwrap();
    assert_eq!(actual.clocks().values(), &[fraction(1, 4), fraction(3, 4)]);
    assert_eq!(frame.live_slots, [0, 1]);
    assert_eq!(frame.corner, [0, 0]);
    assert_eq!(frame.commit, None);
    assert_eq!(
        frame.region.places(),
        [
            ClockPlace::Open {
                integer: 0,
                class: 1
            },
            ClockPlace::Open {
                integer: 0,
                class: 2
            },
        ]
    );
    assert!(frame.region.closure_vertices().contains(&frame.corner));
    assert_ne!(
        frame.physical(&timed, 1, &mut budget).unwrap().clocks(),
        actual.clocks(),
        "the region representative is not the actual reached tuple"
    );
    plans::authenticate_ready(
        &frame,
        &actual,
        &SourceContext::new(&timed, &caps, 1),
        &mut budget,
    )
    .unwrap();
    assert!(
        Frame::initial(&timed, &actual, &caps, &mut budget).is_err(),
        "later actual Ready does not masquerade as an initial zero-clock state"
    );
    let saturated = Frame::at_point(&timed, &actual, &[1, 1], 1, &mut budget).unwrap();
    assert_eq!(
        saturated.region.places(),
        [ClockPlace::Saturated, ClockPlace::Saturated]
    );
    assert_eq!(saturated.corner, [0, 0]);
    assert!(Frame::at_point(&timed, &actual, &[3], 1, &mut budget).is_err());
    assert!(Frame::at_point(&timed, &actual, &caps, 0, &mut budget).is_err());
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_actual_ready_frame_retains_original_spent_prefix_and_cancellation() {
    super::super::source_lock::tests::original_source(
        true,
        false,
        |timed, _, limits, cancel, meter, storage| {
            let mut budget = Budget {
                limits,
                cancel,
                meter,
                storage,
            };
            let initial = budget.initial_states(timed).unwrap().remove(0);
            let quarter = Rational::new(Integer::from(1_u64), Integer::from(4_u64)).unwrap();
            let actual = timed.delay(&initial, &quarter).unwrap().unwrap();
            let frame = Frame::at_point(timed, &actual, &[2], 1, &mut budget).unwrap();
            assert_eq!(
                frame.region.places(),
                [ClockPlace::Open {
                    integer: 0,
                    class: 1
                }]
            );
            let prefix = *budget.storage;
            assert!(prefix > 0);
            budget.limits.storage_bytes = prefix;
            let error = Frame::at_point(timed, &actual, &[2], 1, &mut budget)
                .err()
                .unwrap();
            assert!(
                matches!(error, Error::Limit { limit: crate::probability_certificate::document::ProbabilityDocumentLimit::StorageBytes, bound, actual }
                    if bound == prefix && actual > prefix)
            );
            assert_eq!(*budget.storage, prefix);
            cancel.cancel(filament_exact::CancelCause::Deadline);
            assert!(matches!(
                Frame::at_point(timed, &actual, &[2], 1, &mut budget),
                Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
            ));
            assert_eq!(*budget.storage, prefix);
        },
    );
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_fairness_enabledness_requires_every_original_positive_draw() {
    let world = crate::timed_world::general_workload_waiting_lock_with_branch_delay_world(
        1,
        ">= rational(1,4)",
        "<= rational(3,4)",
    );
    let base = world.system();
    let cancel = filament_exact::Cancel::new();
    let early = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let own_bounds = ProbabilityBounds::new(&early, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let system = base.scoped_probability_worker(meter.exec()).unwrap();
    let claim = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Lower")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    let limits = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
    let initial = budget.initial_states(&timed).unwrap().remove(0);
    let frame = Frame::initial(&timed, &initial, &grid.caps, &mut budget).unwrap();
    let choices = physical_choices(&frame, &timed, grid.scale, &mut budget).unwrap();
    assert_eq!(choices.len(), 1);
    assert_eq!(choices[0].draws.len(), 2);
    assert!(choices[0]
        .draws
        .iter()
        .all(|draw| !draw.probability.is_zero()));
    let identities = enabled_physical_identities(&frame, &timed, grid.scale, &mut budget).unwrap();
    assert_eq!(identities.len(), 1);
    assert_eq!(identities[0].0, choices[0].schedule);
    let later = given::after_integral_delay(
        &frame,
        &timed,
        grid.scale,
        grid.scale,
        &grid.caps,
        &mut budget,
    )
    .unwrap()
    .unwrap();
    let point = later.physical(&timed, grid.scale, &mut budget).unwrap();
    assert_eq!(timed.steps(&point).unwrap().len(), 1);
    assert!(physical_choices(&later, &timed, grid.scale, &mut budget)
        .unwrap()
        .is_empty());
    assert!(
        enabled_physical_identities(&later, &timed, grid.scale, &mut budget)
            .unwrap()
            .is_empty(),
        "one feasible draw cannot replace a complete positive law"
    );
}

#[trace("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_reused_race_templates_requalify_each_actual_clock_point() {
    let document = crate::timed_world::document(&["x"], &[("tick", &["phase"])]);
    let body = format!(
        "{}\n\
            pre Tick using v on M::Call::tick {{ self.x = 1 ms }}\n\
            post Ticked using v on M::Call::tick {{ true }}\n\
            time invariant PostFilter when {{ self.phase >= 1 }} {{ self.x <= 0 ms }}\n\
            probabilistic Upper using inf on M under every scheduler on origin \
            {{ long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
    let base = world.system();
    let cancel = filament_exact::Cancel::new();
    let early = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let own_bounds = ProbabilityBounds::new(&early, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let system = base.scoped_probability_worker(meter.exec()).unwrap();
    let claim = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Upper")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    let limits = crate::probability_certificate::document::ProbabilityDocumentLimits::for_exact(
        &crate::ExactProbLimits::default(),
    );
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let initial = budget.initial_states(&timed).unwrap().remove(0);
    let mut frame = Frame::initial(&timed, &initial, &[2], &mut budget).unwrap();
    let templates = physical_templates(&frame, &timed, &mut budget).unwrap();
    let expansion = physical_expansion(&frame, &timed, &mut budget).unwrap();
    let before = *budget.storage;
    let borrowed =
        physical_templates_with(&frame, &expansion.steps, &timed, &mut budget, |step, _| {
            Ok(step)
        })
        .unwrap();
    let borrowed_bytes = *budget.storage - before;
    let before = *budget.storage;
    let owned = physical_templates_with(
        &frame,
        &expansion.steps,
        &timed,
        &mut budget,
        |step, budget| budget.step_copy(&timed, step),
    )
    .unwrap();
    assert!(
        *budget.storage - before > borrowed_bytes,
        "borrowing original posts avoids their owned copy requests"
    );
    assert_eq!(borrowed.len(), owned.len());
    for (view, copy) in borrowed.iter().zip(&owned) {
        assert_eq!(view.schedule, copy.schedule);
        assert_eq!(view.identity, copy.identity);
        assert_eq!(view.draws.len(), copy.draws.len());
        for (view, copy) in view.draws.iter().zip(&copy.draws) {
            assert_eq!(view.probability, copy.probability);
            assert_eq!(view.pending, copy.pending);
            assert_eq!(view.posts.len(), copy.posts.len());
            for (view, copy) in view.posts.iter().zip(&copy.posts) {
                assert!(expansion
                    .steps
                    .iter()
                    .any(|original| std::ptr::eq(*view, original)));
                assert_forked_posts(
                    std::slice::from_ref(*view),
                    std::slice::from_ref(copy),
                    &timed,
                    &mut budget,
                );
            }
        }
    }
    let inventory = physical_template_identities(&frame, &timed, &mut budget).unwrap();
    assert_eq!(inventory.len(), 1);
    assert_eq!(inventory[0].0, templates[0].schedule);
    assert!(
        enabled_physical_identities(&frame, &timed, 1, &mut budget)
            .unwrap()
            .is_empty(),
        "Ready inventory retains a racer enabled only after waiting"
    );
    assert_eq!(
        templates.len(),
        1,
        "the original law retains the later-enabled racer"
    );
    assert_eq!(
        templates[0].draws[0].posts.len(),
        4,
        "all original data posts precede physical invariant qualification"
    );
    let mut saw_enabled = false;
    let mut saw_disabled = false;
    let mut enabled_point = None;
    for _ in 0..5 {
        let before = *budget.storage;
        let reused =
            physical_choices_from_templates(&frame, &templates, &timed, 1, &mut budget).unwrap();
        let reused_bytes = *budget.storage - before;
        let before = *budget.storage;
        let rebuilt = physical_choices(&frame, &timed, 1, &mut budget).unwrap();
        let rebuilt_bytes = *budget.storage - before;
        assert!(
            rebuilt_bytes > reused_bytes,
            "fresh reconstruction includes the original paid law expansion"
        );
        let before = *budget.storage;
        let identities = enabled_physical_identities(&frame, &timed, 1, &mut budget).unwrap();
        assert!(
            *budget.storage - before < rebuilt_bytes,
            "fairness does not copy physical payloads it never consumes"
        );
        assert_eq!(identities.len(), rebuilt.len());
        for ((schedule, operation), choice) in identities.iter().zip(&rebuilt) {
            assert_eq!(schedule, &choice.schedule);
            assert_eq!(operation, &choice.identity.operation);
        }
        assert_eq!(reused.len(), rebuilt.len());
        let point = frame.physical(&timed, 1, &mut budget).unwrap();
        let actual = timed.steps(&point).unwrap();
        let retained_posts = reused
            .iter()
            .flat_map(|choice| &choice.draws)
            .map(|draw| draw.posts.len())
            .sum::<usize>();
        assert_eq!(retained_posts, actual.len());
        if !reused.is_empty() {
            assert_eq!(
                retained_posts, 1,
                "the three invariant-breaking post states remain excluded"
            );
            enabled_point = Some(point);
        }
        saw_enabled |= !reused.is_empty();
        saw_disabled |= reused.is_empty();
        for (left, right) in reused.iter().zip(&rebuilt) {
            assert_eq!(left.schedule, right.schedule);
            assert_eq!(left.draws.len(), right.draws.len());
            for (left, right) in left.draws.iter().zip(&right.draws) {
                assert_eq!(left.probability, right.probability);
                assert_eq!(left.pending, right.pending);
                assert_eq!(left.posts.len(), right.posts.len());
                for (left, right) in left.posts.iter().zip(&right.posts) {
                    assert_eq!(left.transition(), right.transition());
                    assert_eq!(left.resets(), right.resets());
                    assert_eq!(left.carries(), right.carries());
                    assert_eq!(
                        discrete_key(&timed, left.post(), &mut budget).unwrap(),
                        discrete_key(&timed, right.post(), &mut budget).unwrap()
                    );
                }
            }
        }
        let Some((next, _)) = frame.wait_successor(&timed, 1, &mut budget).unwrap() else {
            break;
        };
        frame = next;
    }
    assert!(
        saw_enabled && saw_disabled,
        "reusing the draw law never reuses earlier clock enabledness"
    );
    let point = enabled_point.expect("an enabled original clock point");
    let prefix = *budget.storage;
    let mut admission =
        ProbabilityKeyAdmission::new(budget.meter, budget.storage, prefix, budget.cancel);
    let error = timed
        .guarded_step_enabled_with_budget(
            &point,
            &templates[0].draws[0].posts[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            &cancel,
        )
        .unwrap_err();
    assert!(matches!(admission.refusal(error), Error::Limit {
            limit: crate::ProbabilityDocumentLimit::StorageBytes, bound, ..
        } if bound == prefix));
    drop(admission);
    assert_eq!(
        *budget.storage, prefix,
        "clock-copy denial precedes allocation and keeps the original spent prefix"
    );
    cancel.cancel(filament_exact::CancelCause::Deadline);
    let mut admission =
        ProbabilityKeyAdmission::new(budget.meter, budget.storage, prefix, budget.cancel);
    let error = timed
        .guarded_step_enabled_with_budget(
            &point,
            &templates[0].draws[0].posts[0],
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            &cancel,
        )
        .unwrap_err();
    assert!(matches!(
        admission.refusal(error),
        Error::Cancelled(filament_exact::CancelCause::Deadline)
    ));
}

fn original_node_copy_source(
    cancel: &crate::Cancel,
    check: impl FnOnce(&SourceGraph, &SourceContext<'_, '_, '_>, &mut Budget<'_, '_>),
) {
    let world = crate::timed_world::general_original_share_world(
        true,
        ">= rational(1,10)",
        "<= rational(1,4)",
    );
    let base = world.system();
    let early = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let own_bounds = ProbabilityBounds::new(&early, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let system = base.scoped_probability_worker(meter.exec()).unwrap();
    let original = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Lower")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, original.subject()).unwrap();
    let limits = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel,
        meter,
        storage: &mut storage,
    };
    let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
    let graph = enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
    check(
        &graph,
        &SourceContext::new(&timed, &grid.caps, grid.scale),
        &mut budget,
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn general_template_buffer_growth_preserves_spent_prefix_and_full_requested_capacity() {
    let cancel = crate::Cancel::new();
    original_node_copy_source(&cancel, |_, _, budget| {
        let mut values = budget.vector(2).unwrap();
        values.extend([11_u64, 17]);
        let original = values.as_ptr();
        let prefix = *budget.storage;
        let additional = values.capacity() - values.len() + 1;
        let target = values
            .capacity()
            .checked_mul(2)
            .unwrap()
            .max(values.len() + additional);
        let requested = u64::try_from(target * std::mem::size_of::<u64>()).unwrap();
        budget.limits.storage_bytes = prefix + requested - 1;
        let error = budget.reserve_vector(&mut values, additional).unwrap_err();
        assert!(matches!(error, Error::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                bound,
                ..
            } if bound == prefix + requested - 1));
        assert_eq!(values, [11, 17]);
        assert_eq!(values.as_ptr(), original);
        assert_eq!(*budget.storage, prefix);
        budget.limits.storage_bytes = prefix + requested;
        budget.reserve_vector(&mut values, additional).unwrap();
        values.push(23);
        assert_eq!(values, [11, 17, 23]);
        assert_eq!(
            *budget.storage,
            prefix + requested,
            "the full requested replacement is paid without refunding the old buffer"
        );
        cancel.cancel(crate::CancelCause::Deadline);
        budget.limits.storage_bytes = *budget.storage;
        let error = budget.reserve_vector(&mut values, 0).unwrap_err();
        assert!(matches!(
            error,
            Error::Cancelled(crate::CancelCause::Deadline)
        ));
        assert_eq!(values, [11, 17, 23]);
        assert_eq!(*budget.storage, prefix + requested);
    });
}

#[trace("FR-204-AC-45", "FR-921-AC-33")]
#[test]
fn general_source_clock_cache_preserves_distinct_and_known_whole_keys() {
    let cancel = crate::Cancel::new();
    original_node_copy_source(&cancel, |graph, source, budget| {
        assert!(!source.caps.is_empty());
        assert!(source.clock_identities.get().is_none());
        assert!(
            graph.nodes.len() > 2,
            "distinct original controls and frames"
        );
        for (key, node) in graph.nodes.iter().take(8) {
            let cached = node.frame.key(source, node, budget).unwrap();
            assert_eq!(&cached, key);
            let fresh = SourceContext::new(source.timed, source.caps, source.scale);
            assert_eq!(node.frame.key(&fresh, node, budget).unwrap(), cached);
            assert_eq!(node.frame.key(source, node, budget).unwrap(), cached);
            assert!(
                graph.nodes.contains_key(&cached),
                "known whole-key membership"
            );
        }
        let (key, node) = graph.nodes.first_key_value().unwrap();
        let before = *budget.storage;
        assert_eq!(&node.frame.key(source, node, budget).unwrap(), key);
        let warm_bytes = *budget.storage - before;
        let before = *budget.storage;
        let fresh = SourceContext::new(source.timed, source.caps, source.scale);
        assert_eq!(&node.frame.key(&fresh, node, budget).unwrap(), key);
        assert!(
            *budget.storage - before > warm_bytes,
            "fresh metadata reconstruction is a separate original request"
        );
        let original_bound = budget.limits.storage_bytes;
        budget.limits.storage_bytes = *budget.storage + warm_bytes;
        assert_eq!(&node.frame.key(source, node, budget).unwrap(), key);
        budget.limits.storage_bytes = *budget.storage + warm_bytes;
        let fresh = SourceContext::new(source.timed, source.caps, source.scale);
        assert!(matches!(
            node.frame.key(&fresh, node, budget),
            Err(Error::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        budget.limits.storage_bytes = original_bound;
        let identities = source
            .identities(budget, |_, budget| budget.work(1))
            .unwrap();
        let pointer = identities.as_ptr();
        let prefix = *budget.storage;
        budget.limits.storage_bytes = prefix;
        assert_eq!(
            source
                .identities(budget, |_, budget| budget.work(1))
                .unwrap()
                .as_ptr(),
            pointer
        );
        assert_eq!(
            *budget.storage, prefix,
            "a warm metadata borrow has no new allocation"
        );
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_clock_cache_retains_spent_storage_work_and_precancel() {
    use filament_exact::CancelCause;
    for case in 0..4 {
        let cancel = crate::Cancel::new();
        original_node_copy_source(&cancel, |_, source, budget| {
            budget.retain(17).unwrap();
            let prefix = *budget.storage;
            assert!(prefix > 17);
            if case == 0 {
                budget.limits.storage_bytes = prefix;
            }
            if case == 3 {
                let descriptors = std::alloc::Layout::array::<Vec<u8>>(source.caps.len())
                    .unwrap()
                    .size();
                budget.limits.storage_bytes = prefix + u64::try_from(descriptors).unwrap();
            }
            if case == 1 {
                while budget.meter.visit().is_ok() {}
            }
            if case == 2 {
                cancel.cancel(CancelCause::Deadline);
            }
            let bound = budget.limits.storage_bytes;
            let error = source
                .identities(budget, |_, budget| budget.work(1))
                .unwrap_err();
            match (case, error) {
                (
                    0 | 3,
                    Error::Limit {
                        limit: crate::ProbabilityDocumentLimit::StorageBytes,
                        bound: actual_bound,
                        ..
                    },
                ) => assert_eq!(actual_bound, bound),
                (1, Error::Stopped(record)) => {
                    assert_eq!(
                        record.setting,
                        Some(crate::probability_certificate::MAX_STATE_EDGE_VISITS)
                    )
                }
                (2, Error::Cancelled(CancelCause::Deadline)) => (),
                (_, error) => panic!("the original metadata refusal survives: {error:?}"),
            }
            assert!(source.clock_identities.get().is_none());
            if case == 3 {
                assert_eq!(
                    *budget.storage, bound,
                    "the outer descriptors were paid; identity encoding then refused"
                );
                assert!(*budget.storage > prefix);
            } else {
                assert_eq!(
                    *budget.storage, prefix,
                    "denial precedes the cache allocation"
                );
            }
        });
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_clock_cache_stops_a_slot_visit_before_the_next_identity() {
    let world = crate::timed_world::world(
        &crate::timed_world::document(&["x", "y"], &[("pulse", &[])]),
        crate::timed_hand_models::PROFILES,
        &format!(
            "{}\n\
                pre Pulse using v on M::Call::pulse {{ false }}\n\
                probabilistic Q using inf on M under every scheduler on origin {{\
                long_run_fraction holds(true) weighted by delay <= rational(1,2) }}\n",
            crate::timed_world::DENSE
        ),
    );
    let base = world.system();
    let cancel = crate::Cancel::new();
    let early = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let own_bounds = ProbabilityBounds::new(&early, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let system = base.scoped_probability_worker(meter.exec()).unwrap();
    let original = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Q")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, original.subject()).unwrap();
    let limits = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
    assert_eq!(grid.caps.len(), 2, "two actual timed places");
    {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        timed
            .clock_place_identity_bytes_with_budget(
                0,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap();
    }
    let before = *budget.storage;
    {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            budget.limits.storage_bytes,
            budget.cancel,
        );
        timed
            .clock_place_identity_bytes_with_budget(
                0,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &mut admission,
                &cancel,
            )
            .unwrap();
    }
    let first_identity = *budget.storage - before;
    assert!(first_identity > 0);
    let descriptors = std::alloc::Layout::array::<Vec<u8>>(grid.caps.len())
        .unwrap()
        .size();
    let prefix = *budget.storage;
    budget.limits.storage_bytes = prefix + first_identity + u64::try_from(descriptors).unwrap();
    let source = SourceContext::new(&timed, &grid.caps, grid.scale);
    let mut visited = Vec::new();
    let error = source
        .identities(&mut budget, |slot, _| {
            visited.push(slot);
            Err(Error::MalformedMember("clock-cache-slot-visit"))
        })
        .unwrap_err();
    assert!(
        matches!(error, Error::MalformedMember("clock-cache-slot-visit")),
        "the earlier visit wins before a second native identity request can exhaust storage"
    );
    assert_eq!(visited, vec![0]);
    assert!(source.clock_identities.get().is_none());
    assert!(*budget.storage > prefix && *budget.storage <= budget.limits.storage_bytes);
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_clock_cache_keeps_late_cancel_uninstalled_without_refund() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock, Weak};
    let armed = Arc::new(AtomicBool::new(false));
    let polls = Arc::new(AtomicUsize::new(0));
    let stop_at = Arc::new(AtomicUsize::new(usize::MAX));
    let token = Arc::new(OnceLock::<Weak<crate::Cancel>>::new());
    let cancel = Arc::new(crate::Cancel::observing({
        let armed = armed.clone();
        let polls = polls.clone();
        let stop_at = stop_at.clone();
        let token = token.clone();
        move || {
            if armed.load(Ordering::SeqCst)
                && polls.fetch_add(1, Ordering::SeqCst) == stop_at.load(Ordering::SeqCst)
            {
                token
                    .get()
                    .unwrap()
                    .upgrade()
                    .unwrap()
                    .cancel(filament_exact::CancelCause::Deadline);
            }
        }
    }));
    token.set(Arc::downgrade(&cancel)).unwrap();
    original_node_copy_source(&cancel, |_, source, budget| {
        let prefix = *budget.storage;
        armed.store(true, Ordering::SeqCst);
        source
            .identities(budget, |_, budget| budget.work(1))
            .unwrap();
        armed.store(false, Ordering::SeqCst);
        let total_polls = polls.swap(0, Ordering::SeqCst);
        assert!(total_polls > 2 && *budget.storage > prefix);
        let fresh = SourceContext::new(source.timed, source.caps, source.scale);
        let prefix = *budget.storage;
        stop_at.store(total_polls - 1, Ordering::SeqCst);
        armed.store(true, Ordering::SeqCst);
        assert!(matches!(
            fresh.identities(budget, |_, budget| budget.work(1)),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        armed.store(false, Ordering::SeqCst);
        assert!(fresh.clock_identities.get().is_none());
        assert!(
            *budget.storage > prefix,
            "earlier admitted requests stay consumed"
        );
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_clock_cache_does_not_precede_a_refused_model_key() {
    let cancel = crate::Cancel::new();
    original_node_copy_source(&cancel, |graph, source, budget| {
        let node = graph.nodes.values().next().unwrap();
        let mut frame = node.frame.fork(source.timed, budget).unwrap();
        let mut state = frame.state.state().clone();
        let objects = state.populations.values_mut().next().unwrap();
        let object = std::sync::Arc::make_mut(objects)
            .values_mut()
            .next()
            .unwrap();
        let field = std::sync::Arc::make_mut(object)
            .fields
            .values_mut()
            .next()
            .unwrap();
        *field = filament_exact::Value::UnavailableSequenceOccurrence;
        frame.state = source.timed.system().pre_state(
            state,
            fsl_semantics::model::observation::SelectedAnchor {
                kind: fsl_semantics::model::observation::AnchorKind::Initialization,
                name: "unencodable-key-copy-control".to_owned(),
            },
        );
        let expected = discrete_key(source.timed, &frame.state, budget).unwrap_err();
        assert!(matches!(
            expected,
            Error::KeyEncoding(_) | Error::Unsupported
        ));
        let error = frame.key(source, node, budget).unwrap_err();
        assert_eq!(
            std::mem::discriminant(&error),
            std::mem::discriminant(&expected)
        );
        assert!(
            source.clock_identities.get().is_none(),
            "the original model-key failure occurs before metadata construction"
        );
    });
}

fn assert_forked_posts(
    source: &[GuardedStep],
    copied: &[GuardedStep],
    timed: &TimedSystem<'_, '_>,
    budget: &mut Budget<'_, '_>,
) {
    assert_eq!(copied.len(), source.len());
    for (source, copied) in source.iter().zip(copied) {
        assert_eq!(copied.transition(), source.transition());
        assert_eq!(copied.receiver(), source.receiver());
        assert_eq!(copied.operation(), source.operation());
        assert_eq!(copied.parts(), source.parts());
        assert_eq!(copied.resets(), source.resets());
        assert_eq!(copied.carries(), source.carries());
        assert_eq!(copied.guards(), source.guards());
        assert_eq!(copied.task_releases(), source.task_releases());
        assert_eq!(copied.post().anchor(), source.post().anchor());
        assert_eq!(copied.post().reached_by(), source.post().reached_by());
        assert_eq!(
            discrete_key(timed, copied.post(), budget).unwrap(),
            discrete_key(timed, source.post(), budget).unwrap()
        );
    }
}

fn assert_forked_node(
    source: &SourceNode,
    copied: &SourceNode,
    context: &SourceContext<'_, '_, '_>,
    budget: &mut Budget<'_, '_>,
) {
    assert_eq!(copied.control, source.control);
    assert_eq!(copied.binding, source.binding);
    assert_eq!(copied.activation, source.activation);
    assert_eq!(copied.pending, source.pending);
    assert_eq!(copied.tail, source.tail);
    assert_eq!(copied.frame.live_slots, source.frame.live_slots);
    assert_eq!(copied.frame.region, source.frame.region);
    assert_eq!(copied.frame.corner, source.frame.corner);
    assert_eq!(copied.frame.commit, source.frame.commit);
    assert_eq!(copied.frame.state.anchor(), source.frame.state.anchor());
    assert_eq!(
        copied.frame.state.reached_by(),
        source.frame.state.reached_by()
    );
    assert_eq!(
        copied.frame.key(context, copied, budget).unwrap(),
        source.frame.key(context, source, budget).unwrap()
    );
    assert_eq!(copied.actions.len(), source.actions.len());
    for (source, copied) in source.actions.iter().zip(&copied.actions) {
        assert_eq!(copied.choice, source.choice);
        assert_eq!(copied.successors, source.successors);
        assert_eq!(copied.elapsed, source.elapsed);
        assert_eq!(copied.taken, source.taken);
        assert_eq!(copied.observed, source.observed);
    }
    match (&source.payload, &copied.payload) {
        (Payload::None, Payload::None) => {}
        (Payload::Fire(source), Payload::Fire(copied)) => {
            assert_eq!(copied.len(), source.len());
            for (source, copied) in source.iter().zip(copied) {
                assert_eq!(copied.schedule, source.schedule);
                assert_eq!(copied.identity, source.identity);
                assert_eq!(copied.draws.len(), source.draws.len());
                for (source, copied) in source.draws.iter().zip(&copied.draws) {
                    assert_eq!(copied.probability, source.probability);
                    assert_eq!(copied.pending, source.pending);
                    assert_forked_posts(&source.posts, &copied.posts, context.timed, budget);
                }
            }
        }
        (
            Payload::Operation {
                continuation: source,
                posts: source_posts,
            },
            Payload::Operation {
                continuation: copied,
                posts: copied_posts,
            },
        ) => {
            assert_eq!(copied, source);
            assert_forked_posts(source_posts, copied_posts, context.timed, budget);
        }
        _ => panic!("copy changed the original expansion payload variant"),
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_control_fork_retains_all_stages_and_the_original_key() {
    let cancel = crate::Cancel::new();
    original_node_copy_source(&cancel, |graph, context, budget| {
        let mut seen = [false; 7];
        for node in graph.nodes.values() {
            let stage = match &node.control {
                GeneralLongRunControl::Ready { .. } => 0,
                GeneralLongRunControl::Free { .. } => 1,
                GeneralLongRunControl::Given { .. } => 2,
                GeneralLongRunControl::Fire { .. } => 3,
                GeneralLongRunControl::Wait { .. } => 4,
                GeneralLongRunControl::Tied { .. } => 5,
                GeneralLongRunControl::Operation { .. } => 6,
            };
            if seen[stage] {
                continue;
            }
            let copied = node.fork_controls(context.timed, budget).unwrap();
            assert_eq!(copied.control, node.control);
            assert_eq!(copied.binding, node.binding);
            assert_eq!(copied.activation, node.activation);
            assert_eq!(copied.pending, node.pending);
            assert_eq!(copied.tail, node.tail);
            assert!(matches!(copied.payload, Payload::None));
            assert!(copied.actions.is_empty());
            assert_eq!(copied.frame.state.anchor(), node.frame.state.anchor());
            assert_eq!(
                copied.frame.state.reached_by(),
                node.frame.state.reached_by()
            );
            assert_eq!(
                copied.frame.key(context, &copied, budget).unwrap(),
                node.frame.key(context, node, budget).unwrap(),
            );
            seen[stage] = true;
        }
        assert!(seen.into_iter().all(|present| present));
        assert!(graph.nodes.values().any(|node| matches!(
            &node.payload, Payload::Operation { posts, .. } if !posts.is_empty()
        ) && node.binding.is_some()
            && node.activation.is_some()
            && node.pending.is_some()));
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_control_fork_funds_fields_after_the_original_frame_and_first_deadline() {
    use filament_exact::CancelCause;
    let cancel = crate::Cancel::new();
    original_node_copy_source(&cancel, |graph, context, budget| {
        let node = graph
            .nodes
            .values()
            .find(|node| {
                matches!(
                    &node.payload, Payload::Operation { posts, .. } if !posts.is_empty()
                ) && node.binding.is_some()
                    && node.activation.is_some()
                    && node.pending.is_some()
            })
            .unwrap();
        let prefix = *budget.storage;
        let frame = node.frame.fork(context.timed, budget).unwrap();
        let frame_bytes = *budget.storage - prefix;
        assert!(frame_bytes > 0);
        drop(frame);
        let spent = *budget.storage;
        let bound = spent + frame_bytes;
        budget.limits.storage_bytes = bound;
        assert!(
            matches!(node.fork_controls(context.timed, budget), Err(Error::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes, bound: actual_bound, actual,
            }) if actual_bound == bound && actual > bound)
        );
        assert_eq!(
            *budget.storage, bound,
            "the original frame fits before control retention stops"
        );
        assert!(!node.pending.as_ref().unwrap().is_empty());
        assert!(matches!(&node.payload, Payload::Operation { posts, .. } if !posts.is_empty()));
        budget.cancel.cancel(CancelCause::Deadline);
        budget.cancel.cancel(CancelCause::Requested);
        assert!(matches!(
            node.fork_controls(context.timed, budget),
            Err(Error::Cancelled(CancelCause::Deadline))
        ));
        assert_eq!(*budget.storage, bound);
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_node_fork_preserves_controls_payloads_and_complete_history() {
    let cancel = crate::Cancel::new();
    original_node_copy_source(&cancel, |graph, context, budget| {
        let mut seen = [false; 7];
        for node in graph.nodes.values() {
            let stage = match &node.control {
                GeneralLongRunControl::Ready { .. } => 0,
                GeneralLongRunControl::Free { .. } => 1,
                GeneralLongRunControl::Given { .. } => 2,
                GeneralLongRunControl::Fire { .. } => 3,
                GeneralLongRunControl::Wait { .. } => 4,
                GeneralLongRunControl::Tied { .. } => 5,
                GeneralLongRunControl::Operation { .. } => 6,
            };
            if !seen[stage] {
                let copied = node.fork(context.timed, budget).unwrap();
                assert_forked_node(node, &copied, context, budget);
                seen[stage] = true;
            }
        }
        assert!(
            seen.into_iter().all(|present| present),
            "all seven real control shapes are reached"
        );
        let fire = graph.nodes.values().find(|node| matches!(&node.payload,
                Payload::Fire(choices) if !choices.is_empty() && choices.iter().any(|choice|
                    !choice.identity.arguments.is_empty() && choice.draws.iter().any(|draw| !draw.posts.is_empty())))).unwrap();
        assert_forked_node(
            fire,
            &fire.fork(context.timed, budget).unwrap(),
            context,
            budget,
        );
        let operation = graph
            .nodes
            .values()
            .find(|node| {
                matches!(&node.payload,
                Payload::Operation { continuation: Some((_, remaining)), posts }
                    if !remaining.is_empty() && !posts.is_empty())
            })
            .unwrap();
        assert!(
            operation.binding.is_some()
                && operation.activation.is_some()
                && operation.pending.is_some()
        );
        assert_forked_node(
            operation,
            &operation.fork(context.timed, budget).unwrap(),
            context,
            budget,
        );
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_node_fork_keeps_original_spent_prefix_denial_and_late_cancel() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock, Weak};
    let armed = Arc::new(AtomicBool::new(false));
    let polls = Arc::new(AtomicUsize::new(0));
    let stop_at = Arc::new(AtomicUsize::new(usize::MAX));
    let token = Arc::new(OnceLock::<Weak<crate::Cancel>>::new());
    let cancel = Arc::new(crate::Cancel::observing({
        let armed = armed.clone();
        let polls = polls.clone();
        let stop_at = stop_at.clone();
        let token = token.clone();
        move || {
            if armed.load(Ordering::SeqCst)
                && polls.fetch_add(1, Ordering::SeqCst) == stop_at.load(Ordering::SeqCst)
            {
                token
                    .get()
                    .unwrap()
                    .upgrade()
                    .unwrap()
                    .cancel(filament_exact::CancelCause::Deadline);
            }
        }
    }));
    token.set(Arc::downgrade(&cancel)).unwrap();
    original_node_copy_source(&cancel, |graph, context, budget| {
        let node = graph
            .nodes
            .values()
            .find(|node| {
                matches!(&node.payload,
                Payload::Operation { continuation: Some((_, remaining)), posts }
                    if !remaining.is_empty() && !posts.is_empty())
            })
            .unwrap();
        budget.work(7).unwrap();
        let original_ceiling = budget.limits.storage_bytes;
        let prefix = *budget.storage;
        assert!(prefix > 0);
        armed.store(true, Ordering::SeqCst);
        let copied = node.fork(context.timed, budget).unwrap();
        armed.store(false, Ordering::SeqCst);
        let copy_polls = polls.load(Ordering::SeqCst);
        let copy_bytes = *budget.storage - prefix;
        assert!(copy_polls > 1 && copy_bytes > 0);
        assert_forked_node(node, &copied, context, budget);
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent + copy_bytes - 1;
        assert!(matches!(node.fork(context.timed, budget),
                Err(Error::Limit { limit: crate::ProbabilityDocumentLimit::StorageBytes, bound, actual })
                    if bound == spent + copy_bytes - 1 && actual == spent + copy_bytes));
        assert!(*budget.storage >= spent && *budget.storage < spent + copy_bytes);
        let exact_ceiling = *budget.storage + copy_bytes;
        assert!(exact_ceiling <= original_ceiling);
        budget.limits.storage_bytes = exact_ceiling;
        node.fork(context.timed, budget).unwrap();
        assert_eq!(*budget.storage, exact_ceiling);
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        assert!(matches!(
            node.fork(context.timed, budget),
            Err(Error::Limit {
                limit: crate::ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        assert_eq!(
            *budget.storage, spent,
            "first denial precedes every owned copy allocation"
        );
        budget.limits.storage_bytes = original_ceiling;
        polls.store(0, Ordering::SeqCst);
        stop_at.store(copy_polls / 2, Ordering::SeqCst);
        armed.store(true, Ordering::SeqCst);
        assert!(matches!(
            node.fork(context.timed, budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert!(
            *budget.storage > spent,
            "late cancellation keeps already-paid fields"
        );
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            node.fork(context.timed, budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(
            *budget.storage, spent,
            "the first cancellation precedes further copies and the ceiling"
        );
        assert_eq!(node.control, copied.control);
        assert_eq!(node.pending, copied.pending);
    });
}

fn original_action_copy_source(
    cancel: &crate::Cancel,
    check: impl FnOnce(&TimedSystem<'_, '_>, SourceAction, &mut Budget<'_, '_>),
) {
    let world =
        crate::timed_world::general_waiting_lock_world(">= rational(3,4)", "<= rational(3,4)");
    let system = world.system();
    let original = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Lower")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, original.subject()).unwrap();
    let limits = crate::ProbabilityDocumentLimits::for_exact(&crate::ExactProbLimits::default());
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel,
        meter,
        storage: &mut storage,
    };
    let grid = grid::reconstruct(&timed, original, &mut budget).unwrap();
    let graph = enumerate_every(&timed, original, grid.scale, &grid.caps, &mut budget).unwrap();
    let action = graph
        .nodes
        .into_values()
        .flat_map(|node| node.actions)
        .find(|action| action.observed && action.taken.is_some())
        .unwrap();
    assert!(matches!(action.choice, ProductAction::PostState(_)));
    check(&timed, action, &mut budget);
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_action_fork_preserves_owned_fields_and_original_spent_prefix() {
    let cancel = crate::Cancel::new();
    original_action_copy_source(&cancel, |timed, action, budget| {
        let schedule = action.taken.as_ref().unwrap();
        let key = &action.successors[0].0;
        let choices = [
            ProductAction::Identity(schedule.clone()),
            ProductAction::PostState(key.clone()),
            ProductAction::Reset,
            ProductAction::TerminalStutter,
            ProductAction::UnitDelay,
            ProductAction::EnterIdleDelay,
            ProductAction::EnterIdleTail,
            ProductAction::IdleDelay,
            ProductAction::IdleObserve,
            ProductAction::WorkloadResolve {
                schedule: schedule.clone(),
                delay: 7,
            },
            ProductAction::FreeDelays(vec![crate::FreeDelayActionRow {
                given: vec![(schedule.clone(), 3)],
                free: vec![(schedule.clone(), crate::FreeDelay::Tick(5))],
            }]),
            ProductAction::FreeDelays(vec![crate::FreeDelayActionRow {
                given: vec![(schedule.clone(), 3)],
                free: vec![(
                    schedule.clone(),
                    crate::FreeDelay::Class(crate::ClassDelta { steps: 2, rank: 1 }),
                )],
            }]),
        ];
        for choice in choices {
            let source = SourceAction {
                choice,
                successors: action.successors.clone(),
                elapsed: action.elapsed.clone(),
                taken: action.taken.clone(),
                observed: action.observed,
            };
            let copied = source.fork(timed, budget).unwrap();
            assert_eq!(copied.choice, source.choice);
            assert_eq!(copied.successors, source.successors);
            assert_eq!(copied.elapsed, source.elapsed);
            assert_eq!(copied.taken, source.taken);
            assert_eq!(copied.observed, source.observed);
        }
        budget.work(7).unwrap();
        let prefix = *budget.storage;
        assert!(prefix > 0);
        let original_ceiling = budget.limits.storage_bytes;
        let copied = action.fork(timed, budget).unwrap();
        let copy_bytes = *budget.storage - prefix;
        assert!(copy_bytes > 0);
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent + copy_bytes - 1;
        assert!(
            matches!(action.fork(timed, budget),
                Err(Error::Limit { limit: crate::ProbabilityDocumentLimit::StorageBytes, bound, actual })
                    if bound == spent + copy_bytes - 1 && actual == spent + copy_bytes),
            "the final native request uses the already consumed original prefix"
        );
        assert!(*budget.storage >= spent && *budget.storage < spent + copy_bytes);
        assert_eq!(action.successors, copied.successors);
        assert_eq!(action.taken, copied.taken);
        let exact_ceiling = *budget.storage + copy_bytes;
        assert!(exact_ceiling <= original_ceiling);
        budget.limits.storage_bytes = exact_ceiling;
        action.fork(timed, budget).unwrap();
        assert_eq!(*budget.storage, exact_ceiling);
        let spent = *budget.storage;
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            action.fork(timed, budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Requested))
        ));
        assert_eq!(
            *budget.storage, spent,
            "pre-cancel precedes the storage ceiling"
        );
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn general_source_action_fork_keeps_first_denial_and_late_cancel() {
    use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};
    let armed = Arc::new(AtomicBool::new(false));
    let polls = Arc::new(AtomicUsize::new(0));
    let token = Arc::new(OnceLock::<std::sync::Weak<crate::Cancel>>::new());
    let cancel = Arc::new(crate::Cancel::observing({
        let armed = armed.clone();
        let polls = polls.clone();
        let token = token.clone();
        move || {
            if armed.load(Ordering::SeqCst) && polls.fetch_add(1, Ordering::SeqCst) == 11 {
                token
                    .get()
                    .unwrap()
                    .upgrade()
                    .unwrap()
                    .cancel(filament_exact::CancelCause::Deadline);
            }
        }
    }));
    token.set(Arc::downgrade(&cancel)).unwrap();
    original_action_copy_source(&cancel, |timed, action, budget| {
        let original_ceiling = budget.limits.storage_bytes;
        let spent = *budget.storage;
        budget.limits.storage_bytes = spent;
        armed.store(true, Ordering::SeqCst);
        assert!(
            matches!(
                action.fork(timed, budget),
                Err(Error::Limit {
                    limit: crate::ProbabilityDocumentLimit::StorageBytes,
                    ..
                })
            ),
            "the first byte request fails before the later Schedule parser"
        );
        assert_eq!(*budget.storage, spent);
        assert!(polls.load(Ordering::SeqCst) < 12);
        assert_eq!(
            cancel.cause(),
            None,
            "denial stops before the later callback"
        );
        armed.store(false, Ordering::SeqCst);
        polls.store(0, Ordering::SeqCst);
        budget.limits.storage_bytes = original_ceiling;
        armed.store(true, Ordering::SeqCst);
        assert!(matches!(
            action.fork(timed, budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert!(
            *budget.storage > spent,
            "late cancellation retains prior paid stages"
        );
        let after_cancel = *budget.storage;
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(
            action.fork(timed, budget),
            Err(Error::Cancelled(filament_exact::CancelCause::Deadline))
        ));
        assert_eq!(
            *budget.storage, after_cancel,
            "the first cause prevents every subsequent field copy"
        );
    });
}

#[trace("FR-204-AC-45", "FR-921-AC-33")]
#[test]
fn general_frame_fork_retains_original_spent_prefix_and_denial_cause() {
    super::super::source_lock::tests::original_source(
        false,
        false,
        |timed, _original, limits, cancel, meter, storage| {
            let mut budget = Budget {
                limits,
                cancel,
                meter,
                storage,
            };
            let initial = budget
                .initial_states(timed)
                .unwrap()
                .into_iter()
                .next()
                .unwrap();
            let frame = Frame::initial(timed, &initial, &[2], &mut budget)
                .unwrap()
                .begin_plan(timed, &[2], 1, &mut budget)
                .unwrap();
            budget.work(7).unwrap();
            let prefix = *budget.storage;
            assert!(prefix > 0);
            let copied = frame.fork(timed, &mut budget).unwrap();
            let copy_bytes = *budget.storage - prefix;
            assert_eq!(copied.live_slots, frame.live_slots);
            assert_eq!(copied.region, frame.region);
            assert_eq!(copied.corner, frame.corner);
            assert_eq!(copied.commit, frame.commit);
            let copied_key = {
                let mut admission = ProbabilityKeyAdmission::new(
                    budget.meter,
                    budget.storage,
                    budget.limits.storage_bytes,
                    cancel,
                );
                timed
                    .system()
                    .state_key_bytes_with_budget(
                        &copied.state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &mut admission,
                        cancel,
                    )
                    .map_err(|error| admission.refusal(error))
                    .unwrap()
            };
            let original_key = {
                let mut admission = ProbabilityKeyAdmission::new(
                    budget.meter,
                    budget.storage,
                    budget.limits.storage_bytes,
                    cancel,
                );
                timed
                    .system()
                    .state_key_bytes_with_budget(
                        &frame.state,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &mut admission,
                        cancel,
                    )
                    .map_err(|error| admission.refusal(error))
                    .unwrap()
            };
            assert_eq!(copied_key, original_key);
            let spent = *budget.storage;
            let final_corner_bytes =
                u64::try_from(frame.corner.len() * std::mem::size_of::<u64>()).unwrap();
            assert!(copy_bytes >= final_corner_bytes && final_corner_bytes > 0);
            budget.limits.storage_bytes = spent + copy_bytes - 1;
            let error = frame.fork(timed, &mut budget).err().unwrap();
            assert!(
                matches!(error,
                    Error::Limit { limit: crate::probability_certificate::document::ProbabilityDocumentLimit::StorageBytes, bound, actual }
                        if bound == spent + copy_bytes - 1 && actual == spent + copy_bytes),
                "the repeated copy uses the original consumed prefix and exact native denial"
            );
            assert_eq!(
                *budget.storage,
                spent + copy_bytes - final_corner_bytes,
                "the final corner allocation is denied before growth, retaining prior paid stages"
            );
            // Continue from the consumed denied prefix; never rewind the
            // original storage or scalar meter to arrange an exact fit.
            let exact_ceiling = *budget.storage + copy_bytes;
            assert!(exact_ceiling <= limits.storage_bytes);
            budget.limits.storage_bytes = exact_ceiling;
            frame.fork(timed, &mut budget).unwrap();
            assert_eq!(*budget.storage, exact_ceiling);
            let denied_prefix = *budget.storage;
            cancel.cancel(filament_exact::CancelCause::Deadline);
            let error = frame.fork(timed, &mut budget).err().unwrap();
            assert!(matches!(
                error,
                Error::Cancelled(filament_exact::CancelCause::Deadline)
            ));
            assert_eq!(
                *budget.storage, denied_prefix,
                "an earlier original cancellation is not replaced by the storage ceiling"
            );
        },
    );
}

#[trace(
    "FR-921-AC-33",
    "FR-196-AC-30",
    "FR-924-AC-10",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18",
    "FSpec-FR-725-AC-19"
)]
#[test]
fn general_every_free_source_graph_rereads_clock_p_on_noop_and_qualified_idle_observations() {
    let document = crate::timed_world::document(&["x"], &[("read", &[])]);
    let body = format!(
        "{}\
            pre ReadReady using v on M::Call::read {{ self.x > 0 ms }}\n\
            post ReadSame using v on M::Call::read {{ true }}\n\
            probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
    let system = world.system();
    let claim = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Upper")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    assert_eq!(timed.places().len(), 1);
    let cancel = filament_exact::Cancel::new();
    let mut limits = crate::probability_certificate::document::tests::limits();
    limits.states = 2048;
    limits.edges = 16384;
    limits.storage_bytes = 256_000_000;
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let graph = enumerate_every_free(&timed, claim, 1, &[2], &mut budget).unwrap();
    assert_eq!(graph.roots.len(), 1);
    let indexed = graph
        .ready_plans
        .values()
        .flatten()
        .collect::<BTreeSet<_>>();
    assert!(
        indexed.iter().copied().eq(graph.law_cells.keys()),
        "the immutable Ready inventory retains every authenticated Fire law exactly once"
    );
    for (ready, fires) in &graph.ready_plans {
        for fire in fires {
            let GeneralLongRunControl::Fire {
                ready: original,
                given,
                tie,
                ..
            } = &graph.nodes[fire].control
            else {
                panic!("authenticated Fire")
            };
            assert_eq!(original, ready);
            assert!(given.is_empty() && !tie.is_empty());
        }
    }
    let mut noop_changes = 0;
    let mut idle_changes = 0;
    let mut held_wait = false;
    let mut idle_starts = 0;
    let mut idle_waits = 0;
    for (key, node) in &graph.nodes {
        if matches!(node.control, GeneralLongRunControl::Operation { .. }) {
            assert!(node.pending.is_some());
        }
        if matches!(node.control, GeneralLongRunControl::Free { .. })
            && node.tail == DigitalTail::Running
        {
            assert!(node.actions.iter().any(|action| action.choice == ProductAction::EnterIdleTail),
                    "quiescent free waits retain their lawful idle continuation without inventing a position");
        }
        for action in &node.actions {
            if matches!(
                action.choice,
                ProductAction::UnitDelay | ProductAction::IdleDelay
            ) {
                assert!(action.elapsed > Rational::from_integer(Integer::from(0_u64)));
                assert_eq!(
                    action.choice == ProductAction::UnitDelay,
                    node.tail == DigitalTail::Running
                );
            }
            if matches!(node.control, GeneralLongRunControl::Ready { .. })
                && node.tail == DigitalTail::IdleReady
            {
                assert!(matches!(action.choice, ProductAction::PostState(_)));
                assert!(action.elapsed.is_zero());
            }
            for (target, probability) in &action.successors {
                assert!(probability > &Rational::from_integer(Integer::from(0_u64)));
                let after = graph.nodes.get(target).unwrap();
                if matches!(node.control, GeneralLongRunControl::Ready { .. })
                    && node.tail == DigitalTail::IdleReady
                {
                    assert!(matches!(after.control, GeneralLongRunControl::Free { .. }));
                    assert_eq!(
                        after.tail,
                        DigitalTail::IdleReady,
                        "starting an idle plan is not its first physical wait"
                    );
                    assert_eq!(after.frame.commit, Some(0));
                    assert_eq!(
                        after.frame.region.places().last(),
                        Some(&ClockPlace::Integer(0))
                    );
                    assert!(!action.observed && action.taken.is_none());
                    assert_eq!(node.control.held(), after.control.held());
                    idle_starts += 1;
                }
                if matches!(node.control, GeneralLongRunControl::Free { .. })
                    && node.tail != DigitalTail::Running
                    && matches!(
                        action.choice,
                        ProductAction::PostState(_) | ProductAction::IdleDelay
                    )
                {
                    assert!(
                        matches!(after.control, GeneralLongRunControl::Free { .. }),
                        "an idle plan never takes an authored operation"
                    );
                    assert_eq!(after.tail, DigitalTail::IdleDelayed);
                    assert!(!action.observed && action.taken.is_none());
                    assert_eq!(node.control.held(), after.control.held());
                    idle_waits += 1;
                }
                if node.control.held() && !after.control.held() {
                    if action.taken.is_some() {
                        assert!(action.observed);
                        noop_changes += 1;
                    }
                    if action.choice == ProductAction::IdleObserve {
                        assert!(action.observed);
                        idle_changes += 1;
                    }
                }
                if action.choice == ProductAction::UnitDelay {
                    assert!(!action.observed);
                    assert!(action.taken.is_none());
                    assert_eq!(node.control.held(), after.control.held());
                    held_wait |= node.control.held()
                        && target == key
                        && action.elapsed > Rational::from_integer(Integer::from(0_u64));
                }
            }
        }
    }
    assert!(
        noop_changes > 0,
        "an actual no-op after x>1 must reread the original clock predicate"
    );
    assert!(
        idle_starts > 0 && idle_waits > 0,
        "the original idle source executes both plan start and positive physical waiting"
    );
    assert!(
        idle_changes > 0,
        "qualified idle stutters must reread P after advancing x"
    );
    assert!(
        held_wait,
        "the graph retains virtual waits for separate observation/progress acceptance"
    );
    let continuation = continuation::classify(&graph, &mut budget).unwrap();
    assert!(
        !continuation.no_observing_stay.is_empty(),
        "virtual wait-only cores remain separate from physical progress"
    );
    let components = graph
        .accepting_components(&timed, claim, 1, &mut budget)
        .unwrap();
    assert!(!components.is_empty());
    assert!(
        graph
            .physical_lock_keys(&timed, 1, &mut budget)
            .unwrap()
            .is_empty(),
        "quiescent continuations are never invented physical locks"
    );
    for component in &components {
        assert!(
            component
                .keys
                .iter()
                .all(|key| !graph.nodes[key].control.held()),
            "the irreversible clock predicate has no accepting true wait-only stay"
        );
        let (target, stay) = component
            .keys
            .iter()
            .find_map(|key| {
                graph.nodes[key]
                    .actions
                    .iter()
                    .find(|action| {
                        action.elapsed > Rational::from_integer(Integer::from(0_u64))
                            && action.successors.iter().all(|(next, _)| next == key)
                    })
                    .map(|action| (key.clone(), action.choice.clone()))
            })
            .expect("the saturated false source has a positive virtual wait core");
        let mut distances = BTreeMap::from([(target.clone(), 0_usize)]);
        loop {
            let mut additions = Vec::new();
            for key in &component.keys {
                if distances.contains_key(key) {
                    continue;
                }
                let distance = graph.nodes[key]
                    .actions
                    .iter()
                    .filter(|action| {
                        action
                            .successors
                            .iter()
                            .all(|(next, _)| component.keys.contains(next))
                    })
                    .flat_map(|action| action.successors.iter())
                    .filter_map(|(next, _)| distances.get(next))
                    .min()
                    .map(|distance| distance + 1);
                if let Some(distance) = distance {
                    additions.push((key.clone(), distance));
                }
            }
            if additions.is_empty() {
                break;
            }
            distances.extend(additions);
        }
        assert_eq!(distances.len(), component.keys.len());
        let mut policy = Vec::new();
        let mut bias = Vec::new();
        for key in &component.keys {
            let choice = if key == &target {
                stay.clone()
            } else {
                graph.nodes[key]
                    .actions
                    .iter()
                    .find(|action| {
                        action
                            .successors
                            .iter()
                            .all(|(next, _)| component.keys.contains(next))
                            && action
                                .successors
                                .iter()
                                .any(|(next, _)| distances[next] < distances[key])
                    })
                    .unwrap()
                    .choice
                    .clone()
            };
            policy.push(crate::LongRunPolicyRow {
                state: key.clone(),
                choice: LongRunPolicyChoice::Deterministic(choice),
            });
            bias.push(crate::ExactProbabilityValue {
                state: key.clone(),
                value: Rational::from_integer(Integer::from(0_u64)),
            });
        }
        let mut offered = LongRunProbabilityComponent {
            zero_weight: None,
            value: Rational::from_integer(Integer::from(0_u64)),
            gain: Rational::from_integer(Integer::from(0_u64)),
            bias,
            policy: Some(policy),
        };
        assert_eq!(
            graph
                .check_core(component, &offered, false, &mut budget)
                .unwrap(),
            None
        );
        assert!(
            graph
                .controller_rate(
                    component,
                    &Rational::new(Integer::from(1_u64), Integer::from(2_u64)).unwrap(),
                    &mut budget
                )
                .unwrap()
                > Rational::from_integer(Integer::from(0_u64))
        );
        let delta = Rational::new(Integer::from(1_u64), Integer::from(2_u64)).unwrap();
        let finite =
            approximation::construct(&graph, component, &offered, false, &delta, &mut budget)
                .unwrap()
                .unwrap();
        assert!(finite.rate > Rational::from_integer(Integer::from(0_u64)));
        assert_eq!(finite.chain.len(), component.keys.len());
        assert_eq!(finite.policy.len(), component.keys.len());
        assert_eq!(finite.elapsed.len(), component.keys.len());
        let epsilon = Rational::new(Integer::from(1_u64), Integer::from(4_u64)).unwrap();
        let mut controller = realization::controller(
            &graph,
            component,
            &offered,
            false,
            realization::Accuracy {
                delta: &delta,
                epsilon: &epsilon,
            },
            1,
            &mut budget,
        )
        .unwrap()
        .unwrap();
        assert_eq!(controller.finite.policy, finite.policy);
        // A strict physical proposal below one retains the closure endpoint
        // at one, but specialization must restore its original strict law.
        let region = CheckerRegion::from_places(&[], &[]).unwrap();
        let (mut cell, _) = law_cell::LawCell::new(&region, &[], &[], 0, 1, &mut budget).unwrap();
        cell.minimum(&[0], &mut budget).unwrap();
        assert!(cell
            .commit_region(
                ClockPlace::Open {
                    integer: 0,
                    class: 1
                },
                1,
                &mut budget
            )
            .unwrap());
        let whole = |value| Rational::from_integer(Integer::from(value));
        let endpoint = [whole(0_u64), whole(1_u64), whole(2_u64), whole(2_u64)];
        for _ in 0..2 {
            let assignment = controller
                .assignment(&cell, &endpoint, &[whole(1_u64)], &mut budget)
                .unwrap()
                .unwrap();
            assert_eq!(
                assignment[1],
                whole(1_u64),
                "the known source anchor stays fixed"
            );
            assert!(
                assignment[2] > whole(1_u64) && assignment[2] < whole(2_u64),
                "a rounded endpoint must become a strictly positive proposal below one"
            );
            assert_eq!(
                assignment[2], assignment[3],
                "the original sole winner survives specialization"
            );
        }
        let invalid = [whole(0_u64), whole(1_u64), whole(3_u64), whole(3_u64)];
        assert!(
            controller
                .assignment(&cell, &invalid, &[whole(1_u64)], &mut budget)
                .unwrap()
                .is_none(),
            "an endpoint outside the source closure is refused"
        );
        offered.value = Rational::from_integer(Integer::from(1_u64));
        offered.gain = offered.value.clone();
        assert!(
            graph
                .check_core(component, &offered, true, &mut budget)
                .unwrap()
                .is_some(),
            "a positive elapsed false core cannot establish gain one"
        );
    }
}
#[trace(
    "FR-204-AC-44",
    "FR-196-AC-29",
    "FR-921-AC-33",
    "FR-924-AC-10",
    "FSpec-FR-725-AC-16"
)]
#[test]
fn general_lock_requires_an_empty_original_race_inventory() {
    use fsl_eval::simulation::model::TimedTerminalClass;

    for (guard, operation_free) in [("self.x > 3 ms", true), ("self.x = 1 ms", false)] {
        let document = crate::timed_world::document(&["x"], &[("tick", &["x"])]);
        let body = format!(
                "{}\
                pre TickReady using v on M::Call::tick {{ {guard} }}\n\
                post Ticked using v on M::Call::tick {{ self.x = 0 ms }}\n\
                time invariant Bounded when {{ true }} {{ self.x <= 2 ms }}\n\
                probabilistic Upper using inf on M over (c: M::Call) under every scheduler on origin \
                {{ long_run_fraction holds(true) weighted by delay <= rational(1, 2) }}\n",
                crate::timed_world::DENSE
            );
        let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
        let system = world.system();
        let claim = world
            .package
            .checked()
            .probabilistic_model()
            .claims()
            .iter()
            .find(|claim| claim.name() == "Upper")
            .unwrap();
        let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
        let cancel = filament_exact::Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.states = 16384;
        limits.edges = 65536;
        limits.storage_bytes = 512_000_000;
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut budget = Budget {
            limits,
            cancel: &cancel,
            meter,
            storage: &mut storage,
        };
        let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
        let mut graph =
            enumerate_stages(&timed, claim, grid.scale, &grid.caps, &mut budget).unwrap();
        let (dead_key, dead) = graph
            .nodes
            .iter()
            .find(|(_, node)| {
                node.actions.is_empty()
                    && node.tail == DigitalTail::Running
                    && matches!(node.control, GeneralLongRunControl::Free { .. })
            })
            .expect("the virtual free-wait graph reaches the bounded x=2 corner");
        let dead_key = dead_key.clone();
        let GeneralLongRunControl::Free { ready, .. } = &dead.control else {
            unreachable!()
        };
        let ready = ready.clone();
        assert!(
            dead.control.held(),
            "the true predicate cannot make the lock payoff one"
        );
        assert!(dead
            .frame
            .wait_successor(&timed, grid.scale, &mut budget)
            .unwrap()
            .is_none());
        assert!(
            physical_choices(&dead.frame, &timed, grid.scale, &mut budget)
                .unwrap()
                .is_empty()
        );
        assert!(!timed.is_quiescent(&dead.frame.state).unwrap());
        let current_point = dead
            .frame
            .physical(&timed, grid.scale, &mut budget)
            .unwrap();
        assert_eq!(
            timed.terminal_class(&current_point).unwrap(),
            TimedTerminalClass::TimeLock,
            "the later corner's physical deadness alone cannot authenticate original flow"
        );
        let original_point = graph.nodes[&ready]
            .frame
            .physical(&timed, grid.scale, &mut budget)
            .unwrap();
        let original_class = timed.terminal_class(&original_point).unwrap();
        if operation_free {
            assert!(graph.ready_plans[&ready].is_empty());
            assert_eq!(original_class, TimedTerminalClass::TimeLock);
            let locks = graph
                .physical_lock_keys(&timed, grid.scale, &mut budget)
                .unwrap();
            assert!(
                locks.contains(&dead_key),
                "the independently established operation-free flow retains lock payoff zero"
            );
            let count = graph.nodes.len();
            free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
            assert_eq!(
                graph.nodes.len(),
                count,
                "lawful operation-free prefixes are retained"
            );
            assert!(graph.nodes.contains_key(&dead_key));
            graph.ready_plans.remove(&ready);
            assert!(
                graph
                    .physical_lock_keys(&timed, grid.scale, &mut budget)
                    .is_err(),
                "a missing source inventory is not proof that it is empty"
            );
        } else {
            assert!(
                !graph.ready_plans[&ready].is_empty(),
                "the original race must fire at x=1"
            );
            assert_eq!(original_class, TimedTerminalClass::NotTerminal);
            assert!(
                graph
                    .physical_lock_keys(&timed, grid.scale, &mut budget)
                    .is_err(),
                "passing the mandatory proposal window does not create a payoff-zero source choice"
            );
            let actual = graph
                .nodes
                .iter()
                .filter(|(_, node)| !matches!(node.control, GeneralLongRunControl::Free { .. }))
                .map(|(key, _)| key.clone())
                .collect::<Vec<_>>();
            let fires = graph.ready_plans[&ready].clone();
            let first = fires
                .first()
                .expect("the complete original race has a Fire")
                .clone();
            let law = graph.law_cells.remove(&first).unwrap();
            assert!(free::qualify(&mut graph, &timed, grid.scale, &mut budget).is_err(),
                    "a canonical Fire without its independently reconstructed whole-law cell is not a lawful finish");
            graph.law_cells.insert(first, law);
            free::qualify(&mut graph, &timed, grid.scale, &mut budget).unwrap();
            assert!(
                !graph.nodes.contains_key(&dead_key),
                "an expired prefix cannot complete the original proposal law"
            );
            assert!(
                actual.iter().all(|key| graph.nodes.contains_key(key)),
                "actual and committed stages survive lawful-prefix qualification"
            );
            assert_eq!(
                graph.ready_plans[&ready], fires,
                "the complete original race inventory is unchanged"
            );
            assert!(
                graph
                    .physical_lock_keys(&timed, grid.scale, &mut budget)
                    .unwrap()
                    .is_empty(),
                "pruning invalid accounting prefixes creates no lock payoff"
            );
        }
    }
}

#[trace("FR-875-AC-9", "FR-875-AC-10", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
#[test]
fn general_source_activation_reads_original_instance_only_at_actual_positions() {
    let document =
        crate::timed_world::document(&["x"], &[("raise", &["late"]), ("lower", &["late"])]);
    let body = format!(
        "{}\
        pre RaiseReady using v on M::Call::raise {{ not self.late and self.x > 0 ms }}\n\
        post Raised using v on M::Call::raise {{ self.late = true }}\n\
        pre LowerReady using v on M::Call::lower {{ self.late and self.x > 0 ms }}\n\
        post Lowered using v on M::Call::lower {{ self.late = false }}\n\
        probabilistic Each using inf on M over (c: M::Call) under every scheduler \
        on each (q: M::Call) when (q.late) {{ \
        long_run_fraction holds(q.late and c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
    let system = world.system();
    let claim = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Each")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    let cancel = filament_exact::Cancel::new();
    let mut limits = crate::probability_certificate::document::tests::limits();
    limits.states = 16384;
    limits.edges = 65536;
    limits.storage_bytes = 512_000_000;
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let graph = enumerate_every_free(&timed, claim, 1, &[2], &mut budget).unwrap();
    let mut activated_true = false;
    let mut active_false = false;
    for (_, key, _) in &graph.roots {
        assert_eq!(
            graph.nodes[key].activation.as_ref().unwrap().1,
            ActivationPhase::Waiting
        );
        assert!(!graph.nodes[key].control.held());
    }
    for node in graph.nodes.values() {
        let (instance, phase) = node.activation.as_ref().unwrap();
        if *phase == ActivationPhase::Waiting {
            assert!(!node.control.held());
        }
        for action in &node.actions {
            for (target, _) in &action.successors {
                let after = &graph.nodes[target];
                let (after_instance, after_phase) = after.activation.as_ref().unwrap();
                assert_eq!(instance, after_instance);
                if *phase == ActivationPhase::Active {
                    assert_eq!(*after_phase, ActivationPhase::Active);
                }
                if !action.observed {
                    assert_eq!(phase, after_phase);
                    assert_eq!(node.control.held(), after.control.held());
                }
                if *phase == ActivationPhase::Waiting && *after_phase == ActivationPhase::Active {
                    assert!(action.observed);
                    assert!(
                        action.taken.is_some(),
                        "the data guard cannot activate on idle alone"
                    );
                    activated_true |= after.control.held();
                }
                active_false |= action.observed
                    && *phase == ActivationPhase::Active
                    && *after_phase == ActivationPhase::Active
                    && !after.control.held();
            }
        }
    }
    assert!(
        activated_true,
        "first activation samples clock-P with the original q binding"
    );
    assert!(
        active_false,
        "losing the guard later does not deactivate the instance"
    );
}

#[trace(
    "FR-196-AC-31",
    "FR-921-AC-32",
    "FR-921-AC-33",
    "FSpec-FR-725-AC-16",
    "FSpec-FR-725-AC-18"
)]
#[test]
fn general_given_source_publishes_whole_vectors_then_waits_and_keeps_original_due_ties() {
    let document = crate::timed_world::document(&["x"], &[("a", &[]), ("b", &[])]);
    let body = format!(
        "{}\
        pre AReady using v on M::Call::a {{ true }}\n\
        post ASame using v on M::Call::a {{ true }}\n\
        pre BReady using v on M::Call::b {{ true }}\n\
        post BSame using v on M::Call::b {{ true }}\n\
        delay M::Call::a ~ discrete {{ 1 ms: 1, 2 ms: 1 }};\n\
        delay M::Call::b ~ discrete {{ 1 ms: 1, 2 ms: 1 }};\n\
        probabilistic Given using inf on M over (c: M::Call) under every scheduler on origin {{ \
        long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
    let system = world.system();
    let claim = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Given")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    let cancel = filament_exact::Cancel::new();
    let mut limits = crate::probability_certificate::document::tests::limits();
    limits.states = 16384;
    limits.edges = 65536;
    limits.storage_bytes = 512_000_000;
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let reconstructed_grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
    assert_eq!(reconstructed_grid.scale, 1);
    assert_eq!(reconstructed_grid.caps, vec![2]);
    let graph = enumerate_every(&timed, claim, 1, &[2], &mut budget).unwrap();
    let root = &graph.nodes[&graph.roots[0].1];
    assert_eq!(root.actions.len(), 1);
    let automatic = &root.actions[0];
    assert!(!automatic.observed && automatic.taken.is_none());
    assert_eq!(automatic.successors.len(), 4);
    let mut vectors = BTreeSet::new();
    for (target, probability) in &automatic.successors {
        assert_eq!(
            probability,
            &Rational::new(Integer::from(1_u64), Integer::from(4_u64)).unwrap()
        );
        let GeneralLongRunControl::Given { ready, given, .. } = &graph.nodes[target].control else {
            panic!("public full Given vector");
        };
        assert_eq!(ready, &graph.roots[0].1);
        assert_eq!(given.len(), 2);
        assert!(given[0].0 < given[1].0);
        assert_eq!(
            automatic.choice,
            ProductAction::Identity(given[0].0.clone())
        );
        vectors.insert(given.iter().map(|(_, delay)| *delay).collect::<Vec<_>>());
    }
    assert_eq!(
        vectors,
        BTreeSet::from([vec![1, 1], vec![1, 2], vec![2, 1], vec![2, 2]])
    );
    let mut racers = given::conditioned_racers(&root.frame, &timed, 1, &[2], &mut budget).unwrap();
    let mut ordered = BTreeMap::new();
    given::public_vectors(&racers, &mut budget, |vector, probability, _| {
        ordered.insert(vector, probability);
        Ok(())
    })
    .unwrap();
    racers.reverse();
    let mut reordered = BTreeMap::new();
    given::public_vectors(&racers, &mut budget, |vector, probability, _| {
        reordered.insert(vector, probability);
        Ok(())
    })
    .unwrap();
    assert_eq!(
        ordered, reordered,
        "original racer traversal order cannot alter canonical G or its joint law"
    );
    let actual_given = &automatic.successors[0].0;
    let given_node = &graph.nodes[actual_given];
    let GeneralLongRunControl::Given { given, .. } = &given_node.control else {
        unreachable!()
    };
    for alias in [
        ProductAction::Identity(given[1].0.clone()),
        ProductAction::PostState(actual_given.clone()),
    ] {
        assert!(
            matches!(
                root.selected_action(&alias),
                Err(Error::MalformedMember("policy"))
            ),
            "another representative or a vector-selecting alias is not the original automatic row"
        );
    }
    let mut forged_control = given_node.control.clone();
    let GeneralLongRunControl::Given { given, .. } = &mut forged_control else {
        unreachable!()
    };
    given[0].1 = 3;
    let forged_law = given_node
        .frame
        .key(
            &SourceContext::new(&timed, &[2], 1),
            &SourceNode {
                control: forged_control,
                ..given_node.clone()
            },
            &mut budget,
        )
        .unwrap();
    {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            limits.storage_bytes,
            &cancel,
        );
        assert!(GeneralLongRunControl::from_key_with_budget(
            &forged_law,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            &cancel
        )
        .is_ok());
    }
    let mut offered = graph
        .nodes
        .keys()
        .filter(|key| *key != actual_given)
        .collect::<Vec<_>>();
    offered.push(&forged_law);
    offered.sort();
    assert!(
        matches!(
            graph.check_source_keys(offered.into_iter()),
            Err(Error::MalformedMember("values"))
        ),
        "a structurally valid unsampled Given3 cannot replace the independently reconstructed law"
    );
    let foreign_document = crate::timed_world::document(&["y"], &[("a", &[]), ("b", &[])]);
    let foreign_body = body.replace("c.x", "c.y");
    let foreign_world = crate::timed_world::world_with_source_identity(
        &foreign_document,
        crate::timed_hand_models::PROFILES,
        &foreign_body,
        "general-foreign-clock",
    );
    let foreign_system = foreign_world.system();
    let foreign_claim = foreign_world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Given")
        .unwrap();
    let foreign_timed = TimedSystem::for_subject(&foreign_system, foreign_claim.subject()).unwrap();
    let initial = foreign_timed
        .initial()
        .expect("the foreign timed initial states construct")
        .remove(0);
    let foreign_frame = Frame::initial(&foreign_timed, &initial, &[2], &mut budget).unwrap();
    let foreign_binding = activation::references(
        &foreign_system,
        foreign_claim.over().unwrap().1,
        &mut budget,
    )
    .unwrap()
    .remove(0);
    let (_, foreign_held) = activation::observation(
        &foreign_frame,
        &foreign_timed,
        foreign_claim,
        Some(&foreign_binding),
        None,
        1,
        &mut budget,
    )
    .unwrap();
    let foreign_key = foreign_frame
        .key(
            &SourceContext::new(&foreign_timed, &[2], 1),
            &SourceNode {
                frame: foreign_frame.clone(),
                binding: Some(foreign_binding.clone()),
                activation: None,
                control: GeneralLongRunControl::Ready { held: foreign_held },
                pending: None,
                tail: DigitalTail::Running,
                payload: Payload::None,
                actions: Vec::new(),
            },
            &mut budget,
        )
        .unwrap();
    {
        let mut admission = ProbabilityKeyAdmission::new(
            budget.meter,
            budget.storage,
            limits.storage_bytes,
            &cancel,
        );
        assert!(GeneralLongRunControl::from_key_with_budget(
            &foreign_key,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &mut admission,
            &cancel
        )
        .is_ok());
    }
    assert!(!graph.nodes.contains_key(&foreign_key));
    let mut offered = graph.nodes.keys().collect::<Vec<_>>();
    offered.push(&foreign_key);
    offered.sort();
    assert!(matches!(graph.check_source_keys(offered.into_iter()), Err(Error::MalformedMember("values"))),
            "a canonical native clock key from a foreign subject does not prove original source membership");
    let mut tied_posts = 0;
    for node in graph.nodes.values() {
        match &node.control {
            GeneralLongRunControl::Ready { .. } => {
                assert!(
                    node.actions
                        .iter()
                        .all(|action| action.choice != ProductAction::EnterIdleTail),
                    "eligible Given races forbid even an undrawn idle escape"
                );
            }
            GeneralLongRunControl::Wait { fire, .. } => {
                assert!(node.frame.commit.is_some());
                assert!(node.actions.iter().all(|action| !action.observed
                    && action.taken.is_none()
                    && !matches!(
                        action.choice,
                        ProductAction::Identity(_)
                            | ProductAction::EnterIdleTail
                            | ProductAction::IdleDelay
                            | ProductAction::IdleObserve
                    )));
                for action in &node.actions {
                    for (target, _) in &action.successors {
                        match &graph.nodes[target].control {
                            GeneralLongRunControl::Wait { fire: same, .. } => {
                                assert_eq!(same, fire)
                            }
                            GeneralLongRunControl::Fire { .. } => assert_eq!(target, fire),
                            _ => panic!("a committed wait retains its immutable original Fire"),
                        }
                    }
                }
            }
            GeneralLongRunControl::Tied {
                fire, remaining, ..
            } => {
                assert!(
                    node.frame.commit.is_some(),
                    "the original plan survives until every original due identity is processed"
                );
                assert_eq!(remaining.len(), 1);
                let GeneralLongRunControl::Fire { tie, .. } = &graph.nodes[fire].control else {
                    panic!("original Fire");
                };
                assert_eq!(tie.len(), 2);
                assert!(tie.binary_search(&remaining[0]).is_ok());
                tied_posts += 1;
            }
            GeneralLongRunControl::Operation { .. } => {
                assert!(
                    node.pending.is_some(),
                    "empty current draws remain actual drawn nodes"
                );
                assert!(node
                    .actions
                    .iter()
                    .all(|action| action.observed && action.taken.is_some()));
            }
            _ => {}
        }
    }
    assert!(
        tied_posts > 0,
        "ties retain a second original due operation after the first actual post"
    );
}
#[trace("FR-921-AC-31", "FR-922-AC-8", "FSpec-FR-725-AC-19")]
#[test]
fn general_grid_keeps_reset_and_given_denominators_out_of_constraint_caps() {
    let document = crate::timed_world::document(&["x"], &[("read", &["x"])]);
    let body = format!(
        "{}\
            unit us : Time = rational(1, 1000000) * s;\n\
            pre Ready using v on M::Call::read {{ self.x > 0 ms }}\n\
            post Reset using v on M::Call::read {{ self.x = 4500 us }}\n\
            delay M::Call::read ~ discrete {{ 750 us: 1 }};\n\
            probabilistic Grid using inf on M over (c: M::Call) under every scheduler on origin {{\
            long_run_fraction holds(c.x <= 1 ms) weighted by delay <= rational(1, 2) }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(&document, crate::timed_hand_models::PROFILES, &body);
    let system = world.system();
    let claim = world
        .package
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|claim| claim.name() == "Grid")
        .unwrap();
    let timed = TimedSystem::for_subject(&system, claim.subject()).unwrap();
    let cancel = filament_exact::Cancel::new();
    let mut limits = crate::probability_certificate::document::tests::limits();
    let own_bounds = ProbabilityBounds::new(&limits, &cancel);
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut budget = Budget {
        limits,
        cancel: &cancel,
        meter,
        storage: &mut storage,
    };
    let grid = grid::reconstruct(&timed, claim, &mut budget).unwrap();
    assert_eq!(
        grid.scale, 4,
        "9/2 reset and 3/4 Given support both remain on the original LCD"
    );
    assert_eq!(
        grid.caps,
        vec![5],
        "only the largest compared constant1 seeds x's cap at scale4"
    );
}
