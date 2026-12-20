// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reuse boundaries of a task product's real guarded source expansion.

use super::*;
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{GuardedSteps, TaskProductSystem};
use fsl_semantics::model::observation::{AnchorKind, SelectedAnchor};
use ix_trace_rs::trace;

const TASK: &str =
    "taskset One { task a periodic 4 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 1 lo; }\n\
    release One.a on M::Call::send;\n\
    schedulable OneFp on One under fixed_priority;\n";

fn task_world(extra: &str) -> World {
    world(&rpc_unit(4, &format!("{TASK}\n{extra}")))
}

fn product<'s, 'a>(system: &'s ModelSystem<'a>) -> TaskProductSystem<'s, 'a> {
    TaskProductSystem::new(TimedSystem::new(system, "M", &crate::ctx()).expect("timed"), "OneFp")
        .expect("task product")
}

fn relation(steps: &GuardedSteps) -> String {
    format!("{steps:?}")
}

#[trace("FR-249-AC-8", "FR-226-AC-9")]
#[test]
fn equal_key_and_anchor_do_not_transfer_original_origin_custody_through_task_cache() {
    let world = task_world("");
    let system = system(&world);
    let product = product(&system);
    let timed = product.source();
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let original = timed
        .guarded_expansion(initial.discrete())
        .expect("actual retained source result");
    assert!(!original.steps.is_empty());
    assert_eq!(timed.task_source_expansion_count(), 1);
    assert_eq!(timed.task_source_memo_entries(), 1);
    let original_candidates = timed
        .task_source_cached_candidates(initial.discrete())
        .expect("actual candidate prefix");

    // Public raw reconstruction is deliberately unauthenticated. It has the
    // SAME semantic data and anchor, but no authority to reuse the original
    // source state's separately retained reference-origin product.
    let other = system.pre_state(
        initial.discrete().state().clone(),
        initial
            .discrete()
            .anchor()
            .expect("actual initial anchor")
            .clone(),
    );
    let (_, left) = system
        .state_key(initial.discrete(), IdentityLimits::default())
        .expect("original key");
    let (_, right) = system
        .state_key(&other, IdentityLimits::default())
        .expect("same native semantic key");
    assert_eq!(left, right);
    assert_eq!(initial.discrete().anchor(), other.anchor());
    let rebuilt = timed
        .guarded_expansion(&other)
        .expect("real fresh expansion under its own custody");
    assert_eq!(
        relation(&original),
        relation(&rebuilt),
        "ordinary semantic relation remains unchanged"
    );
    assert_eq!(
        timed.task_source_expansion_count(),
        2,
        "semantic equality does not authenticate cached metadata"
    );
    assert_eq!(timed.task_source_memo_entries(), 2);
    assert_eq!(
        timed.task_source_cached_candidates(&other),
        Some(original_candidates)
    );
    let repeated = timed
        .guarded_expansion(&other)
        .expect("its own stable input may reuse its result");
    assert_eq!(relation(&rebuilt), relation(&repeated));
    let cloned = initial.discrete().clone();
    let repeated = timed
        .guarded_expansion(&cloned)
        .expect("native shallow clone keeps actual original custody roots");
    assert_eq!(relation(&original), relation(&repeated));
    assert_eq!(timed.task_source_expansion_count(), 2);
    assert_eq!(timed.task_source_memo_entries(), 2);
}

#[trace("FR-249-AC-8", "FR-101-AC-2")]
#[test]
fn stable_source_reuse_keeps_anchor_identity_and_warms_retained_post_keys() {
    let world = task_world("");
    let control_system = system(&world);
    let ordinary = TimedSystem::new(&control_system, "M", &crate::ctx()).expect("ordinary source");
    let control_initial = ordinary
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let control = ordinary
        .guarded_expansion(control_initial.discrete())
        .expect("uncached control");
    let cold = control_system.canonical_encode_count();
    for step in &control.steps {
        control_system
            .state_key(step.post(), IdentityLimits::default())
            .expect("control post key");
    }
    assert!(
        control_system.canonical_encode_count() > cold,
        "the control must exercise genuinely lazy post keys"
    );
    let system = system(&world);
    let product = product(&system);
    let timed = product.source();
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let first = timed
        .guarded_expansion(initial.discrete())
        .expect("expanded");
    assert!(!first.steps.is_empty());
    assert_eq!(timed.task_source_memo_entries(), 1);
    let encoded = system.canonical_encode_count();
    for step in &first.steps {
        system
            .state_key(step.post(), IdentityLimits::default())
            .expect("retained post key");
    }
    assert_eq!(
        system.canonical_encode_count(),
        encoded,
        "retained shared lazy keys are already materialized"
    );
    let second = timed.guarded_expansion(initial.discrete()).expect("cached");
    assert_eq!(relation(&first), relation(&second));
    assert_eq!(timed.task_source_expansion_count(), 1);

    let other = system.pre_state(
        initial.discrete().state().clone(),
        SelectedAnchor {
            kind: AnchorKind::Handler,
            name: "other".to_owned(),
        },
    );
    let (_, first_key) = system
        .state_key(initial.discrete(), IdentityLimits::default())
        .expect("key");
    let (bytes, other_key) = system
        .state_key(&other, IdentityLimits::default())
        .expect("same state key");
    assert_eq!(first_key, other_key);
    timed.guarded_expansion(&other).expect("different anchor");
    assert_eq!(timed.task_source_expansion_count(), 2);
    assert_eq!(timed.task_source_memo_entries(), 2);

    let restored = system
        .restore_state_key_for_reconstruction(&bytes, IdentityLimits::default())
        .expect("restored");
    assert!(restored.anchor().is_none());
    let expanded = timed
        .guarded_expansion(&restored)
        .expect("restored expansion");
    assert!(!expanded.steps.is_empty());
    assert!(expanded
        .steps
        .iter()
        .all(|step| step.post().anchor().is_none()));
    assert_eq!(timed.task_source_expansion_count(), 3);
    assert_eq!(timed.task_source_memo_entries(), 3);
}

#[trace("FR-231-AC-1")]
#[test]
fn cached_symbolic_guards_filter_each_concrete_clock_valuation() {
    let world = task_world("");
    let system = system(&world);
    let product = product(&system);
    let timed = product.source();
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let waiting = timed
        .steps(&initial)
        .expect("initial steps")
        .into_iter()
        .find(|(step, _)| step.operation().contains("Call/send"))
        .expect("send")
        .1;
    let early = timed.steps(&waiting).expect("waiting at zero");
    let expanded = timed.task_source_expansion_count();
    let delayed = timed
        .delay(&waiting, &exact(1, 1))
        .expect("delay")
        .expect("admitted");
    let later = timed.steps(&delayed).expect("waiting at one");
    assert!(!early
        .iter()
        .any(|(step, _)| step.operation().contains("Call/reply")));
    assert!(later
        .iter()
        .any(|(step, _)| step.operation().contains("Call/reply")));
    assert_eq!(timed.task_source_expansion_count(), expanded);
}

#[trace("FR-249-AC-8")]
#[test]
fn undefined_and_refused_source_findings_are_recomputed() {
    for (function, guard, undefined) in [
        (
            "function q using v(x: Integer): Integer pure { 6 mod x }",
            "q(self.phase) >= 0",
            true,
        ),
        (
            "function narrow using v(q: Rational[0, 2; 1, 3]): Decimal[0, 100; 2, 2; exact] pure \
             { convert<Decimal[0, 100; 2, 2; exact]>(q) }",
            "narrow(rational(2, 3)) >= decimal(0, 0)",
            false,
        ),
    ] {
        // Kernel checking leaves partial value evaluation to this runtime
        // boundary; Linked checking correctly rejects the zero divisor.
        let world = try_world_of_mode(
            rpc_document(true),
            "",
            &rpc_unit(
                4,
                &format!("{TASK}\n{function}\npre ZGuard using v on M::Call::send {{ {guard} }}"),
            ),
            json!([{"key": "c", "type": ident("Call"), "fields": initial_fields(json!({}))}]),
            CheckMode::Kernel,
        )
        .expect("the runtime-finding fixture checks in Kernel mode");
        let system = system(&world);
        let product = product(&system);
        let timed = product.source();
        let initial = timed
            .initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let first = timed
            .guarded_expansion(initial.discrete())
            .expect("findings remain metadata");
        assert_eq!(first.undefined.is_some(), undefined, "{first:?}");
        assert_eq!(first.refused.is_some(), !undefined, "{first:?}");
        let second = timed
            .guarded_expansion(initial.discrete())
            .expect("recomputed finding");
        assert_eq!(relation(&first), relation(&second));
        assert_eq!(timed.task_source_memo_entries(), 0);
        assert_eq!(timed.task_source_expansion_count(), 2);
    }
}

#[trace("FR-281-AC-12")]
#[test]
fn a_warm_source_memo_observes_requested_and_deadline_cancellation() {
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let world = task_world("");
        let system = system(&world);
        let product = product(&system);
        let timed = product.source();
        let initial = timed
            .initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        timed.guarded_expansion(initial.discrete()).expect("warm");
        assert_eq!(timed.task_source_memo_entries(), 1);
        let cancel = Cancel::new();
        system.cancel_plan_with(&cancel);
        cancel.cancel(cause);
        assert!(matches!(
            timed.guarded_expansion(initial.discrete()),
            Err(TimedStop::Expansion(_))
        ));
        assert_eq!(system.plan_cancel_cause(), Some(cause));
        assert_eq!(
            timed.task_source_expansion_count(),
            1,
            "a cancelled hit returns no old result"
        );
    }
}

#[trace("FR-277-AC-1")]
#[test]
fn stopped_candidate_expansions_are_not_retained_and_exact_boundary_reuses() {
    let world = task_world("");
    let baseline = system(&world);
    let baseline_product = product(&baseline);
    let initial = baseline_product
        .source()
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    baseline_product
        .source()
        .guarded_expansion(initial.discrete())
        .expect("count actual trials");
    let needed = baseline_product
        .source()
        .task_source_cached_candidates(initial.discrete())
        .expect("stable counted entry");
    assert!(needed > 0);
    for bound in [needed - 1, needed] {
        let system = system_limited(&world, &["c"], bound);
        let product = product(&system);
        let timed = product.source();
        let initial = timed
            .initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        if bound == needed {
            let first = timed
                .guarded_expansion(initial.discrete())
                .expect("exact candidate boundary");
            let second = timed
                .guarded_expansion(initial.discrete())
                .expect("same boundary on hit");
            assert_eq!(relation(&first), relation(&second));
            assert_eq!(timed.task_source_expansion_count(), 1);
            assert_eq!(timed.task_source_memo_entries(), 1);
        } else {
            for _ in 0..2 {
                let Err(TimedStop::Expansion(stop)) = timed.guarded_expansion(initial.discrete())
                else {
                    panic!("one below the candidate boundary must stop");
                };
                assert_eq!(
                    stop.limit,
                    Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates)
                );
            }
            assert_eq!(timed.task_source_expansion_count(), 2);
            assert_eq!(timed.task_source_memo_entries(), 0);
        }
    }
}

#[trace("FR-277-AC-1", "FR-249-AC-8")]
#[test]
fn retention_uses_existing_byte_allowance_and_never_changes_fresh_output() {
    let world = task_world("");
    let system = system(&world);
    let first_product = product(&system);
    let timed = first_product.source();
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let expected = timed.guarded_expansion(initial.discrete()).expect("warm");
    assert_eq!(timed.task_source_memo_entries(), 1);
    let needed = system.optional_result_retention_units();
    assert!(
        needed > 1_000,
        "post states and their lazy keys consume real storage"
    );
    for (bound, entries, expansions) in [(needed, 1, 1), (needed - 1, 0, 2)] {
        let mut limits = METER;
        limits.result_units = bound;
        let system = system_metered(&world, &["c"], 1_000_000, limits);
        let product = product(&system);
        let timed = product.source();
        let initial = timed
            .initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let first = timed
            .guarded_expansion(initial.discrete())
            .expect("fresh result survives optional admission");
        if entries == 0 {
            let before = system.canonical_encode_count();
            for step in &first.steps {
                system
                    .state_key(step.post(), IdentityLimits::default())
                    .expect("full post encoding remains valid");
            }
            assert!(
                system.canonical_encode_count() > before,
                "one below retention must leave a refused optional post key cold"
            );
        }
        let second = timed
            .guarded_expansion(initial.discrete())
            .expect("fresh or retained");
        assert_eq!(relation(&first), relation(&expected));
        assert_eq!(relation(&second), relation(&expected));
        assert_eq!(timed.task_source_memo_entries(), entries);
        assert_eq!(timed.task_source_expansion_count(), expansions);
        assert!(system.optional_result_retention_units() <= bound);
    }
    drop(first_product);
    let fresh = product(&system);
    assert_eq!(
        fresh.source().task_source_memo_entries(),
        0,
        "owner replacement starts with an empty memo"
    );
}

#[trace("FR-277-AC-1")]
#[test]
fn shared_request_accounting_bypasses_source_reuse() {
    let world = task_world(
        "function work using v(x: Integer): Integer pure { x + 1 }\n\
         invariant ZWork using v on M::Call at current { work(self.phase) >= 0 }",
    );
    let system = system(&world);
    let product = product(&system);
    let timed = product.source();
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    timed.guarded_expansion(initial.discrete()).expect("warm");
    system.share_evaluation_meter(METER);
    let before = system
        .evaluation_meter()
        .consumed(filament_exact::LimitKind::WorkUnits);
    timed
        .guarded_expansion(initial.discrete())
        .expect("shared evaluation");
    timed
        .guarded_expansion(initial.discrete())
        .expect("shared evaluation again");
    assert!(
        system
            .evaluation_meter()
            .consumed(filament_exact::LimitKind::WorkUnits)
            > before
    );
    assert_eq!(timed.task_source_expansion_count(), 3);
    assert_eq!(
        timed.task_source_memo_entries(),
        1,
        "shared calls insert no entries"
    );
}

#[trace("FR-191-AC-8")]
#[test]
fn probability_work_scope_bypasses_task_source_reuse_and_keeps_charging() {
    let world = task_world("");
    let scope = filament_exact::WorkScope::new(METER);
    let cancel = Cancel::new();
    let system = ModelSystem::new_probability_worker(
        model_request(&world, &["c"], 1_000_000),
        scope.clone(),
        &cancel,
    )
    .expect("worker");
    let product = product(&system);
    let timed = product.source();
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    timed
        .guarded_expansion(initial.discrete())
        .expect("first worker call");
    let before = scope.consumed_work();
    timed
        .guarded_expansion(initial.discrete())
        .expect("second worker call");
    assert!(
        scope.consumed_work() > before,
        "shared work remains cumulative"
    );
    assert_eq!(timed.task_source_expansion_count(), 2);
    assert_eq!(timed.task_source_memo_entries(), 0);
}

#[trace("FR-191-AC-8")]
#[test]
fn ordered_admission_alone_bypasses_a_warm_task_source_memo() {
    let world = task_world("");
    let system = system(&world);
    let product = product(&system);
    let timed = product.source();
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    timed.guarded_expansion(initial.discrete()).expect("warm");
    let scope = filament_exact::WorkScope::new(METER);
    let batch = scope.ordered_batch(1);
    let ticket = batch.ticket(0);
    system.set_probability_admission(Some(ticket.admission()));
    timed
        .guarded_expansion(initial.discrete())
        .expect("ordered admission");
    assert_eq!(timed.task_source_expansion_count(), 2);
    assert_eq!(timed.task_source_memo_entries(), 1);
}

#[trace("FR-277-AC-1")]
#[test]
fn optional_source_key_refusal_preserves_fresh_expansion() {
    let world = task_world("");
    let control = system(&world);
    let ordinary = TimedSystem::new(&control, "M", &crate::ctx()).expect("ordinary");
    let initial = ordinary
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let (bytes, _) = control
        .state_key(initial.discrete(), IdentityLimits::default())
        .expect("source key");
    let publication_bytes = bytes.len()
        + std::mem::size_of::<fsl_eval::simulation::StateKey>()
        + 4 * std::mem::size_of::<usize>()
        + std::mem::align_of::<std::sync::atomic::AtomicUsize>()
        - 1;
    for bound in [bytes.len() - 1, publication_bytes - 1] {
        let mut limits = METER;
        limits.result_units = u64::try_from(bound).expect("key storage size");
        let ordinary_system = system_metered(&world, &["c"], 1_000_000, limits);
        let ordinary = TimedSystem::new(&ordinary_system, "M", &crate::ctx()).expect("ordinary");
        let ordinary_initial = ordinary
            .initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let expected = ordinary
            .guarded_expansion(ordinary_initial.discrete())
            .expect("ordinary expansion under the same retention bound");
        let system = system_metered(&world, &["c"], 1_000_000, limits);
        let product = product(&system);
        let timed = product.source();
        let initial = timed
            .initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let first = timed
            .guarded_expansion(initial.discrete())
            .expect("key preparation is optional");
        assert_eq!(relation(&first), relation(&expected));
        assert_eq!(timed.task_source_memo_entries(), 0);
        assert_eq!(
            system.optional_result_retention_units(),
            ordinary_system.optional_result_retention_units(),
            "refused optional preparation adds no retention beyond ordinary transition keys"
        );
        let before = system.canonical_encode_count();
        system
            .state_key(initial.discrete(), IdentityLimits::default())
            .expect("normal source identity still works");
        assert!(
            system.canonical_encode_count() > before,
            "the refused optional key, including padded storage, was not published"
        );
        ordinary_system
            .state_key(ordinary_initial.discrete(), IdentityLimits::default())
            .expect("the ordinary owner's identity works too");
        assert_eq!(
            system.optional_result_retention_units(),
            ordinary_system.optional_result_retention_units(),
            "normal identity reads preserve the same shared-ledger accounting"
        );
    }
}

#[trace("FR-277-AC-1")]
#[test]
fn concurrent_anchor_insertion_keeps_the_shared_retention_ledger_bounded() {
    let world = task_world("");
    let system = system(&world);
    let product = product(&system);
    let timed = product.source();
    let initial = timed
        .initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let expected = relation(
        &TimedSystem::new(&system, "M", &crate::ctx())
            .expect("ordinary")
            .guarded_expansion(initial.discrete())
            .expect("fresh control"),
    );
    let barrier = std::sync::Barrier::new(4);
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..4)
            .map(|index| {
                let barrier = &barrier;
                let system = &system;
                let state = system.pre_state(
                    initial.discrete().state().clone(),
                    SelectedAnchor {
                        kind: AnchorKind::Handler,
                        name: format!("anchor-{index}"),
                    },
                );
                scope.spawn(move || {
                    barrier.wait();
                    timed
                        .guarded_expansion(&state)
                        .expect("concurrent source relation")
                })
            })
            .collect();
        for handle in handles {
            assert_eq!(relation(&handle.join().expect("source worker")), expected);
        }
    });
    assert_eq!(timed.task_source_memo_entries(), 4);
    assert!(
        system.optional_result_retention_units()
            <= METER
                .result_units
                .min(IdentityLimits::default().input_bytes)
    );
}
