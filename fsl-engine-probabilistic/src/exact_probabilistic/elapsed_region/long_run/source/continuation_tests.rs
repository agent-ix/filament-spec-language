// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private producer assertions supplied with genuine upper-owned native operations.

use super::super::tests::{funded, interrupted, storage_stop, storage_stop_at};
use super::*;
use crate::exact_probabilistic::item::{fixture, ItemExec};
use crate::exact_probabilistic::private_scenarios::Scenario;
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

#[allow(
    clippy::type_complexity,
    reason = "The real source fixture lends its original owners directly to each test."
)]
fn with_source<'model, S: Scenario<'model>>(
    scenario: &mut S,
    index: usize,
    check: impl FnOnce(
        &TimedSystem<'_, '_>,
        fsl_semantics::source::ClaimRef<'_>,
        &super::super::super::Grid,
        &mut Source,
        &'static ItemExec<'static>,
        &crate::exact_probabilistic::ExactProbLimits,
        S::Operations,
    ),
) {
    let (request, claim, reference) = scenario.fixture(index);
    let reference = reference.expect("the original source binding is supplied");
    let operations = scenario.operations();
    let item = fixture::shared(Cancel::new());
    let cancel = item.cancel();
    let original = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let system = original.probability_worker(&mut item.ctx_mut()).unwrap();
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let mut limits = scenario.exact_limits();
    limits.document.storage_bytes = 1 << 28;
    let document = ProbabilityDocumentLimits::for_exact(&limits);
    let instance = system
        .claim_bindings(claim.over().unwrap().1, item.bounds(), item.storage())
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let mut admission = operations.admission(item);
    let grid = super::super::super::grid::derive(&timed, claim, &limits, &mut admission).unwrap();
    let mut source = super::super::every_free_native(
        super::super::Subject {
            timed: &timed,
            claim,
            instance: Some(instance),
            binding: Some(&reference),
            activation: None,
            grid: &grid,
        },
        document,
        cancel,
        admission,
    )
    .unwrap();
    check(
        &timed,
        claim,
        &grid,
        &mut source,
        item,
        &limits,
        operations,
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
fn general_actual_ready_bounded_positive_zeno_source_gets_only_original_ready_lock_facts<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    with_source(
        scenario,
        0,
        |timed, claim, grid, source, item, limits, operations| {
            let root = source.product.initial[0].2;
            let old = source
                .product
                .decided
                .iter()
                .map(|(state, _)| state.index())
                .collect::<BTreeSet<_>>();
            assert!(
                !old.contains(&root.index()),
                "positive original races are outside the exact-zero suffix proof"
            );
            assert_eq!(
                grid.scale, 2,
                "the clock-P denominator refines the model-only source grid"
            );
            let edges = source.product.edges.len();
            let states = source.product.states.len();
            let needed = vec![true; states];
            assert!(source
                .mark_ready_source_locks(
                    timed,
                    claim,
                    grid,
                    &needed,
                    limits,
                    item,
                    operations
                )
                .unwrap());
            assert!(source
                .product
                .decided
                .iter()
                .any(|(state, value)| *state == root
                    && *value == fsl_eval::probabilistic::MonitorVerdict::Reject));
            assert_eq!(source.product.edges.len(), edges);
            assert_eq!(source.product.states.len(), states);
            for (state, _) in &source.product.decided {
                if !old.contains(&state.index()) {
                    assert!(matches!(
                        source.positions[state.index()].control,
                        GeneralLongRunControl::Ready { .. }
                    ));
                    assert_eq!(source.positions[state.index()].tail, DigitalTail::Running);
                }
            }
        },
    );
}

/// The tightest bound is what stops time. `x < 3 ms` is never attained, so
/// a looser closed `x <= 5 ms` does not make the state a persistent lock.
#[trace("FR-204-AC-44")]
fn a_persistent_lock_needs_its_tightest_bound_attained<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    for (index, (first, second, locked)) in
        [("<", "<=", false), ("<=", "<", true), ("<=", "<=", true)]
            .into_iter()
            .enumerate()
    {
        with_source(
            scenario,
            index,
            |timed, _claim, _grid, source, item, _limits, operations| {
                let root = source.product.initial[0].2;
                let mut admission = operations.admission(item);
                source
                    .mark_ready_persistent_locks(timed, &mut admission)
                    .unwrap();
                assert_eq!(
                    source
                        .product
                        .decided
                        .iter()
                        .any(|(state, _)| *state == root),
                    locked,
                    "x {first} 3 ms with x {second} 5 ms"
                );
            },
        );
    }
}

/// Another clock's strict bound stops time too: `x <= 5 ms` closed on the
/// witness clock does not make the state a persistent lock while `y < 1 ms`
/// is only approached. The same two closed bounds are attained.
#[trace("FR-204-AC-44")]
fn a_persistent_lock_needs_every_clocks_tightest_bound_attained<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    for (index, (second, locked)) in [("<", false), ("<=", true)].into_iter().enumerate() {
        with_source(
            scenario,
            index,
            |timed, _claim, _grid, source, item, _limits, operations| {
                let root = source.product.initial[0].2;
                let mut admission = operations.admission(item);
                source
                    .mark_ready_persistent_locks(timed, &mut admission)
                    .unwrap();
                assert_eq!(
                    source
                        .product
                        .decided
                        .iter()
                        .any(|(state, _)| *state == root),
                    locked,
                    "x <= 5 ms with y {second} 1 ms"
                );
            },
        );
    }
}

#[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
fn general_actual_ready_source_with_positive_reset_divergence_is_not_a_lock<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    with_source(
        scenario,
        0,
        |timed, claim, grid, source, item, limits, operations| {
            let root = source.product.initial[0].2;
            let needed = vec![true; source.product.states.len()];
            source
                .mark_ready_source_locks(
                    timed,
                    claim,
                    grid,
                    &needed,
                    limits,
                    item,
                    operations,
                )
                .unwrap();
            assert!(
                !source
                    .product
                    .decided
                    .iter()
                    .any(|(state, _)| *state == root),
                "repeated positive reset races have a genuinely divergent original continuation"
            );
        },
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
fn general_ready_retry_keeps_its_probability_zero_divergent_continuation<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    with_source(
        scenario,
        0,
        |timed, claim, grid, source, item, limits, operations| {
            let root = source.product.initial[0].2;
            assert!(!source
                .product
                .decided
                .iter()
                .any(|(state, _)| *state == root));
            let needed = vec![true; source.product.states.len()];
            source
                .mark_ready_source_locks(
                    timed,
                    claim,
                    grid,
                    &needed,
                    limits,
                    item,
                    operations,
                )
                .unwrap();
            assert!(
                source.continuation.is_some(),
                "the separate source proof was actually queried"
            );
            assert!(!source.product.decided.iter().any(|(state, _)| *state == root),
                "each retry continues after one unit with probability 1/2; its probability-zero infinite history still diverges");
        },
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
fn general_ready_source_qualification_keeps_original_spent_storage_and_late_cancel<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for (index, (cancelled, exhausted)) in [(false, false), (true, false), (false, true)]
        .into_iter()
        .enumerate()
    {
        with_source(
            scenario,
            index,
            |timed, claim, grid, source, item, limits, operations| {
                // PORT-JUDGEMENT: the old `paid` was the cumulative storage
                // counter, which the allowance of the funded view was set to.
                // It is the live bytes of the item now, and the storage-bound
                // case runs over an item that holds `paid` and is bounded at
                // it, so the first request the qualification makes is denied.
                let paid = item.storage().live();
                let decisions = source.product.decided.len();
                let needed = vec![true; source.product.states.len()];
                if cancelled {
                    item.cancel().cancel(filament_exact::CancelCause::Deadline);
                }
                let tight = funded(limits, Cancel::new(), paid, paid);
                let exhausted_item = fixture::shared_with(Cancel::new(), 0, 1 << 20);
                let funded_item = if exhausted {
                    exhausted_item
                } else if cancelled {
                    item
                } else {
                    tight.item
                };
                let before = funded_item.storage().live();
                let result = source.mark_ready_source_locks(
                    timed,
                    claim,
                    grid,
                    &needed,
                    limits,
                    funded_item,
                    operations,
                );
                if cancelled {
                    assert!(matches!(
                        result,
                        Err(ref error) if interrupted(error, StopCause::Deadline)
                    ));
                } else if exhausted {
                    assert!(matches!(result, Err(Error::Product(_))));
                } else {
                    assert!(
                        matches!(result, Err(Error::Product(error)) if matches!(error.as_ref(), ProductRefusal::Stopped(
                        crate::exact_probabilistic::ProductStop::Record(record)
                        ) if record.cause == StopCause::StorageLimit && record.bound == Some(paid)))
                    );
                }
                assert_eq!(funded_item.storage().live(), before);
                assert_eq!(source.product.decided.len(), decisions);
                assert!(source.continuation.is_none());
            },
        );
    }
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
fn general_persistent_masks_keep_spent_storage_and_first_work_or_deadline<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    use filament_exact::CancelCause;
    for case in 0..3 {
        with_source(
            scenario,
            case,
            |timed, _, _, source, item, limits, operations| {
                let states = source.positions.len();
                assert!(states > 0);
                let locks = source.physical_locks.len();
                let decisions = source.product.decided.len();
                if case == 1 {
                    item.cancel().cancel(CancelCause::Requested);
                }
                if case == 2 {
                    item.cancel().cancel(CancelCause::Deadline);
                }
                // PORT-JUDGEMENT: the old allowance was `states - 1` bytes on
                // top of the spent prefix. The case-0 view runs over a fresh
                // item bounded at `states - 1`, which the first mask request of
                // `states` bytes exceeds; its live bytes before and after the
                // refusal are compared in place of the cumulative counter.
                let bound = u64::try_from(states).unwrap() - 1;
                let tight = funded(limits, Cancel::new(), bound, 0);
                let view = if case == 0 { tight.item } else { item };
                let paid = view.storage().live();
                let mut admission = operations.admission(view);
                let result = source.mark_ready_persistent_locks(timed, &mut admission);
                match (case, result) {
                    (0, Err(error)) => {
                        assert!(
                            storage_stop(&error, bound, u64::try_from(states).unwrap()),
                            "{error:?}"
                        );
                    }
                    (1, Err(error)) => assert!(interrupted(&error, StopCause::Cancelled)),
                    (2, Err(error)) => assert!(interrupted(&error, StopCause::Deadline)),
                    (_, result) => {
                        panic!("the native mask owner retains the first stop: {result:?}")
                    }
                }
                drop(admission);
                assert_eq!(view.storage().live(), paid);
                assert_eq!(source.physical_locks.len(), locks);
                assert_eq!(source.product.decided.len(), decisions);
            },
        );
    }
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
fn general_persistent_mask_exact_request_stays_spent_before_the_next_mask<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    with_source(
        scenario,
        0,
        |timed, _, _, source, item, limits, operations| {
            let states = u64::try_from(source.positions.len()).unwrap();
            assert!(states > 0);
            let locks = source.physical_locks.len();
            let decisions = source.product.decided.len();
            // PORT-JUDGEMENT: the view runs over a fresh item bounded at the
            // old allowance (`states` bytes); the first mask's bytes stay
            // leased while the view is open and are released when it drops.
            let exact = funded(limits, Cancel::new(), states, 0);
            let mut admission = operations.admission(exact.item);
            assert!(matches!(
                source.mark_ready_persistent_locks(timed, &mut admission),
                Err(ref error) if storage_stop(error, states, 2 * states)
            ));
            assert_eq!(exact.live(), states);
            drop(admission);
            assert_eq!(exact.live(), 0);
            assert_eq!(source.physical_locks.len(), locks);
            assert_eq!(source.product.decided.len(), decisions);
        },
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45", "FR-877-AC-17")]
fn general_persistent_result_retention_keeps_native_suffixes_without_duplicate_locks<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    with_source(
        scenario,
        0,
        |timed, _, _, source, item, _limits, operations| {
            let root = source.product.initial[0].2;
            let states = source.product.states.len();
            let edges = source.product.edges.len();
            let mut admission = operations.admission(item);
            assert!(source
                .mark_ready_persistent_locks(timed, &mut admission)
                .unwrap());
            assert!(source.physical_locks.contains(&root));
            assert!(source
                .product
                .decided
                .iter()
                .any(|(state, verdict)| *state == root
                    && *verdict == fsl_eval::probabilistic::MonitorVerdict::Reject));
            let locks = source.physical_locks.clone();
            let decisions = source.product.decided.clone();
            assert!(!source
                .mark_ready_persistent_locks(timed, &mut admission)
                .unwrap());
            assert_eq!(source.physical_locks, locks);
            assert_eq!(source.product.decided, decisions);
            assert_eq!(source.product.states.len(), states);
            assert_eq!(source.product.edges.len(), edges);
            for state in &source.physical_locks {
                let position = &source.positions[state.index()];
                assert!(matches!(
                    position.control,
                    GeneralLongRunControl::Ready { .. } | GeneralLongRunControl::Tied { .. }
                ));
                assert_eq!(position.tail, DigitalTail::Running);
                assert!(position.selected.is_none() && position.pending.is_none());
            }
        },
    );
}

#[trace("FR-204-AC-45")]
fn general_native_lock_result_capacity_fits_then_refuses_growth_before_mutation<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    with_source(
        scenario,
        0,
        |timed, _, _, source, item, limits, operations| {
            let root = source.product.initial[0].2;
            let mut admission = operations.admission(item);
            source
                .mark_ready_persistent_locks(timed, &mut admission)
                .unwrap();
            assert!(source.physical_locks.contains(&root));
            drop(admission);
            let mut locks = std::mem::take(&mut source.physical_locks);
            locks.retain(|state| *state == root);
            assert_eq!(locks, [root]);
            let old_capacity = locks.capacity();
            let old_pointer = locks.as_ptr();
            // PORT-JUDGEMENT: the old view was bounded at what was already
            // spent. The view now runs over a fresh item bounded at zero bytes,
            // so any growth request is the denial and the live bytes stay zero.
            let exact = funded(limits, Cancel::new(), 0, 0);
            let mut admission = operations.admission(exact.item);
            reserve_capacity(&mut admission, &mut locks, old_capacity - 1).unwrap();
            assert!(matches!(
                reserve_capacity(&mut admission, &mut locks, old_capacity),
                Err(ProbabilityDocumentError::Stopped(ref record))
                    if record.cause == StopCause::StorageLimit
                        && record.bound == Some(0)
                        && record.needed.is_some_and(|needed| needed.amount
                            == filament_exact::Needed::Exact(u64::try_from(
                                old_capacity.saturating_mul(2).max(old_capacity + 1)
                                    * std::mem::size_of::<ProbStateId>()
                            ).unwrap()))
            ));
            drop(admission);
            assert_eq!(exact.live(), 0);
            assert_eq!(locks, [root]);
            assert_eq!(locks.capacity(), old_capacity);
            assert_eq!(locks.as_ptr(), old_pointer);
        },
    );
}
pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "general_actual_ready_bounded_positive_zeno_source_gets_only_original_ready_lock_facts" => {
            general_actual_ready_bounded_positive_zeno_source_gets_only_original_ready_lock_facts(
                scenario,
            )
        }
        "a_persistent_lock_needs_its_tightest_bound_attained" => {
            a_persistent_lock_needs_its_tightest_bound_attained(scenario)
        }
        "a_persistent_lock_needs_every_clocks_tightest_bound_attained" => {
            a_persistent_lock_needs_every_clocks_tightest_bound_attained(scenario)
        }
        "general_actual_ready_source_with_positive_reset_divergence_is_not_a_lock" => {
            general_actual_ready_source_with_positive_reset_divergence_is_not_a_lock(scenario)
        }
        "general_ready_retry_keeps_its_probability_zero_divergent_continuation" => {
            general_ready_retry_keeps_its_probability_zero_divergent_continuation(scenario)
        }
        "general_ready_source_qualification_keeps_original_spent_storage_and_late_cancel" => {
            general_ready_source_qualification_keeps_original_spent_storage_and_late_cancel(
                scenario,
            )
        }
        "general_persistent_masks_keep_spent_storage_and_first_work_or_deadline" => {
            general_persistent_masks_keep_spent_storage_and_first_work_or_deadline(scenario)
        }
        "general_persistent_mask_exact_request_stays_spent_before_the_next_mask" => {
            general_persistent_mask_exact_request_stays_spent_before_the_next_mask(scenario)
        }
        "general_persistent_result_retention_keeps_native_suffixes_without_duplicate_locks" => {
            general_persistent_result_retention_keeps_native_suffixes_without_duplicate_locks(
                scenario,
            )
        }
        "general_native_lock_result_capacity_fits_then_refuses_growth_before_mutation" => {
            general_native_lock_result_capacity_fits_then_refuses_growth_before_mutation(scenario)
        }
        _ => return false,
    }
    true
}
