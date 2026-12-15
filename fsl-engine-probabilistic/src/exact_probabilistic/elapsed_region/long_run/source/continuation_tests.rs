// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private producer assertions supplied with genuine upper-owned native operations.

use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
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
        &WorkScope,
        &Cancel,
        &crate::exact_probabilistic::ExactProbLimits,
        &mut u64,
        S::Operations,
    ),
) {
    let (request, claim, reference) = scenario.fixture(index);
    let reference = reference.expect("the original source binding is supplied");
    let operations = scenario.operations();
    let original = ModelSystem::new(request).expect("the system admits");
    let work = WorkScope::new(original.meter_limits());
    let cancel = Cancel::new();
    let system = original
        .scoped_probability_worker(work.clone(), &cancel)
        .unwrap();
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let mut limits = scenario.exact_limits();
    limits.document.storage_bytes = 1 << 28;
    let document = ProbabilityDocumentLimits::for_exact(&limits, system.meter_limits());
    let instance = system
        .claim_bindings(&claim.over().unwrap().1)
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let mut meter = work.meter();
    let mut storage = 0;
    let mut admission =
        operations.admission(&mut meter, &mut storage, document.storage_bytes, &cancel);
    let grid =
        super::super::super::grid::derive(&timed, claim, &limits, &cancel, &mut admission).unwrap();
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
        &cancel,
        admission,
    )
    .unwrap();
    check(
        &timed,
        claim,
        &grid,
        &mut source,
        &work,
        &cancel,
        &limits,
        &mut storage,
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
        |timed, claim, grid, source, work, cancel, limits, storage, operations| {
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
                    work,
                    storage,
                    limits.document.storage_bytes,
                    cancel,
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
            |timed, _claim, _grid, source, work, cancel, limits, storage, operations| {
                let root = source.product.initial[0].2;
                let mut meter = work.meter();
                let mut admission = operations.admission(
                    &mut meter,
                    storage,
                    limits.document.storage_bytes,
                    cancel,
                );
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
            |timed, _claim, _grid, source, work, cancel, limits, storage, operations| {
                let root = source.product.initial[0].2;
                let mut meter = work.meter();
                let mut admission = operations.admission(
                    &mut meter,
                    storage,
                    limits.document.storage_bytes,
                    cancel,
                );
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
        |timed, claim, grid, source, work, cancel, limits, storage, operations| {
            let root = source.product.initial[0].2;
            let needed = vec![true; source.product.states.len()];
            source
                .mark_ready_source_locks(
                    timed,
                    claim,
                    grid,
                    &needed,
                    limits,
                    work,
                    storage,
                    limits.document.storage_bytes,
                    cancel,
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
        |timed, claim, grid, source, work, cancel, limits, storage, operations| {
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
                    work,
                    storage,
                    limits.document.storage_bytes,
                    cancel,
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
            |timed, claim, grid, source, work, cancel, limits, storage, operations| {
                let paid = *storage;
                let decisions = source.product.decided.len();
                let needed = vec![true; source.product.states.len()];
                if cancelled {
                    cancel.cancel(filament_exact::CancelCause::Deadline);
                }
                if exhausted {
                    let remaining = timed
                        .system()
                        .meter_limits()
                        .work_units
                        .checked_sub(work.consumed_work())
                        .unwrap();
                    work.meter()
                        .charge(
                            filament_exact::Charge::new(filament_exact::ChargePoint::GraphEdge)
                                .work(filament_exact::Integer::from(remaining)),
                        )
                        .unwrap();
                }
                let result = source.mark_ready_source_locks(
                    timed, claim, grid, &needed, limits, work, storage, paid, cancel, operations,
                );
                if cancelled {
                    assert!(matches!(
                        result,
                        Err(Error::Document(ProbabilityDocumentError::Cancelled(
                            filament_exact::CancelCause::Deadline
                        )))
                    ));
                } else if exhausted {
                    assert!(matches!(
                        result,
                        Err(Error::Document(ProbabilityDocumentError::Accounting(_)))
                    ));
                } else {
                    assert!(matches!(result, Err(Error::Product(error)) if matches!(error.as_ref(), ProductRefusal::Stopped(
                        crate::exact_probabilistic::ProductStop::Limit {
                            limit: fsl_replay_base::result::terminal_data::ModelCheckLimit::CertificateMaxWorkingBytes, value,
                        }) if *value == paid)));
                }
                assert_eq!(*storage, paid);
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
    use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind};
    for case in 0..3 {
        with_source(
            scenario,
            case,
            |timed, _, _, source, work, cancel, _, storage, operations| {
                let paid = *storage;
                let states = source.positions.len();
                assert!(states > 0);
                let locks = source.physical_locks.len();
                let decisions = source.product.decided.len();
                if case == 1 {
                    let remaining = timed
                        .system()
                        .meter_limits()
                        .work_units
                        .checked_sub(work.consumed_work())
                        .unwrap();
                    work.meter()
                        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                        .unwrap();
                }
                if case == 2 {
                    cancel.cancel(CancelCause::Deadline);
                }
                let bound = paid + u64::try_from(states).unwrap() - 1;
                let mut meter = work.meter();
                let mut admission = operations.admission(&mut meter, storage, bound, cancel);
                let result = source.mark_ready_persistent_locks(timed, &mut admission);
                match (case, result) {
                    (
                        0,
                        Err(Error::Document(ProbabilityDocumentError::Limit {
                            limit: ProbabilityDocumentLimit::StorageBytes,
                            bound: actual_bound,
                            actual,
                        })),
                    ) => {
                        assert_eq!(actual_bound, bound);
                        assert_eq!(actual, paid + u64::try_from(states).unwrap());
                    }
                    (1, Err(Error::Document(ProbabilityDocumentError::Accounting(record)))) => {
                        assert_eq!(record.limit_kind, LimitKind::WorkUnits);
                    }
                    (
                        2,
                        Err(Error::Document(ProbabilityDocumentError::Cancelled(
                            CancelCause::Deadline,
                        ))),
                    ) => (),
                    (_, result) => {
                        panic!("the native mask owner retains the first stop: {result:?}")
                    }
                }
                drop(admission);
                assert_eq!(*storage, paid);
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
        |timed, _, _, source, work, cancel, _, storage, operations| {
            let paid = *storage;
            let states = u64::try_from(source.positions.len()).unwrap();
            assert!(states > 0);
            let locks = source.physical_locks.len();
            let decisions = source.product.decided.len();
            let mut meter = work.meter();
            let mut admission = operations.admission(&mut meter, storage, paid + states, cancel);
            assert!(matches!(
                source.mark_ready_persistent_locks(timed, &mut admission),
                Err(Error::Document(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
                })) if bound == paid + states && actual == paid + 2 * states
            ));
            drop(admission);
            assert_eq!(*storage, paid + states);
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
        |timed, _, _, source, work, cancel, limits, storage, operations| {
            let root = source.product.initial[0].2;
            let states = source.product.states.len();
            let edges = source.product.edges.len();
            let mut meter = work.meter();
            let mut admission =
                operations.admission(&mut meter, storage, limits.document.storage_bytes, cancel);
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
        |timed, _, _, source, work, cancel, limits, storage, operations| {
            let root = source.product.initial[0].2;
            let mut meter = work.meter();
            let mut admission =
                operations.admission(&mut meter, storage, limits.document.storage_bytes, cancel);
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
            let paid = *storage;
            let mut admission = operations.admission(&mut meter, storage, paid, cancel);
            reserve_capacity(&mut admission, &mut locks, old_capacity - 1).unwrap();
            assert!(matches!(
                reserve_capacity(&mut admission, &mut locks, old_capacity),
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
                }) if bound == paid && actual == paid + u64::try_from(
                    old_capacity.saturating_mul(2).max(old_capacity + 1)
                        * std::mem::size_of::<ProbStateId>()
                ).unwrap()
            ));
            drop(admission);
            assert_eq!(*storage, paid);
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
