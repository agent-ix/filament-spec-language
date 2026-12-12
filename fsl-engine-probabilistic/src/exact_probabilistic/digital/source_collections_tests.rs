// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::{ProbabilityFunding, ProbabilityOperations};
use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
use ix_trace_rs::{implements, trace};

type ScenarioAdmission<'a, O> = <O as ProbabilityOperations>::Admission<'a>;

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "admitted_map_preserves_legacy_order_replacement_and_removal" => {
            admitted_map_preserves_legacy_order_replacement_and_removal(scenario)
        }
        "map_and_queue_deny_original_spent_prefix_before_growth" => {
            map_and_queue_deny_original_spent_prefix_before_growth(scenario)
        }
        "matched_map_cancellation_precedes_replacement_or_removal" => {
            matched_map_cancellation_precedes_replacement_or_removal(scenario)
        }
        "direct_context_map_keeps_sorted_replacement_removal_and_payload_moves" => {
            direct_context_map_keeps_sorted_replacement_removal_and_payload_moves(scenario)
        }
        "direct_context_map_exact_short_growth_and_storage_exhausted_removal_use_original_prefix" => {
            direct_context_map_exact_short_growth_and_storage_exhausted_removal_use_original_prefix(scenario)
        }
        "direct_context_remove_retains_first_work_shift_and_zero_shift_deadline_stops" => {
            direct_context_remove_retains_first_work_shift_and_zero_shift_deadline_stops(scenario)
        }
        "owned_map_consumption_moves_sorted_payloads_and_stops_at_original_callback_error" => {
            owned_map_consumption_moves_sorted_payloads_and_stops_at_original_callback_error(scenario)
        }
        _ => return false,
    }
    true
}

fn unexpected<T>(halt: Halt) -> T {
    match halt {
        Halt::Refusal(error) => panic!("unexpected collection refusal: {error:?}"),
        Halt::Undefined(_) => panic!("a collection operation evaluated no predicate"),
    }
}

#[implements("FR-204-AC-45")]
fn numeric_compare<'a, A: ProbabilityFunding<'a>>(
    admission: Option<&Rc<RefCell<A>>>,
    left: &usize,
    right: &usize,
) -> Step<Ordering> {
    super::source_collection_work(admission, Some(1))?;
    Ok(left.cmp(right))
}

#[trace("FR-204-AC-45")]
fn admitted_map_preserves_legacy_order_replacement_and_removal<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let work = WorkScope::new(scenario.scalar_limits());
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 19;
    let admission = Rc::new(RefCell::new(scenario.operations().admission(
        &mut meter,
        &mut storage,
        1 << 20,
        &cancel,
    )));
    let mut paid = SourceMap::new(true);
    let mut legacy = SourceMap::new(false);
    for (value, key) in [7, 2, 8, 2, 1].into_iter().enumerate() {
        let found = paid
            .insert_by(key, value, Some(&admission), &mut |left, right| {
                numeric_compare(Some(&admission), left, right)
            })
            .unwrap_or_else(unexpected);
        let expected = legacy
            .insert_by(
                key,
                value,
                None::<&Rc<RefCell<ScenarioAdmission<'_, S::Operations>>>>,
                &mut |left, right| {
                    numeric_compare::<ScenarioAdmission<'_, S::Operations>>(None, left, right)
                },
            )
            .unwrap_or_else(unexpected);
        assert_eq!(found, expected);
    }
    assert_eq!(paid.keys().copied().collect::<Vec<_>>(), vec![1, 2, 7, 8]);
    assert_eq!(paid, legacy);
    assert_eq!(
        paid.get_by(&2, &mut |left, right| {
            numeric_compare(Some(&admission), left, right)
        })
        .unwrap_or_else(unexpected),
        Some(&3)
    );
    assert_eq!(
        paid.remove_by(&7, Some(&admission), &mut |left, right| {
            numeric_compare(Some(&admission), left, right)
        })
        .unwrap_or_else(unexpected),
        Some(0)
    );
    legacy
        .remove_by(
            &7,
            None::<&Rc<RefCell<ScenarioAdmission<'_, S::Operations>>>>,
            &mut |left, right| {
                numeric_compare::<ScenarioAdmission<'_, S::Operations>>(None, left, right)
            },
        )
        .unwrap_or_else(unexpected);
    assert_eq!(paid, legacy);
    let mut comparisons = 0;
    let first = paid.get_by(&2, &mut |_, _| {
        comparisons += 1;
        Err::<Ordering, _>(71_u8)
    });
    assert_eq!(
        first,
        Err(71),
        "the original generic comparator error is retained"
    );
    assert_eq!(comparisons, 1, "no comparison follows the first refusal");
    drop(admission);
    assert!(storage > 19 && work.consumed_work() > 0);
}

#[trace("FR-204-AC-45")]
fn map_and_queue_deny_original_spent_prefix_before_growth<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    for case in 0..3 {
        let mut scalar = scenario.scalar_limits();
        if case == 1 {
            scalar.work_units = 3;
        }
        let work = WorkScope::new(scalar);
        let cancel = Cancel::new();
        if case == 1 {
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
                .unwrap();
        }
        if case == 2 {
            cancel.cancel(CancelCause::Deadline);
        }
        let mut meter = work.meter();
        let mut storage = 23;
        let bound = if case == 0 { 23 } else { 1 << 20 };
        let admission = Rc::new(RefCell::new(scenario.operations().admission(
            &mut meter,
            &mut storage,
            bound,
            &cancel,
        )));
        let mut map = SourceMap::new(true);
        let error = map
            .insert_by(2, 7, Some(&admission), &mut |left, right| {
                numeric_compare(Some(&admission), left, right)
            })
            .unwrap_err();
        let mut queue: VecDeque<usize> = VecDeque::new();
        let queue_error =
            reserve_source_queue_capacity(Some(&admission), &mut queue, 1).unwrap_err();
        for error in [error, queue_error] {
            match (case, error) {
                (
                    0,
                    Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
                        limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                        value: 23,
                    })),
                ) => (),
                (1, Halt::Refusal(ProductRefusal::PredicateRefused(outcome))) => {
                    let fsl_eval::simulation::model::ClauseOutcome::Incomplete(record) = *outcome
                    else {
                        panic!("the original work limit outcome is retained")
                    };
                    assert_eq!(record.limit_kind, LimitKind::WorkUnits)
                }
                (
                    2,
                    Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                        CancelCause::Deadline,
                    ))),
                ) => (),
                _ => panic!("the original caller's refusal survives the collection owner"),
            }
        }
        assert!(map.is_empty() && queue.is_empty());
        let SourceMap::Admitted(entries) = &map else {
            panic!("the actual admitted store");
        };
        assert_eq!(entries.capacity(), 0);
        assert_eq!(queue.capacity(), 0);
        drop(admission);
        assert_eq!(storage, 23);
        if case == 1 {
            assert_eq!(work.consumed_work(), 3);
        }
    }
}

#[trace("FR-204-AC-45")]
fn matched_map_cancellation_precedes_replacement_or_removal<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    for remove in [false, true] {
        let work = WorkScope::new(scenario.scalar_limits());
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 0;
        let admission = Rc::new(RefCell::new(scenario.operations().admission(
            &mut meter,
            &mut storage,
            1 << 20,
            &cancel,
        )));
        let mut map = SourceMap::new(true);
        for key in 1..8 {
            map.insert_by(key, key, Some(&admission), &mut |left, right| {
                numeric_compare(Some(&admission), left, right)
            })
            .unwrap_or_else(unexpected);
        }
        let before = map.keys().copied().collect::<Vec<_>>();
        let mut compare = |left: &usize, right: &usize| {
            let order = numeric_compare(Some(&admission), left, right)?;
            if order.is_eq() {
                cancel.cancel(CancelCause::Deadline);
            }
            Ok(order)
        };
        let error = if remove {
            map.remove_by(&4, Some(&admission), &mut compare)
        } else {
            map.insert_by(4, 99, Some(&admission), &mut compare)
        }
        .unwrap_err();
        assert!(matches!(
            error,
            Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                CancelCause::Deadline
            )))
        ));
        assert_eq!(
            map.keys().copied().collect::<Vec<_>>(),
            before,
            "the located key and shifted entries are untouched after cancellation"
        );
        assert_eq!(map.get(&4), Some(&4), "the original matched value survives");
    }
}

use super::super::elapsed_region::long_run::{reserve_source_capacity, source_collection_work};
use fsl_replay_base::probability_certificate::document::vocabulary::{
    ProbabilityDocumentError, ProbabilityDocumentLimit,
};

#[implements("FR-204-AC-45")]
fn direct_compare<'a>(
    admission: &mut impl ProbabilityFunding<'a>,
    left: &u64,
    right: &u64,
) -> Result<Ordering, ProbabilityDocumentError> {
    source_collection_work(admission, Some(1))?;
    Ok(left.cmp(right))
}

#[implements("FR-204-AC-45")]
fn direct_insert<'a, V>(
    map: &mut SourceMap<u64, V>,
    key: u64,
    value: V,
    admission: &mut impl ProbabilityFunding<'a>,
) -> Result<Option<V>, ProbabilityDocumentError> {
    map.insert_by_with(
        key,
        value,
        admission,
        source_collection_work,
        reserve_source_capacity,
        direct_compare,
    )
}

#[trace("FR-204-AC-45")]
fn direct_context_map_keeps_sorted_replacement_removal_and_payload_moves<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let work = WorkScope::new(scenario.scalar_limits());
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 23;
    let mut admission = scenario
        .operations()
        .admission(&mut meter, &mut storage, 1 << 20, &cancel);
    let mut paid = SourceMap::new(true);
    let mut legacy = SourceMap::new(false);
    let mut pointers = BTreeMap::new();
    for key in [3_u64, 1, 2] {
        let value = vec![u8::try_from(key).unwrap(); 7];
        pointers.insert(key, value.as_ptr());
        assert_eq!(
            direct_insert(&mut paid, key, value, &mut admission).unwrap(),
            None
        );
        let before = work.consumed_work();
        direct_insert(
            &mut legacy,
            key,
            vec![u8::try_from(key).unwrap(); 7],
            &mut admission,
        )
        .unwrap();
        assert_eq!(
            work.consumed_work(),
            before,
            "legacy insertion stays unadmitted"
        );
    }
    assert_eq!(paid.keys().copied().collect::<Vec<_>>(), vec![1, 2, 3]);
    assert_eq!(paid, legacy);
    let replacement = vec![9_u8; 11];
    let replacement_ptr = replacement.as_ptr();
    let old = direct_insert(&mut paid, 2, replacement, &mut admission)
        .unwrap()
        .unwrap();
    assert_eq!(old.as_ptr(), pointers[&2]);
    assert_eq!(old, vec![2_u8; 7]);
    direct_insert(&mut legacy, 2, vec![9_u8; 11], &mut admission).unwrap();
    pointers.insert(2, replacement_ptr);
    assert_eq!(
        paid.get_by(&2, &mut |left, right| direct_compare(
            &mut admission,
            left,
            right
        ))
        .unwrap()
        .unwrap()
        .as_ptr(),
        replacement_ptr
    );
    for key in [2_u64, 1, 3] {
        let removed = paid
            .remove_by_with(&key, &mut admission, source_collection_work, direct_compare)
            .unwrap()
            .unwrap();
        assert_eq!(removed.as_ptr(), pointers[&key]);
        let before = work.consumed_work();
        let expected = legacy
            .remove_by_with(&key, &mut admission, source_collection_work, direct_compare)
            .unwrap()
            .unwrap();
        assert_eq!(removed, expected);
        assert_eq!(
            work.consumed_work(),
            before,
            "legacy removal ignores admitted callbacks"
        );
        assert_eq!(paid, legacy);
    }
    assert_eq!(
        paid.remove_by_with(&99, &mut admission, source_collection_work, direct_compare)
            .unwrap(),
        None
    );
    assert!(paid.is_empty());
}

#[trace("FR-204-AC-45")]
fn direct_context_map_exact_short_growth_and_storage_exhausted_removal_use_original_prefix<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let slot = u64::try_from(std::mem::size_of::<(u64, Rational)>()).unwrap();
    for short in [false, true] {
        let work = WorkScope::new(scenario.scalar_limits());
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let bound = 23 + slot - u64::from(short);
        let mut map = SourceMap::new(true);
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, bound, &cancel);
        let value = Rational::from_integer(Integer::from(3_u64));
        match (short, direct_insert(&mut map, 3, value, &mut admission)) {
            (false, Ok(None)) => {}
            (
                true,
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    bound: actual_bound,
                    actual,
                }),
            ) => {
                assert_eq!(actual_bound, bound);
                assert_eq!(actual, 23 + slot);
            }
            (_, other) => panic!("actual slot request changed: {other:?}"),
        }
        if !short {
            let SourceMap::Admitted(values) = &map else {
                unreachable!()
            };
            let capacity = values.capacity();
            assert_eq!(
                map.remove_by_with(&3, &mut admission, source_collection_work, direct_compare)
                    .unwrap(),
                Some(Rational::from_integer(Integer::from(3_u64)))
            );
            let SourceMap::Admitted(values) = &map else {
                unreachable!()
            };
            assert_eq!(
                values.capacity(),
                capacity,
                "removal never shrinks or requests storage"
            );
        }
        drop(admission);
        assert!(map.is_empty());
        assert_eq!(storage, if short { 23 } else { 23 + slot });
    }
}

#[trace("FR-204-AC-45")]
fn direct_context_remove_retains_first_work_shift_and_zero_shift_deadline_stops<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in 0..3 {
        let work = WorkScope::new(scenario.scalar_limits());
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let mut map = SourceMap::new(true);
        {
            let mut admission =
                scenario
                    .operations()
                    .admission(&mut meter, &mut storage, 1 << 20, &cancel);
            for key in [1_u64, 2, 3] {
                direct_insert(&mut map, key, key, &mut admission).unwrap();
            }
        }
        let before = map.keys().copied().collect::<Vec<_>>();
        let SourceMap::Admitted(values) = &map else {
            unreachable!()
        };
        let backing = (values.as_ptr(), values.capacity());
        let spent = storage;
        if case < 2 {
            let remaining = scenario.scalar_limits().work_units - work.consumed_work();
            work.meter()
                .charge(
                    Charge::new(ChargePoint::GraphEdge)
                        .work(Integer::from(remaining - u64::from(case == 1))),
                )
                .unwrap();
        }
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, spent, &cancel);
        let key = if case == 2 { 3 } else { 2 };
        let result = map.remove_by_with(
            &key,
            &mut admission,
            source_collection_work,
            |admission, left, right| {
                let order = direct_compare(admission, left, right)?;
                if case == 2 && order.is_eq() {
                    cancel.cancel(CancelCause::Deadline);
                    cancel.cancel(CancelCause::Requested);
                }
                Ok(order)
            },
        );
        match (case, result) {
            (0 | 1, Err(ProbabilityDocumentError::Accounting(error))) => {
                assert_eq!(error.limit_kind, LimitKind::WorkUnits);
            }
            (2, Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))) => {}
            (_, other) => panic!("original removal first stop changed: {other:?}"),
        }
        drop(admission);
        assert_eq!(map.keys().copied().collect::<Vec<_>>(), before);
        assert_eq!(map.get(&2), Some(&2));
        let SourceMap::Admitted(values) = &map else {
            unreachable!()
        };
        assert_eq!((values.as_ptr(), values.capacity()), backing);
        assert_eq!(storage, spent);
    }
}

#[trace("FR-204-AC-45")]
fn owned_map_consumption_moves_sorted_payloads_and_stops_at_original_callback_error<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for admitted in [false, true] {
        for stop in [false, true] {
            let work = WorkScope::new(scenario.scalar_limits());
            let cancel = Cancel::new();
            let mut meter = work.meter();
            let mut storage = 23;
            let mut admission =
                scenario
                    .operations()
                    .admission(&mut meter, &mut storage, 1 << 20, &cancel);
            let mut map = SourceMap::new(admitted);
            let mut pointers = BTreeMap::new();
            for key in [3_u64, 1, 2] {
                let value = vec![u8::try_from(key).unwrap(); 7];
                pointers.insert(key, value.as_ptr());
                direct_insert(&mut map, key, value, &mut admission).unwrap();
            }
            let before = work.consumed_work();
            let mut visited = Vec::new();
            let result = map.try_for_each_entry_with(
                &mut admission,
                |admission, key, value| -> Result<(), ProbabilityDocumentError> {
                    assert_eq!(value.as_ptr(), pointers[&key]);
                    visited.push(key);
                    if stop {
                        cancel.cancel(CancelCause::Deadline);
                        cancel.cancel(CancelCause::Requested);
                    }
                    source_collection_work(admission, Some(1))?;
                    assert_eq!(value, vec![u8::try_from(key).unwrap(); 7]);
                    Ok(())
                },
            );
            if stop {
                assert!(matches!(
                    result,
                    Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
                ));
                assert_eq!(
                    visited,
                    vec![1],
                    "no callback follows its original first error"
                );
                assert_eq!(work.consumed_work(), before);
            } else {
                result.unwrap();
                assert_eq!(visited, vec![1, 2, 3]);
                assert_eq!(
                    work.consumed_work(),
                    before + 3,
                    "only the actual caller callback charges visits"
                );
            }
        }
    }
}
