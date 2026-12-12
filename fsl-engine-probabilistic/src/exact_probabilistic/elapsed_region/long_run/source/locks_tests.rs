// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
use ix_trace_rs::trace;

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "funded_lock_projection_exact_and_short_storage_keep_original_prefix_and_shape" => {
            funded_lock_projection_exact_and_short_storage_keep_original_prefix_and_shape(scenario)
        }
        "funded_lock_projection_first_work_and_deadline_precede_storage" => {
            funded_lock_projection_first_work_and_deadline_precede_storage(scenario)
        }
        "funded_lock_projection_initialization_and_partition_stops_keep_spent_storage" => {
            funded_lock_projection_initialization_and_partition_stops_keep_spent_storage(scenario)
        }
        "original_partition_visit_preserves_late_deadline_and_spent_output" => {
            original_partition_visit_preserves_late_deadline_and_spent_output(scenario)
        }
        "native_fire_lock_scan_keeps_complete_commit_shape_and_exact_zero_test" => {
            native_fire_lock_scan_keeps_complete_commit_shape_and_exact_zero_test(scenario)
        }
        _ => return false,
    }
    true
}

fn mixed_region() -> Region {
    Region::of(
        &[4, 4, 4, 4],
        &[
            ClockPlace::Open {
                integer: 1,
                class: 2,
            },
            ClockPlace::Integer(3),
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Saturated,
        ],
    )
    .unwrap()
}

#[trace("FR-204-AC-45")]
fn funded_lock_projection_exact_and_short_storage_keep_original_prefix_and_shape<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let region = mixed_region();
    let before = region.clone();
    let prefix = 23;
    let bytes = u64::try_from(4 * std::mem::size_of::<ClockPlace>()).unwrap();
    for short in [false, true] {
        let work = WorkScope::new(scenario.scalar_limits());
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = prefix;
        let bound = prefix + bytes - u64::from(short);
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, bound, &cancel);
        match (short, lock_places(&region, &mut admission)) {
            (false, Ok(places)) => assert_eq!(
                places,
                vec![
                    ClockPlace::Open {
                        integer: 1,
                        class: 2
                    },
                    ClockPlace::Integer(3),
                    ClockPlace::Open {
                        integer: 0,
                        class: 1
                    },
                    ClockPlace::Saturated,
                ]
            ),
            (
                true,
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    bound: actual_bound,
                    actual,
                }),
            ) => {
                assert_eq!(actual_bound, bound);
                assert_eq!(actual, prefix + bytes);
            }
            (_, other) => panic!("native projection storage disposition changed: {other:?}"),
        }
        drop(admission);
        assert_eq!(storage, if short { prefix } else { prefix + bytes });
        assert_eq!(region, before);
    }
}

#[trace("FR-204-AC-45")]
fn funded_lock_projection_first_work_and_deadline_precede_storage<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let region = mixed_region();
    let before = region.clone();
    for deadline in [false, true] {
        let mut limits = scenario.scalar_limits();
        limits.work_units = 3;
        let work = WorkScope::new(limits);
        if !deadline {
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
                .unwrap();
        }
        let cancel = Cancel::new();
        if deadline {
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
        }
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission = scenario
            .operations()
            .admission(&mut meter, &mut storage, 23, &cancel);
        match (deadline, lock_places(&region, &mut admission)) {
            (false, Err(ProbabilityDocumentError::Accounting(error))) => {
                assert_eq!(error.limit_kind, LimitKind::WorkUnits);
            }
            (true, Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))) => {}
            (_, other) => panic!("native work/cancel priority changed: {other:?}"),
        }
        drop(admission);
        assert_eq!(storage, 23, "no output backing storage was admitted");
        assert_eq!(work.consumed_work(), if deadline { 0 } else { 3 });
        assert_eq!(region, before);
    }
}

#[trace("FR-204-AC-45")]
fn funded_lock_projection_initialization_and_partition_stops_keep_spent_storage<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let region = mixed_region();
    let before = region.clone();
    let bytes = u64::try_from(4 * std::mem::size_of::<ClockPlace>()).unwrap();
    // One integer member, then two open classes with one member each.
    // Every shortened prefix stops before one of those five native visits.
    for available in [
        1 + bytes,
        1 + bytes + 4,
        1 + bytes + 5,
        1 + bytes + 6,
        1 + bytes + 7,
        1 + bytes + 8,
    ] {
        let mut limits = scenario.scalar_limits();
        // Original capacity owner: record work, then requested-byte work.
        // The count work is admitted before resize; partition visits follow.
        limits.work_units = available;
        let work = WorkScope::new(limits);
        let cancel = Cancel::new();
        let mut meter = work.meter();
        let mut storage = 23;
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, 23 + bytes, &cancel);
        assert!(matches!(lock_places(&region, &mut admission),
            Err(ProbabilityDocumentError::Accounting(error))
                if error.limit_kind == LimitKind::WorkUnits));
        drop(admission);
        assert_eq!(
            storage,
            23 + bytes,
            "local Vec drop never refunds the original prefix"
        );
        assert_eq!(work.consumed_work(), limits.work_units);
        assert_eq!(
            region, before,
            "no partial projection mutates the source region"
        );
    }
}

#[trace("FR-204-AC-45")]
fn original_partition_visit_preserves_late_deadline_and_spent_output<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let region = mixed_region();
    let before = region.clone();
    let work = WorkScope::new(scenario.scalar_limits());
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 23;
    let bytes = u64::try_from(4 * std::mem::size_of::<ClockPlace>()).unwrap();
    let mut admission =
        scenario
            .operations()
            .admission(&mut meter, &mut storage, 23 + bytes, &cancel);
    let mut output = Vec::new();
    reserve_capacity(&mut admission, &mut output, 4).unwrap();
    collection_work(&mut admission, Some(4)).unwrap();
    output.resize(4, ClockPlace::Saturated);
    let spent_work = work.consumed_work();
    let result = region.places_with(
        &mut admission,
        |_, count, seed| {
            assert_eq!(count, output.len());
            assert!(output.iter().all(|place| *place == seed));
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
            Ok(output)
        },
        |admission| collection_work(admission, Some(1)),
    );
    assert!(matches!(
        result,
        Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
    ));
    drop(admission);
    assert_eq!(storage, 23 + bytes);
    assert_eq!(
        work.consumed_work(),
        spent_work,
        "the denied visit charges no later work"
    );
    assert_eq!(region, before);
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
fn native_fire_lock_scan_keeps_complete_commit_shape_and_exact_zero_test<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for (index, (guard, zero_time)) in [
        ("self.x = 0 ms", true),
        ("self.x = 1 ms", false),
        ("self.x > 0 ms and self.x < 1 ms", false),
    ]
    .into_iter()
    .enumerate()
    {
        let (request, claim, reference) = scenario.fixture(index);
        let reference = reference.expect("the original native fixture reference");
        let cancel = Cancel::new();
        let work = WorkScope::new(scenario.scalar_limits());
        let system = ModelSystem::new_probability_worker(request, work.clone(), &cancel).unwrap();
        let timed = TimedSystem::new(&system, "M").unwrap();
        let instance = system
            .claim_bindings(&claim.over().unwrap().1)
            .unwrap()
            .into_instances()
            .pop()
            .unwrap();
        let limits = ProbabilityDocumentLimits::for_exact(
            &crate::exact_probabilistic::ExactProbLimits::default(),
            system.meter_limits(),
        );
        let mut meter = work.meter().with_cancel(cancel.clone());
        let mut storage = 23;
        let mut admission = scenario.operations().admission(
            &mut meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        let grid = super::super::super::grid::derive(
            &timed,
            claim,
            &crate::exact_probabilistic::ExactProbLimits::default(),
            &cancel,
            &mut admission,
        )
        .unwrap();
        let source = every_free_native(
            Subject {
                timed: &timed,
                claim,
                instance: Some(instance),
                binding: Some(&reference),
                activation: None,
                grid: &grid,
            },
            limits,
            &cancel,
            admission,
        )
        .expect("native complete free source including the original lock scan");
        assert!(
            source.dead.is_empty(),
            "the original native loops are fully qualified"
        );
        let mut fires = 0;
        let mut admission = scenario.operations().admission(
            &mut meter,
            &mut storage,
            limits.storage_bytes,
            &cancel,
        );
        for (at, position) in source.positions.iter().enumerate() {
            if !matches!(position.control, GeneralLongRunControl::Fire { .. }) {
                continue;
            }
            fires += 1;
            let places = lock_places(&position.geometry.region, &mut admission).unwrap();
            assert_eq!(
                places.len(),
                position.geometry.live.len() + 1,
                "real Fire keeps the full live family followed by COMMIT"
            );
            assert_eq!(places.last() == Some(&ClockPlace::Integer(0)), zero_time);
            if guard.contains('>') {
                assert_eq!(position.geometry.region.caps().last(), Some(&1));
                assert_eq!(
                    places.as_slice(),
                    &[
                        ClockPlace::Open {
                            integer: 0,
                            class: 1
                        },
                        ClockPlace::Saturated,
                    ],
                    "the strict physical clock is open while cap-one COMMIT is saturated"
                );
                assert_eq!(
                    position.geometry.corner.last(),
                    Some(&0),
                    "the clipped zero corner does not prove a zero-duration race"
                );
            }
            assert_eq!(
                source
                    .product
                    .decided
                    .iter()
                    .any(|(state, _)| state.index() == at),
                zero_time,
                "only the genuine zero-duration cycle is marked locked"
            );
        }
        assert!(
            fires > 0,
            "native owner actually generated a completed Fire law"
        );
        assert_eq!(source.product.decided.is_empty(), !zero_time);
    }
}
