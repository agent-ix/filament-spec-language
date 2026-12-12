// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private producer assertions supplied with genuine upper-owned native operations.

use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::{CancelCause, Charge, ChargePoint, LimitKind, WorkScope};
use ix_trace_rs::trace;

type Admission<'a, O> = <O as ProbabilityOperations>::Admission<'a>;
type NativeKey<A> =
    fn(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

fn insert<'fund, A: ProbabilityFunding<'fund>>(
    indices: &mut SourceSet<usize>,
    index: usize,
    admission: &mut A,
) -> Result<Option<()>, Error> {
    indices.insert_by_with(
        index,
        (),
        admission,
        Builder::<A, NativeKey<A>>::collection_work,
        Builder::<A, NativeKey<A>>::reserve_capacity,
        |admission, left, right| {
            Builder::<A, NativeKey<A>>::collection_work(admission, Some(1))?;
            Ok(left.cmp(right))
        },
    )
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
fn edge_index_set_orders_deduplicates_and_queries_through_original_admission<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let work = WorkScope::new(scenario.scalar_limits());
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 23;
    let mut indices = SourceSet::new(true);
    {
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, 1 << 20, &cancel);
        for index in [9, 2, 5] {
            assert_eq!(insert(&mut indices, index, &mut admission).unwrap(), None);
        }
    }
    assert_eq!(indices.keys().copied().collect::<Vec<_>>(), vec![2, 5, 9]);
    let SourceMap::Admitted(records) = &indices else {
        panic!("the producer index set uses original admitted storage");
    };
    let pointer = records.as_ptr();
    let capacity = records.capacity();
    let before = storage;
    let spent = work.consumed_work();
    {
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, before, &cancel);
        assert_eq!(insert(&mut indices, 5, &mut admission).unwrap(), Some(()));
        assert!(indices
            .get_by(&9, &mut |left, right| {
                Builder::<
                            Admission<'_, S::Operations>,
                            NativeKey<Admission<'_, S::Operations>>,
                        >::collection_work(&mut admission, Some(1))?;
                Ok::<_, Error>(left.cmp(right))
            })
            .unwrap()
            .is_some());
        assert!(indices
            .get_by(&4, &mut |left, right| {
                Builder::<
                            Admission<'_, S::Operations>,
                            NativeKey<Admission<'_, S::Operations>>,
                        >::collection_work(&mut admission, Some(1))?;
                Ok::<_, Error>(left.cmp(right))
            })
            .unwrap()
            .is_none());
    }
    let SourceMap::Admitted(records) = &indices else {
        unreachable!();
    };
    assert_eq!((records.as_ptr(), records.capacity()), (pointer, capacity));
    assert_eq!(indices.keys().copied().collect::<Vec<_>>(), vec![2, 5, 9]);
    assert_eq!(
        storage, before,
        "duplicate and borrowed queries request no new backing storage"
    );
    assert!(
        work.consumed_work() > spent,
        "the actual caller pays native comparisons/replacement"
    );
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
fn edge_index_set_growth_denies_before_mutation_without_refunding_prefix<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let work = WorkScope::new(scenario.scalar_limits());
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 17;
    let mut indices = SourceSet::new(true);
    {
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, 1 << 20, &cancel);
        insert(&mut indices, 0, &mut admission).unwrap();
        loop {
            let SourceMap::Admitted(records) = &indices else {
                unreachable!();
            };
            if records.len() == records.capacity() {
                break;
            }
            let next = records.len();
            insert(&mut indices, next, &mut admission).unwrap();
        }
    }
    let SourceMap::Admitted(records) = &indices else {
        unreachable!();
    };
    let before_keys = indices.keys().copied().collect::<Vec<_>>();
    let (pointer, capacity) = (records.as_ptr(), records.capacity());
    let before = storage;
    let bound = before + u64::try_from(std::mem::size_of::<(usize, ())>()).unwrap();
    let mut admission = scenario
        .operations()
        .admission(&mut meter, &mut storage, bound, &cancel);
    assert!(matches!(insert(&mut indices, capacity, &mut admission),
            Err(Error::Document(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes, bound: actual, ..
            })) if actual == bound));
    drop(admission);
    let SourceMap::Admitted(records) = &indices else {
        unreachable!();
    };
    assert_eq!((records.as_ptr(), records.capacity()), (pointer, capacity));
    assert_eq!(indices.keys().copied().collect::<Vec<_>>(), before_keys);
    assert_eq!(storage, before);
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
fn edge_index_set_preserves_concrete_owner_first_work_storage_and_deadline_causes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in 0..3 {
        let mut limits = scenario.scalar_limits();
        if case == 1 {
            limits.work_units = 3;
        }
        let work = WorkScope::new(limits);
        if case == 1 {
            work.meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(3_u64)))
                .unwrap();
        }
        let cancel = Cancel::new();
        if case == 2 {
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
        }
        let mut meter = work.meter();
        let mut storage = 17;
        // Storage is exhausted in every case; native work/cancel precedes reserve.
        let mut admission = scenario
            .operations()
            .admission(&mut meter, &mut storage, 17, &cancel);
        let mut indices = SourceSet::new(true);
        match (case, insert(&mut indices, 7, &mut admission)) {
            (
                0,
                Err(Error::Document(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    bound: 17,
                    ..
                })),
            ) => {}
            (1, Err(Error::Document(ProbabilityDocumentError::Accounting(error)))) => {
                assert_eq!(error.limit_kind, LimitKind::WorkUnits)
            }
            (
                2,
                Err(Error::Document(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))),
            ) => {}
            (_, other) => panic!("native first cause changed: {other:?}"),
        }
        let SourceMap::Admitted(records) = &indices else {
            unreachable!();
        };
        assert_eq!((records.len(), records.capacity()), (0, 0));
        drop(admission);
        assert_eq!(storage, 17);
        if case == 1 {
            assert_eq!(work.consumed_work(), 3);
        }
    }
}
pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "edge_index_set_orders_deduplicates_and_queries_through_original_admission" => {
            edge_index_set_orders_deduplicates_and_queries_through_original_admission(scenario)
        }
        "edge_index_set_growth_denies_before_mutation_without_refunding_prefix" => {
            edge_index_set_growth_denies_before_mutation_without_refunding_prefix(scenario)
        }
        "edge_index_set_preserves_concrete_owner_first_work_storage_and_deadline_causes" => {
            edge_index_set_preserves_concrete_owner_first_work_storage_and_deadline_causes(scenario)
        }
        _ => return false,
    }
    true
}
