// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private producer assertions supplied with genuine upper-owned native operations.

use super::*;
use crate::exact_probabilistic::elapsed_region::scenario_support::{
    limited, stop_cause, storage_bound,
};
use crate::exact_probabilistic::item::fixture;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;

type Admission<'a, O> = <O as ProbabilityOperations>::Admission<'a>;
type NativeKey<A> =
    fn(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

fn insert<'fund, A: FundedProbability<'fund>>(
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
    let item = fixture::shared(Cancel::new());
    let mut indices = SourceSet::new(true);
    {
        let mut admission = scenario.operations().admission(item);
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
    {
        let mut admission = scenario.operations().admission(item);
        let before = item.storage().live();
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
        assert_eq!(
            item.storage().live(),
            before,
            "duplicate and borrowed queries request no new backing storage"
        );
    }
    let SourceMap::Admitted(records) = &indices else {
        unreachable!();
    };
    assert_eq!((records.as_ptr(), records.capacity()), (pointer, capacity));
    assert_eq!(indices.keys().copied().collect::<Vec<_>>(), vec![2, 5, 9]);
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
fn edge_index_set_growth_denies_before_mutation_without_refunding_prefix<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let item = fixture::shared(Cancel::new());
    let mut indices = SourceSet::new(true);
    {
        let mut admission = scenario.operations().admission(item);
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
    // The growth is funded by an item whose storage holds one element and no
    // more: the doubling a full set needs exceeds it.
    let bound = u64::try_from(std::mem::size_of::<(usize, ())>()).unwrap();
    let limited = limited(bound, Cancel::new());
    let before = limited.storage().live();
    let mut admission = scenario.operations().admission(limited);
    assert!(matches!(insert(&mut indices, capacity, &mut admission),
            Err(Error::Document(ref error)) if storage_bound(error) == Some(bound)));
    assert_eq!(limited.storage().live(), before);
    drop(admission);
    let SourceMap::Admitted(records) = &indices else {
        unreachable!();
    };
    assert_eq!((records.as_ptr(), records.capacity()), (pointer, capacity));
    assert_eq!(indices.keys().copied().collect::<Vec<_>>(), before_keys);
}

#[trace("FR-196-AC-30", "FR-204-AC-45")]
fn edge_index_set_preserves_concrete_owner_first_work_storage_and_deadline_causes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in 0..2 {
        // Storage is exhausted in every case; cancel precedes reserve.
        let item = limited(17, Cancel::new());
        let _exhausted = item
            .storage()
            .reserve(item.storage().bound() - item.storage().live())
            .expect("the free bytes reserve");
        if case == 1 {
            item.cancel().cancel(CancelCause::Deadline);
            item.cancel().cancel(CancelCause::Requested);
        }
        let before = item.storage().live();
        let mut admission = scenario.operations().admission(item);
        let mut indices = SourceSet::new(true);
        match (case, insert(&mut indices, 7, &mut admission)) {
            (0, Err(Error::Document(ref error))) if storage_bound(error) == Some(17) => {}
            (1, Err(Error::Document(ref error)))
                if stop_cause(error) == Some(fsl_foundation::stop_record::StopCause::Deadline) => {}
            (_, other) => std::panic::panic_any(other),
        }
        let SourceMap::Admitted(records) = &indices else {
            unreachable!();
        };
        assert_eq!((records.len(), records.capacity()), (0, 0));
        assert_eq!(item.storage().live(), before);
        drop(admission);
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
