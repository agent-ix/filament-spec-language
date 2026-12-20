// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::item::fixture;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use crate::exact_probabilistic::ProductStop;
use filament_exact::CancelCause;
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::{implements, trace};

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "admitted_scc_and_backwards_preserve_exact_components_and_positive_paths" => {
            admitted_scc_and_backwards_preserve_exact_components_and_positive_paths(scenario)
        }
        "restricted_walk_keeps_its_polls_charges_and_refusal_points" => {
            restricted_walk_keeps_its_polls_charges_and_refusal_points(scenario)
        }
        "admitted_large_reverse_component_sorts_within_original_work_ceiling" => {
            admitted_large_reverse_component_sorts_within_original_work_ceiling(scenario)
        }
        "admitted_traversal_retains_spent_storage_and_false_mask_cancellation" => {
            admitted_traversal_retains_spent_storage_and_false_mask_cancellation(scenario)
        }
        _ => return false,
    }
    true
}

#[trace("FR-204-AC-45")]
fn admitted_scc_and_backwards_preserve_exact_components_and_positive_paths<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let adjacency = vec![vec![1], vec![0, 2], vec![2], vec![4], vec![], vec![5]];
    let domain = (0..adjacency.len()).collect();
    let legacy = components(&adjacency, &domain, &mut || Ok(())).unwrap();
    let item = fixture::item();
    let mut storage = 17;
    let admission = Rc::new(RefCell::new(scenario.operations().admission(
        &item,
        &mut storage,
        1 << 20,
    )));
    let mut poll = || traversal_work(Some(&admission), Some(1));
    let paid = components_in(
        &adjacency,
        0..adjacency.len(),
        &mut |_| true,
        &mut poll,
        Some(&admission),
    )
    .unwrap();
    assert_eq!(
        paid, legacy,
        "canonical SCC contents and order use the same walk"
    );
    let mut normalized = paid;
    normalized.sort();
    assert_eq!(
        normalized,
        vec![vec![0, 1], vec![2], vec![3], vec![4], vec![5]]
    );
    let reached = backwards_in(
        &adjacency,
        0..adjacency.len(),
        &mut |state| state == 2,
        &mut poll,
        Some(&admission),
    )
    .unwrap();
    assert_eq!(
        reached,
        vec![true, true, true, false, false, false],
        "the full positive path 0→1→2 is retained; unrelated cycles are not target predecessors"
    );
    let targets = [2].into_iter().collect();
    assert_eq!(
        backwards(&adjacency, &targets, &mut || Ok(())).unwrap(),
        [0, 1, 2].into_iter().collect()
    );
    drop(admission);
    assert!(storage > 17);
}

/// A walk restricted to the members that leave out node 4 yields the same
/// components with and without admission, and a storage bound too small for
/// its allocations refuses with the caller's bound.
#[implements("FR-204-AC-45")]
fn restricted_walk<'model, S: Scenario<'model>>(
    admitted: bool,
    storage_bytes: u64,
    scenario: &mut S,
) -> Result<Vec<Vec<usize>>, ProductRefusal> {
    let adjacency = vec![
        vec![1, 4],
        vec![2],
        vec![0, 3, 3],
        vec![5],
        vec![0],
        vec![3, 5, 4],
    ];
    let item = fixture::item();
    let mut storage = 0;
    let admission = admitted.then(|| {
        Rc::new(RefCell::new(scenario.operations().admission(
            &item,
            &mut storage,
            storage_bytes,
        )))
    });
    components_in(
        &adjacency,
        [0, 1, 2, 3, 5].into_iter(),
        &mut |state| state != 4,
        &mut || traversal_work(admission.as_ref(), Some(1)),
        admission.as_ref(),
    )
}

#[trace("FR-204-AC-45")]
fn restricted_walk_keeps_its_polls_charges_and_refusal_points<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let components = vec![vec![0, 1, 2], vec![3, 5]];
    assert_eq!(
        restricted_walk(false, u64::MAX, scenario).unwrap(),
        components
    );
    assert_eq!(
        restricted_walk(true, u64::MAX, scenario).unwrap(),
        components
    );
    assert!(matches!(
        restricted_walk(true, 0, scenario),
        Err(ProductRefusal::Stopped(ProductStop::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: 0,
        }))
    ));
}

#[trace("FR-204-AC-45")]
fn admitted_large_reverse_component_sorts_within_original_work_ceiling<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let count = 128;
    let adjacency = (0..count)
        .map(|state| vec![(state + 1) % count])
        .collect::<Vec<_>>();
    let item = fixture::item();
    let mut storage = 0;
    let admission = Rc::new(RefCell::new(scenario.operations().admission(
        &item,
        &mut storage,
        1 << 20,
    )));
    let result = components_in(
        &adjacency,
        0..count,
        &mut |_| true,
        &mut || traversal_work(Some(&admission), Some(1)),
        Some(&admission),
    )
    .unwrap();
    assert_eq!(
        result,
        vec![(0..count).collect::<Vec<_>>()],
        "the reverse DFS order is sorted without quadratic insertion shifts"
    );
}

#[trace("FR-204-AC-45")]
fn admitted_traversal_retains_spent_storage_and_false_mask_cancellation<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let adjacency = vec![Vec::new(); 8];
    let item = fixture::item();
    let mut storage = 23;
    let admission = Rc::new(RefCell::new(scenario.operations().admission(
        &item,
        &mut storage,
        23,
    )));
    let error = components_in(
        &adjacency,
        0..8,
        &mut |_| true,
        &mut || Ok(()),
        Some(&admission),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        ProductRefusal::Stopped(ProductStop::Limit {
            limit: ModelCheckLimit::CertificateMaxWorkingBytes,
            value: 23,
        })
    ));
    drop(admission);
    assert_eq!(
        storage, 23,
        "the first traversal allocation uses the spent original prefix"
    );

    let admission = Rc::new(RefCell::new(scenario.operations().admission(
        &item,
        &mut storage,
        1 << 20,
    )));
    let mut visited = 0;
    let error = backwards_in(
        &adjacency,
        0..8,
        &mut |_| {
            visited += 1;
            item.cancel().cancel(CancelCause::Deadline);
            false
        },
        &mut || traversal_work(Some(&admission), Some(1)),
        Some(&admission),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        ProductRefusal::Stopped(ProductStop::Record(record))
            if record.cause == StopCause::from(CancelCause::Deadline)
    ));
    assert_eq!(
        visited, 1,
        "false target-mask entries cannot bypass original cancellation"
    );
}
