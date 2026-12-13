// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use crate::exact_probabilistic::ProductStop;
use filament_exact::{CancelCause, Charge, ChargePoint, Integer};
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
    let work = WorkScope::new(scenario.scalar_limits());
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 17;
    let admission = Rc::new(RefCell::new(scenario.operations().admission(
        &mut meter,
        &mut storage,
        1 << 20,
        &cancel,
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
    assert!(storage > 17 && work.consumed_work() > 0);
}

/// One walk of `components_in` over the members of a six-node graph that
/// leave out node 4, under a work ceiling and a storage ceiling: the
/// result, the work already consumed at each poll, and the work and
/// storage consumed at the end.
#[implements("FR-204-AC-45")]
fn restricted_walk<'model, S: Scenario<'model>>(
    admitted: bool,
    work_units: u64,
    storage_bytes: u64,
    scenario: &mut S,
) -> (String, Vec<u64>, u64, u64) {
    let adjacency = vec![
        vec![1, 4],
        vec![2],
        vec![0, 3, 3],
        vec![5],
        vec![0],
        vec![3, 5, 4],
    ];
    let mut scalar = scenario.scalar_limits();
    scalar.work_units = work_units;
    let work = WorkScope::new(scalar);
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 0;
    let admission = admitted.then(|| {
        Rc::new(RefCell::new(scenario.operations().admission(
            &mut meter,
            &mut storage,
            storage_bytes,
            &cancel,
        )))
    });
    let mut polls = Vec::new();
    let result = components_in(
        &adjacency,
        [0, 1, 2, 3, 5].into_iter(),
        &mut |state| state != 4,
        &mut || {
            polls.push(work.consumed_work());
            traversal_work(admission.as_ref(), Some(1))
        },
        admission.as_ref(),
    );
    let result = format!("{result:?}");
    drop(admission);
    (result, polls, work.consumed_work(), storage)
}

/// FNV-1a, so a long record of a walk is one literal.
fn digest(record: &str) -> u64 {
    record.bytes().fold(0xcbf2_9ce4_8422_2325, |hash, byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3)
    })
}

/// The restricted walk's components, polls, charges and first refusal at
/// every work and storage ceiling, recorded as literals.
#[trace("FR-204-AC-45")]
fn restricted_walk_keeps_its_polls_charges_and_refusal_points<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let components = "Ok([[0, 1, 2], [3, 5]])";
    let (result, polls, work, storage) = restricted_walk(false, u64::MAX, u64::MAX, scenario);
    assert_eq!(result, components);
    let unadmitted = (polls.len(), work, storage);

    let (result, polls, work, storage) = restricted_walk(true, u64::MAX, u64::MAX, scenario);
    assert_eq!(result, components);
    let admitted = (polls.len(), work, storage, digest(&format!("{polls:?}")));
    let by_work = (0..=work)
        .map(|ceiling| format!("{:?};", restricted_walk(true, ceiling, u64::MAX, scenario)))
        .collect::<String>();
    let by_storage = (0..=storage)
        .map(|ceiling| format!("{:?};", restricted_walk(true, u64::MAX, ceiling, scenario)))
        .collect::<String>();
    assert_eq!(
        (unadmitted, admitted, digest(&by_work), digest(&by_storage)),
        (
            (35, 0, 0),
            (53, 901, 782, 16_399_501_146_757_293_615),
            15_439_563_752_010_771_003,
            8_231_304_821_732_047_257
        )
    );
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
    let mut scalar = scenario.scalar_limits();
    scalar.work_units = 30_000;
    let work = WorkScope::new(scalar);
    work.meter()
        .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(17_u64)))
        .unwrap();
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 0;
    let admission = Rc::new(RefCell::new(scenario.operations().admission(
        &mut meter,
        &mut storage,
        1 << 20,
        &cancel,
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
    assert!(work.consumed_work() > 17 && work.consumed_work() <= scalar.work_units);
}

#[trace("FR-204-AC-45")]
fn admitted_traversal_retains_spent_storage_and_false_mask_cancellation<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let adjacency = vec![Vec::new(); 8];
    let work = WorkScope::new(scenario.scalar_limits());
    let cancel = Cancel::new();
    let mut meter = work.meter();
    let mut storage = 23;
    let admission = Rc::new(RefCell::new(scenario.operations().admission(
        &mut meter,
        &mut storage,
        23,
        &cancel,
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
        &mut meter,
        &mut storage,
        1 << 20,
        &cancel,
    )));
    let mut visited = 0;
    let error = backwards_in(
        &adjacency,
        0..8,
        &mut |_| {
            visited += 1;
            cancel.cancel(CancelCause::Deadline);
            false
        },
        &mut || traversal_work(Some(&admission), Some(1)),
        Some(&admission),
    )
    .unwrap_err();
    assert!(matches!(
        error,
        ProductRefusal::Stopped(ProductStop::Cancelled(CancelCause::Deadline))
    ));
    assert_eq!(
        visited, 1,
        "false target-mask entries cannot bypass original cancellation"
    );
}
