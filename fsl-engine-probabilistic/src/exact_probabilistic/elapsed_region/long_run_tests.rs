// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::elapsed_region::scenario_support::{
    limited, stop_cause, storage_bound, storage_needed,
};
use crate::exact_probabilistic::item::fixture;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::Cancel;
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use ix_trace_rs::{implements, trace};

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "general_actual_region_typing_precedes_endpoint_closure" => {
            general_actual_region_typing_precedes_endpoint_closure(scenario)
        }
        "general_actual_region_retains_the_callers_prior_storage_charge" => {
            general_actual_region_retains_the_callers_prior_storage_charge(scenario)
        }
        "general_law_closure_does_not_invent_a_simultaneous_guard" => {
            general_law_closure_does_not_invent_a_simultaneous_guard(scenario)
        }
        "general_law_closure_keeps_a_strict_free_winner_when_rounding_merges_delays" => {
            general_law_closure_keeps_a_strict_free_winner_when_rounding_merges_delays(scenario)
        }
        "general_native_law_closure_copies_actual_bounds_from_the_original_prefix" => {
            general_native_law_closure_copies_actual_bounds_from_the_original_prefix(scenario)
        }
        _ => return false,
    }
    true
}

#[implements("FR-196-AC-29", "FR-204-AC-45")]
fn close<'model, S: Scenario<'model>>(original: &Dbm, scenario: &mut S) -> Option<LawCell> {
    let item = fixture::shared(Cancel::new());
    let mut admission = scenario.operations().admission(item);
    close_law_cell(original, 64, &mut admission).expect("admitted cell arithmetic")
}

#[trace("FR-196-AC-29")]
fn general_actual_region_typing_precedes_endpoint_closure<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let source = Region::of(
        &[2, 2],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 2,
            },
        ],
    )
    .unwrap();
    let item = fixture::shared(Cancel::new());
    let mut admission = scenario.operations().admission(item);
    // Variables are 0, M-x, M-y, source-now=M=1, fire-now.
    let mut root = Dbm::universe(5);
    intersect_bound(&mut root, 3, 0, Bound::le(1.into()), 64, &mut admission).unwrap();
    intersect_bound(&mut root, 0, 3, Bound::le((-1).into()), 64, &mut admission).unwrap();
    intersect_bound(&mut root, 3, 4, Bound::le(0.into()), 64, &mut admission).unwrap();
    intersect_actual_region(
        &mut root,
        &source,
        3,
        &[Some(1), Some(2)],
        64,
        &mut admission,
    )
    .unwrap();
    assert!(!root.is_empty());
    let simultaneous =
        Region::of(&[2, 2], &[ClockPlace::Integer(1), ClockPlace::Integer(1)]).unwrap();
    let mut impossible = root.clone();
    intersect_actual_region(
        &mut impossible,
        &simultaneous,
        4,
        &[Some(1), Some(2)],
        64,
        &mut admission,
    )
    .unwrap();
    assert!(
        impossible.is_empty(),
        "a common closed corner is not a reachable actual region"
    );
    assert!(close_law_cell(&impossible, 64, &mut admission)
        .unwrap()
        .is_none());
    let first_boundary = Region::of(
        &[2, 2],
        &[
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Integer(1),
        ],
    )
    .unwrap();
    intersect_actual_region(
        &mut root,
        &first_boundary,
        4,
        &[Some(1), Some(2)],
        64,
        &mut admission,
    )
    .unwrap();
    assert!(
        !root.is_empty(),
        "the actual first clock boundary remains feasible"
    );
    assert!(close_law_cell(&root, 64, &mut admission).unwrap().is_some());
}

#[trace("FR-196-AC-29", "FR-204-AC-45")]
fn general_actual_region_retains_the_callers_prior_storage_charge<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let region = Region::of(&[2], &[ClockPlace::Integer(0)]).unwrap();
    // No storage is granted, so the region's own reservation is the first
    // growth refused.
    let item = limited(0, Cancel::new());
    let mut cell = Dbm::universe(2);
    let mut admission = scenario.operations().admission(item);
    assert!(matches!(
        intersect_actual_region(&mut cell, &region, 0, &[Some(1)], 64, &mut admission),
        Err(ref error) if storage_bound(error) == Some(0)
            && storage_needed(error).is_some_and(|needed| needed > 0)
    ));
    assert_eq!(item.storage().live(), 0);
    drop(admission);
    assert!(!cell.is_empty());
}

#[trace("FR-196-AC-29")]
fn general_law_closure_does_not_invent_a_simultaneous_guard<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    // p=M-x and q=M-y retain x<y as q-p<0. Requiring both
    // m-p=1 and m-q=1 contradicts that strict original relation.
    let mut cell = Dbm::universe(4);
    cell.constrain(2, 1, Bound::lt(0.into())).unwrap();
    for origin in [1, 2] {
        cell.constrain(3, origin, Bound::le(1.into())).unwrap();
        cell.constrain(origin, 3, Bound::le((-1).into())).unwrap();
    }
    assert!(cell.is_empty());
    assert!(
        close(&cell, scenario).is_none(),
        "an empty strict cell has no legal closure edge"
    );
}

#[trace("FR-196-AC-29")]
fn general_law_closure_keeps_a_strict_free_winner_when_rounding_merges_delays<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let mut cell = Dbm::universe(2);
    cell.constrain(0, 1, Bound::lt(0.into())).unwrap();
    cell.constrain(1, 0, Bound::lt(1.into())).unwrap();
    assert!(!cell.is_empty());
    let closed = close(&cell, scenario).expect("the original interval is nonempty");
    assert_eq!(closed.bounds.bound(1, 0).unwrap(), &Bound::le(1.into()));
    assert_eq!(closed.bounds.bound(0, 1).unwrap(), &Bound::le(0.into()));
}

#[trace("FR-196-AC-29", "FR-204-AC-45")]
fn general_native_law_closure_copies_actual_bounds_from_the_original_prefix<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let mut original = Dbm::universe(2);
    let large = (BigInt::from(1u8) << 200usize) + BigInt::from(17u8);
    original.constrain(1, 0, Bound::lt(large.clone())).unwrap();
    let expected = original
        .closed_nonempty(|_| Ok::<_, ()>(()))
        .unwrap()
        .unwrap();
    // One 201-bit bound is copied. The pinned native BigInt uses four
    // u64 digits on 64-bit targets and seven u32 digits otherwise.
    let limb_bytes: u64 = if cfg!(target_pointer_width = "64") {
        32
    } else {
        28
    };
    let matrix = (4 * std::mem::size_of::<Bound>()) as u64;
    let requested = matrix + limb_bytes;
    for scalar_bits in [256, 1 << 20] {
        let item = limited(requested, Cancel::new());
        let mut admission = scenario.operations().admission(item);
        let closed = close_law_cell(&original, scalar_bits, &mut admission)
            .unwrap()
            .unwrap();
        assert_eq!(closed.bounds, expected);
        assert_eq!(
            closed.bounds.bound(1, 0).unwrap(),
            &Bound::le(large.clone())
        );
        assert_eq!(
            item.storage().live(),
            requested,
            "an unused scalar ceiling is not allocated storage"
        );
        drop(admission);
    }
    let item = limited(requested - 1, Cancel::new());
    let mut admission = scenario.operations().admission(item);
    assert!(matches!(close_law_cell(&original, 256, &mut admission),
        Err(ref error)
        if storage_bound(error) == Some(requested - 1) && storage_needed(error) == Some(requested)));
    assert_eq!(
        item.storage().live(),
        matrix,
        "denying the bound copy retains the matrix's consumed prefix"
    );
    drop(admission);
    let item = limited(0, Cancel::new());
    item.cancel().cancel(filament_exact::CancelCause::Deadline);
    let mut admission = scenario.operations().admission(item);
    assert!(matches!(
        close_law_cell(&original, 256, &mut admission),
        Err(ref error) if stop_cause(error) == Some(StopCause::Deadline)
    ));
}
