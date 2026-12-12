// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use fsl_replay_base::limits::AccountingLimits;
use ix_trace_rs::trace;

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "source_region_coarsening_orders_residues_before_native_fraction_classes" => {
            source_region_coarsening_orders_residues_before_native_fraction_classes(scenario)
        }
        "source_region_coarsening_refuses_an_old_saturated_interval_crossing_source_boundaries" => {
            source_region_coarsening_refuses_an_old_saturated_interval_crossing_source_boundaries(
                scenario,
            )
        }
        _ => return false,
    }
    true
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
fn source_region_coarsening_orders_residues_before_native_fraction_classes<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let region = Region::of(
        &[7; 5],
        &[
            ClockPlace::Integer(1),
            ClockPlace::Open {
                integer: 1,
                class: 1,
            },
            ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            ClockPlace::Integer(2),
            ClockPlace::Saturated,
        ],
    )
    .unwrap();
    let cancel = Cancel::new();
    let mut meter = filament_exact::Meter::new(AccountingLimits::default().0);
    let mut storage = 0;
    let mut admission =
        scenario
            .operations()
            .admission(&mut meter, &mut storage, u64::MAX, &cancel);
    let clocks = coarsen(&region, &[4; 5], 2, &mut admission)
        .unwrap()
        .unwrap();
    assert_eq!(
        clocks.iter().map(|clock| clock.place).collect::<Vec<_>>(),
        vec![
            ClockPlace::Open {
                integer: 0,
                class: 2
            },
            ClockPlace::Open {
                integer: 0,
                class: 3
            },
            ClockPlace::Open {
                integer: 0,
                class: 1
            },
            ClockPlace::Integer(1),
            ClockPlace::Saturated,
        ]
    );
}

#[trace("FR-204-AC-44", "FR-204-AC-45")]
fn source_region_coarsening_refuses_an_old_saturated_interval_crossing_source_boundaries<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let region = Region::of(&[5], &[ClockPlace::Saturated]).unwrap();
    let cancel = Cancel::new();
    let mut meter = filament_exact::Meter::new(AccountingLimits::default().0);
    let mut storage = 0;
    let mut admission =
        scenario
            .operations()
            .admission(&mut meter, &mut storage, u64::MAX, &cancel);
    assert!(
        coarsen(&region, &[4], 2, &mut admission).unwrap().is_none(),
        "native x>4 spans source x/2<3 and x/2>3, so it has no single source place"
    );
    drop(admission);
    assert_eq!(
        storage, 0,
        "an unproved containment allocates no mapped geometry"
    );
}
