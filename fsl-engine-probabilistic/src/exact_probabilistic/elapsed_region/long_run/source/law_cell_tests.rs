// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::Cancel;
use fsl_replay_base::probability_certificate::region_key::types::ClockPlace;
use ix_trace_rs::trace;

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    if name != "general_native_proposal_relation_does_not_allocate_its_configured_scalar_ceiling" {
        return false;
    }
    general_native_proposal_relation_does_not_allocate_its_configured_scalar_ceiling(scenario);
    true
}

#[trace("FR-204-AC-10", "FR-204-AC-45")]
fn general_native_proposal_relation_does_not_allocate_its_configured_scalar_ceiling<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let ready = Geometry {
        live: vec![0],
        region: Region::of(&[2], &[ClockPlace::Integer(0)]).unwrap(),
        corner: vec![0],
    };
    let windows = [Region::of(&[2], &[ClockPlace::Integer(1)]).unwrap()];
    let mut retained = None;
    for scalar_bits in [64, 1 << 20] {
        let cancel = Cancel::new();
        let mut meter = crate::exact_probabilistic::unbounded::default_refinement_meter(&cancel);
        let mut storage = 91;
        let mut admission =
            scenario
                .operations()
                .admission(&mut meter, &mut storage, 4096, &cancel);
        assert!(!has_distinct_proposals(&ready, &windows, scalar_bits, &mut admission).unwrap());
        drop(admission);
        if let Some(previous) = retained {
            assert_eq!(storage, previous);
        }
        retained = Some(storage);
    }
}
