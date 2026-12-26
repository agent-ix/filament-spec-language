// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 4: clause execution over compiled units.

#![forbid(unsafe_code)]

pub mod canonical_atom;
pub mod clause_evaluation;
pub mod spine;
mod wire_replay;

pub use wire_replay::{derive_state_clause_witness, replay_frame, replay_state_clause};

#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/call_location_fixture.rs"]
mod call_location_fixture;

#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/call/bounded_record_fixtures.rs"]
mod call_fixtures;
#[cfg(test)]
#[path = "../../tests/support/replay_clause_request.rs"]
mod clause_request_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/composition_fixture.rs"]
mod composition_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_config_version.rs"]
mod config_version_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_nodes_fixture.rs"]
mod nodes_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_packages.rs"]
mod replay_packages;
#[cfg(test)]
extern crate self as fsl_replay_clause;
#[cfg(test)]
#[path = "../../tests/support/replay_clause_compile.rs"]
mod clause_compile_fixture;
#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/fixture_ids.rs"]
mod fixture_ids;
#[cfg(test)]
#[path = "../../tests/support/replay_frame_fixture.rs"]
mod frame_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_history_clause_fixture.rs"]
mod history_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_observed_temporal.rs"]
mod observed_temporal_fixture;
#[cfg(any(test, feature = "test-support"))]
mod temporal_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_temporal_inputs.rs"]
mod temporal_input_fixture;
#[cfg(feature = "test-support")]
pub mod test_support;
#[cfg(test)]
#[path = "../../tests/support/replay_wire_fixture.rs"]
mod wire_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_witness_fixture.rs"]
mod witness_fixture;

#[cfg(test)]
mod fixed_input_tests {
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-059-AC-25")]
    fn fixed_undefined_package_matches_the_original_builder() {
        use crate::temporal_fixture::{
            fixed_unit, fixture, population, type_of, unit_and_packages,
        };
        let document = serde_json::to_vec(&fixture::document(&["noop"], &[])).unwrap();
        assert_eq!(
            document,
            include_bytes!("undefined_counter.json").as_slice()
        );
        let (source, admitted) = unit_and_packages(&["noop"]);
        assert_eq!(fixed_unit(), source);
        let fixed = crate::temporal_fixture::fixed_packages().expect("fixed counter package");
        assert_eq!(fixed.parse_count(), admitted.parse_count());
        assert_eq!(
            fixed.keys().collect::<Vec<_>>(),
            admitted.keys().collect::<Vec<_>>()
        );
        for (identity, expected) in admitted.iter() {
            assert_eq!(fixed.get(identity).unwrap().tree(), expected.tree());
            assert_eq!(
                fixed.source_bytes(identity),
                admitted.source_bytes(identity)
            );
        }
        assert_eq!(type_of("Counter"), fixture::id("Counter"));
        assert_eq!(population(), fixture::id("counters"));
    }
}
