// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
use fsl_replay_base::identity::TracePosition;
use fsl_replay_base::result::{DecidingElement, SeparatingWitnessRecord, WitnessCheck};
use filament_exact::{ScalarLimits, Value};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::value_path::{RuntimeValuePath, ValuePathStep, ValuePathSubject};
use fsl_foundation::source::provenance::SourceRegion;

pub fn regions() -> Vec<SourceRegion> {
    use fsl_foundation::source::provenance::RawSourceRef;
    let source = RawSourceRef::new("registry", "pkg-a").unwrap();
    vec![SourceRegion::new(source, 10, 20).unwrap()]
}

pub fn charges() -> ScalarLimits {
    ScalarLimits {
        integer_bits: 64,
        decimal_digits: 34,
        scale_expansion: 8,
        text_input_bytes: 1024,
        text_scalars: 1024,
        normalized_scalars: 1024,
        unit_edges: 4,
        value_occurrences: 16,
        work_units: 100,
        result_units: 10,
        projection_bytes: 10,
    }
}

pub fn record(value_path: Vec<&str>) -> SeparatingWitnessRecord {
    use filament_exact::{Origin, Role};
    use filament_semantic_value::value_path::ObservationIdentity;
    SeparatingWitnessRecord {
        quantifier: Some(OccurrenceKey::new(
            fsl_replay_base::test_support::fixture_node(7),
            Origin::new(Role::new("expression"), 0),
        )),
        deciding_comparison: None,
        operands: None,
        decision_path: None,
        deciding_element: DecidingElement::Value(Value::Integer(filament_exact::Integer::from(
            600_i64,
        ))),
        index: Some(2),
        value_path: RuntimeValuePath {
            observation: ObservationIdentity {
                authority: "test".to_owned(),
                identity: "high".to_owned(),
            },
            subject: ValuePathSubject::Built(OccurrenceKey::new(
                fsl_replay_base::test_support::fixture_node(8),
                Origin::new(Role::new("expression"), 0),
            )),
            steps: value_path
                .into_iter()
                .map(|name| ValuePathStep::Member(name.to_owned()))
                .collect(),
        },
        trace_position: Some(TracePosition::new("frame-0".to_owned())),
    }
}

pub fn agrees(record: SeparatingWitnessRecord) -> WitnessCheck {
    WitnessCheck::Agrees(Some(Box::new(record)))
}
