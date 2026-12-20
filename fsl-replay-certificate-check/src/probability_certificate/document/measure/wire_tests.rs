// SPDX-License-Identifier: AGPL-3.0-or-later
//! The finite-horizon measure document has one declared wire type: these tests pin
//! its bytes, its round trip and what its strict reader refuses.

use super::*;
use fsl_eval::probabilistic::{Accumulator, MeasurePhase, MonitorState};
use ix_trace_rs::trace;

mod owned_operation_tests;

fn limits() -> ProbabilityDocumentLimits {
    ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 8_000_000,
        states: 100,
        edges: 100,
        scalar_bits: 128,
        state_edge_visits: 10_000_000,
    }
}

fn key(tag: u8) -> ProbabilityProductKey {
    const MODEL: &[u8] = br#"{"bounds":[],"control":[],"memory":[],"observations":[],"queues":[],"roles":[],"semantic":[],"type":"simulation-state"}"#;
    let cancel = Cancel::new();
    let own_bounds = ProbabilityBounds::new(&limits(), &Cancel::new());
    let own_check = ProbabilityCheck::start(&own_bounds);
    let meter = &own_check;
    let mut storage = 0;
    let mut admission =
        ProbabilityKeyAdmission::new(meter, &mut storage, limits().storage_bytes, &cancel);
    measure_probability_product_key(
        None,
        MODEL,
        MonitorState::Measure {
            remaining: u64::from(tag) + 1,
            phase: MeasurePhase::Active,
        },
        &Accumulator::Steps {
            activated: true,
            amount: fsl_eval::probabilistic::Amount::Exact(
                filament_exact::StorageBox::admitted(
                    rational(0, 1),
                    own_check.bounds(),
                    own_check.storage(),
                )
                .unwrap(),
            ),
        },
        None,
        None,
        limits(),
        &mut admission,
    )
    .unwrap()
}

fn rational(numerator: i64, denominator: i64) -> Rational {
    crate::exec_fixture::fixture_rational(numerator, denominator)
}

fn exact(optimization: ProbabilityObjective) -> MeasureProbabilityDocument {
    MeasureProbabilityDocument {
        identity: ObligationIdentity::new(
            fsl_replay_base::test_support::fixture_key(
                "partial",
                vec![filament_exact::PathSegment::Text("lower".into())],
                0,
            ),
            Some(crate::ModelIdentity::new("m".to_owned())),
            3,
        ),
        payoff: MeasurePayoffKind::Event,
        values: vec![
            ExactProbabilityValue {
                state: key(1),
                value: rational(1, 2),
            },
            ExactProbabilityValue {
                state: key(2),
                value: rational(0, 1),
            },
        ],
        ranking: vec![(key(1), 1), (key(2), 0)],
        objective: MeasureObjective {
            kind: "steps",
            window: 4,
            reward: None,
            comparison: Some(MeasureComparison::Le),
            threshold: Some(rational(2, 1)),
            level: None,
            optimization,
            fairness: Vec::new(),
            timed: None,
        },
        conditional: None,
    }
}

fn conditional(conditional: Conditional) -> MeasureProbabilityDocument {
    let mut document = exact(ProbabilityObjective::Workload);
    document.values.clear();
    document.ranking.clear();
    document.conditional = Some(Box::new(conditional));
    document
}

fn write(document: &MeasureProbabilityDocument) -> String {
    let bytes = write_measure_probability_certificate(document, limits(), &Cancel::new()).unwrap();
    String::from_utf8(bytes).unwrap()
}

fn read(text: &str) -> Result<MeasureProbabilityDocument, ProbabilityDocumentError> {
    read_measure_probability_certificate(text.as_bytes(), limits(), &Cancel::new())
}

const GOLDEN_EXACT: &str = r#"{"identity":{"model":"m","node_id":{"ordinal":0,"package":"partial","path":["lower"]},"ordinal":3},"kind":"exact","objective":{"fairness":[],"measure":{"comparison":"le","kind":"steps","level":null,"reward":null,"threshold":{"denominator":"1","numerator":"2"},"unit":null,"window":4},"optimization":"minimum","payoff":"event","profile":"filament.probability-objective/finite-horizon-measure/v1"},"ranking":[{"rank":1,"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjIiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0"},{"rank":0,"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjMiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0"}],"values":[{"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjIiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0","value":{"denominator":"2","numerator":"1"}},{"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjMiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0","value":{"denominator":"1","numerator":"0"}}]}"#;
const GOLDEN_VACUOUS: &str = r#"{"conditional":{"mode":"vacuous"},"identity":{"model":"m","node_id":{"ordinal":0,"package":"partial","path":["lower"]},"ordinal":3},"kind":"conditional","objective":{"fairness":[],"measure":{"comparison":"le","kind":"steps","level":null,"reward":null,"threshold":{"denominator":"1","numerator":"2"},"unit":null,"window":4},"optimization":"workload","payoff":"event","profile":"filament.probability-objective/finite-horizon-measure/v1"},"ranking":[],"values":[]}"#;
const GOLDEN_RATIO: &str = r#"{"conditional":{"denominator":{"identity":{"model":"m","node_id":{"ordinal":0,"package":"partial","path":["lower"]},"ordinal":3},"kind":"exact","objective":{"fairness":[],"measure":{"comparison":"le","kind":"steps","level":null,"reward":null,"threshold":{"denominator":"1","numerator":"2"},"unit":null,"window":4},"optimization":"workload","payoff":"event","profile":"filament.probability-objective/finite-horizon-measure/v1"},"ranking":[{"rank":1,"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjIiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0"},{"rank":0,"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjMiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0"}],"values":[{"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjIiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0","value":{"denominator":"2","numerator":"1"}},{"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjMiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0","value":{"denominator":"1","numerator":"0"}}]},"mode":"ratio","numerator":{"identity":{"model":"m","node_id":{"ordinal":0,"package":"partial","path":["lower"]},"ordinal":3},"kind":"exact","objective":{"fairness":[],"measure":{"comparison":"le","kind":"steps","level":null,"reward":null,"threshold":{"denominator":"1","numerator":"2"},"unit":null,"window":4},"optimization":"workload","payoff":"event","profile":"filament.probability-objective/finite-horizon-measure/v1"},"ranking":[{"rank":1,"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjIiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0"},{"rank":0,"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjMiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0"}],"values":[{"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjIiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0","value":{"denominator":"2","numerator":"1"}},{"state":"WyJmaWxhbWVudC5wcm9iYWJpbGl0eS1wcm9kdWN0LWtleS92MSIsbnVsbCxudWxsLG51bGwsWyJmaWxhbWVudC5zaW11bGF0aW9uLnN0YXRlLWtleS92MSIseyJib3VuZHMiOltdLCJjb250cm9sIjpbXSwibWVtb3J5IjpbXSwib2JzZXJ2YXRpb25zIjpbXSwicXVldWVzIjpbXSwicm9sZXMiOltdLCJzZW1hbnRpYyI6W10sInR5cGUiOiJzaW11bGF0aW9uLXN0YXRlIn1dLFsibWVhc3VyZSIsIjMiLCJhY3RpdmUiXSxbInN0ZXBzIix0cnVlLCIwIl0sbnVsbF0","value":{"denominator":"1","numerator":"0"}}]}},"identity":{"model":"m","node_id":{"ordinal":0,"package":"partial","path":["lower"]},"ordinal":3},"kind":"conditional","objective":{"fairness":[],"measure":{"comparison":"le","kind":"steps","level":null,"reward":null,"threshold":{"denominator":"1","numerator":"2"},"unit":null,"window":4},"optimization":"workload","payoff":"event","profile":"filament.probability-objective/finite-horizon-measure/v1"},"ranking":[],"values":[]}"#;

/// FR-201-AC-9: writing then strictly reading preserves the document byte for byte.
#[trace("FR-201-AC-9")]
#[test]
fn measure_probability_certificate_round_trips() {
    let ratio = conditional(Conditional::Ratio(
        Box::new(exact(ProbabilityObjective::Workload)),
        Box::new(exact(ProbabilityObjective::Workload)),
    ));
    for (document, golden) in [
        (exact(ProbabilityObjective::Minimum), GOLDEN_EXACT),
        (conditional(Conditional::Vacuous), GOLDEN_VACUOUS),
        (ratio, GOLDEN_RATIO),
    ] {
        let text = write(&document);
        super::super::tests::assert_backend_provider_schema(text.as_bytes());
        assert_eq!(text, golden);
        let decoded = read(&text).unwrap();
        assert_eq!(write(&decoded), text);
    }
}

/// The document with `values` an object, which is well-formed JSON of the
/// wrong shape.
fn wrong_values(good: &str) -> String {
    let mut document: serde_json::Value = serde_json::from_str(good).expect("well-formed JSON");
    document["values"] = serde_json::json!({"x": []});
    document.to_string()
}

/// FR-201-AC-9: the strict reader refuses extra members and wrong shapes.
#[trace("FR-201-AC-9")]
#[test]
fn measure_document_reader_refuses_unknown_members_and_wrong_shapes() {
    let good = write(&exact(ProbabilityObjective::Minimum));
    assert!(read(&good).is_ok());
    let cases = [
        good.replacen("{\"identity\"", "{\"extra\":null,\"identity\"", 1),
        good.replacen("\"window\":4", "\"window\":4,\"extra\":1", 1),
        good.replacen("\"ordinal\":3", "\"ordinal\":3,\"extra\":1", 1),
        good.replacen("\"numerator\":\"2\"", "\"numerator\":\"2\",\"extra\":1", 1),
        good.replacen("\"window\":4", "\"window\":\"4\"", 1),
        wrong_values(&good),
        good.replacen("\"kind\":\"exact\"", "\"kind\":7", 1),
    ];
    for case in cases {
        assert_ne!(case, good);
        assert!(read(&case).is_err(), "{case}");
    }
}

/// FR-1042: the value-bounds measure wrapper reads back to its typed side and
/// the independently constructed base document.
#[trace("FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
#[test]
fn value_bounds_measure_certificate_round_trips_with_expected_side_policy_and_document() {
    let original = exact(ProbabilityObjective::Minimum);
    let limits = limits();
    let cancel = Cancel::new();
    let mut expected = exact(ProbabilityObjective::Minimum);
    expected.ranking.clear();
    let bytes = crate::write_value_bounds_measure_certificate(
        &original,
        crate::SubsystemBoundKind::Upper,
        crate::BoundMembers {
            ranking: false,
            policy: true,
        },
        limits,
        &cancel,
    )
    .unwrap();
    super::super::tests::assert_backend_provider_schema(&bytes);
    let decoded = crate::read_value_bounds_measure_certificate(&bytes, limits, &cancel).unwrap();
    assert_eq!(
        decoded,
        crate::ValueBoundsMeasureCertificate {
            document: expected,
            side: crate::SubsystemBoundKind::Upper,
            policy: None,
        }
    );
}

#[trace("FR-1042-AC-19", "FR-1042-AC-25", "FR-1042-AC-26")]
#[test]
fn value_bounds_measure_certificate_reader_refuses_unknown_and_missing_members_at_wire_locus() {
    let limits = limits();
    let cancel = Cancel::new();
    let bytes = crate::write_value_bounds_measure_certificate(
        &exact(ProbabilityObjective::Minimum),
        crate::SubsystemBoundKind::Upper,
        crate::BoundMembers {
            ranking: false,
            policy: true,
        },
        limits,
        &cancel,
    )
    .unwrap();
    let mut unknown: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    unknown["unexpected"] = serde_json::json!(true);
    let unknown = super::super::canonical(&unknown, limits.bytes).unwrap();
    let crate::ProbabilityDocumentError::UnknownMember { locus } =
        crate::read_value_bounds_measure_certificate(&unknown, limits, &cancel).unwrap_err()
    else {
        panic!("an unknown member must retain its wire locus");
    };
    assert_eq!(
        locus,
        crate::ProbabilityDocumentWireLocus {
            path: vec![crate::ProbabilityDocumentPathSegment::Member(
                "unexpected".into(),
            )],
        }
    );

    let mut missing: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    missing.as_object_mut().unwrap().remove("objective");
    let missing = super::super::canonical(&missing, limits.bytes).unwrap();
    let crate::ProbabilityDocumentError::MissingMemberAt { locus } =
        crate::read_value_bounds_measure_certificate(&missing, limits, &cancel).unwrap_err()
    else {
        panic!("a missing member must retain its wire locus");
    };
    assert_eq!(
        locus,
        crate::ProbabilityDocumentWireLocus {
            path: vec![crate::ProbabilityDocumentPathSegment::Member(
                "objective".into(),
            )],
        }
    );
}
