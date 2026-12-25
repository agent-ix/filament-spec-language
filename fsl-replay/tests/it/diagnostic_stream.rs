// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared stream subcodec; request-context acceptance is checked separately.

use filament_exact::{LimitKind, Needed, PathSegment, Stop, ValueLimits};
use fsl_foundation::budget::{
    BudgetStop, DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticUsage,
    DiagnosticWarningStream,
};
use fsl_replay::{RecordedDiagnosticCause, RecordedDiagnosticStream};
use fsl_replay_base::test_support::{fixture_key, fixture_origin};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: u64::MAX,
        scalar_limits: ValueLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
        },
        max_candidates: u64::MAX,
    }
}

fn empty_stream(cause: Option<Value>) -> Value {
    let mut stream = json!({"owner":"memory.load-buffering-shape", "status":"complete", "warnings":[], "usage":{"retained_bytes":"0"}});
    if let Some(cause) = cause {
        stream["status"] = json!("incomplete");
        stream["cause"] = cause;
    }
    stream
}

#[trace("FSpec-FR-331-AC-79", "FR-226-AC-13")]
#[test]
fn standalone_stream_subcodec_preserves_complete_and_incomplete_empty_prefixes() {
    for written in [
        empty_stream(None),
        empty_stream(Some(json!({"type":"cancelled", "source":"deadline"}))),
        empty_stream(Some(
            json!({"type":"context-unavailable", "reason":"dependency-unvisited"}),
        )),
    ] {
        let stream: RecordedDiagnosticStream =
            serde_json::from_value(written.clone()).expect("closed stream reads");
        assert_eq!(serde_json::to_value(&stream).unwrap(), written);
        assert!(match stream.native() {
            DiagnosticWarningStream::Complete { warnings, .. }
            | DiagnosticWarningStream::Incomplete { warnings, .. } => warnings.is_empty(),
        });
    }
}

#[trace("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-80")]
#[test]
fn standalone_stream_subcodec_refuses_incomplete_status_cause_and_usage_skew() {
    let valid = empty_stream(Some(json!({"type":"cancelled", "source":"requested"})));
    let mut malformed = Vec::new();
    for name in ["owner", "status", "warnings", "usage", "cause"] {
        let mut value = valid.clone();
        value.as_object_mut().unwrap().remove(name);
        malformed.push(value);
    }
    for (name, value) in [
        ("owner", json!("cross-check-absent")),
        ("status", json!("done")),
        (
            "warnings",
            json!([{"code":"cross-check-absent","tool":"z3"}]),
        ),
        ("usage", json!({"retained_bytes":0})),
        ("usage", json!({"steps":"0","retained_bytes":"0"})),
        ("cause", json!({"type":"cancelled","source":"unknown"})),
        ("extra", json!(true)),
    ] {
        let mut changed = valid.clone();
        changed[name] = value;
        malformed.push(changed);
    }
    let mut complete_with_cause = valid;
    complete_with_cause["status"] = json!("complete");
    malformed.push(complete_with_cause);
    for malformed in malformed {
        assert!(
            serde_json::from_value::<RecordedDiagnosticStream>(malformed.clone()).is_err(),
            "accepted {malformed}"
        );
    }
    let duplicate = r#"{"owner":"memory.load-buffering-shape","status":"complete","status":"incomplete","warnings":[],"usage":{"retained_bytes":"0"}}"#;
    assert!(serde_json::from_str::<RecordedDiagnosticStream>(duplicate).is_err());
}

#[trace("FSpec-FR-331-AC-80", "FR-226-AC-13")]
#[test]
fn value_limit_projection_preserves_the_original_stop_and_its_bound() {
    let original = Stop::ValueLimit {
        limit: LimitKind::IntegerBits,
        bound: 7,
        needed: Needed::AtLeast(u64::MAX),
    };
    let cause: RecordedDiagnosticCause = DiagnosticCause::from_native(
        DiagnosticStop::Budget(BudgetStop::Kernel(original.clone())),
        None,
        &grant(),
    )
    .unwrap();
    assert!(
        matches!(cause.native_stop(), Some(DiagnosticStop::Budget(BudgetStop::Kernel(stop))) if stop == &original)
    );
    let written = serde_json::to_value(&cause).unwrap();
    assert_eq!(
        written,
        json!({"type":"stopped","cause":"value-limit","setting":"value.integer_bits","bound":"7","needed":{"kind":"at-least","amount":"18446744073709551615","unit":"bits"},"location":null,"call_stack":null,"position":null})
    );
    let read: RecordedDiagnosticCause = serde_json::from_value(written.clone()).unwrap();
    assert_eq!(serde_json::to_value(read).unwrap(), written);
}

#[trace("FSpec-FR-331-AC-80", "FR-226-AC-16")]
#[test]
fn native_admission_path_and_fault_payloads_survive_the_same_cause_reader() {
    use filament_semantic_value::admission::{AdmissionRecord, PathStep};
    use filament_semantic_value::catalog::{CatalogCode, InternalFault};
    use std::collections::BTreeMap;
    let admission = AdmissionRecord {
        catalog: CatalogCode::new("incomplete_population", "incomplete-scope"),
        fields: BTreeMap::from([("population", "orders".into())]),
        path: vec![
            PathStep::Field("0".into()),
            PathStep::OptionValue,
            PathStep::Index(0),
        ],
        kernel: Some(filament_exact::ConstructionCause::WrongArity {
            declared: 3,
            supplied: 2,
        }),
    };
    let native = [
        DiagnosticStop::AdmissionStepLimit(Box::new(admission)),
        DiagnosticStop::Fault(
            InternalFault::from_kernel(
                "evaluate",
                "checked-value",
                filament_exact::CheckedInvariantCause::ScheduledComparisonRefused {
                    cause: filament_exact::IllTypedCause::DistinctUnits,
                },
            )
            .with_named(vec![("value", "original".into())]),
        ),
    ];
    for native in native {
        let cause: RecordedDiagnosticCause =
            DiagnosticCause::from_native(native, None, &grant()).unwrap();
        let written = serde_json::to_value(&cause).unwrap();
        let read: RecordedDiagnosticCause =
            serde_json::from_value(written.clone()).expect("same cause reader");
        assert_eq!(serde_json::to_value(read).unwrap(), written);
        let native = cause
            .native_stop()
            .expect("the producer retains its original native stop");
        match native {
            DiagnosticStop::AdmissionStepLimit(record) => {
                assert_eq!(
                    record.catalog,
                    CatalogCode::new("incomplete_population", "incomplete-scope")
                );
                assert_eq!(
                    record.fields,
                    BTreeMap::from([("population", "orders".into())])
                );
                assert_eq!(
                    record.path,
                    [
                        PathStep::Field("0".into()),
                        PathStep::OptionValue,
                        PathStep::Index(0)
                    ]
                );
                assert!(matches!(
                    record.kernel,
                    Some(filament_exact::ConstructionCause::WrongArity {
                        declared: 3,
                        supplied: 2
                    })
                ));
            }
            DiagnosticStop::Fault(fault) => {
                assert_eq!(fault.stage(), "evaluate");
                assert_eq!(fault.invariant(), "checked-value");
                assert_eq!(fault.named(), &[("value", "original".to_owned())]);
                assert!(matches!(
                    fault.kernel_cause(),
                    Some(
                        filament_exact::CheckedInvariantCause::ScheduledComparisonRefused {
                            cause: filament_exact::IllTypedCause::DistinctUnits
                        }
                    )
                ));
            }
            other => panic!("unexpected native stop: {other:?}"),
        }
        if written["outcome"] == "incomplete" {
            assert_eq!(
                written["diagnostic"]["detail"]["path"],
                json!([{"tag":"field","name":"0"},{"tag":"option_value"},{"tag":"index","index":"0"}])
            );
        } else {
            assert_eq!(
                written["diagnostic"]["detail"]["kernel"],
                json!({"kind":"scheduled-comparison-refused","cause":"distinct-units"})
            );
        }
    }
}

#[trace("FSpec-FR-331-AC-80", "FR-226-AC-13")]
#[test]
fn live_occurrence_stop_uses_the_native_session_policy_without_a_new_grant_counter() {
    let original = Stop::ValueLimit {
        limit: LimitKind::LiveOccurrences,
        bound: 13,
        needed: Needed::Exact(14),
    };
    let cause: RecordedDiagnosticCause = DiagnosticCause::from_native(
        DiagnosticStop::Budget(BudgetStop::Kernel(original)),
        None,
        &grant(),
    )
    .unwrap();
    let written = serde_json::to_value(cause).unwrap();
    assert_eq!(written["cause"], "live-frames");
    assert_eq!(written["bound"], "13");
    assert_eq!(written["setting"], "evaluation.live_occurrences");
    assert_eq!(
        written["needed"],
        json!({"kind":"exact","amount":"14","unit":"frames"})
    );
    let read: RecordedDiagnosticCause = serde_json::from_value(written.clone()).unwrap();
    assert_eq!(serde_json::to_value(read).unwrap(), written);
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-81")]
#[test]
fn zero_retention_fixed_stop_moves_inline_and_borrows_without_a_shared_envelope() {
    let cause: RecordedDiagnosticCause = DiagnosticCause::from_native(
        DiagnosticStop::Budget(fsl_foundation::budget::BudgetStop::Cancelled(
            filament_exact::CancelCause::Requested,
        )),
        None,
        &grant(),
    )
    .unwrap();
    let stream = RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Incomplete {
        warnings: vec![],
        cause,
        usage: DiagnosticUsage { retained_bytes: 0 },
    })
    .unwrap();
    assert_eq!(
        serde_json::to_value(&stream).unwrap(),
        empty_stream(Some(json!({"type":"cancelled","source":"requested"})))
    );
}

#[trace("FSpec-FR-331-AC-80", "FR-226-AC-16")]
#[test]
fn shared_stream_reader_checks_native_pair_registry_and_exact_fault_shapes() {
    for diagnostic in [
        json!({"code":"invalid_runtime_input","cause":"unknown-cause"}),
        json!({"code":"incomplete_population","cause":"invalid-value"}),
    ] {
        let stream = empty_stream(Some(json!({"type":"refused","diagnostic":diagnostic})));
        assert!(
            serde_json::from_value::<RecordedDiagnosticStream>(stream).is_err(),
            "known family does not authorize another cause"
        );
    }
    let fault = empty_stream(Some(
        json!({"type":"native-stopped","outcome":"fault","diagnostic":{"code":"runtime_invariant","cause":"established-invariant-broken","detail":{"stage":"evaluate","invariant":"checked","kernel":{"kind":"native-integer-capacity-breach"}}}}),
    ));
    assert!(serde_json::from_value::<RecordedDiagnosticStream>(fault.clone()).is_ok());
    let mut extra = fault;
    extra["cause"]["diagnostic"]["detail"]["kernel"]["extra"] = json!(true);
    assert!(
        serde_json::from_value::<RecordedDiagnosticStream>(extra).is_err(),
        "unit fault variants are closed objects too"
    );
}

#[trace("FSpec-FR-331-AC-80", "FR-226-AC-16")]
#[test]
fn undefined_projection_round_trips_a_supplied_point_and_original_family_fields() {
    // This is a supplied-point codec control, not native producer-authority evidence.
    use filament_semantic_value::catalog::{UndefinedReason, UndefinedRecord};
    use filament_semantic_value::provenance::OccurrenceKey;
    use std::collections::BTreeMap;
    let grant = grant();
    let native = || {
        DiagnosticStop::FamilyUndefined(UndefinedRecord {
            reason: UndefinedReason::AbsentKey,
            fields: BTreeMap::from([("binding", "orders".into()), ("key", "missing".into())]),
        })
    };
    assert!(matches!(
        DiagnosticCause::<fsl_replay::DiagnosticWhere>::from_native(native(), None, &grant),
        Err(fsl_foundation::budget::DiagnosticWireError::UndefinedLocusUnavailable)
    ));
    let owner = grant.budget(&filament_exact::Cancel::new());
    let occurrence = OccurrenceKey::new(
        fixture_key("test", vec![PathSegment::Text("expr".into())], 0),
        fixture_origin("expression", 3),
    );
    let point = fsl_replay::DiagnosticWhere::from_occurrence(&occurrence, &owner).unwrap();
    let cause: RecordedDiagnosticCause =
        DiagnosticCause::from_native(native(), Some(point), &grant).unwrap();
    let written = serde_json::to_value(&cause).unwrap();
    assert_eq!(
        written["where"],
        json!({"locus":{"node":{"package":"test","path":["expr"],"ordinal":0},"occurrence":{"role":"expression","ordinal":3}}})
    );
    assert_eq!(
        written["detail"],
        json!({"binding":"orders","key":"missing"})
    );
    let Some(DiagnosticStop::FamilyUndefined(original)) = cause.native_stop() else {
        panic!("the original family undefined stop remains native");
    };
    assert_eq!(original.reason, UndefinedReason::AbsentKey);
    assert_eq!(
        original.fields,
        BTreeMap::from([("binding", "orders".into()), ("key", "missing".into())])
    );
    let mut wrong_field = written;
    wrong_field["detail"]["not_a_catalog_field"] = json!("lost");
    assert!(serde_json::from_value::<RecordedDiagnosticCause>(wrong_field).is_err());
}

fn source_point() -> Value {
    json!({"locus":{"node":{"package":"test","path":["expr"],"ordinal":0},"occurrence":{"role":"expression","ordinal":3}}})
}

#[trace("FSpec-FR-331-AC-80", "FR-226-AC-16")]
#[test]
fn stream_cause_point_locus_and_occurrence_require_object_syntax_at_every_layer() {
    let point = source_point();
    let causes = [
        json!({"type":"non-boolean","where":point}),
        json!({"type":"context-unavailable","reason":"dependency-unvisited","where":point}),
        json!({"type":"native-stopped","outcome":"fault","diagnostic":{"code":"runtime_invariant","cause":"established-invariant-broken","detail":{"stage":"evaluate","invariant":"checked"}},"where":point}),
        json!({"type":"undefined-evaluation","cause":"division-by-zero","where":point}),
    ];
    for cause in causes {
        let valid = empty_stream(Some(cause));
        assert!(
            serde_json::from_value::<RecordedDiagnosticStream>(valid.clone()).is_ok(),
            "the original object point is valid: {valid}"
        );
        let mut where_array = valid.clone();
        where_array["cause"]["where"] = json!([point["locus"]]);
        let mut locus_array = valid.clone();
        locus_array["cause"]["where"]["locus"] =
            json!([point["locus"]["node"], point["locus"]["occurrence"]]);
        let mut occurrence_array = valid.clone();
        occurrence_array["cause"]["where"]["locus"]["occurrence"] = json!(["expression", 3]);
        for malformed in [where_array, locus_array, occurrence_array] {
            assert!(
                serde_json::from_value::<RecordedDiagnosticStream>(malformed.clone()).is_err(),
                "positional point data was accepted: {malformed}"
            );
        }
    }
}

#[trace("FSpec-FR-331-AC-80")]
#[test]
fn diagnostic_occurrence_uses_the_pinned_roles_and_native_unsigned_ordinal_domain() {
    let schema = super::published_fspec::json("proposals/backend-provider-v1/schema.json");
    let validator = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .with_document("urn:filament:checked-package:v2".into(),super::published_fspec::json("proposals/checked-package-v2/schema.json"))
        .compile(&json!({"$schema":schema["$schema"],"$defs":schema["$defs"],"$ref":"#/$defs/LoadBufferingDiagnosticStream"}))
        .unwrap();
    for role in [
        "declaration",
        "type",
        "expression",
        "anchor",
        "claim",
        "generated",
    ] {
        let mut point = source_point();
        point["locus"]["occurrence"]["role"] = json!(role);
        point["locus"]["occurrence"]["ordinal"] = json!(u64::MAX);
        let valid = empty_stream(Some(json!({"type":"non-boolean","where":point})));
        // The pinned schema's usage also requires `frontier_visits`, which
        // the v0.4 stream does not carry; the ordinal is what is checked here.
        let mut schema_view = valid.clone();
        schema_view["usage"]["frontier_visits"] = json!("0");
        assert!(
            validator.is_valid(&schema_view),
            "the pinned schema admits the role/u64 ordinal: {schema_view}"
        );
        let read: RecordedDiagnosticStream = serde_json::from_value(valid.clone()).unwrap();
        assert_eq!(serde_json::to_value(read).unwrap(), valid);
    }
    for malformed in [json!("operand"), json!(""), json!(7)] {
        let mut point = source_point();
        point["locus"]["occurrence"]["role"] = malformed;
        let stream = empty_stream(Some(json!({"type":"non-boolean","where":point})));
        let mut schema_view = stream.clone();
        schema_view["usage"]["frontier_visits"] = json!("0");
        assert!(!validator.is_valid(&schema_view));
        assert!(serde_json::from_value::<RecordedDiagnosticStream>(stream).is_err());
    }
    for malformed in [json!(-1), json!("3"), json!(1.5)] {
        let mut point = source_point();
        point["locus"]["occurrence"]["ordinal"] = malformed;
        assert!(
            serde_json::from_value::<RecordedDiagnosticStream>(empty_stream(Some(
                json!({"type":"non-boolean","where":point})
            )))
            .is_err()
        );
    }
}

#[trace("FSpec-FR-331-AC-80", "FR-226-AC-13")]
#[test]
fn native_point_adapter_refuses_unknown_role_without_rewriting_or_charging_it() {
    let supplied = filament_semantic_value::provenance::OccurrenceKey::new(
        fixture_key("test", vec![PathSegment::Text("expr".into())], 0),
        fixture_origin("operand", 3),
    );
    let owner = grant().budget(&filament_exact::Cancel::new());
    let before = owner.usage();
    assert!(matches!(
        fsl_replay::DiagnosticWhere::from_occurrence(&supplied, &owner),
        Err(fsl_replay::DiagnosticProjectionError::OccurrenceRole)
    ));
    assert_eq!(owner.usage(), before);
    assert_eq!(supplied.origin().role().as_str(), "operand");
    assert_eq!(supplied.origin().ordinal(), 3);
}
