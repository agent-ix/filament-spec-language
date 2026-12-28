// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native identity ingress and the retained shallow Serde contracts.

use fsl_replay_base::result::wire::fairness::EffectiveIdReadExt as _;
use core::fmt::{self, Write};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::*;
use crate::spine::{read_native_run_result_bounded, NativeRunLimits, NativeRunResult};

fn id() -> Value {
    json!({"owner_effective_type": null, "original": {"package": "test/pkg", "node": "sentinel-leaf"}})
}

fn fairness(identity: Value) -> Value {
    json!({"kind": "weak", "granularity": "whole", "operation": {"name": "step", "declaring_type": identity}})
}

fn premise(identity: Value) -> Value {
    json!({"kind": "missing-fairness-premise", "constraint": fairness(identity)})
}

fn compare(value: &Value) {
    let bytes =
        filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX)).unwrap();
    let document = filament_canonical::read(&bytes, u64::MAX).unwrap();
    let actual = decode_native(document.root(), &mut WorkingBudget::new(u64::MAX));
    let prior = super::super::decode(value);
    match (actual, prior) {
        (Ok(actual), Ok(prior)) => assert_eq!(format!("{actual:?}"), format!("{prior:?}")),
        (Err(actual), Err(prior)) => assert_eq!(actual.to_string(), prior.to_string(), "{value}"),
        (actual, prior) => panic!("native/prior disagree for {value}: {actual:?}; {prior:?}"),
    }
}

#[test]
#[trace("FR-356-AC-14", "FR-267-AC-31")]
fn native_temporal_identities_preserve_prior_shapes_and_first_errors() {
    let mut nested = id();
    for level in 0..5 {
        compare(&premise(nested.clone()));
        nested = json!({"original": {"package": "nested", "node": level.to_string()}, "owner_effective_type": nested});
    }
    for identity in [
        Value::Null,
        json!(false),
        json!([]),
        json!([null]),
        json!([null, {"package": "p", "node": "n"}]),
        json!({}),
        json!({"original": {"package": "p", "node": "n"}}),
        json!({"owner_effective_type": null}),
        json!({"owner_effective_type": "bad", "original": {"package": "p", "node": "n"}}),
        json!({"owner_effective_type": null, "original": null}),
        json!({"owner_effective_type": null, "original": {"node": "n", "package": 7}}),
        json!({"owner_effective_type": null, "original": {"node": "n", "package": "p", "unknown": null}}),
        json!({"owner_effective_type": {}, "original": {"node": 7, "package": "p"}, "zzz": true}),
        json!({"owner_effective_type": {}, "original": {"node": "n", "package": "p"}, "zzz": true}),
        json!({"aaa": true, "owner_effective_type": {}, "original": {"node": "n", "package": "p"}}),
        json!({"owner_effective_type": {}, "zzz": true}),
    ] {
        compare(&premise(identity.clone()));
        let mut malformed = premise(identity);
        malformed["constraint"]["granularity"] = json!("wrong");
        compare(&malformed);
    }
    for value in [
        json!(null),
        json!([]),
        json!({}),
        json!({"kind": "pending", "unknown": true}),
        json!({"kind": 0}),
    ] {
        compare(&value);
    }
    for undefined in [false, true] {
        for in_binding in [false, true] {
            for identity in [
                id(),
                json!({}),
                json!({"original": {"package": "p", "node": "n"}, "owner_effective_type": {}}),
            ] {
                let value = counterexample(identity, in_binding, undefined);
                compare(&value);
                let mut other_fault = value;
                other_fault["counterexample"]["fairness"][0]["granularity"] = json!("wrong");
                compare(&other_fault);
            }
        }
    }
}

#[derive(Debug)]
#[allow(dead_code, reason = "prior derived formatting oracle")]
struct Prior<'a> {
    owner_effective_type: Option<Box<Prior<'a>>>,
    original: &'a DeclarationKeyWire,
}

fn prior(value: &EffectiveIdRead) -> Prior<'_> {
    Prior {
        owner_effective_type: value
            .fixture_owner()
            .map(|owner| Box::new(prior(owner))),
        original: value.fixture_original(),
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn effective_identity_debug_keeps_six_derived_forms_and_errors() {
    let mut value: EffectiveIdRead = serde_json::from_value(id()).unwrap();
    for level in 0..6 {
        let expected = prior(&value);
        for (actual, expected) in [
            (format!("{value:?}"), format!("{expected:?}")),
            (format!("{value:#?}"), format!("{expected:#?}")),
            (format!("{value:x?}"), format!("{expected:x?}")),
            (format!("{value:X?}"), format!("{expected:X?}")),
            (format!("{value:#x?}"), format!("{expected:#x?}")),
            (format!("{value:#X?}"), format!("{expected:#X?}")),
        ] {
            assert_eq!(actual, expected.replace("Prior {", "EffectiveIdRead {"));
        }
        value = value.fixture_child(DeclarationKeyWire {
            package: "p".into(),
            node: level.to_string(),
        });
    }
    struct Fails;
    impl Write for Fails {
        fn write_str(&mut self, _: &str) -> fmt::Result {
            Err(fmt::Error)
        }
    }
    assert!(write!(&mut Fails, "{value:?}").is_err());
    assert!(write!(&mut Fails, "{value:#?}").is_err());
    assert!(write!(&mut Fails, "{value:x?}").is_err());
    assert!(write!(&mut Fails, "{value:X?}").is_err());
    assert!(write!(&mut Fails, "{value:#x?}").is_err());
    assert!(write!(&mut Fails, "{value:#X?}").is_err());
}

fn binding(identity: Value) -> Value {
    let declaration = filament_checked::key::DeclarationKey {
        package: "test/counters".into(),
        node: "test/counters/Counter".into(),
    };
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    let node = fsl_semantics::model::key::object_type_node_key(&declaration, &bounds, &storage).unwrap();
    let reference = crate::spine::fixture_ids::object_reference(
        crate::spine::fixture_ids::universe_of(node),
        crate::spine::fixture_ids::effective_of(&declaration.package, &declaration.node),
        "a",
    );
    let mut value =
        fsl_eval::simulation::model::value_json(&filament_exact::Value::Reference(reference))
            .unwrap();
    value["identity"] = json!("61");
    value["object_type"] = identity;
    value
}

fn counterexample(identity: Value, in_binding: bool, undefined: bool) -> Value {
    let mut counterexample = json!({
        "trace": "model", "kind": "formula", "initial_state": 0,
        "prefix": [], "loop": [], "over_binding": binding(if in_binding { identity.clone() } else { id() }),
        "fairness": [fairness(if in_binding { id() } else { identity })],
        "interval": null, "trace_position": 0,
    });
    if undefined {
        counterexample["kind"] = json!({"type": "undefined-evaluation", "where": {"position": 0, "state_key": {"key": "WzEsW11d"}, "locus": {"formula_node": 0}}, "cause": "division-by-zero"});
    }
    json!({"kind": if undefined { "undefined" } else { "violated" }, "position": 0, "counterexample": counterexample})
}

fn envelope(temporal: Value, model: bool, undefined: bool) -> Value {
    let mut value = json!({
        "format": "native-run-result/2", "basis": if model { "closed-scope" } else { "unavailable" },
        "usage": {"admission": {"document_bytes": 0, "objects": 0, "values": 0}},
        "axes": {"activation": "unavailable", "execution": null, "truth": null, "settlement": "unavailable"},
        "disposition": {"stage": "evaluate", "category": if model { "violation" } else { "unsupported" }, "temporal": temporal},
    });
    if model {
        value["limits"] = json!({"expansion.max_candidates": "1"});
        if undefined {
            value["disposition"]["outcome"] =
                json!({"kind": "undefined", "reason": "division-by-zero"});
            value["disposition"]["truth"] = json!(false);
        } else {
            value["disposition"]["truth"] = json!(false);
        }
    } else {
        value["disposition"]["outcome"] = json!({"kind": "refused", "code": "unsupported_projection", "cause": "missing-fairness-premise"});
    }
    value
}

#[test]
#[trace("FSpec-FR-478-AC-13")]
fn malformed_number_requires_the_exact_scalar_index_in_temporal_readback() {
    let mut value = envelope(counterexample(id(), false, true), true, true);
    let cause = "/disposition/temporal/counterexample/kind";
    let outcome = "/disposition/outcome";
    value.pointer_mut(cause).unwrap()["cause"] = json!("malformed-number");
    value.pointer_mut(outcome).unwrap()["reason"] = json!("malformed-number");
    let read = |value: &Value| {
        let bytes = serde_json::to_vec(value).unwrap();
        read_native_run_result_bounded(&bytes, NativeRunLimits::UNBOUNDED)
    };
    assert!(read(&value).is_err());
    for expected in [3, 2] {
        value.pointer_mut(outcome).unwrap()["detail"] = json!({"scalar_index": expected.to_string()});
        let NativeRunResult::Clause(record) = read(&value).unwrap() else {
            panic!("expected a clause result");
        };
        let Some(TemporalRecord::Undefined { counterexample, .. }) = record.temporal() else {
            panic!("expected undefined temporal evidence");
        };
        assert!(matches!(
            counterexample.undefined_cause(),
            Some(crate::spine::TemporalUndefinedCause::Kernel(
                filament_exact::Undefined::MalformedNumber { scalar_index }
            )) if scalar_index == expected
        ));
    }
    let mut extra = value.clone();
    extra.pointer_mut(cause).unwrap()["detail"] = json!({"scalar_index": "2"});
    assert!(read(&extra).is_err());
    for index in [json!("03"), json!(3), Value::Null] {
        value.pointer_mut(outcome).unwrap()["detail"]["scalar_index"] = index;
        assert!(read(&value).is_err());
    }
    value.pointer_mut(outcome).unwrap()["detail"] = json!(["3"]);
    assert!(read(&value).is_err());
}

fn deep_identity(depth: usize) -> String {
    let mut text = String::new();
    for _ in 0..depth {
        text.push_str(r#"{"original":{"node":"branch","package":"p"},"owner_effective_type": "#);
    }
    text.push_str(&id().to_string());
    for _ in 0..depth {
        text.push('}');
    }
    text
}

#[derive(Clone, Copy, Debug)]
struct Ancestors {
    model: bool,
    binding: bool,
    undefined: bool,
    counterexample_array: bool,
    fairness_array: bool,
    operation_array: bool,
    binding_array: bool,
}

fn ancestor_cases() -> Vec<Ancestors> {
    let mut cases = Vec::new();
    for fairness_array in [false, true] {
        for operation_array in [false, true] {
            cases.push(Ancestors {
                model: false,
                binding: false,
                undefined: false,
                counterexample_array: false,
                fairness_array,
                operation_array,
                binding_array: false,
            });
            for undefined in [false, true] {
                for counterexample_array in [false, true] {
                    if undefined && counterexample_array {
                        continue;
                    }
                    cases.push(Ancestors {
                        model: true,
                        binding: false,
                        undefined,
                        counterexample_array,
                        fairness_array,
                        operation_array,
                        binding_array: false,
                    });
                }
            }
        }
    }
    for undefined in [false, true] {
        for counterexample_array in [false, true] {
            if undefined && counterexample_array {
                continue;
            }
            for binding_array in [false, true] {
                cases.push(Ancestors {
                    model: true,
                    binding: true,
                    undefined,
                    counterexample_array,
                    fairness_array: false,
                    operation_array: false,
                    binding_array,
                });
            }
        }
    }
    cases
}

fn positional(value: &mut Value, fields: &[&str]) {
    let members = value.as_object_mut().expect("a fixture struct object");
    let entries = fields
        .iter()
        .map(|name| members.remove(*name).expect("each declared field"))
        .collect();
    assert!(members.is_empty(), "fixture includes every struct field");
    *value = Value::Array(entries);
}

fn shape_fairness(value: &mut Value, case: Ancestors) {
    if case.operation_array {
        positional(&mut value["operation"], &["declaring_type", "name"]);
    }
    if case.fairness_array {
        positional(value, &["kind", "granularity", "operation"]);
    }
}

fn shape(mut value: Value, case: Ancestors) -> Value {
    if !case.model {
        shape_fairness(&mut value["constraint"], case);
        return value;
    }
    let counterexample = &mut value["counterexample"];
    shape_fairness(&mut counterexample["fairness"][0], case);
    if case.binding_array {
        positional(
            &mut counterexample["over_binding"],
            &["type", "universe", "object_type", "identity"],
        );
    }
    if case.counterexample_array {
        positional(
            counterexample,
            &[
                "trace",
                "kind",
                "initial_state",
                "prefix",
                "loop",
                "over_binding",
                "fairness",
                "interval",
                "trace_position",
            ],
        );
    }
    value
}

fn ancestor_temporal(identity: Value, case: Ancestors) -> Value {
    if case.model {
        counterexample(identity, case.binding, case.undefined)
    } else {
        premise(identity)
    }
}

fn positional_paths(case: Ancestors) -> Vec<String> {
    let mut paths = Vec::new();
    let fairness = if case.model {
        if case.counterexample_array {
            paths.push("/counterexample".to_owned());
            "/counterexample/6/0"
        } else {
            "/counterexample/fairness/0"
        }
    } else {
        "/constraint"
    };
    if case.fairness_array {
        paths.push(fairness.to_owned());
    }
    if case.operation_array {
        paths.push(format!(
            "{fairness}/{}",
            if case.fairness_array {
                "2"
            } else {
                "operation"
            }
        ));
    }
    if case.binding_array {
        paths.push(
            if case.counterexample_array {
                "/counterexample/5"
            } else {
                "/counterexample/over_binding"
            }
            .to_owned(),
        );
    }
    paths
}

fn check_owner(record: &crate::spine::ClauseRunRecord, case: Ancestors, depth: usize) {
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    let identity = match record.temporal().unwrap() {
        TemporalRecord::MissingFairnessPremise { constraint } => {
            &constraint.operation.declaring_type
        }
        TemporalRecord::Violated { counterexample, .. }
        | TemporalRecord::Undefined { counterexample, .. } => {
            if case.binding {
                let typed = counterexample.model_over_binding().unwrap().typed(&bounds, &storage).unwrap();
                assert_eq!(typed.object_type().owner_chain().len(), depth + 1);
                counterexample
                    .model_over_binding()
                    .unwrap()
                    .object_type_ref()
            } else {
                &counterexample.fairness[0].operation.declaring_type
            }
        }
        other => panic!("identity-bearing row for {case:?}: {other:?}"),
    };
    let mut levels = 0;
    let mut leaf = identity;
    while let Some(owner) = leaf.fixture_owner() {
        levels += 1;
        leaf = owner;
    }
    assert_eq!(levels, depth, "{case:?}");
    assert_eq!(leaf.fixture_original().node, "sentinel-leaf", "{case:?}");
    let typed = identity.typed(&bounds, &storage).unwrap();
    assert_eq!(typed.owner_chain().len(), depth + 1, "{case:?}");
    assert_eq!(typed.owner_chain()[0].node(), "sentinel-leaf", "{case:?}");
    let mut count = Count(0);
    write!(&mut count, "{identity:?}").unwrap();
    assert_eq!(count.0, depth + 1, "{case:?}");
}

#[test]
#[trace("FR-356-AC-14", "FR-267-AC-30", "FR-267-AC-31", "FR-535-AC-3")]
fn positional_identity_ancestors_keep_prior_arity_paths_first_errors_and_bounds() {
    let cases = ancestor_cases();
    assert_eq!(cases.len(), 22);
    for case in cases {
        let accepted = shape(ancestor_temporal(id(), case), case);
        assert!(
            super::super::decode(&accepted).is_ok(),
            "accepted prior shape {case:?}"
        );
        compare(&accepted);
        let bytes = serde_json::to_vec(&envelope(accepted, case.model, case.undefined)).unwrap();
        let NativeRunResult::Clause(record) =
            read_native_run_result_bounded(&bytes, NativeRunLimits::UNBOUNDED).unwrap()
        else {
            panic!("clause result")
        };
        check_owner(&record, case, 0);
        let working = NativeRunLimits {
            max_input_bytes: u64::MAX,
            max_working_bytes: 1,
        };
        assert!(
            matches!(
                read_native_run_result_bounded(&bytes, working),
                Err(NativeRunReadError::WorkingBytes { .. })
            ),
            "{case:?}"
        );
        let input = NativeRunLimits {
            max_input_bytes: 1,
            max_working_bytes: u64::MAX,
        };
        assert!(
            matches!(
                read_native_run_result_bounded(&bytes, input),
                Err(NativeRunReadError::Read(_))
            ),
            "{case:?}"
        );
        for identity in [
            json!({}),
            json!({"original": {"package": "p", "node": "n"}, "owner_effective_type": {}}),
            json!([{}, {"package": "p", "node": "n"}]),
            json!([null, {"package": 0, "node": "n"}]),
            json!({"original": {"package": "p", "node": "n"}, "owner_effective_type": [null]}),
        ] {
            let malformed = ancestor_temporal(identity, case);
            compare(&shape(malformed.clone(), case));
            let mut earlier = malformed;
            if case.model {
                earlier["counterexample"]["fairness"][0]["granularity"] = json!("wrong");
            } else {
                earlier["constraint"]["granularity"] = json!("wrong");
            }
            compare(&shape(earlier, case));
        }
        for path in positional_paths(case) {
            for identity in [id(), json!({})] {
                let mut shorter = shape(ancestor_temporal(identity.clone(), case), case);
                shorter
                    .pointer_mut(&path)
                    .unwrap()
                    .as_array_mut()
                    .unwrap()
                    .pop();
                compare(&shorter);
                let mut longer = shape(ancestor_temporal(identity, case), case);
                longer
                    .pointer_mut(&path)
                    .unwrap()
                    .as_array_mut()
                    .unwrap()
                    .push(json!("extra"));
                compare(&longer);
            }
        }
    }
    let rejected = shape(
        counterexample(id(), false, true),
        Ancestors {
            model: true,
            binding: false,
            undefined: true,
            counterexample_array: true,
            fairness_array: true,
            operation_array: true,
            binding_array: false,
        },
    );
    assert!(
        super::super::decode(&rejected).is_err(),
        "undefined counterexample requires an object"
    );
    compare(&rejected);
}

#[test]
#[trace("FR-356-AC-14", "FR-267-AC-30", "FR-535-AC-1", "FR-535-AC-3")]
fn all_positional_identity_ancestor_combinations_reach_actual_native_deep_owners() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            for case in ancestor_cases() {
                let temporal = shape(ancestor_temporal(json!("IDENTITY"), case), case);
                let bytes = serde_json::to_string(&envelope(temporal, case.model, case.undefined))
                    .unwrap()
                    .replace("\"IDENTITY\"", &deep_identity(DEPTH))
                    .into_bytes();
                let NativeRunResult::Clause(record) =
                    read_native_run_result_bounded(&bytes, NativeRunLimits::UNBOUNDED)
                        .unwrap_or_else(|error| panic!("{case:?}: {error}"))
                else {
                    panic!("clause result")
                };
                check_owner(&record, case, DEPTH);
                drop(record);
                eprintln!(
                    "native positional identity {case:?} depth={DEPTH} restored/formatted/dropped"
                );
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

struct Count(usize);
impl Write for Count {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0 += text.matches("EffectiveIdRead").count();
        Ok(())
    }
}

#[test]
#[trace("FR-356-AC-14", "FR-267-AC-30", "FR-535-AC-1", "FR-535-AC-3")]
fn native_result_actual_temporal_identity_owners_read_format_restore_and_drop_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            for (model, in_binding, undefined) in [
                (false, false, false),
                (true, false, false),
                (true, true, false),
                (true, false, true),
            ] {
                let marker = json!("IDENTITY");
                let temporal = if model {
                    counterexample(marker, in_binding, undefined)
                } else {
                    premise(marker)
                };
                let bytes = serde_json::to_string(&envelope(temporal, model, undefined))
                    .unwrap()
                    .replace("\"IDENTITY\"", &deep_identity(DEPTH))
                    .into_bytes();
                let record =
                    read_native_run_result_bounded(&bytes, NativeRunLimits::UNBOUNDED).unwrap();
                let NativeRunResult::Clause(record) = record else {
                    panic!("clause result")
                };
                let temporal = record.temporal().unwrap();
                let identity = match temporal {
                    TemporalRecord::MissingFairnessPremise { constraint } => {
                        &constraint.operation.declaring_type
                    }
                    TemporalRecord::Violated { counterexample, .. }
                    | TemporalRecord::Undefined { counterexample, .. } => {
                        if in_binding {
                            let bounds = crate::route::test_bounds();
                            let storage = filament_exact::StorageBudget::new(
                                filament_exact::StorageClass::Builder,
                                crate::route::DEFAULT_BUILDER_BYTES,
                            );
                            let typed = counterexample.model_over_binding().unwrap().typed(&bounds, &storage).unwrap();
                            assert_eq!(typed.object_type().owner_chain().len(), DEPTH + 1);
                            // The binding owns the exact same EffectiveIdRead type.
                            counterexample
                                .model_over_binding()
                                .unwrap()
                                .object_type_ref()
                        } else {
                            &counterexample.fairness[0].operation.declaring_type
                        }
                    }
                    other => panic!("identity-bearing temporal row: {other:?}"),
                };
                let mut levels = 0;
                let mut leaf = identity;
                while let Some(owner) = leaf.fixture_owner() {
                    levels += 1;
                    leaf = owner;
                }
                assert_eq!(levels, DEPTH);
                assert_eq!(leaf.fixture_original().node, "sentinel-leaf");
                let bounds = crate::route::test_bounds();
                let storage = filament_exact::StorageBudget::new(
                    filament_exact::StorageClass::Builder,
                    crate::route::DEFAULT_BUILDER_BYTES,
                );
                let typed = identity.typed(&bounds, &storage).unwrap();
                assert_eq!(typed.owner_chain().len(), DEPTH + 1);
                assert_eq!(typed.owner_chain()[0].node(), "sentinel-leaf");
                let mut count = Count(0);
                write!(&mut count, "{identity:?}").unwrap();
                assert_eq!(count.0, DEPTH + 1);
                drop(typed);
                drop(record);
            }
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
#[trace("FR-356-AC-14", "FR-535-AC-2", "FR-535-AC-3")]
fn native_temporal_ingress_keeps_envelope_precedence_and_reader_bounds() {
    let value = envelope(premise(id()), false, false);
    let bytes = serde_json::to_vec(&value).unwrap();
    assert!(read_native_run_result_bounded(&bytes, NativeRunLimits::UNBOUNDED).is_ok());
    let input = NativeRunLimits {
        max_input_bytes: 1,
        max_working_bytes: u64::MAX,
    };
    assert!(matches!(
        read_native_run_result_bounded(&bytes, input),
        Err(NativeRunReadError::Read(_))
    ));
    let working = NativeRunLimits {
        max_input_bytes: u64::MAX,
        max_working_bytes: 1,
    };
    assert!(matches!(
        read_native_run_result_bounded(&bytes, working),
        Err(NativeRunReadError::WorkingBytes { .. })
    ));
    let mut malformed = value;
    malformed["disposition"]["temporal"]["constraint"]["operation"]["declaring_type"] = json!({});
    malformed["usage"] = json!(null);
    let result = read_native_run_result_bounded(
        &serde_json::to_vec(&malformed).unwrap(),
        NativeRunLimits::UNBOUNDED,
    );
    assert!(
        matches!(result, Err(NativeRunReadError::MalformedMember { member, .. }) if member == "usage")
    );
    let duplicate = String::from_utf8(bytes).unwrap().replace(
        "\"owner_effective_type\":null",
        "\"owner_effective_type\":null,\"owner_effective_type\":null",
    );
    assert!(matches!(
        read_native_run_result_bounded(duplicate.as_bytes(), NativeRunLimits::UNBOUNDED),
        Err(NativeRunReadError::Read(_))
    ));
}
