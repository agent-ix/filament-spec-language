// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-190 "Result record" (QSL-3637): the direct model-based test run
//! writes exactly the record the spec tables state, and the strict reader
//! refuses a record that deviates from them, naming the member. Every
//! expected value is written from the spec text.

use super::request_surface_s1_16::{passing_model_based_run, run, VALUE_HEADER};
use crate::support::route_result::{canonical, read_back};
use fsl_command::command::{read_model_based_test_result, ModelBasedTestDocument};
use fsl_replay::spine::NativeRunLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};

/// The run of FR-190's `Nonneg` example (`q: Int[0, 3]`, body `q >= 0`, seed 7,
/// `max_cases` 10), with `body` as the clause body.
fn nonneg(body: &str) -> (u8, Value) {
    let unit =
        format!("{VALUE_HEADER}predicate Nonneg using v (q: Int[0, 3]): Boolean {{ {body} }}\n");
    run(
        &unit,
        false,
        (
            "model_based_test",
            json!({"clause": "Nonneg", "seed": 7, "max_cases": 10}),
        ),
    )
}

/// FR-190-AC-23: the `Nonneg` run writes exactly the example record.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-23")]
fn the_nonneg_run_writes_exactly_the_spec_example_record() {
    let (code, value) = nonneg("q >= 0");
    assert_eq!(code, 0, "{value}");
    let record = &value["model_based_test"];
    // `C`: the clause's node identity, which the spec leaves symbolic.
    let c = record["clause"].clone();
    assert!(c.is_object(), "{value}");
    let root = json!({"node": c, "path": [0]});
    let expected = json!({
        "package": "test:s1-16:unit.native",
        "clause": c,
        "profile": {"authority": "agent-ix", "identity": "filament.simulation.sampler/v1"},
        "result": "tested",
        "cases": {
            "generated": 10, "passed": 8, "failed": 0, "discarded": 2,
            "discarded_by": {
                "domain-refusal": {"count": 2, "first_case": 0},
                "precondition-false": {"count": 0, "first_case": null},
                "invariant-false": {"count": 0, "first_case": null},
                "no-check-point": {"count": 0, "first_case": null}
            }
        },
        "checks": {"evaluated": 8,
            "skipped": {"precondition-false": 0, "invariant-false": 0}},
        "limits": {"max_cases": 10},
        "provenance": {"seed": "7", "max_value_bits": null, "size_bounded": []},
        "partitions": [
            {"root": root, "kind": "lower-refusal",
             "value": {"type": "integer", "value": "-1"},
             "status": "refused", "first_case": 0},
            {"root": root, "kind": "lower-endpoint",
             "value": {"type": "integer", "value": "0"},
             "status": "covered", "first_case": 1},
            {"root": root, "kind": "upper-endpoint",
             "value": {"type": "integer", "value": "3"},
             "status": "covered", "first_case": 2},
            {"root": root, "kind": "upper-refusal",
             "value": {"type": "integer", "value": "4"},
             "status": "refused", "first_case": 3}
        ],
        "partition_coverage": {"status": "complete", "uncovered": {}}
    });
    assert_eq!(record, &expected, "{value}");
}

/// FR-190-AC-24 and the retained member: `q <= 2` refutes at `q` = 3, with
/// `retained` beside `counterexample`, no `cause` and FR-331 assignments.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-30")]
fn the_refuted_nonneg_run_retains_a_one_minimal_assignment() {
    let (code, value) = nonneg("q <= 2");
    assert_eq!(code, 10, "{value}");
    let record = &value["model_based_test"];
    assert_eq!(record["result"], "refuted", "{value}");
    assert!(record.get("cause").is_none(), "{value}");
    assert_eq!(
        record["retained"],
        json!({"minimality": "1-minimal", "replay": "reproduced",
            "disposition": "predicate-false"}),
        "{value}"
    );
    let counterexample = &record["counterexample"];
    assert_eq!(counterexample["type"], "assignments", "{value}");
    let values = counterexample["values"].as_array().expect("values");
    assert_eq!(values.len(), 1, "{value}");
    assert_eq!(
        values[0]["value"],
        json!({"type": "integer", "value": "3"}),
        "{value}"
    );
    assert!(values[0]["parameter"].is_object(), "{value}");
    assert!(values[0].get("debug").is_none(), "{value}");
}

/// FR-190-AC-9: `max_cases` is a Count, so 2^53 refuses; the seed above 2^53
/// is written as its decimal string.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-9")]
fn max_cases_above_a_count_refuses_and_a_large_seed_is_a_decimal_string() {
    let unit =
        format!("{VALUE_HEADER}predicate Nonneg using v (q: Int[0, 3]): Boolean {{ q >= 0 }}\n");
    let (code, refusal) = run(
        &unit,
        false,
        (
            "model_based_test",
            json!({"clause": "Nonneg", "seed": 7, "max_cases": 9_007_199_254_740_992_u64}),
        ),
    );
    assert_eq!(code, 20, "{refusal}");
    assert_eq!(refusal["code"], "invalid_runtime_input", "{refusal}");
    assert_eq!(refusal["cause"], "invalid-value", "{refusal}");
    let (code, value) = run(
        &unit,
        false,
        (
            "model_based_test",
            json!({"clause": "Nonneg", "seed": 18_446_744_073_709_551_615_u64,
                "max_cases": 9_007_199_254_740_991_u64 / 1_000_000_000_000}),
        ),
    );
    assert_eq!(code, 0, "{value}");
    assert_eq!(
        value["model_based_test"]["provenance"]["seed"], "18446744073709551615",
        "{value}"
    );
}

/// FR-190 "Result record": a clause over a state model writes
/// `limits.max_trace_length` as a decimal string, `provenance.value_bound_cuts`
/// `{count, first}`, `operations` and `coverage`, and no removed member.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-27")]
fn a_state_model_record_carries_the_state_model_members() {
    let (code, value) = passing_model_based_run();
    assert_eq!(code, 0, "{value}");
    let record = &value["model_based_test"];
    assert_eq!(record["package"], "test:s1-16:unit.native", "{value}");
    assert_eq!(
        record["limits"],
        json!({"max_cases": 50, "max_trace_length": "4"}),
        "{value}"
    );
    assert_eq!(record["provenance"]["seed"], "7", "{value}");
    assert_eq!(
        record["provenance"]["value_bound_cuts"]["count"], 0,
        "{value}"
    );
    assert!(
        record["provenance"]["value_bound_cuts"]["first"].is_null(),
        "{value}"
    );
    assert!(record["operations"].is_array(), "{value}");
    assert!(record["coverage"].is_object(), "{value}");
    assert_eq!(
        record["checks"]["skipped"],
        json!({"precondition-false": 0, "invariant-false": 0}),
        "{value}"
    );
    for removed in ["status", "evidence", "verdict", "domain"] {
        assert!(record.get(removed).is_none(), "{removed}: {value}");
    }
}

/// FR-190 "Result record": a value clause omits `operations`, `coverage`,
/// `limits.max_trace_length` and `provenance.value_bound_cuts`.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-26")]
fn a_value_clause_record_omits_the_state_model_members() {
    let (_, value) = nonneg("q >= 0");
    let record = &value["model_based_test"];
    for absent in [
        "operations",
        "coverage",
        "cause",
        "diagnostic",
        "counterexample",
        "retained",
    ] {
        assert!(record.get(absent).is_none(), "{absent}: {value}");
    }
    assert!(
        record["limits"].get("max_trace_length").is_none(),
        "{value}"
    );
    assert!(
        record["provenance"].get("value_bound_cuts").is_none(),
        "{value}"
    );
}

/// FR-190 "Result record": the strict reader refuses a record with a member
/// the table makes absent, `null` where it allows none, or a missing member,
/// naming the member.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-25","FSpec-FR-190-AC-26","FSpec-FR-190-AC-28")]
fn the_strict_reader_refuses_a_record_that_deviates_from_the_table() {
    let (_, value) = nonneg("q >= 0");
    read_back::<ModelBasedTestDocument>(&value, read_model_based_test_result);
    let refused = |edit: &dyn Fn(&mut Value)| -> String {
        let mut changed = value.clone();
        edit(&mut changed["model_based_test"]);
        match read_model_based_test_result(&canonical(&changed), NativeRunLimits::UNBOUNDED) {
            Err(error) => error.to_string(),
            Ok(_) => panic!("the deviating record was read: {}", changed["model_based_test"]),
        }
    };
    for (name, edit) in [
        (
            "status",
            Box::new(|r: &mut Value| r["status"] = json!("tested")) as Box<dyn Fn(&mut Value)>,
        ),
        (
            "operations",
            Box::new(|r: &mut Value| r["operations"] = json!([])),
        ),
        ("cause", Box::new(|r: &mut Value| r["cause"] = Value::Null)),
        (
            "counterexample",
            Box::new(|r: &mut Value| r["counterexample"] = Value::Null),
        ),
        (
            "max_trace_length",
            Box::new(|r: &mut Value| r["limits"]["max_trace_length"] = json!("4")),
        ),
        (
            "seed",
            Box::new(|r: &mut Value| r["provenance"]["seed"] = json!(7)),
        ),
        (
            "seed",
            Box::new(|r: &mut Value| r["provenance"]["seed"] = json!("07")),
        ),
        (
            "package",
            Box::new(|r: &mut Value| {
                r.as_object_mut().unwrap().remove("package");
            }),
        ),
    ] {
        let message = refused(&*edit);
        assert!(message.contains(name), "{name}: {message}");
    }
}

/// FR-190 "Result record" with FR-485 "Counterexample": a refuted
/// `postcondition` clause retains an FR-485 `contract-counterexample`, not an
/// FR-364 trace. Its states are FR-181 typed `record` values named by the
/// context's declaration identity whose fields are the context object's
/// fields, never FR-120 state keys; `bound` is false; one execution holds the
/// shrunk failing application.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-30")]
fn a_refuted_postcondition_retains_an_fr485_contract_counterexample() {
    use super::request_surface_s1_16::model_based_run_of;
    let (code, value) = model_based_run_of(
        "post Never using v on Config::ConfigVersion::attemptUpdate { false }\n",
        "Never",
    );
    assert_eq!(code, 10, "{value}");
    let record = &value["model_based_test"];
    assert_eq!(record["result"], "refuted", "{value}");
    assert_eq!(record["retained"]["disposition"], "model-check-failed", "{value}");
    let counterexample = &record["counterexample"];
    assert_eq!(counterexample["type"], "contract-counterexample", "{value}");
    assert_eq!(counterexample["obligation"], "postcondition", "{value}");
    assert_eq!(counterexample["bound"], false, "{value}");
    assert_eq!(counterexample["violated"]["node"], record["clause"], "{value}");
    // The occurrence is the clause's checked claim occurrence, as the contract checker writes it.
    assert_eq!(
        counterexample["violated"]["occurrence"],
        json!({"role": "claim", "ordinal": 0}),
        "{value}"
    );
    let executions = counterexample["executions"].as_array().expect("executions");
    assert_eq!(executions.len(), 1, "{value}");
    let execution = &executions[0];
    assert!(execution["operation"].is_object(), "{value}");
    assert_eq!(execution["arguments"], json!([]), "{value}");
    assert_eq!(execution["result"]["type"], "boolean", "{value}");
    // The declaration identity text FR-120 writes for the object type.
    let name = json!(
        r#"{"node":"ix://example/config-version/ConfigVersion","package":"example/config-version"}"#
    );
    for state in ["pre_state", "post_state"] {
        let state = &execution[state];
        assert_eq!(state["type"], "record", "{value}");
        assert_eq!(state["name"], name, "{value}");
        let fields: Vec<&Value> = state["fields"]
            .as_array()
            .expect("fields")
            .iter()
            .map(|field| &field["name"])
            .collect();
        assert_eq!(fields, [&json!("versionNumber"), &json!("parent")], "{value}");
        assert!(state.get("key").is_none(), "{value}");
    }
    assert_eq!(
        execution["pre_state"]["fields"][0]["value"]["type"], "integer",
        "{value}"
    );
}

/// FR-190 "Result record" with FR-485 "Counterexample": a `precondition`
/// undefined at an argument vector retains the `definedness` obligation,
/// which reads no post-state: `post_state` and `result` are `null`.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-30")]
fn an_undefined_precondition_retains_the_definedness_obligation() {
    use super::request_surface_s1_16::model_based_run_of;
    let (code, value) = model_based_run_of(
        "pre Defined using v on Config::ConfigVersion::attemptUpdate { (10 mod convert<Integer>(self.versionNumber)) = 1 }\n",
        "Defined",
    );
    assert_eq!(code, 10, "{value}");
    let counterexample = &value["model_based_test"]["counterexample"];
    assert_eq!(counterexample["type"], "contract-counterexample", "{value}");
    assert_eq!(counterexample["obligation"], "definedness", "{value}");
    assert_eq!(counterexample["bound"], false, "{value}");
    let execution = &counterexample["executions"][0];
    assert_eq!(execution["arguments"], json!([]), "{value}");
    assert!(execution["result"].is_null(), "{value}");
    assert!(execution["post_state"].is_null(), "{value}");
    assert_eq!(execution["pre_state"]["type"], "record", "{value}");
}

/// An undefined `postcondition` has no FR-485 obligation in FR-190, so the
/// writer refuses it explicitly, naming FR-190, rather than aborting silently
/// or writing an invented form.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-30")]
fn an_undefined_postcondition_is_refused_naming_fr190() {
    use super::request_surface_s1_16::model_based_run_of;
    let (code, value) = model_based_run_of(
        "post Undef using v on Config::ConfigVersion::attemptUpdate { (10 mod convert<Integer>(self.versionNumber)) = 1 }\n",
        "Undef",
    );
    assert_ne!(code, 0, "{value}");
    assert!(value.to_string().contains("FR-190"), "{value}");
    assert!(value["model_based_test"].is_null(), "{value}");
}
