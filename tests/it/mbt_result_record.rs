// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-190 "Result record" (QSL-3637): the direct model-based test run
//! writes exactly the record the spec tables state, and the strict reader
//! refuses a record that deviates from them, naming the member. Every
//! expected value is written from the spec text.

use super::request_surface_s1_16::{
    model_based_run_bounded, model_based_run_of, passing_model_based_run, run, source,
    write_request, MODEL_HEADER, VALUE_HEADER,
};
use crate::support::config_version_spine::{spine, Case};
use crate::support::route_result::{canonical, read_back};
use base64::Engine as _;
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

/// FR-190-AC-9: `max_cases` is a Count, so 2^53 refuses and 2^53 - 1 is
/// admitted.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-9")]
fn max_cases_is_admitted_up_to_a_count() {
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
    let refuted =
        format!("{VALUE_HEADER}predicate Nonneg using v (q: Int[0, 3]): Boolean {{ false }}\n");
    let (code, value) = run(
        &refuted,
        false,
        (
            "model_based_test",
            json!({"clause": "Nonneg", "seed": 7, "max_cases": 9_007_199_254_740_991_u64}),
        ),
    );
    assert_eq!(code, 10, "{value}");
    assert_eq!(
        value["model_based_test"]["limits"]["max_cases"], 9_007_199_254_740_991_u64,
        "{value}"
    );
}

/// FSpec FR-190-AC-28: a seed above 2^53 is written as its decimal string.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-28")]
fn the_largest_seed_is_written_as_its_decimal_string() {
    let unit =
        format!("{VALUE_HEADER}predicate Nonneg using v (q: Int[0, 3]): Boolean {{ q >= 0 }}\n");
    let (code, value) = run(
        &unit,
        false,
        (
            "model_based_test",
            json!({"clause": "Nonneg", "seed": 18_446_744_073_709_551_615_u64, "max_cases": 10}),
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
#[trace(
    "FSpec-TC-1600",
    "FSpec-FR-190-AC-25",
    "FSpec-FR-190-AC-26",
    "FSpec-FR-190-AC-28"
)]
fn the_strict_reader_refuses_a_record_that_deviates_from_the_table() {
    let (_, value) = nonneg("q >= 0");
    read_back::<ModelBasedTestDocument>(&value, read_model_based_test_result);
    let refused = |edit: &dyn Fn(&mut Value)| -> String {
        let mut changed = value.clone();
        edit(&mut changed["model_based_test"]);
        match read_model_based_test_result(&canonical(&changed), NativeRunLimits::UNBOUNDED) {
            Err(error) => error.to_string(),
            Ok(_) => panic!(
                "the deviating record was read: {}",
                changed["model_based_test"]
            ),
        }
    };
    for (name, edit) in [
        (
            "status",
            Box::new(|r: &mut Value| r["status"] = json!("tested")) as Box<dyn Fn(&mut Value)>,
        ),
        (
            "evidence",
            Box::new(|r: &mut Value| r["evidence"] = json!("tested")),
        ),
        (
            "verdict",
            Box::new(|r: &mut Value| r["verdict"] = Value::Null),
        ),
        ("domain", Box::new(|r: &mut Value| r["domain"] = json!("d"))),
        (
            "operations",
            Box::new(|r: &mut Value| r["operations"] = Value::Null),
        ),
        (
            "coverage",
            Box::new(|r: &mut Value| r["coverage"] = Value::Null),
        ),
        (
            "discarded_by",
            Box::new(|r: &mut Value| {
                r["cases"]["discarded_by"]
                    .as_object_mut()
                    .unwrap()
                    .remove("no-check-point");
            }),
        ),
        (
            "max_cases",
            Box::new(|r: &mut Value| r["limits"]["max_cases"] = json!(0)),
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

const POST: &str = "post Never using v on Config::ConfigVersion::attemptUpdate { false }\n";

/// FR-190 "Case accounting": with no implementation binding the goal of a
/// `postcondition` is that the clause is defined, so a defined clause that is
/// false at every step passes.
#[test]
#[trace("FSpec-TC-1600")]
fn a_defined_false_postcondition_with_no_binding_is_tested() {
    let (code, value) = model_based_run_of(POST, "Never");
    assert_eq!(code, 0, "{value}");
    assert_eq!(value["model_based_test"]["result"], "tested", "{value}");
}

/// A `postcondition` whose operation has an implementation binding needs the
/// implementation's outcomes, which this runner cannot produce: it settles
/// `unsupported` and is never `tested` against the contract relation.
#[test]
#[trace("FSpec-TC-1600")]
fn a_bound_postcondition_is_unsupported() {
    let clauses = format!(
        "{POST}abstraction A using v {{\n\
         type Config::ConfigVersion to \"store::Version\" {{ versionNumber to \"number\"; }};\n\
         population Config::config_history to \"store::history\";\n\
         operation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n\
         }}\n"
    );
    let (code, value) = model_based_run_of(&clauses, "Never");
    assert_eq!(code, 21, "{value}");
    let record = &value["model_based_test"];
    assert_eq!(record["result"], "unsupported", "{value}");
    assert_eq!(
        record["diagnostic"],
        json!({"code": "unsupported_projection",
            "cause": "unsupported-requested-capability",
            "detail": {"kind": "operation-contract", "form": "clause",
                "reason": "no-implementation-engine"}}),
        "{value}"
    );
    assert_eq!(record.get("cause"), None, "{value}");
    assert_eq!(record["cases"]["generated"], 0, "{value}");
    assert_eq!(record["operations"], Value::Null, "{value}");
    assert_eq!(read_edited(&value, &|_| ()), None);
}

/// Read `value` with `edit` applied to its record; the refusal's text, or
/// `None` when the reader accepts it.
fn read_edited(value: &Value, edit: &dyn Fn(&mut Value)) -> Option<String> {
    let mut changed = value.clone();
    edit(&mut changed["model_based_test"]);
    read_model_based_test_result(&canonical(&changed), NativeRunLimits::UNBOUNDED)
        .err()
        .map(|error| error.to_string())
}

/// FSpec FR-190 "Result record": a `refuted` record whose retained case has
/// no value names its `undefined-evaluation` cause; the reader refuses the
/// record without it, and the cause beside another disposition.
#[test]
fn the_strict_reader_requires_the_undefined_evaluation_cause() {
    let (_, value) = nonneg("q <= 2");
    let cause = json!({"type": "undefined-evaluation", "cause": "division-by-zero",
        "where": {"locus": {"node": value["model_based_test"]["clause"],
            "occurrence": {"role": "expression", "ordinal": 0}}}});
    let undefined = |record: &mut Value| {
        record["retained"]["disposition"] = json!("undefined-evaluation");
    };
    assert_eq!(
        read_edited(&value, &|r| {
            undefined(r);
            r["cause"] = cause.clone();
        }),
        None
    );
    let refused = read_edited(&value, &undefined).expect("no cause is refused");
    assert!(refused.contains("cause"), "{refused}");
    let refused = read_edited(&value, &|r| r["cause"] = cause.clone())
        .expect("a cause beside another disposition is refused");
    assert!(refused.contains("cause"), "{refused}");
    // The state model form of `where` is not read.
    let (_, state) = model_based_run_of(
        "invariant Never using v on Config::ConfigVersion at current { false }\n",
        "Never",
    );
    assert_eq!(read_edited(&state, &|_| ()), None, "{state}");
    let refused = read_edited(&state, &|r| {
        undefined(r);
        r["cause"] = cause.clone();
    })
    .expect("the disposition over a state model is refused");
    assert!(refused.contains("retained.disposition"), "{refused}");
}

/// FSpec FR-485 "Counterexample": the reader decodes the shared
/// `contract-counterexample` document, refusing a missing nullable member, an
/// unknown member and an obligation outside the document's.
#[test]
#[trace("FSpec-TC-974")]
fn the_strict_reader_decodes_the_shared_contract_counterexample() {
    let (_, value) = model_based_run_of(
        "invariant Never using v on Config::ConfigVersion at current { false }\n",
        "Never",
    );
    let record = &value["model_based_test"];
    let state = json!({"type": "record", "name": "n", "fields": []});
    let document = json!({
        "type": "contract-counterexample", "obligation": "definedness",
        "violated": {"node": record["clause"],
            "occurrence": {"role": "claim", "ordinal": 0}},
        "bound": false,
        "executions": [{"operation": record["clause"], "context_object": null,
            "pre_state": state,
            "arguments": [{"parameter": "p", "value": {"type": "boolean", "value": true}}],
            "result": null, "post_state": null}]
    });
    let contract = |r: &mut Value| r["counterexample"] = document.clone();
    assert_eq!(read_edited(&value, &contract), None);
    for edit in [
        &(|c: &mut Value| {
            c["executions"][0]
                .as_object_mut()
                .expect("an execution")
                .remove("post_state");
        }) as &dyn Fn(&mut Value),
        &(|c: &mut Value| {
            c["executions"][0]
                .as_object_mut()
                .expect("an execution")
                .remove("context_object");
        }),
        &|c: &mut Value| c["executions"][0]["x"] = json!(1),
        &|c: &mut Value| c["obligation"] = json!("other"),
        &|c: &mut Value| c["executions"][0]["arguments"][0]["parameter"] = json!(0),
    ] {
        let refused = read_edited(&value, &|r| {
            contract(r);
            edit(&mut r["counterexample"]);
        });
        assert!(refused.is_some(), "{refused:?}");
    }
}

/// FSpec FR-190-AC-32: a state clause trace is written with its FR-364
/// members.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-32")]
fn a_state_clause_counterexample_is_written_as_an_fr364_trace() {
    let (code, value) = model_based_run_bounded(
        "pre CanStep using v on Config::ConfigVersion::attemptUpdate \
         { self.versionNumber <= 5 }\n\
         post Step using v on Config::ConfigVersion::attemptUpdate \
         { self.versionNumber = pre(self.versionNumber) + 1 }\n\
         invariant Low using v on Config::ConfigVersion at current \
         { self.versionNumber <= 5 }\n",
        "Low",
        6,
    );
    assert_eq!(code, 10, "{value}");
    let record = &value["model_based_test"];
    let trace = &record["counterexample"];
    assert_eq!(trace["trace"], "model", "{value}");
    assert_eq!(trace["kind"], "formula", "{value}");
    assert_eq!(trace["initial_state"], 0, "{value}");
    let steps = trace["prefix"].as_array().expect("prefix").len();
    assert!(steps > 0, "{value}");
    assert_eq!(trace["loop"], json!([]), "{value}");
    assert_eq!(trace["fairness"], json!([]), "{value}");
    assert_eq!(trace["interval"], Value::Null, "{value}");
    assert_eq!(trace["trace_position"], json!(steps), "{value}");
    assert!(trace["over_binding"].is_object(), "{value}");
    assert_eq!(
        record["retained"]["disposition"], "invariant-violated",
        "{value}"
    );
}

/// FSpec FR-190-AC-28: `limits.max_trace_length` is a decimal string, never a
/// number; and the strict reader refuses a counterexample whose form is not
/// the clause kind's.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-28")]
fn the_strict_reader_refuses_a_number_length_and_a_foreign_counterexample_form() {
    let refused = |value: &Value, member: &str, edit: &dyn Fn(&mut Value)| {
        let mut changed = value.clone();
        edit(&mut changed["model_based_test"]);
        let error = read_model_based_test_result(&canonical(&changed), NativeRunLimits::UNBOUNDED)
            .err()
            .expect("the deviating record is refused");
        assert!(error.to_string().contains(member), "{member}: {error}");
    };
    let (_, state) = passing_model_based_run();
    refused(&state, "max_trace_length", &|r| {
        r["limits"]["max_trace_length"] = json!(4)
    });
    let (_, assignments) = nonneg("q <= 2");
    let (_, trace) = model_based_run_of(
        "invariant Never using v on Config::ConfigVersion at current { false }\n",
        "Never",
    );
    // The unedited trace record, with its `over` binding, is read.
    assert_eq!(read_edited(&trace, &|_| ()), None, "{trace}");
    refused(&trace, "counterexample", &|r| {
        r["counterexample"]["over_binding"] = json!("c1")
    });
    // A `reference` tag alone, or beside a member the reference does not
    // have, is no typed reference.
    refused(&trace, "counterexample", &|r| {
        r["counterexample"]["over_binding"] = json!({"type": "reference"})
    });
    refused(&trace, "counterexample", &|r| {
        r["counterexample"]["over_binding"]["extra"] = json!(1)
    });
    let foreign_trace = trace["model_based_test"]["counterexample"].clone();
    refused(&assignments, "counterexample", &|r| {
        r["counterexample"] = foreign_trace.clone()
    });
    let foreign_values = assignments["model_based_test"]["counterexample"].clone();
    refused(&trace, "counterexample", &|r| {
        r["counterexample"] = foreign_values.clone()
    });
}

/// The `native-run/1` run of `clauses` over the spine model rebuilt as FR-190's
/// counter: `VersionNumber` is `Int[0, max]`, `ConfigVersion` has no other
/// field, `operations` are its operations (each with at most one parameter
/// `delta: Int[1, 6]`, modifying `versionNumber`), and the initial state is the
/// one object at `versionNumber` 0. The unit declares `profiles` before the
/// model header's `model` line.
fn counter_run(
    max: u32,
    operations: &[(&str, bool)],
    profiles: &str,
    clauses: &str,
    member: (&str, Value),
) -> (u8, Value) {
    const VERSION: &str = "ix://example/config-version/VersionNumber";
    const BY: &str = "ix://example/config-version/By";
    let mut model: Value =
        serde_json::from_str(spine::DOMAIN_PACKAGE).expect("the shared model is JSON");
    let types = model["types"].as_array_mut().expect("types");
    let version = types
        .iter_mut()
        .find(|ty| ty["identity"] == VERSION)
        .expect("VersionNumber");
    version["constraints"][1]["operands"]["value"] = json!(max.to_string());
    let mut by = version.clone();
    by["identity"] = json!(BY);
    by["displayName"] = json!(BY);
    for (index, (keyword, value)) in [("min", "1"), ("max", "6")].into_iter().enumerate() {
        by["constraints"][index]["identity"] = json!(format!("{BY}/constraints/{keyword}"));
        by["constraints"][index]["operands"]["value"] = json!(value);
    }
    let object = types
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("ConfigVersion");
    object["fields"]
        .as_array_mut()
        .expect("fields")
        .retain(|field| field["name"] == "versionNumber");
    let template = object["operations"][0].clone();
    let field = object["fields"][0].clone();
    object["operations"] = operations
        .iter()
        .map(|(name, takes_by)| {
            let identity = format!("ix://example/config-version/ConfigVersion/{name}");
            let mut operation = template.clone();
            operation["identity"] = json!(identity);
            operation["name"] = json!(name);
            operation
                .as_object_mut()
                .expect("an operation")
                .remove("returns");
            if *takes_by {
                let mut parameter = field.clone();
                parameter["identity"] = json!(format!("{identity}/delta"));
                parameter["name"] = json!("delta");
                parameter["typeRef"] = json!(BY);
                operation["params"] = json!([parameter]);
            }
            operation
        })
        .collect();
    types.push(by);

    let directory = tempfile::tempdir().expect("a directory");
    spine::write(directory.path(), Case::Healthy).expect("the spine files");
    std::fs::write(
        directory.path().join("spine-model.semantic-ir.json"),
        serde_json::to_vec(&model).expect("the model serializes"),
    )
    .expect("the model is written");
    let mut snapshot: Value = serde_json::from_slice(
        &std::fs::read(directory.path().join("spine-snapshot.json")).expect("a snapshot"),
    )
    .expect("a JSON snapshot");
    snapshot["anchor"] = json!({"kind": "initialization", "name": "start"});
    let population = &mut snapshot["populations"][0];
    let mut only = population["objects"][0].clone();
    only["fields"] = json!({"versionNumber": {"integer": "0"}});
    population["objects"] = json!([only]);
    std::fs::write(
        directory.path().join("s.json"),
        serde_json::to_vec(&snapshot).expect("the snapshot serializes"),
    )
    .expect("the snapshot is written");
    std::fs::write(
        directory.path().join("unit.native"),
        format!(
            "{}{clauses}",
            MODEL_HEADER.replace("model Config", &format!("{profiles}model Config"))
        ),
    )
    .expect("the unit is written");
    let mut request = json!({
        "models": [{"format": "semantic-ir/2.0.0",
            "source": source("spine-model.semantic-ir.json")}],
        "program": {"source": source("unit.native")}});
    request[member.0] = member.1;
    write_request(
        directory.path(),
        &json!({"format": "native-run/1", "request": request}),
    )
}

/// FR-190-AC-15's model and clauses with FR-190-AC-16's `jam`, run for
/// `clause` with seed 7, `max_cases` 100 and `max_trace_length` 8.
fn inc_jam_run(clause: &str) -> (u8, Value) {
    counter_run(
        5,
        &[("inc", true), ("jam", false)],
        "",
        "pre CanInc using v on Config::ConfigVersion::inc { self.versionNumber + delta <= 5 }\n\
         post Inc using v on Config::ConfigVersion::inc { self.versionNumber <= 5 }\n\
         pre CanJam using v on Config::ConfigVersion::jam { self.versionNumber > 5 }\n\
         post Jam using v on Config::ConfigVersion::jam { self.versionNumber = 0 }\n",
        (
            "model_based_test",
            json!({"clause": clause, "seed": 7, "max_cases": 100,
                "max_trace_length": 8, "initial": "s.json"}),
        ),
    )
}

/// The record's partition entry of `kind` whose value is the integer `value`.
fn partition<'a>(record: &'a Value, kind: &str, value: &str) -> &'a Value {
    record["partitions"]
        .as_array()
        .expect("partitions")
        .iter()
        .find(|entry| {
            entry["kind"] == kind && entry["value"] == json!({"type": "integer", "value": value})
        })
        .unwrap_or_else(|| panic!("a {kind} {value} partition: {record}"))
}

/// FSpec FR-190-AC-38 and AC-39: the postcondition run of `inc` writes its
/// partition entries with their root, typed value and status members, and
/// `checks.skipped` as exactly its two counts.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-38", "FSpec-FR-190-AC-39")]
fn a_state_model_run_writes_partition_entries_and_skipped_counts() {
    let (code, value) = inc_jam_run("Inc");
    assert_eq!(code, 0, "{value}");
    read_back(&value, read_model_based_test_result);
    let record = &value["model_based_test"];
    let upper = partition(record, "upper-endpoint", "6");
    // `M`: the model's node identity, which the spec leaves symbolic.
    let m = upper["root"]["node"].clone();
    assert!(m.is_object(), "{value}");
    assert_ne!(m, record["clause"], "{value}");
    assert_eq!(
        upper,
        &json!({"root": {"node": m, "path": [1, 0, 0]}, "kind": "upper-endpoint",
            "value": {"type": "integer", "value": "6"}, "status": "uncovered",
            "reason": "precondition-false", "bounds": []}),
        "{value}"
    );
    assert_eq!(
        partition(record, "lower-refusal", "-1"),
        &json!({"root": {"node": m, "path": [0, 0]}, "kind": "lower-refusal",
            "value": {"type": "integer", "value": "-1"}, "status": "refused",
            "first_case": 0}),
        "{value}"
    );
    let skipped = record["checks"]["skipped"].as_object().expect("an object");
    assert_eq!(
        skipped.keys().collect::<Vec<_>>(),
        ["invariant-false", "precondition-false"],
        "{value}"
    );
    assert!(skipped.values().all(Value::is_u64), "{value}");
}

/// The Huge value clause of FR-190-AC-22, whose count table is past
/// `accounting.work_units`.
fn huge_run() -> (u8, Value) {
    let unit = format!(
        "{VALUE_HEADER}predicate Huge using v (t: Text[0, 1099511627776; nfc]): Boolean \
         {{ size(t) >= 0 }}\n"
    );
    run(
        &unit,
        false,
        (
            "model_based_test",
            json!({"clause": "Huge", "seed": 7, "max_cases": 30}),
        ),
    )
}

/// FSpec FR-190-AC-35: a written `cause` is a `type`-keyed object, for the
/// `jam` run and for the run past `accounting.work_units`.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-35")]
fn a_written_cause_is_a_type_keyed_object() {
    let (code, value) = inc_jam_run("Jam");
    assert_eq!(code, 22, "{value}");
    read_back(&value, read_model_based_test_result);
    assert_eq!(
        value["model_based_test"]["cause"],
        json!({"type": "no-evaluated-case"}),
        "{value}"
    );

    let (code, value) = huge_run();
    assert_eq!(code, 22, "{value}");
    read_back(&value, read_model_based_test_result);
    let record = &value["model_based_test"];
    assert_eq!(record["result"], "incomplete", "{value}");
    assert_eq!(
        record["cause"],
        json!({"type": "limit-reached", "limit": "work_units",
            "setting": "accounting.work_units", "value": 1_000_000}),
        "{value}"
    );
    assert_eq!(record["cases"]["generated"], 0, "{value}");
}

/// FSpec FR-190-AC-24: the reader refuses the `Nonneg` record with `cases` or
/// `provenance.max_value_bits` removed, naming the member.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-24")]
fn the_strict_reader_refuses_a_removed_required_member() {
    let (_, value) = nonneg("q >= 0");
    let refused = read_edited(&value, &|record| {
        record.as_object_mut().expect("a record").remove("cases");
    })
    .expect("a record without `cases` is refused");
    assert!(refused.contains("missing field `cases`"), "{refused}");
    let refused = read_edited(&value, &|record| {
        record["provenance"]
            .as_object_mut()
            .expect("provenance")
            .remove("max_value_bits");
    })
    .expect("a record without `max_value_bits` is refused");
    assert!(
        refused.starts_with(
            "invalid member model_based_test.provenance: missing field `max_value_bits`"
        ),
        "{refused}"
    );
}

/// FSpec FR-190-AC-36: the reader refuses a bare string `cause` and a `cause`
/// keyed by `kind`, naming `cause`.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-36")]
fn the_strict_reader_refuses_a_cause_that_is_not_type_keyed() {
    let (_, value) = inc_jam_run("Jam");
    assert_eq!(read_edited(&value, &|_| ()), None, "{value}");
    for cause in [
        json!("no-evaluated-case"),
        json!({"kind": "no-evaluated-case"}),
    ] {
        let refused = read_edited(&value, &|record| record["cause"] = cause.clone())
            .expect("the cause is refused");
        assert!(refused.contains("model_based_test.cause"), "{refused}");
    }
}

/// The run of a value clause over `x: Integer` and `t: Text[0, 4; nfc]` with `body`,
/// seed 7, `max_cases` 30 and `max_value_bits` 8.
fn text_run(body: &str) -> (u8, Value) {
    let unit = format!(
        "{VALUE_HEADER}predicate Sized using v (x: Integer, t: Text[0, 4; nfc]): Boolean {{ {body} }}\n"
    );
    run(
        &unit,
        false,
        (
            "model_based_test",
            json!({"clause": "Sized", "seed": 7, "max_cases": 30, "max_value_bits": 8}),
        ),
    )
}

/// FSpec FR-190-AC-40 and AC-41: the size bound of `x` and the `Text` endpoint
/// partition of `t` are written as typed members.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-40", "FSpec-FR-190-AC-41")]
fn a_value_run_over_text_writes_its_size_bound_and_text_partition() {
    let (code, value) = text_run("size(t) >= 0");
    assert_eq!(code, 0, "{value}");
    read_back(&value, read_model_based_test_result);
    let record = &value["model_based_test"];
    // `C`: the clause's node identity.
    let c = record["clause"].clone();
    assert_eq!(
        record["provenance"]["size_bounded"],
        json!([{"root": {"node": c, "path": [0]}, "measures": ["value"], "values": "511"}]),
        "{value}"
    );
    let of_t: Vec<&Value> = record["partitions"]
        .as_array()
        .expect("partitions")
        .iter()
        .filter(|entry| entry["root"]["path"] == json!([1]))
        .collect();
    let kinds: Vec<&str> = of_t
        .iter()
        .filter_map(|entry| entry["kind"].as_str())
        .collect();
    assert_eq!(
        kinds,
        [
            "empty",
            "singleton",
            "upper-endpoint",
            "upper-refusal",
            "normalization",
            "normalization",
            "normalization",
            "normalization",
            "normalization"
        ],
        "{value}"
    );
    let upper = of_t[2];
    assert_eq!(
        upper["value"],
        json!({"type": "text", "value": "\u{0}\u{0}\u{0}\u{0}"}),
        "{value}"
    );
    assert_eq!(
        upper
            .as_object()
            .expect("an entry")
            .keys()
            .collect::<Vec<_>>(),
        ["first_case", "kind", "root", "status", "value"],
        "{value}"
    );
}

/// FSpec FR-190-AC-42: a refuted `Text` clause retains `t` as a typed text of
/// length 4.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-42")]
fn a_refuted_text_clause_retains_a_typed_text() {
    let (code, value) = text_run("size(t) < 4");
    assert_eq!(code, 10, "{value}");
    read_back(&value, read_model_based_test_result);
    let record = &value["model_based_test"];
    assert_eq!(record["result"], "refuted", "{value}");
    let values = record["counterexample"]["values"]
        .as_array()
        .expect("values");
    let t = values
        .iter()
        .find(|entry| entry["value"]["type"] == "text")
        .expect("a text assignment");
    let text = t["value"]["value"].as_str().expect("a text");
    assert_eq!(text.chars().count(), 4, "{value}");
}

/// FSpec FR-190-AC-33: a liveness clause false at a terminal state is written
/// with a `loop` of the one terminal-stutter step, whose state has `value` 2.
#[test]
#[trace("FSpec-TC-1600", "FSpec-FR-190-AC-33")]
fn a_terminal_stutter_loop_is_written_as_one_step() {
    let (code, value) = counter_run(
        2,
        &[("inc", false)],
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n",
        "pre CanInc using v on Config::ConfigVersion::inc { self.versionNumber < 2 }\n\
         post Inc using v on Config::ConfigVersion::inc \
         { self.versionNumber = pre(self.versionNumber) + 1 }\n\
         temporal Live using inf over (c: Config::ConfigVersion) on origin \
         { eventually holds(convert<Integer>(c.versionNumber) = 3) }\n\
         verify Release using v {\n\
           check live claim Live method model_based_test domain Config::ConfigVersion bound 30;\n\
         }\n",
        (
            "verification_plan",
            json!({"plan": "Release", "execute": true, "initial": "s.json",
                "seed": 7, "max_trace_length": 8}),
        ),
    );
    assert_eq!(code, 10, "{value}");
    let step = &value["verification_plan"]["dispositions"]["live"];
    assert_eq!(step["status"], "refuted", "{value}");
    let document = json!({"format": "native-model-based-test-result/1",
        "model_based_test": step["result"]});
    read_back(&document, read_model_based_test_result);
    let trace = &step["result"]["counterexample"];
    let prefix = trace["prefix"].as_array().expect("a prefix");
    assert_eq!(prefix.len(), 2, "{value}");
    // FR-120: an operation is written as its identity text.
    let inc = r#"{"node":"ix://example/config-version/ConfigVersion/inc","package":"example/config-version"}"#;
    for step in prefix {
        assert_eq!(step["transition"]["type"], "transition", "{value}");
        assert_eq!(step["transition"]["operation"], inc, "{value}");
    }
    let looped = trace["loop"].as_array().expect("a loop");
    assert_eq!(looped.len(), 1, "{value}");
    let state = looped[0]["post_state"]["key"]
        .as_str()
        .expect("a state key");
    assert_eq!(
        looped[0],
        json!({"transition": {"type": "terminal-stutter"}, "post_state": {"key": state}}),
        "{value}"
    );
    let bytes = base64::engine::general_purpose::URL_SAFE_NO_PAD
        .decode(state)
        .expect("a base64url key");
    let state: Value = serde_json::from_slice(&bytes).expect("a canonical state");
    assert_eq!(
        state.pointer("/semantic/entries/0/value/entries/0/value/fields"),
        Some(&json!([{"name": "versionNumber",
            "value": {"type": "integer", "value": "2"}}])),
        "{state}"
    );
}

/// FR-752: the direct request selects a value clause over `Integer`, `Int`
/// and `Text` parameters, and refuses one with a `Boolean` parameter.
#[test]
#[trace("FR-752")]
fn a_value_clause_with_a_boolean_parameter_is_refused() {
    let unit = format!("{VALUE_HEADER}predicate Flag using v (b: Boolean): Boolean {{ b }}\n");
    let (code, refusal) = run(
        &unit,
        false,
        (
            "model_based_test",
            json!({"clause": "Flag", "seed": 7, "max_cases": 10}),
        ),
    );
    assert_eq!(code, 20, "{refusal}");
    assert_eq!(refusal["code"], "invalid_runtime_input", "{refusal}");
    assert_eq!(refusal["cause"], "invalid-value", "{refusal}");
    assert_eq!(
        refusal["details"]["path"], "/model_based_test/clause",
        "{refusal}"
    );
}
