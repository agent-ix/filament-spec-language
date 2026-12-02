// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-485-AC-19: the strict reader of a `contract-counterexample` state
//! record, over the states the FSpec check-arm vectors OC-25 to OC-31 write.

use fsl_eval::simulation::model::{ObjectShape, PopulationShape, StateRecordShape};
use fsl_replay::contract_check::state_read::{read_state_record, StateRecordRefusal};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn vectors() -> Vec<Value> {
    let bytes =
        filament_specification::published_file("proposals/backend-check-arm-v1/vectors.json")
            .expect("FSpec publishes the check-arm vectors");
    let document: Value = serde_json::from_slice(bytes).expect("the vectors are JSON");
    document["cases"].as_array().expect("cases").clone()
}

fn texts(value: &Value) -> Vec<String> {
    value
        .as_array()
        .expect("an array")
        .iter()
        .map(|entry| entry.as_str().expect("text").to_owned())
        .collect()
}

/// The reader's shape of the vector's context model, as the vector describes it.
fn shape_of(case: &Value) -> StateRecordShape {
    let model = &case["context_model"];
    let context = model["context"].as_str().expect("context").to_owned();
    let mut types = vec![ObjectShape {
        name: context.clone(),
        fields: texts(&model["object_fields"]),
    }];
    let mut covers = vec![context.clone()];
    if let Some(extra) = model["types"].as_object() {
        for (name, fields) in extra {
            types.push(ObjectShape {
                name: name.clone(),
                fields: texts(fields),
            });
            covers.push(name.clone());
        }
    }
    let populations = texts(&model["populations"])
        .into_iter()
        .chain(texts(&model["other_populations"]))
        .map(|name| PopulationShape {
            name,
            covers: covers.clone(),
            maximum: None,
        })
        .collect();
    StateRecordShape {
        context,
        populations,
        relationships: texts(&model["relationships"]),
        types,
    }
}

/// The recorded states of the vector's counterexample, with its shape.
fn states_of(case: &Value) -> Vec<Value> {
    case["outcome"]["counterexamples"]
        .as_array()
        .into_iter()
        .flatten()
        .flat_map(|entry| entry["counterexample"]["executions"].as_array().cloned())
        .flatten()
        .flat_map(|execution| {
            ["pre_state", "post_state"]
                .into_iter()
                .map(move |member| execution[member].clone())
        })
        .filter(|state| !state.is_null())
        .collect()
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-19")]
#[test]
fn every_state_the_check_arm_vectors_write_reads_under_the_strict_rules() {
    let mut read = 0;
    for case in vectors() {
        let id = case["id"].as_str().expect("id").to_owned();
        if !(25..=31).any(|number| id == format!("OC-{number}")) {
            continue;
        }
        let shape = shape_of(&case);
        for state in states_of(&case) {
            read_state_record(&state, &shape).unwrap_or_else(|refusal| {
                panic!("{id}: the written state is refused: {refusal:?}")
            });
            read += 1;
        }
    }
    assert!(
        read >= 7,
        "each of the seven vectors writes a state: {read}"
    );
}

fn oc30() -> (Value, StateRecordShape) {
    let case = vectors()
        .into_iter()
        .find(|case| case["id"] == "OC-30")
        .expect("OC-30 is published");
    let state = states_of(&case).remove(0);
    let shape = shape_of(&case);
    (state, shape)
}

fn refusal_of(state: &Value, shape: &StateRecordShape) -> StateRecordRefusal {
    read_state_record(state, shape).expect_err("the mutation breaks a rule")
}

/// FR-485-AC-19: each rule a state record can break is refused as its own
/// reader refusal.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-19")]
#[test]
fn a_state_record_that_breaks_a_reader_rule_is_refused() {
    let (state, shape) = oc30();
    let fields = |state: &Value| state["fields"].as_array().expect("fields").clone();
    let with_fields = |entries: Vec<Value>| {
        let mut changed = state.clone();
        changed["fields"] = Value::Array(entries);
        changed
    };
    let entries = fields(&state);
    let member = entries.len() - shape.populations.len() - shape.relationships.len();

    let mut renamed = state.clone();
    renamed["name"] = json!("{}");
    assert_eq!(refusal_of(&renamed, &shape), StateRecordRefusal::Record);

    assert_eq!(
        refusal_of(&with_fields(entries[member + 1..].to_vec()), &shape),
        StateRecordRefusal::TooFewMembers
    );

    let mut wrong_name = entries.clone();
    wrong_name[member]["name"] = json!("other");
    assert_eq!(
        refusal_of(&with_fields(wrong_name), &shape),
        StateRecordRefusal::MemberName
    );

    let mut not_a_map = entries.clone();
    not_a_map[member]["value"] = json!({"type": "set", "elements": []});
    assert_eq!(
        refusal_of(&with_fields(not_a_map), &shape),
        StateRecordRefusal::MemberForm
    );

    let mut not_a_set = entries.clone();
    let extent = entries.len() - 1;
    not_a_set[extent]["value"] = json!({"type": "map", "entries": []});
    assert_eq!(
        refusal_of(&with_fields(not_a_set), &shape),
        StateRecordRefusal::MemberForm
    );

    let mut not_a_reference = entries.clone();
    not_a_reference[member]["value"]["entries"][0]["key"] = json!({"type": "text", "value": "x"});
    assert_eq!(
        refusal_of(&with_fields(not_a_reference), &shape),
        StateRecordRefusal::KeyNotReference
    );

    let mut repeated = entries.clone();
    let first = repeated[member]["value"]["entries"][0].clone();
    repeated[member]["value"]["entries"] = json!([first.clone(), first]);
    assert_eq!(
        refusal_of(&with_fields(repeated), &shape),
        StateRecordRefusal::KeyRepeated
    );

    let mut unordered = entries.clone();
    let mut listed = unordered[member]["value"]["entries"]
        .as_array()
        .expect("entries")
        .clone();
    listed.reverse();
    unordered[member]["value"]["entries"] = Value::Array(listed);
    assert_eq!(
        refusal_of(&with_fields(unordered), &shape),
        StateRecordRefusal::KeyOrder
    );

    let mut misnamed = entries.clone();
    misnamed[member]["value"]["entries"][0]["value"]["name"] = json!("{}");
    assert_eq!(
        refusal_of(&with_fields(misnamed), &shape),
        StateRecordRefusal::ObjectName
    );

    let mut reordered = entries.clone();
    reordered[member]["value"]["entries"][0]["value"]["fields"]
        .as_array_mut()
        .expect("fields")
        .reverse();
    assert_eq!(
        refusal_of(&with_fields(reordered), &shape),
        StateRecordRefusal::FieldOrder
    );

    let mut uncovered_shape = shape.clone();
    uncovered_shape.populations[0].covers.clear();
    assert_eq!(
        refusal_of(&state, &uncovered_shape),
        StateRecordRefusal::TypeNotCovered
    );

    let mut over_shape = shape.clone();
    over_shape.populations[0].maximum = Some(0);
    assert_eq!(
        refusal_of(&state, &over_shape),
        StateRecordRefusal::OverMaximum
    );

    let mut unknown_shape = shape.clone();
    unknown_shape.types.clear();
    assert_eq!(
        refusal_of(&state, &unknown_shape),
        StateRecordRefusal::ObjectUnknown
    );

    let mut dangling = entries.clone();
    dangling[extent]["value"]["elements"][0]["fields"][1]["value"]["identity"] = json!("absent");
    assert_eq!(
        refusal_of(&with_fields(dangling), &shape),
        StateRecordRefusal::LinkEnd
    );
}
