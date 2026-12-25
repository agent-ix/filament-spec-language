// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902): the operation-contract simulation takes a deeply
//! nested option and sequence operation parameter through the analyze request on a
//! 512 KiB stack.
//!
//! Public entry: `fsl_command::command::analyze_with_providers` over a
//! `native-analyze/1` request whose `operation-contract` item names the
//! generated refinement occurrences of ADR-020 section 8's
//! `CasRefinesCounterAdd`. The abstract `Spec::Counter::add` takes one
//! parameter whose domain-document type is a chain of `DEPTH` option types
//! over `Integer`, and the refinement leaves that argument open, so
//! `simulation_facts` lifts the parameter type (`lift`) and classifies the
//! operation's type extent.

use crate::refinement_fixture;

use fsl_foundation::Setting;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze_under, request_members, Workspace};
use crate::stack_safe_support::on_small_stack;

/// The depth is 400, not 100,000 (QSL-4039 arch ruling: the smallest depth
/// that still overflows the pre-fix stack). Measured on the parent of the
/// change that made the walk iterative (dff62e109d^), run alone: 50 levels
/// pass, 100, 150, 250, 500 and 1,000 overflow the 512 KiB stack (SIGABRT).
/// On current code some depths below about 350 levels end in a
/// `resource_exhausted` refusal, a limit outcome that does not reach the
/// walk; the cause of that refusal was not investigated. 400 is the
/// shallowest depth measured to overflow the parent and to return the
/// classification asserted here. Peak RSS alone: 166 MB, 0.8 s. At 10,000
/// levels the run exceeds 14 GiB.
const DEPTH: usize = 400;

/// The ids of the option chain: `chain[0]` wraps `Integer`, `chain[k]` wraps
/// `chain[k - 1]`.
fn option_chain(depth: usize) -> (Vec<Value>, String) {
    let package = refinement_fixture::SPEC;
    let mut types = Vec::with_capacity(depth);
    let mut inner = "ix://filament/native/Integer".to_owned();
    for level in 0..depth {
        let type_name = format!("D{level:x}");
        let identity = format!("ix://{package}/{type_name}");
        // The document schema refuses an option of an option, so the chain
        // alternates an option type and a sequence type.
        let (kind, inner_member) = if level % 2 == 0 {
            ("option", "inner")
        } else {
            ("sequence", "items")
        };
        types.push(json!({
            "identity": identity, "displayName": type_name,
            "kind": kind, inner_member: inner,
            "origin": {"generated": {"generatorIdentity": identity,
                "generatorVersion": "1.0.0", "inputIdentities": [identity]}},
            "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
        }));
        inner = identity;
    }
    (types, inner)
}

fn run(depth: usize) -> Value {
    let variant = refinement_fixture::Variant::ADD;
    let refinement = refinement_fixture::cas_refines_counter_add();
    let world = refinement_fixture::World::with(variant, &refinement);
    let ws = Workspace::new("stack-safe-operation-contract");
    let mut documents = refinement_fixture::documents(variant);
    let mut spec: Value = serde_json::from_slice(&documents[0]).expect("Spec JSON");
    let (chain, outer) = option_chain(depth);
    spec["types"]
        .as_array_mut()
        .expect("model types")
        .extend(chain);
    let counter = spec["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://example/counter-spec/Counter")
        .expect("Spec::Counter model type");
    let add = counter["operations"]
        .as_array_mut()
        .expect("Counter operations")
        .iter_mut()
        .find(|operation| operation["name"] == "add")
        .expect("Spec::Counter::add operation");
    add["params"][0]["typeRef"] = json!(outer);
    documents[0] = serde_json::to_vec(&spec).expect("updated Spec model JSON");
    let model_files: Vec<Value> = documents
        .iter()
        .enumerate()
        .map(|(index, bytes)| {
            let file = format!("model-{index}.json");
            ws.write(&file, bytes);
            json!({"format": "semantic-ir/2.0.0", "source": {
                "file": file, "authority": "test", "identity": format!("cas-model-{index}"),
                "document": "Counter", "formal_revision": 1
            }})
        })
        .collect();
    let abstract_initial = world.abstract_initial();
    let concrete_initial = world.concrete_initial();
    let mut request = request_members(Some(json!([{
        "claim": "CasRefinesCounter",
        "kind": "operation-contract",
        "temporal": {"abstract_subject": {
            "identity": refinement_fixture::SPEC,
            "initial_states": [{
                "authority": abstract_initial.authority.clone(),
                "identity": abstract_initial.identity.clone()
            }]
        }}
    }])));
    request["subject"] = json!({
        "initial_states": [{
            "authority": concrete_initial.authority.clone(),
            "identity": concrete_initial.identity.clone()
        }],
        "universes": [{
            "authority": concrete_initial.authority.clone(),
            "identity": concrete_initial.identity.clone()
        }],
        "proof_bounds": []
    });
    request["models"] = Value::Array(model_files);
    let snapshots: Vec<Value> = world
        .snapshot_provision()
        .iter()
        .enumerate()
        .map(|(index, (_, bytes))| {
            let file = format!("snapshot-{index}.json");
            ws.write(&file, bytes);
            json!({"file": file})
        })
        .collect();
    request["documents"] = Value::Array(snapshots);
    let program = refinement_fixture::unit_text(
        &refinement_fixture::packages(variant),
        &refinement,
        variant,
    )
    .replace(
        "pre CanAdd using v on Spec::Counter::add { self.value + n <= 2 }",
        "pre CanAdd using v on Spec::Counter::add { true }",
    )
    .replace(
        "post Add using v on Spec::Counter::add { pre(self.value) < 2 and self.value = pre(self.value) + n }",
        "post Add using v on Spec::Counter::add { true }",
    );
    ws.write("program.fsl", program.as_bytes());
    let path = ws.write(
        "analyze.json",
        json!({"format": "native-analyze/1", "request": request})
            .to_string()
            .as_bytes(),
    );
    // The package over the deep operation reads back past the default
    // strict-read bytes.
    analyze_under(&path, &[(Setting::I2ReadStorageBytes, 1 << 32)]).document()
}

/// FR-356-AC-9: the operation-contract simulation reads an operation whose
/// open parameter is a 400-level option and sequence chain on a 512 KiB
/// stack, lifts it and classifies the extent: the final generated step, the
/// one that leaves the argument open, is unbounded and needs a bound.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn stack_safe_operation_contract_deep() {
    let document = on_small_stack(|| run(DEPTH));
    let items = document["items"].as_array().expect("settled items");
    let open = items
        .iter()
        .filter(|item| {
            item["record"]["diagnostic"]["cause"] == "requires-bound"
                && item["request"]["extent"]["classification"] == "unbounded"
                && item["request"]["kind"] == "operation-contract"
        })
        .count();
    assert!(open >= 1, "an open-argument step is classified: {document}");
}
