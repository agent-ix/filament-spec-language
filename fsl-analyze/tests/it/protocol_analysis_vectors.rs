// SPDX-License-Identifier: AGPL-3.0-or-later
//! Execute the standard's authored protocol questions and compare complete results.

use std::collections::BTreeSet;

use filament_checked::key::DeclarationKey;
use fsl_analyze::analyze::{analyze_items, Engines};
use fsl_analyze::protocol_analysis::{
    projection_item, realizability_item, ProjectionRequest, RealizabilityRequest, SubjectBindings,
};
use fsl_eval::model_subject::{ModelInstance, RoleBinding};
use fsl_eval::simulation::model::{ExpansionLimits, PopulationUniverse};
use fsl_foundation::RequestIndex;
use fsl_replay::protocol_analysis::{
    read_assessed_root, BoundsDraft, ProjectionBoundsDraft, RunBudget,
};
use fsl_replay::spine::{read_native_run_result, NativeRunResult};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::protocol_projection::named;
use crate::protocol_realizability::Fixture;

const VECTORS: &str = "proposals/protocol-analysis/vectors.json";

fn vectors() -> Value {
    let bytes = filament_specification::published_file(VECTORS)
        .expect("the pinned standard publishes protocol analysis vectors");
    let vectors: Value = serde_json::from_slice(bytes).expect("published vectors are JSON");
    assert_eq!(vectors["format"], "filament.protocol-analysis-vectors/v1");
    vectors
}

fn bound(key: &Value, name: &str) -> u64 {
    key["bounds"][name]
        .as_u64()
        .expect("an authored numeric bound")
}

fn facts(value: &Value) -> Option<BTreeSet<String>> {
    if value.is_null() {
        None
    } else {
        Some(
            value
                .as_array()
                .expect("authored premise facts are an array or null")
                .iter()
                .map(|fact| fact.as_str().expect("a premise fact").to_owned())
                .collect(),
        )
    }
}

fn published(context: &Value, member: &str) -> &'static [u8] {
    filament_specification::published_file(context[member].as_str().expect("published input path"))
        .expect("the pinned standard publishes the authored input")
}

fn bindings(context: &Value, model: &[u8], snapshot: &[u8]) -> SubjectBindings {
    let subject = &context["protocol_subject"];
    let document = fsl_model_intake::parse_document(
        model,
        fsl_foundation::IntakeLimits::default(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("the published model reads");
    let domain = document.tree()["package"]["identity"]
        .as_str()
        .expect("the model identity");
    let population = |value: &Value| {
        let node = value.as_str().expect("a population identity");
        assert!(node.starts_with(&format!("ix://{domain}/")));
        DeclarationKey {
            package: domain.to_owned(),
            node: node.to_owned(),
        }
    };
    for member in ["capacity_bindings", "memory_selections", "proof_bounds"] {
        assert!(
            subject[member]
                .as_array()
                .expect("explicit binding list")
                .is_empty(),
            "the shared fixture must explicitly select no {member}"
        );
    }
    SubjectBindings {
        protocol: subject["protocol"]
            .as_str()
            .expect("protocol name")
            .to_owned(),
        over: ModelInstance {
            population: population(&subject["over"]["population"]),
            key: subject["over"]["key"]
                .as_str()
                .expect("selected object key")
                .to_owned(),
        },
        roles: subject["roles"]
            .as_array()
            .expect("role bindings")
            .iter()
            .map(|role| RoleBinding {
                role: role["role"].as_str().expect("role name").to_owned(),
                model: role["model"].as_str().expect("role model").to_owned(),
            })
            .collect(),
        capacities: Vec::new(),
        memory: Vec::new(),
        initial: vec![
            fsl_semantics::model::observation::document_reference(snapshot)
                .expect("the authored initial snapshot names itself"),
        ],
        universes: subject["universes"]
            .as_array()
            .expect("explicit universes")
            .iter()
            .map(|universe| PopulationUniverse {
                population: population(&universe["population"]),
                keys: universe["keys"]
                    .as_array()
                    .expect("universe keys")
                    .iter()
                    .map(|key| key.as_str().expect("object key").to_owned())
                    .collect(),
            })
            .collect(),
        normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        observation: fsl_semantics::model::observation::ObservationLimits::default(),
        expansion: ExpansionLimits {
            max_candidates: subject["max_candidates"].as_u64().expect("candidate bound"),
        },
        emit: fsl_package::EmitLimits::fixture(),
    }
}

fn execute(context: &Value, case: &Value) -> Value {
    let protocol_source = case["protocol_source"].as_str().expect("authored source");
    let model = published(context, "model");
    let snapshot = published(context, "initial_snapshot");
    let fixture = Fixture::from_published_body(
        context["package_namespace"]
            .as_str()
            .expect("package namespace"),
        protocol_source,
        model,
        snapshot,
    );
    let analysis = &case["expected"]["analysis"];
    let key = &analysis["key"];
    let fixture_context = fsl_replay_base::test_support::prelude::FixtureContext::new();
    let root = read_assessed_root(
        &case["assessed_root"],
        fixture_context.bounds(),
        fixture_context.storage(),
    )
    .expect("the authored request root fits fixture bounds")
    .expect("the authored request root has structural identities");
    let definition_key = Some(
        key["definition_key"]
            .as_str()
            .expect("definition key")
            .to_owned(),
    );
    let index = RequestIndex::new(0);
    let read = fixture.native_read();
    let item = match analysis["kind"].as_str().expect("analysis kind") {
        "local-projection" => projection_item(
            index,
            &fixture.admitted,
            ProjectionRequest {
                protocol: named(
                    &fixture.admitted,
                    context["protocol_subject"]["protocol"]
                        .as_str()
                        .expect("selected protocol"),
                ),
                definition_key,
                role: serde_json::from_str(key["role"].as_str().expect("canonical role identity"))
                    .expect("the role is a checked node identity"),
                profile: Some(key["profile"].as_str().expect("profile").to_owned()),
                bounds: Some(ProjectionBoundsDraft {
                    max_depth: Some(bound(key, "max_depth")),
                }),
                assessed_root: Some(root),
                budget: RunBudget::default(),
            },
            fsl_foundation::default_value_limits(),
        ),
        "realizability" => {
            let request = RealizabilityRequest {
                protocol: named(
                    read.admitted(),
                    context["protocol_subject"]["protocol"]
                        .as_str()
                        .expect("selected protocol"),
                ),
                subject: fixture.subject_with(bindings(context, model, snapshot)),
                definition_key,
                strategy_profile: Some(
                    key["strategy_profile"]
                        .as_str()
                        .expect("strategy profile")
                        .to_owned(),
                ),
                role_knowledge: Some(facts(&key["role_knowledge"])),
                environment: Some(facts(&key["environment"])),
                bounds: Some(BoundsDraft {
                    max_depth: Some(bound(key, "max_depth")),
                    max_history: Some(bound(key, "max_history")),
                }),
                assessed_root: Some(root),
                budget: RunBudget::default(),
            };
            realizability_item(
                index,
                read.admitted(),
                fixture.bind_native(&read, request),
                *fixture_context.bounds().limits(),
            )
        }
        other => panic!("unserved vector kind {other}"),
    };
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().expect("real engines register"),
        vec![item],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");
    assert_eq!(records.len(), 1, "{}", case["id"]);
    let artifact = records[0]
        .protocol_analysis
        .as_ref()
        .expect("a served protocol result");
    let record = artifact
        .record(fixture_context.bounds(), fixture_context.storage())
        .expect("the artifact has a native result");
    let bytes = record.to_bytes().expect("the native result writes");
    let NativeRunResult::ProtocolAnalysis(read) =
        read_native_run_result(&bytes).expect("the strict reader admits the written result")
    else {
        panic!("the writer emits a protocol-analysis result");
    };
    assert_eq!(read.to_bytes().expect("the native result rewrites"), bytes);
    serde_json::from_slice(&bytes).expect("the native result is JSON")
}

fn compare(actual: &Value, expected: &Value) -> Result<(), String> {
    if actual == expected {
        Ok(())
    } else {
        Err(format!(
            "native result mismatch\nexpected: {expected}\nactual: {actual}"
        ))
    }
}

fn run_set(group: &str) {
    let vectors = vectors();
    let cases = vectors[group].as_array().expect("a published vector set");
    assert!(!cases.is_empty(), "{group} must publish cases");
    let mut executed = 0;
    let mut mismatches = Vec::new();
    for case in cases {
        let actual = execute(&vectors["context"], case);
        executed += 1;
        if let Err(error) = compare(&actual, &case["expected"]) {
            mismatches.push(format!("{}: {error}", case["id"]));
        }
    }
    assert_eq!(
        executed,
        cases.len(),
        "every published {group} vector executed"
    );
    assert!(mismatches.is_empty(), "{}", mismatches.join("\n"));
}

#[trace("FSpec-FR-352-AC-14", "FR-574-AC-8")]
#[test]
fn projection_vectors() {
    run_set("projection");
}

#[trace("FSpec-FR-352-AC-14", "FR-574-AC-8")]
#[test]
fn realizability_vectors() {
    run_set("realizability");
}

#[trace("FSpec-FR-352-AC-14", "FR-574-AC-4", "FR-574-AC-5")]
#[test]
fn a_changed_expected_witness_is_reported() {
    let vectors = vectors();
    for group in ["projection", "realizability"] {
        let case = vectors[group]
            .as_array()
            .expect("vector set")
            .iter()
            .find(|case| case["expected"]["analysis"]["label"] == "refuted")
            .expect("a published refutation");
        let actual = execute(&vectors["context"], case);
        compare(&actual, &case["expected"]).expect("the unchanged witness matches");
        let mut expected = case["expected"].clone();
        expected["witness"]["trace_position"] = json!("3");
        assert!(
            compare(&actual, &expected).is_err(),
            "{group}: changed witness must mismatch"
        );
    }
}

#[trace("FSpec-FR-352-AC-14", "FR-574-AC-8")]
#[test]
fn a_former_refusal_cannot_match_a_served_success() {
    let vectors = vectors();
    for group in ["projection", "realizability"] {
        let cases = vectors[group].as_array().expect("vector set");
        let success = cases
            .iter()
            .find(|case| case["expected"]["analysis"]["label"] == "proved")
            .expect("a published success");
        let refusal = cases
            .iter()
            .find(|case| case["expected"]["analysis"]["label"] == "unsupported")
            .expect("a published boundary refusal");
        let actual = execute(&vectors["context"], success);
        compare(&actual, &success["expected"]).expect("the served success matches");
        assert!(
            compare(&actual, &refusal["expected"]).is_err(),
            "{group}: a stale refusal must mismatch"
        );
    }
}
