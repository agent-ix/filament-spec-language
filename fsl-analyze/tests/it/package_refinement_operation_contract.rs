// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: generated refinement operation-contract inputs on the package route.

use crate::route::TestRoot;
use crate::refinement_fixture;
use fsl_replay_base::test_support::{fixture_bounds, fixture_key, fixture_origin, fixture_storage, prelude::FixtureContext};

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_members, Workspace, HANDOFF,
};

fn refinement_request(
    ws: &Workspace,
    refinement: &str,
) -> (
    crate::analyze_cli_support::Run,
    Value,
    Vec<u8>,
    refinement_fixture::World,
) {
    refinement_request_with_items(
        ws,
        refinement,
        json!([{
            "claim": "CasRefinesCounter",
            "kind": "operation-contract"
        }]),
    )
}

fn refinement_request_with_items(
    ws: &Workspace,
    refinement: &str,
    items: Value,
) -> (
    crate::analyze_cli_support::Run,
    Value,
    Vec<u8>,
    refinement_fixture::World,
) {
    refinement_request_with_model_edit(ws, refinement, items, false)
}

fn refinement_request_with_hidden_abstract_field(
    ws: &Workspace,
    refinement: &str,
) -> (
    crate::analyze_cli_support::Run,
    Value,
    Vec<u8>,
    refinement_fixture::World,
) {
    refinement_request_with_model_edit(
        ws,
        refinement,
        json!([{
            "claim": "CasRefinesCounter",
            "kind": "operation-contract"
        }]),
        true,
    )
}

fn refinement_request_with_model_edit(
    ws: &Workspace,
    refinement: &str,
    items: Value,
    hidden_abstract_field: bool,
) -> (
    crate::analyze_cli_support::Run,
    Value,
    Vec<u8>,
    refinement_fixture::World,
) {
    let (request_path, request, world) =
        prepare_refinement_request_with_model_edit(ws, refinement, items, hidden_abstract_field);
    let source = analyze(&request_path);
    let (members, package) = package_selection(ws, &request["request"]);
    (source, members, package, world)
}

fn prepare_refinement_request_with_model_edit(
    ws: &Workspace,
    refinement: &str,
    items: Value,
    hidden_abstract_field: bool,
) -> (std::path::PathBuf, Value, refinement_fixture::World) {
    prepare_refinement_request_variant(
        ws,
        refinement,
        items,
        hidden_abstract_field,
        refinement_fixture::Variant::CAS,
    )
}

fn prepare_refinement_request_variant(
    ws: &Workspace,
    refinement: &str,
    mut items: Value,
    hidden_abstract_field: bool,
    variant: refinement_fixture::Variant,
) -> (std::path::PathBuf, Value, refinement_fixture::World) {
    let world = refinement_fixture::World::with(variant, refinement);
    let mut domain_documents = refinement_fixture::documents(variant);
    if variant.add {
        let mut spec: Value = serde_json::from_slice(&domain_documents[0]).expect("Spec JSON");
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
        add["params"][0]["typeRef"] = json!("ix://filament/native/Integer");
        domain_documents[0] = serde_json::to_vec(&spec).expect("updated Spec model JSON");
    }
    if hidden_abstract_field {
        let mut spec: Value =
            serde_json::from_slice(&domain_documents[0]).expect("Spec model document");
        let counter = spec["types"]
            .as_array_mut()
            .expect("model types")
            .iter_mut()
            .find(|ty| ty["identity"] == "ix://example/counter-spec/Counter")
            .expect("Spec::Counter model type");
        counter["fields"]
            .as_array_mut()
            .expect("Spec::Counter fields")
            .push(json!({
                "identity": "ix://example/counter-spec/Counter/side",
                "name": "side",
                "typeRef": "ix://filament/native/Boolean",
                "presence": "required",
                "nullable": false,
                "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": {"generated": {"generatorIdentity": "ix://example/counter-spec/Counter/side",
                    "generatorVersion": "1.0.0", "inputIdentities": ["ix://example/counter-spec/Counter/side"]}}
            }));
        domain_documents[0] = serde_json::to_vec(&spec).expect("updated Spec model JSON");
    }
    let model_files: Vec<Value> = domain_documents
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
    let snapshot_provision = world.snapshot_provision();
    let abstract_initial_index = snapshot_provision
        .keys()
        .position(|reference| reference == &abstract_initial)
        .expect("abstract initial snapshot belongs to the provision");
    for item in items.as_array_mut().expect("request items") {
        if item["kind"] == "operation-contract" {
            item["temporal"]["abstract_subject"] = json!({
                "identity": refinement_fixture::SPEC,
                "initial_states": [{
                    "authority": abstract_initial.authority.clone(),
                    "identity": abstract_initial.identity.clone()
                }]
            });
        }
    }
    let mut request = request_members(Some(items));
    let concrete_initial = world.concrete_initial();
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

    let snapshots: Vec<Value> = snapshot_provision
        .iter()
        .enumerate()
        .map(|(index, (reference, bytes))| {
            let file = format!("snapshot-{index}.json");
            let mut snapshot: Value = serde_json::from_slice(bytes).expect("snapshot JSON");
            if hidden_abstract_field && snapshot["model"]["identity"] == refinement_fixture::SPEC {
                for object in snapshot["populations"][0]["objects"]
                    .as_array_mut()
                    .expect("snapshot population objects")
                {
                    object["fields"]["side"] = json!({"boolean": false});
                }
            }
            if index == abstract_initial_index {
                assert_eq!(reference, &abstract_initial);
            }
            ws.write(&file, snapshot.to_string().as_bytes());
            json!({"file": file})
        })
        .collect();
    request["documents"] = Value::Array(snapshots);

    let mut program =
        refinement_fixture::unit_text(&refinement_fixture::packages(variant), refinement, variant);
    if variant.add {
        let original = program.clone();
        program = program
            .replace(
                "pre CanAdd using v on Spec::Counter::add { self.value + n <= 2 }",
                "pre CanAdd using v on Spec::Counter::add { true }",
            )
            .replace(
                "post Add using v on Spec::Counter::add { pre(self.value) < 2 and self.value = pre(self.value) + n }",
                "post Add using v on Spec::Counter::add { true }",
            );
        assert_ne!(
            program, original,
            "the open-argument fixture replaces the unbounded parameter clauses with valid total clauses"
        );
        assert_eq!(
            program.matches("refinement CasRefinesCounter").count(),
            1,
            "the ADD unit has one refinement declaration"
        );
    }
    ws.write("program.fsl", program.as_bytes());
    let request_path = ws.write(
        "analyze.json",
        json!({"format": "native-analyze/1", "request": request})
            .to_string()
            .as_bytes(),
    );
    let request: Value =
        serde_json::from_slice(&std::fs::read(&request_path).expect("request is written"))
            .expect("request JSON");
    (request_path, request, world)
}

fn generated_operation_contract_record_count(
    package: &fsl_package::CheckedPackage,
    refinement_node: &filament_exact::NodeKey,
) -> usize {
    use filament_checked::model::capability::Capability;

    package
        .checker_record()
        .requirements()
        .iter()
        .filter(|(occurrence, record)| {
            occurrence.node() == refinement_node
                && occurrence.origin().role().as_str() == "generated"
                && record.requirements().kind() == Capability::OperationContract
        })
        .count()
}

fn generated_operation_contract_ordinals(
    world: &refinement_fixture::World,
    refinement_node: &filament_exact::NodeKey,
) -> Vec<u64> {
    let mut ordinals: Vec<_> = world
        .package()
        .checker_record()
        .requirements()
        .iter()
        .filter(|(occurrence, record)| {
            occurrence.node() == refinement_node
                && occurrence.origin().role().as_str() == "generated"
                && record.requirements().kind()
                    == filament_checked::model::capability::Capability::OperationContract
        })
        .map(|(occurrence, _)| occurrence.origin().ordinal())
        .collect();
    ordinals.sort_unstable();
    ordinals
}

fn assert_generated_occurrences(
    run: &crate::analyze_cli_support::Run,
    refinement_node: &Value,
    expected_ordinals: &[u64],
) {
    let document = run.document();
    let items = document["items"]
        .as_array()
        .expect("generated operation-contract items");
    assert_eq!(items.len(), expected_ordinals.len(), "{document}");
    let mut actual_ordinals = Vec::with_capacity(items.len());
    for (index, item) in items.iter().enumerate() {
        assert_eq!(item["request_index"], json!(index), "{document}");
        let claim = &item["request"]["claim"];
        assert_eq!(claim["node"], *refinement_node);
        assert_eq!(
            claim["node"]["path"],
            json!(["relation", "refinement", "CasRefinesCounter"])
        );
        assert_eq!(claim["occurrence"]["role"], "generated");
        actual_ordinals.push(
            claim["occurrence"]["ordinal"]
                .as_u64()
                .expect("generated occurrence ordinal"),
        );
    }
    assert_eq!(actual_ordinals, expected_ordinals, "{document}");
}

fn contract_refusal_reason(item: &Value) -> Option<&str> {
    item["record"]["cause"]["refusal"]
        .as_str()
        .or_else(|| item["record"]["diagnostic"]["detail"]["reason"].as_str())
}

fn assert_refinement_operation_contract_extents(
    run: &crate::analyze_cli_support::Run,
    expected_count: usize,
) {
    let document = run.document();
    let items = document["items"]
        .as_array()
        .expect("generated operation-contract items");
    assert_eq!(items.len(), expected_count, "{document}");
    for item in items {
        assert_eq!(
            item["request"]["extent"],
            json!({
                "classification": "unbounded",
                "finite_bound_available": true
            }),
            "{document}"
        );
        assert_eq!(label(item), "unsupported", "{document}");
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "requires-bound",
            "{document}"
        );
    }
}

fn refinement_operation_contract_artifact_counts(
    wire: &Value,
    owner: &Value,
    generated_ordinals: &[u64],
) -> (usize, usize) {
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("semantic nodes");
    let owner_index = nodes
        .iter()
        .position(|node| node["node_id"] == *owner)
        .expect("the selected refinement owner has a semantic node");
    let rows = wire["requirement_items"]
        .as_array()
        .expect("requirement rows");
    let row_count = rows
        .iter()
        .filter(|row| {
            row["kind"] == "operation-contract"
                && row["claim"]["node"] == *owner
                && row["claim"]["occurrence"]["role"] == "generated"
                && row["claim"]["occurrence"]["ordinal"]
                    .as_u64()
                    .is_some_and(|ordinal| generated_ordinals.contains(&ordinal))
        })
        .count();
    let node_count = nodes
        .iter()
        .filter(|node| {
            let path = node["node_id"]["path"].as_array();
            node["node_tag"] == "claim"
                && node["semantic_form"] == "operation_contract"
                && path.is_some_and(|path| {
                    path.first() == Some(&json!("claim"))
                        && path.get(1) == Some(&json!("operation_contract"))
                        && path.get(2) == Some(&json!({"node": owner_index}))
                        && path.get(3) == Some(&json!("generated"))
                        && path.get(4).and_then(Value::as_str).is_some_and(|ordinal| {
                            ordinal
                                .parse::<u64>()
                                .is_ok_and(|ordinal| generated_ordinals.contains(&ordinal))
                        })
                })
        })
        .count();
    (row_count, node_count)
}

fn refinement_owner(run: &crate::analyze_cli_support::Run) -> Value {
    run.document()["items"]
        .as_array()
        .and_then(|items| items.first())
        .and_then(|item| item.get("request"))
        .and_then(|request| request.get("claim"))
        .and_then(|claim| claim.get("node"))
        .expect("source item carries its refinement owner")
        .clone()
}

fn package_analyze(ws: &Workspace, members: &Value) -> crate::analyze_cli_support::Run {
    std::fs::remove_file(ws.path("program.fsl")).expect("source program is removed");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("retained sources are removed");
    analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    )
}

fn add_unmapped_concrete_invariant(ws: &Workspace, request_path: &std::path::Path) {
    let envelope: Value =
        serde_json::from_slice(&std::fs::read(request_path).expect("request is readable"))
            .expect("request JSON");
    let model_file = envelope["request"]["models"][1]["source"]["file"]
        .as_str()
        .expect("concrete model file");
    let model_path = ws.path(model_file);
    let mut model: Value =
        serde_json::from_slice(&std::fs::read(&model_path).expect("model is readable"))
            .expect("model JSON");
    let counter = model["types"]
        .as_array()
        .expect("model types")
        .iter()
        .find(|ty| ty["identity"] == "ix://example/counter-cas/Counter")
        .expect("Impl::Counter model type")
        .clone();
    let other_type = "ix://example/counter-cas/Unmapped";
    let other_population = "ix://example/counter-cas/unmapped";
    let mut unmapped = counter;
    unmapped["identity"] = json!(other_type);
    unmapped["displayName"] = json!("Unmapped");
    unmapped["origin"] = json!({"generated": {
        "generatorIdentity": other_type,
        "generatorVersion": "1.0.0",
        "inputIdentities": [other_type]
    }});
    unmapped["fields"] = json!([]);
    unmapped["operations"] = json!([]);
    unmapped["relationships"] = json!([]);
    unmapped["supertypes"] = json!([]);
    model["types"]
        .as_array_mut()
        .expect("model types")
        .push(unmapped);
    model["populations"]
        .as_array_mut()
        .expect("model populations")
        .push(json!({
            "identity": other_population,
            "displayName": "unmapped",
            "kind": {"module": refinement_fixture::CAS, "name": "population"},
            "members": [other_type],
            "extent": "open",
            "origin": {"generated": {
                "generatorIdentity": other_population,
                "generatorVersion": "1.0.0",
                "inputIdentities": [other_population]
            }}
        }));
    ws.write(model_file, model.to_string().as_bytes());

    let program_path = ws.path("program.fsl");
    let program = std::fs::read_to_string(&program_path).expect("program is readable");
    let invariant = "bound CountersBound on Impl::counters [1]\n\
                     invariant UnmappedInvariant using v on Impl::Unmapped at current { true }\n";
    assert_eq!(
        program.matches("refinement CasRefinesCounter").count(),
        1,
        "the source has one selected refinement"
    );
    let program = program.replacen(
        "refinement CasRefinesCounter",
        &format!("{invariant}refinement CasRefinesCounter"),
        1,
    );
    ws.write("program.fsl", program.as_bytes());

    for selection in envelope["request"]["documents"]
        .as_array()
        .expect("snapshot selections")
    {
        let file = selection["file"].as_str().expect("snapshot file");
        let snapshot_path = ws.path(file);
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&snapshot_path).expect("snapshot is readable"))
                .expect("snapshot JSON");
        if document["model"]["identity"] == refinement_fixture::CAS {
            document["populations"]
                .as_array_mut()
                .expect("snapshot populations")
                .push(json!({
                    "population": other_population,
                    "complete": true,
                    "objects": []
                }));
            ws.write(file, document.to_string().as_bytes());
        }
    }
    std::fs::write(request_path, envelope.to_string()).expect("updated request is written");
}

/// The name-plus-kind selector expands to the generated initial obligation
/// (ordinal 0) and one generated obligation per refinement step (ordinals
/// k+1). The source result is the reference behavior for the package route.
#[trace("FR-940-AC-54", "FSpec-FR-485-AC-14")]
#[test]
fn refinement_operation_contract_selection_matches_generated_source_occurrences() {
    let ws = Workspace::new("refinement-operation-contract-package");
    let refinement = refinement_fixture::cas_refines_counter();
    let (source, members, bytes, world) = refinement_request(&ws, &refinement);

    let refinement_node = world
        .refinement()
        .identity()
        .expect("the refinement has a V2 package node")
        .clone();
    let generated = generated_operation_contract_ordinals(&world, &refinement_node);
    assert_eq!(
        generated.first(),
        Some(&0),
        "ordinal 0 is the initial occurrence"
    );
    assert_eq!(generated.get(1), Some(&1), "the first step has ordinal 1");
    assert!(generated
        .iter()
        .enumerate()
        .all(|(step, ordinal)| *ordinal == step as u64));
    assert_eq!(
        generated_operation_contract_record_count(world.package(), &refinement_node),
        generated.len(),
        "the checked source graph exposes the generated initial and step records"
    );

    let source_owner = refinement_owner(&source);
    let wire: Value = serde_json::from_slice(&bytes).expect("emitted package JSON");
    assert_eq!(
        refinement_operation_contract_artifact_counts(&wire, &source_owner, &generated),
        (0, 0),
        "generated refinement items have no owner-scoped requirement rows or operation-contract record nodes"
    );
    assert_generated_occurrences(&source, &source_owner, &generated);
    let package = package_analyze(&ws, &members);
    assert_generated_occurrences(&package, &source_owner, &generated);
    assert_refinement_operation_contract_extents(&source, generated.len());
    assert_refinement_operation_contract_extents(&package, generated.len());
    assert_eq!(
        package.exit,
        source.exit,
        "source: {}\npackage: {}",
        source.document(),
        package.document()
    );
    assert_eq!(package.stdout, source.stdout);
    for item in package.document()["items"]
        .as_array()
        .expect("settled items")
    {
        assert!(
            label(item) == "proved" || label(item) == "unsupported",
            "{item}"
        );
    }
}

/// FR-833 option ownership survives generated operation-contract expansion on
/// both the source and checked-package prove routes.
#[trace(
    "FR-940-AC-54",
    "FSpec-FR-833-AC-23",
    "FSpec-FR-833-AC-24",
    "FSpec-FR-833-AC-26"
)]
#[test]
fn refinement_operation_contract_prove_options_match_on_source_and_package() {
    use filament_checked::model::capability::Capability;
    use fsl_analyze::analyze::{BackendTool, Engine};
    use fsl_analyze::provider::{
        ExternalProvider, ProviderAnswer, ProviderOptions, ProviderRequest, ProviderVerdict,
    };
    use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, ProviderParty};
    use std::collections::BTreeSet;
    use std::sync::{Arc, Mutex};

    #[derive(Debug)]
    struct OptionsRecorder(Arc<Mutex<Vec<Value>>>);

    impl ExternalProvider for OptionsRecorder {
        fn settle(
            &self,
            request: &ProviderRequest<'_>,
            _cancel: &filament_exact::Cancel,
            _output: &mut fsl_foundation::budget::OutputAdmission,
        ) -> Result<Vec<ProviderAnswer>, fsl_foundation::budget::OutputAdmissionFailure> {
            let wire = serde_json::to_value(request).expect("provider request serializes");
            self.0
                .lock()
                .expect("provider request recorder is available")
                .extend(
                    wire["items"]
                        .as_array()
                        .into_iter()
                        .flatten()
                        .map(|item| item["options"].clone()),
                );
            Ok(request
                .items()
                .iter()
                .map(|item| ProviderAnswer::new(item.index(), item.kind(), ProviderVerdict::Proved))
                .collect::<Result<Vec<_>, _>>()
                .expect("the sibling provider answer is valid"))
        }
    }

    fn kani_provider(calls: Arc<Mutex<Vec<Value>>>) -> Engine {
        let descriptor = BackendDescriptor::new(
            Candidate::new(fsl_foundation::BackendId::new("kani")),
            ProviderOrigin::Process,
            ProviderParty::ThirdParty,
            [
                (Capability::ValueValidity, Mode::Bounded),
                (Capability::ValueValidity, Mode::Unbounded),
            ],
            Some(BTreeSet::from([fsl_foundation::bound::DomainKind::Integer])),
            None,
        )
        .expect("the test Kani descriptor is valid")
        .with_options(
            [
                "crate",
                "toolchain",
                "unwind",
                "memory_bytes",
                "wall_clock_ms",
            ]
            .into_iter()
            .map(|name| (name.to_owned(), String::new())),
        );
        Engine::external(
            descriptor,
            BackendTool::new("kani", "test").expect("the test tool identity is valid"),
            Box::new(OptionsRecorder(calls)),
        )
        .expect("the Kani test provider registers")
    }

    let ws = Workspace::new("refinement-operation-contract-prove-options");
    let refinement_options = json!({
        "crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani", "unwind":"32"
    });
    let sibling_options = json!({
        "crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani",
        "unwind":"64", "memory_bytes":"8589934592"
    });
    let items = json!([
        {"claim":"CasRefinesCounter", "kind":"operation-contract", "backend":"kani",
            "options":refinement_options},
        {"claim":"Positive", "kind":"value-validity", "backend":"kani",
            "options":sibling_options}
    ]);
    let (request_path, mut request, world) = prepare_refinement_request_variant(
        &ws,
        &refinement_fixture::cas_refines_counter(),
        items,
        false,
        refinement_fixture::Variant::CAS,
    );
    let _ = request_path;

    // The canonical refinement unit has no value-validity helper by default;
    // add one simple dispatchable sibling without changing the refinement.
    let program = request["request"]["program"]["source"]["file"]
        .as_str()
        .expect("the request selects its source file");
    let mut source = std::fs::read_to_string(ws.path(program)).expect("the source is readable");
    source.push_str("\nfunction Positive using v(n: Int[0, 2]): Boolean pure { n >= 0 }\n");
    ws.write(program, source.as_bytes());

    let (mut package_members, _) = package_selection(&ws, &request["request"]);
    let refinement_key = world
        .refinement()
        .identity()
        .expect("the canonical refinement has an admitted identity")
        .clone();
    request["format"] = json!("native-prove/1");
    package_members["items"][0]["backend"] = json!("kani");
    package_members["items"][1]["backend"] = json!("kani");
    let source_request = request.clone();
    let package_request = json!({"format":"native-prove/1","request":package_members});

    let generated = generated_operation_contract_ordinals(&world, &refinement_key);
    assert!(
        !generated.is_empty(),
        "the refinement has generated occurrences"
    );

    let crate_manifest = ws.write(
        "proof-crate/Cargo.toml",
        b"[package]\nname = \"proof-crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\npath = \"src/lib.rs\"\n",
    );
    ws.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
    ws.write("bin/cargo-kani", b"test tool entry point\n");
    let mut expected_sibling_options = sibling_options.clone();
    expected_sibling_options["crate"] =
        json!(crate_manifest.canonicalize().unwrap().to_string_lossy());
    expected_sibling_options["toolchain"] = json!(ws
        .path("bin/cargo-kani")
        .canonicalize()
        .unwrap()
        .to_string_lossy());
    expected_sibling_options["wall_clock_ms"] = json!("1800000");

    let run = |name: &str, request: &Value| {
        let path = ws.write(name, request.to_string().as_bytes());
        let calls = Arc::new(Mutex::new(Vec::new()));
        let result = fsl_command::command::prove_with_providers_and_limits(
            &path,
            fsl_command::command::RunLimits::default(),
            &fsl_command::command::CommandLimits::prove(),
            &crate::analyze_cli_support::Fr290,
            vec![kani_provider(Arc::clone(&calls))],
            &ProviderOptions {
                engine_set: fsl_analyze::provider::EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &filament_exact::Cancel::new(),
        )
        .unwrap_or_else(|error| panic!("{name}: {error:?}"));
        (result, calls)
    };
    let (source, source_calls) = run("prove-source.json", &source_request);
    let (package, package_calls) = run("prove-package.json", &package_request);

    for (route, result, calls) in [
        ("source", &source, &source_calls),
        ("package", &package, &package_calls),
    ] {
        let items = result.outcome.items();
        assert_eq!(
            items.len(),
            generated.len() + 1,
            "{route}: {}",
            result.outcome.as_json()
        );
        for (index, item) in items.iter().take(generated.len()).enumerate() {
            assert_eq!(
                item["request_index"],
                index,
                "{route}: {}",
                result.outcome.as_json()
            );
            assert_eq!(
                item["request"]["options"],
                refinement_options,
                "{route}: {}",
                result.outcome.as_json()
            );
            assert_eq!(
                item["category"],
                "unsupported",
                "{route}: {}",
                result.outcome.as_json()
            );
        }
        let sibling = &items[generated.len()];
        assert_eq!(
            sibling["request_index"],
            generated.len(),
            "{route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(
            sibling["request"]["options"],
            sibling_options,
            "{route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(
            sibling["record"]["result"],
            "proved",
            "{route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(
            calls
                .lock()
                .expect("provider request recorder is available")
                .len(),
            1,
            "{route} dispatches only the simple sibling"
        );
        assert_eq!(
            calls
                .lock()
                .expect("provider request recorder is available")
                .as_slice(),
            std::slice::from_ref(&expected_sibling_options),
            "{route} sends only the sibling to Kani with its effective options"
        );
    }
    assert_eq!(
        source.outcome.as_json(),
        package.outcome.as_json(),
        "source and package prove routes produce the same document"
    );

    let mut refused_source_request = source_request.clone();
    refused_source_request["request"]["items"][0]["options"]["solver_limit"] = json!("10");
    let mut refused_package_request = package_request.clone();
    refused_package_request["request"]["items"][0]["options"]["solver_limit"] = json!("10");
    let (refused_source, refused_source_calls) = run(
        "prove-source-expanded-option-refusal.json",
        &refused_source_request,
    );
    let (refused_package, refused_package_calls) = run(
        "prove-package-expanded-option-refusal.json",
        &refused_package_request,
    );

    for (route, result, calls) in [
        ("source", &refused_source, &refused_source_calls),
        ("package", &refused_package, &refused_package_calls),
    ] {
        let generated_second = &result.outcome.items()[1];
        assert_eq!(
            generated_second["request_index"],
            1,
            "{route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(generated_second["category"], "refusal");
        assert_eq!(
            generated_second["record"]["diagnostic"]["cause"],
            "unknown-option",
            "{route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(
            generated_second["record"]["diagnostic"]["detail"]["option"],
            "solver_limit",
            "{route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(
            generated_second["record"]["diagnostic"]["detail"]["value"],
            "10",
            "{route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(
            generated_second["record"]["diagnostic"]["detail"]["pointer"],
            "/request/items/0/options/solver_limit",
            "expanded request_index 1 retains the original authored input pointer: {route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(
            result.outcome.items()[generated.len()]["record"]["result"],
            "proved",
            "the simple sibling remains dispatchable: {route}: {}",
            result.outcome.as_json()
        );
        assert_eq!(
            calls
                .lock()
                .expect("provider request recorder is available")
                .as_slice(),
            std::slice::from_ref(&expected_sibling_options),
            "only the simple sibling reaches Kani: {route}"
        );
    }
    assert_eq!(
        refused_source.outcome.as_json(),
        refused_package.outcome.as_json(),
        "source and package option-refusal documents match"
    );
}

/// A real initial mapping violation replays through the package's checked owner.
#[trace("FR-940-AC-54", "FSpec-FR-485-AC-9", "FSpec-FR-485-AC-18")]
#[test]
fn package_initial_contract_violation_replays_against_its_checked_owner() {
    use fsl_replay::contract_check::{
        read_contract_counterexample_document, replay_contract_counterexample,
        ContractCounterexampleDocument, ContractObligation, ContractReplayRequest, ReadDocument,
    };

    let ws = Workspace::new("package-initial-contract-violation-replay");
    let (_request_path, request, world) = prepare_refinement_request_variant(
        &ws,
        &refinement_fixture::cas_refines_counter(),
        json!([{"claim": "CasRefinesCounter", "kind": "operation-contract"}]),
        false,
        refinement_fixture::Variant {
            concrete_value: 1,
            ..refinement_fixture::Variant::CAS
        },
    );
    let (members, bytes) = package_selection(&ws, &request["request"]);
    let compiled =
        fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).expect("the handoff compiles");
    let read_limits = fsl_package::V2ReadLimits::fixture();
    let admitted = fsl_package::admit_checked_package(&bytes, compiled.packages(), read_limits)
        .expect("the package bytes admit");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = read_limits.execution_resources(witness_bounds.cancel());
    let identities = fsl_package::ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json")))
            .expect("identity rows are readable"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identity rows admit");
    let equality = fsl_package::ReadEqualityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
            .expect("equality rows are readable"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("equality rows admit");
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("identity and equality rows join");
    let input = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        &bare,
        compiled.packages(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        witness_bounds,
        &witness_storage,
    )
    .expect("package model input");

    let package_run = package_analyze(&ws, &members);
    let item = package_run.item(0);
    let claim_document = &item["request"]["claim"];
    let node_document = &claim_document["node"];
    let package_name = node_document["package"]
        .as_str()
        .expect("the package claim has a namespace");
    let path = node_document["path"]
        .as_array()
        .expect("the package claim has a node path")
        .iter()
        .map(|segment| {
            filament_exact::PathSegment::Text(
                segment
                    .as_str()
                    .expect("the claim path uses text segments")
                    .to_owned(),
            )
        })
        .collect();
    let node_ordinal = node_document["ordinal"]
        .as_u64()
        .expect("the package claim node has an ordinal");
    let node = fixture_key(package_name, path, node_ordinal);
    let occurrence = &claim_document["occurrence"];
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(
        node,
        fixture_origin(
            occurrence["role"]
                .as_str()
                .expect("the generated claim has a role"),
            occurrence["ordinal"]
                .as_u64()
                .expect("the generated claim has an ordinal"),
        ),
    );
    assert_eq!(claim.origin().ordinal(), 0, "the initial occurrence");
    let native_request = fsl_analyze::contract_check::ContractRequest {
        package: Some(compiled.checked()),
        input: None,
        claim: fsl_engine_kernel::contract_selection::select_contract(compiled.checked(), &claim, fixture_bounds(), fixture_storage())
            .expect("the selection fits fixture bounds")
            .expect("selects the initial rule"),
        subject: world.concrete_request(),
        abstract_subject: Some(fsl_analyze::contract_check::AbstractSubject {
            package: compiled.checked(),
            initial: vec![world.abstract_initial()],
        }),
        max_cases: None,
    };
    let mut typed_document: Option<ContractCounterexampleDocument> = None;
    let outcome = fsl_analyze::contract_check::check_contract(
        native_request,
        &mut TestRoot::new().exec(),
        |request, candidate, wire, ctx| {
            fsl_replay::contract_check::replay_contract_counterexample(request, candidate, ctx).map(
                |reproduced| {
                    reproduced.map(|reproduced| {
                        let selected = fsl_replay::contract_check::select_contract(
                            compiled.checked(),
                            &request.claim,
                            ctx.route(),
                        )
                        .expect("the source claim selection fits route bounds")
                        .expect("the source claim selects its initial rule");
                        let concrete = world.concrete_system(ctx);
                        let abstract_system = world.abstract_system(ctx);
                        let target = fsl_replay::contract_check::ContractTargetData {
                            claim: selected,
                            package: Some(compiled.checked()),
                            simulation: None,
                            concrete: &concrete,
                            abstract_system: Some(&abstract_system),
                        };
                        typed_document = Some(
                            fsl_replay::contract_check::contract_target_document(
                                &target,
                                reproduced.counterexample(),
                                ctx,
                            )
                            .expect("the genuine source violation has a typed document"),
                        );
                        let wire = wire(reproduced.counterexample(), ctx);
                        (reproduced, wire)
                    })
                },
            )
        },
    )
    .expect("the source-native contract check runs");
    let fsl_analyze::contract_check::ContractOutcome::Refuted(_, wire) = outcome else {
        panic!("the initial mapping violation is refuted: {outcome:?}");
    };
    let wire_document = wire
        .as_ref()
        .as_ref()
        .expect("the source-native counterexample serializes");
    let document = typed_document.expect("the source violation has its typed document");
    assert_eq!(
        serde_json::to_value(&document).expect("the source typed document serializes"),
        wire_document.clone()
    );
    assert_eq!(document.obligation, ContractObligation::SimulationInitial);
    assert_eq!(document.executions.len(), 1);

    // Both mappings and initial snapshots are genuine checked inputs. The
    // explicit data would replace the source bridge's required initial zero.
    let explicit_refinement = world.refinement();
    let operations = (0..explicit_refinement.refinement().steps().len())
        .map(|row| {
            let step = explicit_refinement.facts().step(row)?;
            let (declaring, name) = step.concrete_operation()?;
            let (anchor_declaring, _) = step.concrete_operation()?;
            let anchor = world
                .package()
                .checker_record()
                .operation_anchor_of(anchor_declaring, name)?;
            Some(fsl_replay::contract_check::ContractOperationIdentity {
                declaring,
                name: name.to_owned(),
                anchor,
            })
        })
        .collect::<Vec<_>>();
    let explicit_initial = vec![world.abstract_initial_one()];
    assert_ne!(explicit_initial, vec![world.abstract_initial()]);
    let explicit = fsl_replay::contract_check::ContractSimulationData {
        refinement: &explicit_refinement,
        proof_eligible: explicit_refinement.facts().proof_eligible(),
        world: world.package(),
        operations: &operations,
        abstract_initial: &explicit_initial,
    };
    let mixed = || fsl_analyze::contract_check::ContractRequest {
        package: Some(compiled.checked()),
        input: Some(fsl_analyze::contract_check::ContractInput::Simulation(
            &explicit,
        )),
        claim: fsl_engine_kernel::contract_selection::select_contract(compiled.checked(), &claim, fixture_bounds(), fixture_storage())
            .expect("the selection fits fixture bounds")
            .expect("the source owner's initial claim"),
        subject: world.concrete_request(),
        abstract_subject: Some(fsl_analyze::contract_check::AbstractSubject {
            package: compiled.checked(),
            initial: vec![world.abstract_initial()],
        }),
        max_cases: None,
    };
    let mixed_outcome = fsl_analyze::contract_check::check_contract::<()>(
        mixed(),
        &mut TestRoot::new().exec(),
        |_, _, _, _| panic!("mixed simulation inputs never reach replay"),
    );
    assert!(matches!(&mixed_outcome,
        Err(fsl_analyze::contract_check::ContractRefusal::Admission)),
        "explicit initial one cannot turn the source owner's initial violation into a proof: {mixed_outcome:?}");
    assert!(
        matches!(
            fsl_analyze::contract_check::read_received::<()>(mixed(), &document, &mut TestRoot::new().exec(), |_, _, _, _| panic!(
                "mixed simulation inputs never reach received replay"
            )),
            Err(fsl_analyze::contract_check::ContractRefusal::Admission)
        ),
        "received replay rejects the same mixed owner and explicit simulation"
    );

    let mut simulation = world.concrete_request();
    simulation.input = input.input();
    assert_eq!(
        package_initial_contract(
            &world,
            &input,
            fsl_engine_kernel::contract_selection::select_contract(compiled.checked(), &claim, fixture_bounds(), fixture_storage())
                .expect("the selection fits fixture bounds")
                .expect("the original initial occurrence")
        ),
        document
    );
    let subject = fsl_replay::checked_subject(&simulation, Vec::new()).expect("checked owner");
    assert!(matches!(
        subject.package,
        fsl_replay::SubjectPackage::Package(_)
    ));
    let replay = ContractReplayRequest {
        subject,
        claim,
        abstract_initial: vec![world.abstract_initial()],
    };
    let ReadDocument::Reproduced(reproduced) =
        read_contract_counterexample_document(&replay, &document, &mut TestRoot::new().exec()).expect("package document replay")
    else {
        panic!("the package's initial mapping violation must reproduce");
    };
    assert!(
        replay_contract_counterexample(&replay, reproduced.counterexample(), &mut TestRoot::new().exec())
            .expect("package native replay")
            .is_some(),
        "the independently read evidence also reproduces through the native entry"
    );
    let mut wrong_claim = document;
    wrong_claim.violated.occurrence.ordinal = 1;
    assert!(matches!(
        read_contract_counterexample_document(&replay, &wrong_claim, &mut TestRoot::new().exec())
            .expect("mismatched claim is a replay refusal"),
        ReadDocument::NotReproduced(_)
    ));
    let mut wrong_native_claim = reproduced.into_counterexample();
    wrong_native_claim.violated = filament_semantic_value::provenance::OccurrenceKey::new(
        wrong_native_claim.violated.node().clone(),
        fixture_origin("generated", 1),
    );
    assert!(replay_contract_counterexample(&replay, &wrong_native_claim, &mut TestRoot::new().exec())
        .expect("mismatched native claim is a replay refusal")
        .is_none());
}

/// Open abstract operation arguments retain source extent and route parity.
#[trace("FR-940-AC-54")]
#[test]
fn package_refinement_operation_contract_open_argument_matches_source_extent() {
    let ws = Workspace::new("refinement-operation-contract-open-argument");
    let variant = refinement_fixture::Variant::ADD;
    let refinement = refinement_fixture::cas_refines_counter_add();
    let (request_path, request, world) = prepare_refinement_request_variant(
        &ws,
        &refinement,
        json!([{
            "claim": "CasRefinesCounter",
            "kind": "operation-contract"
        }]),
        false,
        variant,
    );
    let source = analyze(&request_path);
    let (members, _bytes) = package_selection(&ws, &request["request"]);
    let node = world
        .refinement()
        .identity()
        .expect("the refinement has a V2 package node")
        .clone();
    let generated = generated_operation_contract_ordinals(&world, &node);
    let owner = refinement_owner(&source);
    assert_generated_occurrences(&source, &owner, &generated);

    let package = package_analyze(&ws, &members);
    assert_generated_occurrences(&package, &owner, &generated);
    assert_eq!(
        package.exit,
        source.exit,
        "source: {}\npackage: {}",
        source.document(),
        package.document()
    );
    assert_eq!(package.stdout, source.stdout);
    let open_ordinal = *generated.last().expect("the final generated step ordinal");
    for run in [&source, &package] {
        let document = run.document();
        let items = document["items"].as_array().expect("settled items");
        let open_argument = items
            .iter()
            .find(|item| item["request"]["claim"]["occurrence"]["ordinal"] == open_ordinal)
            .expect("the final generated bump step has an open abstract argument");
        assert_eq!(
            open_argument["request"]["extent"],
            json!({"classification": "unbounded", "finite_bound_available": true}),
            "the Integer open argument is unbounded but has a finite bound available: {document}"
        );
        assert_eq!(label(open_argument), "unsupported", "{document}");
        assert_eq!(
            open_argument["record"]["diagnostic"]["cause"], "requires-bound",
            "{document}"
        );
        let non_open = items
            .iter()
            .find(|item| item["request"]["claim"]["occurrence"]["ordinal"] == 1)
            .expect("the first generated step has no open argument");
        assert_eq!(
            non_open["request"]["extent"]["classification"], "unbounded",
            "the fixture leaves the refinement's open Integer argument unbounded: {document}"
        );
    }
}

/// Unmapped concrete invariant contexts still contribute package extents.
#[trace("FR-940-AC-54")]
#[test]
fn package_refinement_extent_includes_unmapped_concrete_invariant_contexts() {
    let ws = Workspace::new("refinement-operation-contract-unmapped-invariant-context");
    let refinement = refinement_fixture::cas_refines_counter();
    let (request_path, request, world) = prepare_refinement_request_variant(
        &ws,
        &refinement,
        json!([{
            "claim": "CasRefinesCounter",
            "kind": "operation-contract"
        }]),
        false,
        refinement_fixture::Variant::CAS,
    );
    add_unmapped_concrete_invariant(&ws, &request_path);

    let source = analyze(&request_path);
    let (members, bytes) = package_selection(&ws, &request["request"]);
    let compiled =
        fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).expect("the handoff compiles");
    let read_limits = fsl_package::V2ReadLimits::fixture();
    let admitted = fsl_package::admit_checked_package(&bytes, compiled.packages(), read_limits)
        .expect("the package bytes admit");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = read_limits.execution_resources(witness_bounds.cancel());
    let identities = fsl_package::ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json")))
            .expect("identity rows are readable"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identity rows admit");
    let equality = fsl_package::ReadEqualityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
            .expect("equality rows are readable"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("equality rows admit");
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("identity and equality rows join");
    let input = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        &bare,
        compiled.packages(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        witness_bounds,
        &witness_storage,
    )
    .expect("package model input");
    let refinement_node = admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|candidate| candidate.semantic_form.as_ref() == "refinement")
        .expect("the refinement node")
        .node_id
        .clone();
    let refinement_view =
        fsl_package::AnalysisView::operation_contract_refinement_view(&bare, &refinement_node)
            .expect("the admitted refinement view");
    let package_refinement = fsl_replay::read_package_refinement(
        refinement_view,
        &bare,
        &input,
        fsl_replay::OpenArgumentRows::Admit,
        &FixtureContext::new().exec(),
    )
    .expect("the package refinement reads");
    let extents = fsl_analyze::analyze::document::simulation_extents(
        refinement_view,
        &input,
        &package_refinement,
        u64::MAX,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package refinement reads");
    let model = input.refinement_model();
    let unmapped_type = refinement_fixture::key(refinement_fixture::CAS, "Unmapped");
    let unmapped_identity = model
        .type_identity(&unmapped_type)
        .expect("the unmapped concrete model type identity");
    assert!(
        !refinement_view.objects().iter().any(|row| {
            row.concrete_type.path.iter().any(|segment| {
                matches!(
                    segment,
                    filament_contract_model::CheckedNodePathSegment::Name(name)
                        if name.as_ref() == "Unmapped"
                )
            })
        }),
        "the refinement has no explicit object mapping for Unmapped"
    );
    assert!(
        input.state_clauses().iter().any(|clause| {
            clause.name == "UnmappedInvariant"
                && clause.invariant
                && clause.context == unmapped_identity
        }),
        "the admitted package input contains the Unmapped invariant"
    );
    let unmapped_population = model
        .covering_population(&unmapped_identity, fixture_bounds(), fixture_storage())
        .expect("the population lookup fits fixture bounds")
        .expect("one population covers the unmapped type")
        .expect("the open population covers the unmapped type");
    let unmapped_domain = model
        .population_domain_key(&unmapped_population, fixture_bounds(), fixture_storage())
        .expect("the population key fits fixture bounds")
        .expect("the population domain key");
    let extent = extents
        .first()
        .expect("the initial generated occurrence extent");
    let fsl_semantics::family::ClaimExtent::Unbounded(domains) = extent else {
        panic!("the open invariant population makes the package extent unbounded: {extent:?}");
    };
    assert_eq!(
        domains.kind(&unmapped_domain),
        Some(fsl_foundation::bound::DomainKind::Population),
        "the open unmapped invariant population must be retained: {extent:?}"
    );
    let package = package_analyze(&ws, &members);
    let node = world
        .refinement()
        .identity()
        .expect("the refinement has a V2 package node")
        .clone();
    let generated = generated_operation_contract_ordinals(&world, &node);
    assert!(
        source.document()["items"]
            .as_array()
            .is_some_and(|items| !items.is_empty()),
        "source selection should emit refinement items: {}",
        source.document()
    );
    let owner = refinement_owner(&source);
    assert_generated_occurrences(&source, &owner, &generated);
    assert_generated_occurrences(&package, &owner, &generated);
    assert_eq!(
        package.exit,
        source.exit,
        "source: {}\npackage: {}",
        source.document(),
        package.document()
    );
    assert_eq!(package.stdout, source.stdout);
    let source_document = source.document();
    let source_items = source_document["items"].as_array().expect("source items");
    for item in source_items {
        if item["request"]["claim"]["occurrence"]["role"] == "generated" {
            assert_eq!(
                item["request"]["extent"]["classification"], "unbounded",
                "the unmapped invariant reads an open concrete population: {item}"
            );
        }
    }
}

/// Hidden, history and `any` refinements select their declaration occurrence
/// and settle the same typed not-proof-eligible refusal on both routes.
#[trace("FR-940-AC-55", "FR-940-AC-57", "FSpec-FR-485-AC-14", "FR-621-AC-37")]
#[test]
fn ineligible_refinement_operation_contract_uses_declaration_occurrence() {
    let base = refinement_fixture::cas_refines_counter();
    let hidden = base.clone();
    let mut history = base.clone();
    let close = history.rfind('}').expect("the refinement body closes");
    history.insert_str(
        close,
        "history Impl::Counter.last : Option<Int[0, 1]> = 0 { }\n",
    );
    let any = base.replace(
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> any;",
    );
    assert_ne!(any, base, "the any-row fixture changes the step");

    for (case, refinement) in [("hidden", hidden), ("history", history), ("any", any)] {
        let ws = Workspace::new(&format!("refinement-{case}-operation-contract-package"));
        let (source, members, bytes, _world) = if case == "hidden" {
            refinement_request_with_hidden_abstract_field(&ws, &refinement)
        } else {
            refinement_request(&ws, &refinement)
        };
        let source_owner = refinement_owner(&source);
        let package = package_analyze(&ws, &members);
        for run in [&source, &package] {
            let document = run.document();
            let items = document["items"]
                .as_array()
                .expect("one not-proof-eligible item");
            assert_eq!(items.len(), 1, "case {case}: {document}");
            let item = &items[0];
            assert_eq!(item["request_index"], 0, "case {case}: {item}");
            let claim = &item["request"]["claim"];
            assert_eq!(claim["node"], source_owner, "case {case}: {item}");
            assert_eq!(
                claim["node"]["path"],
                json!(["relation", "refinement", "CasRefinesCounter"])
            );
            assert_eq!(claim["occurrence"]["role"], "declaration");
            assert_eq!(claim["occurrence"]["ordinal"], 0);
            assert_eq!(label(item), "unsupported", "case {case}: {item}");
            assert_eq!(
                contract_refusal_reason(item),
                Some("no-contract-level-reading"),
                "case {case}: {item}"
            );
            assert!(item.get("check").is_none(), "no check ran: {item}");
            assert!(
                item.get("counterexample").is_none(),
                "no counterexample: {item}"
            );
        }
        assert_eq!(source.stdout, package.stdout, "case {case}");

        let wire: Value = serde_json::from_slice(&bytes).expect("emitted package JSON");
        let refinement_node = wire["semantic_graph"]["nodes"]
            .as_array()
            .expect("semantic nodes")
            .iter()
            .find(|node| node["semantic_form"] == "refinement")
            .expect("refinement node");
        assert_eq!(
            refinement_node["occurrences"],
            json!([{"role": "declaration", "ordinal": 0}]),
            "case {case} retains only its declaration occurrence"
        );
        assert!(
            wire["requirement_items"]
                .as_array()
                .expect("requirement rows")
                .iter()
                .all(|row| row["claim"]["node"]["path"]
                    != json!(["relation", "refinement", "CasRefinesCounter"])
                    || row["kind"] != "operation-contract"),
            "case {case} has no FR-146 generated rows"
        );
    }
}

/// Expanding a refinement selector keeps later sibling selections ordered
/// and assigns fresh contiguous indices on both routes.
#[trace("FR-940-AC-54")]
#[test]
fn refinement_operation_contract_expansion_preserves_sibling_order_and_indices() {
    let ws = Workspace::new("refinement-operation-contract-sibling");
    let original = refinement_fixture::cas_refines_counter();
    let refinement = original
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !line.starts_with("assume fair") && !line.starts_with("ensure fair")
        })
        .collect::<Vec<_>>()
        .join("\n");
    assert!(original
        .lines()
        .any(|line| line.trim_start().starts_with("assume fair")));
    assert!(original
        .lines()
        .any(|line| line.trim_start().starts_with("ensure fair")));
    assert!(refinement
        .lines()
        .all(|line| !line.trim_start().starts_with("assume fair")
            && !line.trim_start().starts_with("ensure fair")));
    let selection = json!({
        "claim": "CasRefinesCounter",
        "kind": "operation-contract"
    });
    let (source, members, _, world) = refinement_request_with_items(
        &ws,
        &refinement,
        json!([
            selection.clone(),
            selection,
            {"claim": "CasRefinesCounter", "kind": "temporal-satisfaction"}
        ]),
    );
    let refinement_node = world
        .refinement()
        .identity()
        .expect("the refinement has a V2 package node")
        .clone();
    let ordinals = generated_operation_contract_ordinals(&world, &refinement_node);
    let expected: Vec<_> = ordinals.iter().chain(&ordinals).copied().collect();
    let source_owner = refinement_owner(&source);
    let package = package_analyze(&ws, &members);
    for run in [&source, &package] {
        let document = run.document();
        let items = document["items"].as_array().expect("expanded items");
        assert_eq!(items.len(), expected.len() + 1, "{document}");
        let mut actual = Vec::with_capacity(expected.len());
        for (index, item) in items.iter().take(expected.len()).enumerate() {
            assert_eq!(item["request_index"], json!(index), "{document}");
            let claim = &item["request"]["claim"];
            assert_eq!(claim["node"], source_owner, "{document}");
            assert_eq!(
                claim["node"]["path"],
                json!(["relation", "refinement", "CasRefinesCounter"])
            );
            assert_eq!(claim["occurrence"]["role"], "generated");
            actual.push(
                claim["occurrence"]["ordinal"]
                    .as_u64()
                    .expect("generated occurrence ordinal"),
            );
        }
        assert_eq!(actual, expected, "{}", run.document());
        let sibling = items.last().expect("later temporal sibling");
        assert_eq!(sibling["request_index"], json!(expected.len()));
        assert_eq!(sibling["request"]["kind"], "temporal-satisfaction");
        assert_eq!(sibling["request"]["claim"]["node"], source_owner);
        assert_eq!(
            sibling["request"]["claim"]["node"]["path"],
            json!(["relation", "refinement", "CasRefinesCounter"])
        );
        assert_eq!(
            sibling["request"]["claim"]["occurrence"]["role"],
            "declaration"
        );
        assert_eq!(sibling["request"]["claim"]["occurrence"]["ordinal"], 0);
    }
    assert_eq!(source.stdout, package.stdout);
}

/// The package route expands the named refinement selector and renumbers a later sibling.
#[trace("FR-940-AC-54")]
#[test]
fn package_refinement_operation_contract_expansion_preserves_sibling_indices() {
    let ws = Workspace::new("package-refinement-operation-contract-sibling");
    let refinement = refinement_fixture::cas_refines_counter();
    let selection = json!({
        "claim": "CasRefinesCounter",
        "kind": "operation-contract"
    });
    let (_request_path, request, world) = prepare_refinement_request_with_model_edit(
        &ws,
        &refinement,
        json!([selection.clone(), selection]),
        false,
    );
    let (members, _bytes) = package_selection(&ws, &request["request"]);
    let generated = generated_operation_contract_ordinals(
        &world,
        &world
            .refinement()
            .identity()
            .expect("the refinement has a V2 package node"),
    );
    let expected: Vec<_> = generated.iter().chain(&generated).copied().collect();

    let package = package_analyze(&ws, &members);
    let document = package.document();
    let items = document["items"].as_array().expect("package items");
    assert_eq!(items.len(), expected.len(), "{document}");
    let owner = items[0]["request"]["claim"]["node"].clone();
    let mut actual = Vec::with_capacity(expected.len());
    for (index, item) in items.iter().enumerate() {
        assert_eq!(item["request_index"], json!(index), "{document}");
        assert_eq!(item["request"]["kind"], "operation-contract", "{document}");
        let claim = &item["request"]["claim"];
        assert_eq!(claim["node"], owner, "{document}");
        assert_eq!(
            claim["node"]["path"],
            json!(["relation", "refinement", "CasRefinesCounter"])
        );
        assert_eq!(claim["occurrence"]["role"], "generated", "{document}");
        actual.push(
            claim["occurrence"]["ordinal"]
                .as_u64()
                .expect("generated occurrence ordinal"),
        );
    }
    assert_eq!(actual, expected, "{document}");
}

/// Execute the initial rule from its admitted package declaration and original subjects.
fn package_initial_contract<'a>(
    world: &'a refinement_fixture::World,
    input: &'a fsl_eval::simulation::model::PackageModelInput<'a>,
    claim: fsl_replay::contract_check::ContractClaim,
) -> fsl_replay::contract_check::ContractCounterexampleDocument {
    use fsl_replay::contract_check::{
        replay_contract_counterexample, ContractCounterexampleDocument, ContractObligation,
    };
    let bare = input.package();
    let explicit_refinement = world.refinement();
    let mut simulation = world.concrete_request();
    simulation.input = input.input();
    let declaration = bare
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| bare.node_key(&node.node_id, fixture_bounds(), fixture_storage())
            .expect("the node key fits fixture bounds").as_ref() == Some(claim.claim().node()))
        .expect("the admitted refinement declaration");
    let view =
        fsl_package::AnalysisView::operation_contract_refinement_view(bare, &declaration.node_id)
            .expect("the actual admitted refinement view");
    let package_refinement = fsl_analyze::read_package_refinement(
        view,
        bare,
        input,
        fsl_replay::OpenArgumentRows::Admit,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package-only simulation reads its genuine declaration");
    let package_operations = view
        .steps()
        .iter()
        .map(|row| {
            let source = row
                .source_node
                .as_ref()
                .expect("the original operation node");
            let (context, name) = bare
                .operation_anchor(source, fixture_bounds(), fixture_storage())
                .expect("the operation anchor fits fixture bounds")
                .expect("the admitted operation anchor");
            let owner = bare
                .object_declaration_key(context)
                .expect("the original declaring type");
            Some(fsl_replay::contract_check::ContractOperationIdentity {
                declaring: input
                    .refinement_model()
                    .type_identity(&owner)
                    .expect("the admitted model type"),
                name,
                anchor: bare
                    .node_key(source, fixture_bounds(), fixture_storage())
                    .expect("the operation identity fits fixture bounds")
                    .expect("the operation's original structural identity"),
            })
        })
        .collect::<Vec<_>>();
    let package_initial = vec![world.abstract_initial()];
    let package_data = fsl_replay::contract_check::ContractSimulationData {
        refinement: &package_refinement,
        proof_eligible: explicit_refinement.facts().proof_eligible(),
        world: input,
        operations: &package_operations,
        abstract_initial: &package_initial,
    };
    let mut typed_document: Option<ContractCounterexampleDocument> = None;
    let package_outcome = fsl_analyze::contract_check::check_contract(
        fsl_analyze::contract_check::ContractRequest {
            package: None,
            input: Some(fsl_analyze::contract_check::ContractInput::Simulation(
                &package_data,
            )),
            claim,
            subject: simulation,
            abstract_subject: None,
            max_cases: None,
        },
        &mut TestRoot::new().exec(),
        |request, candidate, wire, ctx| {
            replay_contract_counterexample(request, candidate, ctx).map(|reproduced| {
                reproduced.map(|reproduced| {
                    let mut document_subject = world.concrete_request();
                    document_subject.input = input.input();
                    let system = fsl_eval::simulation::model::ModelSystem::new(
                        document_subject,
                        ctx,
                    )
                    .expect("the document subject is admitted");
                    let abstract_system = world.abstract_system(ctx);
                    let selected = fsl_analyze::contract_check::select_package_contract(
                        input,
                        &request.claim,
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .expect("the package claim selection fits route bounds")
                    .expect("the package claim selects the initial rule");
                    let target = fsl_replay::contract_check::ContractTargetData {
                        claim: selected,
                        package: None,
                        simulation: Some(&package_data),
                        concrete: &system,
                        abstract_system: Some(&abstract_system),
                    };
                    typed_document = Some(
                        fsl_replay::contract_check::contract_target_document(
                            &target,
                            reproduced.counterexample(),
                            ctx,
                        )
                        .expect("the genuine package violation has a typed document"),
                    );
                    ((), wire(reproduced.counterexample(), ctx))
                })
            })
        },
    )
    .expect("the honest package-only simulation is still admitted");
    let fsl_analyze::contract_check::ContractOutcome::Refuted(_, package_wire) = package_outcome
    else {
        panic!("the package-only initial mapping violation stays refuted: {package_outcome:?}");
    };
    let document = typed_document.expect("the package violation has its typed document");
    let serialized = serde_json::to_value(&document).expect("the typed document serializes");
    let wire = package_wire.as_ref().as_ref().expect("the package wire exists");
    assert_eq!(&serialized, wire);
    assert_eq!(document.obligation, ContractObligation::SimulationInitial);
    assert_eq!(document.executions.len(), 1);
    document
}
