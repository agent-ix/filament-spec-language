// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1210 / FR-480-AC-7: package source references replay in any order and
//! malformed package source lists refuse before the spine recompiles.

use std::collections::BTreeMap;

use filament_exact::{Cancel, PathSegment, ValueLimits};
use filament_semantic_value::catalog::Category;
use fsl_cst::SyntaxLimits as SourceLimits;
use fsl_foundation::SourceIdentity;
use fsl_package::ObligationIdentity;
use fsl_replay::spine::{self, ParseRequest};
use fsl_replay::{
    call_site, replay_state_clause, CallSiteInputs, DependencyEntryWire, DependencyInput,
    DisagreementCause, EnvelopeSource, QualifiedName, ReplayLimits, ReplayRefusal,
    ReplayRequestWire, ReplayResult, ReplayResultVerdict, ReplaySource, ReplayTargetMembers,
    RequestTargetWire, StateClauseCounterexample, StateEnvironment, SuppliedLibrary,
    WitnessEnvelope, WitnessPacket,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{ClauseSelectionInput, DocumentRef, SelectedObject};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn fixture_value_limits() -> ValueLimits {
    fsl_replay_base::limits::default_value_limits()
}

const FIRST: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(): Boolean pure { h() }\n";
const CALL_SITE_SEED: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(): Boolean pure { h() }\n\
    function h using v(): Boolean pure { true }\n";
const SECOND: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function h using v(): Boolean pure { true }\n";
const AUTHORITY: &str = "agent-ix";
const FIRST_ID: &str = "test:replay-first";
const SECOND_ID: &str = "test:replay-second";
const PACKAGE: &str = "example/config-version";
const HISTORY: &str = "ix://example/config-version/config_history";
const LIBRARY_FIRST: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function f using v(x: Boolean): Boolean pure { g(x) }\n";
const LIBRARY_SECOND: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function g using v(x: Boolean): Boolean pure { x }\n";
const LIBRARY_CALLER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    import \"test/library\" as l;\n\
    function p using v(): Boolean pure { l::f(true) }\n";

fn selected() -> QualifiedName {
    QualifiedName::new(vec![fsl_replay_base::test_support::fixture_identifier("p")]).unwrap()
}

fn reference(identity: &str) -> (String, String) {
    (AUTHORITY.to_owned(), identity.to_owned())
}

fn with_sources(bytes: &[u8], sources: Vec<(String, String)>) -> fsl_replay::ReplayPackage {
    let mut package: Value = serde_json::from_slice(bytes).unwrap();
    package["lock"]["sources"] = Value::Array(
        sources
            .into_iter()
            .map(|(authority, identity)| json!({"authority": authority, "identity": identity}))
            .collect(),
    );
    let encoded = serde_json::to_vec(&package).unwrap();
    let document = filament_canonical::read(&encoded, ReplayLimits::default().input_bytes).unwrap();
    let bytes = filament_canonical::to_vec(
        &document.root(),
        filament_canonical::Limits::new(ReplayLimits::default().input_bytes),
    )
    .unwrap();
    fsl_replay::ReplayPackage::read(&bytes, ReplayLimits::default().input_bytes).unwrap()
}

fn positive_multi_unit_package() -> Vec<u8> {
    let identities = [
        SourceIdentity::new(AUTHORITY, FIRST_ID),
        SourceIdentity::new(AUTHORITY, SECOND_ID),
    ];
    let units = [FIRST.as_bytes(), SECOND.as_bytes()];
    let cancel = Cancel::new();
    let parsed = identities
        .iter()
        .zip(units)
        .map(|(source, bytes)| {
            spine::parse(
                &ParseRequest {
                    source,
                    path: source.label(fsl_foundation::SourceLabel::Identity),
                    bytes,
                },
                SourceLimits::default(),
                &cancel,
            )
            .unwrap()
            .into_value()
        })
        .collect();
    let dependencies = DependencyInput::default();
    let admitted = spine::admit_parsed_unit_list(parsed, &dependencies).unwrap();
    let packages = fsl_model_intake::package_input(
        std::iter::empty::<&[u8]>(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let models = spine::select_units(
        &admitted,
        &packages,
        ModelNormalizationLimits::default(),
        SourceLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
    .into_value();
    let checked = spine::check_units(
        &admitted,
        fsl_replay::spine::UnitCheckOptions::new(
            "fixture".to_owned(),
            &models,
            &dependencies,
            spine::SpineLimits::default(),
            fixture.bounds(),
            fixture.storage(),
        ),
    )
    .unwrap()
    .into_value();
    spine::package(
        &checked[0],
        spine::PackageEmissionLimits::default(),
        &cancel,
    )
    .unwrap()
    .into_value()
    .package()
    .bytes()
    .to_vec()
}

fn request(source_order: Vec<&str>, documents: Vec<Vec<u8>>) -> ReplayRequestWire {
    let first_identity = SourceIdentity::new(AUTHORITY, FIRST_ID);
    let fixture = FixtureContext::new();
    let selection = call_site(
        &fsl_cst::ParserContext::new(),
        first_identity,
        fsl_replay::CallSiteUnit::new("fixture".to_owned(), FIRST_ID, CALL_SITE_SEED.as_bytes()),
        fsl_replay::CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &fsl_replay::RequestClocks::default(),
        },
        &selected(),
        &fixture.exec(),
    )
    .expect("the function site is discoverable in the first source");
    let site = selection.site;
    let target = RequestTargetWire::function(selected(), site.declaration.clone());
    let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "replay-multi-source".to_owned(),
    };
    let mut documents = documents;
    documents.extend(
        crate::support::replay_source_documents::function_source_documents(
            &invocation,
            &observation,
        ),
    );
    ReplayRequestWire {
        certificate: None,
        package: with_sources(
            &positive_multi_unit_package(),
            source_order.into_iter().map(reference).collect(),
        ),
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: target,
        source: std::sync::Arc::new(ReplaySource::Input(Vec::new())),
        observation: Some(observation),
        invocation: Some(invocation.clone()),
        source_invocation: Some(invocation),
        obligation_identity: site.obligation_identity().clone(),
        backend: "tc-1210".to_owned(),
        state_environment: StateEnvironment::default(),
        value_limits: fixture_value_limits(),
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![
            (
                AUTHORITY.to_owned(),
                FIRST_ID.to_owned(),
                FIRST.as_bytes().to_vec(),
            ),
            (
                AUTHORITY.to_owned(),
                SECOND_ID.to_owned(),
                SECOND.as_bytes().to_vec(),
            ),
        ],
        documents,
    }
}

fn d10_model_document() -> Vec<u8> {
    fn query(name: &str) -> Value {
        let identity = format!("ix://{PACKAGE}/ConfigVersion/{name}");
        json!({
            "identity": identity,
            "name": name,
            "params": [],
            "returns": {
                "typeRef": "ix://filament/native/Integer",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "nullable": false,
            },
            "pre": [], "post": [],
            "origin": {"source": {"sourceIdentity": format!("ix://{PACKAGE}/spec"), "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
            "frame": {"modifies": [], "creates": [], "deletes": []},
        })
    }

    let mut envelope: Value =
        serde_json::from_str(crate::support::config_version_spine::spine::DOMAIN_PACKAGE)
            .expect("domain model fixture parses");
    let types = envelope["types"].as_array_mut().expect("types");
    let config = types
        .iter_mut()
        .find(|node| node["identity"] == format!("ix://{PACKAGE}/ConfigVersion"))
        .expect("ConfigVersion type");
    config["operations"] = json!([query("size"), query("other")]);
    let mut sub_size = query("size");
    sub_size["identity"] = json!(format!("ix://{PACKAGE}/Sub/size"));
    sub_size["redefines"] = json!(format!("ix://{PACKAGE}/ConfigVersion/size"));
    let mut probe = query("probe");
    probe["identity"] = json!(format!("ix://{PACKAGE}/Sub/probe"));
    types.push(json!({
        "identity": format!("ix://{PACKAGE}/Sub"),
        "displayName": format!("ix://{PACKAGE}/Sub"),
        "kind": {"module": PACKAGE, "name": "object_type"},
        "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "origin": {"generated": {"generatorIdentity": format!("ix://{PACKAGE}/Sub"), "generatorVersion": "1.0.0", "inputIdentities": [format!("ix://{PACKAGE}/Sub")]}},
        "supertypes": [format!("ix://{PACKAGE}/ConfigVersion")], "fields": [],
        "operations": [sub_size, probe],
    }));
    let history = envelope["populations"]
        .as_array_mut()
        .expect("populations")
        .iter_mut()
        .find(|population| population["identity"] == HISTORY)
        .expect("config history population");
    history["members"]
        .as_array_mut()
        .expect("population members")
        .push(json!(format!("ix://{PACKAGE}/Sub")));
    serde_json::to_vec(&envelope).expect("model document serializes")
}

struct D10Units {
    sources: Vec<(&'static str, String)>,
    model_document: Vec<u8>,
    occurrence_key: filament_semantic_value::provenance::OccurrenceKey,
    clause_node: filament_exact::NodeKey,
    package_bytes: Vec<u8>,
}

fn d10_units(reverse: bool) -> D10Units {
    let lookup = "(lookup<M::ConfigVersion>(M::config_history, self) absent undefined) = self";
    let first = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile m = \"filament.model.complete/v1\";\n\
         model M = {PACKAGE:?};\n\
         body sizeA using m on M::ConfigVersion::size() {{ 1 }}\n\
         body sizeB using m on M::Sub::size() {{ 2 }}\n\
         pre PA using m on M::ConfigVersion::size {{ false }}\n\
         pre PB1 using m on M::Sub::size {{ {lookup} }}\n\
         pre I using m on M::Sub::probe {{ self.size() = 2 }}\n"
    );
    let second = String::from(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile m = \"filament.model.complete/v1\";\n\
         model M = \"example/config-version\";\n\
         pre PB2 using m on M::Sub::size { false }\n",
    );
    let identities = [
        SourceIdentity::new("test", "d10:u1"),
        SourceIdentity::new("test", "d10:u2"),
    ];
    let texts = [first, second];
    let order = if reverse { [1, 0] } else { [0, 1] };
    let requests = order
        .iter()
        .map(|index| ParseRequest {
            source: &identities[*index],
            path: identities[*index].identity.as_str(),
            bytes: texts[*index].as_bytes(),
        })
        .collect::<Vec<_>>();
    let cancel = Cancel::new();
    let parsed = requests
        .iter()
        .map(|request| {
            spine::parse(request, SourceLimits::default(), &cancel)
                .expect("D10 unit parses")
                .into_value()
        })
        .collect();
    let dependencies = DependencyInput::default();
    let admitted = spine::admit_parsed_unit_list(parsed, &dependencies).expect("units admit");
    let model = d10_model_document();
    let packages = fsl_model_intake::package_input(
        [model.as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("D10 model inputs");
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let models = spine::select_units(
        &admitted,
        &packages,
        ModelNormalizationLimits::default(),
        SourceLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("D10 model selections admit")
    .into_value();
    let checked = spine::check_units(
        &admitted,
        fsl_replay::spine::UnitCheckOptions::new(
            "d10-package".to_owned(),
            &models,
            &dependencies,
            spine::SpineLimits::default(),
            fixture.bounds(),
            fixture.storage(),
        ),
    )
    .expect("D10 links")
    .into_value();
    let clause = checked[0]
        .package()
        .checked()
        .state_clause("I")
        .expect("D10 precondition exists");
    let clause_node = clause.identity().clone();
    let occurrence_key = filament_semantic_value::provenance::OccurrenceKey::new(
        clause_node.clone(),
        clause.claim().clone(),
    );
    let package_bytes = fsl_package::emit(
        checked[0].package(),
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            .through_original_operation(),
    )
    .expect("D10 package emits")
    .package()
    .bytes()
    .to_vec();
    let sources = order
        .iter()
        .map(|index| {
            (
                if *index == 0 { "d10:u1" } else { "d10:u2" },
                texts[*index].clone(),
            )
        })
        .collect();
    D10Units {
        sources,
        model_document: model,
        occurrence_key,
        clause_node,
        package_bytes,
    }
}

/// Keep the original two-unit D10 producer inputs beside any exported bytes.
/// The optional directory is for regenerating the downstream admission corpus.
#[trace("FR-531-AC-66")]
#[test]
fn d10_emission_keeps_original_consuming_source_regions() {
    let units = d10_units(false);
    let wire: Value = serde_json::from_slice(&units.package_bytes).expect("D10 emission JSON");
    let rows = wire["checked_term_data"]["use_locations"]
        .as_array()
        .expect("D10 consuming locations");
    assert!(
        !rows.is_empty(),
        "the authored preconditions consume expressions"
    );
    for row in rows {
        let region = &row["region"];
        assert_eq!(region["source"]["authority"], "test");
        let (_, text) = units
            .sources
            .iter()
            .find(|(identity, _)| region["source"]["identity"] == *identity)
            .expect("the selected region belongs to an original D10 source");
        let start = usize::try_from(region["start"].as_u64().expect("region start")).unwrap();
        let end = usize::try_from(region["end"].as_u64().expect("region end")).unwrap();
        assert!(start < end && text.get(start..end).is_some());
        assert!(
            wire["source_map"].as_array().unwrap().iter().any(|entry| {
                entry["node_id"] == row["application"]
                    && entry["ordinal"] == row["occurrence"]["ordinal"]
                    && entry["role"] == row["occurrence"]["role"]
                    && entry["regions"].as_array().unwrap().contains(region)
            }),
            "the selected region is retained from this application's source-map occurrence"
        );
    }
    if let Some(directory) = std::env::var_os("FSL_IR_FIXTURE_DIRECTORY") {
        let directory = std::path::PathBuf::from(directory).join("inherited-dispatch");
        std::fs::create_dir_all(&directory).expect("fixture directory");
        std::fs::write(directory.join("d10-package.json"), &units.package_bytes)
            .expect("write genuine D10 emission");
        std::fs::write(directory.join("model.json"), &units.model_document)
            .expect("write original D10 model");
        for (index, (_, text)) in units.sources.iter().enumerate() {
            std::fs::write(directory.join(format!("u{}.native", index + 1)), text)
                .expect("write original D10 unit");
        }
    }
}

fn d10_replay(reverse: bool) -> (fsl_replay::StateClauseReplayResult, Vec<u8>) {
    let D10Units {
        sources: units,
        model_document: model,
        occurrence_key,
        clause_node,
        package_bytes,
    } = d10_units(reverse);
    let target =
        QualifiedName::new(vec![fsl_replay_base::test_support::fixture_identifier("I")]).unwrap();
    let snapshot_ref = DocumentRef {
        authority: "test".to_owned(),
        identity: "d10:observation".to_owned(),
    };
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {
            "authority": snapshot_ref.authority,
            "identity": snapshot_ref.identity,
        },
        "observation": "pre",
        "model": {"identity": PACKAGE},
        "populations": [{
            "population": HISTORY,
            "complete": true,
            "objects": [{
                "key": "d1",
                "type": format!("ix://{PACKAGE}/Sub"),
                "fields": {
                    "versionNumber": {"integer": "1"},
                    "parent": {"absent": {}},
                },
            }],
        }],
    })
    .to_string()
    .into_bytes();
    let observation = ClauseSelectionInput::PreCall {
        snapshot: snapshot_ref.clone(),
        self_object: Some(SelectedObject {
            population: fsl_semantics::model::key::PopulationKey::decode(HISTORY.to_owned()),
            key: "d1".to_owned(),
        }),
        parameters: BTreeMap::new(),
    };
    let packet = WitnessPacket {
        obligation_identity: Some(ObligationIdentity::new(
            fsl_replay_base::test_support::fixture_key(
                "d10",
                vec![PathSegment::Text("I".into())],
                0,
            ),
            None,
            0,
        )),
        occurrence_key: Some(occurrence_key),
        clause_node: Some(clause_node),
        replay_target: ReplayTargetMembers::state_clause(target.clone()),
        profile_selections: Some(Vec::new()),
        run_limits: Some(fixture_value_limits()),
        declared_domains: Some(Vec::new()),
        backend: Some("tc-1210".to_owned()),
        trace_position: Some(None),
        source: Some(EnvelopeSource::Input(Vec::new())),
        family_payload: Some(StateClauseCounterexample {
            observation,
            witness: None,
        }),
    };
    let cancel = Cancel::new();
    let fixture = FixtureContext::new().with_cancel(cancel.clone());
    let envelope = WitnessEnvelope::reconstruct(
        packet,
        ReplayLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("D10 replay envelope reconstructs");
    let references = units
        .iter()
        .map(|(identity, _)| ("test".to_owned(), (*identity).to_owned()))
        .collect::<Vec<_>>();
    let mut byte_provision = units
        .iter()
        .map(|(identity, text)| {
            (
                "test".to_owned(),
                (*identity).to_owned(),
                text.as_bytes().to_vec(),
            )
        })
        .collect::<Vec<_>>();
    byte_provision.push(("agent-ix".to_owned(), PACKAGE.to_owned(), model.clone()));
    byte_provision.push((
        snapshot_ref.authority.clone(),
        snapshot_ref.identity.clone(),
        snapshot.clone(),
    ));
    let wire = ReplayRequestWire {
        certificate: None,
        package: with_sources(&package_bytes, references),
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: RequestTargetWire::state_clause(target),
        source: std::sync::Arc::new(ReplaySource::Input(Vec::new())),
        observation: None,
        invocation: None,
        source_invocation: None,
        obligation_identity: envelope.obligation_identity(),
        backend: "tc-1210".to_owned(),
        state_environment: StateEnvironment::default(),
        value_limits: fixture_value_limits(),
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents: vec![model, snapshot],
    };
    let packages = crate::support::replay_model_packages(&wire);
    let replayed = replay_state_clause(
        wire,
        &packages,
        &envelope,
        ReplayLimits::default(),
        &fsl_replay_base::test_support::fixture_bounds(),
        &fsl_replay_base::test_support::fixture_storage(),
        &cancel,
    )
    .expect("D10 state clause replays from either reference order");
    (replayed, package_bytes)
}

fn dependency_reference(identity: &str) -> (String, String) {
    ("test".to_owned(), identity.to_owned())
}

fn multi_source_dependency_request(
    sources: Vec<(String, String)>,
    documents: Vec<Vec<u8>>,
    extra_source: Option<(String, String, Vec<u8>)>,
) -> (ReplayRequestWire, Vec<u8>) {
    let first = SuppliedLibrary {
        identity: "test/library".to_owned(),
        source: SourceIdentity::new("test", "library-u1"),
        path: "library-u1.native".to_owned(),
        bytes: LIBRARY_FIRST.as_bytes().to_vec(),
    };
    let second = SuppliedLibrary {
        identity: "test/library".to_owned(),
        source: SourceIdentity::new("test", "library-u2"),
        path: "library-u2.native".to_owned(),
        bytes: LIBRARY_SECOND.as_bytes().to_vec(),
    };
    let units = vec![first.clone(), second.clone()];
    let dependencies = DependencyInput::new([first.clone()])
        .expect("one library identity admits")
        .with_library_units("test/library", units)
        .expect("both units belong to one library");
    let fixture = FixtureContext::new();
    let selection = call_site(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new(AUTHORITY, FIRST_ID),
        fsl_replay::CallSiteUnit::new("fixture".to_owned(), FIRST_ID, LIBRARY_CALLER.as_bytes()),
        fsl_replay::CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &dependencies,
            clocks: &fsl_replay::RequestClocks::default(),
        },
        &selected(),
        &fixture.exec(),
    )
    .expect("the call site resolves through the multi-unit dependency");
    let package = selection.package;
    let dependency = DependencyEntryWire {
        identity: "test/library".to_owned(),
        sources,
        refinement_internals: None,
    };
    let target = RequestTargetWire::function(selected(), selection.site.declaration.clone());
    let mut byte_provision = vec![
        (
            AUTHORITY.to_owned(),
            FIRST_ID.to_owned(),
            LIBRARY_CALLER.as_bytes().to_vec(),
        ),
        (
            "test".to_owned(),
            "library-u1".to_owned(),
            LIBRARY_FIRST.as_bytes().to_vec(),
        ),
        (
            "test".to_owned(),
            "library-u2".to_owned(),
            LIBRARY_SECOND.as_bytes().to_vec(),
        ),
    ];
    if let Some(source) = extra_source {
        byte_provision.push(source);
    }
    let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "replay-multi-source-dependency".to_owned(),
    };
    let mut documents = documents;
    documents.extend(
        crate::support::replay_source_documents::function_source_documents(
            &invocation,
            &observation,
        ),
    );
    let wire = ReplayRequestWire {
        certificate: None,
        package: fsl_replay::ReplayPackage::read(&package, ReplayLimits::default().input_bytes)
            .unwrap(),
        profile_selections: Vec::new(),
        dependencies: vec![dependency],
        replay_target: target,
        source: std::sync::Arc::new(ReplaySource::Input(Vec::new())),
        observation: Some(observation),
        invocation: Some(invocation.clone()),
        source_invocation: Some(invocation),
        obligation_identity: selection.site.obligation_identity().clone(),
        backend: "tc-1210".to_owned(),
        state_environment: StateEnvironment::default(),
        value_limits: fixture_value_limits(),
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents,
    };
    (wire, package)
}

fn multi_source_dependency_replay(reverse: bool) -> (fsl_replay::ReplayResult, Vec<u8>) {
    let sources = if reverse {
        vec![
            dependency_reference("library-u2"),
            dependency_reference("library-u1"),
        ]
    } else {
        vec![
            dependency_reference("library-u1"),
            dependency_reference("library-u2"),
        ]
    };
    let (wire, package) = multi_source_dependency_request(sources, Vec::new(), None);
    let replayed = crate::support::replay_with_model_input(wire, ReplayLimits::default())
        .expect("multi-unit dependency recompiles and replays");
    (replayed, package)
}

#[trace("TC-1210", "FR-480-AC-7")]
#[test]
fn replay_accepts_canonical_and_reversed_dependency_unit_sources() {
    let (canonical, canonical_package) = multi_source_dependency_replay(false);
    let (reversed, reversed_package) = multi_source_dependency_replay(true);
    assert_eq!(canonical_package, reversed_package);
    let (fsl_replay::ReplayResult::Input(result), fsl_replay::ReplayResult::Input(reversed_result)) =
        (canonical, reversed)
    else {
        panic!("input replay results expected");
    };
    assert_eq!(result.category(), reversed_result.category());
    assert_eq!(
        result.value(),
        Some(fsl_replay::EvaluatedValue::Boolean(true))
    );
    assert_eq!(
        reversed_result.value(),
        Some(fsl_replay::EvaluatedValue::Boolean(true))
    );
    let expected_disagreement = |disagreement: Option<&DisagreementCause>| {
        assert!(matches!(
            disagreement,
            Some(DisagreementCause::Verdicts { proved, replayed })
                if *proved == ReplayResultVerdict::from_category(Category::Violation)
                    && *replayed == ReplayResultVerdict::from_category(Category::Success)
        ));
    };
    expected_disagreement(result.disagreement());
    expected_disagreement(reversed_result.disagreement());
}

fn assert_dependency_source_list_refusal(mut wire: ReplayRequestWire) {
    wire.byte_provision[0].2 = b"not valid FSL".to_vec();
    let refusal = crate::support::replay_with_model_input(wire, ReplayLimits::default())
        .expect_err("invalid dependency source lists refuse before source parsing");
    assert!(matches!(
        &refusal,
        ReplayRefusal::DependencySources { index: 0, .. }
    ));
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
    assert_eq!(refusal.cause(), Some("invalid-value"));
    assert_eq!(
        refusal.pointer().as_deref(),
        Some("/dependencies/0/sources")
    );
}

#[trace("TC-1210", "FR-480-AC-7")]
#[test]
fn empty_dependency_source_list_refuses_at_its_sources_pointer() {
    let (wire, _) = multi_source_dependency_request(Vec::new(), Vec::new(), None);
    assert_dependency_source_list_refusal(wire);
}

#[trace("TC-1210", "FR-480-AC-7")]
#[test]
fn duplicate_dependency_source_owner_refuses_at_its_sources_pointer() {
    let repeated = dependency_reference("library-u1");
    let (wire, _) =
        multi_source_dependency_request(vec![repeated.clone(), repeated], Vec::new(), None);
    assert_dependency_source_list_refusal(wire);
}

#[trace("TC-1210", "FR-480-AC-7")]
#[test]
fn definition_document_dependency_source_refuses_at_its_sources_pointer() {
    let document = crate::support::config_version_spine::spine::DOMAIN_PACKAGE;
    let identity = "example/config-version";
    let (wire, _) = multi_source_dependency_request(
        vec![reference(identity)],
        vec![document.as_bytes().to_vec()],
        Some((
            AUTHORITY.to_owned(),
            identity.to_owned(),
            b"not valid FSL".to_vec(),
        )),
    );
    assert_dependency_source_list_refusal(wire);
}

#[trace("TC-1210", "FR-480-AC-7")]
#[test]
fn replay_accepts_canonical_and_reversed_unit_sources() {
    let (canonical, canonical_package_id) = d10_replay(false);
    let (reversed, reversed_package_id) = d10_replay(true);
    assert_eq!(canonical_package_id, reversed_package_id);
    assert_eq!(canonical.package_name(), reversed.package_name());
    assert_eq!(canonical.clause_node(), reversed.clause_node());
    assert_eq!(canonical.occurrence_key(), reversed.occurrence_key());
    assert_eq!(canonical.result().category(), reversed.result().category());
    let (ReplayResult::Input(canonical_input), ReplayResult::Input(reversed_input)) =
        (canonical.result(), reversed.result())
    else {
        panic!("Input state-clause replay results expected")
    };
    // FR-480's D10 call is undefined at the lookup, so neither source
    // order completes a Boolean value for the selected state clause.
    for input in [canonical_input, reversed_input] {
        assert_eq!(input.category(), Category::Inconclusive);
        assert_eq!(input.value(), None);
        assert_eq!(
            input.settlement(),
            fsl_replay::InputSettlement::Inconclusive
        );
        assert!(matches!(
            input.disagreement(),
            Some(DisagreementCause::NoValue { proved, replayed })
                if *proved == ReplayResultVerdict::from_category(Category::Violation)
                    && *replayed == ReplayResultVerdict::from_category(Category::Inconclusive)
        ));
    }
}

#[trace("TC-1210", "FR-480-AC-7")]
#[test]
fn duplicate_unit_source_refuses_before_recompile() {
    let mut wire = request(vec![FIRST_ID, FIRST_ID], Vec::new());
    wire.byte_provision[0].2 = b"not valid FSL".to_vec();
    let refusal = crate::support::replay_with_model_input(wire, ReplayLimits::default())
        .expect_err("a repeated unit owner is refused");
    assert!(matches!(refusal, ReplayRefusal::PackageSources(_)));
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
    assert_eq!(refusal.cause(), Some("invalid-value"));
    assert_eq!(refusal.pointer().as_deref(), Some("/package/lock/sources"));
}

#[trace("TC-1210", "FR-480-AC-7")]
#[test]
fn definition_document_source_refuses_before_recompile() {
    let document = crate::support::config_version_spine::spine::DOMAIN_PACKAGE;
    let mut wire = request(
        vec!["example/config-version"],
        vec![document.as_bytes().to_vec()],
    );
    wire.byte_provision.push((
        AUTHORITY.to_owned(),
        "example/config-version".to_owned(),
        b"not valid FSL".to_vec(),
    ));
    let refusal = crate::support::replay_with_model_input(wire, ReplayLimits::default())
        .expect_err("a definition document cannot be a source unit");
    assert!(matches!(refusal, ReplayRefusal::PackageSources(_)));
    assert_eq!(refusal.code(), fsl_foundation::Code::InvalidPackage);
    assert_eq!(refusal.cause(), Some("invalid-value"));
    assert_eq!(refusal.pointer().as_deref(), Some("/package/lock/sources"));
}

fn supplied(identity: &str, source: &str, text: &str) -> SuppliedLibrary {
    SuppliedLibrary {
        identity: identity.to_owned(),
        source: SourceIdentity::new("test", source),
        path: format!("{source}.native"),
        bytes: text.as_bytes().to_vec(),
    }
}

/// FR-098: a unit shared by two libraries other than the first one refuses
/// whichever library was searched first (A=[a1], B=[b1,s], C=[c1,s]).
#[trace("FR-098-AC-7")]
#[test]
fn shared_unit_owner_is_found_in_any_other_library() {
    let a1 = supplied("test/a", "a1", LIBRARY_FIRST);
    let b1 = supplied("test/b", "b1", LIBRARY_FIRST);
    let c1 = supplied("test/c", "c1", LIBRARY_FIRST);
    let dependencies = DependencyInput::new([a1, b1.clone(), c1.clone()])
        .expect("three library identities admit")
        .with_library_units("test/b", vec![b1, supplied("test/b", "s", LIBRARY_SECOND)])
        .expect("B holds s alone");
    let refused = dependencies
        .with_library_units("test/c", vec![c1, supplied("test/c", "s", LIBRARY_SECOND)])
        .expect_err("s is already B's");
    assert!(
        matches!(
            refused,
            fsl_replay::spine::DependencyInputRefusal::SharedOwner { .. }
        ),
        "{refused:?}"
    );
}

/// FR-098: the request's temporal selections reach a library source's
/// emission; a selection naming no declaration there is surplus and refuses.
#[trace("FR-098-AC-7")]
#[test]
fn temporal_selection_on_a_library_source_reaches_its_emission() {
    let sources = vec![
        dependency_reference("library-u1"),
        dependency_reference("library-u2"),
    ];
    let (wire, _) = multi_source_dependency_request(sources, Vec::new(), None);
    let fixture = FixtureContext::new().with_limits(wire.value_limits);
    let library = spine::parse(
        &ParseRequest {
            source: &SourceIdentity::new("test", "library-u1"),
            path: "library-u1.native",
            bytes: LIBRARY_FIRST.as_bytes(),
        },
        SourceLimits::default(),
        fixture.bounds().cancel(),
    )
    .expect("the library unit parses")
    .into_value();
    let selection = fsl_package::temporal_clock_selection(
        library.source().reference().clone(),
        fsl_foundation::source::Span { start: 0, end: 1 },
        fsl_package::ClockConfiguration::EventPosition {
            sequence_authority: "none".into(),
        },
    );
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let refused = fsl_replay::replay(fsl_replay::ReplayJob {
        route: fsl_replay::ReplayRoute::Source {
            temporal_selections: &[selection],
        },
        ..fsl_replay::ReplayJob::new(
            fsl_replay::decode_replay_request(wire, ReplayLimits::default()),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            ReplayLimits::default(),
            &mut ctx,
            &mut output_owner,
            fixture.storage(),
        )
    })
    .expect_err("a selection naming no temporal declaration is surplus");
    assert!(
        matches!(refused, ReplayRefusal::Recompile { .. }),
        "{refused:?}"
    );
}
