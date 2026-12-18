// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete independently authored binding and refusal comparison controls.

use super::*;
use std::collections::BTreeMap;
use filament_checked::model::capability::Capability;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::{AbstractionKey, ValueView};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::qualification::{
    self, CapabilityOutcome, ConsumerType, Expected, Input, InputFile, Operation, Subject, Vector,
    VectorApplicability, VectorOutcome,
};

#[path = "../../../../../examples/config-version/spine_unit.rs"]
mod config_version;
#[path = "../../../../../fsl-semantics/tests/support/abstraction.rs"]
mod frame_model;

struct Fixture {
    directory: tempfile::TempDir,
    vector: Vector,
}

fn checked(source: &str, model: Option<&[u8]>) -> spine::CheckedUnit {
    let packages = fsl_model_intake::package_input(model).unwrap();
    let identity = fsl_foundation::SourceIdentity::new("agent-ix", "unit.native");
    let limits = CallerLimits::default();
    let cancel = Cancel::new();
    let parsed = spine::parse(
        &spine::ParseRequest {
            source: &identity,
            path: "unit.native",
            bytes: source.as_bytes(),
        },
        limits.spine.source,
        &cancel,
    )
    .unwrap()
    .into_value();
    let models = spine::select(&parsed, &packages, limits.spine.model, &cancel)
        .unwrap()
        .into_value();
    spine::check(
        &parsed,
        spine::UnitCheckOptions::new(
            "qualification".to_owned(),
            &models,
            &spine::DependencyInput::default(),
            limits.spine,
            &cancel,
        ),
    )
    .unwrap()
    .into_value()
}

fn clause(package: &fsl_package::CheckedPackage, name: &str) -> OccurrenceKey {
    let clause = package.checked().state_clause(name).unwrap();
    OccurrenceKey::new(clause.identity().clone(), clause.claim().clone())
}

fn validity(package: &fsl_package::CheckedPackage, owner: &str) -> OccurrenceKey {
    let mut items = package
        .checker_record()
        .requirements()
        .iter()
        .filter(|(_, row)| {
            row.owner() == Some(owner) && row.requirements().kind() == Capability::ValueValidity
        })
        .map(|(key, _)| key.clone());
    let (Some(item), None) = (items.next(), items.next()) else {
        panic!("one selected validity item");
    };
    item
}

fn occurrence(item: &OccurrenceKey) -> Value {
    serde_json::to_value(OccurrenceWire::of(item)).unwrap()
}

fn expected_view(view: &ValueView) -> Value {
    let members: BTreeMap<_, _> = view
        .members
        .iter()
        .map(|(name, member)| {
            (
                name,
                json!({
                    "rust_name": member.rust_name.as_str(),
                    "view": expected_view(&member.view),
                }),
            )
        })
        .collect();
    json!({
        "value_type": fsl_foundation::identity_text::node_text(&view.type_node).unwrap(),
        "members": members,
    })
}

fn schemas() -> (tempfile::TempDir, super::super::Schemas) {
    let root = crate::test_support::tempdir();
    let directory = root.path().join("proposals/checked-package-v2");
    std::fs::create_dir_all(&directory).unwrap();
    std::fs::write(
        directory.join("schema.json"),
        filament_specification::published_file("proposals/checked-package-v2/schema.json").unwrap(),
    )
    .unwrap();
    let corpus = serde_json::from_slice(
        filament_specification::published_file("proposals/conformance-corpus-v1/schema.json")
            .unwrap(),
    )
    .unwrap();
    let schemas = super::super::Schemas::new(root.path(), &corpus).unwrap();
    (root, schemas)
}

impl Fixture {
    fn new(
        source: String,
        model: Option<Vec<u8>>,
        select: impl FnOnce(&fsl_package::CheckedPackage) -> Vec<OccurrenceKey>,
        expected: impl FnOnce(&fsl_package::CheckedPackage, &[OccurrenceKey]) -> Value,
    ) -> Self {
        let checked = checked(&source, model.as_deref());
        let items = select(checked.package());
        let expected = expected(checked.package(), &items);
        let directory = crate::test_support::tempdir();
        let mut files = vec![
            InputFile {
                kind: InputKind::Source,
                path: "unit.native".into(),
            },
            InputFile {
                kind: InputKind::Input,
                path: "items.json".into(),
            },
        ];
        std::fs::write(directory.path().join("unit.native"), source).unwrap();
        std::fs::write(
            directory.path().join("items.json"),
            serde_json::to_vec(&items.iter().map(OccurrenceWire::of).collect::<Vec<_>>()).unwrap(),
        )
        .unwrap();
        if let Some(model) = model {
            files.push(InputFile {
                kind: InputKind::Model,
                path: "model.json".into(),
            });
            std::fs::write(directory.path().join("model.json"), model).unwrap();
        }
        Self {
            directory,
            vector: Vector {
                id: "binding-export".into(),
                capability_id: "V1-BACK-022".into(),
                class: "positive".into(),
                mutation_of: None,
                subject: Subject {
                    consumer_type: ConsumerType::Tool,
                    operation: Operation::Other("export-bindings".into()),
                },
                applicability: VectorApplicability {
                    consumer_types: vec![ConsumerType::Tool],
                },
                input: Input { files },
                expected: Expected::Value {
                    value: Deep::new(expected),
                },
            },
        }
    }

    fn run(&self) -> (VectorOutcome, CapabilityOutcome) {
        let (outcome, capability, _) = self.run_with_actual();
        (outcome, capability)
    }

    fn run_with_actual(&self) -> (VectorOutcome, CapabilityOutcome, Value) {
        assert!(qualification::is_fsl_subject(&self.vector.subject));
        assert!(self
            .vector
            .applicability
            .consumer_types
            .contains(&self.vector.subject.consumer_type));
        let (_root, schemas) = schemas();
        let (report, _) = qualification::execute_vector_with_analysis(
            &self.vector,
            self.directory.path(),
            &CallerLimits::default(),
            &[],
            &schemas,
            None,
            &fsl_replay::Cancel::new(),
        );
        let capability = qualification::settle(&[(self.vector.id.clone(), report.outcome)]);
        let actual = serde_json::to_value(&report.actual).unwrap();
        (report.outcome, capability, actual)
    }

    fn expected_mut(&mut self) -> &mut Value {
        let Expected::Value { value } = &mut self.vector.expected else {
            panic!("a complete value oracle");
        };
        value
    }
}

fn config_fixture(full: bool) -> Fixture {
    let population = if full {
        r#"population Config::config_history to "store::history";"#
    } else {
        ""
    };
    let source = format!(
        r#"{}
        function bump using v(c: Config::ConfigVersion): Integer pure {{ deref(c).versionNumber + 1 }}
        abstraction A using v {{
            type Config::ConfigVersion to "store::Version" {{ versionNumber to "number" means Int[0, 1000]; }};
            {population}
        }}"#,
        config_version::unit_text()
    );
    Fixture::new(
        source,
        Some(config_version::DOMAIN_PACKAGE.as_bytes().to_vec()),
        |package| vec![validity(package, "bump"), clause(package, "ParentOrder")],
        |package, items| {
            let views = package
                .abstraction()
                .expect("the abstraction is checked")
                .value_views(&AbstractionKey::Object(
                    filament_checked::key::DeclarationKey {
                        package: "example/config-version".to_owned(),
                        node: "ix://example/config-version/ConfigVersion".to_owned(),
                    },
                ))
                .expect("the complete object view is retained");
            let object = json!({"kind":"object", "key":{"package":"example/config-version","node":"ix://example/config-version/ConfigVersion"},
                "rust_type":"store::Version", "fields":{"versionNumber":"number"},
                "value_views":{"versionNumber":expected_view(&views.fields[&filament_exact::Identifier::new("versionNumber").unwrap()])}});
            let parent = if full {
                json!({"status":"bound", "item":occurrence(&items[1]), "bindings":[object.clone(), {
                    "kind":"population", "key":{"package":"example/config-version","node":"ix://example/config-version/config_history"},
                    "collection":"store::history"}]})
            } else {
                json!({"status":"refused", "item":occurrence(&items[1]), "code":"missing_declaration", "cause":"missing-name", "kind":"unbound", "elements":[{
                    "key":{"kind":"population", "declaration":{"package":"example/config-version","node":"ix://example/config-version/config_history"}}, "model":"example/config-version"}]})
            };
            json!({"items":[{"status":"bound", "item":occurrence(&items[0]), "bindings":[object]},parent]})
        },
    )
}

fn updated_fixture(full: bool) -> Fixture {
    let extra = if full {
        r#"population M::configs to "store::history";
        operation M::ConfigVersion::attemptUpdate to "store::Version::update" receiver "store" (n to "count" means Integer, m to "limit" means Integer) result means M::Metadata { member to "rust_member"; other to "other"; };;"#
    } else {
        ""
    };
    let source = format!(
        r#"language "ix:native" edition "1-draft";
        profile v = "filament.model.complete/v1"; model M = {:?};
        post Updated using v on M::ConfigVersion::attemptUpdate {{ true }}
        abstraction A using v {{ type M::ConfigVersion to "store::Version" {{ version to "number" means Integer; }}; {extra} }}"#,
        frame_model::PACKAGE
    );
    let mut model = frame_model::document();
    if full {
        model["types"].as_array_mut().unwrap().push(frame_model::base::declaration(
            "Metadata",
            "money",
            json!({
                "supertypes": [],
                "fields": [
                    frame_model::base::field("Metadata", "member", "ix://filament/native/Integer"),
                    frame_model::base::field("Metadata", "other", "ix://filament/native/Integer"),
                ],
                "operations": [],
            }),
        ));
        model["constructs"]
            .as_array_mut()
            .unwrap()
            .push(frame_model::base::construct(
                "money",
                fsl_semantics::model::intake::meaning::RECORD_VALUE_TYPE,
            ));
        let operation = model["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == frame_model::id("ConfigVersion"))
            .and_then(|ty| ty["operations"].as_array_mut())
            .and_then(|operations| {
                operations
                    .iter_mut()
                    .find(|operation| operation["name"] == "attemptUpdate")
            })
            .expect("attemptUpdate is in the selected model");
        operation["returns"] = json!({
            "typeRef": frame_model::id("Metadata"),
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        });
    }
    Fixture::new(
        source,
        Some(serde_json::to_vec(&model).unwrap()),
        |package| vec![clause(package, "Updated")],
        |package, items| {
            let population =
                json!({"package":frame_model::PACKAGE,"node":frame_model::id("configs")});
            let declaring =
                json!({"package":frame_model::PACKAGE,"node":frame_model::id("ConfigVersion")});
            let row = if full {
                let graph = package.checker_record();
                let name = |text| filament_exact::Identifier::new(text).unwrap();
                let selection = graph
                    .resolve_operation(&name("M"), &name("ConfigVersion"), &name("attemptUpdate"))
                    .unwrap();
                let (_, frame) = graph.operation_frame(&selection).unwrap();
                let frame_key = AbstractionKey::Frame(
                    filament_checked::model::operation::OperationKey {
                        declaring: filament_checked::key::DeclarationKey {
                            package: frame_model::PACKAGE.to_owned(),
                            node: frame_model::id("ConfigVersion").to_owned(),
                        },
                        operation: name("attemptUpdate"),
                    },
                );
                let views = package
                    .abstraction()
                    .expect("the abstraction is checked")
                    .value_views(&frame_key)
                    .expect("the complete frame views are retained");
                let object_key = AbstractionKey::Object(filament_checked::key::DeclarationKey {
                    package: frame_model::PACKAGE.to_owned(),
                    node: frame_model::id("ConfigVersion").to_owned(),
                });
                let object_views = package
                    .abstraction()
                    .expect("the abstraction is checked")
                    .value_views(&object_key)
                    .expect("the complete object views are retained");
                json!({"status":"bound", "item":occurrence(&items[0]), "bindings":[
                    {"kind":"object","key":declaring,"rust_type":"store::Version","fields":{"version":"number"},
                     "value_views":{"version":expected_view(&object_views.fields[&filament_exact::Identifier::new("version").unwrap()])}},
                    {"kind":"population","key":population,"collection":"store::history"},
                    {"kind":"frame","declaring":declaring,"operation":"attemptUpdate","function":"store::Version::update","receiver":"store",
                     "parameters":{"n":"count","m":"limit"},
                     "parameter_views":{"n":expected_view(&views.parameters[&filament_exact::Identifier::new("n").unwrap()]),"m":expected_view(&views.parameters[&filament_exact::Identifier::new("m").unwrap()])},
                     "result_view":expected_view(views.result.as_ref().expect("the nested result view is retained")),"frame_nodes":{
                        "frame":fsl_foundation::identity_text::node_text(&frame.frame()).unwrap(),
                        "anchor":fsl_foundation::identity_text::node_text(&frame.anchor()).unwrap()}}]})
            } else {
                json!({"status":"refused", "item":occurrence(&items[0]), "code":"missing_declaration", "cause":"missing-name", "kind":"unbound", "elements":[
                    {"key":{"kind":"population","declaration":population},"model":frame_model::PACKAGE},
                    {"key":{"kind":"frame","declaring":declaring,"operation":"attemptUpdate"},"model":frame_model::PACKAGE}]})
            };
            json!({"items":[row]})
        },
    )
}

#[test]
#[trace("FR-350-AC-81", "FR-307-AC-1", "FR-307-AC-2", "FR-307-AC-5")]
fn complete_export_oracles_pass_the_shared_subject_and_settlement_path() {
    assert_eq!(
        qualification::subject_scope("tool", "export-bindings"),
        qualification::SubjectScope::Handled
    );
    assert_eq!(
        qualification::subject_scope("language", "export"),
        qualification::SubjectScope::Handled
    );
    assert_eq!(
        qualification::subject_scope("tool", "generate"),
        qualification::SubjectScope::OutOfScope
    );
    for (name, fixture) in [
        ("config full", config_fixture(true)),
        ("config partial", config_fixture(false)),
        ("updated full", updated_fixture(true)),
        ("updated partial", updated_fixture(false)),
    ] {
        let (outcome, capability, actual) = fixture.run_with_actual();
        assert_eq!(
            (outcome, capability),
            (VectorOutcome::Passed, CapabilityOutcome::Passed),
            "{name}: actual={actual:#?}"
        );
    }
}

#[test]
#[trace("FR-350-AC-81", "FR-307-AC-5")]
fn changing_complete_binding_and_refusal_oracles_fails_both_settlements() {
    for pointer in [
        "/items/0/bindings/0/rust_type",
        "/items/0/bindings/0/fields/versionNumber",
        "/items/1/bindings/1/key/node",
        "/items/0/item/role",
    ] {
        let mut fixture = config_fixture(true);
        *fixture.expected_mut().pointer_mut(pointer).unwrap() = json!("different");
        assert_eq!(
            fixture.run(),
            (VectorOutcome::Failed, CapabilityOutcome::Failed),
            "{pointer}"
        );
    }
    for pointer in [
        "/items/0/bindings/2/function",
        "/items/0/bindings/2/receiver",
        "/items/0/bindings/2/parameters/n",
        "/items/0/bindings/2/declaring/node",
        "/items/0/bindings/2/operation",
    ] {
        let mut fixture = updated_fixture(true);
        *fixture.expected_mut().pointer_mut(pointer).unwrap() = json!("different");
        assert_eq!(
            fixture.run(),
            (VectorOutcome::Failed, CapabilityOutcome::Failed),
            "{pointer}"
        );
    }
    for pointer in [
        "/items/0/bindings/2/result_view/members/member/rust_name",
        "/items/0/bindings/2/result_view/members/member/view/value_type",
    ] {
        let mut fixture = updated_fixture(true);
        *fixture.expected_mut().pointer_mut(pointer).unwrap() = json!("different");
        assert_eq!(
            fixture.run(),
            (VectorOutcome::Failed, CapabilityOutcome::Failed),
            "{pointer}"
        );
    }
    for removal in [Some(0), Some(1), None] {
        let mut fixture = updated_fixture(false);
        let elements = fixture
            .expected_mut()
            .pointer_mut("/items/0/elements")
            .unwrap()
            .as_array_mut()
            .unwrap();
        if let Some(index) = removal {
            elements.remove(index);
        } else {
            elements.reverse();
        }
        assert_eq!(
            fixture.run(),
            (VectorOutcome::Failed, CapabilityOutcome::Failed)
        );
    }
    let mut fixture = updated_fixture(false);
    fixture.expected_mut()["items"][0]["elements"][1]["model"] = json!("different-owner");
    assert_eq!(
        fixture.run(),
        (VectorOutcome::Failed, CapabilityOutcome::Failed)
    );
}

#[test]
#[trace("FR-350-AC-81", "FR-307-AC-3", "FR-307-AC-6")]
fn repeated_unknown_and_element_free_selectors_keep_ordered_rows() {
    let source = "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\"; function add using v(x: Integer): Integer pure { x + 1 }";
    let fixture = Fixture::new(
        source.into(),
        None,
        |package| {
            let item = validity(package, "add");
            let unknown = OccurrenceKey::declaration(
                filament_exact::NodeKey::new(
                    "foreign",
                    vec![filament_exact::PathSegment::Text("unknown".into())],
                    0,
                )
                .unwrap(),
            );
            vec![item.clone(), unknown, item]
        },
        |_, items| {
            json!({"items":[
        {"status":"bound","item":occurrence(&items[0]),"bindings":[]},
        {"status":"refused","item":occurrence(&items[1]),"code":"missing_declaration","cause":"missing-name","kind":"unknown-item","elements":[]},
        {"status":"bound","item":occurrence(&items[2]),"bindings":[]}]})
        },
    );
    assert_eq!(
        fixture.run(),
        (VectorOutcome::Passed, CapabilityOutcome::Passed)
    );
}

#[test]
#[trace("FR-350-AC-81")]
fn malformed_ambiguous_and_unsafe_export_inputs_fail_closed() {
    let fixture = config_fixture(true);
    let original: Value = serde_json::from_slice(
        &std::fs::read(fixture.directory.path().join("items.json")).unwrap(),
    )
    .unwrap();
    let mut tuple = original.clone();
    let row = &original[0];
    assert!(
        row["ordinal"].is_number(),
        "original canonical numeric ordinal"
    );
    tuple[0] = json!([row["node_id"], row["role"], row["ordinal"]]);
    let mut extra = original.clone();
    extra[0]["extra"] = json!(true);
    let mut bad_node = original.clone();
    bad_node[0]["node_id"] = json!("bad");
    let encoded = serde_json::to_string(&original).unwrap();
    let node_member = format!("\"node_id\":{}", row["node_id"]);
    let duplicate = encoded.replacen(&node_member, &format!("{node_member},{node_member}"), 1);
    assert_ne!(
        encoded, duplicate,
        "duplicate mutation changes one valid row"
    );
    for selectors in [
        b"{}".to_vec(),
        serde_json::to_vec(&bad_node).unwrap(),
        serde_json::to_vec(&tuple).unwrap(),
        duplicate.into_bytes(),
        serde_json::to_vec(&extra).unwrap(),
    ] {
        std::fs::write(fixture.directory.path().join("items.json"), selectors).unwrap();
        let inputs = Inputs::read(&fixture.vector, fixture.directory.path()).unwrap();
        let failure = execute(
            &inputs,
            &CallerLimits::default(),
            &fsl_replay::Cancel::new(),
        )
        .unwrap_err();
        assert_eq!(failure.cause, Some("corpus-decode"));
        assert_eq!(
            fixture.run(),
            (VectorOutcome::ToolFailure, CapabilityOutcome::ToolFailure)
        );
    }
    for kind in [InputKind::Source, InputKind::Input] {
        let mut fixture = config_fixture(true);
        let original = match kind {
            InputKind::Source => "unit.native",
            _ => "items.json",
        };
        std::fs::copy(
            fixture.directory.path().join(original),
            fixture.directory.path().join("second.input"),
        )
        .unwrap();
        fixture.vector.input.files.push(InputFile {
            kind,
            path: "second.input".into(),
        });
        assert_eq!(
            fixture.run(),
            (VectorOutcome::ToolFailure, CapabilityOutcome::ToolFailure)
        );
    }
    {
        let mut fixture = config_fixture(true);
        fixture.vector.input.files.push(InputFile {
            kind: InputKind::Source,
            path: "unit.native".into(),
        });
        assert_eq!(
            fixture.run(),
            (VectorOutcome::ToolFailure, CapabilityOutcome::ToolFailure)
        );
    }
    let fixture = config_fixture(true);
    let file = InputFile {
        kind: InputKind::Source,
        path: "../escape.native".into(),
    };
    let inputs = Inputs {
        files: vec![(&file, Vec::new())],
        unreadable_bytes: Vec::new(),
    };
    let failure = execute(
        &inputs,
        &CallerLimits::default(),
        &fsl_replay::Cancel::new(),
    )
    .unwrap_err();
    assert_eq!(failure.cause, Some("corpus-decode"));
    let mut fixture = fixture;
    fixture.vector.input.files[0].path = "unlisted.native".into();
    assert_eq!(
        fixture.run(),
        (VectorOutcome::ToolFailure, CapabilityOutcome::ToolFailure)
    );
}

#[test]
#[trace("FR-350-AC-81")]
fn invariant_operation_refusals_preserve_the_operation_link_reason() {
    use fsl_package::ExportRefusal;

    let item = OccurrenceKey::declaration(
        filament_exact::NodeKey::new(
            "example",
            vec![filament_exact::PathSegment::Text("invariant".into())],
            0,
        )
        .unwrap(),
    );
    for (refusal, expected_kind, expected_operation) in [
        (
            ExportRefusal::ForeignOperation {
                item: item.clone(),
                operation: "Foreign::Context::mutate".to_owned(),
            },
            "foreign-operation",
            "Foreign::Context::mutate",
        ),
        (
            ExportRefusal::MissingOperationFrame {
                item: item.clone(),
                operation: "Context::mutate".to_owned(),
            },
            "missing-operation-frame",
            "Context::mutate",
        ),
    ] {
        let result = Err(refusal);
        let row = super::project(&result, &item).unwrap();
        let row = serde_json::to_value(row).unwrap();
        assert_eq!(row["status"], "refused");
        assert_eq!(row["item"], occurrence(&item));
        assert_eq!(row["code"], "missing_declaration");
        assert_eq!(row["cause"], "operation-link");
        assert_eq!(row["kind"], expected_kind);
        assert!(row["elements"].as_array().unwrap().is_empty());
        assert_eq!(row["operation"], expected_operation);
    }
}

#[test]
#[trace("FR-350-AC-81")]
fn invariant_operation_census_refusal_preserves_its_typed_cause() {
    use filament_contract_model::{CheckedNodeId, CheckedNodePathSegment};
    use fsl_package::ExportRefusal;

    let item = OccurrenceKey::declaration(
        filament_exact::NodeKey::new(
            "example",
            vec![filament_exact::PathSegment::Text("invariant".into())],
            0,
        )
        .unwrap(),
    );
    let refusal =
        ExportRefusal::OperationCensus(filament_contract_model::CheckedOperationReadError {
            code: filament_contract_model::CheckedOperationReadErrorCode::WorkLimit,
            context: CheckedNodeId {
                package: "example".into(),
                path: vec![CheckedNodePathSegment::Name("Context".into())],
                ordinal: 0,
            },
            work: 2,
            limit: 1,
        });
    let result: Result<fsl_package::BoundItem, ExportRefusal> = Err(refusal);

    let row = super::project(&result, &item).unwrap();
    let row = serde_json::to_value(row).unwrap();
    assert_eq!(row["status"], "refused");
    assert_eq!(row["item"], occurrence(&item));
    assert_eq!(row["code"], "stage_limit_exceeded");
    assert_eq!(row["cause"], "work-limit");
    assert_eq!(row["kind"], "operation-census");
    assert!(row["elements"].as_array().unwrap().is_empty());
    assert!(row.get("operation").is_none());
}

#[test]
#[trace("FR-350-AC-81")]
fn effective_source_and_emission_limits_keep_the_original_stage_refusals() {
    let fixture = config_fixture(true);
    let inputs = Inputs::read(&fixture.vector, fixture.directory.path()).unwrap();
    let mut limits = CallerLimits::default();
    limits.spine.source.source_bytes = 1;
    let result = execute(&inputs, &limits, &fsl_replay::Cancel::new())
        .expect("original source-stage refusal");
    assert_eq!(result.actual["code"], "stage_limit_exceeded");
    assert_eq!(result.actual["cause"], "input-bytes-exceeded");
    assert!(result.actual.get("items").is_none());

    let mut limits = CallerLimits::default();
    limits.spine.package.output_bytes = 1;
    let result = execute(&inputs, &limits, &fsl_replay::Cancel::new())
        .expect("original emission-stage refusal");
    assert_eq!(result.actual["code"], "stage_limit_exceeded");
    assert!(result.actual.to_string().contains("emit.output_bytes"));
    assert!(result.actual.get("items").is_none());
}
