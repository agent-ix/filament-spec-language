// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-710-AC-6 to AC-9 (TC-2998): a model unit reaches every command that
//! takes a model, through a request's `models` member, `check`'s model
//! selections and a compile request that writes the compiled document.

use fsl_command::command::{self, CheckInputs};
use fsl_forms::cst::{self, CompleteCause, CompleteCode};
use fsl_foundation::SourceIdentity;
use fsl_model_intake::{compile_model_unit, CompileFailure};
use fsl_replay_base::test_support::FixtureContext;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

fn package_records(
    identity: &str,
    document: &fsl_semantics::model::intake::ModelPackageDocument,
) -> Vec<fsl_semantics::model::domain_package::DomainPackageRecord> {
    let fixture = FixtureContext::new();
    fsl_semantics::model::intake::read_records(identity, document, fixture.bounds(), fixture.storage())
        .expect("the fixture model read fits the execution context")
        .expect("the admitted model document supplies its records")
}

/// FR-710-AC-1's model unit.
const SHOP: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/shop\";
object Order identity (id) {
  id: Int[0, 999];
  total: Int[0, 100];
  operation pay(): Boolean modifies self.total;
}
population orders: Order;
";

/// FR-710-AC-4's model unit with an unresolved relationship target.
const GHOST: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/shop\";
object Order { relationship next: Ghost [0, 1]; }
";

fn package_document_bytes(
    packages: &fsl_model_intake::ModelPackageInput,
    identity: &str,
) -> Vec<u8> {
    serde_json::to_vec(
        packages
            .get(identity)
            .expect("the package input contains the selected identity")
            .tree(),
    )
    .expect("the neutral package value serializes")
}

#[test]
#[trace("FR-081-AC-1", "FR-081-AC-3", "FR-081-AC-6", "FR-710-AC-7")]
fn original_effective_identity_reaches_native_requests() {
    let directory = tempfile::tempdir().unwrap();
    let model = include_str!("../../../examples/model-identity/model.fsl");
    let program = include_str!("../../../examples/model-identity/program.fsl");
    for (file, text) in [
        ("model.fsl", model),
        ("program.fsl", program),
        (
            "current.json",
            include_str!("../../../examples/model-identity/current.json"),
        ),
        (
            "run.json",
            include_str!("../../../examples/model-identity/run.json"),
        ),
    ] {
        std::fs::write(directory.path().join(file), text).unwrap();
    }
    let native_entry = json!([{"format": "native-model-unit/1", "source": source("model.fsl")}]);
    let path = compile_request(directory.path(), &[], "program.fsl", native_entry, &[]);
    let native = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .expect("source inheritance and redefinition compile");
    let model_source = fsl_cst::diagnostic::read_source(
        SourceIdentity::new("agent-ix", "test:model.fsl"),
        "model.fsl",
        model.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .unwrap();
    let packages =
        crate::fixture_package_input_from_sources([("example/identity", &model_source)])
            .unwrap();
    std::fs::write(
        directory.path().join("model.json"),
        package_document_bytes(&packages, "example/identity"),
    )
    .unwrap();
    let document_entry = json!([{"format": "semantic-ir/2.0.0", "source": source("model.json")}]);
    let path = compile_request(
        directory.path(),
        &[],
        "program.fsl",
        document_entry.clone(),
        &[],
    );
    let document = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .expect("same-origin document compiles");
    assert_eq!(native.package_bytes(), document.package_bytes());

    let run_path = directory.path().join("run.json");
    let native_run = command::run(&mut fsl_command::command::RunRequest::new(
        &run_path,
        &mut crate::negotiation::Fr290,
    ))
    .expect("the authored correspondence example executes");
    assert_eq!(native_run.exit_code, 0, "{:?}", native_run.value);
    let expected = json!({"kind": "boolean", "value": true});
    assert_eq!(
        native_run.value.as_value()["disposition"]["outcome"]["value"],
        expected
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&run_path).unwrap()).unwrap();
    request["request"]["models"] = document_entry;
    std::fs::write(&run_path, serde_json::to_vec(&request).unwrap()).unwrap();
    let document_run = command::run(&mut fsl_command::command::RunRequest::new(
        &run_path,
        &mut crate::negotiation::Fr290,
    ))
    .unwrap();
    assert_eq!(document_run.exit_code, 0);
    assert_eq!(
        document_run.value.as_value()["disposition"]["outcome"]["value"],
        expected
    );

    // Different data must change the actual source-request verdict.
    let mut snapshot: Value = serde_json::from_str(include_str!(
        "../../../examples/model-identity/current.json"
    ))
    .unwrap();
    snapshot["populations"][0]["objects"][0]["fields"]["reading"]["integer"] = json!("8");
    std::fs::write(
        directory.path().join("current.json"),
        serde_json::to_vec(&snapshot).unwrap(),
    )
    .unwrap();
    request["request"]["models"] =
        json!([{"format": "native-model-unit/1", "source": source("model.fsl")}]);
    std::fs::write(&run_path, serde_json::to_vec(&request).unwrap()).unwrap();
    let violated = command::run(&mut fsl_command::command::RunRequest::new(
        &run_path,
        &mut crate::negotiation::Fr290,
    ))
    .unwrap();
    assert_eq!(violated.exit_code, 10);
    assert_eq!(
        violated.value.as_value()["disposition"]["outcome"]["value"],
        json!({"kind": "boolean", "value": false})
    );

    let conflict = "language \"ix:native\" edition \"1-draft\";
        domain \"example/identity\";
        object Base { inherited: Integer; reading: Integer; }
        object Mid extends Base { reading: Integer redefines Base::reading; }
        object Other extends Base { reading: Integer redefines Base::reading; }
        object Leaf extends Mid, Other {}
        population leaves: Leaf;";
    std::fs::write(directory.path().join("model.fsl"), conflict).unwrap();
    let refused = command::run(&mut fsl_command::command::RunRequest::new(
        &run_path,
        &mut crate::negotiation::Fr290,
    ))
    .expect("a clause refusal is a completed report");
    assert_eq!(refused.exit_code, 20, "{:?}", refused.value);
    assert!(refused.value.as_value()["disposition"]["outcome"]["value"].is_null());
    let path = compile_request(
        directory.path(),
        &[],
        "program.fsl",
        json!([{"format": "native-model-unit/1", "source": source("model.fsl")}]),
        &[],
    );
    let error = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .err()
        .expect("sibling redefiners expose no executable view");
    let outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document()).unwrap(),
    )
    .unwrap();
    assert_eq!(error.category().exit_code(), 20, "{outcome}");
    assert_eq!(outcome["last_stage"], "I1", "{outcome}");
    assert_eq!(
        outcome["diagnostics"][0]["code"], "invalid_model_binding",
        "{outcome}"
    );
    assert_eq!(
        outcome["diagnostics"][0]["cause"], "derivation-conflict",
        "{outcome}"
    );
}

/// FSpec FR-450-AC-8: the public compile command's result-view hint is usable
/// verbatim; it refuses the omission and accepts the same source with that
/// correction inserted.
#[test]
#[trace("FSpec-FR-450-AC-8")]
fn result_view_hint_is_accepted_by_the_public_check_command() {
    const MODEL: &str = "language \"ix:native\" edition \"1-draft\";\n\
        domain \"example/result-view\";\n\
        object Item identity (id) {\n\
          id: Int[0, 9];\n\
          operation label(): Int[0, 9];\n\
        }\n\
        population items: Item;\n";
    let program = |result: &str| {
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile P = \"filament.model.complete/v1\";\n\
             model M = \"example/result-view\";\n\
             abstraction Link using P {{\n\
               type M::Item to \"Item\" {{ id to \"id\" means Int[0, 9]; }};\n\
               operation M::Item::label to \"label\" receiver \"self\" (){result};\n\
             }}\n"
        )
    };
    let directory = tempfile::tempdir().unwrap();
    let model_source = fsl_cst::diagnostic::read_source(
        SourceIdentity::new("agent-ix", "test:model.fsl"),
        "model.fsl",
        MODEL.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .unwrap();
    let packages =
        crate::fixture_package_input_from_sources([("example/result-view", &model_source)])
            .unwrap();
    let model_path = directory.path().join("model.json");
    std::fs::write(
        &model_path,
        package_document_bytes(&packages, "example/result-view"),
    )
    .unwrap();
    let inputs = CheckInputs {
        models: vec![("example/result-view".to_owned(), model_path)],
        ..CheckInputs::default()
    };
    let missing_program = program("");
    let program_path = directory.path().join("program.fsl");
    std::fs::write(&program_path, missing_program).unwrap();
    let refused = command::check_outcome(&program_path, &inputs);
    let refusal: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(refused.document()).unwrap(),
    )
    .unwrap();
    let diagnostic = &refusal["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_model_binding", "{refusal}");
    assert_eq!(
        diagnostic["cause"], "unpreserved-model-meaning",
        "{refusal}"
    );
    let hint = diagnostic["message"]
        .as_str()
        .expect("the refusal has a user-facing hint");
    let exact = "result means Int[0, 9]";
    assert!(hint.contains(exact), "{hint}");

    let corrected_program = program(&format!(" {exact}"));
    std::fs::write(&program_path, corrected_program).unwrap();
    let accepted = command::check_outcome(&program_path, &inputs);
    let accepted: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(accepted.document()).unwrap(),
    )
    .unwrap();
    assert_eq!(accepted["diagnostics"], json!([]), "{accepted}");
}

const SYSTEMS_MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "test/plant";
object Sys { }
object Pump { }
object Tank { }
interface Flow { rate: Integer; }
part SysPump: Pump [1, 1] in Sys;
part SysTank: Tank [1, 1] in Sys;
port PumpOut: Flow [1, 1] out on SysPump;
port TankIn: Flow [1, 1] in on SysTank;
connection Pipe SysPump.PumpOut -> SysTank.TankIn;
"#;

const SYSTEMS_PROTOCOL: &str = r#"language "ix:native" edition "1-draft";
profile p = "filament.protocol.finite-global/v1";
model N = "test/plant";
protocol Pipeline using p over (input: N::Sys) on origin {
  role Outlet on N::PumpOut;
  role Inlet on N::TankIn;
  relationship Link = N::Pipe;
  channel Feed from Outlet to Inlet via Link carries N::Flow
    ordering unordered delivery exactly-once-premise capacity 2 overflow reject;
  run sequence Main { }
  finish Closed as (closed: Boolean) { true };
}
"#;

fn systems_request(directory: &Path, model: &str, protocol: &str) -> PathBuf {
    compile_request(
        directory,
        &[("plant.fsl", model), ("pipeline.fsl", protocol)],
        "pipeline.fsl",
        json!([{"format": "native-model-unit/1", "source": source("plant.fsl")}]),
        &[],
    )
}

#[test]
#[trace("TC-3013", "FR-710-AC-11", "FR-897-AC-1")]
fn systems_source_compiles_to_the_same_checked_package_as_its_document() {
    for (model, direction) in [
        (SYSTEMS_MODEL.to_owned(), "source-to-target"),
        (
            SYSTEMS_MODEL
                .replace(" -> ", " <-> ")
                .replace(" out on", " inout on")
                .replace(" in on", " inout on"),
            "bidirectional",
        ),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let path = systems_request(directory.path(), &model, SYSTEMS_PROTOCOL);
        let from_source = command::compile(&fsl_command::command::CompileRequest::new(&path))
            .expect("source model and protocol compile");
        let model_source = fsl_cst::diagnostic::read_source(
            SourceIdentity::new("agent-ix", "test:plant.fsl"),
            "plant.fsl",
            model.as_bytes(),
            fsl_cst::SyntaxLimits::default().source_bytes,
        )
        .unwrap();
        let packages =
            crate::fixture_package_input_from_sources([("test/plant", &model_source)]).unwrap();
        let wire = packages
            .get("test/plant")
            .expect("the model unit was admitted")
            .tree();
        let node = |name: &str| {
            wire["types"]
                .as_array()
                .unwrap()
                .iter()
                .find(|node| node["identity"] == format!("ix://test/plant/{name}"))
                .unwrap()
        };
        let one = json!({"lower":1,"upper":1,"ordered":false,"unique":true});
        for (part, kind) in [("SysPump", "Pump"), ("SysTank", "Tank")] {
            assert_eq!(node(part)["owner"], "ix://test/plant/Sys");
            assert_eq!(
                node(part)["declaredType"],
                format!("ix://test/plant/{kind}")
            );
            assert_eq!(node(part)["multiplicity"], one);
        }
        for (port, part, directed) in [("PumpOut", "SysPump", "out"), ("TankIn", "SysTank", "in")] {
            assert_eq!(node(port)["owner"], format!("ix://test/plant/{part}"));
            assert_eq!(node(port)["interfaceType"], "ix://test/plant/Flow");
            assert_eq!(
                node(port)["direction"],
                if direction == "bidirectional" {
                    "inout"
                } else {
                    directed
                }
            );
            assert_eq!(node(port)["multiplicity"], one);
            assert_eq!(
                node(port)["origin"]["source"]["sourceIdentity"],
                "ix://agent-ix/test:plant.fsl"
            );
        }
        assert_eq!(node("Pipe")["flowDirection"], direction);
        for (end, port) in [("sourceEnd", "PumpOut"), ("targetEnd", "TankIn")] {
            assert_eq!(node("Pipe")[end]["type"], format!("ix://test/plant/{port}"));
            assert_eq!(node("Pipe")[end]["multiplicity"], one);
        }
        // Read the source-produced document through real intake, not just its JSON shape.
        let (_, admitted) = fsl_semantics::model::intake::admit(
            "test/plant",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap();
        let records = package_records("test/plant", &admitted);
        assert_eq!(
            records
                .iter()
                .filter(|r| matches!(
                    r,
                    fsl_semantics::model::domain_package::DomainPackageRecord::Component(_)
                ))
                .count(),
            2
        );
        assert_eq!(
            records
                .iter()
                .filter(|r| matches!(
                    r,
                    fsl_semantics::model::domain_package::DomainPackageRecord::Endpoint(_)
                ))
                .count(),
            2
        );
        std::fs::write(
            directory.path().join("plant.json"),
            package_document_bytes(&packages, "test/plant"),
        )
        .unwrap();
        let path = compile_request(
            directory.path(),
            &[],
            "pipeline.fsl",
            json!([{"format":"semantic-ir/2.0.0", "source":source("plant.json")}]),
            &[],
        );
        let from_document = command::compile(&fsl_command::command::CompileRequest::new(&path))
            .expect("Semantic IR model and protocol compile");
        assert_eq!(from_source.package_bytes(), from_document.package_bytes());
        let checked: Value = serde_json::from_slice(from_source.package_bytes()).unwrap();
        let nodes = checked["semantic_graph"]["nodes"].as_array().unwrap();
        let channel = nodes
            .iter()
            .find(|node| node["semantic_form"] == "channel")
            .expect("channel emitted");
        let connection = channel["body"]["arguments"]
            .as_array()
            .unwrap()
            .iter()
            .find(|argument| argument["name"] == "connection")
            .expect("via emitted");
        let target = &connection["value"]["target"];
        assert!(!target.is_null(), "{connection}");
        assert_eq!(target["package"], "test/plant");
        assert_eq!(
            target["path"],
            json!(["relation", "relationship", "ix://test/plant/Pipe"])
        );
        assert!(nodes.iter().any(|node| &node["node_id"] == target));
        assert!(channel["dependencies"].as_array().unwrap().contains(target));
        let clause = nodes
            .iter()
            .find(|node| node["semantic_form"] == "protocol_clause")
            .expect("protocol emitted");
        let relationships = clause["body"]["arguments"]
            .as_array()
            .unwrap()
            .iter()
            .find(|argument| argument["name"] == "relationships")
            .unwrap();
        assert!(relationships["value"]["members"]
            .as_array()
            .unwrap()
            .iter()
            .any(|term| &term["target"] == target));
        let mut ports = Vec::new();
        for role in nodes.iter().filter(|node| node["semantic_form"] == "role") {
            let member = role["body"]["arguments"]
                .as_array()
                .unwrap()
                .iter()
                .find(|argument| argument["name"] == "model_member")
                .expect("Port role retains member");
            let fields = member["value"]["members"].as_array().unwrap();
            let field = |name: &str| {
                &fields.iter().find(|field| field["name"] == name).unwrap()["value"]["value"]
            };
            assert_eq!(field("package"), "test/plant");
            ports.push(field("node").as_str().unwrap());
        }
        ports.sort_unstable();
        assert_eq!(ports, ["ix://test/plant/PumpOut", "ix://test/plant/TankIn"]);
    }
}

#[test]
#[trace("TC-3013", "FR-710-AC-12")]
fn systems_source_rejects_each_invalid_endpoint_before_writing_a_document() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    for (original, changed, offending, code, cause, retained) in [
        (
            "SysPump.PumpOut",
            "Absent.PumpOut",
            "Absent",
            CompleteCode::MissingDeclaration,
            CompleteCause::MissingDeclaration,
            vec!["ix://test/plant/Absent"],
        ),
        (
            "SysTank.TankIn",
            "Absent.TankIn",
            "Absent",
            CompleteCode::MissingDeclaration,
            CompleteCause::MissingDeclaration,
            vec!["ix://test/plant/Absent"],
        ),
        (
            "SysPump.PumpOut",
            "SysPump.Absent",
            "Absent",
            CompleteCode::MissingDeclaration,
            CompleteCause::MissingDeclaration,
            vec!["ix://test/plant/Absent"],
        ),
        (
            "SysTank.TankIn",
            "SysTank.Absent",
            "Absent",
            CompleteCode::MissingDeclaration,
            CompleteCause::MissingDeclaration,
            vec!["ix://test/plant/Absent"],
        ),
        (
            "SysPump.PumpOut",
            "Sys.PumpOut",
            "Sys",
            CompleteCode::InvalidModelBinding,
            CompleteCause::WrongExport,
            vec!["part", "object", "ix://test/plant/Sys"],
        ),
        (
            "SysTank.TankIn",
            "Sys.TankIn",
            "Sys",
            CompleteCode::InvalidModelBinding,
            CompleteCause::WrongExport,
            vec!["part", "object", "ix://test/plant/Sys"],
        ),
        (
            "SysPump.PumpOut",
            "SysPump.SysTank",
            "SysTank",
            CompleteCode::InvalidModelBinding,
            CompleteCause::WrongExport,
            vec!["port", "part", "ix://test/plant/SysTank"],
        ),
        (
            "SysTank.TankIn",
            "SysTank.SysPump",
            "SysPump",
            CompleteCode::InvalidModelBinding,
            CompleteCause::WrongExport,
            vec!["port", "part", "ix://test/plant/SysPump"],
        ),
        (
            "SysPump.PumpOut",
            "SysTank.PumpOut",
            "SysTank",
            CompleteCode::InvalidModelBinding,
            CompleteCause::MalformedDeclaration,
            vec![
                "ix://test/plant/PumpOut",
                "ix://test/plant/SysPump",
                "ix://test/plant/SysTank",
            ],
        ),
        (
            "SysTank.TankIn",
            "SysPump.TankIn",
            "SysPump",
            CompleteCode::InvalidModelBinding,
            CompleteCause::MalformedDeclaration,
            vec![
                "ix://test/plant/TankIn",
                "ix://test/plant/SysPump",
                "ix://test/plant/SysTank",
            ],
        ),
    ] {
        let model = SYSTEMS_MODEL.replace(original, changed);
        let parsed = cst::parse(
            &qsl3309_parser_context,
            SourceIdentity::new("agent-ix", "test:plant.fsl"),
            "plant.fsl",
            model.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        let context = FixtureContext::new();
        let failure = fsl_model_intake::compile_model_unit_with_causes(
            &parsed,
            ModelNormalizationLimits::default(),
            context.bounds(),
            context.storage(),
        )
        .expect_err("invalid endpoint produces no document");
        let CompileFailure::Diagnostics(errors) = failure else {
            panic!("expected a model diagnostic, got {failure:?}");
        };
        let [error] = errors.as_slice() else {
            panic!("{errors:?}")
        };
        assert_eq!(error.code, code, "{changed}: {error:?}");
        assert_eq!(error.cause(), cause, "{changed}: {error:?}");
        let start = model.find("connection Pipe ").unwrap()
            + "connection Pipe ".len()
            + model[model.find("connection Pipe ").unwrap() + "connection Pipe ".len()..]
                .find(changed)
                .unwrap()
            + changed.find(offending).unwrap();
        assert_eq!(
            error.byte_span(),
            Some(fsl_foundation::Span {
                start,
                end: start + offending.len()
            })
        );
        assert_eq!(
            error.source_identity(),
            &SourceIdentity::new("agent-ix", "test:plant.fsl")
        );
        assert_eq!(error.source_path(), "plant.fsl");
        for detail in retained {
            assert!(error.message.contains(detail), "{detail}: {error:?}");
        }
    }
    for (declaration, kind) in [
        ("population Aux: Pump;", "population"),
        ("dimension Aux;", "dimension"),
        (
            "dimension Length; unit Aux: Length = rational(1, 1);",
            "unit",
        ),
    ] {
        for (original, changed, required) in [
            ("SysPump.PumpOut", "Aux.PumpOut", "part"),
            ("SysTank.TankIn", "Aux.TankIn", "part"),
            ("SysPump.PumpOut", "SysPump.Aux", "port"),
            ("SysTank.TankIn", "SysTank.Aux", "port"),
        ] {
            let model = SYSTEMS_MODEL
                .replace(
                    "connection Pipe",
                    &format!("{declaration}\nconnection Pipe"),
                )
                .replace(original, changed);
            let parsed = cst::parse(
                &qsl3309_parser_context,
                SourceIdentity::new("agent-ix", "test:plant.fsl"),
                "plant.fsl",
                model.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .unwrap();
            let context = FixtureContext::new();
            let failure = fsl_model_intake::compile_model_unit_with_causes(
                &parsed,
                ModelNormalizationLimits::default(),
                context.bounds(),
                context.storage(),
            )
            .expect_err("a declared non-system name has the wrong kind");
            let CompileFailure::Diagnostics(errors) = failure else {
                panic!("expected a model diagnostic, got {failure:?}");
            };
            let [error] = errors.as_slice() else {
                panic!("{errors:?}")
            };
            assert_eq!(error.code, CompleteCode::InvalidModelBinding, "{error:?}");
            assert_eq!(error.cause(), CompleteCause::WrongExport, "{error:?}");
            assert!(
                error
                    .message
                    .contains(&format!("requires {required}, found {kind}")),
                "{error:?}"
            );
            let start = model.rfind("Aux").unwrap();
            assert_eq!(
                error.byte_span(),
                Some(fsl_foundation::Span {
                    start,
                    end: start + 3
                })
            );
        }
    }
}

#[test]
#[trace("TC-3013", "FR-897-AC-3", "FR-897-AC-5")]
fn systems_source_refuses_reversed_channel_and_non_port_roles() {
    let mut variants = vec![(
        SYSTEMS_PROTOCOL.replace("from Outlet to Inlet", "from Inlet to Outlet"),
        "Link".to_owned(),
    )];
    for role in ["PumpOut", "TankIn"] {
        for member in ["SysPump", "Pipe"] {
            variants.push((
                SYSTEMS_PROTOCOL.replace(&format!("on N::{role};"), &format!("on N::{member};")),
                format!("N::{member}"),
            ));
        }
    }
    let directory = tempfile::tempdir().unwrap();
    for (protocol, located) in variants {
        let path = systems_request(directory.path(), SYSTEMS_MODEL, &protocol);
        let error = command::compile(&fsl_command::command::CompileRequest::new(&path))
            .err()
            .expect("invalid channel binding refuses");
        let artifact = error.artifact_value().unwrap();
        assert_eq!(artifact["code"], "invalid_model_binding", "{artifact}");
        assert_eq!(artifact["cause"], "malformed-declaration", "{artifact}");
        let start = if located == "Link" {
            protocol.find("via Link").unwrap() + 4
        } else {
            protocol.find(&located).unwrap()
        };
        assert_eq!(
            artifact["details"]["span"]["start"]["byte"], start,
            "{artifact}"
        );
        assert_eq!(
            artifact["details"]["span"]["end"]["byte"],
            start + located.len(),
            "{artifact}"
        );
        assert_eq!(
            artifact["details"]["source"]["identity"],
            "test:pipeline.fsl"
        );
    }
}

#[test]
#[trace("TC-3013", "FR-086-AC-2")]
fn systems_source_preserves_independent_connection_admission_causes() {
    let directory = tempfile::tempdir().unwrap();
    for (model, code, cause) in [
        (
            SYSTEMS_MODEL.replace("out on SysPump", "in on SysPump"),
            "invalid_model_binding",
            "port-direction",
        ),
        (
            SYSTEMS_MODEL
                .replace(
                    "interface Flow { rate: Integer; }",
                    "interface Flow { rate: Integer; }\ninterface Other { marker: Boolean; }",
                )
                .replace("TankIn: Flow", "TankIn: Other"),
            "ill_typed",
            "type-mismatch",
        ),
        (
            SYSTEMS_MODEL.replace("PumpOut: Flow [1, 1]", "PumpOut: Flow [2, 2]"),
            "ill_typed",
            "multiplicity-narrowing",
        ),
    ] {
        let path = systems_request(directory.path(), &model, SYSTEMS_PROTOCOL);
        let error = command::compile(&fsl_command::command::CompileRequest::new(&path))
            .err()
            .expect("connection admission refuses");
        let artifact = error.artifact_value().unwrap();
        assert_eq!(artifact["code"], code, "{artifact}");
        assert_eq!(artifact["cause"], cause, "{artifact}");
        assert!(
            artifact.to_string().contains("ix://test/plant/Pipe"),
            "{artifact}"
        );
        let start = SYSTEMS_PROTOCOL.find("N::Pipe").unwrap();
        assert_eq!(
            artifact["details"]["span"]["start"]["byte"], start,
            "{artifact}"
        );
        assert_eq!(
            artifact["details"]["span"]["end"]["byte"],
            start + "N::Pipe".len(),
            "{artifact}"
        );
    }
}

/// A program selecting `identity` as `M`, with one invariant over `M::Order`.
fn program(identity: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile P = \"filament.model.complete/v1\";\n\
         model M = \"{identity}\";\n\
         invariant I using P on M::Order at current {{ self.total >= 0 }}\n\
         function one using P(): Int[1, 1] pure {{ 1 }}\n"
    )
}

#[test]
#[trace("FR-620-AC-24", "FR-621-AC-53", "FR-621-AC-54")]
fn source_invariant_closure_round_trips_through_native_analyze() {
    use base64::{engine::general_purpose::URL_SAFE_NO_PAD, Engine};

    let directory = tempfile::tempdir().unwrap();
    let path = directory.path();
    let model = r#"language "ix:native" edition "1-draft";
domain "example/shop";
object Order identity (id) { id: Int[0, 1]; total: Int[0, 1]; }
population orders: Order;
"#;
    std::fs::write(path.join("model.fsl"), model).unwrap();
    std::fs::write(path.join("program.fsl"), program("example/shop")).unwrap();
    let initial = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "start"},
        "observation": "current", "anchor": {"kind": "initialization", "name": "start"},
        "model": {"identity": "example/shop"},
        "populations": [{"population": "ix://example/shop/orders", "complete": true,
            "objects": [{"key": "o", "type": "ix://example/shop/Order",
                "fields": {"id": {"integer": "0"}, "total": {"integer": "1"}}}]}],
    });
    std::fs::write(
        path.join("start.json"),
        serde_json::to_vec(&initial).unwrap(),
    )
    .unwrap();
    let request = json!({
        "program": {"source": source("program.fsl")},
        "models": [{"format": "native-model-unit/1", "source": source("model.fsl")}],
        "documents": [{"file": "start.json"}],
        "subject": {
            "initial_states": [{"authority": "test", "identity": "start"}],
            "universes": [{"authority": "test", "identity": "start"}],
        },
        "items": [{"claim": "I", "kind": "operation-contract", "backend": "en-1"}],
    });
    let analyze = |mode, input_limit: Option<usize>, cancel: &filament_exact::Cancel| {
        let mut envelope = json!({
            "format": "native-analyze-closure/1",
            "request": request,
            "closure": {"mode": mode, "artifact": {"file": "closure.json"}, "checker": "ordinary"},
        });
        if let Some(input_bytes) = input_limit {
            envelope["closure"]["check_limits"] = json!({"input_bytes": input_bytes});
        }
        let input = path.join("analyze.json");
        std::fs::write(&input, serde_json::to_vec(&envelope).unwrap()).unwrap();
        command::analyze(&input, &mut crate::negotiation::Fr290, cancel)
    };

    let live = filament_exact::Cancel::new();
    let artifact = path.join("closure.json");
    let emitted = analyze("emit", None, &live).unwrap();
    assert_eq!(
        emitted.value.as_value()["items"][0]["certificate"]["checker"],
        "en-1-closure"
    );
    let bytes = std::fs::read(&artifact).unwrap();
    let error = analyze("emit", None, &live)
        .err()
        .expect("the output already exists");
    assert!(matches!(error.cause, command::RunCause::OutputExists { .. }));
    assert_eq!(std::fs::read(&artifact).unwrap(), bytes);

    let checked = analyze("check", Some(bytes.len()), &live).unwrap();
    let item = &checked.value.as_value()["items"][0];
    assert_eq!(item["record"]["result"], "proved", "{item}");
    assert_eq!(item["certificate"]["checker"], "en-1-closure", "{item}");
    assert!(item.get("exploration").is_none(), "{item}");
    fsl_replay::read_outcome_document(&checked.value.to_bytes().unwrap()).unwrap();

    let error = analyze("check", Some(bytes.len() - 1), &live)
        .err()
        .expect("one byte below the sidecar refuses");
    assert_eq!(error.cause.code(), fsl_foundation::Code::StageLimitExceeded);

    let cancelled = filament_exact::Cancel::new();
    cancelled.cancel(filament_exact::CancelCause::Requested);
    let interrupted = analyze("check", None, &cancelled).unwrap();
    let item = &interrupted.value.as_value()["items"][0];
    assert_eq!(item["record"]["result"], "incomplete", "{item}");
    assert_ne!(item["certificate"]["accepted"], true, "{item}");

    let mut carried: Value = serde_json::from_slice(&bytes).unwrap();
    let mut added = carried["states"][0].clone();
    let key = URL_SAFE_NO_PAD.decode(added["model_state"].as_str().unwrap()).unwrap();
    let mut model_key: Value = serde_json::from_slice(&key).unwrap();
    model_key["control"]["entries"] = json!([{
        "key": {"type": "text", "value": "fabricated"},
        "value": {"type": "integer", "value": "1"},
    }]);
    added["model_state"] = json!(URL_SAFE_NO_PAD.encode(
        fsl_foundation::canonical_json::encode(&model_key).unwrap()
    ));
    carried["states"].as_array_mut().unwrap().push(added);
    std::fs::write(&artifact, fsl_foundation::canonical_json::encode(&carried).unwrap()).unwrap();
    let rejected = analyze("check", None, &live).unwrap();
    let item = &rejected.value.as_value()["items"][0];
    assert_eq!(item["record"]["result"], "inconclusive", "{item}");
    assert!(item.to_string().contains("shape-mismatch"), "{item}");

    let mut missing = carried;
    missing["states"] = json!([]);
    std::fs::write(
        &artifact,
        fsl_foundation::canonical_json::encode(&missing).unwrap(),
    )
    .unwrap();
    let rejected = analyze("check", None, &live).unwrap();
    let item = &rejected.value.as_value()["items"][0];
    assert_eq!(item["record"]["result"], "inconclusive", "{item}");
    assert_ne!(item["certificate"]["accepted"], true, "{item}");

    missing["meaning"] = json!(format!("sha256:{}", "0".repeat(64)));
    std::fs::write(
        &artifact,
        fsl_foundation::canonical_json::encode(&missing).unwrap(),
    )
    .unwrap();
    assert!(analyze("check", None, &live).is_err());
}

pub(crate) fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": format!("test:{file}"),
        "document": "ModelUnit", "formal_revision": 1})
}

/// Write `files` into `directory` and a `native-compile/1` request over
/// `program` and `models`, returning the request path.
fn compile_request(
    directory: &Path,
    files: &[(&str, &str)],
    program_file: &str,
    models: Value,
    extra: &[(&str, Value)],
) -> PathBuf {
    for (name, text) in files {
        std::fs::write(directory.join(name), text).unwrap();
    }
    let mut request = json!({"program": {"source": source(program_file)}});
    if !models.is_null() {
        request["models"] = models;
    }
    for (member, value) in extra {
        request[*member] = value.clone();
    }
    let path = directory.join("compile.json");
    let envelope = json!({"format": "native-compile/1", "request": request});
    std::fs::write(&path, serde_json::to_vec(&envelope).unwrap()).unwrap();
    path
}

fn run_request(
    directory: &Path,
    files: &[(&str, &str)],
    program_file: &str,
    models: Value,
) -> PathBuf {
    for (name, text) in files {
        std::fs::write(directory.join(name), text).unwrap();
    }
    let request = json!({"format": "native-run/1", "request": {
        "models": models,
        "program": {"source": source(program_file)},
        "call": {"function": "one", "arguments": []}
    }});
    let path = directory.join("run.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

fn refusal(error: &command::RunError) -> Value {
    error.value().expect("refusal envelope")
}

fn check_document(outcome: &command::CheckOutcome) -> Value {
    serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(outcome.document()).unwrap(),
    )
    .unwrap()
}

fn write_route_request(directory: &Path, name: &str, format: &str, request: Value) -> PathBuf {
    let path = directory.join(name);
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": format, "request": request})).unwrap(),
    )
    .unwrap();
    path
}

fn format_cases(directory: &Path) -> [(String, String, &'static str); 2] {
    let compiled =
        crate::fixture_package_input([SHOP.as_bytes()]).expect("the model unit compiles");
    let json_path = directory.join("model.semantic-ir.json");
    std::fs::write(
        &json_path,
        package_document_bytes(&compiled, "example/shop"),
    )
    .unwrap();
    let native_path = directory.join("model.native");
    std::fs::write(&native_path, SHOP).unwrap();
    [
        (
            "native-model-unit/1".to_owned(),
            "model.semantic-ir.json".to_owned(),
            "native-model-unit/1 requires a model unit",
        ),
        (
            "semantic-ir/2.0.0".to_owned(),
            "model.native".to_owned(),
            "selected as a semantic-ir/2.0.0 document",
        ),
    ]
}

fn assert_selected_model_format_refusal(error: &command::RunError, file: &str, reason: &str) {
    let outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
            .expect("model format refusal outcome serializes"),
    )
    .expect("model format refusal outcome is JSON");
    assert_eq!(outcome["last_stage"], "I1", "{outcome}");
    let diagnostic = &outcome["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_model_binding", "{outcome}");
    assert_eq!(diagnostic["cause"], "malformed-declaration", "{outcome}");
    assert_eq!(diagnostic["locus"]["kind"], "region", "{outcome}");
    assert_eq!(
        diagnostic["locus"]["source"]["identity"],
        format!("test:{file}"),
        "{outcome}"
    );
    assert!(
        diagnostic["message"].as_str().unwrap().contains(reason),
        "{outcome}"
    );
}

#[test]
#[trace("TC-2998", "FR-710-AC-6")]
fn a_package_input_compiles_a_model_unit_under_its_domain_identity() {
    let packages = crate::fixture_package_input([SHOP.as_bytes()])
        .expect("a model unit is a package input");
    assert!(packages.get("example/shop").is_some(), "{packages:?}");
    let document = packages
        .get("example/shop")
        .expect("the compiled document")
        .tree();
    assert_eq!(document["contractVersion"], "2.0.0", "{document}");
    let document_bytes = package_document_bytes(&packages, "example/shop");
    let conflict = crate::fixture_package_input([SHOP.as_bytes(), document_bytes.as_slice()])
        .expect_err("a model unit and its document collide");
    assert!(
        format!("{conflict:?}").contains("ConflictingPackage"),
        "{conflict:?}"
    );
}

#[test]
#[trace("TC-2998", "FR-710-AC-7")]
fn a_native_model_unit_models_entry_compiles_like_its_document() {
    let directory = tempfile::tempdir().unwrap();
    let unit_entry = json!([{"format": "native-model-unit/1", "source": source("shop.fsl")}]);
    let path = compile_request(
        directory.path(),
        &[
            ("shop.fsl", SHOP),
            ("program.fsl", &program("example/shop")),
        ],
        "program.fsl",
        unit_entry.clone(),
        &[],
    );
    let from_unit = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .expect("the model unit route compiles");
    let model_source = fsl_cst::diagnostic::read_source(
        SourceIdentity::new("agent-ix", "test:shop.fsl"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("the model source metadata is admitted");
    let packages = crate::fixture_package_input_from_sources([("example/shop", &model_source)])
        .expect("the source compiles to its Semantic IR document");
    let document = package_document_bytes(&packages, "example/shop");
    std::fs::write(
        directory.path().join("shop.semantic-ir.json"),
        document.as_slice(),
    )
    .unwrap();
    let document_entry =
        json!([{"format": "semantic-ir/2.0.0", "source": source("shop.semantic-ir.json")}]);
    let path = compile_request(
        directory.path(),
        &[],
        "program.fsl",
        document_entry.clone(),
        &[],
    );
    let from_document = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .expect("the document route compiles");
    assert_eq!(from_unit.package_bytes(), from_document.package_bytes());

    let unit_run = run_request(
        directory.path(),
        &[
            ("shop.fsl", SHOP),
            ("program.fsl", &program("example/shop")),
        ],
        "program.fsl",
        unit_entry,
    );
    let from_unit = command::run(&mut fsl_command::command::RunRequest::new(
        &unit_run,
        &mut crate::negotiation::Fr290,
    ))
    .expect("the native model-unit run completes");
    let document_run = run_request(directory.path(), &[], "program.fsl", document_entry.clone());
    let from_document = command::run(&mut fsl_command::command::RunRequest::new(
        &document_run,
        &mut crate::negotiation::Fr290,
    ))
    .expect("the semantic document run completes");
    assert_eq!(
        from_unit.value.as_value()["outcome"],
        from_document.value.as_value()["outcome"]
    );

    let ghost_entry = json!([{"format": "native-model-unit/1", "source": source("ghost.fsl")}]);
    let path = compile_request(
        directory.path(),
        &[("ghost.fsl", GHOST)],
        "program.fsl",
        ghost_entry,
        &[],
    );
    let ghost_error = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .err()
        .expect("Ghost refuses");
    let ghost = refusal(&ghost_error);
    let ghost_outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&ghost_error.outcome_document())
            .unwrap(),
    )
    .unwrap();
    assert_eq!(ghost["code"], "missing_declaration", "{ghost}");
    assert_eq!(ghost_outcome["diagnostics"][0]["cause"], "missing-name");
    assert_eq!(ghost_outcome["last_stage"], "I1");
    assert!(
        ghost_outcome["diagnostics"][0]["locus"]["source"]["identity"]
            .as_str()
            .is_some_and(|identity| identity.ends_with("ghost.fsl")),
        "{ghost_outcome}"
    );

    let program_entry = json!([{"format": "native-model-unit/1", "source": source("program.fsl")}]);
    let path = compile_request(directory.path(), &[], "program.fsl", program_entry, &[]);
    let not_a_unit_error = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .err()
        .expect("no domain");
    let not_a_unit = refusal(&not_a_unit_error);
    assert_eq!(not_a_unit["code"], "invalid_model_binding", "{not_a_unit}");
    assert!(
        not_a_unit.to_string().contains("native-model-unit/1"),
        "{not_a_unit}"
    );
    let not_a_unit_outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&not_a_unit_error.outcome_document())
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        not_a_unit_outcome["last_stage"], "I1",
        "{not_a_unit_outcome}"
    );
    assert_eq!(
        not_a_unit_outcome["diagnostics"][0]["cause"], "malformed-declaration",
        "{not_a_unit_outcome}"
    );

    let wrong_format = json!([{"format": "semantic-ir/2.0.0", "source": source("shop.fsl")}]);
    let path = compile_request(
        directory.path(),
        &[("shop.fsl", SHOP)],
        "program.fsl",
        wrong_format,
        &[],
    );
    let malformed_error = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .err()
        .expect("a model unit is not a semantic-ir document");
    let malformed = refusal(&malformed_error);
    assert_eq!(malformed["code"], "invalid_model_binding", "{malformed}");
    let malformed_outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&malformed_error.outcome_document())
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        malformed_outcome["diagnostics"][0]["cause"],
        "malformed-declaration"
    );
}

/// A relationship's source name is its declared name, while the checked
/// binding retains the canonical relationship-slot identity.
#[test]
#[trace("FR-056-AC-5", "FR-056-AC-76", "FR-218-AC-14", "FR-710-AC-7")]
fn canonical_relationship_export_resolves_by_declared_name_on_both_model_routes() {
    let model = r#"language "ix:native" edition "1-draft";
domain "test/relationship-export";
object Cell { relationship owns: Cell [0, 2] inverse ownedBy [0, 2]; }
"#;
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("model.fsl"), model).unwrap();
    let model_source = fsl_cst::diagnostic::read_source(
        SourceIdentity::new("agent-ix", "test:model.fsl"),
        "model.fsl",
        model.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .unwrap();
    let packages =
        crate::fixture_package_input_from_sources([("test/relationship-export", &model_source)])
            .expect("the native model unit produces an admitted domain document");
    let canonical = "ix://test/relationship-export/relationship/Cell-owns-Cell";
    let (_, admitted) = fsl_semantics::model::intake::admit(
        "test/relationship-export",
        &packages,
        fsl_foundation::IntakeLimits::default(),
    )
    .expect("the relationship admits before any source selects it");
    let records = package_records("test/relationship-export", &admitted);
    assert!(records.iter().any(|record| matches!(record,
        fsl_semantics::model::domain_package::DomainPackageRecord::Relationship(relationship)
            if relationship.key.node == canonical
                && relationship.source.role.as_deref() == Some("owns")
    )));
    std::fs::write(
        directory.path().join("model.json"),
        package_document_bytes(&packages, "test/relationship-export"),
    )
    .unwrap();

    let mut failures = Vec::new();
    let mut successful_packages = Vec::new();
    for (format, file) in [
        ("semantic-ir/2.0.0", "model.json"),
        ("native-model-unit/1", "model.fsl"),
    ] {
        for (members, expected, located) in [
            ("relationship Owned = M::owns;", None, "M::owns"),
            (
                "relationship Owned = M::nothing;",
                Some(("missing_declaration", "missing-name")),
                "M::nothing",
            ),
            (
                "relationship Owned = M::Cell;",
                Some(("invalid_model_binding", "wrong-export")),
                "M::Cell",
            ),
            (
                "relationship Owned = M::owns; relationship Owned = M::owns;",
                Some(("ambiguous_declaration", "ambiguous-name")),
                "Owned",
            ),
        ] {
            let program = format!(
                "language \"ix:native\" edition \"1-draft\";\n\
                 profile p = \"filament.protocol.finite-global/v1\";\n\
                 model M = \"test/relationship-export\";\n\
                 protocol Flow using p over (view: M::Cell) on origin {{\n\
                 role Owner on M::Cell;\n{members}\n\
                 run sequence Main {{}}\n\
                 finish Closed as (closed: Boolean) {{ true }};\n}}\n"
            );
            let path = compile_request(
                directory.path(),
                &[("program.fsl", &program)],
                "program.fsl",
                json!([{"format": format, "source": source(file)}]),
                &[],
            );
            match command::compile(&command::CompileRequest::new(&path)) {
                Ok(compiled) if expected.is_none() => {
                    let package: Value = serde_json::from_slice(compiled.package_bytes()).unwrap();
                    let nodes = package["semantic_graph"]["nodes"].as_array().unwrap();
                    let relationship = nodes.iter().find(|node| {
                        node["semantic_form"] == "relationship"
                            && node["owner"]["node"] == canonical
                    });
                    assert!(relationship.is_some(), "{format}: {package}");
                    successful_packages.push(compiled.package_bytes().to_vec());
                }
                Ok(_) => failures.push(format!("{format}: {members} unexpectedly compiled")),
                Err(error) => {
                    let outcome: Value = serde_json::from_slice(
                        &fsl_command::outcome_format::outcome_document_bytes(
                            &error.outcome_document(),
                        )
                        .unwrap(),
                    )
                    .unwrap();
                    let diagnostics = outcome["diagnostics"].as_array().unwrap();
                    let expected_count = if located == "Owned" { 2 } else { 1 };
                    let matches = expected.is_some_and(|(code, cause)| {
                        outcome["last_stage"] == "S3"
                            && diagnostics.len() == expected_count
                            && diagnostics.iter().all(|diagnostic| {
                                diagnostic["code"] == code
                                    && diagnostic["cause"] == cause
                                    && diagnostic["locus"]["source"]["identity"]
                                        == "test:program.fsl"
                            })
                    });
                    if !matches {
                        failures.push(format!("{format}: {members}: {outcome}"));
                    }
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert_eq!(successful_packages.len(), 2);
    assert_eq!(successful_packages[0], successful_packages[1]);
}

const RELATIONSHIP_PROTOCOL: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "test/relationship-export";
protocol Flow using p over (view: M::Cell) on origin {
  role Owner on M::Cell;
  relationship Owned = M::owns;
  run sequence Main {}
  finish Closed as (closed: Boolean) { true };
}
"#;

fn relationship_export_request(directory: &Path, declarations: &str, format: &str) -> PathBuf {
    let primary = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "test/other-relationship-export";
function primary using v(): Boolean pure { true }
"#;
    let mut models = Vec::new();
    for (file, identity, declarations) in [
        ("model", "test/relationship-export", declarations),
        (
            "other",
            "test/other-relationship-export",
            "object Cell { relationship owns: Cell [0, 2]; }",
        ),
    ] {
        let model = format!(
            "language \"ix:native\" edition \"1-draft\";\ndomain \"{identity}\";\n{declarations}\n"
        );
        let native = format!("{file}.fsl");
        let document = format!("{file}.json");
        std::fs::write(directory.join(&native), &model).unwrap();
        let model_source = fsl_cst::diagnostic::read_source(
            SourceIdentity::new("agent-ix", format!("test:{native}")),
            &native,
            model.as_bytes(),
            fsl_cst::SyntaxLimits::default().source_bytes,
        )
        .unwrap();
        let packages = crate::fixture_package_input_from_sources([(identity, &model_source)])
            .expect("each model document admits independently");
        std::fs::write(
            directory.join(&document),
            package_document_bytes(&packages, identity),
        )
        .unwrap();
        models.push(json!({"format": format, "source": source(
            if format == "native-model-unit/1" { &native } else { &document }
        )}));
    }
    compile_request(
        directory,
        &[
            ("primary.fsl", primary),
            ("protocol.fsl", RELATIONSHIP_PROTOCOL),
        ],
        "primary.fsl",
        json!(models),
        &[(
            "program",
            json!([source("primary.fsl"), source("protocol.fsl")]),
        )],
    )
}

#[test]
#[trace("FR-056-AC-5", "FR-056-AC-76")]
fn canonical_relationship_candidates_refuse_without_order_or_kind_precedence() {
    let cell = "object Cell { relationship owns: Item [0, 2] inverse ownedBy [0, 2]; }";
    let other = "object Other { relationship owns: Item [0, 2] inverse heldBy [0, 2]; }";
    let canonical = "ix://test/relationship-export/relationship/Cell-owns-Item";
    for (extra, mut expected) in [
        (
            other,
            vec![
                canonical,
                "ix://test/relationship-export/relationship/Other-owns-Item",
            ],
        ),
        (
            "object owns {}",
            vec!["ix://test/relationship-export/owns", canonical],
        ),
    ] {
        expected.sort_unstable();
        for reverse in [false, true] {
            let declarations = if reverse {
                format!("{extra}\nobject Item {{}}\n{cell}")
            } else {
                format!("{cell}\nobject Item {{}}\n{extra}")
            };
            for format in ["semantic-ir/2.0.0", "native-model-unit/1"] {
                let directory = tempfile::tempdir().unwrap();
                let path = relationship_export_request(directory.path(), &declarations, format);
                let error = command::compile(&command::CompileRequest::new(&path))
                    .err()
                    .expect("multiple canonical keys cannot choose a relationship");
                let command::RunCause::Spine(failure) = &error.cause else {
                    panic!("a typed compiler refusal: {error:?}");
                };
                let fsl_replay::spine::CompileRefusal::Check { refusals } = &failure.refusal else {
                    panic!("an S3 refusal: {failure:?}");
                };
                let [located] = refusals.as_slice() else {
                    panic!("one ambiguity, before kind checking: {refusals:?}");
                };
                let fsl_semantics::check::CheckCause::ProtocolAnchor(cause) =
                    located.cause.as_ref()
                else {
                    panic!("a protocol target ambiguity: {located:?}");
                };
                let fsl_semantics::check::ProtocolAnchorCause::AmbiguousRelationshipExport {
                    relationship,
                    name,
                    candidates,
                    span,
                } = cause.as_ref()
                else {
                    panic!("the model export ambiguity retains candidates: {cause:?}");
                };
                assert_eq!(relationship, "Owned");
                assert_eq!(name, "M::owns");
                assert_eq!(
                    candidates
                        .iter()
                        .map(|key| key.node.as_str())
                        .collect::<Vec<_>>(),
                    expected
                );
                assert!(candidates
                    .iter()
                    .all(|key| key.package == "test/relationship-export"));
                assert_eq!(&RELATIONSHIP_PROTOCOL[span.start..span.end], "M::owns");
                let outcome: Value = serde_json::from_slice(
                    &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                        .unwrap(),
                )
                .unwrap();
                let [diagnostic] = outcome["diagnostics"].as_array().unwrap().as_slice() else {
                    panic!("one public ambiguity: {outcome}");
                };
                assert_eq!(outcome["last_stage"], "S3", "{outcome}");
                assert_eq!(diagnostic["code"], "ambiguous_declaration", "{outcome}");
                assert_eq!(diagnostic["cause"], "ambiguous-name", "{outcome}");
                assert_eq!(
                    diagnostic["locus"]["source"]["identity"], "test:protocol.fsl",
                    "{outcome}"
                );
                let start = RELATIONSHIP_PROTOCOL.find("M::owns").unwrap();
                assert_eq!(diagnostic["locus"]["start"], start, "{outcome}");
                assert_eq!(
                    diagnostic["locus"]["end"],
                    start + "M::owns".len(),
                    "{outcome}"
                );
                assert_eq!(diagnostic["message"], format!(
                    "ambiguous_declaration (ambiguous-name): `M::owns` names multiple model exports: {}",
                    expected.join(", "),
                ));
            }
        }
    }
}

#[test]
#[trace("FR-056-AC-5", "FR-218-AC-14", "FR-218-AC-24", "FR-056-AC-76")]
fn canonical_relationship_selection_uses_its_protocol_unit_and_declared_name() {
    let declarations =
        "object Cell { relationship owns: Item [0, 2] inverse ownedBy [0, 2]; }\nobject Item {}";
    for format in ["semantic-ir/2.0.0", "native-model-unit/1"] {
        let directory = tempfile::tempdir().unwrap();
        let path = relationship_export_request(directory.path(), declarations, format);
        let compiled = command::compile(&command::CompileRequest::new(&path))
            .expect("the secondary protocol uses its own M selection");
        let package: Value = serde_json::from_slice(compiled.package_bytes()).unwrap();
        let clause = package["semantic_graph"]["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|node| node["semantic_form"] == "protocol_clause")
            .unwrap();
        let relationships = clause["body"]["arguments"]
            .as_array()
            .unwrap()
            .iter()
            .find(|argument| argument["name"] == "relationships")
            .unwrap();
        let [relationship] = relationships["value"]["members"]
            .as_array()
            .unwrap()
            .as_slice()
        else {
            panic!("exactly the selected relationship: {relationships}");
        };
        assert_eq!(
            relationship["target"]["package"],
            "test/relationship-export"
        );
        assert_eq!(
            relationship["target"]["path"],
            json!([
                "relation",
                "relationship",
                "ix://test/relationship-export/relationship/Cell-owns-Item",
            ])
        );

        let wrong_end = RELATIONSHIP_PROTOCOL.replace("M::owns", "M::ownedBy");
        std::fs::write(directory.path().join("protocol.fsl"), &wrong_end).unwrap();
        let error = command::compile(&command::CompileRequest::new(&path))
            .err()
            .expect("the target role is no source spelling");
        let outcome: Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                .unwrap(),
        )
        .unwrap();
        let diagnostic = &outcome["diagnostics"][0];
        assert_eq!(diagnostic["code"], "missing_declaration", "{outcome}");
        assert_eq!(diagnostic["cause"], "missing-name", "{outcome}");
        assert_eq!(
            diagnostic["locus"]["source"]["identity"], "test:protocol.fsl",
            "{outcome}"
        );
        let start = wrong_end.find("M::ownedBy").unwrap();
        assert_eq!(diagnostic["locus"]["start"], start, "{outcome}");
        assert_eq!(
            diagnostic["locus"]["end"],
            start + "M::ownedBy".len(),
            "{outcome}"
        );

        let wrong_role =
            RELATIONSHIP_PROTOCOL.replace("role Owner on M::Cell;", "role Owner on M::owns;");
        std::fs::write(directory.path().join("protocol.fsl"), &wrong_role).unwrap();
        let error = command::compile(&command::CompileRequest::new(&path))
            .err()
            .expect("the declared relationship exists but cannot be a role context");
        let outcome: Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                .unwrap(),
        )
        .unwrap();
        let [diagnostic] = outcome["diagnostics"].as_array().unwrap().as_slice() else {
            panic!("one role-context refusal: {outcome}");
        };
        assert_eq!(outcome["last_stage"], "S3", "{outcome}");
        assert_eq!(diagnostic["code"], "invalid_model_binding", "{outcome}");
        assert_eq!(diagnostic["cause"], "malformed-declaration", "{outcome}");
        assert_eq!(
            diagnostic["locus"]["source"]["identity"], "test:protocol.fsl",
            "{outcome}"
        );
        let start = wrong_role.find("M::owns").unwrap();
        assert_eq!(diagnostic["locus"]["start"], start, "{outcome}");
        assert_eq!(
            diagnostic["locus"]["end"],
            start + "M::owns".len(),
            "{outcome}"
        );
    }
}

#[test]
#[trace("FR-056-AC-76", "FR-218-AC-14")]
fn canonical_relationship_name_is_independent_of_roles_and_hyphenated_boundaries() {
    let declarations = "object Cell { relationship owns: Item [0, 2] inverse ownedBy [0, 2]; }\n\
        object Item {}\nobject View {}";
    for (owner, target, name, selectable) in [
        ("Cell", "Item", "owns", true),
        ("Cell-A", "Item-B", "owns", true),
        ("Cell-A", "Item-B", "owns-extra", false),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let path = relationship_export_request(directory.path(), declarations, "semantic-ir/2.0.0");
        let document_path = directory.path().join("model.json");
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&document_path).unwrap()).unwrap();
        let owner_key = format!("ix://test/relationship-export/{owner}");
        let target_key = format!("ix://test/relationship-export/{target}");
        let canonical =
            format!("ix://test/relationship-export/relationship/{owner}-{name}-{target}");
        for declaration in document["types"].as_array_mut().unwrap() {
            if declaration["identity"] == "ix://test/relationship-export/Cell" {
                declaration["identity"] = json!(owner_key);
                let relationship = &mut declaration["relationships"][0];
                relationship["identity"] = json!(canonical);
                relationship["sourceEnd"]["type"] = json!(owner_key);
                relationship["sourceEnd"]["role"] = json!("owner");
                relationship["targetEnd"]["type"] = json!(target_key);
                relationship["targetEnd"]["role"] = json!("owned");
            } else if declaration["identity"] == "ix://test/relationship-export/Item" {
                declaration["identity"] = json!(target_key);
            }
        }
        let bytes = serde_json::to_vec(&document).unwrap();
        std::fs::write(document_path, &bytes).unwrap();
        let packages = crate::fixture_package_input([bytes.as_slice()]).unwrap();
        let (_, admitted) = fsl_semantics::model::intake::admit(
            "test/relationship-export",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .expect("independent navigation roles and the complete canonical boundaries admit");
        let records = package_records("test/relationship-export", &admitted);
        let relationship =
            records
                .iter()
                .find_map(|record| match record {
                    fsl_semantics::model::domain_package::DomainPackageRecord::Relationship(
                        record,
                    ) if record.key.node == canonical => Some(record),
                    _ => None,
                })
                .unwrap();
        assert_eq!(relationship.source.type_identity.node, owner_key);
        assert_eq!(relationship.target.type_identity.node, target_key);
        assert_eq!(relationship.source.role.as_deref(), Some("owner"));
        assert_eq!(relationship.target.role.as_deref(), Some("owned"));

        for (written, succeeds) in [
            ("owns", selectable),
            ("owner", false),
            ("owned", false),
            ("owns_extra", false),
            ("nothing", false),
        ] {
            let program = RELATIONSHIP_PROTOCOL
                .replace("M::Cell", "M::View")
                .replace("M::owns", &format!("M::{written}"));
            std::fs::write(directory.path().join("protocol.fsl"), &program).unwrap();
            match command::compile(&command::CompileRequest::new(&path)) {
                Ok(compiled) => {
                    assert!(succeeds, "{canonical} must not export {written}");
                    let package: Value = serde_json::from_slice(compiled.package_bytes()).unwrap();
                    assert!(package["semantic_graph"]["nodes"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .any(|node| node["semantic_form"] == "relationship"
                            && node["owner"]["node"] == canonical));
                }
                Err(error) => {
                    let outcome: Value = serde_json::from_slice(
                        &fsl_command::outcome_format::outcome_document_bytes(
                            &error.outcome_document(),
                        )
                        .unwrap(),
                    )
                    .unwrap();
                    assert!(!succeeds, "{canonical} must export {written}: {outcome}");
                    let [diagnostic] = outcome["diagnostics"].as_array().unwrap().as_slice() else {
                        panic!("one unknown source name: {outcome}");
                    };
                    assert_eq!(outcome["last_stage"], "S3", "{outcome}");
                    assert_eq!(diagnostic["code"], "missing_declaration", "{outcome}");
                    assert_eq!(diagnostic["cause"], "missing-name", "{outcome}");
                    assert_eq!(
                        diagnostic["locus"]["source"]["identity"], "test:protocol.fsl",
                        "{outcome}"
                    );
                    let start = program.find(&format!("M::{written}")).unwrap();
                    assert_eq!(diagnostic["locus"]["start"], start, "{outcome}");
                    assert_eq!(
                        diagnostic["locus"]["end"],
                        start + "M::".len() + written.len(),
                        "{outcome}"
                    );
                }
            }
        }
    }
}

/// The public command follows the channel-send `related by` recipe in
/// `fsl-analyze`'s `package_channel_send_related_premises_enforce_source_package_parity`.
#[test]
#[trace("FR-056-AC-5", "FR-218-AC-14", "FR-056-AC-76")]
fn canonical_relationship_selection_reaches_analyze_channel_correlation() {
    let declarations =
        "object Cell { v: Int[0, 3]; relationship owns: Cell [0, 2] inverse ownedBy [0, 2]; }\n\
        record Attempt { n: Int[0, 3]; }\npopulation cells: Cell;";
    let program = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "test/relationship-export";
protocol Flow using p over (k: M::Cell) on origin {
  role Planning on M::Cell;
  role Machining on M::Cell;
  relationship Owns = M::owns;
  channel Release from Planning to Machining carries M::Attempt
    ordering unordered delivery exactly-once-premise capacity 1 overflow block;
  run sequence Main {
    send Correlated via Release as (sent: M::Attempt) related by Owns (k, k) { sent.n = 0 };
  }
  finish Over as (closing: Boolean) { closing };
}
"#;
    for format in ["semantic-ir/2.0.0", "native-model-unit/1"] {
        let directory = tempfile::tempdir().unwrap();
        let compile = relationship_export_request(directory.path(), declarations, format);
        let compile: Value = serde_json::from_slice(&std::fs::read(compile).unwrap()).unwrap();
        std::fs::write(directory.path().join("protocol.fsl"), program).unwrap();
        let endpoint = json!({"population": "ix://test/relationship-export/cells", "key": "c"});
        let request = json!({"format": "native-analyze/1", "request": {
            "program": {"source": source("protocol.fsl")},
            "models": [compile["request"]["models"][0]],
            "documents": [{"file": "start.json"}],
            "subject": {
                "initial_states": [{"authority": "test", "identity": "start"}],
                "universes": [{"authority": "test", "identity": "start"}],
                "protocol": {"protocol": "Flow", "over": {"reference": endpoint}, "roles": {
                    "Planning": {"type": "model-binding", "selection": "test/relationship-export"},
                    "Machining": {"type": "model-binding", "selection": "test/relationship-export"}
                }}
            },
            "items": [{"claim": "Flow", "kind": "temporal-satisfaction", "temporal": {"item_kind": "deadlock-freedom"}}]
        }});
        let path = directory.path().join("analyze.json");
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        for (related, expected, exit) in [(true, "proved", 0), (false, "refuted", 10)] {
            let snapshot = json!({
                "format": "filament.state.snapshot/v1",
                "identity": {"authority": "test", "identity": "start"},
                "observation": "current", "anchor": {"kind": "initialization", "name": "start"},
                "model": {"identity": "test/relationship-export"},
                "populations": [{"population": "ix://test/relationship-export/cells", "complete": true,
                    "objects": [{"key": "c", "type": "ix://test/relationship-export/Cell", "fields": {"v": {"integer": "0"}}}]}],
                "relationships": [{"relationship": "ix://test/relationship-export/relationship/Cell-owns-Cell",
                    "complete": true, "instances": if related { vec![json!({"source": endpoint, "target": endpoint})] } else { Vec::new() }}]
            });
            std::fs::write(
                directory.path().join("start.json"),
                serde_json::to_vec(&snapshot).unwrap(),
            )
            .unwrap();
            let result = command::analyze(
                &path,
                &mut crate::negotiation::Fr290,
                &filament_exact::Cancel::new(),
            )
            .unwrap_or_else(|error| panic!("{format}/{related}: {error:?}"));
            let outcome = result.value.as_value();
            assert_eq!(result.exit_code, exit, "{format}/{related}: {outcome}");
            assert_eq!(
                outcome["items"][0]["record"]["result"], expected,
                "{format}/{related}: {outcome}"
            );
            if !related {
                assert_eq!(
                    outcome["items"][0]["counterexample"]["blocked"][0]["rest"]["node"],
                    "Main/Correlated",
                    "{outcome}"
                );
            }
        }
    }
}

#[test]
#[trace("TC-2998", "FR-710-AC-8")]
fn check_takes_a_model_unit_as_a_selection_and_as_its_source() {
    let directory = tempfile::tempdir().unwrap();
    let shop = directory.path().join("shop.fsl");
    std::fs::write(&shop, SHOP).unwrap();
    let rule = directory.path().join("rule.fsl");
    std::fs::write(&rule, program("example/shop")).unwrap();
    let inputs = CheckInputs {
        models: vec![("example/shop".to_owned(), shop.clone())],
        ..CheckInputs::default()
    };
    let checked = check_document(&command::check_outcome(&rule, &inputs));
    assert_eq!(checked["category"], "success", "{checked}");
    assert_eq!(checked["last_stage"], "S4", "{checked}");
    let document =
        crate::fixture_package_input([SHOP.as_bytes()]).expect("the compiled document");
    let document_bytes = package_document_bytes(&document, "example/shop");
    let document_path = directory.path().join("shop.semantic-ir.json");
    std::fs::write(&document_path, document_bytes).unwrap();
    let document_inputs = CheckInputs {
        models: vec![("example/shop".to_owned(), document_path)],
        ..CheckInputs::default()
    };
    let checked_document = check_document(&command::check_outcome(&rule, &document_inputs));
    assert_eq!(checked["category"], checked_document["category"]);
    assert_eq!(checked["diagnostics"], checked_document["diagnostics"]);
    assert_eq!(checked["last_stage"], checked_document["last_stage"]);

    let other_rule = directory.path().join("other-rule.fsl");
    std::fs::write(&other_rule, program("example/other")).unwrap();
    let other_inputs = CheckInputs {
        models: vec![("example/other".to_owned(), shop.clone())],
        ..CheckInputs::default()
    };
    let wrong_selection = check_document(&command::check_outcome(&other_rule, &other_inputs));
    assert_eq!(wrong_selection["category"], "refusal", "{wrong_selection}");
    assert_eq!(
        wrong_selection["diagnostics"][0]["code"], "invalid_model_binding",
        "{wrong_selection}"
    );
    assert_eq!(
        wrong_selection["diagnostics"][0]["cause"], "wrong-model-selection",
        "{wrong_selection}"
    );

    let alone = check_document(&command::check_outcome(&shop, &CheckInputs::default()));
    assert_eq!(alone["category"], "success", "{alone}");
    assert_eq!(alone["last_stage"], "I1", "{alone}");

    let ghost = directory.path().join("ghost.fsl");
    std::fs::write(&ghost, GHOST).unwrap();
    let refused = check_document(&command::check_outcome(&ghost, &CheckInputs::default()));
    assert_eq!(
        refused["diagnostics"][0]["code"], "missing_declaration",
        "{refused}"
    );
    assert_eq!(
        refused["diagnostics"][0]["cause"], "missing-name",
        "{refused}"
    );
    assert_eq!(refused["last_stage"], "I1", "{refused}");
    assert!(
        refused["diagnostics"][0]["locus"]["source"]["identity"]
            .as_str()
            .is_some_and(|identity| identity.ends_with("ghost.fsl")),
        "{refused}"
    );
}

#[test]
fn clause_request_honors_model_format_without_content_sniffing() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("program.fsl"),
        program("example/shop"),
    )
    .unwrap();
    for (format, file, reason) in format_cases(directory.path()) {
        let request = json!({
            "models": [{"format": format, "source": source(&file)}],
            "program": {"source": source("program.fsl")},
            "clause": {
                "selection": {"clause": {
                    "name": "Q", "observation": "current",
                    "self": {"population": "ix://example/shop/orders", "key": "order-1"},
                    "anchor": {"kind": "handler", "name": "validate"}
                }},
                "observations": {}
            }
        });
        let path = write_route_request(directory.path(), "clause.json", "native-run/1", request);
        let error = command::read_clause_run_request(&path)
            .err()
            .expect("the selected format must be enforced");
        assert_selected_model_format_refusal(&error, &file, reason);
    }
}

#[test]
fn analyze_package_request_honors_model_format_without_content_sniffing() {
    let directory = tempfile::tempdir().unwrap();
    let handoff = directory.path().join("handoff");
    std::fs::create_dir(&handoff).unwrap();
    std::fs::write(
        handoff.join("checked-package.json"),
        r#"{"contract_version":"filament.checked-package/v2"}"#,
    )
    .unwrap();
    for (format, file, reason) in format_cases(directory.path()) {
        let request = json!({
            "package": {"directory": "handoff"},
            "models": [{"format": format, "source": source(&file)}]
        });
        let path = write_route_request(
            directory.path(),
            "analyze.json",
            "native-analyze/1",
            request,
        );
        let error = command::prepare_analyze(&path, command::RunLimits::default())
            .err()
            .expect("the selected format must be enforced");
        assert_selected_model_format_refusal(&error, &file, reason);
    }
}

#[test]
fn package_run_request_honors_model_format_without_content_sniffing() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("package.json"),
        r#"{"contract_version":"filament.checked-package/v2"}"#,
    )
    .unwrap();
    for (format, file, reason) in format_cases(directory.path()) {
        let request = json!({
            "models": [{"format": format, "source": source(&file)}],
            "package": {"file": "package.json"},
            "call": {"function": "one", "arguments": []}
        });
        let path = write_route_request(
            directory.path(),
            "package-run.json",
            "native-run/1",
            request,
        );
        let error = command::prepare_run(&fsl_command::command::RunRequest {
            limits: command::RunLimits::default(),
            ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
        })
        .err()
        .expect("the selected format must be enforced");
        assert_selected_model_format_refusal(&error, &file, reason);
    }
}

#[test]
fn analyze_duplicate_domain_packages_keep_the_typed_conflict_refusal() {
    let directory = tempfile::tempdir().unwrap();
    let handoff = directory.path().join("handoff");
    std::fs::create_dir(&handoff).unwrap();
    std::fs::write(
        handoff.join("checked-package.json"),
        r#"{"contract_version":"filament.checked-package/v2"}"#,
    )
    .unwrap();
    let package = crate::fixture_package_input([SHOP.as_bytes()]).expect("the model compiles");
    let document = package_document_bytes(&package, "example/shop");
    std::fs::write(directory.path().join("first.json"), &document).unwrap();
    std::fs::write(directory.path().join("second.json"), &document).unwrap();
    let request = json!({
        "package": {"directory": "handoff"},
        "models": [
            {"format": "semantic-ir/2.0.0", "source": source("first.json")},
            {"format": "semantic-ir/2.0.0", "source": source("second.json")}
        ]
    });
    let path = write_route_request(
        directory.path(),
        "analyze.json",
        "native-analyze/1",
        request,
    );
    let error = command::prepare_analyze(&path, command::RunLimits::default())
        .err()
        .expect("duplicate selected package identities refuse");
    let outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
            .expect("typed package conflict outcome serializes"),
    )
    .expect("typed package conflict outcome is JSON");
    assert_eq!(outcome["last_stage"], "I1", "{outcome}");
    assert_eq!(
        outcome["diagnostics"][0]["code"], "invalid_package",
        "{outcome}"
    );
    assert_eq!(
        outcome["diagnostics"][0]["cause"], "conflicting-definition",
        "{outcome}"
    );
}

#[test]
#[trace("TC-2998", "FR-710-AC-9")]
fn a_compile_request_over_a_model_unit_writes_its_document() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let directory = tempfile::tempdir().unwrap();
    let output = json!({"package": "shop.semantic-ir.json"});
    let path = compile_request(
        directory.path(),
        &[("shop.fsl", SHOP)],
        "shop.fsl",
        Value::Null,
        &[("output", output)],
    );
    let outcome = command::compile(&fsl_command::command::CompileRequest::new(&path))
        .expect("the model unit compiles");
    let parsed = cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("agent-ix", "test:shop.fsl"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the model unit parses");
    let context = FixtureContext::new();
    let expected = compile_model_unit(
        &parsed,
        ModelNormalizationLimits::default(),
        context.bounds(),
        context.storage(),
    )
    .expect("the model unit compiles")
    .bytes()
    .to_vec();
    assert_eq!(outcome.package_bytes(), expected.as_slice());
    let outcome_document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(outcome.document()).unwrap(),
    )
    .unwrap();
    assert_eq!(outcome_document["last_stage"], "I1");
    assert_eq!(outcome_document["artifacts"], json!([]));
    assert_eq!(
        serde_json::from_slice::<Value>(outcome.package_bytes()).unwrap()["contractVersion"],
        "2.0.0"
    );
    assert_eq!(
        std::fs::read(directory.path().join("shop.semantic-ir.json")).unwrap(),
        expected
    );

    for (member, value) in [
        ("models", json!([])),
        ("libraries", json!([])),
        (
            "libraries",
            json!([{"identity": "test/geometry", "source": source("shop.fsl")}]),
        ),
        ("clocks", json!({})),
        (
            "handoff",
            json!({"directory": "handoff", "package_name": "shop"}),
        ),
        ("refinement_internals", json!({})),
        ("integer_division", json!("floor")),
    ] {
        let output_path = format!("refused-{member}.json");
        let path = compile_request(
            directory.path(),
            &[],
            "shop.fsl",
            Value::Null,
            &[(member, value), ("output", json!({"package": output_path}))],
        );
        let refused = refusal(
            &command::compile(&fsl_command::command::CompileRequest::new(&path))
                .err()
                .expect("refuses"),
        );
        assert_eq!(refused["code"], "invalid-request", "{member}: {refused}");
        assert!(refused.to_string().contains(member), "{refused}");
        assert!(!directory.path().join(output_path).exists());
    }
}

const GRAPH: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/graph\";
object Node { rank: Int[0, 9]; relationship next: Node [0, 1]; }
population nodes: Node;
";

/// `Forward` asks whether `self` reaches the node of rank 2, `Backward`
/// whether it reaches the node of rank 0.
const GRAPH_PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";
profile P = \"filament.model.complete/v1\";
model M = \"example/graph\";
invariant Forward using P on M::Node at current { exists(n in M::nodes : n.rank = 2 and reaches(self, n, next)) }
invariant Backward using P on M::Node at current { exists(n in M::nodes : n.rank = 0 and reaches(self, n, next)) }
";

/// The `nodes` snapshot of the compiled relationship: `a -> b -> c`, with
/// ranks 0, 1 and 2.
fn graph_snapshot() -> Value {
    let node = |key: &str, rank: &str| json!({"key": key, "type": "ix://example/graph/Node", "fields": {"rank": {"integer": rank}}});
    let end = |key: &str| json!({"population": "ix://example/graph/nodes", "key": key});
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:graph:current"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/graph"},
        "populations": [{
            "population": "ix://example/graph/nodes",
            "complete": true,
            "objects": [node("a", "0"), node("b", "1"), node("c", "2")],
        }],
        "relationships": [{
            "relationship": "ix://example/graph/relationship/Node-next-Node",
            "complete": true,
            "instances": [
                {"source": end("a"), "target": end("b")},
                {"source": end("b"), "target": end("c")},
            ],
        }],
    })
}

/// Runs the clause `name` over node `key`: whether it holds.
fn graph_clause_holds(directory: &Path, name: &str, key: &str) -> bool {
    std::fs::write(directory.join("graph.fsl"), GRAPH).unwrap();
    std::fs::write(directory.join("program.fsl"), GRAPH_PROGRAM).unwrap();
    std::fs::create_dir_all(directory.join("data")).unwrap();
    std::fs::write(
        directory.join("data/current.json"),
        serde_json::to_vec(&graph_snapshot()).unwrap(),
    )
    .unwrap();
    let request = json!({"format": "native-run/1", "request": {
        "models": [{"format": "native-model-unit/1", "source": source("graph.fsl")}],
        "clause": {
            "selection": {"clause": {"name": name, "observation": "current",
                "self": {"population": "ix://example/graph/nodes", "key": key},
                "anchor": {"kind": "handler", "name": "validate"}}},
            "observations": {"current": "data/current.json"}},
        "program": {"source": source("program.fsl")}}});
    let path = directory.join("graph-run.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let (exit, value) = match command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    )) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    };
    let holds =
        value["disposition"]["outcome"]["value"] == json!({"kind": "boolean", "value": true});
    assert_eq!(
        exit,
        if holds { 0 } else { 10 },
        "{name} over {key}: {value}"
    );
    assert!(
        holds
            || value["disposition"]["outcome"]["value"]
                == json!({"kind": "boolean", "value": false}),
        "{name} over {key}: {value}"
    );
    holds
}

#[test]
#[trace("TC-1942", "FR-710-AC-2")]
fn reaches_checks_and_evaluates_over_a_model_unit_relationship() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    assert!(graph_clause_holds(dir, "Forward", "a"), "a reaches c");
    assert!(graph_clause_holds(dir, "Forward", "b"), "b reaches c");
    assert!(
        !graph_clause_holds(dir, "Forward", "c"),
        "c reaches nothing"
    );
    assert!(
        !graph_clause_holds(dir, "Backward", "c"),
        "c does not reach a"
    );
    assert!(
        !graph_clause_holds(dir, "Backward", "b"),
        "b does not reach a"
    );
}

const INSTANCES: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/instances\";
abstract object Shape { }
object Circle extends Shape { }
population shapes: Shape;
";

const INSTANCES_PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";
profile P = \"filament.model.complete/v1\";
model M = \"example/instances\";
invariant Holds using P on M::Shape at current { true }
";

/// A snapshot of the `instances` model whose one shape object has the type
/// `shape_type`.
fn instances_snapshot(shape_type: &str) -> Value {
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:instances:current"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/instances"},
        "populations": [
            {"population": "ix://example/instances/shapes", "complete": true,
             "objects": [{"key": "s1", "type": shape_type, "fields": {}}]},
        ],
    })
}

/// Runs the `Holds` clause over shape `s1` of `snapshot` through `fsl run`:
/// the exit code and the result document.
fn run_instances(snapshot: &Value) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    std::fs::write(dir.join("instances.fsl"), INSTANCES).unwrap();
    std::fs::write(dir.join("program.fsl"), INSTANCES_PROGRAM).unwrap();
    std::fs::create_dir_all(dir.join("data")).unwrap();
    std::fs::write(
        dir.join("data/current.json"),
        serde_json::to_vec(snapshot).unwrap(),
    )
    .unwrap();
    let request = json!({"format": "native-run/1", "request": {
        "models": [{"format": "native-model-unit/1", "source": source("instances.fsl")}],
        "clause": {
            "selection": {"clause": {"name": "Holds", "observation": "current",
                "self": {"population": "ix://example/instances/shapes", "key": "s1"},
                "anchor": {"kind": "handler", "name": "validate"}}},
            "observations": {"current": "data/current.json"}},
        "program": {"source": source("program.fsl")}}});
    let path = dir.join("run.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    match command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    )) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (
            error.category().exit_code(),
            serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                    .unwrap(),
            )
            .unwrap(),
        ),
    }
}

/// FR-710-AC-13: the document marks `Shape` abstract and leaves `Circle`
/// with no `abstract` member.
#[test]
#[trace("FR-710-AC-13")]
fn an_abstract_object_is_marked_abstract_in_the_compiled_document() {
    let packages = crate::fixture_package_input([INSTANCES.as_bytes()])
        .expect("the instances model unit compiles");
    let document = packages
        .get("example/instances")
        .expect("the compiled document")
        .tree();
    let declaration = |identity: &str| {
        document["types"]
            .as_array()
            .expect("types")
            .iter()
            .find(|node| node["identity"] == identity)
            .unwrap_or_else(|| panic!("{identity} is declared: {document}"))
    };
    let shape = declaration("ix://example/instances/Shape");
    assert_eq!(shape["abstract"], json!(true), "{shape}");
    let circle = declaration("ix://example/instances/Circle");
    assert!(
        circle.get("abstract").is_none(),
        "a concrete object has no abstract member: {circle}"
    );
}

#[test]
#[trace("FR-710-AC-13")]
fn run_refuses_snapshot_instance_of_abstract_object() {
    let (exit, outcome) = run_instances(&instances_snapshot("ix://example/instances/Shape"));
    assert_eq!(exit, 20, "{outcome}");
    let refusal = &outcome["disposition"]["refusal"];
    assert_eq!(refusal["code"], "invalid_runtime_input", "{outcome}");
    assert_eq!(refusal["cause"], "abstract-instance", "{outcome}");

    let (exit, value) = run_instances(&instances_snapshot("ix://example/instances/Circle"));
    assert_eq!(exit, 0, "a concrete subtype instance admits: {value}");
}

#[test]
#[trace("FR-710-AC-16", "FR-366-AC-9", "FR-109-AC-2", "FR-652-AC-3")]
fn model_unit_object_invariant_selectable_by_name() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let model = "language \"ix:native\" edition \"1-draft\";\n\
        domain \"example/shop\";\n\
        object Order { total: Integer; invariant Bounded { self.total >= 0 }; }\n\
        population orders: Order;\n";
    std::fs::write(dir.join("shop.fsl"), model).unwrap();
    std::fs::write(dir.join("program.fsl"), program("example/shop")).unwrap();
    let mut snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:invariant:current"},
        "observation": "current", "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/shop"},
        "populations": [{"population": "ix://example/shop/orders", "complete": true,
            "objects": [{"key": "o1", "type": "ix://example/shop/Order",
                "fields": {"total": {"integer": "1"}}}]}],
    });
    let mut request = json!({
        "models": [{"format": "native-model-unit/1", "source": source("shop.fsl")}],
        "program": {"source": source("program.fsl")},
        "clause": {"observations": {"current": "current.json"}, "selection": {"clause": {
            "name": "I", "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "self": {"population": "ix://example/shop/orders", "key": "o1"}}}},
    });
    let execute = |request: &Value| {
        let path = write_route_request(dir, "run.json", "native-run/1", request.clone());
        command::run(&mut command::RunRequest::new(&path, &mut crate::negotiation::Fr290))
            .unwrap_or_else(|error| panic!("valid invariant request failed intake: {error}"))
    };
    std::fs::write(
        dir.join("current.json"),
        serde_json::to_vec(&snapshot).unwrap(),
    )
    .unwrap();
    let unit_clause = execute(&request);
    assert_eq!(unit_clause.exit_code, 0, "{:?}", unit_clause.value);
    assert_eq!(unit_clause.value.as_value()["disposition"]["truth"], true);

    let mut items_request = request.clone();
    items_request.as_object_mut().unwrap().remove("clause");
    items_request["items"] = json!({"observations": {"current": "current.json"},
        "selections": [{"value_invariants": {"snapshot": "current"}}]});
    for (total, exit, category) in [("1", 0, "success"), ("-1", 10, "violation")] {
        snapshot["populations"][0]["objects"][0]["fields"]["total"]["integer"] = json!(total);
        std::fs::write(
            dir.join("current.json"),
            serde_json::to_vec(&snapshot).unwrap(),
        )
        .unwrap();
        let result = execute(&items_request);
        let document = result.value.as_value();
        assert_eq!(result.exit_code, exit, "{document}");
        assert_eq!(document["category"], category, "{document}");
        let items = document["items"]
            .as_array()
            .expect("the supported route reports invariant items");
        assert_eq!(items.len(), 1, "{document}");
        let item = &items[0];
        assert_eq!(item["invariant"]["package"], "example/shop", "{item}");
        assert_eq!(
            item["invariant"]["node"], "ix://example/shop/Order/Bounded",
            "{item}"
        );
        assert_eq!(
            item["result"]["disposition"]["category"], category,
            "{item}"
        );
        assert_eq!(item["path"]["root"]["subject"]["tag"], "object", "{item}");
        assert_eq!(
            item["path"]["root"]["subject"]["object_identity"],
            snapshot["populations"][0]["objects"][0]["key"],
            "{item}"
        );
        assert_eq!(
            item["path"]["root"]["observation"], snapshot["identity"],
            "{item}"
        );
        assert_eq!(item["path"]["steps"], json!([]), "{item}");
    }
    snapshot["populations"][0]["objects"][0]["fields"]["total"]["integer"] = json!("1");
    std::fs::write(
        dir.join("current.json"),
        serde_json::to_vec(&snapshot).unwrap(),
    )
    .unwrap();
    for name in ["Bounded", "Absent"] {
        request["clause"]["selection"]["clause"]["name"] = json!(name);
        let named = execute(&request);
        let document = named.value.as_value();
        assert_eq!(named.exit_code, 20, "{document}");
        let disposition = &document["disposition"];
        assert_eq!(disposition["stage"], "select", "{document}");
        assert_eq!(
            disposition["refusal"]["code"], "missing_declaration",
            "{document}"
        );
        assert_eq!(
            disposition["refusal"]["cause"], "missing-name",
            "{document}"
        );
        assert_eq!(disposition["refusal"]["fields"]["name"], name, "{document}");
        let message = disposition["refusal"]["message"]
            .as_str()
            .expect("the refusal explains the selection rule");
        assert!(message.contains("only unit state clauses"), "{message}");
        assert!(message.contains("FR-366"), "{message}");
        assert!(message.contains("items.selections"), "{message}");
        assert!(
            message.contains(r#"{"value_invariants":{"snapshot":"current"}}"#),
            "{message}"
        );
    }
}

#[test]
#[trace("FR-026-AC-5", "FR-710-AC-7", "FR-710-AC-14")]
fn model_unit_file_with_parent_segment_inside_root() {
    const CHILD_REQUEST: &str = "FSL_TEST_MODEL_UNIT_PARENT_REQUEST";
    if let Some(path) = std::env::var_os(CHILD_REQUEST) {
        let result = command::run(&mut command::RunRequest::new(
            Path::new(&path),
            &mut crate::negotiation::Fr290,
        ))
        .expect("the parent-relative model runs from the child's working directory");
        assert_eq!(result.exit_code, 0, "{:?}", result.value);
        println!("model-unit-child {}", result.value.as_value());
        return;
    }
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    std::fs::create_dir(dir.join("sub")).unwrap();
    let native_entry = json!([{"format": "native-model-unit/1", "source": source("shop.fsl")}]);
    let path = run_request(
        dir,
        &[
            ("shop.fsl", SHOP),
            ("program.fsl", &program("example/shop")),
        ],
        "program.fsl",
        native_entry.clone(),
    );
    let ordinary = command::run(&mut command::RunRequest::new(&path, &mut crate::negotiation::Fr290))
        .expect("the ordinary-path native model runs");
    assert_eq!(ordinary.exit_code, 0, "{:?}", ordinary.value);
    let expected = ordinary.value.as_value().clone();

    let model_source = fsl_cst::diagnostic::read_source(
        SourceIdentity::new("agent-ix", "test:shop.fsl"),
        "shop.fsl",
        SHOP.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .unwrap();
    let packages =
        crate::fixture_package_input_from_sources([("example/shop", &model_source)]).unwrap();
    std::fs::write(
        dir.join("shop.semantic-ir.json"),
        package_document_bytes(&packages, "example/shop"),
    )
    .unwrap();
    let path = run_request(
        dir,
        &[],
        "program.fsl",
        json!([{"format": "semantic-ir/2.0.0", "source": source("shop.semantic-ir.json")}]),
    );
    let document = command::run(&mut command::RunRequest::new(&path, &mut crate::negotiation::Fr290))
        .expect("the compiled-document control runs");
    assert_eq!(document.exit_code, 0, "{:?}", document.value);
    assert_eq!(document.value.as_value(), &expected);

    let mut parent_entry = native_entry;
    parent_entry[0]["source"]["file"] = json!("sub/../shop.fsl");
    let path = run_request(dir, &[], "program.fsl", parent_entry);
    let result = command::run(&mut command::RunRequest::new(&path, &mut crate::negotiation::Fr290));
    let sources = match &result {
        Ok(result) => result.sources(),
        Err(error) => error.sources(),
    };
    let authored = sources
        .as_slice()
        .iter()
        .find(|source| source.identity() == model_source.identity())
        .expect("the offered model source identity survives intake");
    assert_eq!(authored.path(), "sub/../shop.fsl");
    assert_eq!(authored.text(), SHOP);
    let parent = result.unwrap_or_else(|error| {
        panic!(
            "FR-026-AC-5 admits the parent-relative model file: {}",
            String::from_utf8(
                fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document(),)
                    .unwrap(),
            )
            .unwrap()
        )
    });
    assert_eq!(parent.exit_code, 0, "{:?}", parent.value);
    assert_eq!(parent.value.as_value(), &expected);
    let mut child_results = Vec::new();
    for cwd in [dir, dir.join("sub").as_path()] {
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .args([
                "model_unit_request::model_unit_file_with_parent_segment_inside_root",
                "--exact",
                "--nocapture",
                "--test-threads=4",
            ])
            .env(CHILD_REQUEST, &path)
            .current_dir(cwd)
            .output()
            .unwrap();
        assert!(output.status.success(), "{output:?}");
        let stdout = String::from_utf8(output.stdout).unwrap();
        child_results.push(
            stdout
                .lines()
                .find_map(|line| line.split_once("model-unit-child ").map(|(_, value)| value))
                .expect("the child reports its actual run result")
                .to_owned(),
        );
    }
    assert_eq!(child_results[0], child_results[1]);
    assert_eq!(
        serde_json::from_str::<Value>(&child_results[0]).unwrap(),
        expected
    );
    let absolute_path = dir.join("shop.fsl");
    let mut absolute_source = source("shop.fsl");
    absolute_source["file"] = json!(absolute_path);
    let path = run_request(
        dir,
        &[],
        "program.fsl",
        json!([{
            "format": "native-model-unit/1", "source": absolute_source,
        }]),
    );
    let absolute = command::run(&mut command::RunRequest::new(&path, &mut crate::negotiation::Fr290))
        .expect("FR-026-AC-5 also admits absolute model file operands");
    assert_eq!(absolute.exit_code, 0, "{:?}", absolute.value);
    assert_eq!(absolute.value.as_value(), &expected);
    let authored = absolute
        .sources()
        .as_slice()
        .iter()
        .find(|source| source.identity() == model_source.identity())
        .unwrap();
    assert_eq!(Path::new(authored.path()), absolute_path);
    assert_eq!(authored.text(), SHOP);
}

#[test]
#[trace("FR-710-AC-14", "FR-026-AC-5")]
fn model_unit_locator_aliases_keep_equal_bytes_and_authored_paths() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path().join("request");
    std::fs::create_dir_all(dir.join("models")).unwrap();
    std::fs::create_dir(dir.join("sub")).unwrap();
    std::fs::write(dir.join("models/shop.fsl"), SHOP).unwrap();
    std::fs::write(directory.path().join("x.fsl"), SHOP).unwrap();
    std::fs::write(dir.join("program.fsl"), program("example/shop")).unwrap();
    let parser = fsl_cst::ParserContext::new();
    let mut compilations = Vec::new();
    let mut outcomes = Vec::new();
    for locator in ["models/shop.fsl", "sub/../models/shop.fsl", "../x.fsl"] {
        // The offered labels are fixed independently of the file operand.
        let mut selected = source("shop.fsl");
        selected["file"] = json!(locator);
        let path = run_request(
            &dir,
            &[],
            "program.fsl",
            json!([{
                "format": "native-model-unit/1", "source": selected,
            }]),
        );
        let result = command::run(&mut command::RunRequest::new(&path, &mut crate::negotiation::Fr290))
            .expect("the request layer admits the local model operand");
        assert_eq!(result.exit_code, 0, "{:?}", result.value);
        let source = result
            .sources()
            .as_slice()
            .iter()
            .find(|source| source.identity() == &SourceIdentity::new("agent-ix", "test:shop.fsl"))
            .expect("the offered labels identify the retained model source");
        assert_eq!(source.path(), locator);
        assert_eq!(source.text(), SHOP);
        let parsed =
            fsl_forms::cst::parse_source(&parser, source.clone(), fsl_cst::SyntaxLimits::default())
                .unwrap();
        let context = FixtureContext::new();
        let compiled = compile_model_unit(
            &parsed,
            ModelNormalizationLimits::default(),
            context.bounds(),
            context.storage(),
        )
        .expect("the model unit compiles");
        assert_eq!(compiled.identity(), "example/shop");
        compilations.push(compiled.bytes().to_vec());
        outcomes.push(result.value.as_value().clone());
    }
    assert_eq!(
        compilations[0], compilations[1],
        "two locators of the same file have one projected origin path"
    );
    assert_eq!(outcomes[0], outcomes[1]);
    assert_eq!(
        outcomes[0], outcomes[2],
        "a leading parent remains a permitted request operand"
    );
}

#[test]
#[trace("FR-710-AC-15")]
fn model_unit_operation_bounded_int_parameter() {
    let directory = tempfile::tempdir().unwrap();
    let dir = directory.path();
    let model = "language \"ix:native\" edition \"1-draft\";\n\
        domain \"example/shop\";\n\
        object Order {\n\
          total: Integer;\n\
          operation set(n: Int[0,9]) modifies self.total;\n\
          operation get(): Int[0,9];\n\
        }\n\
        population orders: Order;\n";
    let program = format!(
        "{}pre Before using P on M::Order::set {{ n >= 0 }}\n",
        program("example/shop")
    );
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:bounded:pre"},
        "observation": "pre", "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/shop"},
        "populations": [{"population": "ix://example/shop/orders", "complete": true,
            "objects": [{"key": "o1", "type": "ix://example/shop/Order",
                "fields": {"total": {"integer": "0"}}}]}],
    });
    std::fs::write(dir.join("pre.json"), serde_json::to_vec(&snapshot).unwrap()).unwrap();
    std::fs::write(dir.join("program.fsl"), program).unwrap();
    let mut request = json!({
        "models": [{"format": "native-model-unit/1", "source": source("shop.fsl")}],
        "program": {"source": source("program.fsl")},
        "clause": {"observations": {"pre": "pre.json"}, "selection": {"clause": {
            "name": "Before", "observation": "pre", "parameters": {"n": {"integer": "4"}},
            "self": {"population": "ix://example/shop/orders", "key": "o1"}}}},
    });
    let execute = |request: &Value| {
        let path = write_route_request(dir, "run.json", "native-run/1", request.clone());
        command::run(&mut command::RunRequest::new(&path, &mut crate::negotiation::Fr290)).unwrap_or_else(
            |error| {
                panic!(
                    "bounded-operation run refused: {}",
                    String::from_utf8(
                        fsl_command::outcome_format::outcome_document_bytes(
                            &error.outcome_document(),
                        )
                        .unwrap(),
                    )
                    .unwrap()
                )
            },
        )
    };
    std::fs::write(dir.join("shop.fsl"), model.replace("Int[0,9]", "Integer")).unwrap();
    let unbounded = execute(&request);
    assert_eq!(unbounded.exit_code, 0, "{:?}", unbounded.value);
    assert_eq!(unbounded.value.as_value()["disposition"]["truth"], true);

    std::fs::write(dir.join("shop.fsl"), model).unwrap();
    let bounded = execute(&request);
    assert_eq!(bounded.exit_code, 0, "{:?}", bounded.value);
    assert_eq!(bounded.value.as_value()["disposition"]["truth"], true);
    let parser = fsl_cst::ParserContext::new();
    let parsed = fsl_forms::cst::parse(
        &parser,
        SourceIdentity::new("agent-ix", "test:shop.fsl"),
        "shop.fsl",
        model.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap();
    let compile = || {
        let context = FixtureContext::new();
        compile_model_unit(
            &parsed,
            ModelNormalizationLimits::default(),
            context.bounds(),
            context.storage(),
        )
        .expect("the model unit compiles")
    };
    let compiled = compile();
    assert_eq!(
        compiled.bytes(),
        compile().bytes()
    );
    let document: Value = serde_json::from_slice(compiled.bytes()).unwrap();
    let types = document["types"].as_array().unwrap();
    let order = types
        .iter()
        .find(|node| node["identity"] == "ix://example/shop/Order")
        .unwrap();
    assert_eq!(
        order["operations"][0]["params"][0]["typeRef"],
        "ix://example/shop/OrderSetParameterN"
    );
    assert_eq!(
        order["operations"][1]["returns"]["typeRef"],
        "ix://example/shop/OrderGetResult"
    );
    for (identity, start) in [
        (
            "ix://example/shop/OrderSetParameterN",
            model.find("Int[0,9]").unwrap(),
        ),
        (
            "ix://example/shop/OrderGetResult",
            model.rfind("Int[0,9]").unwrap(),
        ),
    ] {
        let scalar = types
            .iter()
            .find(|node| node["identity"] == identity)
            .unwrap();
        assert_eq!(scalar["scalar"], "integer", "{scalar}");
        let constraints = scalar["constraints"].as_array().unwrap();
        assert_eq!(constraints.len(), 2, "{scalar}");
        for (constraint, keyword, value) in
            [(&constraints[0], "min", "0"), (&constraints[1], "max", "9")]
        {
            assert_eq!(constraint["keyword"], keyword, "{constraint}");
            assert_eq!(constraint["operands"]["value"], value, "{constraint}");
            assert_eq!(constraint["origin"], scalar["origin"]);
        }
        let at = parsed
            .source()
            .locate(fsl_foundation::Span {
                start,
                end: start + "Int[0,9]".len(),
            })
            .unwrap();
        assert_eq!(
            scalar["origin"]["source"]["sourceIdentity"],
            "ix://agent-ix/test:shop.fsl"
        );
        assert_eq!(scalar["origin"]["source"]["startLine"], at.start.line);
        assert_eq!(scalar["origin"]["source"]["startColumn"], at.start.column);
        assert_eq!(scalar["origin"]["source"]["endLine"], at.end.line);
        assert_eq!(scalar["origin"]["source"]["endColumn"], at.end.column);
    }
    std::fs::write(dir.join("shop.semantic-ir.json"), compiled.bytes()).unwrap();
    request["models"] =
        json!([{"format": "semantic-ir/2.0.0", "source": source("shop.semantic-ir.json")}]);
    let from_document = execute(&request);
    assert_eq!(from_document.value.as_value(), bounded.value.as_value());
    for format in ["native-model-unit/1", "semantic-ir/2.0.0"] {
        request["models"] = json!([{"format": format, "source": source(if format == "native-model-unit/1" { "shop.fsl" } else { "shop.semantic-ir.json" })}]);
        request["clause"]["selection"]["clause"]["parameters"]["n"]["integer"] = json!("10");
        let refused = execute(&request);
        assert_eq!(refused.exit_code, 20, "{:?}", refused.value);
        let disposition = &refused.value.as_value()["disposition"];
        assert_eq!(disposition["stage"], "admit", "{disposition}");
        assert_eq!(
            disposition["refusal"]["code"], "invalid_runtime_input",
            "{disposition}"
        );
        assert_eq!(
            disposition["refusal"]["cause"], "invalid-value",
            "{disposition}"
        );
    }
    for (name, parameter) in [("OrderSetParameterN", true), ("OrderGetResult", false)] {
        for declaration in [
            format!("object {name} {{}}"),
            format!("population {name}: Order;"),
        ] {
            for before in [true, false] {
                let collision = if before {
                    model.replacen("object Order", &format!("{declaration}\nobject Order"), 1)
                } else {
                    format!("{model}\n{declaration}\n")
                };
                let inline = if parameter {
                    collision.find("Int[0,9]").unwrap()
                } else {
                    collision.rfind("Int[0,9]").unwrap()
                };
                let parsed = fsl_forms::cst::parse(
                    &parser,
                    SourceIdentity::new("agent-ix", "test:shop.fsl"),
                    "shop.fsl",
                    collision.as_bytes(),
                    fsl_cst::SyntaxLimits::default(),
                )
                .unwrap();
                let context = FixtureContext::new();
                let failure = fsl_model_intake::compile_model_unit_with_causes(
                    &parsed,
                    ModelNormalizationLimits::default(),
                    context.bounds(),
                    context.storage(),
                )
                .expect_err("generated types cannot collide with authored declarations");
                let CompileFailure::Diagnostics(errors) = failure else {
                    panic!("expected a model diagnostic, got {failure:?}");
                };
                assert_eq!(errors.len(), 1, "{errors:?}");
                assert_eq!(errors[0].code, CompleteCode::AmbiguousDeclaration);
                assert_eq!(errors[0].cause(), CompleteCause::AmbiguousName);
                assert_eq!(
                    errors[0].byte_span(),
                    Some(fsl_foundation::Span {
                        start: inline,
                        end: inline + "Int[0,9]".len()
                    })
                );
            }
        }
    }
}

/// `check` over a unit selecting `example/shop` with `rules`, with `model` as
/// that model unit.
fn check_against_model_unit(model: &str, rules: &str) -> Value {
    let directory = tempfile::tempdir().unwrap();
    let shop = directory.path().join("shop.fsl");
    std::fs::write(&shop, model).unwrap();
    let rule = directory.path().join("rule.fsl");
    std::fs::write(
        &rule,
        format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile P = \"filament.model.complete/v1\";\n\
             model M = \"example/shop\";\n{rules}"
        ),
    )
    .unwrap();
    let inputs = CheckInputs {
        models: vec![("example/shop".to_owned(), shop)],
        ..CheckInputs::default()
    };
    check_document(&command::check_outcome(&rule, &inputs))
}

/// `check` over `model` itself.
fn check_model_unit(model: &str) -> Value {
    let directory = tempfile::tempdir().unwrap();
    let shop = directory.path().join("shop.fsl");
    std::fs::write(&shop, model).unwrap();
    check_document(&command::check_outcome(&shop, &CheckInputs::default()))
}

#[test]
#[trace("TC-1942", "FR-710-AC-18")]
fn a_model_unit_opening_with_a_comment_is_a_model_unit() {
    let rules = "invariant I using P on M::Order at current { self.total >= 0 }\n";
    for opening in ["// the shop\n", "\n\n"] {
        let model = format!("{opening}{SHOP}");
        let alone = check_model_unit(&model);
        assert_eq!(alone["category"], "success", "{alone}");
        assert_eq!(alone["last_stage"], "I1", "{alone}");
        let selected = check_against_model_unit(&model, rules);
        assert_eq!(selected["category"], "success", "{selected}");

        let directory = tempfile::tempdir().unwrap();
        let path = compile_request(
            directory.path(),
            &[
                ("shop.fsl", &model),
                ("program.fsl", &program("example/shop")),
            ],
            "program.fsl",
            json!([{"format": "native-model-unit/1", "source": source("shop.fsl")}]),
            &[],
        );
        command::compile(&fsl_command::command::CompileRequest::new(&path))
            .expect("the commented model unit compiles");
    }
}

#[test]
#[trace("TC-1942", "FR-710-AC-17")]
fn a_domain_without_the_owner_name_form_is_refused_at_the_unit() {
    for domain in ["acme/shop/orders", "shop", "Acme/shop", "acme/"] {
        let model = format!(
            "language \"ix:native\" edition \"1-draft\";\ndomain \"{domain}\";\n\
             object Order {{ total: Int[0, 9]; }}\npopulation orders: Order;\n"
        );
        let refused = check_model_unit(&model);
        let diagnostic = &refused["diagnostics"][0];
        assert_eq!(diagnostic["code"], "invalid_model_binding", "{refused}");
        assert_eq!(diagnostic["cause"], "malformed-declaration", "{refused}");
        assert!(
            diagnostic["message"]
                .as_str()
                .is_some_and(|message| message.contains("<owner>/<name>")),
            "{refused}"
        );
        let start = model.find(&format!("\"{domain}\"")).unwrap();
        assert_eq!(diagnostic["locus"]["start"], start, "{refused}");
    }
}

#[test]
#[trace("TC-1942", "FR-710-AC-19")]
fn an_enum_case_in_a_model_clause_is_written_through_the_owner_namespace() {
    let unit = |case: &str, namespace: &str| {
        format!(
            "language \"ix:native\" edition \"1-draft\";\ndomain \"example/shop\";\n\
             enum E {{ A, B }}\n\
             object Order {{ e: E; operation f() modifies self.e {{ pre p {{ self.e = {case} }}; }} }}\n\
             {namespace}population orders: Order;\n"
        )
    };
    let listed = "namespace N { members Order; }\n";
    let accepted = check_against_model_unit(&unit("N::E::A", listed), "");
    assert_eq!(accepted["category"], "success", "{accepted}");

    for (namespace, spelling) in [(listed, "`N::E::A`"), ("", "`N::E::A`")] {
        let refused = check_against_model_unit(&unit("E::A", namespace), "");
        let diagnostic = &refused["diagnostics"][0];
        assert_eq!(diagnostic["code"], "missing_declaration", "{refused}");
        assert_eq!(diagnostic["cause"], "missing-name", "{refused}");
        let message = diagnostic["message"].as_str().expect("a message");
        assert!(message.contains(spelling), "{refused}");
    }
}

#[test]
#[trace("TC-1942", "FR-710-AC-20")]
fn a_reserved_word_names_a_model_field_or_operation() {
    let model = "language \"ix:native\" edition \"1-draft\";\ndomain \"example/shop\";\n\
         enum Kind { A, B }\n\
         object Order {\n\
           role: Kind;\n\
           operation release() modifies self.role;\n\
           operation send();\n\
           operation clock();\n\
         }\n\
         namespace N { members Order; }\n\
         population orders: Order;\n";
    let checked = check_against_model_unit(
        model,
        "invariant I using P on M::Order at current { self.role = M::Kind::A }\n\
         pre R using P on M::Order::release { self.role = M::Kind::A }\n\
         pre S using P on M::Order::send { self.role = M::Kind::A }\n\
         pre C using P on M::Order::clock { self.role = M::Kind::A }\n",
    );
    assert_eq!(checked["category"], "success", "{checked}");
}
