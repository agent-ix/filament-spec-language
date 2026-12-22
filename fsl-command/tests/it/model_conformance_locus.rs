// SPDX-License-Identifier: AGPL-3.0-or-later
//! Imported model-conformance origins survive both public result projections.

use fsl_command::command::{self, RunCause};
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{CompileRefusal, NativeRunLimits};
use fsl_semantics::check::CheckCause;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const MODEL: &str = "language \"ix:native\" edition \"1-draft\";\n\
domain \"conformance/inheritance\";\n\
object Base { items: Integer [0,3]; }\n\
object Child extends Base { few: Boolean [0,2] subsets items; }\n\
population members: Base;\n";
const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
profile v = \"filament.model.complete/v1\";\n\
model M = \"conformance/inheritance\";\n\
function f using v(p: Population<M::Base>[1]): Boolean pure { size(allInstances<M::Base>(p)) = 1 }\n";

fn source(file: &str, identity: &str) -> Value {
    json!({"authority":"agent-ix", "identity":identity, "file":file,
        "document":identity.replace('/', "-"), "formal_revision":1})
}

fn model_document(text: &str) -> Value {
    let source = fsl_cst::diagnostic::read_source(
        SourceIdentity::new("agent-ix", "conformance/inheritance-model"),
        "type-027-refusal-model.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .unwrap();
    let context = fsl_replay_base::test_support::FixtureContext::new();
    let packages = fsl_model_intake::package_input_from_sources(
        [("conformance/inheritance", &source)],
        context.bounds(),
        context.storage(),
    )
    .expect("the conformance model source compiles");
    packages
        .get("conformance/inheritance")
        .expect("the compiled package is present")
        .tree()
        .clone()
}

fn field<'a>(document: &'a mut Value, name: &str) -> &'a mut Value {
    document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter_map(|ty| ty.get_mut("fields").and_then(Value::as_array_mut))
        .flatten()
        .find(|field| field["name"] == name)
        .unwrap()
}

fn origin(file: &str, line: u64) -> Value {
    json!({"source":{"sourceIdentity":"ix://agent-ix/conformance/Inheritance_Model",
        "path":file, "startLine":line, "startColumn":29}})
}

fn locus(origin: &Value) -> Value {
    let source = &origin["source"];
    let start = json!({"line":source["startLine"], "column":source["startColumn"]});
    let end = if source.get("endLine").is_some() && source.get("endColumn").is_some() {
        json!({"line":source["endLine"], "column":source["endColumn"]})
    } else {
        start.clone()
    };
    json!({"kind":"located", "file":source["path"], "sourceIdentity":source["sourceIdentity"],
        "span":{"start":start,"end":end}})
}

fn refusals(model: &Value, native_model: bool, label: &str) -> Vec<(Value, Value)> {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("type-027-refusal-model.native"),
        MODEL,
    )
    .unwrap();
    std::fs::write(
        directory.path().join("model.json"),
        serde_json::to_vec(model).unwrap(),
    )
    .unwrap();
    std::fs::write(directory.path().join("program.native"), PROGRAM).unwrap();
    [false, true].into_iter().map(|running| {
        let model_source = if native_model {
            source("type-027-refusal-model.native", "conformance/inheritance-model")
        } else { source("model.json", "document/model") };
        let mut request = json!({"format": if running { "native-run/1" } else { "native-compile/1" },
            "request":{"models":[{"format":if native_model { "native-model-unit/1" } else { "semantic-ir/2.0.0" }, "source":model_source}],
                "program":{"source":source("program.native", label)}}});
        if running { request["request"]["call"] = json!({"function":"f","arguments":[]}); }
        let path = directory.path().join("request.json");
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        let failure = if running {
            command::run(&mut fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)).map(|_| ()).unwrap_err()
        } else { command::compile(&fsl_command::command::CompileRequest::new(&path)).map(|_| ()).unwrap_err() };
        assert_eq!(failure.category().exit_code(),20,"{failure}");
        let native = failure.value().unwrap();
        assert_eq!(native["stage"],"check","{native}");
        assert_eq!(native["code"],"ill_typed","{native}");
        assert_eq!(native["cause"],"subsetting-type","{native}");
        let bytes = fsl_command::outcome_format::outcome_document_bytes(&failure.outcome_document()).unwrap();
        let canonical: Value = serde_json::from_slice(&bytes).unwrap();
        let diagnostics = fsl_replay::read_outcome_diagnostics(&bytes,NativeRunLimits::UNBOUNDED).unwrap();
        assert_eq!(diagnostics.len(),canonical["diagnostics"].as_array().unwrap().len());
        assert!(matches!(fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&native).unwrap()).unwrap(),
            fsl_replay::spine::NativeRunResult::CommandError(_)));
        let RunCause::Spine(failure) = &failure.cause else { panic!("model conformance refuses compilation") };
        let CompileRefusal::Check { refusals } = &failure.refusal else {
            panic!("the real checker retains each conformance cause")
        };
        let counterpart = CompileRefusal::Check {
            // Only the first refusal keeps its region: imported origins, not
            // regions, decide the projected diagnostics.
            refusals: fsl_replay::spine::CheckRefusals::new(
                refusals.iter().enumerate().map(|(index, located)| {
                    (
                        located.refusal.clone(),
                        (index == 0)
                            .then(|| refusals.first_region().cloned())
                            .flatten(),
                    )
                }),
            )
            .expect("a check refusal is never empty"),
        };
        for refusal in refusals.iter() {
            let CheckCause::ModelConformance(failure) = &*refusal.cause else {
                panic!("each retained cause is model conformance")
            };
            assert!(failure.member.node.contains("few"),"{failure:?}");
            assert!(failure.parent.node.contains("items"),"{failure:?}");
        }
        assert_eq!(counterpart.outcome_diagnostics(),failure.refusal.outcome_diagnostics(),
            "a rebuilt check carrier projects the same imported origins");
        (native,canonical)
    }).collect()
}

fn assert_projection(native: &Value, canonical: &Value, expected: &[Value]) {
    let diagnostics = canonical["diagnostics"].as_array().unwrap();
    assert_eq!(diagnostics.len(), expected.len(), "{canonical}");
    for (diagnostic, expected) in diagnostics.iter().zip(expected) {
        assert_eq!(diagnostic["locus"], *expected, "{canonical}");
        assert_eq!(diagnostic["cause"], "subsetting-type", "{diagnostic}");
    }
    let expected = &expected[0];
    let details = if expected.is_null() {
        json!({})
    } else {
        json!({"path":expected["file"],"sourceIdentity":expected["sourceIdentity"],"span":expected["span"]})
    };
    assert_eq!(
        native["details"], details,
        "the command details belong to the first cause: {native}"
    );
}

#[test]
#[trace("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4", "FR-267-AC-33")]
fn native_subsetting_refusal_retains_the_offending_model_point() {
    let expected = json!({"kind":"located","file":"type-027-refusal-model.native",
        "sourceIdentity":"ix://agent-ix/conformance/inheritance-model",
        "span":{"start":{"line":4,"column":29},"end":{"line":4,"column":29}}});
    for label in ["program-A", "program-B"] {
        for (native, canonical) in refusals(&model_document(MODEL), true, label) {
            assert_projection(&native, &canonical, std::slice::from_ref(&expected));
        }
    }
}

#[test]
#[trace("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4", "FR-267-AC-33")]
fn imported_subsetting_ranges_and_missing_origins_do_not_borrow_parent_or_program() {
    let point = origin("offending.model", 17);
    let mut complete = point.clone();
    complete["source"]["endLine"] = json!(21);
    complete["source"]["endColumn"] = json!(14);
    let mut partial = complete.clone();
    partial["source"]
        .as_object_mut()
        .unwrap()
        .remove("endColumn");
    let mut distinct = complete.clone();
    distinct["source"]["sourceIdentity"] = json!("ix://agent-ix/conformance/inheritance_model");
    let missing = json!({"generated":{"generatorIdentity":"ix://agent-ix/generated-member",
        "generatorVersion":"1.0.0","inputIdentities":["ix://agent-ix/conformance/inheritance-model"]}});
    for original in [point, complete, partial, distinct, missing] {
        let expected = if original.get("source").is_some() {
            locus(&original)
        } else {
            Value::Null
        };
        let mut model = model_document(MODEL);
        field(&mut model, "few")["origin"] = original;
        field(&mut model, "items")["origin"] = origin("parent-must-not-win.model", 99);
        for label in ["program-A", "program-B"] {
            for (native, canonical) in refusals(&model, false, label) {
                assert_projection(&native, &canonical, std::slice::from_ref(&expected));
            }
        }
    }
}

#[test]
#[trace("FSpec-FR-151-AC-9", "FSpec-FR-047-AC-4", "FR-267-AC-33")]
fn each_imported_subsetting_diagnostic_keeps_its_member_and_first_details() {
    let mut model = model_document(&MODEL.replace(
        "few: Boolean [0,2] subsets items;",
        "few: Boolean [0,2] subsets items; few2: Boolean [0,2] subsets items;",
    ));
    let first = origin("first.model", 17);
    let second = origin("second.model", 31);
    field(&mut model, "few")["origin"] = first.clone();
    field(&mut model, "few2")["origin"] = second.clone();
    for missing_first in [false, true] {
        if missing_first {
            field(&mut model, "few")["origin"] = json!({"generated":{
                "generatorIdentity":"ix://agent-ix/generated-member","generatorVersion":"1.0.0",
                "inputIdentities":["ix://agent-ix/conformance/inheritance-model"]}});
        }
        let expected = [
            if missing_first {
                Value::Null
            } else {
                locus(&first)
            },
            locus(&second),
        ];
        for (native, canonical) in refusals(&model, false, "program-with-native-labels") {
            assert_projection(&native, &canonical, &expected);
        }
    }
}
