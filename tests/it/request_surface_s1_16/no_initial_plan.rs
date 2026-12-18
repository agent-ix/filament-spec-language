// SPDX-License-Identifier: AGPL-3.0-or-later
//! The exact no-initial verification-plan request and its universe authority.
use super::*;

fn fixture(unbounded: bool) -> tempfile::TempDir {
    let directory = tempfile::tempdir().unwrap();
    // `value` is a reserved declaration spelling in native model syntax;
    // this request consumes the Semantic IR fixture named by TC-3018.
    let identity = |name: &str| format!("ix://test/no-initial/{name}");
    let origin = |node: &str| json!({"generated":{"generatorIdentity":node,"generatorVersion":"1.0.0","inputIdentities":[node]}});
    let declaration = |name: &str, kind: &str| {
        let node = identity(name);
        json!({"identity":node,"displayName":name,"kind":{"module":"test/no-initial","name":kind},"roles":[],"origin":origin(&node),"constraints":[],"extensions":[],"unknownPolicy":"reject"})
    };
    let mut bit = declaration("Bit", "value_type");
    bit["scalar"] = json!("integer");
    let constraints: Vec<_> = (0..=1).map(|value| {
        let keyword = if value == 0 { "min" } else { "max" };
        json!({"identity":identity(&format!("Bit/{keyword}")),"keyword":keyword,"operands":{"value":value.to_string()},"appliesTo":"ix://filament/native/Integer","diagnosticCode":format!("bound.{keyword}"),"origin":origin(&identity("Bit"))})
    }).collect();
    bit["constraints"] = json!(constraints);
    let mut cell = declaration("Cell", "object_type");
    cell["supertypes"] = json!([]);
    cell["fields"] = json!([{"identity":identity("Cell/value"),"name":"value","typeRef":identity("Bit"),"presence":"required","nullable":false,"defaultKind":"none","multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":true},"origin":origin(&identity("Cell/value"))}]);
    cell["operations"] = json!([]);
    let population = |name: &str, member: &str| json!({"identity":identity(name),"displayName":name,"kind":{"module":"test/no-initial","name":"population"},"members":[identity(member)],"extent":"closed","origin":origin(&identity(name))});
    let mut declarations = vec![population("cells", "Cell")];
    let mut types = vec![bit, cell];
    if unbounded {
        let mut other = declaration("UnboundedCell", "object_type");
        other["supertypes"] = json!([]);
        other["fields"] = json!([{"identity":identity("UnboundedCell/value"),"name":"value","typeRef":identity("Bit"),"presence":"required","nullable":false,"defaultKind":"none","multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":true},"origin":origin(&identity("UnboundedCell/value"))}]);
        other["operations"] = json!([]);
        types.push(other);
        declarations.push(population("unbounded_cells", "UnboundedCell"));
    }
    use fsl_semantics::model::intake::meaning;
    let constructs: Vec<_> = [("object_type",meaning::OBJECT_TYPE),("value_type",meaning::VALUE_TYPE),("population",meaning::POPULATION)].into_iter().map(|(name,meaning)| json!({"kind":{"module":"test/no-initial","name":name},"moduleVersion":"1.0.0","construct":{"identity":"none","shape":"record","members":{},"meaning":meaning}})).collect();
    let model = json!({"contractVersion":"2.0.0","canonicalization":{"algorithm":"rfc8785-v1"},"source":{"identity":identity("spec"),"version":"1.0.0","dialect":"spec-bundle"},"package":{"identity":"test/no-initial","version":"1.0.0","mappingVersions":[],"profileVersions":[]},"occurrences":[],"extensions":[],"constructs":constructs,"types":types,"populations":declarations});
    std::fs::write(
        directory.path().join("model.json"),
        serde_json::to_vec(&model).unwrap(),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("unit.native"),
        r#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
model M = "test/no-initial";
invariant Safe using v on M::Cell at current { self.value >= 0 and self.value <= 1 }
verify Release using v {
  check tested claim Safe method model_based_test domain M::Cell bound 100;
}
"#,
    )
    .unwrap();
    let mut populations = vec![
        json!({"population":"ix://test/no-initial/cells","complete":true,"objects":[
            {"key":"c1","type":"ix://test/no-initial/Cell","fields":{"value":{"integer":"0"}}},
            {"key":"c2","type":"ix://test/no-initial/Cell","fields":{"value":{"integer":"1"}}}
        ]}),
    ];
    if unbounded {
        populations.push(json!({"population":"ix://test/no-initial/unbounded_cells","complete":false,"objects":[]}));
    }
    std::fs::write(directory.path().join("universe.json"), serde_json::to_vec(&json!({
        "format":"filament.state.snapshot/v1", "identity":{"authority":"agent-ix","identity":"ix://test/no-initial/universe"},
        "observation":"current", "anchor":{"kind":"initialization","name":"NoInitial"}, "model":{"identity":"test/no-initial"}, "populations":populations
    })).unwrap()).unwrap();
    directory
}

fn request(directory: &Path, member: Value) -> (u8, Value) {
    write_request(
        directory,
        &json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2", "request":{
            "models":[{"format":"semantic-ir/2.0.0","source":source("model.json")}],
            "program":{"source":source("unit.native")}, "verification_plan":member
        }}),
    )
}

#[trace("TC-3018", "FR-1038-AC-2", "FR-752-AC-12", "FSpec-FR-824-AC-8")]
#[test]
fn no_initial_plan_runs_the_finite_domain_reproducibly() {
    let directory = fixture(false);
    let member = json!({"max_trace_length":8,"universe_snapshot":"universe.json"});
    let (code, first) = request(directory.path(), member.clone());
    assert_eq!(code, 0, "{first}");
    let outcome = &first["verification_plan"];
    assert_eq!(outcome["plan"], "Release", "{first}");
    assert_eq!(outcome["inputs"]["initial"], Value::Null);
    assert_eq!(
        outcome["dispositions"]["tested"]["status"], "tested",
        "{first}"
    );
    assert_eq!(
        outcome["dispositions"]["tested"]["result"]["cases"]["generated"], 100,
        "{first}"
    );
    let (again_code, again) = request(directory.path(), member);
    assert_eq!((again_code, again), (code, first));
}

#[trace(
    "TC-3018",
    "FR-1038-AC-2",
    "FR-120-AC-38",
    "FR-752-AC-12",
    "FR-753-AC-6",
    "FSpec-FR-824-AC-9"
)]
#[test]
fn no_initial_plan_retains_the_unbounded_population_refusal() {
    let directory = fixture(true);
    let (code, value) = request(
        directory.path(),
        json!({"max_trace_length":8,"universe_snapshot":"universe.json","seed":7}),
    );
    assert_eq!(code, 20, "{value}");
    let step = &value["verification_plan"]["dispositions"]["tested"];
    assert_eq!(step["status"], "declined", "{value}");
    let refusal = &step["result"]["refusal"];
    assert_eq!(refusal["code"], "requires_bound", "{value}");
    assert_eq!(refusal["cause"], "requires-bound", "{value}");
    assert_eq!(refusal["member"], "subject", "{value}");
    assert_eq!(
        refusal["details"]["domains"].as_array().unwrap().len(),
        1,
        "{value}"
    );
    assert_eq!(
        refusal["details"]["domains"][0]["key"]["ordinal"], 1,
        "{value}"
    );
    assert_eq!(
        refusal["details"]["domains"][0]["key"]["member_type"],
        json!({"package":"test/no-initial","path":["model","object_type","ix://test/no-initial/UnboundedCell"],"ordinal":0}),
        "the owning criterion names this exact root: {value}"
    );
    assert!(
        step["result"].get("cases").is_none(),
        "no cases run: {value}"
    );
}

#[trace("TC-3018", "FR-1038-AC-2")]
#[test]
fn no_initial_plan_admits_its_universe_before_initial() {
    let directory = fixture(false);
    for (member, cause) in [
        (
            json!({"max_trace_length":8,"universe_snapshot":1}),
            "wrong-value-kind",
        ),
        (
            json!({"max_trace_length":8,"universe_snapshot":"missing.json","initial":"also-missing.json"}),
            "io-error",
        ),
    ] {
        let (code, value) = request(directory.path(), member);
        assert_eq!(code, 20, "{value}");
        refusal_names(&value, cause);
        assert_eq!(
            refusal_path(&value),
            "/request/verification_plan/universe_snapshot",
            "{value}"
        );
    }
    let mut bytes: Value =
        serde_json::from_slice(&std::fs::read(directory.path().join("universe.json")).unwrap())
            .unwrap();
    bytes["populations"][0]["objects"][0]["fields"]["value"] = json!({"integer":"bad"});
    std::fs::write(
        directory.path().join("universe.json"),
        serde_json::to_vec(&bytes).unwrap(),
    )
    .unwrap();
    let (code, value) = request(
        directory.path(),
        json!({"max_trace_length":8,"universe_snapshot":"universe.json","initial":"also-missing.json"}),
    );
    assert_eq!(code, 20, "{value}");
    assert!(
        refusal_path(&value).starts_with("/request/verification_plan/universe_snapshot"),
        "{value}"
    );
}

#[trace("TC-3018", "FR-1038-AC-2", "FSpec-FR-824-AC-9")]
#[test]
fn no_initial_plan_universe_authority_cannot_be_enlarged_by_initial() {
    let directory = fixture(false);
    let mut initial: Value =
        serde_json::from_slice(&std::fs::read(directory.path().join("universe.json")).unwrap())
            .unwrap();
    initial["identity"]["identity"] = json!("ix://test/no-initial/initial");
    initial["populations"][0]["objects"].as_array_mut().unwrap().push(json!({"key":"c3","type":"ix://test/no-initial/Cell","fields":{"value":{"integer":"0"}}}));
    std::fs::write(
        directory.path().join("initial.json"),
        serde_json::to_vec(&initial).unwrap(),
    )
    .unwrap();
    let (code, value) = request(
        directory.path(),
        json!({"max_trace_length":8,"universe_snapshot":"universe.json","initial":"initial.json"}),
    );
    assert_eq!(code, 20, "{value}");
    assert_eq!(
        refusal_path(&value),
        "/request/verification_plan/initial",
        "{value}"
    );
    assert!(
        value.get("verification_plan").is_none(),
        "no outcome on invalid initial: {value}"
    );
}

#[trace("TC-3018", "FR-1038-AC-2")]
#[test]
fn no_initial_plan_refuses_a_universe_without_a_state_consumer() {
    let directory = fixture(false);
    let path = directory.path().join("unit.native");
    let unit = std::fs::read_to_string(&path).unwrap();
    std::fs::write(
        path,
        unit.replace("method model_based_test", "method value_check"),
    )
    .unwrap();
    let (code, value) = request(
        directory.path(),
        json!({"universe_snapshot":"missing.json"}),
    );
    assert_eq!(code, 20, "{value}");
    refusal_names(&value, "unknown-member");
    assert_eq!(
        refusal_path(&value),
        "/request/verification_plan/universe_snapshot",
        "{value}"
    );
}
