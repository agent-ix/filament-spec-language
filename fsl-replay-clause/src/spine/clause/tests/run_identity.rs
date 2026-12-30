// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-267 "Run identity wire": a clause-run document names the compiled
//! package and the claim the run drove.

use super::*;
use crate::spine::clause::ClauseRunReport;
use fsl_replay_spine::spine::{
    read_native_run_result, write_clause_run_result, NativeRunReadError, NativeRunResult,
};
use serde_json::{json, Value as Json};

/// The report of `request` and the checked-package/v2 document it emitted.
fn run(request: ClauseRunRequest) -> (ClauseRunReport, Option<Json>) {
    let mut wire = None;
    let report = {
        let mut retain = |emission: &fsl_package_base::Emission| {
            wire = Some(serde_json::from_slice(emission.package().bytes()).expect("wire"));
        };
        let mut binding = None;
        let mut report = super::super::run_compiling(
            &request,
            &[],
            false,
            None,
            None,
            super::super::ClauseObservers {
                retain_source_map: Some(&mut retain),
                consequent_limits: None,
                cancel_override: None,
                model_activation: None,
                finite_window_probe: None,
                phases: None,
                ordinary_temporal: false,
            },
            &mut binding,
        )
        .expect("a well-formed request always reports");
        report.binding = binding;
        report
    };
    (report, wire)
}

fn document(report: &ClauseRunReport) -> Json {
    let bytes = write_clause_run_result(report).expect("the report writes");
    serde_json::from_slice(&bytes).expect("json")
}

fn read(document: &Json) -> Result<NativeRunResult, NativeRunReadError> {
    read_native_run_result(&serde_json::to_vec(document).expect("bytes"))
}

fn state_request() -> ClauseRunRequest {
    no_cycle_request(&[("a", Some("b")), ("b", None)]).0
}

/// Whether the structural `node` spells `declared`, the emitted package's
/// clause-name row identity, whose operand nodes are FSpec FR-322 index
/// segments `{"node": i}` into `nodes`.
fn spells(nodes: &[Json], node: &Json, declared: &Json) -> bool {
    let (Some(path), Some(rows)) = (node["path"].as_array(), declared["path"].as_array()) else {
        return false;
    };
    node["package"] == declared["package"]
        && node["ordinal"] == declared["ordinal"]
        && path.len() == rows.len()
        && path.iter().zip(rows).all(|(segment, row)| {
            row["node"].as_u64().map_or_else(
                || segment == row,
                |at| {
                    let target = &nodes[usize::try_from(at).expect("index")]["node_id"];
                    segment["package"] == target["package"]
                        && segment["path"][0] == target["path"][0]
                        && segment["path"][1] == target["path"][1]
                },
            )
        })
}

/// Both members of a document written for `report`, checked against the
/// emitted package `wire` and read back.
fn assert_bound(report: &ClauseRunReport, wire: &Json, rows: &str, clause: &str) {
    let written = document(report);
    assert_eq!(
        written["package_id"],
        json!({"name": wire["name"], "lock": wire["lock"]})
    );
    assert_eq!(
        written["claim"]["occurrence"],
        json!({"role": "claim", "ordinal": 0})
    );
    let node = &written["claim"]["node"];
    assert_eq!(node["package"], written["package_id"]["name"]);
    let nodes = wire["semantic_graph"]["nodes"].as_array().expect("nodes");
    let row = wire[rows]
        .as_array()
        .expect("clause name rows")
        .iter()
        .find(|row| row["name"] == clause)
        .unwrap_or_else(|| panic!("the package names {clause}"));
    assert!(
        spells(nodes, node, &row["declaration"]),
        "{node} is not {clause}'s declaration {}",
        row["declaration"]
    );

    let NativeRunResult::Clause(record) = read(&written).expect("the document reads") else {
        panic!("expected a clause record");
    };
    let binding = report.binding.as_deref().expect("a compiled run binds");
    assert_eq!(record.package_id(), Some(&binding.package_id));
    assert_eq!(record.claim(), binding.claim.as_ref());
    assert!(record.claim().is_some());
}

#[trace("FR-267-AC-38")]
#[test]
fn a_state_clause_run_names_its_package_and_claim() {
    let (report, wire) = run(state_request());
    assert_bound(&report, &wire.expect("emitted"), "claim_names", "NoCycle");
}

#[trace("FR-267-AC-38")]
#[test]
fn a_temporal_clause_run_names_its_package_and_claim() {
    let request = temporal::finite(temporal::Unit::Infinite, "Reaches", &[0, 1, 2]);
    let (report, wire) = run(request);
    assert!(matches!(report.disposition, ClauseDisposition::Temporal(_)));
    assert_bound(
        &report,
        &wire.expect("emitted"),
        "temporal_clause_names",
        "Reaches",
    );
}

#[trace("FR-267-AC-39")]
#[test]
fn a_run_that_drives_no_claim_writes_none_and_a_refused_compile_writes_neither() {
    let mut function = state_request();
    function.selection = ClauseRunSelection::Function {
        name: "isPositive".to_owned(),
        arguments: vec![ClauseArgument {
            parameter: "n".to_owned(),
            value: ClauseArgumentValue::Integer(5),
        }],
        snapshot: no_cycle_request(&[]).1,
        snapshot_path: None,
    };
    let mut missing = state_request();
    let ClauseRunSelection::Clause(selection) = &mut missing.selection else {
        panic!("a clause request");
    };
    selection.name = "NoSuchClause".to_owned();
    for request in [function, missing] {
        let (report, wire) = run(request);
        let wire = wire.expect("emitted");
        let written = document(&report);
        assert_eq!(
            written["package_id"],
            json!({"name": wire["name"], "lock": wire["lock"]})
        );
        assert_eq!(written.get("claim"), None);
    }

    let mut refused = state_request();
    refused.source = ClauseRunSource::Program {
        identity: source(),
        path: "clause-run.native".to_owned(),
        bytes: b"not a unit".to_vec(),
    };
    let (report, wire) = run(refused);
    assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    assert_eq!(wire, None);
    let written = document(&report);
    assert_eq!(written.get("package_id"), None);
    assert_eq!(written.get("claim"), None);
    let NativeRunResult::Clause(record) = read(&written).expect("reads") else {
        panic!("expected a clause record");
    };
    assert_eq!((record.package_id(), record.claim()), (None, None));
}

#[trace("FR-267-AC-40")]
#[test]
fn the_strict_reader_refuses_a_defective_identity_member() {
    let good = document(&run(state_request()).0);
    read(&good).expect("the unedited document reads");
    let edited = |edit: &dyn Fn(&mut Json)| {
        let mut document = good.clone();
        edit(&mut document);
        document
    };
    let object = |value: &mut Json| value.as_object_mut().expect("object").clone();
    let remove = |value: &mut Json, member: &str| {
        let mut map = object(value);
        map.remove(member).expect("present");
        *value = Json::Object(map);
    };
    for (member, document) in [
        ("package_id", edited(&|d| d["package_id"] = Json::Null)),
        ("claim", edited(&|d| d["claim"] = Json::Null)),
        (
            "package_id",
            edited(&|d| remove(&mut d["package_id"], "lock")),
        ),
        (
            "package_id",
            edited(&|d| d["package_id"]["digest"] = json!("x")),
        ),
        (
            "package_id",
            edited(&|d| d["package_id"]["lock"]["digest"] = json!("x")),
        ),
        ("claim", edited(&|d| remove(&mut d["claim"], "occurrence"))),
        ("claim", edited(&|d| d["claim"]["extra"] = json!(1))),
        (
            "claim",
            edited(&|d| d["claim"]["occurrence"]["extra"] = json!(1)),
        ),
        ("claim", edited(&|d| d["claim"]["node"]["extra"] = json!(1))),
        (
            "claim",
            edited(&|d| remove(&mut d["claim"]["node"], "ordinal")),
        ),
        (
            "claim",
            edited(&|d| d["claim"]["occurrence"]["role"] = json!("declaration")),
        ),
        ("claim", edited(&|d| remove(d, "package_id"))),
    ] {
        let error = match read(&document) {
            Ok(_) => panic!("{member}: {document} must refuse"),
            Err(error) => error,
        };
        let named = match &error {
            NativeRunReadError::Invalid(located) => located.at.clone(),
            NativeRunReadError::MalformedMember { member, .. } => member.clone(),
            other => panic!("{member}: unexpected {other}"),
        };
        assert!(named.starts_with(member), "{member}: {error} names {named}");
    }
    let mut refused = state_request();
    refused.source = ClauseRunSource::Program {
        identity: source(),
        path: "clause-run.native".to_owned(),
        bytes: b"not a unit".to_vec(),
    };
    let compile = document(&run(refused).0);
    read(&compile).expect("the compile refusal reads");
    for member in ["package_id", "claim"] {
        let mut named = compile.clone();
        named[member] = good[member].clone();
        assert!(
            matches!(
                read(&named),
                Err(NativeRunReadError::Invalid(located)) if located.at == member
            ),
            "{member} beside a compile stage must refuse"
        );
    }
}

#[trace("FR-267-AC-41")]
#[test]
fn a_value_invariant_item_names_its_package_and_no_claim() {
    let binding = run(state_request())
        .0
        .binding
        .expect("a compiled run binds");
    let usage = fsl_semantics::model::observation::AdmissionUsage::default();
    let item = |package_id| {
        fsl_replay_spine::spine::item_run_result_value(
            &fsl_replay_spine::spine::ItemRunOutcome::Settled(true),
            &usage,
            package_id,
        )
        .expect("the item writes")
    };
    let written = item(Some(&binding.package_id));
    assert_eq!(
        written["package_id"]["name"],
        json!(binding.package_id.name)
    );
    assert_eq!(written.get("claim"), None);
    let NativeRunResult::Clause(record) = read(&written).expect("reads") else {
        panic!("expected a clause record");
    };
    assert_eq!(record.package_id(), Some(&binding.package_id));
    assert_eq!(record.claim(), None);
    assert_eq!(item(None).get("package_id"), None);
}
