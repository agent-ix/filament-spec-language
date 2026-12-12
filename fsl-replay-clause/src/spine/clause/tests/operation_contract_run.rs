// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1908 (FR-702): the `frame` run of an operation over one invocation also
//! evaluates the domain operation's own `requires` (at the pre snapshot) and
//! `ensures` (over pre and post), and reports a false clause as a violation
//! naming it. The invocation is the frame tests' changed-version one:
//! `child.versionNumber` moves from 2 to 3 inside `attemptUpdate`'s frame.

use super::frame::{frame_input, object, run};
use super::*;
use filament_semantic_value::catalog::Category;

/// Declares `requires` and `ensures` as `quire` clauses of the type that owns
/// `attemptUpdate`, found anywhere under `value`, and names them by clause id
/// in the operation's `pre` and `post` lists (FR-103).
fn set_contract(value: &mut serde_json::Value, requires: &[&str], ensures: &[&str]) -> bool {
    match value {
        serde_json::Value::Object(map) => {
            let owner = map
                .get("identity")
                .and_then(serde_json::Value::as_str)
                .map(str::to_owned);
            let mut declared = Vec::new();
            let operation = map
                .get_mut("operations")
                .and_then(serde_json::Value::as_array_mut)
                .and_then(|operations| {
                    operations
                        .iter_mut()
                        .find(|operation| operation["name"] == "attemptUpdate")
                });
            if let (Some(owner), Some(operation)) = (owner, operation) {
                for (member, kind, texts) in
                    [("pre", "requires", requires), ("post", "ensures", ensures)]
                {
                    let mut ids = Vec::new();
                    for (position, text) in texts.iter().enumerate() {
                        let id = format!("{kind}{position}");
                        declared.push(json!({
                            "identity": format!("{owner}/{id}"),
                            "clauseId": id,
                            "language": "filament",
                            "text": text,
                            // A source-originated clause carries its span.
                            "sourceSpan": operation["origin"]["source"].clone(),
                            "origin": operation["origin"].clone(),
                        }));
                        ids.push(id);
                    }
                    operation[member] = json!(ids);
                }
                map.insert("clauses".to_owned(), json!(declared));
                return true;
            }
            map.values_mut()
                .any(|child| set_contract(child, requires, ensures))
        }
        serde_json::Value::Array(items) => items
            .iter_mut()
            .any(|child| set_contract(child, requires, ensures)),
        _ => false,
    }
}

/// The config-version request over a domain package whose `attemptUpdate`
/// carries `requires` and `ensures`.
fn contract_request(
    requires: &[&str],
    ensures: &[&str],
    selection: ClauseRunSelection,
) -> ClauseRunRequest {
    let mut document: serde_json::Value =
        serde_json::from_slice(&config_version_domain_document()).expect("the fixture is JSON");
    assert!(
        set_contract(&mut document, requires, ensures),
        "attemptUpdate is in the fixture"
    );
    let (unit, packages) = config_version_unit_and_packages_for(document.to_string().into_bytes());
    config_version_request_for(unit, packages, "operation-contract.native", selection)
}

fn ensures_unchanged(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request(
        &[],
        &["self.versionNumber = pre(self.versionNumber)"],
        selection,
    )
}

fn ensures_increased(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request(
        &[],
        &["pre(self.versionNumber) < self.versionNumber"],
        selection,
    )
}

fn requires_above_five(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request(
        &["self.versionNumber > 5"],
        &["self.versionNumber = pre(self.versionNumber)"],
        selection,
    )
}

fn requires_below_five(selection: ClauseRunSelection) -> ClauseRunRequest {
    contract_request(
        &["self.versionNumber < 5"],
        &["self.versionNumber = pre(self.versionNumber)"],
        selection,
    )
}

/// The changed-version `attemptUpdate` run over `builder`'s package.
fn changed_version_run(
    builder: fn(ClauseRunSelection) -> ClauseRunRequest,
) -> super::super::ClauseRunReport {
    run(frame_input(
        builder,
        "attemptUpdate",
        &[object("root", 1, None), object("child", 2, Some("root"))],
        &[object("root", 1, None), object("child", 3, Some("root"))],
        |_| {},
    ))
}

/// The report is a stage-`evaluate` violation, `truth: false`, exit 10, whose
/// disposition names `kind` (`requires` or `ensures`).
fn assert_contract_violation(report: &super::super::ClauseRunReport, kind: &str) {
    let disposition = &report.disposition;
    assert_eq!(
        disposition.stage(),
        ClauseRunStage::Evaluate,
        "{disposition:?}"
    );
    assert_eq!(
        disposition.category(),
        Category::Violation,
        "{disposition:?}"
    );
    assert_eq!(disposition.truth(), Some(false), "{disposition:?}");
    assert_eq!(disposition.category().exit_code(), 10);
    let text = format!("{disposition:?}").to_lowercase();
    assert!(
        text.contains(kind),
        "the violation names `{kind}`: {disposition:?}"
    );
    assert!(
        text.contains("attemptupdate"),
        "the violation names the operation: {disposition:?}"
    );

    let bytes = fsl_replay_spine::spine::write_clause_run_result(report).expect("the violation serializes");
    let document: serde_json::Value = serde_json::from_slice(&bytes).expect("valid result JSON");
    let contract = &document["disposition"]["operation_contract"];
    let operation = format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/ConfigVersion/attemptUpdate");
    let member = if kind == "requires" { "pre" } else { "post" };
    assert_eq!(contract["operation"]["node"], operation);
    assert_eq!(contract["kind"], kind);
    assert_eq!(contract["position"], 0);
    assert_eq!(
        contract["artifact"],
        format!("ix://{CONFIG_VERSION_PACKAGE_IDENTITY}/spec")
    );
    assert_eq!(contract["span"]["start"]["line"], 1);
    assert_eq!(contract["span"]["start"]["column"], 1);
    assert_eq!(contract["span"]["end"]["line"], 1);
    assert_eq!(contract["span"]["end"]["column"], 1);
    assert_eq!(contract["member"], format!("Operation.{member}[0]"));
    assert_eq!(
        contract["location"]["origin"]["kind"],
        "model-operation-clause"
    );
    assert_eq!(contract["location"]["origin"]["operation"], operation);
    assert_eq!(contract["location"]["origin"]["clause"], kind);
    assert_eq!(contract["location"]["origin"]["position"], 0);
    assert_eq!(contract["location"]["path"], json!([]));
    assert!(matches!(
        fsl_replay_spine::spine::read_native_run_result(&bytes),
        Ok(fsl_replay_spine::spine::NativeRunResult::Clause(_))
    ));
}

/// TC-1908 step 1 (FR-702-AC-1): a false `ensures` is an evaluate-stage
/// violation naming the operation contract.
#[trace("TC-1908", "FR-702-AC-1")]
#[test]
fn a_false_ensures_is_a_violation() {
    assert_contract_violation(&changed_version_run(ensures_unchanged), "ensures");
}

/// TC-1908 step 1 (FR-702-AC-1; W17): a true `ensures` that says the version
/// increased leaves the run successful.
#[trace("TC-1908", "FR-702-AC-1")]
#[test]
fn a_true_ensures_succeeds_when_post_exceeds_pre() {
    let report = changed_version_run(ensures_increased);
    assert_eq!(
        report.disposition.category(),
        Category::Success,
        "{:?}",
        report.disposition
    );
    assert_eq!(report.disposition.truth(), Some(true));
}

/// TC-1908 step 2 (FR-702-AC-2): a false `requires` is reported before any
/// `ensures`; a true `requires` lets the run reach the false `ensures`.
#[trace("TC-1908", "FR-702-AC-2")]
#[test]
fn a_false_requires_is_reported_before_any_ensures() {
    assert_contract_violation(&changed_version_run(requires_above_five), "requires");
    assert_contract_violation(&changed_version_run(requires_below_five), "ensures");
}
