// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original current, pre and post state-witness outcome assertions.
use ix_trace_rs::trace;
fn outcome_item(clause: &str, report: &crate::spine::clause::ClauseRunReport) -> serde_json::Value {
    let document = crate::OutcomeDocument::from_clause_runs(None, [(clause, report)])
        .expect("the completed clause run becomes an outcome item");
    serde_json::to_value(&document.items()[0]).expect("typed outcome item serializes")
}

fn assert_outcome_witness_names_history(item: &serde_json::Value) {
    let witness = item
        .get("witness")
        .expect("refuted state item has a witness");
    assert_eq!(witness["deciding_element"]["decimal"], "600", "{witness}");
    assert!(witness.get("quantifier").is_some(), "{witness}");
    assert_eq!(witness["index"], 1, "{witness}");
    assert_eq!(
        witness["value_path"]["root"]["subject"]["object_identity"], "mid",
        "{witness}"
    );
    assert_eq!(
        witness["value_path"]["steps"][0]["name"], "history",
        "{witness}"
    );
    assert_eq!(
        witness["value_path"]["steps"].as_array().unwrap().len(),
        1,
        "{witness}"
    );
}

/// FR-286-AC-10: a state-clause outcome keeps the selected object and its
/// field-backed deciding element through the existing separating-witness
/// member, for current, pre-call and invocation observations.
#[trace("TC-770", "FR-286-AC-10")]
#[test]
fn outcome_documents_keep_state_clause_witnesses_for_invariant_pre_and_post() {
    let invariant = crate::history_fixture::run_current("MemberAll", &[0, 600, 700]);
    let invariant_payload = invariant
        .state_clause_counterexample
        .as_ref()
        .expect("a violated invariant carries its typed state-clause payload");
    assert!(matches!(
        &invariant_payload.observation,
        fsl_semantics::model::observation::ClauseSelectionInput::Current { .. }
    ));
    let invariant_item = outcome_item("MemberAll", &invariant);
    assert_eq!(invariant_item["category"], "violation");
    assert_outcome_witness_names_history(&invariant_item);

    let pre = crate::history_fixture::run_pre_call(&[0, 600, 700]);
    let pre_payload = pre
        .state_clause_counterexample
        .as_ref()
        .expect("a violated precondition carries its typed state-clause payload");
    assert!(matches!(
        &pre_payload.observation,
        fsl_semantics::model::observation::ClauseSelectionInput::PreCall { .. }
    ));
    let pre_item = outcome_item("MemberPre", &pre);
    assert_eq!(pre_item["category"], "violation");
    assert_outcome_witness_names_history(&pre_item);

    let post = crate::history_fixture::run_post_invocation(&[0, 600, 700], &[0, 600, 700]);
    let post_payload = post
        .state_clause_counterexample
        .as_ref()
        .expect("a violated postcondition carries its typed state-clause payload");
    assert!(matches!(
        &post_payload.observation,
        fsl_semantics::model::observation::ClauseSelectionInput::Invocation { .. }
    ));
    let post_item = outcome_item("MemberPost", &post);
    assert_eq!(post_item["category"], "violation");
    assert_outcome_witness_names_history(&post_item);

    let holds = crate::history_fixture::run_current("MemberAll", &[0, 1]);
    let holds_item = outcome_item("MemberAll", &holds);
    assert_eq!(holds_item["category"], "success");
    assert!(holds_item.get("witness").is_none(), "{holds_item}");
    assert!(holds.state_clause_counterexample.is_none());
}
