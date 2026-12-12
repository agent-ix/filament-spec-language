// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original function selection assertions spanning clause and outcome owners.
use crate::nodes_fixture::{request, snapshot_bytes};
use fsl_replay_clause::spine::clause::run_clause;
use fsl_replay_spine::spine::{ClauseArgument, ClauseArgumentValue, ClauseRunSelection};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::trace;
use serde_json::json;
/// TC-2951 / FR-867-AC-4: a selected integer function keeps its typed
/// diagnostic in the outcome item, and its native result is accepted by the
/// strict public reader.
#[trace("TC-2951", "FR-867-AC-4")]
#[test]
fn integer_function_claim_refusal_round_trips_with_typed_diagnostic() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "integer-claim-snapshot".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[]);
    let mut request = request(ClauseRunSelection::Function {
        name: "seven".to_owned(),
        arguments: Vec::new(),
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).expect("the claim selection is formed");

    let item = crate::OutcomeItem::from_clause_run(crate::RequestIndex::new(0), "seven", &report)
        .expect("a refusal is an outcome item");
    let item = serde_json::to_value(item).expect("the item serializes");
    assert_eq!(
        item["diagnostic"],
        json!({
            "code": "ill_typed",
            "cause": "type-mismatch",
            "detail": {
                "function": "seven",
                "expected": "Boolean",
                "actual": "Integer",
            },
        })
    );

    let native =
        fsl_replay_spine::spine::write_clause_run_result(&report).expect("the refusal serializes");
    let value: serde_json::Value = serde_json::from_slice(&native).expect("valid result JSON");
    assert_eq!(
        value["disposition"]["refusal"]["fields"],
        json!({"name": "seven"})
    );
    assert!(
        value["disposition"]["refusal"]["message"]
            .as_str()
            .is_some_and(|message| message.contains("seven") && message.contains("Integer")),
        "the refusal message names the selection and its type: {value}"
    );
    assert!(
        matches!(
            fsl_replay_spine::spine::read_native_run_result(&native),
            Ok(fsl_replay_spine::spine::NativeRunResult::Clause(_))
        ),
        "the strict reader accepts the typed selection refusal"
    );
}
/// TC-2951 / FR-867-AC-4: a Boolean function selection remains a tested item.
#[trace("TC-2951", "FR-867-AC-4")]
#[test]
fn boolean_function_claim_round_trips_as_tested() {
    let label = DocumentRef {
        authority: "test".to_owned(),
        identity: "boolean-claim-snapshot".to_owned(),
    };
    let bytes = snapshot_bytes(&label, &[]);
    let mut request = request(ClauseRunSelection::Function {
        name: "isPositive".to_owned(),
        arguments: vec![ClauseArgument {
            parameter: "n".to_owned(),
            value: ClauseArgumentValue::Integer(5),
        }],
        snapshot: label,
        snapshot_path: None,
    });
    request.snapshots.insert(
        fsl_semantics::model::observation::document_reference(&bytes)
            .expect("a document names itself"),
        bytes,
    );
    let report = run_clause(request).expect("the claim selection is formed");

    let item =
        crate::OutcomeItem::from_clause_run(crate::RequestIndex::new(0), "isPositive", &report)
            .expect("a successful claim is an outcome item");
    assert_eq!(item.result(), crate::ItemLabel::Tested);
    let item = serde_json::to_value(item).expect("the tested item serializes");
    assert!(item.get("diagnostic").is_none());

    let native =
        fsl_replay_spine::spine::write_clause_run_result(&report).expect("the result serializes");
    assert!(matches!(
        fsl_replay_spine::spine::read_native_run_result(&native),
        Ok(fsl_replay_spine::spine::NativeRunResult::Clause(_))
    ));
}
