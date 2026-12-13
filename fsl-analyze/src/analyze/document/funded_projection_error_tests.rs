// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
use ix_trace_rs::trace;

#[test]
#[trace("FR-621-AC-37", "FSpec-FR-331-AC-87")]
#[ignore = "QSL-4360: replace the zero-budget synthetic projection fixture with a current admitted output owner"]
fn graph_stop_projection_retains_the_original_output_owner_denial() {
    let mut record = unavailable_graph_record(
        RequestIndex::new(3),
        &super::super::GraphUnavailable::NotEmitted,
    )
    .expect("the native unavailable-graph disposition is well formed");
    let original_category = record.value().category();
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 10_000,
        output_bytes: 0,
    });
    let error = unavailable_graph_item(&mut record, Value::String("claim".into()), &mut owner)
        .expect_err("the original request owner refuses item wire materialization");
    let AnalyzeDocumentError::CauseCodec(original) = &error else {
        panic!("the item boundary must retain its exact codec error: {error:?}");
    };
    let failure = original
        .output_admission_failure()
        .expect("original output denial");
    assert!(matches!(failure, OutputAdmissionFailure::OutputBytes {
            limit: 0, consumed: 0, requested,
        } if *requested > 0));
    let original_failure = std::ptr::from_ref(failure);
    let diagnostic = fsl_replay::OutcomeDiagnostic::from_cause_codec_error(original);
    let diagnostic = serde_json::to_value(diagnostic).expect("canonical typed diagnostic");
    assert_eq!(diagnostic["code"], "stage_limit_exceeded");
    assert_eq!(diagnostic["cause"], "output-bytes-exceeded");
    assert_eq!(
        diagnostic["details"],
        serde_json::json!({
            "limit_kind": "output_bytes", "limit": 0, "consumed": 0,
        })
    );
    let AnalyzeDocumentError::CauseCodec(original) = &error else {
        panic!("diagnostic projection retains its original error");
    };
    assert!(std::ptr::eq(
        original.output_admission_failure().unwrap(),
        original_failure
    ));
    assert_eq!(owner.output_bytes(), 0);
    assert_eq!(record.request_index(), RequestIndex::new(3));
    assert!(record.backend().is_none());
    assert!(record.settled_by_disposition());
    assert_eq!(record.value().category(), original_category);
}

#[test]
#[trace("FR-621-AC-37", "FSpec-FR-331-AC-87")]
fn graph_stop_projection_succeeds_with_its_declared_owner_and_keeps_malformed_faults_distinct() {
    let mut record = unavailable_graph_record(
        RequestIndex::new(3),
        &super::super::GraphUnavailable::NotEmitted,
    )
    .expect("the native unavailable-graph disposition is well formed");
    let original_category = record.value().category();
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 10_000,
        output_bytes: 4096,
    });
    let item = unavailable_graph_item(&mut record, Value::String("claim".into()), &mut owner)
        .expect("the declared sufficient owner admits the same native projection");
    assert_eq!(item["request_index"], 3);
    assert!(owner.output_bytes() > 0);
    assert_eq!(item["accounting"]["request_index"], 3);
    assert_eq!(item["record"]["settled_by"], "disposition");
    assert!(record.settled_by_disposition());
    assert_eq!(record.value().category(), original_category);
    assert!(matches!(
        outcome_item_document_error(fsl_replay::OutcomeItemError::MissingCounterexample),
        AnalyzeDocumentError::Fault
    ));
}
