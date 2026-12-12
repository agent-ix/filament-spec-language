// SPDX-License-Identifier: AGPL-3.0-or-later
//! The recording read with ordinary items follows the outcome reader.

#[path = "../../../../fsl-replay-certificate-check/src/model_check/replay/ordinary_item_fixture.rs"]
mod fixture;
use filament_exact::Cancel;
use fixture::{ordinary, original_budget, LOCUS};
use ix_trace_rs::trace;
use serde_json::Value;

#[test]
#[trace("FR-621-AC-33", "FR-621-AC-35")]
fn ordinary_item_fraction_and_exponent_follow_the_shared_outcome_reader(
) -> Result<(), fsl_replay_base::NativeProtocolPrefixRefusal> {
    use fsl_replay_settle::model_check::settle::{Execution, ResultLabel, Truth};
    let record = crate::StateGraphRecord {
        value: crate::TerminalValue::Refuted,
        state_constraint: false,
        label: ResultLabel::Refuted,
        basis: crate::SettlementBasis::DecisiveCounterexample,
        execution: Execution::Completed,
        truth: Truth::Violated,
        method: crate::EXPLICIT_STATE,
        max_depth: None,
        limits: [
            (crate::ModelCheckLimit::MaxStates, 0),
            (crate::ModelCheckLimit::MaxTransitions, 0),
            (crate::ModelCheckLimit::MaxAutomatonStates, 0),
        ],
        limit_reached: None,
        seed: 0,
        witness_samples: 0,
        walks_stopped: 0,
        end: None,
        undefined: None,
    };
    let mut terminal = crate::TerminalRecord::from_value(
        fsl_foundation::RequestIndex::new(0),
        crate::TerminalValue::Refuted,
    );
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX,
        },
    );
    let item =
        crate::OutcomeItem::from_state_graph_using(&mut terminal, &record, &mut output_owner)
            .expect("the test owner admits the ordinary state-graph item");
    let document = crate::OutcomeDocument::settled(crate::Operation::Analyze, None, vec![item])
        .with_empty_analyze_members();
    let original = serde_json::json!({
        "format": crate::OUTCOME_FORMAT,
        "operation": "analyze",
        "last_stage": null,
        "category": document.category().as_str(),
        "items": serde_json::to_value(document.items()).unwrap(),
        "diagnostics": [],
        "artifacts": [],
        "result": null,
        "registry": [],
        "aggregate": {"status": "incomplete", "gaps": []}
    });
    let mut candidate = original.clone();
    candidate["items"][0]["ordinary_detail"] =
        serde_json::from_str(r#"{"ratio":1.25,"small":1e-7}"#).unwrap();
    let bytes = serde_json::to_vec(&candidate).unwrap();
    let shared = crate::read_outcome_document(&bytes)
        .expect("the original ordinary outcome reader admits these exact scalar values");
    let actual = ordinary(&original_budget(1_000_000, 1_000_000), &bytes, &original)?;
    assert_eq!(actual["items"][0], shared.items()[0]);
    assert_eq!(
        actual["items"][0]["ordinary_detail"],
        candidate["items"][0]["ordinary_detail"]
    );
    assert!(
        matches!(
            crate::materialize_recording_read_json(
                &original_budget(1_000_000, 1_000_000),
                &Cancel::new(),
                &bytes,
                1_000_000,
                &original,
                LOCUS,
            ),
            Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
                if pointer == "/items/0/ordinary_detail/ratio"
        ),
        "the existing strict operation keeps its original contract"
    );
    Ok(())
}
