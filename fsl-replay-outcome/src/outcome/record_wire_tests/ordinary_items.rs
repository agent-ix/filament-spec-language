// SPDX-License-Identifier: AGPL-3.0-or-later
//! The recording read with ordinary items follows the outcome reader.

#[path = "../../../../fsl-replay-certificate-check/src/model_check/replay/ordinary_item_fixture.rs"]
mod fixture;
use fixture::{ordinary, original_budget, LOCUS};
use ix_trace_rs::trace;

#[test]
#[trace("FR-621-AC-33", "FR-621-AC-35")]
fn ordinary_item_fraction_and_exponent_follow_the_shared_outcome_reader(
) -> Result<(), fsl_replay_base::NativeProtocolPrefixRefusal> {
    // This reader fixture supplies wire observations, not a native graph run.
    let mut terminal = fsl_replay_base::proof_result::TerminalRecord::decoded_observation(
        fsl_foundation::RequestIndex::new(0),
        fsl_foundation::BackendId::new("ordinary-fixture"),
        fsl_replay_base::proof_result::TerminalValue::Refuted,
    );
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: u64::MAX,
        },
    );
    let item = crate::outcome::OutcomeItem::from_analyze_using(
        &mut terminal,
        Some(serde_json::json!({})),
        None,
        &mut output_owner,
        &fsl_foundation::identity_text::WireLimits::new(
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        ),
    )
    .expect("the test owner admits the ordinary observed item");
    let document = crate::outcome::OutcomeDocument::settled(
        fsl_replay_base::outcome::label::Operation::Analyze,
        None,
        vec![item],
    )
    .with_empty_analyze_members();
    let original = serde_json::json!({
        "format": fsl_replay_base::outcome::label::OUTCOME_FORMAT,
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
    let shared = crate::outcome::read_outcome_document(&bytes)
        .expect("the original ordinary outcome reader admits these exact scalar values");
    let cancel = filament_exact::Cancel::new();
    let original_budget = original_budget(&cancel);
    let actual = ordinary(&original_budget, &bytes, &original)?;
    assert_eq!(actual["items"][0], shared.items()[0]);
    assert_eq!(
        actual["items"][0]["ordinary_detail"],
        candidate["items"][0]["ordinary_detail"]
    );
    let bounds = fsl_replay_spine::route::test_bounds();
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    assert!(
        matches!(
            fsl_replay_certificate_check::model_check::replay::native_wire::materialize_recording_read_json(
                &original_budget,
                &ctx,
                &bytes,
                1_000_000,
                &original,
                LOCUS,
            ),
            Err(fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
                if pointer == "/items/0/ordinary_detail/ratio"
        ),
        "the existing strict operation keeps its original contract"
    );
    Ok(())
}
