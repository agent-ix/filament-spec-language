// SPDX-License-Identifier: AGPL-3.0-or-later
//! Number policy of the recording read that has ordinary items.

use filament_contract_model::{NativeJoinChargeKind, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::{Cancel, CancelCause};
use fsl_eval::simulation::model::ReferenceBudget;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::cell::Cell;
use std::sync::{Arc, Mutex};

pub(crate) const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::AdapterRow(0),
    form: "mixed_recording_result_read",
};

pub(crate) fn original_budget(work: u64, storage: u64) -> ReferenceBudget {
    (
        Arc::new(Mutex::new(fsl_package::NativeJoinBudget::new(
            work, storage,
        ))),
        filament_semantic_value::identity_limits::IdentityLimits {
            input_bytes: 1_000_000,
        },
    )
}

pub(crate) fn ordinary(original: &ReferenceBudget, bytes: &[u8], output: &Value) -> Value {
    crate::materialize_recording_read_json_with_ordinary_items(
        original,
        &Cancel::new(),
        bytes,
        1_000_000,
        output,
        &|position| position == 0,
        LOCUS,
    )
    .expect("ordinary scalar leaves retain their original policy")
}

#[test]
#[trace("FR-621-AC-34", "FR-621-AC-35", "FR-895-AC-58")]
fn mixed_item_number_policy_uses_original_positions_and_keeps_protected_hints() {
    // This is numeric representation admission, not a constructed native fact.
    let original: Value = serde_json::from_str(
        r#"{"items":[{"request_index":0,"payload":1.25},{"request_index":1,"payload":2.50}]}"#,
    )
    .unwrap();
    let mut candidate = original.clone();
    candidate["items"][0]["ordinary_detail"] =
        serde_json::from_str(r#"{"ratio":1.125,"small":1e-7}"#).unwrap();
    let bytes = serde_json::to_vec(&candidate).unwrap();
    assert_eq!(
        ordinary(&original_budget(1_000_000, 1_000_000), &bytes, &original),
        candidate
    );
    let mut changed = candidate.clone();
    changed["items"][1]["payload"] = serde_json::from_str("2.75").unwrap();
    let mut relabelled = changed.clone();
    relabelled["items"][1]["request_index"] = json!(0);
    relabelled["items"][1]["claimed_kind"] = json!("ordinary");
    let mut reordered = candidate;
    reordered["items"].as_array_mut().unwrap().swap(0, 1);
    for (value, expected) in [
        (changed, "/items/1/payload"),
        (relabelled, "/items/1/payload"),
        (reordered, "/items/1/ordinary_detail/ratio"),
    ] {
        let bytes = serde_json::to_vec(&value).unwrap();
        assert!(
            matches!(
                crate::materialize_recording_read_json_with_ordinary_items(
                    &original_budget(1_000_000, 1_000_000),
                    &Cancel::new(),
                    &bytes,
                    1_000_000,
                    &original,
                    &|position| position == 0,
                    LOCUS,
                ),
                Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
                    if pointer == expected
            ),
            "candidate labels and array contents never select the ordinary policy"
        );
    }
    let outside = br#"{"extra":1.25,"items":[{"payload":1.25},{"payload":2.50}]}"#;
    assert!(matches!(
        crate::materialize_recording_read_json_with_ordinary_items(
            &original_budget(1_000_000, 1_000_000),
            &Cancel::new(),
            outside,
            1_000_000,
            &original,
            &|_| true,
            LOCUS,
        ),
        Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
            if pointer == "/extra"
    ));
    let extra = br#"{"items":[{"payload":1.25},{"payload":2.50},{"payload":9.75}]}"#;
    assert!(matches!(
        crate::materialize_recording_read_json_with_ordinary_items(
            &original_budget(1_000_000, 1_000_000),
            &Cancel::new(),
            extra,
            1_000_000,
            &original,
            &|position| position == 0 || position == 2,
            LOCUS,
        ),
        Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
            if pointer == "/items/2/payload"
    ));
}

#[test]
#[trace("FR-621-AC-35", "FR-895-AC-57", "FR-895-AC-58")]
fn mixed_item_number_reads_keep_original_admission_and_first_denial() {
    let original = json!({"items":[{},{"payload":2}]});
    let bytes = br#"{"items":[{"ratio":1.25,"small":1e-7},{"payload":2}]}"#;
    let measured = original_budget(1_000_000, 1_000_000);
    ordinary(&measured, bytes, &original);
    let spent = measured.0.lock().unwrap().consumed();
    assert!(spent.work > 0 && spent.storage > 0);
    let exact = original_budget(spent.work, spent.storage);
    ordinary(&exact, bytes, &original);
    assert_eq!(exact.0.lock().unwrap().consumed(), spent);
    for (work, storage, kind) in [
        (spent.work - 1, spent.storage, NativeJoinChargeKind::Work),
        (spent.work, spent.storage - 1, NativeJoinChargeKind::Storage),
    ] {
        let short = original_budget(work, storage);
        let error = crate::materialize_recording_read_json_with_ordinary_items(
            &short,
            &Cancel::new(),
            bytes,
            1_000_000,
            &original,
            &|position| position == 0,
            LOCUS,
        )
        .unwrap_err();
        assert!(matches!(
            error,
            crate::NativeProtocolPrefixRefusal::Budget { denied, .. }
                if denied.kind == kind
        ));
    }
    let cancel = Cancel::new();
    let calls = Cell::new(0);
    let ordinary_item = |position| {
        calls.set(calls.get() + 1);
        position == 0
    };
    let denied = crate::materialize_recording_read_json_with_ordinary_items(
        &exact,
        &cancel,
        bytes,
        1_000_000,
        &original,
        &ordinary_item,
        LOCUS,
    )
    .unwrap_err();
    assert!(matches!(
        denied,
        crate::NativeProtocolPrefixRefusal::Budget {
            denied: filament_contract_model::NativeJoinDeniedCharge {
                kind: NativeJoinChargeKind::Work,
                ..
            },
            ..
        }
    ));
    assert_eq!(
        calls.get(),
        0,
        "no new leaf is inspected after the original allowance"
    );
    cancel.cancel(CancelCause::Deadline);
    let later = crate::materialize_recording_read_json_with_ordinary_items(
        &exact,
        &cancel,
        bytes,
        1_000_000,
        &original,
        &ordinary_item,
        LOCUS,
    )
    .unwrap_err();
    assert_eq!(
        later, denied,
        "later cancellation cannot replace first denial"
    );
    assert_eq!(exact.0.lock().unwrap().consumed(), spent);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let original_budget = original_budget(1_000_000, 1_000_000);
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let error = crate::materialize_recording_read_json_with_ordinary_items(
            &original_budget,
            &cancel,
            bytes,
            1_000_000,
            &original,
            &ordinary_item,
            LOCUS,
        )
        .unwrap_err();
        assert_eq!(error, crate::NativeProtocolPrefixRefusal::Cancelled(cause));
        assert_eq!(original_budget.0.lock().unwrap().consumed().work, 0);
        assert_eq!(original_budget.0.lock().unwrap().consumed().storage, 0);
    }
}
