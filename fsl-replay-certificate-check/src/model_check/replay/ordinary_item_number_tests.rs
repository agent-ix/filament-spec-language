// SPDX-License-Identifier: AGPL-3.0-or-later
//! Number policy of the recording read that has ordinary items.

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[path = "ordinary_item_fixture.rs"]
mod fixture;
use fixture::*;

#[test]
#[trace("FR-621-AC-34", "FR-621-AC-35", "FR-895-AC-58")]
fn mixed_item_number_policy_uses_original_positions_and_keeps_protected_hints(
) -> Result<(), crate::NativeProtocolPrefixRefusal> {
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
        ordinary(&original_budget(1_000_000), &bytes, &original)?,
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
                ordinary(&original_budget(1_000_000), &bytes, &original),
                Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
                    if pointer == expected
            ),
            "candidate labels and array contents never select the ordinary policy"
        );
    }
    let outside = br#"{"extra":1.25,"items":[{"payload":1.25},{"payload":2.50}]}"#;
    assert!(matches!(
        ordinary_under(
            &original_budget(1_000_000),
            u64::MAX,
            &Cancel::new(),
            outside,
            &original,
            &|_| true,
        ),
        Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
            if pointer == "/extra"
    ));
    let extra = br#"{"items":[{"payload":1.25},{"payload":2.50},{"payload":9.75}]}"#;
    assert!(matches!(
        ordinary_under(
            &original_budget(1_000_000),
            u64::MAX,
            &Cancel::new(),
            extra,
            &original,
            &|position| position == 0 || position == 2,
        ),
        Err(crate::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer })
            if pointer == "/items/2/payload"
    ));
    Ok(())
}
#[test]
#[trace("FR-621-AC-35", "FR-895-AC-57", "FR-895-AC-58")]
fn mixed_item_number_reads_keep_route_storage_bounds_and_cancellation(
) -> Result<(), crate::NativeProtocolPrefixRefusal> {
    let original = json!({"items":[{},{"payload":2}]});
    let bytes = br#"{"items":[{"ratio":1.25,"small":1e-7},{"payload":2}]}"#;
    let read = |storage: u64, cancel: &Cancel, ordinary_item: &dyn Fn(usize) -> bool| {
        ordinary_under(
            &original_budget(1_000_000),
            storage,
            cancel,
            bytes,
            &original,
            ordinary_item,
        )
    };
    let first = |position: usize| position == 0;
    read(u64::MAX, &Cancel::new(), &first)?;

    // The smallest live-storage bound that admits the read: one byte less is
    // a storage stop that keeps the kernel's own stop.
    let (mut low, mut high) = (0_u64, 1_u64 << 24);
    while low < high {
        let mid = low + (high - low) / 2;
        if read(mid, &Cancel::new(), &first).is_ok() {
            high = mid;
        } else {
            low = mid + 1;
        }
    }
    assert!(low > 0);
    read(low, &Cancel::new(), &first)?;
    assert!(matches!(
        read(low - 1, &Cancel::new(), &first),
        Err(crate::NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::Physical(_),
            ..
        })
    ));

    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let error = read(u64::MAX, &cancel, &first).unwrap_err();
        assert!(matches!(
            error,
            crate::NativeProtocolPrefixRefusal::Stopped {
                stop: filament_exact::Stop::Cancelled { cause: stopped },
                ..
            } if stopped == cause
        ));
    }
    Ok(())
}
