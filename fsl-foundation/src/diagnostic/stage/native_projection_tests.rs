// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original typed stage cause's controlled projection parity.

use super::*;
use filament_semantic_value::catalog::projection::catalog_fields;
use ix_trace_rs::trace;

#[trace("FR-226-AC-13", "FR-255-AC-2", "FSpec-FR-331-AC-80")]
#[test]
fn original_stage_counter_keeps_wide_value_and_native_fields() {
    let cause = LimitExceeded::new(Setting::IdentityInputBytes, 7, u128::MAX);
    let expected = cause.catalog_fields().unwrap();
    let (bounds, storage) = crate::test_context::context();
    let native = catalog_fields(&cause, &bounds, &storage, &mut |_| {
        Ok::<_, core::convert::Infallible>(())
    })
    .unwrap()
    .unwrap()
    .unwrap();
    assert_eq!(native.len(), expected.len());
    for (key, value) in &expected {
        assert_eq!(native.get(key), Some(value.as_str()));
    }
}
