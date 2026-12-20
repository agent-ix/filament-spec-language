// SPDX-License-Identifier: AGPL-3.0-or-later
//! Genuine call-world acceptance for canonical conversion accounting.

use crate::reference_codec::ReferenceCodec;
use filament_exact::{Cancel, StorageBudget, StorageClass};
use fsl_package::ReferenceCatalog;
use serde_json::json;
use super::fixture::fixture;

/// Trace: FR-650-AC-21
#[test]
#[ignore = "QSL-4939: section 7 removes the separate paid-work denial from reference catalog conversion"]
fn canonical_run_catalog_preserves_normalization_work_denial() {}

/// Review FND-003: zero conversion allowance stops before collection staging.
#[test]
#[ignore = "QSL-4939: section 7 removes the separate conversion-work denial before collection allocation"]
fn review_fix_canonical_staging_admits_conversion_before_allocation() {}

/// Review FND-002: a genuine catalog obeys the caller rather than a hidden64.
#[test]
fn review_fix_codec_depth_policy_has_no_implicit_ceiling() {
    let fixture = fixture(None);
    let models = fixture._compiled.models.selected_models();
    let bounds = crate::route::test_bounds();
    let storage = StorageBudget::new(StorageClass::Builder, crate::route::DEFAULT_BUILDER_BYTES);
    let catalog = ReferenceCatalog::from_checked_call(
        &fixture._compiled.package,
        models,
        &bounds,
        &storage,
    )
    .unwrap();
    let codec = ReferenceCodec::for_checked_call(
        &catalog,
        &fixture._compiled.package,
        models,
        &fixture.objects,
    )
    .unwrap();
    let mut value = json!({"type":"integer","value":"5"});
    for _ in 0..100 {
        value = json!({"type":"sequence","elements":[value]});
    }
    let cancel = Cancel::new();
    let bounds = crate::route::test_bounds();
    let storage = StorageBudget::new(StorageClass::Builder, 10_000_000);
    let resources = crate::reference_budget::ReferenceResources::new(&bounds, &storage);
    assert!(matches!(
        codec.encode_value(&value, resources, 63),
        Err(crate::ReferenceCodecError::Refused {
            reason: crate::ReferenceFailure::DepthLimit,
            ..
        })
    ));
    assert_eq!(
        codec
            .encode_value(&value, resources, usize::MAX)
            .unwrap(),
        value
    );
}
