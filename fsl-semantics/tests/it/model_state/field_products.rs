// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native field products: owner sharing, not H acceptance evidence.

use std::sync::Arc;

use ix_trace_rs::trace;

#[trace("FR-120-AC-29")]
#[test]
fn shared_native_fields_preserve_the_original_product_and_its_model_owner() {
    let fixture = super::fixture();
    let key = super::config_version_key();
    let original = fixture
        .model
        .fields(&key, &crate::kernel::bounds(), &crate::kernel::storage())
        .expect("original field getter")
        .expect("the real declared object type");
    let first = fixture
        .model
        .fields_shared(&key, &crate::kernel::bounds(), &crate::kernel::storage())
        .expect("shared native getter")
        .expect("the same declared object type");
    let second = fixture
        .model
        .fields_shared(
            &key.clone(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("repeat native getter")
        .expect("the same declared object type");
    assert!(
        Arc::ptr_eq(&first, &second),
        "the original native vector is shared"
    );
    assert_eq!(first.len(), original.len());
    for (actual, expected) in first.iter().zip(&original) {
        assert_eq!(actual.key, expected.key);
        assert_eq!(actual.name, expected.name);
        assert_eq!(actual.value_type, expected.value_type);
        assert_eq!(actual.optional, expected.optional);
    }
    let independent = super::fixture();
    let foreign = independent
        .model
        .fields_shared(&key, &crate::kernel::bounds(), &crate::kernel::storage())
        .expect("independent native getter")
        .expect("its actual declared object type");
    assert!(
        !Arc::ptr_eq(&first, &foreign),
        "an independently constructed equal model has its own native product"
    );
    let missing = filament_checked::key::DeclarationKey {
        package: key.package,
        node: "not-a-declaration-of-this-model".to_owned(),
    };
    assert!(fixture
        .model
        .fields_shared(
            &missing,
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )
        .expect("native unknown-key result")
        .is_none());
}
