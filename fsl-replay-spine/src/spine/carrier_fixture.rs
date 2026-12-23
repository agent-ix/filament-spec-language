// SPDX-License-Identifier: AGPL-3.0-or-later
pub(crate) fn with_carrier_codec(
    check: impl FnOnce(&crate::reference_codec::ReferenceCodec<'_, '_, '_>),
) {
    use filament_exact::{StorageBudget, StorageClass};
    use fsl_semantics::model::observation::{
        admit_current_snapshot, DocumentRef, ObservationLimits,
    };
    use serde_json::json;

    let bounds = crate::route::test_bounds();
    let storage = StorageBudget::new(StorageClass::Builder, 1_000_000);
    let packages = fsl_model_intake::package_input(
        [crate::reference_fixture::DOMAIN_PACKAGE.as_bytes()],
        &bounds,
        &storage,
    )
    .expect("fixture model package");
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
        crate::reference_fixture::PACKAGE_IDENTITY
    );
    let limits = crate::spine::SpineLimits::default();
    let compiled = crate::spine::compose(
        fsl_foundation::SourceIdentity::new("test", "carrier-resources"),
        "carrier-resources.native",
        source.as_bytes(),
        &packages,
        &crate::spine::DependencyInput::default(),
        limits,
    )
    .expect("checked native model and function");
    let selected = DocumentRef {
        authority: "test".to_owned(),
        identity: "carrier-current".to_owned(),
    };
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": selected.authority, "identity": selected.identity},
        "observation": "current", "anchor": {"kind": "handler", "name": "read"},
        "model": {"identity": crate::reference_fixture::PACKAGE_IDENTITY},
        "populations": [{"population": "ix://example/config-version/config_history",
            "complete": true, "objects": [{"key": "carrier",
                "type": "ix://example/config-version/ConfigVersion",
                "fields": {"versionNumber": {"integer": "2"}, "parent": {"absent": {}}}}]}]
    });
    let provisions = std::collections::BTreeMap::from([(
        selected.clone(),
        serde_json::to_vec(&snapshot).unwrap(),
    )]);
    let checked = &compiled.package;
    let models = compiled.models.selected_models();
    let (objects, _) = admit_current_snapshot(
        checked.checker_record().model_inputs(),
        checked.checked().scope().types(),
        &packages,
        limits.model,
        &provisions,
        &selected,
        ObservationLimits::default(),
        &bounds,
        &storage,
    )
    .expect("authentic call object environment");
    let catalog = super::ReferenceCatalog::from_checked_call(checked, models, &bounds, &storage)
        .expect("authentic checked-call catalog");
    let codec = crate::reference_codec::ReferenceCodec::for_checked_call(
        &catalog, checked, models, &objects,
    )
    .expect("catalog and environment agree");
    check(&codec);
}
