// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::reference_fixture as domain;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{admit_current_snapshot, DocumentRef, ObservationLimits};
use serde_json::json;

pub(crate) struct Fixture {
    // Keep the original checked closure through the fixture's lifetime.
    pub(crate) _compiled: crate::spine::ComposedUnit,
    pub(crate) objects: ObjectEnvironment,
}

pub(crate) fn fixture(work: Option<u64>) -> Fixture {
    let bounds = crate::route::test_bounds();
    let storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Builder,
        crate::route::DEFAULT_BUILDER_BYTES,
    );
    let packages = fsl_model_intake::package_input(
        [domain::DOMAIN_PACKAGE.as_bytes()],
        &bounds,
        &storage,
    )
    .unwrap();
    let mut limits = crate::spine::SpineLimits::default();
    if let Some(work) = work {
        limits.model.work_units = work;
    }
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nmodel Config = {:?};\nfunction keep using v(x: Config::ConfigVersion): Config::ConfigVersion pure {{ x }}\n",
        domain::PACKAGE_IDENTITY
    );
    let compiled = crate::spine::compose(
        fsl_foundation::SourceIdentity::new("test", "canonical-run-accounting"),
        "canonical-run.native",
        text.as_bytes(),
        &packages,
        &crate::spine::DependencyInput::default(),
        limits,
    )
    .expect("genuine source checking and selected model admission");
    let selected = DocumentRef {
        authority: "test".into(),
        identity: "canonical-current".into(),
    };
    let snapshot = json!({
        "format":"filament.state.snapshot/v1", "identity":{"authority": selected.authority,"identity":selected.identity},
        "observation":"current","anchor":{"kind":"handler","name":"read"},
        "model":{"identity":domain::PACKAGE_IDENTITY},
        "populations":[{"population":"ix://example/config-version/config_history","complete":true,
            "objects":[{"key":"雪","type":"ix://example/config-version/ConfigVersion",
                "fields":{"versionNumber":{"integer":"2"},"parent":{"absent":{}}}}]}]
    });
    let provisions = std::collections::BTreeMap::from([(
        selected.clone(),
        serde_json::to_vec(&snapshot).unwrap(),
    )]);
    let checked = &compiled.package;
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
    .expect("genuine snapshot admission");
    Fixture {
        _compiled: compiled,
        objects,
    }
}
