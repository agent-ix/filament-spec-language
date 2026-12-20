// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-081 identity boundaries (TC-216 and TC-217).

use filament_checked::model::domain_package::DomainPackageRef;
use fsl_foundation::IntakeLimits;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::DomainPackage;
use fsl_semantics::model::intake::{admit, read_domain_package};
use fsl_semantics::model::normalize::{normalize, EffectiveView, NormalizeOutcome};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::process::Command;

use crate::tc235_k2;

fn domain_package(document: &Value) -> DomainPackage {
    let bytes = serde_json::to_vec(document).expect("the K2 document serializes");
    let offered =
        crate::package_input([bytes.as_slice()]).expect("the package input is well formed");
    let selection = DomainPackageRef {
        identity: tc235_k2::PACKAGE.to_owned(),
    };
    let (_, admitted) = admit(
        selection.identity.as_str(),
        &offered,
        IntakeLimits::default(),
    )
    .expect("the package bytes admit");
    crate::kernel::read_domain_package(selection, &admitted).expect("the domain package reads")
}

fn normalized(document: &Value) -> EffectiveView {
    match crate::kernel::normalize(
        &domain_package(document),
        ModelNormalizationLimits::UNLIMITED,
    ) {
        NormalizeOutcome::Completed(view) => view,
        other => panic!("the domain package normalizes, got {other:?}"),
    }
}

fn identity_output(document: &Value) -> String {
    format!("{:?}", normalized(document).declarations())
}

#[trace("TC-216", "FR-081-AC-4")]
#[test]
fn changing_only_a_display_name_preserves_keys_identities_and_order() {
    let original = tc235_k2::k2();
    let renamed = tc235_k2::mutate_k2(|document| {
        tc235_k2::type_named_mut(document, "Order")["displayName"] = json!("Sales Order (legacy)");
    });

    let original_view = normalized(&original);
    let renamed_view = normalized(&renamed);
    assert_eq!(
        original_view.declarations(),
        renamed_view.declarations(),
        "displayName does not contribute to original keys, effective identities or ordering"
    );
}

#[trace("TC-217", "FR-081-AC-5")]
#[test]
fn an_intervening_package_does_not_change_normalization_results() {
    if let Some(expected) = std::env::var_os("FSL_TC217_EXPECTED_OUTPUT") {
        let expected = expected
            .into_string()
            .expect("the expected normalized identities are UTF-8");
        assert_eq!(
            expected,
            identity_output(&tc235_k2::k2()),
            "the independent process produces the same normalized identities"
        );
        return;
    }

    let package = tc235_k2::k2();
    let before = identity_output(&package);

    let mut unrelated = package.clone();
    unrelated["types"]
        .as_array_mut()
        .expect("types are an array")
        .push(tc235_k2::declaration(
            "Other",
            "thing",
            json!({
                "identityFields": [tc235_k2::id("Other/id")],
                "fields": [tc235_k2::field("Other", "id", "ix://filament/native/UUID")],
            }),
        ));
    let _ = identity_output(&unrelated);

    assert_eq!(before, identity_output(&package));

    let output = Command::new(std::env::current_exe().expect("the test executable path"))
        .arg("--exact")
        .arg("model_identity_contracts::an_intervening_package_does_not_change_normalization_results")
        .arg("--nocapture")
        .env("FSL_TC217_EXPECTED_OUTPUT", &before)
        .output()
        .expect("the isolated test process starts");
    assert!(
        output.status.success(),
        "the isolated test process succeeds; stdout: {}; stderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
}
