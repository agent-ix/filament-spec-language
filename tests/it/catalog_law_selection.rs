// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-110-AC-16 / TC-3217: a checked unit records its selected floor law in
//! the emitted package's definition-selection lock.

use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{PackageLimits, package};
use ix_trace_rs::trace;
use serde_json::Value;

#[trace("TC-3217", "FR-110-AC-16")]
#[test]
fn emitted_floor_law_is_a_definition_selection() {
    let source = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "profile v = \"filament.value.complete/v1\";\n",
        "profile floor = \"filament.value.integer-division.floor/v1\";\n",
        "function quotient using v(a: Integer, b: Integer): Integer pure ",
        "{ if b != 0 then a div b else 0 }\n",
    );
    let packages = fsl_semantics::model::intake::package_input(std::iter::empty::<&[u8]>())
        .expect("no selected model is needed");
    let checked = crate::support::front_end::checked(
        SourceIdentity::new("test", "fr-110-ac-16-floor"),
        "floor.native",
        source.as_bytes(),
        &packages,
        &fsl_replay::DependencyInput::default(),
    )
    .expect("the unit checks under the floor division law");
    let emitted = package(
        &checked,
        PackageLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .expect("the checked unit emits")
    .into_value();
    let wire: Value = serde_json::from_slice(emitted.package().bytes()).expect("package JSON");
    let selections = wire["lock"]["definition_selections"]
        .as_array()
        .expect("definition selections are an array");
    assert!(
        selections.iter().any(|selection| {
            selection["authority"] == "filament"
                && selection["identity"] == "filament.value.integer-division.floor/v1"
        }),
        "the lock records the selected floor law: {selections:?}"
    );
}
