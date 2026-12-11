// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original checked source fixture for direct term controls.

use filament_exact::Cancel;
use fsl_foundation::source::SourceIdentity;
use fsl_semantics::check::SourceCheckedGraph;

pub(super) fn graph() -> SourceCheckedGraph {
    let source = SourceIdentity::new("test", "direct-hybrid-source");
    let bytes = br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
record Anchor { level: Boolean; }
"#;
    let cancel = Cancel::new();
    let limits = fsl_replay::spine::SpineLimits::default();
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let dependencies = fsl_replay::spine::DependencyInput::default();
    let parsed = fsl_replay::spine::parse(
        &fsl_replay::spine::ParseRequest {
            source: &source,
            path: "direct.native",
            bytes,
        },
        limits.source,
        &cancel,
    )
    .expect("the authored source parses")
    .into_value();
    let models = fsl_replay::spine::select(&parsed, &packages, limits.model, &cancel)
        .expect("the source has no model inputs")
        .into_value();
    fsl_replay::spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "direct-hybrid-source".to_owned(),
            &models,
            &dependencies,
            limits,
            &cancel,
        ),
    )
    .expect("the authored record checks")
    .into_value()
    .package()
    .checker_record()
    .clone()
}
