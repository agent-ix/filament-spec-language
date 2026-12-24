// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single-source fixtures for private checker cases.

use super::{
    parse, select, AdmittedModels, CheckedUnit, DependencyInput, EmittedUnit, ParseRequest,
    SpineLimits, UnitCheckOptions,
};
use filament_exact::Cancel;
use fsl_foundation::SourceIdentity;
use fsl_package_base as pkg;
use fsl_replay_spine::spine::source_fixture::{fixture_check, fixture_package};
use std::sync::Arc;

/// One unit through all four operations, over a handle nobody cancels: the
/// compile the spine's unit tests use to build their fixtures. Production
/// callers compose the operations themselves.
#[derive(Debug)]
pub struct ComposedUnit {
    /// The S4 in-process package.
    pub package: Arc<pkg::CheckedPackage>,
    /// The emitted wire bytes for the compiled package.
    pub emitted: pkg::EmittedPackage,
    /// The source and evidence retained with the emitted package.
    pub emitted_unit: EmittedUnit,
    /// The checked unit returned by S3 and S4.
    pub checked: CheckedUnit,
    /// The admitted model set selected for this unit.
    pub models: AdmittedModels,
}

/// [`ComposedUnit`] of `bytes` under `limits`.
pub fn compose(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
) -> Result<ComposedUnit, super::FrontEndFailure> {
    let cancel = Cancel::new();
    let parsed = parse(
        &ParseRequest {
            source: &source,
            path,
            bytes,
        },
        limits.source,
        &cancel,
    )?
    .into_value();
    let (models, checked, emitted) = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        let models = select(&parsed, packages, limits.model, ctx.bounds(), ctx.builder())?
            .into_value();
        let checked = fixture_check(
            (&parsed).into(),
            UnitCheckOptions::new(
                "fixture".to_owned(),
                &models,
                dependencies,
                limits,
                ctx.bounds(),
                ctx.builder(),
            ),
        )?
        .into_value();
        // E4 takes the handle the check prepared its source-use owner under.
        let emitted =
            fixture_package(&checked, &[], limits.package, ctx.bounds().cancel())?.into_value();
        Ok::<_, super::FrontEndFailure>((models, checked, emitted))
    })?;
    let emitted_package = emitted.package().clone();
    Ok(ComposedUnit {
        emitted: emitted_package,
        emitted_unit: emitted,
        package: checked.shared_package().clone(),
        checked,
        models,
    })
}
