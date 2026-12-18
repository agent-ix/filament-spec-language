// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary model input for the real native-allocation controls.

pub(crate) fn request<'a>(
    package: &'a fsl_package::CheckedPackage,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
) -> crate::simulation::model::ModelSimulationRequest<'a> {
    use crate::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, PopulationUniverse,
    };
    ModelSimulationRequest {
        input: ModelCheckInput::source(package),
        packages,
        snapshots,
        initial: vec![crate::test_native_clock::identity()],
        universes: vec![PopulationUniverse {
            population: crate::test_native_clock::key(crate::test_native_clock::CLOCKS, "calls"),
            keys: vec!["c1".to_owned()],
        }],
        limits: crate::simulation::model::SubjectRunLimits {
            normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            evaluation_live_occurrences: 1_048_576,
            accounting_work_units: 1_000_000,
            meter: fsl_semantics::check::SCALAR_LIMITS_UNLIMITED,
            emit: fsl_package::EmitLimits::fixture(),
        },
    }
}
