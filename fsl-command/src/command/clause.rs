// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-312: turn one closed native-run clause selection into a spine request.

use std::collections::BTreeMap;

use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{
    ClauseRunRequest, ClauseRunSource, DependencyInput, SpineLimits, SuppliedLibrary,
    SuppliedObservation,
};
use fsl_replay_spine::spine::{ClauseReadError, ClauseRequestParts};

use super::{wire, FormalSource, Intake, Result, RunCause};

fn invalid(member: impl Into<String>, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: member.into(),
        reason: reason.into(),
    }
}

fn observation(intake: &mut Intake<'_>, key: &str, file: &str) -> Result<SuppliedObservation> {
    let remaining = intake.remaining;
    let bytes = intake.file(file, remaining)?;
    let mut observation = SuppliedObservation::from_document(key, bytes)
        .map_err(|error| invalid(error.at, error.reason))?;
    observation.path = Some(file.to_owned());
    Ok(observation)
}

pub(super) fn read(
    intake: &mut Intake<'_>,
    request: &wire::Request,
    clause: &wire::ClauseRun,
    source: FormalSource,
    limits: SpineLimits,
    value_limits: filament_exact::ValueLimits,
    observation_override: Option<fsl_semantics::model::observation::ObservationLimits>,
) -> Result<ClauseRunRequest> {
    let source_identity = source.source().identity().clone();
    let run_source = ClauseRunSource::Program {
        identity: source_identity.clone(),
        path: source.source().path().to_owned(),
        bytes: source.source().text().as_bytes().to_vec(),
    };
    read_with_source(
        intake,
        request,
        clause,
        source_identity,
        run_source,
        limits,
        value_limits,
        observation_override,
    )
}

#[cfg(feature = "filament-extraction")]
pub(super) fn read_extracted(
    intake: &mut Intake<'_>,
    request: &wire::Request,
    clause: &wire::ClauseRun,
    source: FormalSource,
    extracted: fsl_source::ExtractedSource,
    limits: SpineLimits,
    value_limits: filament_exact::ValueLimits,
    observation_override: Option<fsl_semantics::model::observation::ObservationLimits>,
) -> Result<ClauseRunRequest> {
    let source_identity = source.source().identity().clone();
    read_with_source(
        intake,
        request,
        clause,
        source_identity,
        ClauseRunSource::Extracted(extracted),
        limits,
        value_limits,
        observation_override,
    )
}

/// A clause run over `unit`, a native program text written from a Filament
/// clause, against `packages`, the domain package its bundle lowers to.
#[cfg(feature = "filament-extraction")]
pub(super) fn read_inventory_unit(
    intake: &mut Intake<'_>,
    request: &wire::Request,
    clause: &wire::ClauseRun,
    source: &FormalSource,
    unit: String,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    limits: SpineLimits,
    value_limits: filament_exact::ValueLimits,
    observation_override: Option<fsl_semantics::model::observation::ObservationLimits>,
) -> Result<ClauseRunRequest> {
    let source_identity = source.source().identity().clone();
    let run_source = ClauseRunSource::Program {
        identity: source_identity.clone(),
        path: source.source().path().to_owned(),
        bytes: unit.into_bytes(),
    };
    let mut run = read_with_source(
        intake,
        request,
        clause,
        source_identity,
        run_source,
        limits,
        value_limits,
        observation_override,
    )?;
    run.packages = packages;
    Ok(run)
}

pub(super) struct ObservationInputs {
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    pub dependencies: DependencyInput,
    pub observations: BTreeMap<String, SuppliedObservation>,
    pub observation_limits: fsl_semantics::model::observation::ObservationLimits,
}

/// Admit the program's model, library and observation inputs without choosing
/// a clause or applying any selection-specific snapshot-role requirement.
pub(super) fn read_observation_inputs(
    intake: &mut Intake<'_>,
    request: &wire::Request,
    observation_files: &BTreeMap<String, String>,
    requested_limits: Option<&fsl_replay::spine::ObservationLimitsWire>,
    observation_override: Option<fsl_semantics::model::observation::ObservationLimits>,
) -> Result<ObservationInputs> {
    if observation_override.is_some() && requested_limits.is_some() {
        return Err(invalid(
            "observation_limits",
            "request member and an observation limit override were both supplied",
        ));
    }
    if request
        .models
        .iter()
        .any(|model| !super::is_model_input_format(model))
    {
        return Err(invalid("models", "expected semantic-ir/2.0.0"));
    }
    let documents = request
        .models
        .iter()
        .enumerate()
        .map(|(index, model)| intake.source(&model.source, &format!("models[{index}].source")))
        .collect::<Result<Vec<_>>>()?;
    let packages = super::package_input_from_selected_models(intake, &request.models, &documents)
        .map_err(|cause| match cause {
        RunCause::ClauseRequest { member, reason } => invalid(member, reason),
        cause => cause,
    })?;
    let libraries = request
        .libraries
        .iter()
        .enumerate()
        .map(|(index, library)| {
            Ok((
                library,
                intake.source(&library.source, &format!("libraries[{index}].source"))?,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    let dependencies =
        DependencyInput::new(libraries.iter().map(|(library, read)| SuppliedLibrary {
            identity: library.identity.clone(),
            source: read.source().identity().clone(),
            path: read.source().path().to_owned(),
            bytes: read.source().text().as_bytes().to_vec(),
        }))
        .map_err(|error| invalid("libraries", error.to_string()))?;
    let observation_limits = match observation_override {
        Some(limits) => limits,
        None => fsl_replay::spine::ObservationLimitsWire::resolve(requested_limits)
            .map_err(|error| invalid(error.at, error.reason))?,
    };
    let mut by_file = BTreeMap::<String, SuppliedObservation>::new();
    let mut observations = BTreeMap::new();
    for (key, file) in observation_files {
        let observed = if let Some(existing) = by_file.get(file) {
            existing.clone()
        } else {
            let observed = observation(intake, key, file)?;
            by_file.insert(file.clone(), observed.clone());
            observed
        };
        observations.insert(key.clone(), observed);
    }
    Ok(ObservationInputs {
        packages,
        dependencies,
        observations,
        observation_limits,
    })
}

fn read_with_source(
    intake: &mut Intake<'_>,
    request: &wire::Request,
    clause: &wire::ClauseRun,
    source_identity: SourceIdentity,
    source: ClauseRunSource,
    limits: SpineLimits,
    value_limits: filament_exact::ValueLimits,
    observation_override: Option<fsl_semantics::model::observation::ObservationLimits>,
) -> Result<ClauseRunRequest> {
    let ObservationInputs {
        packages,
        dependencies,
        observations,
        observation_limits,
    } = read_observation_inputs(
        intake,
        request,
        &clause.observations,
        clause.observation_limits.as_ref(),
        observation_override,
    )?;
    let ledger = clause
        .selection
        .ledger_path()
        .map(|path| {
            let bytes = intake.file(path, intake.remaining)?;
            fsl_replay_spine::spine::read_ledger(&bytes, intake.bounds(), intake.storage())
                .map_err(|stop| intake.stop(stop))?
                .map_err(|error| invalid(error.at, error.reason))
        })
        .transpose()?;
    // The selection is decoded first, so a correction member off a
    // timestamped trace refuses naming the member before any file is read
    // (FR-985).
    let mut selection = clause
        .selection
        .into_parts()
        .map_err(|error| invalid(error.at, error.reason))?;
    // FR-526, FR-975: the evidence ledger file a prior run wrote, read once
    // here.
    let evidence_ledger = clause
        .selection
        .correction()
        .and_then(|(_, path, _)| path)
        .map(|path| {
            let bytes = intake.file(path, intake.remaining)?;
            fsl_replay::spine::read_evidence_ledger(&bytes)
                .map_err(|error| invalid("evidence_ledger", error.to_string()))
        })
        .transpose()?;
    if let fsl_replay::spine::ClauseSelectionPartsKind::Temporal {
        trace: fsl_replay::spine::TemporalTraceParts::Timestamped(timestamped),
        ..
    } = &mut selection
    {
        timestamped.late.evidence_ledger = evidence_ledger;
    }
    fsl_replay::spine::read_canonical_clause_run_request(
        ClauseRequestParts {
            package_name: super::package_name(&source_identity),
            source,
            packages,
            dependencies,
            observations,
            selection,
            limits,
            observation_limits,
            accounting: value_limits,
            cancel: intake.bounds().cancel().clone(),
            clocks: request.clocks.clone(),
            ledger,
        },
        request.limits.supplied.unwrap_or_default(),
        &intake.exec(),
    )
    .map_err(|error| match error {
        ClauseReadError::Invalid(error) => invalid(error.at, error.reason),
        ClauseReadError::Stopped(record) => super::stopped(record),
        ClauseReadError::KernelStop(stop) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
        }
    })
}
