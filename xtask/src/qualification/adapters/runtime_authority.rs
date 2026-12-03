// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed fixture staging and native plan-authority construction (FR-1062).

#[path = "runtime_authority_input.rs"]
mod input;

use std::fs;
use std::path::Path;

use filament_contract_model::{NativeJoinBudget, NativeJoinLocus};
use fsl_analyze::monitor_root::{
    AdmittedPlanAuthority, PlanAuthorityValidationCaps, PlanRootRefusal,
};
use fsl_conformance::runtime_authority::{
    admit_plan_authority, PlanAuthorityQualificationError, ProgressInput,
};
use fsl_replay::{spine::SpineLimits, Cancel};
use fsl_semantics::{
    library::LibraryName,
    model::{intake, normalize::ModelRefusal},
};
use ix_trace_rs::implements;

use super::{Failure, InputFile, Inputs};

/// Native failures remain typed and separate from malformed fixture ingress.
#[derive(Debug, thiserror::Error)]
pub(super) enum OwnerRefusal {
    #[error("model admission refused")]
    Model(ModelRefusal),
    #[error(transparent)]
    Root(#[from] PlanRootRefusal),
    #[error(transparent)]
    Authority(#[from] PlanAuthorityQualificationError),
}

/// Admit a closed fixture through the real model, plan-root and authority owners.
/// The inner result retains semantic owner failures; the outer result is ingress.
#[allow(clippy::too_many_arguments)]
#[implements("FR-1062-AC-1", "FR-1062-AC-2", "FR-1060-AC-1", "FR-1060-AC-2")]
pub(super) fn admit(
    inputs: &Inputs<'_>,
    request_file: &InputFile,
    request_bytes: &[u8],
    compilation: SpineLimits,
    observation: filament_observation::authority::Limits,
    validation: PlanAuthorityValidationCaps,
    budget: &mut NativeJoinBudget,
    locus: NativeJoinLocus,
    cancel: &Cancel,
) -> Result<Result<AdmittedPlanAuthority, OwnerRefusal>, Failure> {
    let input = input::PlanInput::read(request_bytes)
        .map_err(|error| Failure::decode("/fixture", error))?;
    let references = input
        .references()
        .map_err(|error| Failure::decode("/fixture/events", error))?;
    let directory =
        super::listed_request_directory(inputs, request_file, request_bytes, &references)?;
    let relative = Path::new(&request_file.path)
        .parent()
        .unwrap_or(Path::new(""));
    let root = directory.path().join(relative);
    let read = |path: &str| {
        fs::read(root.join(path)).map_err(|error| Failure::io(path, error.to_string()))
    };
    let program = read(&input.program)?;
    let model_bytes = input
        .models
        .iter()
        .map(|path| read(path))
        .collect::<Result<Vec<_>, _>>()?;
    let progress = read(&input.progress)?;
    let events = input.events.as_str().map(read).transpose()?;
    let (checked_source, checked_claim) = input
        .checked_selection()
        .map_err(|error| Failure::decode("/fixture/checked_claim", error))?;
    let package = LibraryName::new(&input.package)
        .map_err(|error| Failure::decode("/fixture/package", error.to_string()))?;
    let packages = match intake::package_input(model_bytes.iter().map(Vec::as_slice)) {
        Ok(packages) => packages,
        Err(error) => return Ok(Err(OwnerRefusal::Model(error))),
    };
    let root = match input.emit(&program, &packages, &package, compilation, cancel) {
        Ok(root) => root,
        Err(error) => return Ok(Err(OwnerRefusal::Root(error))),
    };
    Ok(admit_plan_authority(
        root,
        &checked_source,
        &checked_claim,
        ProgressInput {
            request: &progress,
            events: events.as_deref(),
            limits: observation,
        },
        validation,
        budget,
        locus,
    )
    .map_err(OwnerRefusal::Authority))
}
