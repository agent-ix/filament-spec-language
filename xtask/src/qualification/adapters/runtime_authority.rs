// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed fixture staging and native plan-authority construction (FR-1062).

#[path = "runtime_authority_input.rs"]
mod input;

use std::fs;
use std::path::Path;

use filament_contract_model::{
    CheckedPackageReadLimits, NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource,
};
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

use super::super::Expected;
use super::{Execution, Failure, InputFile, InputKind, Inputs, Partition};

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

/// Locate exactly one bounded fixture input and reject mixed native/call modes.
#[implements("FR-1062-AC-1")]
#[ix_trace_rs::string_edge]
pub(super) fn request<'a>(
    inputs: &'a Inputs<'_>,
) -> Result<Option<(&'a InputFile, &'a [u8])>, Failure> {
    let mut selected = None;
    let mut native = false;
    let mut other_fixture = false;
    for (file, bytes) in &inputs.files {
        if file.kind != InputKind::Input {
            continue;
        }
        let document = fsl_command::unique_json::read(bytes)
            .map_err(|message| Failure::decode(&file.path, message))?;
        native |= document
            .get("format")
            .and_then(serde_json::Value::as_str)
            .is_some_and(|format| matches!(format, "native-run/1" | "native-analyze/1"));
        other_fixture |= document.get("fixture").and_then(serde_json::Value::as_str)
            == Some(fsl_conformance::runtime_owner_input::CLOSED_POPULATION_QUERY);
        if document.get("fixture").and_then(serde_json::Value::as_str)
            == Some(fsl_conformance::runtime_owner_input::PLAN_AUTHORITY)
        {
            if selected.is_some() {
                return Err(Failure::decode(
                    "/input/files",
                    "multiple plan-authority fixtures",
                ));
            }
            selected = Some((*file, bytes.as_slice()));
        }
    }
    if selected.is_some()
        && (native
            || other_fixture
            || inputs
                .files
                .iter()
                .any(|(file, _)| file.kind == InputKind::Call))
    {
        return Err(Failure::decode(
            "/input/files",
            "plan authority, native requests and call inputs are exclusive",
        ));
    }
    Ok(selected)
}

/// Map every explicit original ceiling into the actual owner type once.
#[implements("FR-1062-AC-2", "FR-1063-AC-1")]
pub(super) fn observation_limits(bounds: [usize; 13]) -> filament_observation::authority::Limits {
    let [max_input_bytes, max_output_bytes, max_depth, max_string_bytes, max_population_entries, max_positions, max_capture_bindings, max_required_sources, max_bundle_components, max_replacements, max_conflicts, max_lineage_children, max_visited_fields] =
        bounds;
    filament_observation::authority::Limits {
        max_input_bytes,
        max_output_bytes,
        max_depth,
        max_string_bytes,
        max_population_entries,
        max_positions,
        max_capture_bindings,
        max_required_sources,
        max_bundle_components,
        max_replacements,
        max_conflicts,
        max_lineage_children,
        max_visited_fields,
    }
}

/// Complete fixture execution uses the existing full-value comparator.
#[implements("FR-1062-AC-1", "FR-1062-AC-2", "FR-1062-AC-3")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    expected: &Expected,
    compilation: SpineLimits,
) -> Result<Execution, Failure> {
    if !matches!(expected, Expected::Value { .. }) {
        return Err(Failure::decode(
            "/expected",
            "typed authority fixtures require a complete expected value observation",
        ));
    }
    let input =
        input::PlanInput::read(bytes).map_err(|message| Failure::decode("/fixture", message))?;
    let observation = observation_limits(input.authority_limits);
    let [read_bytes, nodes, edges, occurrences, diagnostics, work] = input.read_limits;
    let validation = PlanAuthorityValidationCaps {
        read: CheckedPackageReadLimits {
            bytes: read_bytes,
            nodes,
            edges,
            occurrences,
            diagnostics,
            work,
        },
        order: quire_canonical::Limits::new(input.order_bytes),
    };
    let [work, storage, read_storage] = input.budget;
    let mut budget = NativeJoinBudget::new(work, storage).with_read_storage_limit(read_storage);
    let locus = NativeJoinLocus {
        source: NativeJoinLocusSource::ReachedRow(input.locus.0),
        form: "fsl_authority_selection",
    };
    let cancel = Cancel::new();
    let native = admit(
        inputs,
        file,
        bytes,
        compilation,
        observation,
        validation,
        &mut budget,
        locus,
        &cancel,
    )?;
    let actual = super::runtime_authority_observation::observe(&native, &budget)?;
    Ok(Execution {
        actual,
        bytes: None,
        partition: Partition::Result,
    })
}

#[cfg(test)]
#[path = "runtime_authority_component_tests.rs"]
mod component_tests;
