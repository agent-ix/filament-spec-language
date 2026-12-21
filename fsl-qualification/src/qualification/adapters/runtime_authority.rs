// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed fixture staging and native plan-authority construction (FR-1062).

#[path = "runtime_authority_input.rs"]
mod input;

use std::fs;
use std::path::Path;

use crate::runtime_authority::{
    admit_plan_authority, PlanAuthorityQualificationError, ProgressInput,
};
use filament_contract_model::CheckedPackageReadLimits;
use filament_exact::{Bounds, StorageBudget, StorageClass};
use fsl_analyze::monitor_root::{
    AdmittedPlanAuthority, PlanAuthorityValidationCaps, PlanRootRefusal,
};
use fsl_replay::{spine::SpineLimits, Cancel};
use fsl_semantics::{library::LibraryName, model::normalize::ModelRefusal};
use ix_trace_rs::implements;

use super::super::Expected;
use super::{panic_to_tool, Execution, Failure, InputFile, InputKind, Inputs, Partition};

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
fn admit<R>(
    inputs: &Inputs<'_>,
    request_file: &InputFile,
    request_bytes: &[u8],
    compilation: SpineLimits,
    observation: filament_observation::authority::Limits,
    validation: PlanAuthorityValidationCaps,
    bounds: &Bounds,
    storage: &StorageBudget,
    cancel: &Cancel,
    complete: impl FnOnce(
        Result<Result<AdmittedPlanAuthority, OwnerRefusal>, Failure>,
        &StorageBudget,
    ) -> R,
) -> R {
    macro_rules! ingress {
        ($operation:expr) => {
            match panic_to_tool(|| $operation) {
                Ok(value) => value,
                Err(failure) => return complete(Err(failure), storage),
            }
        };
    }
    let input =
        ingress!(input::PlanInput::read(request_bytes)
            .map_err(|error| Failure::decode("/fixture", error)));
    let references = ingress!(input
        .references()
        .map_err(|error| Failure::decode("/fixture/events", error)));
    let directory = ingress!(super::listed_request_directory(
        inputs,
        request_file,
        request_bytes,
        &references
    ));
    let relative = Path::new(&request_file.path)
        .parent()
        .unwrap_or(Path::new(""));
    let root_path = directory.path().join(relative);
    let read = |path: &str| {
        fs::read(root_path.join(path)).map_err(|error| Failure::io(path, error.to_string()))
    };
    let program = ingress!(read(&input.program));
    let model_bytes = ingress!(input
        .models
        .iter()
        .map(|path| read(path))
        .collect::<Result<Vec<_>, _>>());
    let progress = ingress!(read(&input.progress));
    let events = ingress!(input.events.as_str().map(read).transpose());
    let (checked_source, checked_claim) = ingress!(input
        .checked_selection(bounds, storage)
        .map_err(|error| match error {
            input::PlanInputError::Stopped(stop) => Failure::unclassified_kernel_stop(stop),
            error => Failure::decode("/fixture/checked_claim", error),
        }));
    let package = ingress!(LibraryName::new(&input.package)
        .map_err(|error| Failure::decode("/fixture/package", error.to_string())));
    let packages = match ingress!(Ok(fsl_model_intake::package_input(
        model_bytes.iter().map(Vec::as_slice),
        bounds,
        storage,
    ))) {
        Ok(packages) => packages,
        Err(fsl_semantics::model::intake::ReadFailure::Refused(error)) => {
            return complete(Ok(Err(OwnerRefusal::Model(error))), storage)
        }
        Err(fsl_semantics::model::intake::ReadFailure::Stopped(stop)) => {
            return complete(Err(Failure::unclassified_kernel_stop(stop)), storage)
        }
    };
    let root = match ingress!(Ok(input.emit(
        &program,
        &packages,
        &package,
        compilation,
        bounds,
        storage,
        cancel
    ))) {
        Ok(root) => root,
        Err(error) => return complete(Ok(Err(OwnerRefusal::Root(error))), storage),
    };
    let native = ingress!(Ok(admit_plan_authority(
        root,
        &checked_source,
        &checked_claim,
        ProgressInput {
            request: &progress,
            events: events.as_deref(),
            limits: observation
        },
        validation,
        bounds,
        storage,
    )
    .map_err(OwnerRefusal::Authority)));
    let report = complete(Ok(native), storage);
    // Original bytes, selections, native models and staging survive settlement.
    drop(packages);
    drop(directory);
    report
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
        let document = fsl_foundation::unique_json::read(bytes)
            .map_err(|message| Failure::decode(&file.path, message))?;
        native |= document
            .get("format")
            .and_then(serde_json::Value::as_str)
            .is_some_and(super::native_run::is_native_request_label);
        other_fixture |= document.get("fixture").and_then(serde_json::Value::as_str)
            == Some(crate::runtime_owner_input::CLOSED_POPULATION_QUERY);
        if document.get("fixture").and_then(serde_json::Value::as_str)
            == Some(crate::runtime_owner_input::PLAN_AUTHORITY)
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
#[implements("FR-350-AC-86")]
pub(super) fn with_settlement<R>(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    expected: &Expected,
    compilation: SpineLimits,
    cancel: &Cancel,
    settle: impl Fn(
        Result<Execution, Failure>,
        Option<&Result<AdmittedPlanAuthority, OwnerRefusal>>,
        Option<&StorageBudget>,
    ) -> R,
) -> R {
    if !matches!(expected, Expected::Value { .. }) {
        return settle(
            Err(Failure::decode(
                "/expected",
                "typed authority fixtures require a complete expected value observation",
            )),
            None,
            None,
        );
    }
    let input = match panic_to_tool(|| {
        input::PlanInput::read(bytes).map_err(|message| Failure::decode("/fixture", message))
    }) {
        Ok(input) => input,
        Err(failure) => return settle(Err(failure), None, None),
    };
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
        order: filament_canonical::Limits::new(input.order_bytes),
    };
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        cancel,
    );
    let storage = StorageBudget::new(StorageClass::Workspace, input.storage_bytes);
    let report = admit(
        inputs,
        file,
        bytes,
        compilation,
        observation,
        validation,
        &bounds,
        &storage,
        cancel,
        |result, storage| match result {
            Err(failure) => settle(Err(failure), None, Some(storage)),
            Ok(native) => {
                let projected = panic_to_tool(|| {
                    super::runtime_authority_observation::observe(&native, &bounds, storage).map(
                        |actual| Execution {
                            actual,
                            bytes: None,
                            partition: Partition::Result,
                        },
                    )
                });
                let report = settle(projected, Some(&native), Some(storage));
                drop(native);
                report
            }
        },
    );
    drop(storage);
    report
}

#[cfg(test)]
#[path = "runtime_authority_component_tests.rs"]
mod component_tests;
