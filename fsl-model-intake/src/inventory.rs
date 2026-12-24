// SPDX-License-Identifier: AGPL-3.0-or-later
//! FCD-backed inventory intake into FSL model packages.
#![expect(
    clippy::result_large_err,
    reason = "typed ModelRefusal preserves declaration-key context without allocating on each refusal"
)]

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use crate::ModelPackageInput;
use agent_ix_extraction_frontend::{
    assemble, extract, is_blocked, lower_bundle, resolve, validate, ArtifactInput, Bundle,
    Diagnostic, Envelope, ModuleManifest, Refusal,
};
use filament_exact::{Cancel, CancelCause};
use fsl_semantics::model::normalize::ModelRefusal;
use ix_trace_rs::implements;

/// A supplied inventory could not be lowered to one admitted Semantic IR package.
#[derive(Debug, thiserror::Error)]
pub enum InventoryPackageFailure {
    /// The caller's intake-byte ceiling was reached before the FCD inventory
    /// parser ran.
    #[error("inventory input bytes exceed the configured limit: {0}")]
    InputLimit(fsl_foundation::diagnostic::LimitExceeded),
    /// An embedded FCD inventory limit was reached before the FCD parser ran.
    #[error("inventory exceeds FCD {limit}: {actual} > {maximum}")]
    FcdLimit {
        /// FCD `limits.json` key.
        limit: &'static str,
        /// Maximum accepted value.
        maximum: usize,
        /// Observed inventory value.
        actual: usize,
    },
    /// Cancellation was observed between bounded FCD stages.
    #[error("inventory intake was cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// FCD refused the inventory or one of its explicit module roots.
    #[error("inventory refused: {0}")]
    Bundle(Refusal),
    /// FCD's embedded lowering-limit file could not be read.
    #[error("FCD limits are invalid: {0}")]
    Limits(#[source] agent_ix_extraction_frontend::limits::LimitsError),
    /// FCD's lowering emitted blocking diagnostics.
    #[error("{} blocking lowering diagnostic(s): {}", .0.len(), describe_diagnostics(.0))]
    Lowering(Vec<Diagnostic>),
    /// FCD could not assemble its lowered package document.
    #[error("could not assemble inventory package: {0}")]
    Assemble(#[source] serde_json::Error),
    /// The assembled package failed FCD's Semantic IR validation.
    #[error("{} package validation diagnostic(s): {}", .0.len(), describe_diagnostics(.0))]
    Validation(Vec<Diagnostic>),
    /// FSL intake refused the validated Semantic IR document.
    #[error("package intake refused: {0:?}")]
    Intake(ModelRefusal),
    /// The caller's bounds, cancellation or storage stopped intake.
    #[error("package intake was stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

/// Each blocking diagnostic as `CODE at path:line: message`, so a refused
/// inventory names what blocked it. A non-blocking diagnostic is left out
/// unless nothing blocks.
fn describe_diagnostics(diagnostics: &[Diagnostic]) -> String {
    let blocking = diagnostics.iter().filter(|diagnostic| diagnostic.blocking);
    let rendered: Vec<String> = blocking
        .map(|diagnostic| {
            let place = diagnostic.locus.as_ref().map_or_else(String::new, |locus| {
                format!(" at {}:{}", locus.path, locus.start_line)
            });
            format!("{}{place}: {}", diagnostic.code, diagnostic.message)
        })
        .collect();
    if rendered.is_empty() {
        diagnostics
            .iter()
            .map(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.message))
            .collect::<Vec<_>>()
            .join("; ")
    } else {
        rendered.join("; ")
    }
}

/// The FR-056 package produced from one exact FCD inventory, with its
/// authored bundle identity and artifact declarations retained for checking.
#[derive(Clone, Debug)]
pub struct InventoryPackage {
    /// Domain package documents admitted by FSL model intake.
    pub input: ModelPackageInput,
    /// Identity of the FCD bundle's declared package.
    pub identity: String,
    /// Authored document id and object declaration, keyed by inventory path.
    pub artifacts: BTreeMap<String, InventoryArtifact>,
}

/// One artifact's FR-056 document identity and optional object type.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InventoryArtifact {
    /// Frontmatter `id`.
    pub id: String,
    /// Frontmatter `object`, absent for composed or non-object documents.
    pub object: Option<String>,
    /// Whether one of the supplied module manifests declares this object type.
    pub object_type_available: bool,
}

/// Build and admit a domain package from the exact supplied artifact bytes.
///
/// Artifact paths are labels only. FCD reads only `module_roots`, which are
/// explicit caller inputs; no bundle directory or ambient module search is
/// consulted. The resulting package is admitted through FR-056's existing
/// `package_input` path.
#[implements(
    "FR-355-AC-1",
    "FR-355-AC-2",
    "FR-355-AC-3",
    "FR-355-AC-5",
    "FR-355-AC-7"
)]
pub fn package_input_from_inventory(
    root: &Path,
    inventory: &[ArtifactInput<'_>],
    module_roots: &[PathBuf],
    intake_bytes: u64,
    cancel: &Cancel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<InventoryPackage, InventoryPackageFailure> {
    let limits = agent_ix_extraction_frontend::Limits::declared()
        .map_err(InventoryPackageFailure::Limits)?;
    check_inventory_bounds(inventory, &limits, intake_bytes, cancel)?;
    let module_roots: Vec<_> = module_roots.iter().map(PathBuf::as_path).collect();
    let inventory_bundle = Bundle::from_inventory(root, inventory, &module_roots)
        .map_err(InventoryPackageFailure::Bundle)?;
    check_inventory_cancel(cancel)?;
    let package_identity = inventory_bundle.package().identity();
    let artifacts = inventory_bundle
        .documents()
        .iter()
        .map(|document| {
            (
                document.path().to_owned(),
                InventoryArtifact {
                    id: document.id().to_owned(),
                    object: document.object().map(str::to_owned),
                    object_type_available: document
                        .object()
                        .is_some_and(|object| inventory_bundle.object_type(object).is_some()),
                },
            )
        })
        .collect();
    let unsupported_object_paths: BTreeSet<_> = inventory_bundle
        .documents()
        .iter()
        .filter_map(|document| {
            document
                .object()
                .filter(|object| inventory_bundle.object_type(object).is_none())
                .map(|_| document.path().to_owned())
        })
        .collect();
    let lowering_bundle = if unsupported_object_paths.is_empty() {
        inventory_bundle
    } else {
        let lowering_inventory: Vec<_> = inventory
            .iter()
            .filter(|artifact| !unsupported_object_paths.contains(artifact.path))
            .cloned()
            .collect();
        Bundle::from_inventory(root, &lowering_inventory, &module_roots)
            .map_err(InventoryPackageFailure::Bundle)?
    };
    check_inventory_cancel(cancel)?;
    let extractions = extract(&lowering_bundle);
    check_inventory_cancel(cancel)?;
    let resolutions = resolve(&lowering_bundle, &extractions);
    check_inventory_cancel(cancel)?;
    let lowered = lower_bundle(&lowering_bundle, &extractions, &resolutions, &limits);
    check_inventory_cancel(cancel)?;
    let mut diagnostics = extractions.diagnostics;
    diagnostics.extend(lowered.diagnostics);
    if is_blocked(&diagnostics) {
        return Err(InventoryPackageFailure::Lowering(diagnostics));
    }
    let manifests: Vec<_> = lowering_bundle
        .semantic_modules()
        .keys()
        .filter_map(|name| ModuleManifest::from_bundle(&lowering_bundle, name))
        .collect();
    check_inventory_cancel(cancel)?;
    let envelope = Envelope::new(&lowering_bundle, &manifests);
    let document = assemble(
        &envelope,
        &lowered.types,
        &lowered.populations,
        &lowered.constructs,
    )
    .map_err(InventoryPackageFailure::Assemble)?;
    check_inventory_cancel(cancel)?;
    let document = validate(document).map_err(InventoryPackageFailure::Validation)?;
    check_inventory_cancel(cancel)?;
    let input =
        super::package_input([document.bytes()], bounds, storage).map_err(
            |failure| match failure {
                super::ReadFailure::Refused(refusal) => InventoryPackageFailure::Intake(refusal),
                super::ReadFailure::Stopped(stop) => InventoryPackageFailure::Stopped(stop),
            },
        )?;
    check_inventory_cancel(cancel)?;
    Ok(InventoryPackage {
        input,
        identity: package_identity,
        artifacts,
    })
}

/// Bound the inventory before `Bundle::from_inventory` parses its documents.
#[implements("FR-355-AC-7")]
fn check_inventory_bounds(
    inventory: &[ArtifactInput<'_>],
    limits: &agent_ix_extraction_frontend::Limits,
    intake_bytes: u64,
    cancel: &Cancel,
) -> Result<(), InventoryPackageFailure> {
    check_inventory_cancel(cancel)?;
    if inventory.len() > limits.max_documents {
        return Err(InventoryPackageFailure::FcdLimit {
            limit: "maxDocuments",
            maximum: limits.max_documents,
            actual: inventory.len(),
        });
    }

    let mut total_bytes = 0u128;
    for artifact in inventory {
        check_inventory_cancel(cancel)?;
        if artifact.bytes.len() > limits.max_document_bytes {
            return Err(InventoryPackageFailure::FcdLimit {
                limit: "maxDocumentBytes",
                maximum: limits.max_document_bytes,
                actual: artifact.bytes.len(),
            });
        }
        let depth = artifact
            .path
            .split('/')
            .filter(|segment| !segment.is_empty())
            .count();
        if depth > limits.max_depth {
            return Err(InventoryPackageFailure::FcdLimit {
                limit: "maxDepth",
                maximum: limits.max_depth,
                actual: depth,
            });
        }
        total_bytes = total_bytes.saturating_add(artifact.bytes.len() as u128);
        if total_bytes > u128::from(intake_bytes) {
            return Err(InventoryPackageFailure::InputLimit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::IntakeInputBytes,
                    intake_bytes,
                    total_bytes,
                ),
            ));
        }
    }
    Ok(())
}

/// Poll cancellation between inventory preflight items and opaque FCD stages.
#[implements("FR-355-AC-7")]
fn check_inventory_cancel(cancel: &Cancel) -> Result<(), InventoryPackageFailure> {
    if cancel.poll() {
        if let Some(cause) = cancel.cause() {
            return Err(InventoryPackageFailure::Cancelled(cause));
        }
    }
    Ok(())
}
