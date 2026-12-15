// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared bytes-only directory admission (FR-850, FR-1039).

use ix_trace_rs::implements;

use super::{dependency_manifest::Manifest, Intake, Result, RunCause};
use filament_contract_model::CheckedPackageV2;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::{Component, Path},
    sync::Arc,
};

pub(super) struct Admitted {
    pub(super) package: CheckedPackageV2,
    pub(super) identities: fsl_package::ReadIdentityRows,
    pub(super) equality: Option<fsl_package::ReadEqualityRows>,
    pub(super) budget: filament_contract_model::NativeJoinBudget,
    pub(super) bytes: Vec<u8>,
    pub(super) identity_bytes: Vec<u8>,
    pub(super) equality_bytes: Option<Vec<u8>>,
    pub(super) dependencies: Vec<fsl_package::DependencyArtifact>,
}

#[derive(Debug)]
pub(super) enum AdmissionFailure {
    Artifact(Box<RunCause>),
    UnselectedModel { index: usize, identity: String },
}

impl From<RunCause> for AdmissionFailure {
    fn from(cause: RunCause) -> Self {
        Self::Artifact(Box::new(cause))
    }
}

impl AdmissionFailure {
    pub(super) fn for_run(self) -> RunCause {
        match self {
            Self::Artifact(cause) => *cause,
            Self::UnselectedModel { index, identity } => RunCause::ClauseRequest {
                member: format!("/request/models/{index}"),
                reason: format!("the package records no model selection {identity}"),
            },
        }
    }

    pub(super) fn for_analyze(self) -> RunCause {
        match self {
            Self::Artifact(cause) => *cause,
            Self::UnselectedModel { identity, .. } => {
                refusal("models", "conflicting-definition", None, identity)
            }
        }
    }
}

pub(super) fn refusal(
    file: &str,
    cause: &str,
    pointer: Option<String>,
    detail: impl std::fmt::Display,
) -> RunCause {
    RunCause::AnalyzePackage {
        code: fsl_foundation::Code::InvalidPackage,
        cause: Some(cause.to_owned()),
        pointer,
        message: format!("invalid_package/{cause}: {file}: {detail}"),
    }
}

pub(super) fn read_file(
    intake: &mut Intake<'_>,
    directory: &str,
    relative: &str,
    additional: bool,
) -> Result<Vec<u8>> {
    if directory.contains('\\') {
        return Err(refusal(
            relative,
            "invalid-value",
            None,
            "backslash in artifact path",
        ));
    }
    let mut base = std::path::PathBuf::new();
    for component in Path::new(directory).components() {
        match component {
            Component::CurDir => {}
            Component::Normal(component) => base.push(component),
            _ => {
                return Err(refusal(
                    relative,
                    "invalid-value",
                    None,
                    "nonconfined handoff directory",
                ));
            }
        }
    }
    let selected = base.join(relative);
    let mut current = intake.directory.to_path_buf();
    for component in selected.components() {
        let Component::Normal(component) = component else {
            return Err(refusal(
                relative,
                "invalid-value",
                None,
                "nonconfined artifact path",
            ));
        };
        current.push(component);
        let metadata = std::fs::symlink_metadata(&current).map_err(|_| {
            refusal(
                relative,
                "missing-file",
                None,
                "selected artifact is absent",
            )
        })?;
        if metadata.file_type().is_symlink()
            || (!metadata.is_dir() && current != intake.directory.join(&selected))
        {
            return Err(refusal(
                relative,
                "invalid-value",
                None,
                "unsafe artifact path",
            ));
        }
    }
    let metadata = std::fs::symlink_metadata(&current).map_err(|_| {
        refusal(
            relative,
            "missing-file",
            None,
            "selected artifact is absent",
        )
    })?;
    if !metadata.is_file() {
        return Err(refusal(
            relative,
            "invalid-value",
            None,
            "artifact is not a regular file",
        ));
    }
    if additional {
        intake.additional_file()?;
    }
    intake.file(&selected.to_string_lossy(), intake.remaining)
}

fn package_failure(file: &str, error: fsl_package::PackageAdmissionRefusal) -> RunCause {
    if let Some(fsl_package::PackageAdmissionReaderFailure::HostAllocationFailed(failure)) =
        error.reader_failure.as_deref()
    {
        return RunCause::AnalyzePackage {
            code: fsl_foundation::Code::RuntimeInvariant,
            cause: None,
            pointer: None,
            message: format!(
                "host allocation failed while reading the package {}: requested {} bytes after {} bytes were admitted",
                fsl_package::refusal_text::package_read_stage_text(failure.stage),
                failure.requested,
                failure.consumed
            ),
        };
    }
    if let Some(fsl_package::PackageAdmissionReaderFailure::CatalogUnavailable(catalog_error)) =
        error.reader_failure.as_deref()
    {
        return RunCause::AnalyzePackage {
            code: fsl_foundation::Code::RuntimeInvariant,
            cause: Some("operation-catalog-unavailable".to_owned()),
            pointer: None,
            message: format!("{file}: operation-catalog-unavailable: {catalog_error}"),
        };
    }
    if let Some(limit) = &error.limit {
        return RunCause::AnalyzePackage {
            code: error.code,
            cause: error.reader_cause().map(str::to_owned),
            pointer: error.pointer,
            message: format!("{file}: {limit}"),
        };
    }
    RunCause::AnalyzePackage {
        code: error.code,
        cause: error.reader_cause().map(str::to_owned),
        pointer: error.pointer.clone(),
        message: format!("{file}: {}", error.label()),
    }
}

fn identities(
    bytes: &[u8],
    package: &CheckedPackageV2,
    budget: &mut filament_contract_model::NativeJoinBudget,
    file: &str,
) -> Result<fsl_package::ReadIdentityRows> {
    fsl_package::ReadIdentityRows::read(bytes, package, budget).map_err(|error| {
        let native = match &error {
            fsl_package::IdentityFileRefusal::Native(native) => Some(
                fsl_package_base::NativeJoinFailure::from((**native).clone()),
            ),
            fsl_package::IdentityFileRefusal::Rows(rows) => {
                Some(fsl_package_base::NativeJoinFailure::from(*rows))
            }
            _ => None,
        };
        if let Some(denial) = native.and_then(|native| {
            fsl_package_base::NativeJoinLimits::from_budget(budget).refusal(native, budget)
        }) {
            return RunCause::AnalyzePackage {
                code: fsl_foundation::Code::StageLimitExceeded,
                cause: Some(
                    fsl_package_base::internal::native_join_limit_error_limit(&denial)
                        .kind()
                        .catalog_cause()
                        .to_owned(),
                ),
                pointer: None,
                message: identity_join_denied_message(
                    file,
                    fsl_package_base::internal::native_join_limit_error_limit(&denial).to_string(),
                ),
            };
        }
        let cause = match &error {
            fsl_package::IdentityFileRefusal::Malformed { .. } => "malformed-file",
            fsl_package::IdentityFileRefusal::Format(_) => "unknown-format",
            fsl_package::IdentityFileRefusal::Unjoined { .. } => "unjoined-row",
            fsl_package::IdentityFileRefusal::Native(_)
            | fsl_package::IdentityFileRefusal::Rows(_)
            | fsl_package::IdentityFileRefusal::SourceObject(_)
            | fsl_package::IdentityFileRefusal::SourceOperation(_) => "native-witness",
        };
        refusal(file, cause, None, error)
    })
}

fn identity_join_denied_message(file: &str, setting: impl std::fmt::Display) -> String {
    format!(
        "{}: native identity join exceeded {setting} during admission",
        fsl_foundation::message_text::quoted(file)
    )
}

struct Pending {
    identity: String,
    directory: String,
    bytes: Vec<u8>,
    edges: Vec<String>,
}

// Lock inspection schedules strict admission only. No graph or semantic value
// is derived here; every package is subsequently validated by the IR reader.
fn header(bytes: &[u8]) -> (Option<String>, Vec<String>) {
    use filament_canonical::Node;
    let Ok(document) =
        filament_canonical::read(bytes, u64::try_from(bytes.len()).unwrap_or(u64::MAX))
    else {
        return (None, Vec::new());
    };
    let name = member(document.root(), "name").and_then(|name| match name.node() {
        Node::String(name) => Some(name.to_owned()),
        _ => None,
    });
    let Some(lock) = member(document.root(), "lock") else {
        return (name, Vec::new());
    };
    let Some(selections) = member(lock, "dependency_selections") else {
        return (name, Vec::new());
    };
    let Node::Array(selections) = selections.node() else {
        return (name, Vec::new());
    };
    let edges = selections
        .into_iter()
        .filter_map(|row| {
            let identity = member(row, "identity")?;
            let Node::String(identity) = identity.node() else {
                return None;
            };
            Some(identity.to_owned())
        })
        .collect();
    (name, edges)
}

fn member<'document>(
    value: filament_canonical::NodeRef<'document>,
    name: &str,
) -> Option<filament_canonical::NodeRef<'document>> {
    let filament_canonical::Node::Object(members) = value.node() else {
        return None;
    };
    members
        .into_iter()
        .find(|(key, _)| *key == name)
        .map(|(_, value)| value)
}

/// Hold each extension definition the request supplied and give it to the
/// package reader, as emit does for the definitions its graph selects
/// (FR-660-AC-9). A definition that does not hold alone is left out, so a
/// package that names it is refused `unheld_definition` by the reader exactly
/// as before, and an unused entry changes nothing.
#[implements("FR-660-AC-9")]
pub(super) fn supply_extension_definitions(
    evidence: &mut filament_contract_model::CheckedPackageEvidence,
    catalog: &fsl_semantics::library::bundle::DefinitionCatalog,
) -> std::result::Result<(), AdmissionFailure> {
    let core = fsl_replay::spine::core_vocabulary();
    // A definition that does not hold alone is left out on purpose: the reader
    // then finds no held definition for any package node that names it and
    // refuses `unheld_definition`, as before, while an entry no node names
    // cannot change the outcome. The compile route reports the real cause.
    for definition in catalog
        .iter()
        .filter(|definition| definition.is_extension())
    {
        let selection = definition.exact().clone();
        let Ok(held) = catalog.hold_extensions(std::slice::from_ref(&selection), &core) else {
            continue;
        };
        let Some(held) = held.get(&selection) else {
            continue;
        };
        evidence
            .insert_extension_definition(
                filament_contract_model::CheckedArtifactRef {
                    authority: selection.authority().into(),
                    identity: selection.identity().into(),
                },
                held.checked_definition().clone(),
            )
            .map_err(|error| {
                refusal(
                    "extensions",
                    "conflicting-definition",
                    None,
                    format!("{}: {error:?}", selection.identity()),
                )
            })?;
    }
    Ok(())
}

#[implements("FR-110-AC-16")]
pub(super) fn admit(
    intake: &mut Intake<'_>,
    directory: &str,
    bytes: Vec<u8>,
    supplied: &fsl_semantics::model::intake::ModelPackageInput,
    definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog,
    limits: fsl_package_base::V2ReadLimits,
) -> std::result::Result<Admitted, AdmissionFailure> {
    let manifest_bytes = read_file(intake, directory, "dependencies.json", true)?;
    let manifest = Manifest::read(&manifest_bytes).map_err(|error| {
        refusal(
            "dependencies.json",
            error.cause,
            Some(error.pointer),
            error.supplied_format.unwrap_or_default(),
        )
    })?;
    let manifest_identities: Vec<_> = manifest
        .dependencies
        .iter()
        .map(|row| row.identity.clone())
        .collect();
    let mut pending = BTreeMap::new();
    for row in manifest.dependencies {
        let file = format!("{}/checked-package.json", row.directory);
        let bytes = read_file(intake, directory, &file, true)?;
        pending.insert(
            row.identity.clone(),
            Pending {
                identity: row.identity,
                directory: row.directory,
                edges: header(&bytes).1,
                bytes,
            },
        );
    }
    let (root_name, root_edges) = header(&bytes);
    // Detect the first back-edge in recorded order, including an edge back
    // to the selected root, before the ready queue performs admission.
    let mut active = BTreeSet::new();
    let mut path = Vec::new();
    let mut visited = BTreeSet::new();
    // Root-selected edges take precedence. Remaining manifest rows are then
    // traversed in their canonical order, so even an unreachable cycle keeps
    // its actual importing artifact and back-edge rather than a queue error.
    let mut stack: Vec<_> = pending
        .iter()
        .rev()
        .map(|(identity, package)| {
            (
                identity.clone(),
                false,
                format!("{}/checked-package.json", package.directory),
                0,
            )
        })
        .collect();
    if let Some(name) = root_name {
        active.insert(name.clone());
        path.push(name.clone());
        stack.push((name, true, "checked-package.json".to_owned(), 0));
    }
    stack.extend(
        root_edges
            .iter()
            .enumerate()
            .rev()
            .map(|(index, identity)| {
                (
                    identity.clone(),
                    false,
                    "checked-package.json".to_owned(),
                    index,
                )
            }),
    );
    while let Some((identity, expanded, file, edge)) = stack.pop() {
        if expanded {
            active.remove(&identity);
            path.pop();
            visited.insert(identity);
            continue;
        }
        if visited.contains(&identity) {
            continue;
        }
        if !active.insert(identity.clone()) {
            let cycle: Vec<_> = path
                .iter()
                .skip_while(|name| *name != &identity)
                .cloned()
                .chain(std::iter::once(identity.clone()))
                .collect();
            return Err(refusal(
                &file,
                "definition-cycle",
                Some(format!("/lock/dependency_selections/{edge}")),
                format!("{cycle:?}"),
            )
            .into());
        }
        path.push(identity.clone());
        stack.push((identity.clone(), true, file, edge));
        if let Some(package) = pending.get(&identity) {
            for (index, child) in package.edges.iter().enumerate().rev() {
                stack.push((
                    child.clone(),
                    false,
                    format!("{}/checked-package.json", package.directory),
                    index,
                ));
            }
        }
    }
    let mut evidence = fsl_package::checked_package_evidence(supplied, &BTreeMap::new())
        .map_err(|error| package_failure("models", error))?;
    supply_extension_definitions(&mut evidence, definition_catalog)?;
    let mut dependencies = Vec::new();
    let mut remaining = BTreeMap::new();
    let mut importers: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut ready = BTreeSet::new();
    for (identity, package) in &pending {
        let mut count = 0_usize;
        for edge in &package.edges {
            if pending.contains_key(edge) {
                count += 1;
                importers
                    .entry(edge.clone())
                    .or_default()
                    .push(identity.clone());
            }
        }
        remaining.insert(identity.clone(), count);
        if count == 0 {
            ready.insert(identity.clone());
        }
    }
    let mut budget = limits
        .native_join_limits()
        .budget()
        .with_read_storage_limit(u64::MAX);
    while !pending.is_empty() {
        let Some(identity) = ready.pop_first() else {
            return Err(refusal(
                "dependencies.json",
                "definition-cycle",
                None,
                "no acyclic dependency is ready",
            )
            .into());
        };
        let Some(package) = pending.remove(&identity) else {
            continue;
        };
        let file = format!("{}/checked-package.json", package.directory);
        let read = fsl_package::admit_checked_package_with_catalog(
            &package.bytes,
            &evidence,
            definition_catalog,
            limits,
            &mut budget,
        )
        .map_err(|error| package_failure(&file, error))?;
        if read.name() != package.identity {
            return Err(refusal(&file, "conflicting-definition", None, &package.identity).into());
        }
        let identity_file = format!("{}/identities.json", package.directory);
        let equality_file = format!("{}/equality.json", package.directory);
        let identity_bytes = read_file(intake, directory, &identity_file, true)?;
        let equality_bytes = read_file(intake, directory, &equality_file, true)?;
        let identities = identities(&identity_bytes, &read, &mut budget, &identity_file)?;
        let equality = fsl_package::ReadEqualityRows::read(&equality_bytes, &read)
            .map_err(|error| refusal(&equality_file, "refused-file", None, error))?;
        let read = Arc::new(read);
        evidence
            .insert_dependency_package(identity.as_str(), Arc::clone(&read))
            .map_err(|error| {
                refusal(
                    &file,
                    "conflicting-definition",
                    None,
                    format!("{identity}: {error:?}"),
                )
            })?;
        for importer in importers.get(&identity).into_iter().flatten() {
            if let Some(count) = remaining.get_mut(importer) {
                *count -= 1;
                if *count == 0 {
                    ready.insert(importer.clone());
                }
            }
        }
        dependencies.push(fsl_package::DependencyArtifact {
            identity,
            package: read,
            bytes: package.bytes.into(),
            identity_bytes: identity_bytes.into(),
            equality_bytes: equality_bytes.into(),
            identities,
            equality,
        });
    }
    let package = fsl_package::admit_checked_package_with_catalog(
        &bytes,
        &evidence,
        definition_catalog,
        limits,
        &mut budget,
    )
    .map_err(|error| package_failure("checked-package.json", error))?;
    let mut reachable = BTreeSet::new();
    let mut selected: Vec<_> = package.direct_dependencies().collect();
    while let Some(dependency) = selected.pop() {
        if reachable.insert(dependency.name()) {
            selected.extend(dependency.direct_dependencies());
        }
    }
    for (index, identity) in manifest_identities.iter().enumerate() {
        if !reachable.contains(identity.as_str()) {
            return Err(refusal(
                "dependencies.json",
                "invalid-value",
                Some(format!("/dependencies/{index}/identity")),
                "unreachable dependency artifact",
            )
            .into());
        }
    }
    for (index, identity) in supplied.keys().enumerate() {
        if !package
            .selected_model_packages()
            .any(|selected| selected == identity)
            && !dependencies.iter().any(|dependency| {
                dependency
                    .package
                    .selected_model_packages()
                    .any(|selected| selected == identity)
            })
        {
            return Err(AdmissionFailure::UnselectedModel {
                index,
                identity: identity.clone(),
            });
        }
    }
    let identity_bytes = read_file(intake, directory, "identities.json", false)?;
    let identities = identities(&identity_bytes, &package, &mut budget, "identities.json")?;
    let equality_bytes = if std::fs::symlink_metadata(
        intake.directory.join(directory).join("equality.json"),
    )
    .is_ok()
    {
        Some(read_file(intake, directory, "equality.json", true)?)
    } else if package
        .checked_term_data()
        .is_some_and(|data| !data.equality_decisions.is_empty())
    {
        return Err(refusal(
            "equality.json",
            "missing-file",
            None,
            "required equality witness is absent",
        )
        .into());
    } else {
        None
    };
    let equality = equality_bytes
        .as_deref()
        .map(|bytes| {
            fsl_package::ReadEqualityRows::read(bytes, &package)
                .map_err(|error| refusal("equality.json", "refused-file", None, error))
        })
        .transpose()?;
    Ok(Admitted {
        package,
        identities,
        equality,
        budget,
        bytes,
        identity_bytes,
        equality_bytes,
        dependencies,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[trace("FR-636-AC-10")]
    #[test]
    fn identity_join_denial_quotes_the_file_and_omits_debug_variants() {
        let message = identity_join_denied_message(
            "nested/checked-package.json",
            fsl_foundation::Setting::I2WorkUnits,
        );
        assert!(
            message.starts_with("\"nested/checked-package.json\":"),
            "{message}"
        );
        assert!(!message.contains("NativeJoinFailure"), "{message}");
        assert!(
            !message.contains('{') && !message.contains('}'),
            "{message}"
        );
    }
    use crate::{checked_handoff, package_inputs};
    use filament_contract_model::{
        CatalogReadError, CheckedPackageBudgetIncomplete, CheckedPackageHostAllocationFailed,
        CheckedPackageIncomplete, CheckedPackageLimit, CheckedPackageReadExhausted,
        CheckedPackageRefusalCause, NativeJoinLocus, NativeJoinLocusSource,
        PackageReadDeniedCharge, PackageReadResource, PackageReadStage,
    };
    use ix_trace_rs::trace;

    fn reader_failure_refusals() -> Vec<(
        &'static str,
        fsl_package::PackageAdmissionRefusal,
        fsl_foundation::Code,
        Option<&'static str>,
    )> {
        use fsl_package::PackageAdmissionReaderFailure as Failure;

        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::PackageRead(PackageReadStage::Envelope, 0),
            form: "package_bytes",
        };
        let denied = PackageReadDeniedCharge {
            resource: PackageReadResource::Work,
            amount: 1,
        };
        let make = |reader_failure, code, cause| fsl_package::PackageAdmissionRefusal {
            limit: None,
            code,
            cause,
            pointer: None,
            identity: None,
            reader_failure: Some(Box::new(reader_failure)),
        };
        vec![
            (
                "catalog unavailable",
                make(
                    Failure::CatalogUnavailable(CatalogReadError::new(
                        "operations[0].kind",
                        "injected catalog failure",
                    )),
                    fsl_foundation::Code::RuntimeInvariant,
                    None,
                ),
                fsl_foundation::Code::RuntimeInvariant,
                Some("operation-catalog-unavailable"),
            ),
            (
                "reader incomplete",
                make(
                    Failure::Incomplete(CheckedPackageIncomplete {
                        limit_kind: CheckedPackageLimit::Bytes,
                        limit: 1,
                        consumed: 1,
                        path: None,
                    }),
                    fsl_foundation::Code::ResourceExhausted,
                    None,
                ),
                fsl_foundation::Code::ResourceExhausted,
                None,
            ),
            (
                "budget incomplete",
                make(
                    Failure::BudgetIncomplete(CheckedPackageBudgetIncomplete {
                        denied,
                        limit: 0,
                        consumed: 0,
                        path: None,
                    }),
                    fsl_foundation::Code::StageLimitExceeded,
                    Some(CheckedPackageRefusalCause::InsufficientNextCharge),
                ),
                fsl_foundation::Code::StageLimitExceeded,
                Some("insufficient-next-charge"),
            ),
            (
                "diagnostic budget exhausted",
                make(
                    Failure::Exhausted(CheckedPackageReadExhausted {
                        denied,
                        configured_bound: 0,
                        locus,
                        pending: None,
                    }),
                    fsl_foundation::Code::StageLimitExceeded,
                    Some(CheckedPackageRefusalCause::InsufficientNextCharge),
                ),
                fsl_foundation::Code::StageLimitExceeded,
                Some("insufficient-next-charge"),
            ),
            (
                "host allocation failed",
                make(
                    Failure::HostAllocationFailed(CheckedPackageHostAllocationFailed {
                        stage: PackageReadStage::Envelope,
                        locus,
                        requested: 32,
                        consumed: 64,
                    }),
                    fsl_foundation::Code::RuntimeInvariant,
                    None,
                ),
                fsl_foundation::Code::RuntimeInvariant,
                None,
            ),
        ]
    }

    /// Both directory routes use this mapper: native-run and analyze retain
    /// all reader failure classes and report catalog skew as an internal cause.
    #[trace("FR-110-AC-16")]
    #[test]
    fn directory_run_and_analyze_keep_each_typed_reader_failure_class() {
        for (kind, refusal, expected_code, expected_cause) in reader_failure_refusals() {
            let run = AdmissionFailure::Artifact(Box::new(package_failure(
                "checked-package.json",
                refusal.clone(),
            )))
            .for_run();
            let analyze = AdmissionFailure::Artifact(Box::new(package_failure(
                "checked-package.json",
                refusal,
            )))
            .for_analyze();
            for cause in [run, analyze] {
                let RunCause::AnalyzePackage {
                    code,
                    cause: actual_cause,
                    pointer,
                    message,
                } = cause
                else {
                    panic!("{kind} must remain a package admission outcome");
                };
                assert_eq!(code, expected_code, "{kind}");
                assert_eq!(actual_cause.as_deref(), expected_cause, "{kind}");
                assert!(pointer.is_none(), "{kind}");
                assert!(!message.is_empty(), "{kind}");
            }
        }
    }

    fn chain(directory: &Path) {
        let header = "language \"ix:native\" edition \"1-draft\"; profile v = \"filament.value.complete/v1\";";
        for (file, body) in [
            ("a.native", "function answer using v(): Integer pure { 42 }"),
            (
                "z.native",
                "import \"test/a\" as a; function answer using v(): Integer pure { a::answer() }",
            ),
            (
                "unit.native",
                "import \"test/z\" as z; function answer using v(): Integer pure { z::answer() }",
            ),
        ] {
            std::fs::write(directory.join(file), format!("{header}\n{body}\n")).unwrap();
        }
        checked_handoff::write(
            &checked_handoff::CheckedHandoffRequest {
                emit: package_inputs::Request {
                    source: directory.join("unit.native"),
                    package_name: "root".to_owned(),
                    models: vec![],
                    libraries: vec![
                        ("test/a".to_owned(), directory.join("a.native")),
                        ("test/z".to_owned(), directory.join("z.native")),
                    ],
                    execution_points: None,
                    temporal_selections: vec![],
                    out: None,
                },
                corpus: checked_handoff::Corpus::None,
                native_join: fsl_package_base::NativeJoinLimits::new(1 << 40, 1 << 24),
            },
            &directory.join("handoff"),
        )
        .unwrap();
    }

    #[derive(Debug)]
    struct NativeDenial {
        native: fsl_package_base::NativeJoinFailure,
        consumed: filament_contract_model::NativeJoinCharge,
        unpaid: filament_contract_model::NativeJoinDeniedCharge,
    }

    #[derive(Debug, PartialEq)]
    struct CompletedPass {
        consumed: filament_contract_model::NativeJoinCharge,
        /// Work of the root's declaration projection, measured on its own
        /// budget. It is the last charging step of the pass.
        declarations_work: u64,
    }

    fn load(
        directory: &Path,
        limits: fsl_package_base::V2ReadLimits,
    ) -> std::result::Result<CompletedPass, Box<NativeDenial>> {
        let mut intake = super::super::intake_with_bytes(
            directory,
            super::super::FileCounts {
                programs: 2,
                ..Default::default()
            },
            1 << 28,
        )
        .expect("the fixture fits its intake allowance");
        let bytes = read_file(&mut intake, "handoff", "checked-package.json", false)
            .expect("the root fixture exists");
        let mut loaded = admit(
            &mut intake,
            "handoff",
            bytes,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &fsl_semantics::library::bundle::DefinitionCatalog::default(),
            limits,
        )
        .expect(
            "the one-short completed-pass bound still admits all strict reads and witness files",
        );
        let view = fsl_package::BarePackage::new(&loaded.package)
            .with_dependency_artifacts(&loaded.dependencies, &mut loaded.budget)
            .and_then(|package| {
                package
                    .with_supply(
                        fsl_package::BareSupply {
                            identities: &loaded.identities,
                            equality: loaded.equality.as_ref(),
                        },
                        &mut loaded.budget,
                    )
                    .map_err(fsl_package_base::DependencyJoinRefusal::from)
            })
            .map_err(|refusal| {
                let fsl_package_base::DependencyJoinRefusal::Native(native) = refusal else {
                    panic!("an admitted closure has distinct package names: {refusal}");
                };
                Box::new(NativeDenial {
                    native,
                    consumed: loaded.budget.consumed(),
                    unpaid: loaded
                        .budget
                        .first_unpaid()
                        .expect("a native denial retains its unpaid charge"),
                })
            })?;
        let mut alone = filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX);
        loaded
            .package
            .project_selected_type_declarations(
                view.identities().expect("the root identity witness joins"),
                &[],
                &[],
                &mut alone,
            )
            .expect("the root declarations project on their own");
        Ok(CompletedPass {
            consumed: loaded.budget.consumed(),
            declarations_work: alone.consumed().work,
        })
    }

    #[test]
    #[trace("FR-850-AC-15", "TC-2410")]
    fn strict_reads_and_own_witness_joins_share_exact_closure_allowances() {
        let directory = tempfile::tempdir().unwrap();
        chain(directory.path());
        let mut limits = fsl_package_base::V2ReadLimits::bounded(1 << 40);
        limits.work = 1 << 40;
        let completed_pass =
            load(directory.path(), limits).expect("measure complete root and dependency admission");
        let measured = completed_pass.consumed;
        assert!(measured.work > 0 && measured.storage > 0);
        limits.work = measured.work;
        limits.storage = measured.storage;
        assert_eq!(load(directory.path(), limits).unwrap(), completed_pass);
        for (shortened, setting, kind, completed) in [
            (
                fsl_package_base::V2ReadLimits {
                    work: measured.work - 1,
                    ..limits
                },
                fsl_foundation::Setting::I2WorkUnits,
                filament_contract_model::NativeJoinChargeKind::Work,
                measured.work,
            ),
            (
                fsl_package_base::V2ReadLimits {
                    storage: measured.storage - 1,
                    ..limits
                },
                fsl_foundation::Setting::I2NativeJoinStorage,
                filament_contract_model::NativeJoinChargeKind::Storage,
                measured.storage,
            ),
        ] {
            let refusal = load(directory.path(), shortened)
                .expect_err("one-short cumulative allowance must stop the pass");
            let original = refusal
                .native
                .limit()
                .expect("the native owner attaches its typed stage limit");
            assert!(
                matches!(
                    refusal.native,
                    fsl_package_base::NativeJoinFailure::Limit(_)
                ),
                "{refusal:?}"
            );
            assert_eq!(refusal.native.setting(), Some(setting), "{refusal:?}");
            assert_eq!(original.setting(), setting, "{refusal:?}");
            assert_eq!(original.configured_bound(), completed - 1, "{refusal:?}");
            assert_eq!(original.actual(), u128::from(completed), "{refusal:?}");
            assert_eq!(refusal.unpaid.kind, kind, "{refusal:?}");
            let consumed = match kind {
                filament_contract_model::NativeJoinChargeKind::Work => refusal.consumed.work,
                filament_contract_model::NativeJoinChargeKind::Storage => refusal.consumed.storage,
            };
            assert_eq!(
                u128::from(consumed) + refusal.unpaid.amount,
                u128::from(completed),
                "the first unpaid charge retains the cumulative attempted total: {refusal:?}"
            );
            // The closure holds no enum rows, so the pass ends in the
            // identity/type projection, which owns the last charge.
            let fsl_package_base::NativeJoinFailure::Projection(projection) =
                refusal.native.native()
            else {
                panic!("the original projection owner is preserved: {refusal:?}");
            };
            let expected_code = match kind {
                filament_contract_model::NativeJoinChargeKind::Work => {
                    filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedWork
                }
                filament_contract_model::NativeJoinChargeKind::Storage => {
                    filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedStorage
                }
            };
            assert_eq!(projection.code, expected_code, "{refusal:?}");
            assert_eq!(projection.denied, Some(refusal.unpaid), "{refusal:?}");
            assert_eq!(
                projection.configured_bound,
                Some(completed - 1),
                "{refusal:?}"
            );
            assert_eq!(projection.requested, None, "{refusal:?}");
            assert_eq!(projection.at, None, "{refusal:?}");
            assert_eq!(projection.form, None, "{refusal:?}");
            // A declaration projection reports the work it admitted since it
            // started, so the work the pass left unpaid is all missing from it.
            assert_eq!(
                projection.work,
                completed_pass.declarations_work - (measured.work - refusal.consumed.work),
                "{refusal:?}"
            );
        }
    }
}
