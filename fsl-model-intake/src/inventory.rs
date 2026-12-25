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
    /// Two records need one FSL identifier.
    #[error("record `{record}` needs the FSL identifier `{name}`, which `{holder}` holds")]
    Name {
        /// The record whose id is not an FSL identifier.
        record: String,
        /// The record that holds the identifier.
        holder: String,
        /// The identifier both need.
        name: String,
    },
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
    /// The FSL identifier the artifact's type is declared and addressed by: the
    /// `id` when it is one, else the type's display name, else the `id` with each
    /// character an identifier cannot hold replaced.
    pub name: String,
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
    let artifacts: BTreeMap<String, InventoryArtifact> = inventory_bundle
        .documents()
        .iter()
        .map(|document| {
            (
                document.path().to_owned(),
                InventoryArtifact {
                    id: document.id().to_owned(),
                    name: document.id().to_owned(),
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
    let ids: Vec<&str> = artifacts
        .values()
        .map(|artifact| artifact.id.as_str())
        .collect();
    let (bytes, names) = with_fsl_names(document.bytes(), &ids)?;
    let bytes = with_transition_rows(&bytes).map_err(InventoryPackageFailure::Assemble)?;
    let mut artifacts = artifacts;
    for artifact in artifacts.values_mut() {
        if let Some(name) = names.get(&artifact.id) {
            artifact.name.clone_from(name);
        }
    }
    let input =
        super::package_input([bytes.as_slice()], bounds, storage).map_err(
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

/// The transitions of one state machine, as the rows its row type declares.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransitionTable {
    /// The machine's declared name, the last segment of its identity.
    pub machine: String,
    /// The machine's rows, in declaration order.
    pub rows: Vec<TransitionRow>,
}

/// One transition of a state machine: the states and the operation it names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransitionRow {
    /// The state the transition leaves.
    pub source: String,
    /// The state the transition enters.
    pub target: String,
    /// The operation that triggers it.
    pub trigger: String,
    /// The guard clause, when the transition has one.
    pub guard: Option<String>,
}

/// The suffix of the record type a machine's transition rows are declared as.
pub const TRANSITION_ROW_SUFFIX: &str = "_transition";

fn last_segment(identity: &str) -> &str {
    identity.rsplit('/').next().unwrap_or(identity)
}

/// Whether `types` holds a type of the author's own under the row type's
/// identity: any type there that is not the generated row record.
fn declares_own_row_type(types: &[serde_json::Value], identity: &str) -> bool {
    const GENERATED: [&str; 4] = ["fromState", "toState", "trigger", "guard"];
    types
        .iter()
        .filter(|declared| declared["identity"] == identity)
        .any(|declared| {
            let fields: Vec<&str> = declared["fields"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|field| field["name"].as_str())
                .collect();
            fields != GENERATED
        })
}

/// The transition tables of the state machines of one package document: every
/// type that declares transitions, except a machine whose package declares its
/// own type under the machine's row-type name, which keeps the author's type
/// and gets no generated table.
pub fn transition_tables(document: &serde_json::Value) -> Vec<TransitionTable> {
    let Some(types) = document["types"].as_array() else {
        return Vec::new();
    };
    types
        .iter()
        .filter_map(|declared| {
            let transitions = declared["transitions"]
                .as_array()
                .filter(|rows| !rows.is_empty())?;
            let identity = declared["identity"].as_str()?;
            let machine = last_segment(identity).to_owned();
            if declares_own_row_type(types, &format!("{identity}{TRANSITION_ROW_SUFFIX}")) {
                return None;
            }
            let rows = transitions
                .iter()
                .map(|row| {
                    let name = |key: &str| row[key].as_str().map(last_segment).map(str::to_owned);
                    Some(TransitionRow {
                        source: name("from")?,
                        target: name("to")?,
                        trigger: name("trigger")?,
                        guard: row["guard"].as_str().map(str::to_owned),
                    })
                })
                .collect::<Option<Vec<_>>>()?;
            Some(TransitionTable { machine, rows })
        })
        .collect()
}

/// Declare, for each state machine of the package, a closed record type for
/// its transition rows, so a rule reads the table as data.
fn with_transition_rows(bytes: &[u8]) -> Result<Vec<u8>, serde_json::Error> {
    let mut document: serde_json::Value = serde_json::from_slice(bytes)?;
    let tables = transition_tables(&document);
    if tables.is_empty() {
        return Ok(bytes.to_vec());
    }
    let package = document["package"]["identity"]
        .as_str()
        .unwrap_or_default()
        .to_owned();
    let mut added = Vec::new();
    // The module of a row type is the module of its machine's construct, so a
    // bundle whose module declares its own `record_value_type` resolves it.
    let mut modules = BTreeSet::new();
    for table in &tables {
        let machine = document["types"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|declared| {
                declared["identity"].as_str().map(last_segment) == Some(table.machine.as_str())
            })
            .cloned()
            .unwrap_or_default();
        let identity = format!("ix://{package}/{}{TRANSITION_ROW_SUFFIX}", table.machine);
        if document["types"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|declared| declared["identity"] == identity.as_str())
        {
            continue;
        }
        let module = machine["kind"]["module"]
            .as_str()
            .unwrap_or(&package)
            .to_owned();
        let field = |name: &str, presence: &str| {
            let field_identity = format!("{identity}/{name}");
            serde_json::json!({
                "identity": field_identity, "name": name,
                "typeRef": "ix://filament/native/String", "presence": presence,
                "nullable": false, "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": machine["origin"],
            })
        };
        added.push(serde_json::json!({
            "identity": identity, "displayName": identity,
            "kind": {"module": module, "name": "record_value_type"},
            "roles": [], "origin": machine["origin"],
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "supertypes": [],
            "fields": [field("fromState", "required"), field("toState", "required"),
                field("trigger", "required"), field("guard", "optional")],
            "relationships": [], "clauses": [],
        }));
        modules.insert(module);
    }
    document["types"]
        .as_array_mut()
        .expect("a package with machines has types")
        .extend(added);
    let constructs = document["constructs"]
        .as_array_mut()
        .expect("a package with machines has constructs");
    for module in modules {
        if constructs.iter().any(|construct| {
            construct["kind"]["name"] == "record_value_type"
                && construct["kind"]["module"] == module.as_str()
        }) {
            continue;
        }
        let module_version = constructs
            .iter()
            .find(|construct| construct["kind"]["module"] == module.as_str())
            .map_or(serde_json::Value::Null, |construct| {
                construct["moduleVersion"].clone()
            });
        constructs.push(serde_json::json!({
            "kind": {"module": module, "name": "record_value_type"},
            "moduleVersion": module_version,
            "construct": {
                "identity": "none", "shape": "record",
                "members": {"identityFields": "optional"},
                "meaning": "filament.meaning.model.record-value-type/v1",
            },
        }));
    }
    serde_json::to_vec(&document)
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

/// Whether `text` is shaped as an FSL identifier.
fn identifier_shaped(text: &str) -> bool {
    let mut chars = text.chars();
    chars
        .next()
        .is_some_and(|first| first.is_ascii_alphabetic() || first == '_')
        && chars.all(|next| next.is_ascii_alphanumeric() || next == '_')
}

/// `id` with each character an identifier cannot hold replaced by `_`.
fn sanitized(id: &str) -> String {
    let mut name: String = id
        .chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect();
    if !name
        .chars()
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
    {
        name.insert(0, '_');
    }
    name
}

/// Replace the identity prefix `old` with `new` in every string of `value`
/// that is `old` or continues it with `/`, and every string `slots` names.
fn rename_identity(
    value: &mut serde_json::Value,
    old: &str,
    new: &str,
    slots: &BTreeMap<String, String>,
) {
    match value {
        serde_json::Value::String(text) => {
            if text == old {
                *text = new.to_owned();
            } else if let Some(rest) = text.strip_prefix(old).filter(|rest| rest.starts_with('/')) {
                *text = format!("{new}{rest}");
            } else if let Some(renamed) = slots.get(text.as_str()) {
                text.clone_from(renamed);
            }
        }
        serde_json::Value::Array(items) => {
            for item in items {
                rename_identity(item, old, new, slots);
            }
        }
        serde_json::Value::Object(members) => {
            for (_, member) in members.iter_mut() {
                rename_identity(member, old, new, slots);
            }
        }
        _ => {}
    }
}

/// Every `identity` member of `value`, at any depth.
fn declared_identities<'a>(value: &'a serde_json::Value, found: &mut Vec<&'a str>) {
    match value {
        serde_json::Value::Array(items) => {
            for item in items {
                declared_identities(item, found);
            }
        }
        serde_json::Value::Object(members) => {
            for (key, member) in members {
                match member.as_str() {
                    Some(identity) if key == "identity" => found.push(identity),
                    _ => declared_identities(member, found),
                }
            }
        }
        _ => {}
    }
}

/// The new spelling of each identity that carries the type id `id` outside the
/// type's own path (FCD FR-095): the `variant/` and `constraint/` identities
/// of the type itself, and every `relationship/<owner>-<verb>-<target>` that
/// names it as owner or target. Intake checks a case and a relationship
/// identity against the names of their owner and target.
fn slot_renames(
    types: &[serde_json::Value],
    package: &str,
    (id, name): (&str, &str),
) -> BTreeMap<String, String> {
    let old = format!("ix://{package}/{id}");
    let relationship = format!("ix://{package}/relationship/");
    let mut renames = BTreeMap::new();
    for declared in types {
        let owns = declared["identity"].as_str() == Some(old.as_str());
        if owns {
            let mut found = Vec::new();
            declared_identities(declared, &mut found);
            for identity in found {
                for (slot, separator) in
                    [("variant", '-'), ("constraint", '-'), ("constraint", '/')]
                {
                    let prefix = format!("ix://{package}/{slot}/{id}{separator}");
                    if let Some(rest) = identity.strip_prefix(&prefix) {
                        renames.insert(
                            identity.to_owned(),
                            format!("ix://{package}/{slot}/{name}{separator}{rest}"),
                        );
                    }
                }
            }
        }
        for declared in declared["relationships"].as_array().into_iter().flatten() {
            let Some(identity) = declared["identity"].as_str() else {
                continue;
            };
            let Some(mut tail) = identity.strip_prefix(&relationship).map(str::to_owned) else {
                continue;
            };
            if owns {
                if let Some(rest) = tail.strip_prefix(&format!("{id}-")) {
                    tail = format!("{name}-{rest}");
                }
            }
            if declared["targetEnd"]["type"].as_str() == Some(old.as_str()) {
                if let Some(rest) = tail.strip_suffix(&format!("-{id}")) {
                    tail = format!("{rest}-{name}");
                }
            }
            let renamed = format!("{relationship}{tail}");
            if renamed != identity {
                renames.insert(identity.to_owned(), renamed);
            }
        }
    }
    renames
}

/// Declare each artifact whose id is not an FSL identifier (a hyphenated
/// `SM-ORDER-LIFECYCLE`) under an identifier a rule can name: the type's display
/// name when that is one no declaration holds, else the id sanitized. Every
/// identity that carries the id is renamed with it. Returns the document and
/// each renamed id's new name; two records that need one name are refused.
#[implements("FR-355-AC-19")]
fn with_fsl_names(
    bytes: &[u8],
    ids: &[&str],
) -> Result<(Vec<u8>, BTreeMap<String, String>), InventoryPackageFailure> {
    let mut document: serde_json::Value =
        serde_json::from_slice(bytes).map_err(InventoryPackageFailure::Assemble)?;
    let package = document["package"]["identity"]
        .as_str()
        .unwrap_or_default()
        .to_owned();
    let mut names: BTreeMap<String, String> = BTreeMap::new();
    for id in ids.iter().copied().filter(|id| !identifier_shaped(id)) {
        let types = document["types"].as_array().cloned().unwrap_or_default();
        let old = format!("ix://{package}/{id}");
        let Some(declared) = types
            .iter()
            .find(|declared| declared["identity"].as_str() == Some(old.as_str()))
        else {
            continue;
        };
        let display = declared["displayName"].as_str().unwrap_or_default();
        let mut taken = Vec::new();
        declared_identities(&document, &mut taken);
        let free = |name: &str| !taken.contains(&format!("ix://{package}/{name}").as_str());
        let fallback = sanitized(id);
        let name = if identifier_shaped(display) && free(display) {
            display.to_owned()
        } else if free(&fallback) {
            fallback
        } else {
            let holder = names
                .iter()
                .find(|(_, name)| **name == fallback)
                .map_or(fallback.as_str(), |(holder, _)| holder.as_str());
            return Err(InventoryPackageFailure::Name {
                record: id.to_owned(),
                holder: holder.to_owned(),
                name: fallback.clone(),
            });
        };
        let new = format!("ix://{package}/{name}");
        let slots = slot_renames(&types, &package, (id, &name));
        rename_identity(&mut document, &old, &new, &slots);
        names.insert(id.to_owned(), name);
    }
    let bytes = serde_json::to_vec(&document).map_err(InventoryPackageFailure::Assemble)?;
    Ok((bytes, names))
}

#[cfg(test)]
mod tests {
    use super::with_fsl_names;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    /// QSL-4967: a relationship identity names its owner and its target, so
    /// both follow a renamed record, whichever is renamed first.
    #[test]
    #[trace("FR-355-AC-19")]
    fn a_relationship_identity_follows_its_renamed_owner_and_target() {
        let document = json!({
            "package": {"identity": "fixture/domain"},
            "types": [
                {"identity": "ix://fixture/domain/ACC-MAIN", "displayName": "Account"},
                {
                    "identity": "ix://fixture/domain/DOM-SHOP",
                    "displayName": "Shop",
                    "relationships": [{
                        "identity": "ix://fixture/domain/relationship/DOM-SHOP-has-ACC-MAIN",
                        "targetEnd": {"type": "ix://fixture/domain/ACC-MAIN"}
                    }]
                }
            ]
        });
        let bytes = serde_json::to_vec(&document).unwrap();
        for ids in [["ACC-MAIN", "DOM-SHOP"], ["DOM-SHOP", "ACC-MAIN"]] {
            let (renamed, _) = with_fsl_names(&bytes, &ids).unwrap();
            let renamed: Value = serde_json::from_slice(&renamed).unwrap();
            let relationship = &renamed["types"][1]["relationships"][0];
            assert_eq!(
                relationship["identity"], "ix://fixture/domain/relationship/Shop-has-Account",
                "{ids:?}"
            );
            assert_eq!(
                relationship["targetEnd"]["type"], "ix://fixture/domain/Account",
                "{ids:?}"
            );
        }
    }
}
