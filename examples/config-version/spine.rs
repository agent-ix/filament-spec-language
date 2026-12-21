// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-108 (TC-469): the spine counterpart of this directory's
//! native fixtures -- the `1-draft` unit, the Semantic IR 2.0.0 domain
//! package, FR-106 snapshot/invocation documents and a `ClauseRunRequest`,
//! written from the *same* `cases::CaseSpec` catalog `fixtures.rs` already
//! reads for the native files (FR-108's own Behavior: "one datum for both
//! paths").
//!
//! `clause-run-request.json` is written for reproducibility beside the
//! other spine files, in `native-run/1`'s own idiom, but it is not read back
//! by a generic decoder: `run_clause`'s `ClauseRunRequest` is a Rust struct
//! with no wire format of its own (unlike `native-run/1`, which the CLI's
//! own `model_source`/`runtime` readers parse), and building one would be a
//! new subsystem outside this ticket's scope. [`request`] below
//! reconstructs the same `ClauseRunRequest` directly from the files this
//! module wrote (the unit, the domain package and the snapshot/invocation
//! documents), so the spine test still runs over exactly the bytes on disk,
//! not a second, only-in-memory copy of the case data.

use super::cases::{Case, Input, Row};
use fsl_replay::spine::{
    ClauseArgument, ClauseArgumentValue, ClauseRunRequest, ClauseRunSource, DependencyInput,
    SpineLimits,
};
use fsl_replay_spine::spine::ClauseRunSelection;
use fsl_semantics::model::observation::{
    AnchorKind, ClauseSelection, ClauseSelectionInput, DocumentRef, ObservationLimits,
    SelectedAnchor, SelectedObject,
};
use serde_json::{json, Value};
use std::{collections::BTreeMap, io, path::Path};

/// The unit text and domain package, shared with `fsl-package`'s
/// emission-to-admission corpus.
#[path = "spine_unit.rs"]
mod unit;
pub(crate) use unit::{DOMAIN_PACKAGE, PACKAGE_IDENTITY};

fn config_version_type() -> String {
    format!("ix://{PACKAGE_IDENTITY}/ConfigVersion")
}

fn population_identity() -> String {
    format!("ix://{PACKAGE_IDENTITY}/config_history")
}

/// FR-108's own fixed `SourceIdentity` for the compiled unit, shared by
/// every case (see [`request`]'s own doc for why it must not be
/// case-suffixed) and by every direct front-end composition comparing
/// against it (`tests/it/config_version_spine.rs`'s step 6 tests). One
/// function, not three copies of the same literal (SR-768 FND-005).
pub fn unit_identity() -> fsl_foundation::SourceIdentity {
    fsl_foundation::SourceIdentity::new("agent-ix", "ix://example/config-version/spine/unit")
}

/// FR-108's own `1-draft` unit text ([`unit::unit_text`]) selecting
/// [`DOMAIN_PACKAGE`] by its identity.
pub fn unit_text() -> String {
    unit::unit_text()
}

fn identity_json(case: Case, role: &str) -> Value {
    json!({
    "authority": "agent-ix",
    "identity": format!("ix://example/config-version/spine/{role}/{}", case.id()),
    })
}

fn document_ref(identity: &Value) -> DocumentRef {
    DocumentRef {
        authority: identity["authority"].as_str().unwrap().to_owned(),
        identity: identity["identity"].as_str().unwrap().to_owned(),
    }
}

fn model_header() -> Value {
    json!({"identity": PACKAGE_IDENTITY})
}

/// A `filament.state.snapshot/v1` document over `rows`, `complete` per the
/// case's own population completeness.
fn snapshot_bytes(case: Case, role: &str, rows: &[Row], complete: bool) -> Vec<u8> {
    let config_version = config_version_type();
    let population = population_identity();
    let objects: Vec<Value> = rows
        .iter()
        .map(|row| {
            let parent = match row.parent {
                Some(key) => {
                    json!({"present": {"reference": {"population": population, "key": key}}})
                }
                None => json!({"absent": {}}),
            };
            json!({
                "key": row.key, "type": config_version,
                "fields": {"versionNumber": {"integer": row.version.to_string()}, "parent": parent},
            })
        })
        .collect();
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": identity_json(case, role),
        "observation": role,
        "anchor": {"kind": "handler", "name": "validate"},
        "model": model_header(),
        "populations": [{"population": population, "complete": complete, "objects": objects}],
    })
    .to_string()
    .into_bytes()
}

/// A `filament.state.invocation/v1` document over `pre`/`post`'s own
/// identities and digests, self object `self_key`. FR-108's own operation
/// (`attemptUpdate`) takes no parameters, returns `Boolean` and its frame
/// modifies exactly `versionNumber`; `created`/`deleted` are always empty
/// (no case creates or deletes an object).
fn invocation_bytes(
    case: Case,
    self_key: &str,
    pre: &DocumentRef,
    post: &DocumentRef,
    result: bool,
) -> Vec<u8> {
    let identity =
        |label: &DocumentRef| json!({"authority": label.authority, "identity": label.identity});
    json!({
        "format": "filament.state.invocation/v1",
        "identity": identity_json(case, "invocation"),
        "model": model_header(),
        "context": config_version_type(),
        "operation": "attemptUpdate",
        "self": {"population": population_identity(), "key": self_key},
        "pre": {"identity": identity(pre)},
        "post": {"identity": identity(post)},
        "parameters": {},
        "result": {"boolean": result},
        "created": [],
        "deleted": [],
    })
    .to_string()
    .into_bytes()
}

fn write_json(directory: &Path, file: &str, bytes: &[u8]) -> io::Result<()> {
    std::fs::write(directory.join(file), bytes)
}

/// Every input document [`request`] needs, plus the selection it names.
struct Written {
    snapshots: fsl_semantics::model::observation::DocumentProvision,
    invocations: fsl_semantics::model::observation::DocumentProvision,
    selection: ClauseRunSelection,
}

fn write_current(
    directory: &Path,
    case: Case,
    rows: &[Row],
    self_key: &str,
) -> io::Result<Written> {
    let complete = case.spec().complete;
    let bytes = snapshot_bytes(case, "current", rows, complete);
    write_json(directory, "spine-snapshot.json", &bytes)?;
    let label = document_ref(&identity_json(case, "current"));
    let selection = ClauseSelection {
        name: case.spec().clause.name.to_owned(),
        input: ClauseSelectionInput::Current {
            snapshot: label.clone(),
            anchor: SelectedAnchor {
                kind: AnchorKind::Handler,
                name: "validate".to_owned(),
            },
            self_object: Some(SelectedObject {
                population: fsl_semantics::model::key::PopulationKey::decode(population_identity()),
                key: self_key.to_owned(),
            }),
        },
    };
    Ok(Written {
        snapshots: BTreeMap::from([(label.clone(), bytes)]),
        invocations: BTreeMap::new(),
        selection: ClauseRunSelection::Clause(selection),
    })
}

fn write_update(
    directory: &Path,
    case: Case,
    pre: &[Row],
    post: &[Row],
    result: bool,
) -> io::Result<Written> {
    let complete = case.spec().complete;
    let pre_bytes = snapshot_bytes(case, "pre", pre, complete);
    let post_bytes = snapshot_bytes(case, "post", post, complete);
    write_json(directory, "spine-pre-snapshot.json", &pre_bytes)?;
    write_json(directory, "spine-post-snapshot.json", &post_bytes)?;
    let pre_ref = document_ref(&identity_json(case, "pre"));
    let post_ref = document_ref(&identity_json(case, "post"));
    let invocation_bytes = invocation_bytes(case, "child", &pre_ref, &post_ref, result);
    write_json(directory, "spine-invocation.json", &invocation_bytes)?;
    let invocation_ref = document_ref(&identity_json(case, "invocation"));
    let selection = ClauseSelection {
        name: case.spec().clause.name.to_owned(),
        input: ClauseSelectionInput::Invocation {
            invocation: invocation_ref.clone(),
        },
    };
    Ok(Written {
        snapshots: BTreeMap::from([(pre_ref, pre_bytes), (post_ref, post_bytes)]),
        invocations: BTreeMap::from([(invocation_ref.clone(), invocation_bytes)]),
        selection: ClauseRunSelection::Clause(selection),
    })
}

/// `sameIdentity(a, b)`, `distinct-identities`' own function selection:
/// `a` the self key, `b` the other key, over the case's own current
/// snapshot (FR-108's own Corpus table row).
fn write_function(
    directory: &Path,
    case: Case,
    rows: &[Row],
    self_key: &str,
    other_key: &str,
) -> io::Result<Written> {
    let complete = case.spec().complete;
    let bytes = snapshot_bytes(case, "current", rows, complete);
    write_json(directory, "spine-snapshot.json", &bytes)?;
    let label = document_ref(&identity_json(case, "current"));
    let reference = |key: &str| ClauseArgumentValue::Reference {
        population: fsl_semantics::model::key::PopulationKey::decode(population_identity()),
        key: key.to_owned(),
    };
    let selection = ClauseRunSelection::Function {
        name: "sameIdentity".to_owned(),
        arguments: vec![
            ClauseArgument {
                parameter: "a".to_owned(),
                value: reference(self_key),
            },
            ClauseArgument {
                parameter: "b".to_owned(),
                value: reference(other_key),
            },
        ],
        snapshot: label.clone(),
        snapshot_path: None,
    };
    Ok(Written {
        snapshots: BTreeMap::from([(label.clone(), bytes)]),
        invocations: BTreeMap::new(),
        selection,
    })
}

fn written(directory: &Path, case: Case) -> io::Result<Written> {
    match case.spec().input {
        Input::Current {
            rows,
            self_key,
            other: Some(other),
        } => write_function(directory, case, rows, self_key, other),
        Input::Current { rows, self_key, .. } => write_current(directory, case, rows, self_key),
        Input::Update { pre, post, result } => write_update(directory, case, pre, post, result),
    }
}

/// Emits FR-108's spine files into `directory`, creating it: the unit, the
/// domain package, the FR-106 documents, and a `clause-run-request.json`
/// (reproducibility only, see this module's own doc).
pub fn write(directory: &Path, case: Case) -> io::Result<()> {
    std::fs::create_dir_all(directory)?;
    let unit = unit_text();
    write_json(directory, "spine-unit.native", unit.as_bytes())?;
    write_json(
        directory,
        "spine-model.semantic-ir.json",
        DOMAIN_PACKAGE.as_bytes(),
    )?;
    let written = written(directory, case)?;
    let selection = match &written.selection {
        ClauseRunSelection::Clause(clause)
        | ClauseRunSelection::ClauseWithPath {
            selection: clause, ..
        } => json!({
            "kind": "clause",
            "name": clause.name,
            "input": match &clause.input {
                ClauseSelectionInput::Current { .. } => "current",
                ClauseSelectionInput::PreCall { .. } => "pre-call",
                ClauseSelectionInput::Invocation { .. } => "invocation",
                ClauseSelectionInput::Context { .. } => "context",
            },
        }),
        ClauseRunSelection::Function {
            name, arguments, ..
        } => json!({
            "kind": "function",
            "name": name,
            "arguments": arguments.iter().map(|argument| json!({
                "parameter": argument.parameter,
                "value": match &argument.value {
                    ClauseArgumentValue::Integer(value) => json!(value),
                    ClauseArgumentValue::Reference { population, key } => {
                        json!({"reference": {"population": population, "key": key}})
                    }
                    ClauseArgumentValue::Form(form) => form.clone(),
                },
            })).collect::<Vec<_>>(),
        }),
        ClauseRunSelection::Frame { operation, .. } => json!({
            "kind": "frame",
            "operation": operation.to_string(),
        }),
        ClauseRunSelection::CanonicalFunction { .. } => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "a canonical function selection requires the native-run/1 wire form",
            ));
        }
        // The `clause-run/1` corpus form names state clauses, functions and
        // frames; a temporal selection has no such form.
        ClauseRunSelection::Temporal { .. } | ClauseRunSelection::SampledTemporal { .. } => {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "a temporal selection has no clause-run/1 wire form",
            ))
        }
    };
    let request = json!({"format": "clause-run/1", "request": {
        "source": {"file": "spine-unit.native", "identity": "example/config-version-spine-unit"},
        "models": [{"format": "semantic-ir/2.0.0", "file": "spine-model.semantic-ir.json"}],
        "snapshots": written.snapshots.keys().map(|reference| reference.identity.clone()).collect::<Vec<_>>(),
        "invocations": written.invocations.keys().map(|reference| reference.identity.clone()).collect::<Vec<_>>(),
        "selection": selection,
    }});
    write_json(
        directory,
        "clause-run-request.json",
        serde_json::to_vec_pretty(&request)?.as_slice(),
    )?;
    Ok(())
}

/// Reconstructs the [`ClauseRunRequest`] [`write`] wrote `directory`'s files
/// for. `written` is the one function that both writes the FR-106 documents
/// and builds the selection over them, so this reruns it (rewriting the same
/// deterministic bytes, AC-4) rather than duplicating its per-input-kind
/// match in a second, read-only copy.
// This module is included by `tests/it`'s `config_version_spine` support
// module, which calls `request` over the written documents.
#[cfg_attr(not(test), allow(dead_code))]
pub fn request(directory: &Path, case: Case) -> io::Result<ClauseRunRequest> {
    let unit = std::fs::read(directory.join("spine-unit.native"))?;
    // `missing-model`'s own corpus row (FR-108: "ParentOrder, no package") --
    // the unit still declares `model Config = ...`, but the request supplies
    // no package for it, exactly as native's own `include_model: false`
    // leaves `models` empty in `request.json`.
    let packages = if case.spec().include_model {
        let package = std::fs::read(directory.join("spine-model.semantic-ir.json"))?;
        let context = fsl_replay_base::test_support::FixtureContext::new();
        fsl_model_intake::package_input([package.as_slice()], context.bounds(), context.storage())
            .map_err(|refusal| io::Error::other(format!("{refusal:?}")))?
    } else {
        fsl_semantics::model::intake::ModelPackageInput::new()
    };
    let written = written(directory, case)?;
    Ok(ClauseRunRequest {
        clocks: Default::default(), // Every case reads byte-identical `unit_text()`, so the unit's own
        // `SourceIdentity` and package name are the same fixed values across
        // cases (TC-469 step 6's "every case shares the same unit and
        // package").
        package_name: String::from("config-version-spine"),
        source: ClauseRunSource::Program {
            identity: unit_identity(),
            path: "spine-unit.native".to_owned(),
            bytes: unit,
        },
        packages,
        dependencies: DependencyInput::default(),
        snapshots: written.snapshots,
        invocations: written.invocations,
        selection: written.selection,
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        // `value-limit-stop` uses a zero value-occurrence ceiling: the unit
        // compiles under normal value limits, then its first evaluated
        // expression is stopped. Every other case uses the published limits.
        accounting: {
            let defaults = fsl_replay_base::limits::default_value_limits();
            filament_exact::ValueLimits {
                integer_bits: case.spec().integer_bits.unwrap_or(defaults.integer_bits),
                value_occurrences: case
                    .spec()
                    .value_occurrences
                    .unwrap_or(defaults.value_occurrences),
                ..defaults
            }
        },
        cancel: filament_exact::Cancel::new(),
    })
}
