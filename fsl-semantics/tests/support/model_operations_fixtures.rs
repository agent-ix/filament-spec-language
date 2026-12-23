// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-458's `ConfigVersion` fixture package and the helpers that admit and
//! assemble it. Several integration binaries load this file as
//! `crate::model_operations`; the binary that holds the TC-458 tests
//! (`it/model_operations.rs`) re-exports it.

use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, ValueType};
use fsl_semantics::check::PackageDeclarations;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::meaning;
use fsl_semantics::model::intake::{ModelPackageDocument, ModelPackageInput};
use serde_json::{json, Value};

// Keep this shared fixture independent of its host integration binary's
// crate-root modules. The wrapper supplies bounded contexts for these calls.
#[path = "kernel.rs"]
mod kernel;

pub(crate) fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> ModelPackageInput {
    let mut packages = ModelPackageInput::new();
    for bytes in documents {
        let value: Value = serde_json::from_slice(bytes).expect("the fixture is JSON");
        let identity = value["package"]["identity"]
            .as_str()
            .expect("the fixture declares its package identity")
            .to_owned();
        packages
            .insert(
                identity,
                ModelPackageDocument::from_value(value),
                bytes.len() as u64,
            )
            .expect("fixture package identities are unique");
    }
    packages
}
/// The original tc464_step5_a_non_reference_parameter_requires_no_population input, before observation construction.
pub(crate) fn tc464_flag_source() -> (Vec<u8>, String) {
    let flag = operation(
        "flag",
        json!([operation_parameter(
            "flag",
            "b",
            "ix://filament/native/Boolean"
        )]),
        None,
        empty_frame(),
    );
    let document = with_archive_population(config_version_document_with_operations(vec![
        attempt_update_modifies_version_and_parent(),
        probe_operation(),
        flag,
    ]));
    let clauses =
        format!("{TC465_CLAUSES}pre FlagHolds using v on Config::ConfigVersion::flag {{ b }}\n");
    (document, clauses)
}

/// The original a_supertype_object_refuses_a_subtype_parameter_with_wrong_value_kind input, before observation construction.
pub(crate) fn tc464_sub_target_source() -> (Vec<u8>, String) {
    let probe_sub = operation(
        "probeSub",
        json!([operation_parameter(
            "probeSub",
            "subject",
            "ix://example/config-version/Sub"
        )]),
        None,
        empty_frame(),
    );
    let document = with_archive_population(config_version_document_with_operations(vec![
        attempt_update_modifies_version_and_parent(),
        probe_operation(),
        probe_sub,
    ]));
    let clauses = format!(
        "{TC465_CLAUSES}pre SubTargetHolds using v on Config::ConfigVersion::probeSub {{ true }}\n"
    );
    (document, clauses)
}

/// The original an_out_of_range_argument_refuses_whatever_the_limits input, before observation construction.
pub(crate) fn tc464_integer_argument_source() -> (Vec<u8>, String) {
    let probe_int = operation(
        "probeInt",
        json!([operation_parameter(
            "probeInt",
            "amount",
            &version_number_identity()
        )]),
        None,
        empty_frame(),
    );
    let document = with_archive_population(config_version_document_with_operations(vec![
        attempt_update_modifies_version_and_parent(),
        probe_operation(),
        probe_int,
    ]));
    let clauses = format!(
        "{TC465_CLAUSES}pre AmountHolds using v on Config::ConfigVersion::probeInt {{ true }}\n"
    );
    (document, clauses)
}

/// The original a_creation_of_a_subtype_of_a_creates_grant_admits input, before observation construction.
pub(crate) fn tc465_creates_subtype_document() -> Vec<u8> {
    let config_version = "ix://example/config-version/ConfigVersion";
    add_sub_type(
        tc465_document_with(operation(
            "attemptUpdate",
            json!([]),
            Some("ix://filament/native/Boolean"),
            json!({
                "modifies": [config_version_identity("versionNumber")],
                "creates": [config_version],
                "deletes": [],
            }),
        )),
        &["ix://example/config-version/config_history"],
    )
}

/// The owning state test's original source/model fixture.
pub(crate) fn frame_test_document() -> Vec<u8> {
    config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    )
}

/// The owning state test's original source/model fixture.
pub(crate) const FRAME_CLAUSES: &str =
    "pre AttemptUpdatePre using v on Config::ConfigVersion::attemptUpdate \
    { true }\npost AttemptUpdatePost using v on Config::ConfigVersion::attemptUpdate { true }\n";

/// The owning state test's original source/model fixture.
pub(crate) const TC465_CLAUSES: &str =
    "invariant ParentOrder using v on Config::ConfigVersion at current { \
    present(self.parent) implies deref(value(self.parent)).versionNumber < self.versionNumber }\n\
    post VersionUnchanged using v on Config::ConfigVersion::attemptUpdate { \
    self.versionNumber = pre(self.versionNumber) }\n\
    pre ReachesTarget using v on Config::ConfigVersion::probe { \
    reaches(self, subject, parent) }\n\
    post ProbeHolds using v on Config::ConfigVersion::probe { true }\n";
/// The original TC465 hierarchy input, with the caller's exact depth.
pub(crate) fn tc465_deep_hierarchy_document(depth: usize) -> Vec<u8> {
    let config_version = "ix://example/config-version/ConfigVersion";
    let type_name = |level: usize| format!("ix://example/config-version/Deep{level}");
    let mut envelope: serde_json::Value =
        serde_json::from_slice(&tc465_document()).expect("valid JSON");
    for level in 1..=depth {
        let identity = type_name(level);
        let parent = if level == 1 {
            config_version.to_owned()
        } else {
            type_name(level - 1)
        };
        envelope["types"].as_array_mut().unwrap().push(json!({
            "identity": identity,
            "displayName": identity,
            "kind": {"module": "example/config-version", "name": "object_type"},
            "roles": [],
            "origin": {
                "generated": {
                    "generatorIdentity": identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity],
                }
            },
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
            "supertypes": [parent],
            "fields": [],
            "operations": [],
        }));
    }
    serde_json::to_vec(&envelope).expect("valid JSON")
}

// Original state-clause model inputs, shared with the S4 formatter tests.
/// `attemptUpdate` with `modifies: [versionNumber]`, no parameters, result
/// `Boolean` -- TC-458's own operation, reused verbatim by name.
pub(crate) fn attempt_update_modifies_version_number() -> serde_json::Value {
    operation(
        "attemptUpdate",
        json!([]),
        Some("ix://filament/native/Boolean"),
        json!({
            "modifies": [config_version_identity("versionNumber")],
            "creates": [],
            "deletes": [],
        }),
    )
}

/// `attemptUpdate` with `modifies: [versionNumber, parent]` (TC-459 step 4).
pub(crate) fn attempt_update_modifies_version_and_parent() -> serde_json::Value {
    operation(
        "attemptUpdate",
        json!([]),
        Some("ix://filament/native/Boolean"),
        json!({
            "modifies": [
                config_version_identity("versionNumber"),
                config_version_identity("parent"),
            ],
            "creates": [],
            "deletes": [],
        }),
    )
}

/// `probe(subject: ConfigVersion)`, no result, empty frame (TC-459 step 5,
/// TC-466 step 3's fixture variant).
pub(crate) fn probe_operation() -> serde_json::Value {
    let config_version = "ix://example/config-version/ConfigVersion";
    operation(
        "probe",
        json!([operation_parameter("probe", "subject", config_version)]),
        None,
        empty_frame(),
    )
}

/// `document` with `Other`, an object type unrelated to `ConfigVersion` (no
/// supertypes, nothing specializes it), and the population `others` whose
/// only declared member is `Other`.
pub(crate) fn with_unrelated_population(document: Vec<u8>) -> Vec<u8> {
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let other = "ix://example/config-version/Other";
    let others = "ix://example/config-version/others";
    envelope["types"].as_array_mut().unwrap().push(json!({
        "identity": other,
        "displayName": other,
        "kind": {"module": "example/config-version", "name": "object_type"},
        "roles": [],
        "origin": {
            "generated": {
                "generatorIdentity": other,
                "generatorVersion": "1.0.0",
                "inputIdentities": [other],
            }
        },
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": [],
        "fields": [],
        "operations": [],
    }));
    envelope["populations"].as_array_mut().unwrap().push(json!({
        "identity": others,
        "displayName": others,
        "kind": {"module": "example/config-version", "name": "population"},
        "members": [other],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": others,
                "generatorVersion": "1.0.0",
                "inputIdentities": [others],
            }
        },
    }));
    serde_json::to_vec(&envelope).expect("valid JSON")
}

pub(crate) fn tc465_document_with(operation: serde_json::Value) -> Vec<u8> {
    config_version_document_with_operations(vec![operation, probe_operation()])
}

pub(crate) fn tc465_document() -> Vec<u8> {
    tc465_document_with(attempt_update_modifies_version_and_parent())
}

/// [`tc465_document`], with `attemptUpdate` modifying `[parent]` only
/// (row 27: an authorized-elsewhere change outside `modifies` must still
/// refuse).
pub(crate) fn tc465_document_with_frame_modifies_parent_only() -> Vec<u8> {
    tc465_document_with(operation(
        "attemptUpdate",
        json!([]),
        Some("ix://filament/native/Boolean"),
        json!({
            "modifies": ["ix://example/config-version/ConfigVersion/parent"],
            "creates": [],
            "deletes": [],
        }),
    ))
}

/// [`tc465_document`], with `ConfigVersion` also declaring `tags`, a set
/// of `ConfigVersion` (row 17: check 6.2's set/bag/ordered-set refusal).
/// Mutated directly at the JSON level (`config_version_document_with_
/// operations` has no set-field builder), matching the ad hoc envelope
/// patching [`config_version_document_with_population`] already uses for
/// its own extra population.
pub(crate) fn tc465_document_with_set_field() -> Vec<u8> {
    let document = tc465_document();
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let config_version = "ix://example/config-version/ConfigVersion";
    let tags_identity = format!("{config_version}/tags");
    envelope["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|entry| entry["identity"] == config_version)
        .expect("ConfigVersion is declared")["fields"]
        .as_array_mut()
        .expect("ConfigVersion declares fields")
        .push(json!({
            "identity": tags_identity,
            "name": "tags",
            "typeRef": config_version,
            "presence": "required",
            "nullable": false,
            "defaultKind": "none",
            "multiplicity": {"lower": 0, "upper": 5, "ordered": false, "unique": true},
            "origin": {
                "generated": {
                    "generatorIdentity": tags_identity,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [tags_identity],
                }
            },
        }));
    serde_json::to_vec(&envelope).expect("valid JSON")
}

/// [`tc465_document`], with an extra object type `Note` declared but named
/// by no population's `members` (row 32: check 6.1's wrong-role-mapping
/// for an object whose type is not a member type of its population).
pub(crate) fn tc465_document_with_note_type() -> Vec<u8> {
    let document = tc465_document();
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let note = "ix://example/config-version/Note";
    envelope["types"].as_array_mut().unwrap().push(json!({
        "identity": note,
        "displayName": note,
        "kind": {"module": "example/config-version", "name": "object_type"},
        "roles": [],
        "origin": {
            "generated": {
                "generatorIdentity": note,
                "generatorVersion": "1.0.0",
                "inputIdentities": [note],
            }
        },
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": [],
        "fields": [],
        "operations": [],
    }));
    serde_json::to_vec(&envelope).expect("valid JSON")
}

/// [`tc465_document_with`]'s `attemptUpdate` modifying `[versionNumber]`
/// only, plus an independent object type `Tag` (no supertype relation to
/// `ConfigVersion`) that declares its *own* field also named
/// `versionNumber` -- same display name, unrelated declaring type. `Tag` is
/// declared a member of `config_history` too (SR-750 FND-007 round 2's own
/// cross-type test: a grant on `ConfigVersion::versionNumber` must never
/// authorize a write to `Tag::versionNumber`, a same-named field of an
/// unrelated type).
pub(crate) fn tc465_document_with_tag_type_sharing_a_field_name() -> Vec<u8> {
    let document = tc465_document_with(attempt_update_modifies_version_number());
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let tag = "ix://example/config-version/Tag";
    let tag_version_number = format!("{tag}/versionNumber");
    envelope["types"].as_array_mut().unwrap().push(json!({
        "identity": tag,
        "displayName": tag,
        "kind": {"module": "example/config-version", "name": "object_type"},
        "roles": [],
        "origin": {
            "generated": {
                "generatorIdentity": tag,
                "generatorVersion": "1.0.0",
                "inputIdentities": [tag],
            }
        },
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": [],
        "fields": [{
            "identity": tag_version_number,
            "name": "versionNumber",
            "typeRef": "ix://filament/native/Integer",
            "presence": "required",
            "nullable": false,
            "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": {
                "generated": {
                    "generatorIdentity": tag_version_number.clone(),
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [tag_version_number],
                }
            },
        }],
        "operations": [],
    }));
    envelope["populations"][0]["members"]
        .as_array_mut()
        .unwrap()
        .push(json!(tag));
    serde_json::to_vec(&envelope).expect("valid JSON")
}

/// [`tc465_document_with`]'s `attemptUpdate` modifying `[versionNumber]`
/// only, plus `Sub` (a subtype of `ConfigVersion` and a member of
/// `config_history`) declaring `version`, which redefines
/// `ConfigVersion::versionNumber` under another name.
pub(crate) fn tc465_document_with_sub_redefining_version_number() -> Vec<u8> {
    let document = add_sub_type(
        tc465_document_with(attempt_update_modifies_version_number()),
        &["ix://example/config-version/config_history"],
    );
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let sub = "ix://example/config-version/Sub";
    let version = format!("{sub}/version");
    let sub_type = envelope["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|entry| entry["identity"] == sub)
        .expect("Sub is declared");
    sub_type["fields"] = json!([{
        "identity": version,
        "name": "version",
        // The same bound `VersionNumber` (`Int[0, 1000]`) that
        // `ConfigVersion::versionNumber` declares, so this redefinition does
        // not widen it and the package admits. A native `Integer` here would
        // widen it and refuse `RedefinitionWidens` at assembly, which is
        // covered in `type_environment_model.rs`, not here.
        "typeRef": version_number_identity(),
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "redefines": config_version_identity("versionNumber"),
        "origin": {
            "generated": {
                "generatorIdentity": version.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [version],
            }
        },
    }]);
    serde_json::to_vec(&envelope).expect("valid JSON")
}

/// [`tc465_document`], with an extra object type `Sub` (`supertypes:
/// [ConfigVersion]`, no fields/operations of its own), declared as
/// `config_history`'s own second member type (row 39: `Sub` "is a member
/// type of `config_history`", `TC-465-admission-refuses-each-input-defect.md:67`
/// -- not merely covered by conformance, so check 6.1 never refuses a `Sub`
/// object as an undeclared member type).
pub(crate) fn tc465_document_with_sub_subtype() -> Vec<u8> {
    add_sub_type(
        tc465_document(),
        &["ix://example/config-version/config_history"],
    )
}

/// Appends object type `Sub` (`supertypes: [ConfigVersion]`, no fields or
/// operations of its own) to `document`, and declares it a member of every
/// population in `populations` (by identity).
pub(crate) fn add_sub_type(document: Vec<u8>, populations: &[&str]) -> Vec<u8> {
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let config_version = "ix://example/config-version/ConfigVersion";
    let sub = "ix://example/config-version/Sub";
    envelope["types"].as_array_mut().unwrap().push(json!({
        "identity": sub,
        "displayName": sub,
        "kind": {"module": "example/config-version", "name": "object_type"},
        "roles": [],
        "origin": {
            "generated": {
                "generatorIdentity": sub,
                "generatorVersion": "1.0.0",
                "inputIdentities": [sub],
            }
        },
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": [config_version],
        "fields": [],
        "operations": [],
    }));
    for population in envelope["populations"].as_array_mut().unwrap() {
        if populations.contains(&population["identity"].as_str().unwrap()) {
            population["members"]
                .as_array_mut()
                .unwrap()
                .push(json!(sub));
        }
    }
    serde_json::to_vec(&envelope).expect("valid JSON")
}

/// [`tc465_document`], with `Sub` (see [`add_sub_type`]) and a second,
/// unbounded population `archive` whose only declared member is `Sub`
/// (rows 40, 41). FR-104 (`FR-104-check-state-clauses.md:194-195,216-221`,
/// as amended): a population declaration never has a maximum,
/// so `archive`, like `config_history`, is simply an unbounded
/// `Population(None)` -- no wire field expresses a maximum at all.
/// `archive` never covers a clause on `ConfigVersion` itself: population
/// coverage is by conformance downward only (a clause on a *subtype*
/// reaches its supertype's population, never the reverse,
/// `population_coverage_is_by_conformance_and_absent_when_none_covers`),
/// so declaring `archive`'s member as `Sub` (not `ConfigVersion`) keeps
/// `config_history` the sole population `ConfigVersion`'s own clauses
/// resolve against -- no S3 `ambiguous_declaration`/`ambiguous-name`.
pub(crate) fn tc465_document_with_archive_population() -> Vec<u8> {
    with_archive_population(tc465_document())
}

/// `document` with `Sub` (see [`add_sub_type`]) and the unbounded
/// population `archive` whose only declared member is `Sub`
/// ([`tc465_document_with_archive_population`]).
pub(crate) fn with_archive_population(document: Vec<u8>) -> Vec<u8> {
    let document = add_sub_type(document, &[]);
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let sub = "ix://example/config-version/Sub";
    let archive = "ix://example/config-version/archive";
    envelope["populations"].as_array_mut().unwrap().push(json!({
        "identity": archive,
        "displayName": archive,
        "kind": {"module": "example/config-version", "name": "population"},
        "members": [sub],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": archive,
                "generatorVersion": "1.0.0",
                "inputIdentities": [archive],
            }
        },
    }));
    serde_json::to_vec(&envelope).expect("valid JSON")
}

/// [`tc465_document_with_archive_population`], with `attemptUpdate`
/// modifying `[versionNumber]` only (row 40: a `parent` change anywhere,
/// in any population, must be unauthorized).
pub(crate) fn tc465_document_with_archive_population_and_narrow_frame() -> Vec<u8> {
    let document = tc465_document_with_archive_population();
    let mut envelope: serde_json::Value = serde_json::from_slice(&document).expect("valid JSON");
    let config_version = "ix://example/config-version/ConfigVersion";
    envelope["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|entry| entry["identity"] == config_version)
        .expect("ConfigVersion is declared")["operations"][0]["frame"]["modifies"] =
        json!(["ix://example/config-version/ConfigVersion/versionNumber"]);
    serde_json::to_vec(&envelope).expect("valid JSON")
}

pub(crate) const PACKAGE_IDENTITY: &str = "example/config-version";

pub(crate) fn wire_envelope(constructs: Value, types: Value, populations: Value) -> Value {
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {
            "identity": format!("ix://{PACKAGE_IDENTITY}/spec"),
            "version": "1.0.0",
            "dialect": "spec-bundle",
        },
        "package": {
            "identity": PACKAGE_IDENTITY,
            "version": "1.0.0",
            "mappingVersions": [],
            "profileVersions": [],
        },
        "occurrences": [],
        "extensions": [],
        "constructs": constructs,
        "types": types,
        "populations": populations,
    })
}

pub(crate) fn wire_construct(name: &str, meaning: &str, members: Value) -> Value {
    json!({
        "kind": {"module": PACKAGE_IDENTITY, "name": name},
        "moduleVersion": "1.0.0",
        "construct": {
            "identity": "none",
            "shape": "record",
            "members": members,
            "meaning": meaning,
        },
    })
}

pub(crate) fn wire_type(identity: &str, kind_name: &str, extra: Value) -> Value {
    let mut node = json!({
        "identity": identity,
        "displayName": identity,
        "kind": {"module": PACKAGE_IDENTITY, "name": kind_name},
        "roles": [],
        "origin": {
            "generated": {
                "generatorIdentity": identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity],
            }
        },
        "constraints": [],
        "extensions": [],
        "unknownPolicy": "reject",
    });
    if let (Some(node), Some(extra)) = (node.as_object_mut(), extra.as_object()) {
        for (key, value) in extra {
            node.insert(key.clone(), value.clone());
        }
    }
    node
}

pub(crate) fn wire_field(
    identity: &str,
    name: &str,
    type_ref: &str,
    presence: &str,
    lower: u64,
) -> Value {
    json!({
        "identity": identity,
        "name": name,
        "typeRef": type_ref,
        "presence": presence,
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": lower, "upper": 1, "ordered": false, "unique": true},
        "origin": {
            "generated": {
                "generatorIdentity": identity,
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity],
            }
        },
    })
}

/// `attemptUpdate` on `ConfigVersion`: no params (unless `params` overrides),
/// `returns Boolean`, `frame` as given.
pub(crate) fn attempt_update(params: Value, frame: Value) -> Value {
    let identity = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion/attemptUpdate");
    json!({
        "identity": identity,
        "name": "attemptUpdate",
        "params": params,
        "returns": {
            "typeRef": "ix://filament/native/Boolean",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        },
        "pre": [],
        "post": [],
        "origin": {
            "source": {
                "sourceIdentity": format!("ix://{PACKAGE_IDENTITY}/spec"),
                "path": "spec.fspec",
                "startLine": 1,
                "startColumn": 1,
            },
        },
        "frame": frame,
    })
}

pub(crate) fn parameter(name: &str, type_ref: &str) -> Value {
    let identity = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion/attemptUpdate/{name}");
    json!({
        "identity": identity.clone(),
        "name": name,
        "typeRef": type_ref,
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {
            "generated": {
                "generatorIdentity": identity.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity],
            }
        },
    })
}

pub(crate) fn config_version_identity(suffix: &str) -> String {
    format!("ix://{PACKAGE_IDENTITY}/ConfigVersion/{suffix}")
}

/// `VersionNumber`'s node identity, `ix://example/config-version/VersionNumber`.
pub(crate) fn version_number_identity() -> String {
    format!("ix://{PACKAGE_IDENTITY}/VersionNumber")
}

/// The `ValueType` a `VersionNumber`-typed field or parameter assembles to:
/// `Int[0, 1000]`.
pub(crate) fn version_number_bound() -> ValueType {
    ValueType::Int(
        kernel::interval(Integer::from(0_i64), Integer::from(1000_i64))
            .expect("0 <= 1000 is a nonempty interval"),
    )
}

/// `ix://example/config-version/VersionNumber`: the package-declared bound
/// integer scalar (`Int[0, 1000]`) `versionNumber` is really typed as, per
/// TC-458's own fixture text and the shape the
/// `examples/config-version/model.semantic-ir.json` corpus already declares.
/// Returns the `value_type` construct/type pair (for `constructs`/`types`)
/// and the type's own identity (`versionNumber`'s `typeRef`);
/// `read_value_type` (`fsl-semantics/src/model/intake.rs`) is what admits
/// this shape.
pub(crate) fn version_number_value_type() -> (Value, Value, String) {
    let identity = version_number_identity();
    // `agent-ix-semantic-ir`'s own `CONSTRAINT_MEMBERS` requires every
    // constraint's `identity`/`appliesTo`/`diagnosticCode`/`origin` present
    // (this module's own tests all route through the full
    // `validate_with_semantic_ir` schema check, not just this reader's own
    // hand-rolled one), unlike `intake.rs`'s own direct-reader unit tests.
    // `appliesTo` names the native scalar the value type binds
    // (`ix://filament/native/Integer`), which is what `VALUE_TYPE`'s own
    // meaning describes: "naming the value type and its bound native value
    // type". FCD also judges a constraint applied to a value type carrying
    // `scalar` by that scalar's keyword table, so naming `VersionNumber`
    // itself is no longer refused `CONSTRAINT_NOT_APPLICABLE`; this form
    // stays valid.
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"),
            "keyword": keyword,
            "operands": {"value": value},
            "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"),
            "origin": {
                "generated": {
                    "generatorIdentity": identity.clone(),
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [identity.clone()],
                }
            },
        })
    };
    let construct = wire_construct("value_type", meaning::VALUE_TYPE, json!({}));
    let type_node = wire_type(
        &identity,
        "value_type",
        json!({
            "scalar": "integer",
            "constraints": [constraint("min", "0"), constraint("max", "1000")],
        }),
    );
    (construct, type_node, identity)
}

/// The full `ConfigVersion` document: an object type with `versionNumber`
/// (required, the bound `VersionNumber` scalar -- [`version_number_value_type`])
/// and `parent` (optional, self-referencing), `attemptUpdate` as its one
/// operation (`operation` supplies the whole operation node), a
/// `config_history` population, and `extra_types`/`extra_constructs` for a
/// sibling declaration (a relationship or a record value type) some tests
/// need beside it.
pub(crate) fn config_version_document(
    operation: Value,
    extra_constructs: Vec<Value>,
    extra_types: Vec<Value>,
    relationships: Value,
) -> Vec<u8> {
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let (version_number_construct, version_number_type, version_number) =
        version_number_value_type();
    let mut constructs = vec![
        wire_construct("object_type", meaning::OBJECT_TYPE, json!({})),
        wire_construct("population", meaning::POPULATION, json!({})),
        version_number_construct,
    ];
    constructs.extend(extra_constructs);
    let mut types = vec![
        version_number_type,
        wire_type(
            &config_version,
            "object_type",
            json!({
                "supertypes": [],
                "fields": [
                    wire_field(
                        &config_version_identity("versionNumber"),
                        "versionNumber",
                        &version_number,
                        "required",
                        1,
                    ),
                    wire_field(
                        &config_version_identity("parent"),
                        "parent",
                        &config_version,
                        "optional",
                        1,
                    ),
                ],
                "operations": [operation],
                "relationships": relationships,
            }),
        ),
    ];
    types.extend(extra_types);
    let population_identity = format!("ix://{PACKAGE_IDENTITY}/config_history");
    let population = json!({
        "identity": population_identity.clone(),
        "displayName": population_identity.clone(),
        "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
        "members": [config_version],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": population_identity.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [population_identity],
            }
        },
    });
    wire_envelope(json!(constructs), json!(types), json!([population]))
        .to_string()
        .into_bytes()
}

/// A `Supersedes` relationship from `ConfigVersion` to itself, wired for
/// `ConfigVersion`'s own inline `relationships[]`.
pub(crate) fn supersedes_identity() -> String {
    format!("ix://{PACKAGE_IDENTITY}/relationship/ConfigVersion-supersedes-ConfigVersion")
}

pub(crate) fn supersedes_relationship() -> Value {
    let supersedes = supersedes_identity();
    json!({
        "identity": supersedes,
        "sourceEnd": {
            "type": format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"),
            "role": "newer",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        },
        "targetEnd": {
            "type": format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"),
            "multiplicity": {"lower": 0, "upper": 1, "ordered": false, "unique": true},
        },
        "category": "structural",
        "composite": false,
        "direction": "source-to-target",
        "origin": {
            "source": {
                "sourceIdentity": format!("ix://{PACKAGE_IDENTITY}/spec"),
                "path": "spec.fspec",
                "startLine": 1,
                "startColumn": 1,
            },
        },
    })
}

pub(crate) fn frame_key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: config_version_identity(suffix),
    }
}

/// A field's declaration key under an arbitrary owner identity (not just
/// `ConfigVersion`), for a frame resolved against a sibling object type.
pub(crate) fn frame_key_of(owner: &str, name: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE_IDENTITY.to_owned(),
        node: format!("{owner}/{name}"),
    }
}

/// The unit text selecting `document` as model alias `Config`, plus its
/// package input map (`model::intake::unit::package_input`'s own digest
/// keying).
pub(crate) fn config_unit(
    document: &[u8],
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let packages = package_input([document]);
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model Config = {PACKAGE_IDENTITY:?};\n\
         function noop using v(): Boolean pure {{ true }}\n"
    );
    (unit, packages)
}

/// [`config_unit`], with `body` (further declarations, e.g. FR-104's state
/// clauses) appended in place of the plain `noop` function it writes.
pub(crate) fn config_unit_with_body(
    document: &[u8],
    body: &str,
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    config_unit_with_profiles(document, "", body)
}

/// [`config_unit_with_body`], with the `profile` declarations `profiles`
/// written after `profile v`, in the header.
pub(crate) fn config_unit_with_profiles(
    document: &[u8],
    profiles: &str,
    body: &str,
) -> (String, fsl_semantics::model::intake::ModelPackageInput) {
    let packages = package_input([document]);
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         {profiles}\
         model Config = {PACKAGE_IDENTITY:?};\n\
         {body}\n"
    );
    (unit, packages)
}

/// [`admit_and_assemble`], over [`config_unit_with_body`]'s unit, keeping
/// the structured [`fsl_semantics::check::AssemblyRefusal`] rather than
/// formatting it, so a caller can inspect each error's own catalog code.
pub(crate) fn admit_and_assemble_with_body(
    document: &[u8],
    body: &str,
) -> Result<PackageDeclarations, fsl_semantics::check::AssemblyRefusal> {
    admit_and_assemble_with_profiles(document, "", body)
}

/// [`admit_and_assemble_with_body`] over [`config_unit_with_profiles`].
pub(crate) fn admit_and_assemble_with_profiles(
    document: &[u8],
    profiles: &str,
    body: &str,
) -> Result<PackageDeclarations, fsl_semantics::check::AssemblyRefusal> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let (unit, packages) = config_unit_with_profiles(document, profiles, body);
    let built = parse_and_build(&unit);
    let models = kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .unwrap_or_else(|refusal| panic!("I1 refused: {refusal:?}"))
    .with_parsed_operation_clauses(|text| {
        fsl_forms::parse_clause_form(
            &qsl3309_parser_context,
            text,
            fsl_cst::SyntaxLimits::default(),
            &filament_exact::Cancel::new(),
        )
    })
    .unwrap_or_else(|failure| panic!("a kept operation clause does not parse: {failure:?}"));
    let raw = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "tc-459"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit")
    .source()
    .reference()
    .clone();
    kernel::assemble(
        raw,
        crate::TEST_PACKAGE_NAME.to_owned(),
        built,
        models,
        Vec::new(),
    )
}

/// The source units `units`, each a source identity and its text after the
/// `language` line, with their model selections admitted together over the
/// package documents `documents` and assembled as one package.
pub(crate) fn assemble_units(units: &[(&str, &str)], documents: &[&[u8]]) -> PackageDeclarations {
    try_assemble_units(units, documents)
        .unwrap_or_else(|refusal| panic!("the units assemble: {refusal:?}"))
}

/// [`assemble_units`], returning the assembly's refusal.
pub(crate) fn try_assemble_units(
    units: &[(&str, &str)],
    documents: &[&[u8]],
) -> Result<PackageDeclarations, fsl_semantics::check::AssemblyRefusal> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();

    use fsl_semantics::check::AssemblyLimits;

    let units: Vec<_> = units
        .iter()
        .map(|(identity, text)| {
            let source = format!("language \"ix:native\" edition \"1-draft\";\n{text}\n");
            let parsed = fsl_cst::parse(
                &qsl3309_parser_context,
                fsl_foundation::SourceIdentity::new("test", *identity),
                "unit.native",
                source.as_bytes(),
                fsl_cst::SyntaxLimits::default(),
            )
            .expect("S1 reads the source unit");
            assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
            let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the source unit");
            (parsed.source().reference().clone(), unit)
        })
        .collect();
    let packages = package_input(documents.iter().copied());
    let selections: Vec<_> = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect();
    let selected =
        kernel::admit_units(&selections, &packages, ModelNormalizationLimits::default())
            .expect("each unit's model selection admits");
    kernel::assemble_units(
        crate::TEST_PACKAGE_NAME.to_owned(),
        units,
        selected,
        Vec::new(),
        AssemblyLimits::default(),
    )
}

/// A domain-package operation `name(params): <returns>` with `frame`, on
/// `ConfigVersion`, generalizing [`attempt_update`] to an arbitrary name and
/// an optional result (`returns: None` omits the `returns` member, FR-103's
/// "no result" operation).
pub(crate) fn operation(name: &str, params: Value, returns: Option<&str>, frame: Value) -> Value {
    let identity = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion/{name}");
    let mut value = json!({
        "identity": identity,
        "name": name,
        "params": params,
        "pre": [],
        "post": [],
        "origin": {
            "source": {
                "sourceIdentity": format!("ix://{PACKAGE_IDENTITY}/spec"),
                "path": "spec.fspec",
                "startLine": 1,
                "startColumn": 1,
            },
        },
        "frame": frame,
    });
    if let Some(type_ref) = returns {
        value["returns"] = json!({
            "typeRef": type_ref,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        });
    }
    value
}

/// An operation parameter, generalizing [`parameter`] to an arbitrary
/// operation name.
pub(crate) fn operation_parameter(operation: &str, name: &str, type_ref: &str) -> Value {
    let identity = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion/{operation}/{name}");
    json!({
        "identity": identity.clone(),
        "name": name,
        "typeRef": type_ref,
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {
            "generated": {
                "generatorIdentity": identity.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [identity],
            }
        },
    })
}

/// An empty frame: `modifies`/`creates`/`deletes` all empty.
pub(crate) fn empty_frame() -> Value {
    json!({"modifies": [], "creates": [], "deletes": []})
}

/// A second population over `ConfigVersion` named `archive` (TC-461 step
/// 5), beside `config_history`.
pub(crate) fn archive_population() -> Value {
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let population_identity = format!("ix://{PACKAGE_IDENTITY}/archive");
    json!({
        "identity": population_identity.clone(),
        "displayName": population_identity.clone(),
        "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
        "members": [config_version],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": population_identity.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [population_identity],
            }
        },
    })
}

/// [`config_version_document`], with `operations` on `ConfigVersion`
/// instead of exactly one (SR-736 FND-001: two operations of one frame
/// content still key two distinct `operation-contract` records).
pub(crate) fn config_version_document_with_operations(operations: Vec<Value>) -> Vec<u8> {
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let (version_number_construct, version_number_type, version_number) =
        version_number_value_type();
    let constructs = vec![
        wire_construct("object_type", meaning::OBJECT_TYPE, json!({})),
        wire_construct("population", meaning::POPULATION, json!({})),
        version_number_construct,
    ];
    let types = vec![
        version_number_type,
        wire_type(
            &config_version,
            "object_type",
            json!({
                "supertypes": [],
                "fields": [
                    wire_field(
                        &config_version_identity("versionNumber"),
                        "versionNumber",
                        &version_number,
                        "required",
                        1,
                    ),
                    wire_field(
                        &config_version_identity("parent"),
                        "parent",
                        &config_version,
                        "optional",
                        1,
                    ),
                ],
                "operations": operations,
                "relationships": [],
            }),
        ),
    ];
    let population_identity = format!("ix://{PACKAGE_IDENTITY}/config_history");
    let population = json!({
        "identity": population_identity.clone(),
        "displayName": population_identity.clone(),
        "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
        "members": [config_version],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": population_identity.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [population_identity],
            }
        },
    });
    wire_envelope(json!(constructs), json!(types), json!([population]))
        .to_string()
        .into_bytes()
}

/// `ConfigVersion` (with `operation`, TC-458's own shape) and `Sub`, an
/// object type with `supertypes: [ConfigVersion]` and no operations or
/// population membership of its own (SR-723 FND-007, SR-736 FND-002): a
/// state clause `on Config::Sub` covers `config_history` only by
/// conformance, and `on Config::Sub::<name>` resolves the operation
/// `ConfigVersion` declares, keeping `ConfigVersion` as its declaring type.
pub(crate) fn subtype_document(operation: Value) -> Vec<u8> {
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let sub = format!("ix://{PACKAGE_IDENTITY}/Sub");
    let (version_number_construct, version_number_type, version_number) =
        version_number_value_type();
    let constructs = vec![
        wire_construct("object_type", meaning::OBJECT_TYPE, json!({})),
        wire_construct("population", meaning::POPULATION, json!({})),
        version_number_construct,
    ];
    let config_version_type = wire_type(
        &config_version,
        "object_type",
        json!({
            "supertypes": [],
            "fields": [
                wire_field(
                    &config_version_identity("versionNumber"),
                    "versionNumber",
                    &version_number,
                    "required",
                    1,
                ),
                wire_field(
                    &config_version_identity("parent"),
                    "parent",
                    &config_version,
                    "optional",
                    1,
                ),
            ],
            "operations": [operation],
            "relationships": [],
        }),
    );
    let sub_type = wire_type(
        &sub,
        "object_type",
        json!({
            "supertypes": [config_version],
            "fields": [],
            "operations": [],
            "relationships": [],
        }),
    );
    let population_identity = format!("ix://{PACKAGE_IDENTITY}/config_history");
    let population = json!({
        "identity": population_identity.clone(),
        "displayName": population_identity.clone(),
        "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
        "members": [format!("ix://{PACKAGE_IDENTITY}/ConfigVersion")],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": population_identity.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [population_identity],
            }
        },
    });
    wire_envelope(
        json!(constructs),
        json!([version_number_type, config_version_type, sub_type]),
        json!([population]),
    )
    .to_string()
    .into_bytes()
}

/// [`subtype_document`]'s own `ConfigVersion` and `Sub`, but `config_history`
/// declares *both* as its own member types (SR-736 FND-011), not `Sub` by
/// conformance alone: a population with two or more declared member types
/// still has one canonical `DomainKey`.
pub(crate) fn subtype_document_with_two_member_population(operation: Value) -> Vec<u8> {
    let config_version = format!("ix://{PACKAGE_IDENTITY}/ConfigVersion");
    let sub = format!("ix://{PACKAGE_IDENTITY}/Sub");
    let (version_number_construct, version_number_type, version_number) =
        version_number_value_type();
    let constructs = vec![
        wire_construct("object_type", meaning::OBJECT_TYPE, json!({})),
        wire_construct("population", meaning::POPULATION, json!({})),
        version_number_construct,
    ];
    let config_version_type = wire_type(
        &config_version,
        "object_type",
        json!({
            "supertypes": [],
            "fields": [
                wire_field(
                    &config_version_identity("versionNumber"),
                    "versionNumber",
                    &version_number,
                    "required",
                    1,
                ),
                wire_field(
                    &config_version_identity("parent"),
                    "parent",
                    &config_version,
                    "optional",
                    1,
                ),
            ],
            "operations": [operation],
            "relationships": [],
        }),
    );
    let sub_type = wire_type(
        &sub,
        "object_type",
        json!({
            "supertypes": [config_version],
            "fields": [],
            "operations": [],
            "relationships": [],
        }),
    );
    let population_identity = format!("ix://{PACKAGE_IDENTITY}/config_history");
    let population = json!({
        "identity": population_identity.clone(),
        "displayName": population_identity.clone(),
        "kind": {"module": PACKAGE_IDENTITY, "name": "population"},
        "members": [
            format!("ix://{PACKAGE_IDENTITY}/Sub"),
            format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"),
        ],
        "extent": "closed",
        "origin": {
            "generated": {
                "generatorIdentity": population_identity.clone(),
                "generatorVersion": "1.0.0",
                "inputIdentities": [population_identity],
            }
        },
    });
    wire_envelope(
        json!(constructs),
        json!([version_number_type, config_version_type, sub_type]),
        json!([population]),
    )
    .to_string()
    .into_bytes()
}

/// Two unrelated object types `Left` and `Right`, each declaring its own
/// `dup(): Boolean` operation with an empty frame, and `Both`, whose
/// `supertypes: [Left, Right]` inherits both (SR-736 FND-006): neither
/// declaring type is more derived than the other, so `Config::Both::dup`
/// is ambiguous.
pub(crate) fn ambiguous_operation_document() -> Vec<u8> {
    let left = format!("ix://{PACKAGE_IDENTITY}/Left");
    let right = format!("ix://{PACKAGE_IDENTITY}/Right");
    let both = format!("ix://{PACKAGE_IDENTITY}/Both");
    let dup = |owner: &str| {
        json!({
            "identity": format!("{owner}/dup"),
            "name": "dup",
            "params": [],
            "returns": {
                "typeRef": "ix://filament/native/Boolean",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "nullable": false,
            },
            "pre": [],
            "post": [],
            "origin": {
                "source": {
                    "sourceIdentity": format!("ix://{PACKAGE_IDENTITY}/spec"),
                    "path": "spec.fspec",
                    "startLine": 1,
                    "startColumn": 1,
                },
            },
            "frame": {"modifies": [], "creates": [], "deletes": []},
        })
    };
    let constructs = vec![wire_construct(
        "object_type",
        meaning::OBJECT_TYPE,
        json!({}),
    )];
    let left_type = wire_type(
        &left,
        "object_type",
        json!({
            "supertypes": [],
            "fields": [],
            "operations": [dup(&left)],
            "relationships": [],
        }),
    );
    let right_type = wire_type(
        &right,
        "object_type",
        json!({
            "supertypes": [],
            "fields": [],
            "operations": [dup(&right)],
            "relationships": [],
        }),
    );
    let both_type = wire_type(
        &both,
        "object_type",
        json!({
            "supertypes": [left, right],
            "fields": [],
            "operations": [],
            "relationships": [],
        }),
    );
    wire_envelope(
        json!(constructs),
        json!([left_type, right_type, both_type]),
        json!([]),
    )
    .to_string()
    .into_bytes()
}

/// [`config_version_document`], with an extra `populations[]` entry
/// appended (TC-461 step 5).
pub(crate) fn config_version_document_with_population(
    operation: Value,
    extra_population: Value,
) -> Vec<u8> {
    let document = config_version_document(operation, Vec::new(), Vec::new(), json!([]));
    let mut envelope: Value = serde_json::from_slice(&document).expect("valid JSON");
    envelope["populations"]
        .as_array_mut()
        .expect("populations is an array")
        .push(extra_population);
    serde_json::to_vec(&envelope).expect("valid JSON")
}

pub(crate) fn parse_and_build(unit: &str) -> fsl_forms::ParsedUnit {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "tc-458"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit");
    assert_eq!(parsed.diagnostics(), [], "the unit is admissible");
    fsl_forms::build_unit(&parsed).expect("S2 builds the unit")
}

/// Admits `document`'s one model selection through I1
/// (`model::intake::unit::admit_unit`).
#[allow(clippy::result_large_err)] // mirrors `admit_unit`'s own signature exactly
pub(crate) fn admit(
    document: &[u8],
) -> Result<
    fsl_semantics::model::intake::SelectedModels,
    fsl_semantics::model::intake::UnitIntakeRefusal,
> {
    let (unit, packages) = config_unit(document);
    let built = parse_and_build(&unit);
    kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .map_err(|refusal| *refusal)
}

/// Admits and assembles `document` into `PackageDeclarations`, over a unit
/// with no declarations of its own besides the `model Config = ...`
/// selection.
pub(crate) fn admit_and_assemble(document: &[u8]) -> Result<PackageDeclarations, String> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let (unit, packages) = config_unit(document);
    let built = parse_and_build(&unit);
    let models = kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
    )
    .map_err(|refusal| format!("I1 refused: {refusal:?}"))?;
    let raw = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "tc-458"),
        "unit.native",
        unit.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 admits the unit")
    .source()
    .reference()
    .clone();
    kernel::assemble(
        raw,
        crate::TEST_PACKAGE_NAME.to_owned(),
        built,
        models,
        Vec::new(),
    )
    .map_err(|refusal| format!("assembly refused: {refusal:?}"))
}
