// SPDX-License-Identifier: AGPL-3.0-or-later
//! Behavioral tests for the I2 `filament.checked-package/v2` byte reader
//! (ADR-011 §4, FSpec FR-322). Test bytes are built inline, following
//! `tests/library_resolution.rs`'s own approach: no FSpec fixtures are
//! vendored into this repo. Fixtures build a complete, minimal
//! `filament.checked-package/v2` wire (one semantic-graph node, one locked
//! source, an edition and a diagnostics catalog) because IR's v2 reader
//! validates the whole I04 contract unconditionally.

use filament_contract_model::{
    CheckedArtifactRef, CheckedExtensionDefinition, CheckedPackageEvidence,
    CheckedPackageRefusalCause, CheckedPackageRefusalCode, CHECKED_PACKAGE_V2,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{fixture_artifact_identity, read_checked_package_v2, read_v2, Read, V2ReadRefusal};
use crate::V2ReadLimits;
use std::collections::BTreeMap;

use crate::wire_id::WireGraph;
use filament_exact::{NodeKey, Origin, Role};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, Category};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::diagnostic::{Code, LimitExceeded, LimitKind, Locus};
use fsl_foundation::node_wire::node_key_from_json;
use fsl_foundation::Setting;
use fsl_semantics::check::test_support::ImportedNames;
use fsl_semantics::check::CheckCause;
use fsl_semantics_library::library::{ImportView, LibraryName};

mod protocol_corpus;
mod protocol_mutation_manifest;
mod read_limit_successors;

fn node_ref(label: &str) -> Value {
    json!({"package": "pkg", "path": label.split("::").skip(1).collect::<Vec<_>>(), "ordinal": 0})
}

/// An FSpec `DefinitionRef`: exactly `{authority, identity}`.
fn artifact_ref(label: &str) -> Value {
    json!({"authority": "pkg", "identity": label})
}

/// An FSpec `RawSourceRef`: authority and identity.
fn source_ref(label: &str) -> Value {
    json!({
        "authority": "pkg",
        "identity": label,
    })
}

/// The `SourceOwner` of a declared node: the lock's one source, `src`
/// (FSpec FR-322 "Owner member schema").
fn declared_owner() -> Value {
    json!({"kind": "source", "authority": "pkg", "identity": "src"})
}

fn selection(role: &str, label: &str) -> Value {
    json!({"role": role, "definition": artifact_ref(label)})
}

/// A FR-322 `DependencySelection` names its direct dependency.
fn dependency_selection(identity: &str, _label: &str) -> Value {
    json!({"identity": identity})
}

/// Fields shared by a `semantic_graph` node and its identity-projection
/// counterpart: `filament_contract_model::CheckedNodeProjectionV2::from`'s own
/// definition of the projection is exactly a `CheckedSemanticNodeV2` with
/// `occurrences` dropped; IR derives the identity projection from
/// `semantic_graph.nodes` that way and the wire carries none. A
/// self-typed scalar with an empty aggregate body needs no other
/// node's identity and no frame/nominal validation. `export` is `R`'s own
/// `declaration`, paired with a `declaration`-role occurrence
/// (`validate_declaration`'s `DeclarationOccurrenceRule`).
fn node_fields(_label: &str, export: &str) -> Value {
    let reference = json!({"package": "pkg", "path": [export], "ordinal": 0});
    json!({
        "node_id": reference,
        "schema_version": "filament.checked-semantic-graph/v2",
        "node_tag": "scalar_type",
        "semantic_form": "text",
        "semantic_type": reference,
        "dependencies": [],
        "declaration": {"qualified_name": [export]},
        "owner": declared_owner(),
        "body": {"term": "aggregate", "members": []},
    })
}

fn node_fields_in_source(label: &str, export: &str, source: &str) -> Value {
    let mut node = node_fields(label, export);
    node["owner"]["identity"] = json!(source);
    node
}

fn graph_node(label: &str, export: &str) -> Value {
    let mut node = node_fields(label, export);
    node["occurrences"] = json!([{"role": "declaration", "ordinal": 0}]);
    node
}

fn graph_node_in_source(label: &str, export: &str, source: &str) -> Value {
    let mut node = node_fields_in_source(label, export, source);
    node["occurrences"] = json!([{"role": "declaration", "ordinal": 0}]);
    node
}

/// A minimal lock with the dependency selections supplied by the caller.
fn base_lock(dependency_selections: Vec<Value>) -> Value {
    json!({
        "sources": [source_ref("src")],
        "definition_selections": [],
        "dependency_selections": dependency_selections,
        "edition": selection("edition", "edition-def"),
        "profile_selections": [],
        "required_features": [],
    })
}

fn diagnostics() -> Value {
    json!({"catalog": artifact_ref("diag-catalog"), "entries": []})
}

/// The bytes of an envelope authored in resolved form (index segments
/// inside nodes): FR-322 operand slots and rows are written for it.
fn jcs(value: &Value) -> Vec<u8> {
    let mut wire = value.clone();
    crate::wire_id::write_operand_rows(&mut wire);
    serde_json::to_vec(&wire).unwrap()
}

/// A structurally valid `filament.checked-package/v2` envelope with one graph node.
fn valid_envelope(lock: &Value) -> Value {
    json!({
        "capability_report": [],
        "contract_version": CHECKED_PACKAGE_V2,
        "diagnostics": diagnostics(),
        "lock": lock,
        "name": "pkg",
        "semantic_graph": {
            "graph_version": "filament.checked-semantic-graph/v2",
            "nodes": [graph_node("pkg::R", "R")],
        },
        "source_map": [{
            "node_id": graph_node("pkg::R", "R")["node_id"],
            "role": "declaration",
            "ordinal": 0,
            "regions": [{"source": source_ref("src"), "start": 0, "end": 1}],
        }],
    })
}

fn identity(label: &str) -> LibraryName {
    LibraryName::new(label).unwrap()
}

/// The reader's own artifact byte ceiling at `limit`, reached by `actual`
/// offered bytes: no locus (FR-096).
fn input_bytes(limit: usize, actual: usize) -> LimitExceeded {
    LimitExceeded::new(
        Setting::I2InputBytes,
        u64::try_from(limit).unwrap(),
        u128::try_from(actual).unwrap(),
    )
}

fn read(bytes: &[u8]) -> Read {
    read_v2(
        bytes,
        identity("pkg"),
        V2ReadLimits::fixture(),
        &CheckedPackageEvidence::new(),
    )
}

/// TC-253 step 1: valid v2 bytes with the requested package name are admitted.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn accepts_valid_bytes() {
    let lock = base_lock(vec![]);
    let bytes = jcs(&valid_envelope(&lock));
    match read(&bytes) {
        Read::Verified {
            admitted, package, ..
        } => {
            assert_eq!(admitted.name(), "pkg");
            assert_eq!(package.exports().count(), 1);
        }
        other => panic!("expected Verified, got {other:?}"),
    }
}

/// A wire whose graph declares `exports` (fixture label, qualified name),
/// each a self-typed scalar with a declaration occurrence.
fn envelope_declaring(exports: &[(&str, &str)]) -> (Value, Value) {
    let mut sorted = exports.to_vec();
    sorted.sort_by_key(|(_, export)| *export);
    envelope_in_graph_order(&sorted)
}

/// A wire whose graph holds `exports` in the offered order.
fn envelope_in_graph_order(exports: &[(&str, &str)]) -> (Value, Value) {
    let lock = base_lock(vec![]);
    let mut envelope = valid_envelope(&lock);
    envelope["semantic_graph"]["nodes"] = exports
        .iter()
        .map(|(label, export)| graph_node(label, export))
        .collect();
    envelope["source_map"] = exports
        .iter()
        .zip(0_u64..)
        .map(|((label, export), start)| {
            json!({
                "node_id": node_fields(label, export)["node_id"],
                "role": "declaration",
                "ordinal": 0,
                "regions": [{"source": source_ref("src"), "start": start, "end": start + 1}],
            })
        })
        .collect();
    (lock, envelope)
}

/// FR-322 structural identities are independent of graph array order.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn reversed_node_order_is_admitted_with_the_same_export_identities() {
    let mut exports = vec![("pkg::Y", "A"), ("pkg::Z", "B")];
    let admitted = |exports: &[(&str, &str)]| {
        let (_, envelope) = envelope_in_graph_order(exports);
        match read(&jcs(&envelope)) {
            Read::Verified { package, .. } => package,
            other => panic!("expected Verified, got {other:?}"),
        }
    };
    let ascending = admitted(&exports);
    exports.reverse();
    let descending = admitted(&exports);
    assert_eq!(ascending, descending);
    assert_eq!(ascending.exports().count(), 2);
}

/// The import view of the verified wire declaring `exports` and the
/// independently decoded node identities from its graph.
fn import_view_of(exports: &[(&str, &str)]) -> (ImportView, BTreeMap<String, NodeKey>) {
    let (_, envelope) = envelope_declaring(exports);
    let verified = match read(&jcs(&envelope)) {
        Read::Verified { package, .. } => package,
        other => panic!("expected Verified, got {other:?}"),
    };
    let expected = envelope["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|node| {
            let name = node["declaration"]["qualified_name"][0]
                .as_str()
                .unwrap()
                .to_owned();
            let key = node_key_from_json(&node["node_id"]).expect("structural node identity");
            (name, key)
        })
        .collect();
    (verified, expected)
}

/// FR-087-AC-4, TC-254: the view carries each exported declaration at its
/// own structural node identity, independently of its name index.
#[trace("TC-254", "FR-087-AC-4")]
#[test]
fn import_view_keys_each_export_by_its_structural_node_id() {
    let (view, expected) = import_view_of(&[("pkg::Y", "A"), ("pkg::Z", "B")]);
    let exports: Vec<_> = view.exports().collect();
    let mut expected_exports = vec![("A", &expected["A"]), ("B", &expected["B"])];
    expected_exports.sort_by_key(|(_, key)| *key);
    assert_eq!(exports, expected_exports);
    assert_ne!(expected["A"], expected["B"]);
}

/// FR-087-AC-4, TC-254: the importing checker indexes the view's names.
#[trace("TC-254", "FR-087-AC-4")]
#[test]
fn the_checker_resolves_an_imported_name_over_the_view_entries() {
    let (view, expected) = import_view_of(&[("pkg::Y", "A"), ("pkg::Z", "B")]);
    let names = ImportedNames::of(&view);
    assert!(matches!(names.resolve("A"), Ok(key) if key == expected["A"]));
    assert!(matches!(names.resolve("B"), Ok(key) if key == expected["B"]));
    let missing = names.resolve("C").unwrap_err();
    assert!(matches!(&missing, CheckCause::MissingName(name) if name == "C"));
    assert_eq!(missing.code(), Code::MissingDeclaration);
    assert_eq!(missing.cause(), Some("missing-name"));
}

/// A valid wire selected under another name refuses with both names typed.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn refuses_when_selected_name_disagrees_with_wire() {
    let bytes = jcs(&valid_envelope(&base_lock(vec![])));
    let outcome = read_v2(
        &bytes,
        identity("other"),
        V2ReadLimits::fixture(),
        &CheckedPackageEvidence::new(),
    );
    assert_eq!(
        outcome,
        Read::Refused(V2ReadRefusal::IdentityMismatch {
            expected: identity("other"),
            actual: "pkg".into(),
            locus: Box::new(Locus::Artifact {
                identity: fixture_artifact_identity(),
                pointer: "/name".parse().expect("static pointer"),
            }),
        })
    );
}

/// TC-253 step 8 on the wire path: an unsupported contract version
/// refuses with the named version cause and yields no admitted package.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn refuses_unsupported_version() {
    let lock = base_lock(vec![]);
    let mut envelope = valid_envelope(&lock);
    envelope["contract_version"] = json!("filament.checked-package/v1");
    let outcome = read(&jcs(&envelope));
    assert!(
        matches!(
            &outcome,
            Read::Refused(V2ReadRefusal::UnsupportedVersion { wire, .. })
                if &*wire.actual == "filament.checked-package/v1"
        ),
        "expected Refused(UnsupportedVersion), got {outcome:?}"
    );
}

/// The refusal's stable `Code`.
fn envelope_code(outcome: &Read) -> Option<Code> {
    match outcome {
        Read::Refused(
            refusal @ (V2ReadRefusal::Envelope { .. } | V2ReadRefusal::UnsupportedVersion { .. }),
        ) => Some(refusal.code()),
        _ => None,
    }
}

#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn refuses_unknown_contract_version() {
    let lock = base_lock(vec![]);
    let mut envelope = valid_envelope(&lock);
    envelope["contract_version"] = json!("filament.checked-package/v1");
    let bytes = jcs(&envelope);
    let outcome = read(&bytes);
    assert!(
        matches!(
            &outcome,
            Read::Refused(V2ReadRefusal::UnsupportedVersion { .. })
        ),
        "expected Refused(UnsupportedVersion), got {outcome:?}"
    );
    assert_eq!(envelope_code(&outcome), Some(Code::UnknownWire));
}

#[test]
fn refuses_missing_member_as_malformed_wire() {
    let lock = base_lock(vec![]);
    let mut envelope = valid_envelope(&lock).as_object().unwrap().clone();
    envelope.remove("diagnostics");
    let bytes = jcs(&Value::Object(envelope));
    let outcome = read(&bytes);
    assert!(
        matches!(
            &outcome,
            Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                if refusal.code == CheckedPackageRefusalCode::MalformedWire
        ),
        "expected Refused(Envelope(MalformedWire)), got {outcome:?}"
    );
}

#[test]
fn refuses_non_object_wire_as_malformed_wire() {
    let bytes = jcs(&json!(["not", "an", "object"]));
    let outcome = read(&bytes);
    assert!(
        matches!(
            &outcome,
            Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                if refusal.code == CheckedPackageRefusalCode::MalformedWire
        ),
        "expected Refused(Envelope(MalformedWire)), got {outcome:?}"
    );
}

/// Inject a duplicate/extra top-level member by textual mutation: the
/// `json!` macro's own `Map` cannot represent a duplicate key, so the
/// mutation happens on the serialized bytes, exactly as a hostile wire would
/// present it.
fn inject_top_level_member(bytes: &[u8], member: &str) -> Vec<u8> {
    let text = std::str::from_utf8(bytes).unwrap();
    let insert_at = text.find('{').expect("object") + 1;
    let mut mutated = String::with_capacity(text.len() + member.len());
    mutated.push_str(&text[..insert_at]);
    mutated.push_str(member);
    mutated.push_str(&text[insert_at..]);
    mutated.into_bytes()
}

#[test]
fn refuses_duplicate_top_level_member() {
    let lock = base_lock(vec![]);
    let bytes = jcs(&valid_envelope(&lock));
    let mutated = inject_top_level_member(
        &bytes,
        &format!("\"contract_version\":\"{CHECKED_PACKAGE_V2}\","),
    );
    // IR's own duplicate-member path is `serde_json`'s error text (the
    // member name plus its line/column), not a bare member name, so only
    // the code is asserted -- not IR's `path` text (N3).
    let outcome = read(&mutated);
    assert!(
        matches!(
            &outcome,
            Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                if refusal.code == CheckedPackageRefusalCode::DuplicateMember
        ),
        "expected Refused(Envelope(DuplicateMember)), got {outcome:?}"
    );
}

/// A wire whose bytes are not the RFC 8785 bytes of the document they hold
/// (one space after the opening brace) is refused by IR `noncanonical_wire`,
/// which maps to the native `Code::NoncanonicalWire`, not
/// `Code::InvalidPackage`.
#[trace("TC-429", "FR-096-AC-18")]
#[test]
fn maps_noncanonical_bytes_to_the_native_noncanonical_wire_code() {
    let lock = base_lock(vec![]);
    let bytes = inject_top_level_member(&jcs(&valid_envelope(&lock)), " ");
    let outcome = read(&bytes);
    assert!(
        matches!(
            &outcome,
            Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                if refusal.code == CheckedPackageRefusalCode::NoncanonicalWire
        ),
        "expected Refused(Envelope(NoncanonicalWire)), got {outcome:?}"
    );
    assert_eq!(envelope_code(&outcome), Some(Code::NoncanonicalWire));
}

#[test]
fn refuses_unrecognized_top_level_member() {
    let lock = base_lock(vec![]);
    let mut envelope = valid_envelope(&lock);
    envelope["extra_member"] = json!(null);
    let bytes = jcs(&envelope);
    let outcome = read(&bytes);
    assert!(
        matches!(
            &outcome,
            Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                if refusal.code == CheckedPackageRefusalCode::UnknownMember
        ),
        "expected Refused(Envelope(UnknownMember)), got {outcome:?}"
    );
}

/// Definition and source references admit only their declared members.
#[trace("TC-416", "FR-093-AC-17")]
#[test]
fn an_old_reference_shape_refuses_unknown_member() {
    let envelope = valid_envelope(&base_lock(vec![]));
    assert!(matches!(read(&jcs(&envelope)), Read::Verified { .. }));
    for (site, member) in [
        ("/lock/edition/definition", "digest"),
        ("/diagnostics/catalog", "revision"),
        ("/source_map/0/regions/0/source", "revision"),
    ] {
        let mut mutated = envelope.clone();
        mutated.pointer_mut(site).expect("reference site")[member] = json!("retired");
        let outcome = read(&jcs(&mutated));
        assert!(
            matches!(outcome, Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                if refusal.code == CheckedPackageRefusalCode::UnknownMember),
            "{site}/{member} must refuse as an unknown member"
        );
    }
}

/// Equal structural node identities are duplicate nodes even if their source
/// owners or bodies differ (FSpec FR-322 structural identity rule).
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn duplicate_declared_node_id_refuses_at_the_second_node() {
    let (_, mut envelope) = envelope_declaring(&[("pkg::R", "R")]);
    let mut duplicate = graph_node_in_source("pkg::R", "R", "src2");
    duplicate["owner"]["identity"] = json!("src2");
    envelope["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .push(duplicate);
    envelope["lock"]["sources"]
        .as_array_mut()
        .unwrap()
        .push(source_ref("src2"));
    let outcome = read(&jcs(&envelope));
    assert!(
        matches!(outcome, Read::Refused(V2ReadRefusal::Envelope { refusal, locus })
            if refusal.code == CheckedPackageRefusalCode::InvalidSemanticGraph
                && matches!(locus.as_deref(), Some(Locus::Artifact { pointer, .. })
                    if pointer.as_str() == "/semantic_graph/nodes/1/node_id")),
        "duplicate structural identity must refuse at the second node"
    );
}

/// FR-322 `dependency_selections`: a lock
/// carrying two well-shaped `DependencySelection` entries is read as far as
/// binding them. With no dependency package supplied for them, IR's reader
/// refuses `missing_import` at the first entry (FSpec FR-322-AC-36, IR-289);
/// a package with a supplied closure is admitted in `emit::tests`. An entry
/// in the retired `Selection` shape is a wire-shape refusal located under
/// `/lock/dependency_selections/0`.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn dependency_selections_reach_binding_and_refuse_unsupplied() {
    let dependencies = vec![
        dependency_selection("geometry", "geometry-pkg"),
        dependency_selection("units", "units-pkg"),
    ];
    let lock = base_lock(dependencies);
    let bytes = jcs(&valid_envelope(&lock));
    match read(&bytes) {
        Read::Refused(refusal @ V2ReadRefusal::Envelope { .. }) => {
            let V2ReadRefusal::Envelope { refusal: ir, .. } = &refusal else {
                unreachable!("matched above");
            };
            assert_eq!(ir.code, CheckedPackageRefusalCode::MissingImport);
            let Some(Locus::Artifact { pointer, .. }) = refusal.locus() else {
                panic!("an unsupplied entry is located, got {refusal:?}");
            };
            assert_eq!(pointer.as_str(), "/lock/dependency_selections/0");
        }
        other => panic!("expected missing_import, got {other:?}"),
    }

    let lock = base_lock(vec![selection("profile", "dep-def")]);
    let bytes = jcs(&valid_envelope(&lock));
    match read(&bytes) {
        Read::Refused(refusal @ V2ReadRefusal::Envelope { .. }) => {
            let V2ReadRefusal::Envelope { refusal: ir, .. } = &refusal else {
                unreachable!("matched above");
            };
            assert_eq!(ir.code, CheckedPackageRefusalCode::MalformedWire);
            let Some(Locus::Artifact { pointer, .. }) = refusal.locus() else {
                panic!("a shape refusal is located, got {refusal:?}");
            };
            assert!(
                pointer
                    .as_str()
                    .starts_with("/lock/dependency_selections/0"),
                "{pointer:?}"
            );
        }
        other => panic!("expected a wire-shape refusal, got {other:?}"),
    }
}

#[test]
fn incomplete_when_bytes_exceed_the_ceiling() {
    let lock = base_lock(vec![]);
    let bytes = jcs(&valid_envelope(&lock));
    let limits = V2ReadLimits {
        artifact_bytes: bytes.len() - 1,
        ..V2ReadLimits::fixture()
    };
    let outcome = read_v2(
        &bytes,
        identity("pkg"),
        limits,
        &CheckedPackageEvidence::new(),
    );
    assert_eq!(
        outcome,
        Read::Limit(input_bytes(bytes.len() - 1, bytes.len()))
    );
}

/// A valid wire of at least `min_bytes`, made large by one export whose
/// qualified name is long (it appears in the semantic graph).
fn wire_of_at_least(min_bytes: usize) -> Vec<u8> {
    let export = format!("R{}", "r".repeat(min_bytes));
    let (_, envelope) = envelope_declaring(&[("pkg::R", &export)]);
    let bytes = jcs(&envelope);
    assert!(bytes.len() >= min_bytes);
    bytes
}

/// A caller-raised `artifact_bytes` is enforced as given by this
/// reader *and* by IR, which receives it as its own `bytes` ceiling. A valid
/// wire past the 16 MiB default is refused at the byte-length gate by
/// default, and verified under a ceiling raised to its length -- not
/// stopped by IR at a fixed byte ceiling of its own.
#[trace("TC-253", "FR-087-AC-3")]
#[test]
fn a_caller_raised_artifact_bytes_ceiling_admits_a_valid_wire_past_the_default() {
    let default_bytes = V2ReadLimits::fixture().artifact_bytes;
    let bytes = wire_of_at_least(default_bytes + 1);
    let read_under = |limits: V2ReadLimits| {
        read_v2(
            &bytes,
            identity("pkg"),
            limits,
            &CheckedPackageEvidence::new(),
        )
    };

    assert_eq!(
        read_under(V2ReadLimits::fixture()),
        Read::Limit(input_bytes(default_bytes, bytes.len())),
        "the default ceiling must refuse an oversized read at the byte-length gate"
    );

    let raised = V2ReadLimits {
        artifact_bytes: bytes.len(),
        ..V2ReadLimits::fixture()
    };
    match read_under(raised) {
        Read::Verified {
            effective_limits, ..
        } => assert_eq!(effective_limits, raised),
        other => panic!("expected Verified under the raised ceiling, got {other:?}"),
    }
}

/// IR's own ceilings are the caller's too. A wire with more
/// semantic-graph nodes than IR's 10,000-node default is `Incomplete` at
/// IR's `nodes` meter under the default `nodes`, naming that bound, and
/// verified once the caller raises `nodes`.
#[trace("TC-253", "FR-087-AC-3")]
#[trace("TC-739", "FR-264-AC-4")]
#[test]
fn a_caller_raised_ir_node_ceiling_admits_past_the_ir_default() {
    let default_nodes = V2ReadLimits::fixture().nodes;
    let count = usize::try_from(default_nodes).unwrap() + 1;
    let labels: Vec<(String, String)> = (0..count)
        .map(|index| (format!("pkg::N{index}"), format!("N{index}")))
        .collect();
    let exports: Vec<(&str, &str)> = labels
        .iter()
        .map(|(label, export)| (label.as_str(), export.as_str()))
        .collect();
    let (_, envelope) = envelope_declaring(&exports);
    let bytes = jcs(&envelope);
    let read_under = |limits: V2ReadLimits| {
        read_v2(
            &bytes,
            identity("pkg"),
            limits,
            &CheckedPackageEvidence::new(),
        )
    };

    // So many nodes exceed the 16 MiB byte default too; admit the bytes so
    // only IR's node ceiling is in play.
    let base = V2ReadLimits {
        artifact_bytes: bytes.len(),
        ..V2ReadLimits::fixture()
    };
    match read_under(base) {
        Read::Limit(exceeded) => {
            assert_eq!(exceeded.kind(), LimitKind::NodeCount);
            assert_eq!(exceeded.configured_bound(), default_nodes);
            assert_eq!(exceeded.actual(), u128::from(default_nodes) + 1);
            assert!(matches!(exceeded.locus(), Some(Locus::Artifact { .. })));
        }
        other => panic!("expected Incomplete(Limit(Nodes)) at IR's default, got {other:?}"),
    }

    let raised = V2ReadLimits {
        nodes: default_nodes + 1,
        ..base
    };
    match read_under(raised) {
        Read::Verified {
            effective_limits, ..
        } => assert_eq!(effective_limits, raised),
        other => panic!("expected Verified under the raised node ceiling, got {other:?}"),
    }
}

/// FR-264-AC-1's read-back half: a flat package of 100,000 nodes, read with
/// the limits raised to fit it, is a `V2Read` that clones, compares equal to
/// its clone, formats for debug and drops on a 512 KiB stack, since its
/// decoded nodes have a fixed depth.
#[trace("TC-738", "FR-264-AC-1")]
#[test]
fn a_100000_node_v2_read_clones_compares_formats_and_drops_on_a_small_stack() {
    let _heavy = crate::heavy_test::heavy_test();
    const NODES: usize = 100_000;
    let labels: Vec<(String, String)> = (0..NODES)
        .map(|index| (format!("pkg::N{index}"), format!("N{index}")))
        .collect();
    let exports: Vec<(&str, &str)> = labels
        .iter()
        .map(|(label, export)| (label.as_str(), export.as_str()))
        .collect();
    let (_, envelope) = envelope_declaring(&exports);
    let bytes = jcs(&envelope);
    let limits = V2ReadLimits {
        artifact_bytes: bytes.len(),
        nodes: 2 * NODES as u64,
        edges: 2 * NODES as u64,
        occurrences: 4 * NODES as u64,
        work: 1 << 40,
        ..V2ReadLimits::fixture()
    };
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let read = read_checked_package_v2(
                &bytes,
                identity("pkg"),
                limits,
                &CheckedPackageEvidence::new(),
            )
            .unwrap_or_else(|failure| panic!("expected a verified read, got {failure:?}"))
            .into_value();
            let clone = read.clone();
            assert!(read == clone, "the read equals its clone");
            assert!(!format!("{read:?}").is_empty());
            drop(clone);
            drop(read);
        })
        .expect("the thread spawns")
        .join()
        .expect("clone, compare, format and drop complete on a 512 KiB stack");
}

/// Reaching a *caller-raised* ceiling (not just the default)
/// still refuses, naming the limit kind ([`LimitKind::InputBytes`]) and
/// the caller's own configured bound.
#[test]
fn reaching_a_caller_raised_artifact_bytes_ceiling_refuses_naming_the_kind_and_bound() {
    let raised = V2ReadLimits {
        artifact_bytes: V2ReadLimits::fixture().artifact_bytes + 1_000,
        ..V2ReadLimits::fixture()
    };
    let oversized = vec![b'x'; raised.artifact_bytes + 1];
    let outcome = read_v2(
        &oversized,
        identity("pkg"),
        raised,
        &CheckedPackageEvidence::new(),
    );
    assert_eq!(
        outcome,
        Read::Limit(input_bytes(raised.artifact_bytes, oversized.len())),
        "must name the raised ceiling actually in force, not the original default"
    );
}

#[test]
fn exact_selected_limits_admit_the_boundary() {
    let lock = base_lock(vec![]);
    let bytes = jcs(&valid_envelope(&lock));
    let limits = V2ReadLimits {
        artifact_bytes: bytes.len(),
        ..V2ReadLimits::fixture()
    };
    let outcome = read_v2(
        &bytes,
        identity("pkg"),
        limits,
        &CheckedPackageEvidence::new(),
    );
    assert!(matches!(outcome, Read::Verified { .. }));
}

/// A wire nested 100,000 deep, read on a
/// 512 KiB stack, is refused as a malformed wire. The outcome is no limit
/// and names no depth.
#[trace("TC-739", "FR-264-AC-5")]
#[test]
fn a_wire_nested_100000_deep_reads_without_a_depth_outcome_on_a_small_stack() {
    const WRAPS: usize = 100_000;
    let bytes = format!("{}1{}", "[".repeat(WRAPS), "]".repeat(WRAPS)).into_bytes();
    let outcome = std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let outcome = read_v2(
                &bytes,
                identity("pkg"),
                V2ReadLimits {
                    artifact_bytes: bytes.len(),
                    ..V2ReadLimits::fixture()
                },
                &CheckedPackageEvidence::new(),
            );
            matches!(
                &outcome,
                Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                    if refusal.code == CheckedPackageRefusalCode::MalformedWire
            )
        })
        .expect("the thread spawns")
        .join()
        .expect("the read completes on a 512 KiB stack");
    assert!(outcome, "expected Refused(Envelope(MalformedWire))");
}

/// The occurrence key of `label`'s `declaration` occurrence.
fn declaration_key(label: &str) -> OccurrenceKey {
    OccurrenceKey::new(
        node_key_from_json(&node_ref(label)).expect("fixture declaration identity"),
        Origin::new(Role::new("declaration"), 0),
    )
}

/// ADR-013 O-12, C-14: the verified read carries the wire's `source_map` as
/// the package source map. Each occurrence key maps to exactly its wire
/// regions, in wire order, under the wire's `RawSourceRef`; each node's
/// occurrences are exactly its own entries.
#[trace("TC-421", "FR-095-AC-3")]
#[test]
fn a_verified_read_carries_the_wire_source_map() {
    let (_, mut envelope) = envelope_declaring(&[("pkg::A", "A"), ("pkg::B", "B")]);
    let second = envelope["source_map"][1]["regions"][0].clone();
    envelope["source_map"][1]["regions"] = json!([
        {"source": source_ref("src"), "start": 7, "end": 9},
        second,
    ]);
    let source_map = match read(&jcs(&envelope)) {
        Read::Verified { source_map, .. } => source_map,
        other => panic!("expected Verified, got {other:?}"),
    };
    let entries = envelope["source_map"].as_array().unwrap();
    assert_eq!(entries.len(), 2);
    for entry in entries {
        let node = node_key_from_json(&entry["node_id"]).expect("wire node identity");
        let key = OccurrenceKey::new(node.clone(), Origin::new(Role::new("declaration"), 0));
        let regions = source_map
            .regions(&key)
            .unwrap_or_else(|| panic!("no regions for {key}"));
        let spans: Vec<(u64, u64)> = regions.iter().map(|r| (r.start(), r.end())).collect();
        let expected: Vec<(u64, u64)> = entry["regions"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| (r["start"].as_u64().unwrap(), r["end"].as_u64().unwrap()))
            .collect();
        assert_eq!(spans, expected);
        for region in regions {
            let source = region.source();
            assert_eq!((source.authority(), source.identity()), ("pkg", "src"));
        }
        assert_eq!(
            source_map
                .occurrences(&node)
                .map(|(key, _)| key.clone())
                .collect::<Vec<_>>(),
            [key]
        );
    }
    assert_eq!(source_map.regions(&declaration_key("pkg::C")), None);
}

/// ADR-013 O-07: a source-map entry naming a node the graph does not hold
/// refuses at the read, as `invalid_source_map`.
#[trace("TC-421", "FR-095-AC-4")]
#[test]
fn a_source_map_entry_naming_an_unknown_node_refuses() {
    let (_, mut envelope) = envelope_declaring(&[("pkg::A", "A")]);
    envelope["source_map"][0]["node_id"] = node_ref("pkg::unknown");
    match read(&jcs(&envelope)) {
        Read::Refused(refusal) => {
            assert!(
                matches!(
                    &refusal,
                    V2ReadRefusal::Envelope { refusal: ir, .. }
                        if ir.code == CheckedPackageRefusalCode::InvalidSourceMap
                ),
                "{refusal:?}"
            );
            assert_eq!(refusal.code(), Code::InvalidSourceMap);
        }
        other => panic!("expected Refused, got {other:?}"),
    }
}

/// A source-map entry that IR admitted but this crate's provenance types
/// refuse -- here a reversed region and an empty structural node path, which IR's
/// reader never admits -- is `invalid_source_map`, carrying the typed
/// defect, never a panic or a silently dropped entry.
#[trace("TC-421", "FR-095-AC-3")]
#[test]
fn a_source_map_the_provenance_types_refuse_is_invalid_source_map() {
    let entry = |node_id: Value, start: u64, end: u64| {
        serde_json::from_value::<filament_contract_model::CheckedSourceMapEntry>(json!({
            "node_id": node_id,
            "role": "expression",
            "ordinal": 0,
            "regions": [{"source": source_ref("src"), "start": start, "end": end}],
        }))
        .unwrap()
    };
    let reversed = super::package_source_map(
        &crate::wire_id::WireGraph::default(),
        &[entry(node_ref("pkg::A"), 9, 3)],
    )
    .unwrap_err();
    assert_eq!(
        reversed,
        super::SourceMapDefect::Provenance(
            fsl_foundation::source::provenance::InvalidProvenance::ReversedRegion {
                start: 9,
                end: 3
            }
        )
    );
    let node = super::package_source_map(
        &crate::wire_id::WireGraph::default(),
        &[entry(
            json!({"package": "pkg", "path": [], "ordinal": 0}),
            0,
            1,
        )],
    )
    .unwrap_err();
    assert_eq!(node, super::SourceMapDefect::NodeId);
    for defect in [reversed, node] {
        assert_eq!(V2ReadRefusal::from(defect).code(), Code::InvalidSourceMap);
    }
}

/// ADR-013 O-07: every IR occurrence role maps to its FR-322 spelling, the
/// same string IR itself serializes the role as. The list names all six
/// FR-322 roles, so a swapped pair fails.
#[trace("TC-421", "FR-095-AC-3")]
#[test]
fn every_occurrence_role_is_spelled_as_ir_serializes_it() {
    use filament_contract_model::CheckedOccurrenceRole as R;
    for (role, spelling) in [
        (R::Declaration, "declaration"),
        (R::Type, "type"),
        (R::Expression, "expression"),
        (R::Anchor, "anchor"),
        (R::Claim, "claim"),
        (R::Generated, "generated"),
    ] {
        assert_eq!(role.as_wire(), spelling);
        assert_eq!(R::from_wire(spelling), Some(role.clone()));
        assert_eq!(serde_json::to_value(&role).unwrap(), json!(spelling));
    }
    assert_eq!(R::from_wire("reference"), None);
}

/// The published FSpec checked-package-v2 fixture directory under
/// `the FSpec checkout`, and its `positive-*.json` fixtures in name order.
fn fspec_v2_fixtures() -> (
    tempfile::TempDir,
    std::path::PathBuf,
    Vec<std::path::PathBuf>,
) {
    let fspec = fspec_directory();
    let directory = fspec.path().join("proposals/checked-package-v2/fixtures");
    let mut paths: Vec<_> = std::fs::read_dir(&directory)
        .unwrap_or_else(|error| panic!("reading {}: {error}", directory.display()))
        .map(|entry| entry.unwrap().path())
        .filter(|path| {
            path.file_name()
                .and_then(|name| name.to_str())
                .is_some_and(|name| name.starts_with("positive-") && name.ends_with(".json"))
        })
        .collect();
    paths.sort();
    assert!(
        !paths.is_empty(),
        "{} holds no positive fixture",
        directory.display()
    );
    (fspec, directory, paths)
}

/// Published fixtures read with their selected domain documents, as
/// paths relative to FSpec's `proposals/checked-package-v2`.
const ALL_FAMILIES: &str = "fixtures/positive-all-families.json";
const TIMED_MODEL_NODES: &str = "fixtures/positive-timed-model-nodes.json";
const TICK_TIMED_MODEL_NODES: &str = "fixtures/positive-tick-timed-model-nodes.json";

/// The path of the published fixture at `path` relative to FSpec's
/// `proposals/checked-package-v2`, as `selected-documents.json` keys it.
fn published_fixture(path: &std::path::Path) -> String {
    let file = path
        .file_name()
        .and_then(|name| name.to_str())
        .expect("a fixture file name");
    format!("fixtures/{file}")
}

fn read_fixture(path: &std::path::Path) -> Value {
    let bytes =
        std::fs::read(path).unwrap_or_else(|error| panic!("reading {}: {error}", path.display()));
    serde_json::from_slice(&bytes)
        .unwrap_or_else(|error| panic!("parsing {}: {error}", path.display()))
}

/// An inspection or authoring copy of a valid document. Raw owner-vector
/// mutations must continue through `read_fixture_wire` without this conversion.
fn resolved_fixture(value: &Value) -> Value {
    let mut resolved = value.clone();
    crate::wire_id::resolve_operand_slots(&mut resolved)
        .expect("valid fixture operand rows resolve in their holders");
    resolved
}

/// Supplies, as extension definition evidence, every definition FSpec
/// publishes in `extension-definitions.json` under `the FSpec checkout` for a
/// `definition_selections` entry of `envelope`, except those in `withheld`
/// (FSpec FR-469 "Published definitions"). A selection with no published
/// definition (an `agent-ix` value or rule selection) is not held; an
/// absent file holds nothing, so the reader refuses
/// `unknown_required_capability` at the extension node.
fn supply_fspec_extension_definitions(
    evidence: &mut CheckedPackageEvidence,
    envelope: &Value,
    withheld: &[CheckedArtifactRef],
) {
    #[derive(serde::Deserialize)]
    struct Published {
        reference: CheckedArtifactRef,
        definition: CheckedExtensionDefinition,
    }
    #[derive(serde::Deserialize)]
    struct File {
        definitions: Vec<Published>,
    }
    let fspec = fspec_directory();
    let path = fspec
        .path()
        .join("proposals/checked-package-v2/extension-definitions.json");
    let bytes = match std::fs::read(&path) {
        Ok(bytes) => bytes,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return,
        Err(error) => panic!("reading {}: {error}", path.display()),
    };
    let file: File = serde_json::from_slice(&bytes)
        .unwrap_or_else(|error| panic!("parsing {}: {error}", path.display()));
    let Some(selections) = envelope["lock"]["definition_selections"].as_array() else {
        return;
    };
    for published in file.definitions {
        let selected = selections.iter().any(|row| {
            row["authority"].as_str() == Some(&*published.reference.authority)
                && row["identity"].as_str() == Some(&*published.reference.identity)
        });
        if selected && !withheld.contains(&published.reference) {
            evidence
                .insert_extension_definition(published.reference, published.definition)
                .expect("a fresh extension definition key");
        }
    }
}

/// Supplies, as dependency package evidence, the admitted package of every
/// `dependency_selections` entry of `envelope` (FSpec FR-322-AC-37: a
/// `dependency_reference` callee is admitted when the dependency's admitted
/// package is supplied under its identity). The package is the published
/// `positive-*.json` fixture whose name the selection names, itself read
/// against its own [`fixture_evidence`].
fn supply_fspec_dependency_packages(evidence: &mut CheckedPackageEvidence, envelope: &Value) {
    let (_fspec, _, fixtures) = fspec_v2_fixtures();
    let Some(selections) = envelope["lock"]["dependency_selections"].as_array() else {
        return;
    };
    for selection in selections {
        // A malformed entry (the selection vectors' shape defects) supplies
        // nothing; the reader refuses it by its shape.
        let Some(identity_text) = selection["identity"].as_str() else {
            continue;
        };
        // A selection naming no published fixture supplies nothing, so the
        // reader's missing-import refusal remains observable.
        let Some((path, library)) = fixtures
            .iter()
            .map(|path| (path, read_fixture(path)))
            .find(|(_, candidate)| candidate["name"].as_str() == Some(identity_text))
        else {
            continue;
        };
        // The dependency is read against its own whole evidence, the
        // domain packages of its selected models included.
        let library_fixture = published_fixture(path);
        let inner = fixture_evidence(Some(&library_fixture), &library, &library, &[]);
        let admitted = read_checked_package_v2(
            &fixture_wire_bytes(&library),
            identity(identity_text),
            V2ReadLimits::fixture(),
            &inner,
        )
        .unwrap_or_else(|failure| panic!("dependency {identity_text} is admitted: {failure:?}"))
        .into_value()
        .admitted;
        evidence
            .insert_dependency_package(identity_text, admitted)
            .expect("a fresh evidence key");
    }
}

/// The canonical bytes IR's reader receives for `envelope`.
fn fixture_wire_bytes(envelope: &Value) -> Vec<u8> {
    jcs(envelope)
}

/// FSL's whole I2 read of `envelope`, the published fixture `fixture` (a
/// path relative to FSpec's `proposals/checked-package-v2`) or a mutation
/// of it, under its declared name. Evidence treats the fixture's required
/// features as supported. The published fixture is pretty-printed; the
/// wire is its canonical form.
fn read_fixture_wire(fixture: &str, envelope: &Value) -> (String, Read) {
    read_fixture_wire_withholding(fixture, envelope, &[])
}

/// FSL's whole I2 read with the selected domain document supplied by a
/// published timed-clause vector's `document_patch`.
fn read_fixture_wire_with_document_patch(
    fixture: &str,
    envelope: &Value,
    document: &[u8],
) -> (String, Read) {
    let evidence =
        fixture_evidence_with_document(Some(fixture), envelope, envelope, &[], Some(document));
    let name = envelope["name"].as_str().expect("fixture name").to_owned();
    let outcome = read_v2(
        &fixture_wire_bytes(envelope),
        identity(&name),
        V2ReadLimits::fixture(),
        &evidence,
    );
    (name, outcome)
}

/// [`read_fixture_wire`] with the extension definitions named by
/// `withheld` left out of the held evidence (FSpec FR-469 "Published
/// definitions": the withheld-definition control).
fn read_fixture_wire_withholding(
    fixture: &str,
    envelope: &Value,
    withheld: &[CheckedArtifactRef],
) -> (String, Read) {
    read_fixture_wire_holding(Some(fixture), envelope, envelope, withheld)
}

/// [`read_fixture_wire_withholding`] holding the published definitions
/// that `selecting`'s lock selects, rather than `envelope`'s own. A locally
/// built envelope derives from no published `fixture` and selects no domain
/// document.
fn read_fixture_wire_holding(
    fixture: Option<&str>,
    envelope: &Value,
    selecting: &Value,
    withheld: &[CheckedArtifactRef],
) -> (String, Read) {
    let evidence = fixture_evidence(fixture, envelope, selecting, withheld);
    let name = envelope["name"].as_str().expect("fixture name").to_owned();
    let outcome = read_v2(
        &fixture_wire_bytes(envelope),
        identity(&name),
        V2ReadLimits::fixture(),
        &evidence,
    );
    (name, outcome)
}

/// The evidence `envelope` is read against: the published definitions that
/// `selecting`'s lock selects, minus `withheld`, the required features, the
/// dependency packages `envelope` selects, and the domain document that
/// FSpec pairs with `fixture` when `envelope` has a model root of its
/// identity.
fn fixture_evidence(
    fixture: Option<&str>,
    envelope: &Value,
    selecting: &Value,
    withheld: &[CheckedArtifactRef],
) -> CheckedPackageEvidence {
    fixture_evidence_with_document(fixture, envelope, selecting, withheld, None)
}

fn fixture_evidence_with_document(
    fixture: Option<&str>,
    envelope: &Value,
    selecting: &Value,
    withheld: &[CheckedArtifactRef],
    document_override: Option<&[u8]>,
) -> CheckedPackageEvidence {
    let mut evidence = CheckedPackageEvidence::new();
    supply_fspec_extension_definitions(&mut evidence, selecting, withheld);
    for feature in envelope["lock"]["required_features"].as_array().unwrap() {
        evidence.support_feature(feature.as_str().unwrap());
    }
    supply_fspec_dependency_packages(&mut evidence, envelope);
    let Some((identity, selected_document)) = fixture.and_then(selected_domain_document) else {
        return evidence;
    };
    let selects_document = envelope["semantic_graph"]["nodes"]
        .as_array()
        .into_iter()
        .flatten()
        .any(|node| {
            node["semantic_form"] == "model_root"
                && node["owner"]["identity"].as_str() == Some(&*identity)
        });
    if selects_document {
        let document = document_override.unwrap_or(&selected_document);
        if let Some(override_bytes) = document_override {
            let overridden: Value = serde_json::from_slice(override_bytes)
                .expect("a selected-document patch remains JSON");
            assert_eq!(
                overridden["package"]["identity"], identity,
                "a document patch retains the selected package identity"
            );
        }
        evidence
            .insert_domain_package_document(identity, document.to_vec())
            .expect("unique domain document");
    }
    evidence
}

/// The published domain package document FSpec's
/// `proposals/checked-package-v2/selected-documents.json` pairs with
/// `fixture` (TC-233: several documents carry `acme/orders`, so a fixture,
/// and a mutation of it, is read against its own document only), with the
/// identity that document carries. `None` for a fixture with no entry.
fn selected_domain_document(fixture: &str) -> Option<(String, Vec<u8>)> {
    let fspec = fspec_directory();
    let proposals = fspec.path().join("proposals/checked-package-v2");
    let pairing = read_fixture(&proposals.join("selected-documents.json"));
    let document = pairing["selected_documents"]
        .get(fixture)?
        .as_str()
        .unwrap_or_else(|| panic!("{fixture}: the selected document is a path"));
    let path = proposals.join(document);
    let bytes =
        std::fs::read(&path).unwrap_or_else(|error| panic!("reading {}: {error}", path.display()));
    let decoded: Value = serde_json::from_slice(&bytes)
        .unwrap_or_else(|error| panic!("parsing {}: {error}", path.display()));
    let identity = decoded["package"]["identity"]
        .as_str()
        .unwrap_or_else(|| panic!("{document} carries a package identity"))
        .to_owned();
    Some((identity, bytes))
}

/// IR's admitted package for `envelope`, the admitted published fixture `fixture`.
fn admitted_fixture(
    fixture: &str,
    envelope: &Value,
) -> std::sync::Arc<filament_contract_model::CheckedPackageV2> {
    let evidence = fixture_evidence(Some(fixture), envelope, envelope, &[]);
    let read = read_checked_package_v2(
        &fixture_wire_bytes(envelope),
        identity(envelope["name"].as_str().unwrap_or("pkg")),
        V2ReadLimits::fixture(),
        &evidence,
    )
    .unwrap_or_else(|failure| panic!("the fixture is admitted: {failure:?}"));
    read.into_value().admitted
}

/// The typed graph nodes and source map of a read package.
pub(crate) type FixtureGraph = (
    Vec<filament_contract_model::CheckedSemanticNodeV2>,
    Vec<filament_contract_model::CheckedSourceMapEntry>,
);

/// IR's whole read of the published fixture `fixture` (a path relative to
/// FSpec's `proposals/checked-package-v2`) after the optional JSON `patch`:
/// the typed graph nodes and source map it admits, or the refusal code and
/// the primary locus pointer. Tests read typed nodes this way:
/// `CheckedTerm` has no serde decoder.
pub(crate) fn read_fixture_graph(
    fixture: &str,
    patch: Option<&Value>,
) -> Result<FixtureGraph, (CheckedPackageRefusalCode, Option<String>)> {
    let directory = fspec_directory();
    let mut envelope = read_fixture(
        &directory
            .path()
            .join("proposals/checked-package-v2")
            .join(fixture),
    );
    if let Some(patch) = patch {
        apply_json_patch(&mut envelope, patch);
    }
    match read_fixture_wire(fixture, &envelope).1 {
        Read::Verified { .. } => {
            let package = admitted_fixture(fixture, &envelope);
            Ok((
                package.resolved_graph().nodes.clone(),
                package.source_map().to_vec(),
            ))
        }
        Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) => {
            Err((refusal.code, locus_pointer(&refusal)))
        }
        other => panic!("{fixture}: unexpected outcome {other:?}"),
    }
}

/// [`read_fixture_graph`] of a fixture the reader admits.
pub(crate) fn admitted_fixture_graph(fixture: &str, patch: Option<&Value>) -> FixtureGraph {
    read_fixture_graph(fixture, patch)
        .unwrap_or_else(|refusal| panic!("{fixture} is admitted: {refusal:?}"))
}

/// ADR-013 C-14 over FSpec's published positive `filament.checked-package/v2`
/// fixtures, read at run time from
/// `the FSpec checkout/proposals/checked-package-v2/fixtures/positive-*.json`: FSL's
/// whole I2 read (`read_checked_package_v2`) admits each fixture, and every
/// one of its `source_map` entries looks up in the verified read's package
/// source map, by its occurrence key, to exactly its wire regions, while
/// each node's occurrences number exactly its entries.
///
/// Read directly from the FSpec checkout; nothing of FSpec is
/// copied into this repository.
#[trace("TC-421", "FR-095-AC-3", "TC-1111", "NFR-015-AC-6")]
#[test]
fn conformance_c14_source_map_lookup_over_fspec_positive_fixtures() {
    let (_fspec, _, paths) = fspec_v2_fixtures();
    let mut looked_up = 0_usize;
    for path in &paths {
        let envelope = read_fixture(path);
        let source_map = match read_fixture_wire(&published_fixture(path), &envelope).1 {
            Read::Verified { source_map, .. } => source_map,
            other => panic!("{}: expected Verified, got {other:?}", path.display()),
        };
        let entries = envelope["source_map"].as_array().unwrap();
        let graph = WireGraph::of_package_value(&envelope).expect("the fixture graph");
        let mut per_node = BTreeMap::<NodeKey, usize>::new();
        for entry in entries {
            let node = graph
                .key_of_value(&entry["node_id"])
                .expect("fixture node identity");
            let key = OccurrenceKey::new(
                node.clone(),
                Origin::new(
                    Role::new(entry["role"].as_str().unwrap()),
                    entry["ordinal"].as_u64().unwrap(),
                ),
            );
            let regions = source_map
                .regions(&key)
                .unwrap_or_else(|| panic!("{}: no regions for {key}", path.display()));
            let wire = entry["regions"].as_array().unwrap();
            assert_eq!(regions.len(), wire.len(), "{}: {key}", path.display());
            for (region, wire) in regions.iter().zip(wire) {
                assert_eq!(region.start(), wire["start"].as_u64().unwrap());
                assert_eq!(region.end(), wire["end"].as_u64().unwrap());
                let source = region.source();
                assert_eq!(source.authority(), wire["source"]["authority"]);
                assert_eq!(source.identity(), wire["source"]["identity"]);
            }
            *per_node.entry(node).or_default() += 1;
            looked_up += 1;
        }
        for (node, count) in per_node {
            assert_eq!(
                source_map.occurrences(&node).count(),
                count,
                "{}",
                path.display()
            );
        }
    }
    println!(
        "conformance: {looked_up} source-map entries over {} positive fixtures",
        paths.len()
    );
}

/// FR-320-AC-4: the published nullary and reference-payload union
/// values carry distinct structural application identities and read through I2.
#[trace("FR-320-AC-4")]
#[test]
fn fspec_union_value_application_keys_are_admitted_by_i2() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let envelope = read_fixture(&directory.join("positive-union-nodes.json"));
    let nodes = envelope["semantic_graph"]["nodes"]
        .as_array()
        .expect("positive union fixture has semantic graph nodes");
    let union_values: Vec<_> = nodes
        .iter()
        .filter(|node| node["node_tag"] == "value" && node["semantic_form"] == "union_value")
        .collect();
    let mut members = BTreeMap::new();
    let mut identities = std::collections::BTreeSet::new();
    let graph = WireGraph::of_package_value(&envelope).expect("the fixture graph");
    for node in union_values {
        let member = node["body"]["members"][0]["name"]
            .as_str()
            .expect("union value has a named member");
        let id = &node["node_id"];
        assert_eq!(id["package"], envelope["name"]);
        assert_eq!(id["path"][0], "value");
        assert_eq!(id["path"][1], "union_value");
        assert!(identities.insert(graph.key_of_value(id).expect("structural union identity")));
        members.insert(member, node);
    }
    assert_eq!(members.len(), 2, "fixture has both union vectors");
    assert_eq!(
        members["Empty"]["body"]["members"][0]["value"],
        json!({"term": "aggregate", "members": []}),
        "nullary vector has an empty aggregate payload"
    );
    assert_eq!(
        members["Rect"]["body"]["members"][0]["value"]["term"], "aggregate",
        "reference-payload vector keeps its aggregate payload"
    );
    match read_fixture_wire("fixtures/positive-union-nodes.json", &envelope) {
        (name, Read::Verified { admitted, .. }) => assert_eq!(admitted.name(), name),
        (_, other) => panic!("expected I2 to admit union vectors, got {other:?}"),
    }
}

/// FSL's whole I2 read (`read_checked_package_v2`) admits every
/// published positive `filament.checked-package/v2` fixture under its name.
/// Graph order is independent of structural node identity. Each published
/// structural mutation of `positive-all-families.json` still refuses with
/// its expected cause.
///
/// Read directly from the FSpec checkout; nothing of FSpec is
/// copied into this repository.
#[trace("TC-253", "FR-087-AC-3", "TC-1111", "NFR-015-AC-6")]
#[test]
fn conformance_i2_read_over_fspec_checked_package_v2_fixtures() {
    let (_fspec, directory, paths) = fspec_v2_fixtures();
    let mut unsorted = 0_usize;
    for path in &paths {
        let envelope = read_fixture(path);
        let keys: Vec<NodeKey> = WireGraph::of_package_value(&envelope)
            .expect("fixture node identities")
            .keys()
            .to_vec();
        if !keys.is_sorted() {
            unsorted += 1;
        }
        match read_fixture_wire(&published_fixture(path), &envelope) {
            (name, Read::Verified { admitted, .. }) => {
                assert_eq!(admitted.name(), name, "{}", path.display());
            }
            (_, other) => panic!("{}: expected Verified, got {other:?}", path.display()),
        }
    }
    assert!(
        unsorted > 0,
        "no positive fixture lists its nodes out of ascending order"
    );
    println!(
        "conformance: {} positive fixtures through FSL's full I2 read ({unsorted} in non-ascending node order)",
        paths.len()
    );

    let adverse = read_fixture(&directory.join("adverse.json"));
    let base = read_fixture(&directory.join("positive-all-families.json"));
    let mutations = adverse["structural_mutations"].as_array().unwrap();
    for mutation in mutations {
        let id = mutation["id"].as_str().unwrap();
        let expected = match mutation["outcome"].as_str().unwrap() {
            "refused:unknown_contract_version" => CheckedPackageRefusalCode::UnknownContractVersion,
            "refused:unsupported_node_tag" => CheckedPackageRefusalCode::UnsupportedNodeTag,
            "refused:invalid_semantic_graph" => CheckedPackageRefusalCode::InvalidSemanticGraph,
            "refused:invalid_package" => CheckedPackageRefusalCode::InvalidPackage,
            "refused:malformed_wire" => CheckedPackageRefusalCode::MalformedWire,
            other => panic!("{id}: unmapped adverse outcome {other}"),
        };
        let mut candidate = base.clone();
        *candidate
            .pointer_mut(mutation["pointer"].as_str().unwrap())
            .unwrap_or_else(|| panic!("{id}: pointer exists")) = mutation["replacement"].clone();
        let (_, outcome) = read_fixture_wire(ALL_FAMILIES, &candidate);
        // FR-096: an unknown contract version is `unknown_wire`, located at
        // `/contract_version`; every other IR refusal keeps IR's code.
        let refused_as_expected = match &outcome {
            Read::Refused(refusal @ V2ReadRefusal::UnsupportedVersion { .. }) => {
                expected == CheckedPackageRefusalCode::UnknownContractVersion
                    && refusal
                        .locus()
                        .is_some_and(|locus| matches!(locus, Locus::Artifact { pointer, .. } if pointer.as_str() == "/contract_version"))
            }
            Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) => refusal.code == expected,
            _ => false,
        };
        assert!(
            refused_as_expected,
            "{id}: expected a refusal as {expected:?}, got {outcome:?}"
        );
    }
    println!(
        "conformance: {} adverse mutations refused with their expected causes",
        mutations.len()
    );
    unknown_temporal_profile_is_unknown_profile(&base);
}

/// FR-447-AC-13 (FSpec FR-481): FSL's I2 read admits `positive-all-families.json`
/// with its three `hybrid` nodes (the `Tank` model, mode and transition), and
/// refuses a `hybrid_model` whose body binds `modes` before `variables`
/// `malformed_wire`. Read from the FSpec checkout by `make conformance`.
#[trace(
    "TC-685",
    "FR-230-AC-36",
    "FR-230-AC-37",
    "FSpec-TC-367",
    "FSpec-FR-322-AC-126",
    "FSpec-FR-322-AC-127",
    "FR-447-AC-13"
)]
#[test]
fn conformance_hybrid_nodes_are_admitted_and_a_swapped_model_body_is_refused() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let base = read_fixture(&directory.join("positive-all-families.json"));
    let nodes = base["semantic_graph"]["nodes"].as_array().unwrap();
    let hybrid = nodes
        .iter()
        .filter(|node| node["node_tag"] == "hybrid")
        .count();
    assert_eq!(
        hybrid, 3,
        "the fixture holds Tank's model, mode and transition"
    );
    match read_fixture_wire(ALL_FAMILIES, &base) {
        (_, Read::Verified { .. }) => {}
        (_, other) => panic!("hybrid fixture: expected Verified, got {other:?}"),
    }

    let model = nodes
        .iter()
        .position(|node| node["semantic_form"] == "hybrid_model")
        .expect("the Tank model node");
    let mut swapped = base.clone();
    swapped["semantic_graph"]["nodes"][model]["body"]["members"]
        .as_array_mut()
        .unwrap()
        .swap(0, 1);
    match read_fixture_wire(ALL_FAMILIES, &swapped) {
        (_, Read::Refused(V2ReadRefusal::Envelope { refusal, .. })) => {
            assert_eq!(refusal.code, CheckedPackageRefusalCode::MalformedWire);
        }
        (_, other) => panic!("swapped model body: expected malformed_wire, got {other:?}"),
    }
}

/// FR-447-AC-13: FSL's I2 read-back of `positive-all-families.json` returns
/// `Tank`'s `CheckedHybridModel`: `x` and `y` classed `hybrid`, one mode
/// `Filling` whose rates are the bare variable `y` and the literal `1`, and
/// one transition resetting `x` to `y`. Read from the FSpec checkout.
#[trace("TC-1187", "FR-447-AC-13")]
#[test]
fn conformance_tank_reads_back_with_a_bare_variable_rate_and_reset() {
    use fsl_semantics::check::{
        CheckedHybridModel, CheckedMode, CheckedTransition, CompareOp, ContinuousVariable,
        HybridTerm, InitialEntry, ModeIndex, ResetConstraint, VariableClass, VariableIndex,
    };
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let base = read_fixture(&directory.join("positive-all-families.json"));
    let package = admitted_fixture(ALL_FAMILIES, &base);
    let read = super::read_hybrids(&package, 10_000).expect("the fixture reads back");
    let name = |text: &str| filament_exact::Identifier::new(text).expect("an identifier");
    let [tank] = read.models.as_slice() else {
        panic!("one model: {:?}", read.models);
    };
    assert_eq!(
        tank.model,
        CheckedHybridModel {
            name: name("Tank"),
            variables: vec![
                ContinuousVariable {
                    name: name("x"),
                    class: VariableClass::Hybrid
                },
                ContinuousVariable {
                    name: name("y"),
                    class: VariableClass::Hybrid
                },
            ],
            initial: vec![InitialEntry {
                mode: ModeIndex::new(0),
                condition: HybridTerm::Boolean(true),
            }],
            modes: vec![CheckedMode {
                name: name("Filling"),
                invariant: HybridTerm::Boolean(true),
                rates: vec![
                    HybridTerm::Variable(VariableIndex::new(1)),
                    HybridTerm::Constant(filament_exact::Rational::from_integer(1_i64.into())),
                ],
                transitions: vec![CheckedTransition {
                    target: ModeIndex::new(0),
                    guard: HybridTerm::Boolean(true),
                    resets: vec![ResetConstraint {
                        variable: VariableIndex::new(0),
                        relation: CompareOp::Eq,
                        value: HybridTerm::Variable(VariableIndex::new(1)),
                    }],
                }],
            }],
        }
    );
    assert!(read.claims.is_empty());
}

/// FR-447-AC-13 (FSpec FR-481 check 5): with `Tank`'s two variables both
/// classed `clock`, the model is re-keyed and FSL's I2 read refuses it
/// `invalid_package`/`invalid-value` at the first variable's class literal,
/// because `x`'s rate is the variable `y`, not the literal `1` a `clock`
/// takes. Read from the FSpec checkout.
#[trace("TC-1187", "FR-447-AC-13")]
#[test]
fn conformance_a_model_with_every_variable_clocked_is_refused_at_a_class_literal() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let mut candidate = read_fixture(&directory.join("positive-all-families.json"));
    let model = candidate["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .position(|node| node["semantic_form"] == "hybrid_model")
        .expect("the Tank model node");
    let variables = candidate["semantic_graph"]["nodes"][model]["body"]["members"][0]["value"]
        ["members"]
        .as_array_mut()
        .expect("variables");
    for variable in variables {
        variable["members"][1]["value"]["value"] = json!("clock");
    }
    match read_fixture_wire(ALL_FAMILIES, &candidate) {
        (_, Read::Refused(V2ReadRefusal::Envelope { refusal, .. })) => {
            assert_eq!(refusal.code, CheckedPackageRefusalCode::InvalidPackage);
            assert_eq!(
                refusal.cause,
                Some(CheckedPackageRefusalCause::InvalidValue)
            );
            let path = locus_pointer(&refusal).expect("a locus");
            assert!(
                path.ends_with("/body/members/0/value/members/0/members/1/value/value"),
                "{path}"
            );
        }
        (_, other) => panic!("every variable clocked: expected invalid_package, got {other:?}"),
    }
}

/// FR-447-AC-13 / FSpec FR-322-AC-120: the I2 reader retains every dense
/// timed node body exactly as IR admitted it, with each structural identity.
#[trace("TC-1187", "FR-447-AC-13")]
#[test]
fn conformance_timed_model_nodes_are_retained_by_i2() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let envelope = read_fixture(&directory.join("positive-timed-model-nodes.json"));
    let (name, outcome) = read_fixture_wire(TIMED_MODEL_NODES, &envelope);
    let Read::Verified {
        admitted,
        timed_models,
        ..
    } = outcome
    else {
        panic!("timed fixture must pass the real IR reader: {outcome:?}");
    };
    assert_eq!(admitted.name(), name);

    let inspection = resolved_fixture(&envelope);
    let wire_nodes = inspection["semantic_graph"]["nodes"].as_array().unwrap();
    let retained = &admitted.resolved_graph().nodes;
    let expected_timed = wire_nodes
        .iter()
        .filter(|node| node["node_tag"] == "timed_model")
        .collect::<Vec<_>>();
    let actual_timed = retained
        .iter()
        .filter(|node| node.node_tag.as_ref() == "timed_model")
        .collect::<Vec<_>>();
    assert_eq!(actual_timed.len(), 9);
    assert_eq!(
        actual_timed
            .iter()
            .map(|node| node.semantic_form.as_ref())
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        8
    );
    for expected in expected_timed {
        let actual = actual_timed
            .iter()
            .find(|node| serde_json::to_value(&node.node_id).unwrap() == expected["node_id"])
            .expect("every wire timed node survives the read");
        assert_eq!(
            serde_json::to_value(actual).unwrap(),
            *expected,
            "complete timed node {:?} round trips",
            expected["node_id"]
        );
    }
    assert_eq!(
        admitted.source_map().len(),
        envelope["source_map"].as_array().unwrap().len()
    );

    let [timed] = timed_models.as_slice() else {
        panic!("one timed model is reconstructed");
    };
    assert_eq!(timed.source.kind, super::CheckedTimeSourceKind::Dense);
    assert_eq!(timed.source.period, None);
    assert_eq!(timed.clock_places.len(), 1);
    assert_eq!(timed.clock_places[0].path.len(), 2);
    assert!(matches!(
        &timed.clock_places[0].path[0],
        super::timed_model::ClockPathStep::Field(name) if name == "clock"
    ));
    assert!(matches!(
        &timed.clock_places[0].path[1],
        super::timed_model::ClockPathStep::Slot { collection, minimum: 0, maximum: None, .. }
            if collection == "map"
    ));
    assert_eq!(timed.resets.len(), 1);
    assert_eq!(timed.guards.len(), 1);
    assert_eq!(timed.invariants.len(), 1);
    assert_eq!(timed.urgencies.len(), 2);
    assert_eq!(timed.constraints.len(), 1);
    assert_eq!(timed.constraints[0].bound, "3/1");
    assert_eq!(
        timed.constraints[0].comparison,
        super::timed_model::ClockComparison::Le
    );
    assert_eq!(timed.constraints[0].bound_type, timed.source.unit);
}

#[trace("TC-1187", "FSpec-FR-415-AC-17", "FR-447-AC-13")]
#[test]
fn conformance_tick_timed_model_has_operation_anchor_and_no_clock_places() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let envelope = read_fixture(&directory.join("positive-tick-timed-model-nodes.json"));
    let (name, outcome) = read_fixture_wire(TICK_TIMED_MODEL_NODES, &envelope);
    let Read::Verified {
        admitted,
        timed_models,
        ..
    } = outcome
    else {
        panic!("tick timed fixture must pass the real IR reader: {outcome:?}");
    };
    assert_eq!(admitted.name(), name);
    let [timed] = timed_models.as_slice() else {
        panic!("one tick timed model is reconstructed");
    };
    assert_eq!(timed.source.kind, super::CheckedTimeSourceKind::Tick);
    assert_eq!(timed.source.period.as_deref(), Some("1/2"));
    assert!(timed.clock_places.is_empty());
    assert!(timed.resets.is_empty());
    assert!(timed.guards.is_empty());
    assert!(timed.invariants.is_empty());
    assert!(timed.urgencies.is_empty());
    assert!(timed.constraints.is_empty());
    let inspection = resolved_fixture(&envelope);
    let source = &inspection["semantic_graph"]["nodes"][44];
    let operation_id = &source["body"]["members"][3]["value"]["target"];
    let operation = inspection["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .find(|node| node["node_id"] == *operation_id)
        .unwrap();
    assert_eq!(operation["node_tag"], "state");
    assert_eq!(operation["semantic_form"], "operation_anchor");
    assert!(admitted
        .resolved_graph()
        .nodes
        .iter()
        .any(|node| serde_json::to_value(&node.node_id).unwrap() == *operation_id));
}

/// FSpec-FR-415-AC-17 / FSpec-FR-322-AC-122: the typed timed-model writer
/// re-emits all eight structural forms and the resulting package is admitted by I2.
#[trace("FSpec-TC-367", "FSpec-FR-415-AC-17", "FSpec-FR-322-AC-122")]
#[test]
fn conformance_typed_timed_model_writer_emits_an_admitted_package() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let original = read_fixture(&directory.join("positive-timed-model-nodes.json"));
    let (_, read_outcome) = read_fixture_wire(TIMED_MODEL_NODES, &original);
    let Read::Verified {
        admitted,
        timed_models,
        ..
    } = read_outcome
    else {
        panic!("timed fixture must pass the real IR reader: {read_outcome:?}");
    };
    let [timed] = timed_models.as_slice() else {
        panic!("one typed timed model is reconstructed");
    };

    let emitted_nodes = timed
        .write_nodes()
        .expect("fixture has integer literal type");
    assert_eq!(emitted_nodes.len(), 9);
    assert_eq!(
        emitted_nodes
            .iter()
            .map(|node| node.semantic_form.as_ref())
            .collect::<Vec<_>>(),
        [
            "time_source",
            "clock_place",
            "clock_reset",
            "clock_guard",
            "time_invariant",
            "urgency",
            "urgency",
            "clock_constraint",
            "timed_model",
        ]
    );
    let round_tripped = super::timed_model::TimedModelNodes::from_nodes(&emitted_nodes)
        .expect("writer output reconstructs as the same typed model");
    assert_eq!(round_tripped, timed_models);

    let emission =
        crate::emit::emit_timed_models(&admitted, &timed_models, crate::EmitLimits::fixture())
            .expect("FSL writes the checked timed model into a complete package");
    let emitted_package: Value =
        serde_json::from_slice(emission.package().bytes()).expect("writer emits a v2 package");
    assert_eq!(emission.package().name(), emitted_package["name"]);
    assert_eq!(
        emitted_package["temporal_bindings"], original["temporal_bindings"],
        "rewriting timed model nodes preserves the admitted temporal selections"
    );
    let (_, writer_outcome) = read_fixture_wire(TIMED_MODEL_NODES, &emitted_package);
    assert!(
        matches!(writer_outcome, Read::Verified { .. }),
        "FSL typed timed-model writer output is admitted as a complete package: {writer_outcome:?}"
    );
}

/// FR-322-AC-120: a dense timed model with no clock places reconstructs and
/// re-emits even though its timed nodes contain no integer literals.
#[trace("FSpec-TC-367", "FSpec-FR-322-AC-120")]
#[test]
fn a_no_clock_dense_timed_model_needs_no_integer_literal_type() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let mut envelope = resolved_fixture(&read_fixture(
        &directory.join("positive-timed-model-nodes.json"),
    ));
    let graph_before = WireGraph::of_package_value(&envelope).expect("the fixture graph");
    let nodes = envelope["semantic_graph"]["nodes"].as_array_mut().unwrap();
    let mut timed_indices = Vec::new();
    let mut source_index = None;
    let mut root_index = None;
    for (index, node) in nodes.iter_mut().enumerate() {
        if node["node_tag"] != "timed_model" {
            continue;
        }
        timed_indices.push(index);
        match node["semantic_form"].as_str().unwrap() {
            "time_source" => source_index = Some(index),
            "timed_model" => root_index = Some(index),
            _ => {}
        }
    }
    let source_index = source_index.unwrap();
    let root_index = root_index.unwrap();
    nodes[source_index]["body"]["members"][0]["value"]["value"] = json!("dense");
    nodes[source_index]["body"]["members"]
        .as_array_mut()
        .unwrap()
        .truncate(2);
    for binding in nodes[root_index]["body"]["members"].as_array_mut().unwrap() {
        if matches!(
            binding["name"].as_str(),
            Some("clock_places" | "resets" | "guards" | "invariants" | "urgencies" | "constraints")
        ) {
            binding["value"]["members"] = json!([]);
        }
    }
    let keep = [source_index, root_index]
        .into_iter()
        .collect::<std::collections::BTreeSet<_>>();
    let removed_ids = timed_indices
        .into_iter()
        .filter(|index| !keep.contains(index))
        .map(|index| nodes[index]["node_id"].clone())
        .collect::<Vec<_>>();

    fn targets(graph: &WireGraph, body: &Value) -> Vec<Value> {
        fn walk(value: &Value, output: &mut Vec<Value>) {
            match value {
                Value::Object(fields) => {
                    if fields.get("term") == Some(&json!("reference")) {
                        output.push(fields["target"].clone());
                    }
                    fields.values().for_each(|child| walk(child, output));
                }
                Value::Array(items) => items.iter().for_each(|child| walk(child, output)),
                _ => {}
            }
        }
        let mut output = Vec::new();
        walk(body, &mut output);
        output.sort_by_key(|value| graph.key_of_value(value).expect("reference identity"));
        output.dedup();
        output
    }
    // FR-322: drop every naming of the removed nodes while their indices
    // still name them (the root's emptied lists, its dependencies and their
    // source-map entries), then remove them and renumber the rest.
    for node in nodes.iter_mut() {
        if node["node_tag"] == "timed_model" {
            node["dependencies"] = json!(targets(&graph_before, &node["body"]));
        }
    }
    envelope["source_map"]
        .as_array_mut()
        .unwrap()
        .retain(|entry| !removed_ids.contains(&entry["node_id"]));
    retain_nodes(&mut envelope, |node| {
        node["node_tag"] != "timed_model"
            || matches!(
                node["semantic_form"].as_str(),
                Some("time_source" | "timed_model")
            )
    });

    let (_, outcome) = read_fixture_wire(TIMED_MODEL_NODES, &envelope);
    let Read::Verified {
        admitted,
        timed_models,
        ..
    } = outcome
    else {
        panic!("the dense no-clock timed model is admitted: {outcome:?}");
    };
    let [timed] = timed_models.as_slice() else {
        panic!("one no-clock model reconstructs");
    };
    assert_eq!(timed.source.kind, super::CheckedTimeSourceKind::Dense);
    assert!(timed.clock_places.is_empty());
    assert!(timed.literal_types.integer.is_none());

    let emission =
        crate::emit::emit_timed_models(&admitted, &timed_models, crate::EmitLimits::fixture())
            .expect("a no-clock model writes without an integer literal type");
    let emitted: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
    let (_, round_trip) = read_fixture_wire(TIMED_MODEL_NODES, &emitted);
    let Read::Verified {
        timed_models: reread,
        ..
    } = round_trip
    else {
        panic!("the emitted dense no-clock model is read back: {round_trip:?}");
    };
    assert_eq!(reread.len(), 1);
    assert_eq!(reread[0].source.kind, super::CheckedTimeSourceKind::Dense);
    assert!(reread[0].clock_places.is_empty());
}

/// FR-415-AC-17: changes to each typed time-source, clock-place and
/// constraint input change the relevant node key and survive I2 read-back.
/// Part of FR-230-AC-30 (TC-685 step 26) at the writer: changing only the
/// source unit, a tick period, a clock place's path, a constraint's bound or
/// comparator, or a reset's value changes the emitted typed nodes and
/// survives read-back. Not covered: the S3-to-S4 emission of a checked
/// model's clocks, guards, invariants and urgency, which S4 does not write
/// yet (`TimedModelNotEmitted`), and occurrence reordering.
#[trace("FSpec-TC-367", "FSpec-FR-415-AC-17")]
#[trace("TC-685")]
#[test]
fn changed_timed_inputs_rekey_and_read_back_the_mutated_model() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let mut base_wire = resolved_fixture(&read_fixture(
        &directory.join("positive-timed-model-nodes.json"),
    ));

    // Add a second unit with the same time dimension so the unit mutation is
    // a valid selected-time-unit change, not a deliberately ill-typed edge.
    let alternate_unit = {
        let nodes = base_wire["semantic_graph"]["nodes"].as_array_mut().unwrap();
        let unit_index = nodes
            .iter()
            .position(|node| node["semantic_form"] == "unit")
            .expect("time unit");
        let original = nodes[unit_index].clone();
        let mut alternate = original.clone();
        let original_id = original["node_id"].clone();
        alternate["declaration"]["qualified_name"][1] = json!("ms");
        alternate["node_id"]["path"][1] = json!("ms");
        alternate["body"]["target_unit_node_id"] = original_id.clone();
        alternate["body"]["scale"] = json!({
            "numerator": "1",
            "denominator": "1000"
        });
        alternate["dependencies"] =
            json!([original["dependencies"][0].clone(), original_id.clone()]);
        alternate["dependencies"]
            .as_array_mut()
            .unwrap()
            .sort_by_key(|value| node_key_from_json(value).expect("dependency identity"));
        alternate["occurrences"][0]["ordinal"] = json!(1);
        let alternate_id = alternate["node_id"].clone();
        nodes.push(alternate);
        let map = base_wire["source_map"].as_array_mut().unwrap();
        let mut alternate_map = map
            .iter()
            .find(|entry| entry["node_id"] == original_id)
            .expect("unit source-map entry")
            .clone();
        alternate_map["node_id"] = alternate_id.clone();
        alternate_map["ordinal"] = json!(1);
        map.push(alternate_map);
        alternate_id
    };
    let (_, base_outcome) = read_fixture_wire(TIMED_MODEL_NODES, &base_wire);
    let Read::Verified {
        admitted,
        timed_models,
        ..
    } = base_outcome
    else {
        panic!("fixture with another same-dimension time unit admits: {base_outcome:?}");
    };
    let [original] = timed_models.as_slice() else {
        panic!("one timed model reconstructs");
    };

    let mut cases = Vec::new();
    let mut changed_unit = original.clone();
    changed_unit.source.unit = serde_json::from_value(alternate_unit.clone()).unwrap();
    for reset in &mut changed_unit.resets {
        reset.value_type = changed_unit.source.unit.clone();
    }
    for constraint in &mut changed_unit.constraints {
        constraint.bound_type = changed_unit.source.unit.clone();
    }
    cases.push(("unit", changed_unit));

    let mut changed_path = original.clone();
    let audit_key = admitted
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            node.node_tag.as_ref() == "value"
                && node.semantic_form.as_ref() == "literal"
                && serde_json::to_string(&node.body)
                    .expect("the checked body serializes")
                    .contains("audit")
        })
        .expect("fixture text key value")
        .node_id
        .clone();
    let super::timed_model::ClockPathStep::Slot { selector, .. } =
        &mut changed_path.clock_places[0].path[1]
    else {
        panic!("fixture clock path has a map key selector");
    };
    *selector = audit_key;
    cases.push(("path", changed_path));

    let mut changed_bound = original.clone();
    changed_bound.constraints[0].bound = "7/2".to_owned();
    cases.push(("bound", changed_bound));

    let mut changed_comparison = original.clone();
    changed_comparison.constraints[0].comparison = super::timed_model::ClockComparison::Lt;
    cases.push(("comparison", changed_comparison));

    let mut changed_reset = original.clone();
    changed_reset.resets[0].value = "5/2".to_owned();
    cases.push(("reset", changed_reset));

    let id_for = |package: &filament_contract_model::CheckedPackageV2, form: &str| {
        package
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| {
                node.node_tag.as_ref() == "timed_model" && node.semantic_form.as_ref() == form
            })
            .expect("timed node form")
            .node_id
            .clone()
    };
    for (case, mut expected) in cases {
        let emission = crate::emit::emit_timed_models(
            &admitted,
            &[expected.clone()],
            crate::EmitLimits::fixture(),
        )
        .unwrap_or_else(|error| panic!("{case} mutation emits: {error}"));
        let wire: Value = serde_json::from_slice(emission.package().bytes()).unwrap();
        assert_eq!(wire["name"], base_wire["name"], "{case} keeps package name");
        let (_, outcome) = read_fixture_wire(TIMED_MODEL_NODES, &wire);
        if case == "path" {
            // FR-322-AC-148: a slot selector is the symbolic type node of its
            // domain. The fixture's map admits only the one `Text` type node,
            // so a literal-key path has no valid read-back: it rekeys the
            // place and I2 refuses it as a malformed clock place.
            assert!(
                matches!(
                    &outcome,
                    Read::Refused(V2ReadRefusal::Envelope { refusal, .. })
                        if refusal.cause == Some(CheckedPackageRefusalCause::MalformedClockPlace)
                ),
                "a literal slot selector is refused as a malformed clock place: {outcome:?}"
            );
            continue;
        }
        let Read::Verified {
            timed_models: reread,
            ..
        } = outcome
        else {
            panic!("{case} mutation is read back by I2: {outcome:?}");
        };
        let [actual] = reread.as_slice() else {
            panic!("{case} mutation leaves one timed model");
        };
        expected.metadata = actual.metadata.clone();
        expected.source.metadata = actual.source.metadata.clone();
        for (expected, actual) in expected.clock_places.iter_mut().zip(&actual.clock_places) {
            expected.metadata = actual.metadata.clone();
        }
        // The referenced timed nodes are rekeyed; each reference is
        // taken from the read-back model.
        for (expected, actual) in expected.resets.iter_mut().zip(&actual.resets) {
            expected.metadata = actual.metadata.clone();
            expected.target = actual.target.clone();
        }
        for (expected, actual) in expected.guards.iter_mut().zip(&actual.guards) {
            expected.metadata = actual.metadata.clone();
            expected.parts = actual.parts.clone();
        }
        for (expected, actual) in expected.invariants.iter_mut().zip(&actual.invariants) {
            expected.metadata = actual.metadata.clone();
            expected.bounds = actual.bounds.clone();
        }
        for (expected, actual) in expected.urgencies.iter_mut().zip(&actual.urgencies) {
            match (expected, actual) {
                (
                    super::timed_model::UrgencyNode::When { metadata, .. },
                    super::timed_model::UrgencyNode::When {
                        metadata: actual, ..
                    },
                )
                | (
                    super::timed_model::UrgencyNode::Operation { metadata, .. },
                    super::timed_model::UrgencyNode::Operation {
                        metadata: actual, ..
                    },
                ) => *metadata = actual.clone(),
                _ => panic!("urgency form is unchanged"),
            }
        }
        for (expected, actual) in expected.constraints.iter_mut().zip(&actual.constraints) {
            expected.metadata = actual.metadata.clone();
            expected.target = actual.target.clone();
        }
        assert_eq!(actual, &expected, "{case} typed content reads back exactly");
    }

    let tick_wire = read_fixture(&directory.join("positive-tick-timed-model-nodes.json"));
    let (_, tick_outcome) = read_fixture_wire(TICK_TIMED_MODEL_NODES, &tick_wire);
    let Read::Verified {
        admitted: tick_admitted,
        timed_models: tick_models,
        ..
    } = tick_outcome
    else {
        panic!("tick fixture admits before its period mutation: {tick_outcome:?}");
    };
    let mut tick_models = tick_models;
    assert_eq!(tick_models.len(), 1, "tick fixture reconstructs one model");
    let mut changed_tick = tick_models.remove(0);
    let original_tick_source = id_for(&tick_admitted, "time_source");
    changed_tick.source.period = Some("3/2".to_owned());
    let tick_emission = crate::emit::emit_timed_models(
        &tick_admitted,
        std::slice::from_ref(&changed_tick),
        crate::EmitLimits::fixture(),
    )
    .expect("changed tick period emits");
    let changed_tick_wire: Value = serde_json::from_slice(tick_emission.package().bytes()).unwrap();
    assert_eq!(changed_tick_wire["name"], tick_wire["name"]);
    let (_, changed_tick_outcome) = read_fixture_wire(
        "fixtures/positive-tick-timed-model-nodes.json",
        &changed_tick_wire,
    );
    let Read::Verified {
        admitted: reread_tick,
        timed_models: reread_tick_models,
        ..
    } = changed_tick_outcome
    else {
        panic!("changed tick period reads back: {changed_tick_outcome:?}");
    };
    assert_ne!(id_for(&reread_tick, "time_source"), original_tick_source);
    assert_eq!(reread_tick_models[0].source.period.as_deref(), Some("3/2"));
}

mod readback;
pub(crate) use readback::fspec_directory;
use readback::locus_pointer;
pub(super) use readback::{
    apply_json_patch, retain_nodes, unknown_temporal_profile_is_unknown_profile,
};
