// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures and finite scalar limits shared by the replay unit tests. It names
//! only rank-0 items (ADR-039).

use filament_exact::ValueLimits;
use filament_semantic_value::value_path::{InvocationDocumentRef, ObservationIdentity};

/// Finite scalar budgets used by the shared replay test fixtures.
pub const fn scalar_limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 65_536,
        decimal_digits: 65_536,
        scale_expansion: 65_536,
        text_input_bytes: 1_048_576,
        text_scalars: 1_048_576,
        normalized_scalars: 18_874_368,
        unit_edges: 65_536,
        value_occurrences: 1_000_000,
    }
}

/// The linked invocation and pre-snapshot documents required by function
/// replay fixtures that select an observed source value.
pub fn function_source_documents(
    invocation: &InvocationDocumentRef,
    observation: &ObservationIdentity,
) -> Vec<Vec<u8>> {
    let invocation_document = serde_json::json!({
        "format": "filament.state.invocation/v1",
        "identity": {
            "authority": invocation.authority,
            "identity": invocation.identity,
        },
        "context": "ix://test/fixture/Context",
        "operation": "run",
        "self": {"population": "ix://test/fixture/items", "key": "item"},
        "pre": {"identity": {
            "authority": observation.authority,
            "identity": observation.identity,
        }},
        "post": {"identity": {
            "authority": observation.authority,
            "identity": "ix://test/post-snapshot",
        }},
        "parameters": {},
        "result": null,
        "created": [],
        "deleted": [],
    });
    let snapshot_document = serde_json::json!({
        "format": "filament.state.snapshot/v1",
        "identity": {
            "authority": observation.authority,
            "identity": observation.identity,
        },
        "observation": "pre",
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [],
    });

    vec![
        serde_json::to_vec(&invocation_document).expect("the invocation fixture serializes"),
        serde_json::to_vec(&snapshot_document).expect("the pre-snapshot fixture serializes"),
    ]
}

/// A structural node identity for a test fixture, distinct per `fill`.
pub fn fixture_node(fill: u8) -> filament_exact::NodeKey {
    fixture_key("fixture", vec![filament_exact::PathSegment::Text(fill.to_string())], 0)
}

/// A structural node identity under the fixture limits.
pub fn fixture_key(
    package: &str,
    path: Vec<filament_exact::PathSegment>,
    ordinal: u64,
) -> filament_exact::NodeKey {
    let (bounds, storage) = crate::shared_wire::serde_context();
    filament_exact::NodeKey::construct(package.to_owned(), path, ordinal, bounds, storage)
        .expect("a fixture node is admissible")
}

/// An occurrence origin under the fixture limits.
pub fn fixture_origin(role: &str, ordinal: u64) -> filament_exact::Origin {
    let (bounds, storage) = crate::shared_wire::serde_context();
    let role = filament_exact::Role::construct(role.to_owned(), bounds, storage)
        .expect("a fixture role is admissible");
    filament_exact::Origin::construct(role, ordinal, bounds, storage)
        .expect("a fixture origin is admissible")
}

/// A parameter node's transcript name.
pub fn pn(node: &filament_exact::NodeKey) -> String {
    let (bounds, storage) = crate::shared_wire::serde_context();
    crate::witness_entry_name::witness_entry_name(node, bounds, storage).expect("a node spells")
}

/// The admitted node identity of a checked node reference.
pub fn adm(reference: &fsl_semantics::check::NodeRef) -> filament_exact::NodeKey {
    reference
        .admitted()
        .expect("a checked reference is admitted")
        .clone()
}

/// A universe identity for a test fixture, distinct per `fill`.
pub fn fixture_universe(fill: u8) -> filament_exact::UniverseId {
    let (bounds, storage) = crate::shared_wire::serde_context();
    filament_exact::UniverseId::construct(fixture_node(fill), bounds, storage)
        .expect("a fixture universe is admissible")
}

/// An effective declaration identity for a test fixture, distinct per `fill`.
pub fn fixture_effective(fill: u8) -> filament_exact::EffectiveId {
    let (bounds, storage) = crate::shared_wire::serde_context();
    let original = filament_exact::OriginalDeclarationKey::construct(
        "fixture".to_owned(),
        format!("node{fill}"),
        bounds,
        storage,
    )
    .expect("a fixture declaration key is admissible");
    filament_exact::EffectiveId::construct(None, original, bounds, storage)
        .expect("a fixture effective id is admissible")
}

/// The invocation document reference of a function replay fixture.
pub fn test_invocation_ref() -> InvocationDocumentRef {
    InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    }
}

/// A closed recording result entry with one compensation row.
pub fn recording_result_entry() -> serde_json::Value {
    use serde_json::json;
    json!({
        "recording":{"authority":"test","identity":"recording"},
        "closure":{"state":"closed","producer":"recording","premises":[]},
        "global":{"label":"refuted","basis":"recording","complete":false},
        "obligations":[{
            "obligation":{"kind":"compensation","node":"P::Effect"},
            "verdict":"violated","cause":"missing","basis":"observed",
            "witness":[0,1,2,3],
            "attempt_outcomes":[{"observation":1,"outcome":"failed"},{"observation":3,"outcome":"successful"}]
        }],
        "instance_recovery":[{"instance":{"authority":"runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"pending"}],
        "unrelated_extension":{"open":true}
    })
}

/// Check an identity fixture against the production form predicate.
pub fn is_effective_form(form: &serde_json::Value) -> bool {
    crate::identity::is_effective_form(form)
}

/// The reduced rational `numerator / denominator` under the fixture limits.
pub fn fixture_rational(numerator: u64, denominator: u64) -> filament_exact::Rational {
    let (bounds, storage) = crate::shared_wire::serde_context();
    filament_exact::Rational::from_parts(
        &filament_exact::Integer::from(numerator),
        &filament_exact::Integer::from(denominator),
        bounds,
        storage,
    )
    .expect("a fixture rational is admissible")
}

/// The shared retained rational `numerator / denominator` under the fixture limits.
pub fn fixture_boxed_rational(
    numerator: u64,
    denominator: u64,
) -> filament_exact::StorageBox<filament_exact::Rational> {
    let (bounds, storage) = crate::shared_wire::serde_context();
    filament_exact::StorageBox::admitted(
        fixture_rational(numerator, denominator),
        bounds,
        storage,
    )
    .expect("a fixture rational box is admissible")
}

/// The value bounds every replay unit-test fixture runs under.
pub fn fixture_bounds() -> &'static filament_exact::Bounds {
    &crate::shared_wire::serde_context().0
}

/// The byte owner every replay unit-test fixture reserves from.
pub fn fixture_storage() -> &'static filament_exact::StorageBudget {
    &crate::shared_wire::serde_context().1
}

/// A lexical identifier under the fixture limits.
pub fn fixture_identifier(text: &str) -> filament_exact::Identifier {
    filament_exact::Identifier::construct(text.to_owned(), fixture_bounds(), fixture_storage())
        .expect("a fixture identifier is admissible")
}

/// The integer a canonical decimal `text` spells, under the fixture limits.
pub fn fixture_integer(text: &str) -> filament_exact::Integer {
    filament_exact::Integer::parse_canonical(text, fixture_bounds(), fixture_storage())
        .expect("a fixture integer is admissible")
}

/// An object reference under the fixture limits.
pub fn fixture_object_reference(
    universe: filament_exact::UniverseId,
    object_type: filament_exact::EffectiveId,
    identity: &str,
) -> filament_exact::ObjectReference {
    let object = filament_exact::ObjectId::construct(
        identity.to_owned(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("a fixture object identity is admissible");
    filament_exact::ObjectReference::construct(
        universe,
        object_type,
        object,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("a fixture object reference is admissible")
}

/// A whole-number terminal rational under the fixture limits.
pub fn fixture_exact(value: i64) -> crate::result::terminal_data::ExactRational {
    crate::result::terminal_data::ExactRational::new(
        fixture_rational(value.unsigned_abs(), 1),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("a fixture terminal rational is admissible")
}
