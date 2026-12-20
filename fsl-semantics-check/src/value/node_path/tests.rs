// SPDX-License-Identifier: AGPL-3.0-or-later
//! The node-form table: each form's key against a hand-written
//! `{package, path, ordinal}`, through the form's function and through the
//! helper a producer calls.

use filament_exact::{NodeKey, PathSegment};
use ix_trace_rs::trace;

use crate::check::{
    builtin_boolean_type_key, builtin_integer_type_key, builtin_rational_type_key,
    builtin_string_type_key, builtin_text_type_key, clock_place_node_key, derived_node_key,
    mint_union_member_key,
};
use crate::value::identity::NodeTag;
use crate::value::node_path::*;

fn text(value: &str) -> PathSegment {
    PathSegment::Text(value.to_owned())
}

fn key(package: &str, path: Vec<PathSegment>, ordinal: u64) -> NodeKey {
    NodeKey::new(package, path, ordinal).unwrap()
}

fn texts(package: &str, path: &[&str], ordinal: u64) -> NodeKey {
    key(
        package,
        path.iter().map(|segment| text(segment)).collect(),
        ordinal,
    )
}

/// FSpec FR-322: a declared node is its declaration's segments.
#[test]
fn a_declared_node_is_its_declaration_path() {
    let built = node_key(
        "p",
        declared_path(["a".to_owned(), "b".to_owned()]).unwrap(),
        0,
    )
    .unwrap();
    assert_eq!(built, texts("p", &["a", "b"], 0));
    assert_eq!(
        crate::check::declared_node_key("p".to_owned(), vec!["a".to_owned(), "b".to_owned()], 0)
            .unwrap(),
        built
    );
}

/// FSpec FR-322-AC-538: a protocol clause's path is its declaration followed
/// by one operand naming the owner.
#[trace("FSpec-FR-322-AC-538", "FR-383-AC-26")]
#[test]
fn a_protocol_clause_ends_in_its_owner_operand() {
    let owner = texts("p", &["O"], 0);
    let built = node_key("p", owner_clause_path(["a", "c"], Some(&owner)).unwrap(), 0).unwrap();
    assert_eq!(
        built,
        key(
            "p",
            vec![text("a"), text("c"), PathSegment::Node(owner.clone())],
            0
        )
    );
    let ownerless = node_key("p", owner_clause_path(["a", "c"], None).unwrap(), 0).unwrap();
    assert_eq!(ownerless, texts("p", &["a", "c"], 0));
}

/// FSpec FR-322: a derived node's path is `[node_tag, semantic_form,
/// ...operands]`; a repeat of one path takes the next ordinal.
#[test]
fn a_derived_node_is_tag_form_and_operands() {
    let integer = texts("p", &["scalar_type", "integer"], 0);
    let expected = |ordinal| {
        key(
            "p",
            vec![
                text("composite_type"),
                text("set"),
                PathSegment::Node(integer.clone()),
            ],
            ordinal,
        )
    };
    for ordinal in [0, 1] {
        let built = derived_node_key(
            "p",
            NodeTag::CompositeType,
            "set",
            vec![PathSegment::Node(integer.clone())],
            ordinal,
        )
        .unwrap();
        assert_eq!(built, expected(ordinal));
    }
}

/// FSpec FR-322 "Model-owned members": one row per declaration form, each
/// `{identity, [tag, form, node], 0}`.
#[test]
fn a_model_declaration_is_tag_form_node() {
    for (tag, form) in [
        ("model", "object_type"),
        ("model", "variant_type"),
        ("model", "record_value_type"),
        ("relation", "population"),
        ("scalar_type", "dimension"),
        ("scalar_type", "unit"),
    ] {
        let built = node_key("m", model_declaration_path(tag, form, "N").unwrap(), 0).unwrap();
        assert_eq!(built, texts("m", &[tag, form, "N"], 0), "{tag}/{form}");
    }
    assert_eq!(
        node_key("m", model_root_path().unwrap(), 0).unwrap(),
        texts("m", &["model", "model_root"], 0)
    );
    assert_eq!(
        node_key(
            "m",
            model_member_path("record_value_type", "N", &["f".to_owned()]).unwrap(),
            0
        )
        .unwrap(),
        texts("m", &["model", "record_value_type", "N", "f"], 0)
    );
}

/// FSpec FR-322: the built-in scalar types are `[scalar_type, form]`.
#[test]
fn a_builtin_scalar_is_scalar_type_and_form() {
    type Builtin = fn(&str) -> Result<NodeKey, filament_exact::InvalidNodeKey>;
    let rows: [(Builtin, &str); 5] = [
        (builtin_boolean_type_key, "boolean"),
        (builtin_integer_type_key, "integer"),
        (builtin_rational_type_key, "rational"),
        (builtin_string_type_key, "string"),
        (builtin_text_type_key, "text"),
    ];
    for (built, form) in rows {
        assert_eq!(built("p").unwrap(), texts("p", &["scalar_type", form], 0));
    }
}

/// FSpec FR-322 "Timed-model nodes": a clock place is `[timed_model,
/// clock_place]` at its template's ordinal.
#[test]
fn a_clock_place_is_its_template_ordinal() {
    for ordinal in [0, 3] {
        assert_eq!(
            clock_place_node_key("p", ordinal).unwrap(),
            texts("p", &["timed_model", "clock_place"], ordinal)
        );
    }
}

/// FSL FR-850, FR-940: a timed root is named by its model's package identity.
#[test]
fn a_timed_root_is_model_identity_and_timed() {
    let model = "test/config";
    let built = node_key("p", timed_root_path(model).unwrap(), 0).unwrap();
    assert_eq!(built, texts("p", &["M_test_u2F_config", "Timed"], 0));
    assert_eq!(
        timed_root_name(model).unwrap(),
        ["M_test_u2F_config".to_owned(), "Timed".to_owned()]
    );
}

/// FSpec FR-441: a union member is its union's path with the member last.
#[test]
fn a_union_member_extends_its_union() {
    let declaration = texts("p", &["U"], 0);
    assert_eq!(
        mint_union_member_key(&declaration, "m").unwrap(),
        texts("p", &["U", "m"], 0)
    );
}

/// FSpec FR-141-AC-7: an enum value's id is over its declaration and case,
/// `[value, enum_value, declaration, case]`, so equal cases of one declaration
/// are equal and the same case of another declaration is not.
#[trace("FSpec-FR-141-AC-7")]
#[test]
fn an_enum_value_is_over_its_declaration_and_case() {
    let declaration = texts("p", &["U"], 0);
    let value = |declaration: &NodeKey, case: &str| {
        crate::value::enumeration::enum_value_key_in("q", declaration, case).unwrap()
    };
    assert_eq!(
        value(&declaration, "A"),
        key(
            "q",
            vec![
                text("value"),
                text("enum_value"),
                PathSegment::Node(declaration.clone()),
                text("A"),
            ],
            0
        )
    );
    assert_ne!(value(&declaration, "A"), value(&declaration, "B"));
    assert_ne!(value(&declaration, "A"), value(&texts("p", &["V"], 0), "A"));
}

/// The producer's own output, pinned: a clock binding, a probabilistic node,
/// a plan node and a source object type.
#[test]
fn the_remaining_forms_keep_their_producer_paths() {
    assert_eq!(
        node_key("p", clock_binding_path("f", "c", Some("u")).unwrap(), 0).unwrap(),
        texts("p", &["clock-binding", "f", "c", "u"], 0)
    );
    assert_eq!(
        node_key("p", clock_binding_path("f", "c", None).unwrap(), 0).unwrap(),
        texts("p", &["clock-binding", "f", "c"], 0)
    );
    let operand = texts("p", &["T"], 0);
    assert_eq!(
        node_key(
            "p",
            probabilistic_path("weight", vec![PathSegment::Node(operand.clone())]).unwrap(),
            0
        )
        .unwrap(),
        key(
            "p",
            vec![
                text("probabilistic"),
                text("weight"),
                PathSegment::Node(operand)
            ],
            0
        )
    );
    assert_eq!(
        node_key("plan", plan_path(&["a", "b"]).unwrap(), 0).unwrap(),
        texts("plan", &["a", "b"], 0)
    );
    assert_eq!(
        source_object_node_key("p", "T").unwrap(),
        texts("p", &["T"], 0)
    );
    assert_eq!(
        crate::check::source_type_node_key("p", "T"),
        source_object_node_key("p", "T")
    );
}

/// The model-declaration producers' own output: each keys through the forms'
/// functions, so a producer that spells a path by hand fails here.
#[test]
fn the_model_producers_key_through_the_forms() {
    use crate::check::lowering::model_root_key;
    use crate::model::key::model_declaration_key;
    use filament_checked::model::domain_package::DomainPackageRef;

    let selection = DomainPackageRef {
        identity: "m".to_owned(),
    };
    let exec = crate::check::stage_exec::StageExec::roomy();
    assert_eq!(
        model_root_key(&selection, exec.bounds(), exec.storage()).unwrap(),
        texts("m", &["model", "model_root"], 0)
    );
    assert_eq!(
        model_declaration_key("m", "model", "object_type", "N").unwrap(),
        texts("m", &["model", "object_type", "N"], 0)
    );
    assert_eq!(
        model_declaration_key("m", "relation", "population", "N").unwrap(),
        texts("m", &["relation", "population", "N"], 0)
    );
}

/// The owner producers' own output: a source owner keys the declaration path
/// alone, a model owner keys it behind its node, a nominal model node has no
/// declaration, and the member form is `["model", form, node, ..path]`.
#[test]
fn the_node_owner_producers_key_through_the_forms() {
    use crate::value::semantic_node::{ModelSubject, NodeOwner, OwnerSubject};

    let source = NodeOwner::Source(OwnerSubject::new("a", "i", "pkg"));
    let model = NodeOwner::Model(ModelSubject {
        identity: "m".to_owned(),
        node: "N".to_owned(),
    });
    let path = ["x".to_owned(), "y".to_owned()];
    assert_eq!(
        source.declaration_key_at(&path, 2).unwrap(),
        texts("pkg", &["x", "y"], 2)
    );
    assert_eq!(
        model.declaration_key_at(&path, 0).unwrap(),
        texts("m", &["N", "x", "y"], 0)
    );
    assert_eq!(
        model.nominal_key("unit", &path, 5).unwrap(),
        texts("m", &["scalar_type", "unit", "N"], 0)
    );
    assert_eq!(
        source.nominal_key("unit", &path, 5).unwrap(),
        source.declaration_key_at(&path, 5).unwrap()
    );
    assert_eq!(
        model
            .model_declaration_key("record_value_type", &path)
            .unwrap(),
        texts("m", &["model", "record_value_type", "N", "x", "y"], 0)
    );
}
