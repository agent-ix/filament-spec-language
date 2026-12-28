// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-450 "Binding forms", FSL FR-304: S2 builds the abstraction
//! relation declaration -- `abstraction Name using p { type ...; population
//! ...; relationship ...; operation ...; }` -- run on real complete-V1 source through
//! `fsl_cst::parse` and `build_unit` (TC-811, the parse half). The compile
//! half, FR-304-AC-8, is claimed in `fsl-replay`'s model-gate tests.

use fsl_forms::{
    build_unit, AbstractionBindingForm, AbstractionDeclarationForm, DeclarationForm, ParsedUnit,
};
use fsl_foundation::{SourceIdentity, Span};
use ix_trace_rs::trace;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile t = \"filament.value.complete/v1\";\n\
     model Config = \"example/config-version\";\n";

fn build(declarations: &str) -> (String, ParsedUnit) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).unwrap_or_else(|failure| panic!("{text}: {failure:?}"));
    (text, unit)
}

fn sole_abstraction(unit: &ParsedUnit) -> &AbstractionDeclarationForm {
    let [form] = unit.forms() else {
        panic!("one declaration: {:?}", unit.forms());
    };
    let DeclarationForm::Abstraction(declaration) = form.form() else {
        panic!("an abstraction declaration: {:?}", form.form());
    };
    declaration
}

fn slice(text: &str, span: Span) -> &str {
    &text[span.start..span.end]
}

/// TC-811 step 1, the S2 half: a declaration of an object type with two
/// fields, a population and an operation with two parameters builds its name,
/// `using` alias and three bindings in source order, each name and Rust
/// spelling with a span that slices to its text.
#[trace("TC-811", "FSpec-FR-450-AC-8")]
#[test]
fn a_declaration_builds_its_three_binding_forms() {
    let declaration = r#"abstraction Link using t {
        type Config::ConfigVersion to "store::ConfigVersion" { version to "version" means Integer; note to "0" means Text[0, 64; unicode-scalars]; };
        population Config::configs to "state::configs";
        operation Config::ConfigVersion::attemptUpdate to "update" receiver "self" (n to "count" means Integer, m to "limit" means Integer);
    }"#;
    let (text, unit) = build(declaration);
    let form = sole_abstraction(&unit);

    assert_eq!(form.name.name, "Link");
    assert_eq!(slice(&text, form.name.span), "Link");
    assert_eq!(form.profile.alias, "t");
    assert_eq!(slice(&text, form.span), declaration);

    let [AbstractionBindingForm::Object(object), AbstractionBindingForm::Population(population), AbstractionBindingForm::Frame(frame)] =
        &form.bindings[..]
    else {
        panic!(
            "an object, a population and a frame binding: {:?}",
            form.bindings
        );
    };

    assert_eq!(object.model_type.name, "Config::ConfigVersion");
    assert_eq!(
        slice(&text, object.model_type.span),
        "Config::ConfigVersion"
    );
    assert_eq!(object.rust_type.text, "store::ConfigVersion");
    assert_eq!(object.identity, None);
    assert_eq!(
        slice(&text, object.rust_type.span),
        "\"store::ConfigVersion\""
    );
    let fields: Vec<(&str, &str)> = object
        .fields
        .iter()
        .map(|field| {
            let fsl_forms::FieldSelectorForm::Field(rust) = &field.selector else {
                panic!("expected a direct field selector");
            };
            (field.field.name.as_str(), rust.text.as_str())
        })
        .collect();
    assert_eq!(fields, [("version", "version"), ("note", "0")]);
    assert!(object.fields[0].view.is_some());
    assert!(object.fields[1].view.is_some());
    assert_eq!(
        slice(&text, object.fields[0].span),
        "version to \"version\" means Integer;"
    );

    assert_eq!(population.population.name, "Config::configs");
    assert_eq!(population.collection.text, "state::configs");
    assert_eq!(
        slice(&text, population.span),
        "population Config::configs to \"state::configs\";"
    );

    assert_eq!(frame.operation.name, "Config::ConfigVersion::attemptUpdate");
    assert_eq!(frame.function.text, "update");
    assert_eq!(frame.receiver.text, "self");
    let parameters: Vec<(&str, &str)> = frame
        .parameters
        .iter()
        .map(|parameter| {
            (
                parameter.parameter.name.as_str(),
                parameter.rust_parameter.text.as_str(),
            )
        })
        .collect();
    assert_eq!(parameters, [("n", "count"), ("m", "limit")]);
    assert_eq!(
        slice(&text, frame.parameters[1].span),
        "m to \"limit\" means Integer"
    );
}

/// FSpec FR-450-AC-11/12 and FR-451-AC-11: S2 preserves an optional identity
/// selector and all relationship endpoint/ordered-position selectors.
#[trace("FSpec-FR-450-AC-11", "FSpec-FR-450-AC-12", "FSpec-FR-451-AC-11")]
#[test]
fn identity_and_relationship_extent_forms_preserve_the_authored_fields() {
    let (_, unit) = build(
        r#"abstraction Link using t {
            type Config::ConfigVersion to "store::ConfigVersion" identity field "id";
            relationship Config::owner to "state::owners" {
                source field "owner";
                target field "version";
                source_position field "owner_index";
                target_position field "version_index";
            };
        }"#,
    );
    let form = sole_abstraction(&unit);
    let [AbstractionBindingForm::Object(object), AbstractionBindingForm::Relationship(relationship)] =
        &form.bindings[..]
    else {
        panic!(
            "one object and one relationship binding: {:?}",
            form.bindings
        );
    };
    assert_eq!(
        object.identity.as_ref().map(|field| field.text.as_str()),
        Some("id")
    );
    assert_eq!(relationship.relationship.name, "Config::owner");
    assert_eq!(relationship.collection.text, "state::owners");
    assert_eq!(
        relationship
            .selectors
            .iter()
            .map(|selector| (selector.kind, selector.field.text.as_str()))
            .collect::<Vec<_>>(),
        [
            (fsl_forms::RelationshipSelectorKind::Source, "owner"),
            (fsl_forms::RelationshipSelectorKind::Target, "version"),
            (
                fsl_forms::RelationshipSelectorKind::SourcePosition,
                "owner_index"
            ),
            (
                fsl_forms::RelationshipSelectorKind::TargetPosition,
                "version_index"
            ),
        ]
    );
}

/// FSL value views preserve nested member renames and an operation result
/// view for S3 to resolve against the selected model's exact type nodes.
#[test]
fn value_views_parse_recursive_member_maps_and_results() {
    let (_, unit) = build(
        r#"abstraction Link using t {
            type Config::ConfigVersion to "store::Version" {
                metadata to "meta" means Config::Metadata { member to "details"; 0 to "first"; };
            };
            operation Config::ConfigVersion::attemptUpdate to "update" receiver "self" (n to "count" means Integer) result means Boolean;
        }"#,
    );
    let form = sole_abstraction(&unit);
    let [AbstractionBindingForm::Object(object), AbstractionBindingForm::Frame(frame)] =
        &form.bindings[..]
    else {
        panic!("one object and one frame: {:?}", form.bindings);
    };
    let view = object.fields[0].view.as_ref().expect("record view");
    assert_eq!(view.members[0].member.name, "member");
    assert_eq!(view.members[0].rust_name.text, "details");
    assert_eq!(view.members[1].member.name, "0");
    assert_eq!(view.members[1].rust_name.text, "first");
    assert!(frame.parameters[0].view.is_some());
    assert!(frame.result_view.is_some());
}

/// FR-450: the source view grammar carries every type family used by the
/// standard meaning table, including scale, unit, profile, collections, and
/// pointer rules, before S3 resolves the exact selected declaration.
#[test]
fn value_view_meaning_table_rows_are_table_driven() {
    let rows = [
        ("integer", "Integer"),
        ("bounded integer", "Int[0, 9]"),
        ("Boolean", "Boolean"),
        (
            "renamed record member",
            "Config::Metadata { member to \"details\"; }",
        ),
        (
            "renamed enum member",
            "Config::Status { member to \"ready\"; }",
        ),
        ("scale", "Decimal[0, 9; 2, 4; nearest-even]"),
        ("unit", "Quantity<Config::metre>"),
        ("text profile", "Text[0, 64; unicode-scalars]"),
        ("set", "Set<Integer>[0, 8]"),
        ("sequence", "Sequence<Integer>[0, 8]"),
        ("pointer", "Reference<Config::ConfigVersion>"),
    ];
    for (row, meaning) in rows {
        let source = format!(
            "abstraction Link using t {{ type Config::ConfigVersion to \"Version\" {{ version to \"version\" means {meaning}; }}; }}"
        );
        let (_, unit) = build(&source);
        let form = sole_abstraction(&unit);
        let [AbstractionBindingForm::Object(object)] = &form.bindings[..] else {
            panic!("{row}: one object binding");
        };
        assert!(object.fields[0].view.is_some(), "{row}: parsed `{meaning}`");
    }
}

/// TC-811 (FR-450 "Binding forms"): an object binding with no braces binds no
/// field, and an operation with no parameters has an empty parameter list.
#[test]
fn an_object_binding_without_braces_has_no_fields_and_a_frame_may_have_no_parameters() {
    let (_, unit) = build(
        r#"abstraction Link using t {
            type Config::ConfigVersion to "ConfigVersion";
            operation Config::ConfigVersion::reset to "reset" receiver "store" ();
        }"#,
    );
    let form = sole_abstraction(&unit);
    let [AbstractionBindingForm::Object(object), AbstractionBindingForm::Frame(frame)] =
        &form.bindings[..]
    else {
        panic!("an object and a frame binding: {:?}", form.bindings);
    };
    assert!(object.fields.is_empty());
    assert_eq!(frame.receiver.text, "store");
    assert!(frame.parameters.is_empty());
}

/// FR-450 "Rust spellings": a Rust string is the source bytes between its
/// quotes. S2 does not decode an escape, so S3 can refuse a backslash.
#[test]
fn a_rust_spelling_is_kept_as_the_bytes_between_its_quotes() {
    let (_, unit) = build(
        r#"abstraction Link using t {
            type Config::ConfigVersion to "aA" { version to "r#type"; };
        }"#,
    );
    let form = sole_abstraction(&unit);
    let [AbstractionBindingForm::Object(object)] = &form.bindings[..] else {
        panic!("one object binding: {:?}", form.bindings);
    };
    assert_eq!(object.rust_type.text, r"aA");
    let fsl_forms::FieldSelectorForm::Field(rust) = &object.fields[0].selector else {
        panic!("expected a direct field selector");
    };
    assert_eq!(rust.text, "r#type");
}
