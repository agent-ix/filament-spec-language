// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-056-AC-43 / FR-505-AC-6 (TC-897 step 8, TC-1300): bare native Text,
//! Rational members are admitted with no checked type and refused where used;
//! native Decimal members carrying a policy have their checked Decimal type.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_semantics::check::CheckCause;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::model_operations::{
    config_version_document, empty_frame, operation, operation_parameter, wire_field,
    PACKAGE_IDENTITY,
};

fn identity(path: &str) -> String {
    format!("ix://{PACKAGE_IDENTITY}/{path}")
}

/// `ConfigVersion` as FR-056-AC-43's `Note`: `memo`, `ratio`, `amount`,
/// `amounts` (`[0, 3]`) and `count`, the operations `scale(by): Integer`,
/// `peek(): Text` and `touch()` modifying `memo`.
fn note_document() -> Vec<u8> {
    note_document_with(Vec::new(), &[])
}

/// [`note_document`] also declaring `types` and the required fields `fields`
/// (`(name, typeRef)`).
fn note_document_with(types: Vec<Value>, fields: &[(&str, &str)]) -> Vec<u8> {
    let natives = [
        ("memo", "Text", 1, 1),
        ("ratio", "Rational", 1, 1),
        ("amount", "Decimal", 1, 1),
        ("amounts", "Decimal", 0, 3),
        ("count", "Integer", 1, 1),
    ];
    let base = config_version_document(
        operation("unused", json!([]), None, empty_frame()),
        Vec::new(),
        types,
        json!([]),
    );
    let mut value: Value = serde_json::from_slice(&base).expect("fixture JSON");
    let owner = value["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == identity("ConfigVersion"))
        .expect("ConfigVersion");
    for (name, native, lower, upper) in natives {
        let mut field = wire_field(
            &identity(&format!("ConfigVersion/{name}")),
            name,
            &format!("ix://filament/native/{native}"),
            "required",
            lower,
        );
        field["multiplicity"]["upper"] = json!(upper);
        if native == "Decimal" {
            field["decimal"] = json!({"precision": 5, "scale": 2});
        }
        owner["fields"].as_array_mut().expect("fields").push(field);
    }
    for (name, type_ref) in fields {
        let field = wire_field(
            &identity(&format!("ConfigVersion/{name}")),
            name,
            type_ref,
            "required",
            1,
        );
        owner["fields"].as_array_mut().expect("fields").push(field);
    }
    let by = operation_parameter("scale", "by", "ix://filament/native/Rational");
    let mut scale = operation(
        "scale",
        json!([by]),
        Some("ix://filament/native/Integer"),
        empty_frame(),
    );
    scale["pre"] = json!([]);
    let peek = operation(
        "peek",
        json!([]),
        Some("ix://filament/native/Text"),
        empty_frame(),
    );
    let touch = operation(
        "touch",
        json!([]),
        None,
        json!({"modifies": [identity("ConfigVersion/memo")], "creates": [], "deletes": []}),
    );
    let operations = owner["operations"].as_array_mut().expect("operations");
    // `adjust(qty)`: a clause can name `qty`, which `by` (a keyword) cannot.
    let qty = operation_parameter("adjust", "qty", "ix://filament/native/Rational");
    let adjust = operation("adjust", json!([qty]), None, empty_frame());
    operations.extend([scale, peek, touch, adjust]);
    serde_json::to_vec(&value).expect("fixture encoding")
}

const HEADER: &str = "profile d = \"filament.model.dispatch.single/v1\";\n";

fn assembled(
    document: &[u8],
    clauses: &str,
) -> Result<fsl_semantics::check::SourceCheckedGraph, Vec<fsl_semantics::check::SemanticCheckRefusal>>
{
    let declarations = crate::model_operations::admit_and_assemble_with_profiles(
        document,
        HEADER,
        &format!("function keep using v(): Boolean pure {{ true }}\n{clauses}"),
    )
    .unwrap_or_else(|refusal| panic!("assembly admits: {refusal:?}"));
    declarations.check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::reward_evaluator::ZeroRewardEvaluator,
    )
}

/// The refusals of `clauses` as (code, cause, owner, member, locus).
fn untyped(
    document: &[u8],
    clauses: &str,
) -> Vec<(String, Option<String>, String, String, String)> {
    let Err(refusals) = assembled(document, clauses) else {
        return Vec::new();
    };
    refusals
        .iter()
        .map(|refusal| {
            let inner = match refusal.cause.as_ref() {
                CheckCause::StateModel(state) => &state.cause,
                other => other,
            };
            let CheckCause::UntypedMember(member) = inner else {
                panic!("an untyped-member refusal, not {refusal:?}");
            };
            (
                refusal.cause.code().as_str().to_owned(),
                refusal.cause.cause().map(str::to_owned),
                member.owner.clone(),
                member.member.clone(),
                member.locus.clone(),
            )
        })
        .collect()
}

fn expect(
    owner: &str,
    member: &str,
    locus: &str,
) -> Vec<(String, Option<String>, String, String, String)> {
    vec![(
        "ill_typed".to_owned(),
        Some("operator-ineligible".to_owned()),
        owner.to_owned(),
        member.to_owned(),
        locus.to_owned(),
    )]
}

fn invariant(clause: &str) -> String {
    format!("invariant I using v on Config::ConfigVersion at current {{ {clause} }}\n")
}

/// FR-056-AC-43 (TC-897 step 8): the package with the bare native members is
/// admitted, assembled and checked with no clause naming them.
#[trace("TC-897", "FR-505-AC-6")]
#[test]
fn a_package_of_bare_native_members_is_admitted_by_a_unit_naming_none() {
    assert!(assembled(&note_document(), "").is_ok());
}

/// FR-056-AC-43 (TC-897 step 8): each use of a bare native field refuses
/// `ill_typed`/`operator-ineligible` at the projection, naming the owner and
/// `Field.typeRef`; policy-bearing Decimal and Integer members are checked.
#[trace("TC-897", "FR-505-AC-6")]
#[test]
fn a_clause_using_a_bare_native_field_refuses_at_the_projection() {
    let document = note_document();
    for member in ["memo", "ratio"] {
        assert_eq!(
            untyped(
                &document,
                &invariant(&format!("self.{member} = self.{member}"))
            ),
            expect("ConfigVersion", member, "Field.typeRef"),
            "{member}"
        );
    }
    for member in ["amount", "amounts", "count"] {
        assert!(
            assembled(
                &document,
                &invariant(&format!("self.{member} = self.{member}"))
            )
            .is_ok(),
            "{member} has a checked type"
        );
    }
}

/// FR-056-AC-43: a bare native field read after `deref` refuses the same way
/// as its projection, not as an absent or mistyped field.
#[test]
fn a_dereferenced_bare_native_field_refuses_as_untyped() {
    assert_eq!(
        untyped(
            &note_document(),
            "function f using v(r: Reference<Config::ConfigVersion>): Boolean pure \
             { deref(r).memo = deref(r).memo }\n"
        ),
        expect("ConfigVersion", "memo", "Field.typeRef")
    );
}

/// FR-056-AC-43 (TC-897 step 8): a call of `scale` refuses at the call
/// naming `scale` and `Operation.params[0].typeRef` (its argument, `count`, is
/// not refused), a call of `peek` at the call naming `Operation.returns.typeRef`.
#[trace("TC-897")]
#[test]
fn a_call_of_an_operation_with_a_bare_native_refuses_at_the_call() {
    let document = note_document();
    assert_eq!(
        untyped(&document, &invariant("self.scale(self.count) = 1")),
        expect("ConfigVersion", "scale", "Operation.params[0].typeRef")
    );
    assert_eq!(
        untyped(&document, &invariant("self.peek() = self.peek()")),
        expect("ConfigVersion", "peek", "Operation.returns.typeRef")
    );
}

/// FR-056-AC-43 (TC-897 step 8): `touch()` modifying `memo` with the
/// postcondition `self.memo = pre(self.memo)` refuses at the post-state
/// projection; with no postcondition it is admitted.
#[trace("TC-897")]
#[test]
fn a_postcondition_over_a_bare_native_field_refuses_and_none_is_admitted() {
    let document = note_document();
    assert_eq!(
        untyped(
            &document,
            "post TouchPost using v on Config::ConfigVersion::touch { self.memo = pre(self.memo) }\n"
        ),
        expect("ConfigVersion", "memo", "Field.typeRef")
    );
    assert!(assembled(&document, "").is_ok());
}

fn rational_value_type(name: &str, constraints: Vec<Value>) -> Value {
    crate::model_operations::wire_type(
        &identity(name),
        "value_type",
        json!({"scalar": "rational", "constraints": constraints}),
    )
}

/// FR-505-AC-6 (TC-1300): a field typed a Rational value type with no
/// constraints is admitted and its use in a clause refuses
/// `ill_typed`/`operator-ineligible` at the projection, as FR-056-AC-43 states.
#[trace("TC-1300", "FR-505-AC-6")]
#[test]
fn an_unconstrained_rational_value_type_field_admits_and_refuses_where_used() {
    let raw = identity("Raw");
    let document = note_document_with(
        vec![rational_value_type("Raw", Vec::new())],
        &[("raw", &raw)],
    );
    assert!(assembled(&document, "").is_ok());
    assert_eq!(
        untyped(&document, &invariant("self.raw = self.raw")),
        expect("ConfigVersion", "raw", "Field.typeRef")
    );
}

/// A `string` value type `name` bound to `Text[min, max; profile]`.
fn text_value_type(name: &str, min: u64, max: u64, profile: &str) -> Value {
    let constraint = |keyword: &str, operands: Value| {
        json!({
            "identity": identity(&format!("{name}/{keyword}")), "keyword": keyword,
            "operands": operands, "appliesTo": identity(name),
            "diagnosticCode": format!("text.{keyword}"),
            "origin": {"generated": {
                "generatorIdentity": identity(name), "generatorVersion": "1.0.0",
                "inputIdentities": [identity(name)]}},
        })
    };
    crate::model_operations::wire_type(
        &identity(name),
        "value_type",
        json!({"scalar": "string", "constraints": [
            constraint("minLength", json!({"value": min})),
            constraint("maxLength", json!({"value": max})),
            constraint("format", json!({"name": format!("text-profile:{profile}")})),
        ]}),
    )
}

/// FSpec FR-322-AC-44, TC-280 MA-14 and MA-15 (FSL FR-056-AC-11): a package
/// declaring a Text value type bound with `min > max` (`Inverted`) or with a
/// profile outside the six (`Folded`) is admitted, and a field typed by it has
/// no type: its use refuses `ill_typed`/`operator-ineligible`. A valid Text
/// value type types its field.
#[trace("FSpec-TC-280", "FSpec-FR-322-AC-44", "FR-056-AC-11")]
#[test]
fn a_field_typed_by_an_ill_bound_text_value_type_refuses_where_used() {
    let types = vec![
        text_value_type("Inverted", 5, 2, "nfc"),
        text_value_type("Folded", 0, 64, "casefold"),
        text_value_type("Slug", 0, 64, "nfc"),
    ];
    let document = note_document_with(
        types,
        &[
            ("alias", &identity("Inverted")),
            ("slug", &identity("Folded")),
            ("ok", &identity("Slug")),
        ],
    );
    assert!(assembled(&document, "").is_ok());
    for member in ["alias", "slug"] {
        assert_eq!(
            untyped(
                &document,
                &invariant(&format!("self.{member} = self.{member}"))
            ),
            expect("ConfigVersion", member, "Field.typeRef"),
            "{member}"
        );
    }
    assert!(assembled(&document, &invariant("self.ok = self.ok")).is_ok());
}

/// FSpec FR-322-AC-44 (FSL FR-056-AC-11, "the same outcomes hold for an
/// operation parameter and an operation result"): an operation whose
/// parameter is typed by `Folded` and one whose result is typed by `Inverted`
/// are admitted, and a call of each refuses `ill_typed`/`operator-ineligible`
/// naming `Operation.params[0].typeRef` and `Operation.returns.typeRef`.
#[trace("FSpec-TC-280", "FSpec-FR-322-AC-44", "FR-056-AC-11")]
#[test]
fn an_operation_typed_by_an_ill_bound_text_value_type_refuses_at_the_call() {
    let types = vec![
        text_value_type("Inverted", 5, 2, "nfc"),
        text_value_type("Folded", 0, 64, "casefold"),
    ];
    let mut value: Value =
        serde_json::from_slice(&note_document_with(types, &[])).expect("fixture JSON");
    let owner = value["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .find(|ty| ty["identity"] == identity("ConfigVersion"))
        .expect("ConfigVersion");
    let param = operation_parameter("fold", "tag", &identity("Folded"));
    let fold = operation("fold", json!([param]), None, empty_frame());
    let invert = operation(
        "invert",
        json!([]),
        Some(&identity("Inverted")),
        empty_frame(),
    );
    owner["operations"]
        .as_array_mut()
        .expect("operations")
        .extend([fold, invert]);
    let document = serde_json::to_vec(&value).expect("fixture encoding");
    assert!(assembled(&document, "").is_ok());
    assert_eq!(
        untyped(&document, &invariant("self.fold(self.count) = 1")),
        expect("ConfigVersion", "fold", "Operation.params[0].typeRef")
    );
    assert_eq!(
        untyped(&document, &invariant("self.invert() = self.invert()")),
        expect("ConfigVersion", "invert", "Operation.returns.typeRef")
    );
}

/// FR-505-AC-6 (TC-1300): adding a bounded `Ratio` to the package, typing a
/// field by it, leaves every other declaration's node identity unchanged:
/// the object types' keys and every other scalar's resolved type.
#[trace("TC-1300", "FR-505-AC-6")]
#[test]
fn adding_a_ratio_leaves_every_other_declaration_identity_unchanged() {
    let raw = identity("Raw");
    let ratio = identity("Ratio");
    let keys = |document: &[u8]| {
        let declarations = crate::model_operations::admit_and_assemble_with_profiles(
            document,
            HEADER,
            "function keep using v(): Boolean pure { true }",
        )
        .unwrap_or_else(|refusal| panic!("assembly admits: {refusal:?}"));
        let objects = declarations
            .types
            .object_types()
            .map(|declaration| (declaration.name().to_owned(), declaration.key()))
            .collect::<Vec<_>>();
        let scalars = declarations
            .aliases
            .iter()
            .filter(|(name, _)| !name.ends_with("::Ratio"))
            .map(|(name, value_type)| (name.clone(), crate::kernel::type_copy(value_type)))
            .collect::<Vec<_>>();
        let has_ratio = declarations
            .aliases
            .iter()
            .any(|(name, _)| name.ends_with("::Ratio"));
        (objects, scalars, has_ratio)
    };
    let without = note_document_with(
        vec![rational_value_type("Raw", Vec::new())],
        &[("raw", &raw)],
    );
    let bounded = |keyword: &str, value: i64| {
        json!({
            "identity": identity(&format!("Ratio/{keyword}")), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": ratio,
            "diagnosticCode": format!("rational.{keyword}"),
            "origin": {"generated": {
                "generatorIdentity": identity("Ratio"), "generatorVersion": "1.0.0",
                "inputIdentities": [identity("Ratio")]}},
        })
    };
    let with = note_document_with(
        vec![
            rational_value_type("Raw", Vec::new()),
            rational_value_type(
                "Ratio",
                vec![
                    bounded("minNumerator", -3),
                    bounded("maxNumerator", 7),
                    bounded("minDenominator", 1),
                    bounded("maxDenominator", 12),
                ],
            ),
        ],
        &[("raw", &raw), ("ratioed", &ratio)],
    );
    let (objects_without, scalars_without, ratio_without) = keys(&without);
    let (objects_with, scalars_with, ratio_with) = keys(&with);
    assert!(!ratio_without && ratio_with, "only `with` declares Ratio");
    assert!(!objects_without.is_empty() && !scalars_without.is_empty());
    assert_eq!(objects_without, objects_with);
    assert_eq!(scalars_without, scalars_with);
}

/// FR-056-AC-43 (TC-897 step 8): a clause naming a parameter of its operation
/// that has no checked type reaches an untyped member: it refuses
/// `ill_typed`/`operator-ineligible` naming the operation and
/// `Operation.params[0].typeRef`, not a missing name; a clause over an
/// operation whose untyped slot is only its result is admitted.
#[trace("TC-897")]
#[test]
fn a_clause_naming_an_untyped_parameter_refuses_operator_ineligible() {
    let document = note_document();
    assert_eq!(
        untyped(
            &document,
            "pre P using v on Config::ConfigVersion::adjust { qty = qty }\n"
        ),
        expect("ConfigVersion", "adjust", "Operation.params[0].typeRef")
    );
    // A postcondition and a conjunction naming it refuse the same way.
    for clause in [
        "post P using v on Config::ConfigVersion::adjust { qty = qty }\n",
        "pre P using v on Config::ConfigVersion::adjust { true and qty = qty }\n",
    ] {
        assert_eq!(
            untyped(&document, clause),
            expect("ConfigVersion", "adjust", "Operation.params[0].typeRef"),
            "{clause}"
        );
    }
    assert!(assembled(
        &document,
        "post P using v on Config::ConfigVersion::peek { true }\n"
    )
    .is_ok());
}
