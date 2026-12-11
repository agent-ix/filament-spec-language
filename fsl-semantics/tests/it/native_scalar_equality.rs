// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unit-language `=` and `!=` on native `String`, `UUID` and `Timestamp`:
//! type-name resolution (FR-091), typing (FR-056) and lowering (FR-093).
//!
//! Every assertion compares typed codes, causes, locations and operation
//! identities, never message text.

use filament_exact::IllTypedCause;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::ExpressionOwner as Origin;
use fsl_forms::build_unit;
use fsl_foundation::{SourceIdentity, Span};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    ApplicationTerm, AssemblyCause, BodyTerm, CheckCause, PackageDeclarations,
    SemanticCheckRefusal, SemanticNode,
};
use fsl_semantics::model::intake::SelectedModels;
use ix_trace_rs::trace;

use crate::model_operations::{admit_and_assemble_with_body, tc465_document};

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                      profile v = \"filament.value.complete/v1\";\n";

fn parse(
    declarations: &str,
) -> (
    String,
    fsl_forms::ParsedUnit,
    fsl_foundation::source::provenance::RawSourceRef,
) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("test", "native-eq"),
        "native-eq.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    (text, unit, parsed.source().reference().clone())
}

fn assemble(
    declarations: &str,
) -> Result<PackageDeclarations, fsl_semantics::check::AssemblyRefusal> {
    let (_, unit, source) = parse(declarations);
    PackageDeclarations::assemble(
        source,
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    )
}

fn check(declarations: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    assemble(declarations)
        .unwrap_or_else(|refusal| panic!("assembly succeeds: {refusal:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
}

fn nodes(graph: &SourceCheckedGraph) -> Vec<&SemanticNode> {
    graph.semantic_graph().nodes().collect()
}

/// The application of every node whose body is one.
fn applications<'a>(all: &[&'a SemanticNode]) -> Vec<&'a ApplicationTerm> {
    all.iter()
        .filter_map(|node| match node.body() {
            BodyTerm::Application(term) => Some(term),
            _ => None,
        })
        .collect()
}

const EVENT: &str = "record Event { id: UUID; moment: Timestamp; label: String; }\n";

/// The single refusal of `declarations`, located in the body of `function`
/// at its root expression (the comparison).
fn refused_at_comparison(declarations: &str, function: &str, cause: IllTypedCause) {
    let refusals = check(declarations).expect_err("the unit does not check");
    assert_eq!(refusals.len(), 1, "{declarations}: {refusals:?}");
    assert!(
        matches!(refusals[0].cause.as_ref(), CheckCause::IllTyped(found) if found == &(cause)),
        "{declarations}"
    );
    assert!(
        matches!(&refusals[0].location.origin,
            Origin::Body { function: found, .. } if found == function),
        "{declarations}: {:?}",
        refusals[0].location
    );
    assert!(refusals[0].location.path().is_empty(), "{declarations}");
}

/// The refusal of an explicit equality conversion, located at the converted
/// left operand.
fn refused_at_equality_conversion(declarations: &str) {
    let refusals = match check(declarations) {
        Err(refusals) => refusals,
        Ok(_) => panic!("{declarations}: the equality conversion must be refused"),
    };
    assert_eq!(refusals.len(), 1, "{declarations}: {refusals:?}");
    // The checker keeps the operand types of the refused equality (QSL-2176);
    // the refusal is still `ill_typed` with the cause `type-mismatch`.
    assert!(
        matches!(
            refusals[0].cause.as_ref(),
            CheckCause::OperandTypeMismatch {
                operator: fsl_forms::BinaryOperator::Equal,
                left_type,
                right_type,
            } if matches!(**left_type, filament_exact::ValueType::Int(_))
                && matches!(**right_type, filament_exact::ValueType::Float(_))
        ),
        "{declarations}: {:?}",
        refusals[0].cause
    );
    assert_eq!(
        refusals[0].cause.code(),
        fsl_foundation::diagnostic::Code::IllTyped
    );
    assert_eq!(refusals[0].cause.cause(), Some("type-mismatch"));
    assert!(
        matches!(&refusals[0].location.origin,
            Origin::Body { function, .. } if function == "bad"),
        "{declarations}: {:?}",
        refusals[0].location
    );
    assert_eq!(refusals[0].location.path(), vec![0], "{declarations}");
}

/// TC-1028 step 1, FR-091-AC-40: `String`, `UUID` and `Timestamp` name the
/// native types as parameter types with no `using` selection or domain
/// package, and the six comparison functions check.
#[trace("FR-091-AC-40", "TC-1028")]
#[test]
fn the_six_native_comparison_functions_check() {
    check(
        "function eqs using v(a: String, b: String): Boolean pure { a = b }\n\
         function nes using v(a: String, b: String): Boolean pure { a != b }\n\
         function equ using v(a: UUID, b: UUID): Boolean pure { a = b }\n\
         function neu using v(a: UUID, b: UUID): Boolean pure { a != b }\n\
         function eqt using v(a: Timestamp, b: Timestamp): Boolean pure { a = b }\n\
         function net using v(a: Timestamp, b: Timestamp): Boolean pure { a != b }",
    )
    .expect("every native comparison checks");
}

/// FR-091-AC-40: a native name resolves as the result and as an alias target,
/// not only as a parameter.
#[trace("FR-091-AC-40", "TC-1028")]
#[test]
fn native_names_resolve_as_results_and_alias_targets() {
    let declarations = assemble(
        "type Stamp = Timestamp;\n\
         function f using v(a: String, b: UUID, c: Timestamp): Timestamp pure { c }",
    )
    .expect("the assembler builds the declarations");
    assert_eq!(
        declarations.aliases,
        [("Stamp".to_owned(), filament_exact::ValueType::Timestamp)]
    );
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the unit checks");
}

/// TC-1028 step 3, FR-093-AC-28: each comparison lowers to exactly one
/// `filament.op.<family>.<eq|ne>` expression, with no law, mode, member or
/// leaves, and no `filament.op.text.*` node.
#[trace("FR-093-AC-28", "TC-1028")]
#[test]
fn each_native_comparison_lowers_to_its_native_equality_identity() {
    let graph = check(
        "function eqs using v(a: String, b: String): Boolean pure { a = b }\n\
         function nes using v(a: String, b: String): Boolean pure { a != b }\n\
         function equ using v(a: UUID, b: UUID): Boolean pure { a = b }\n\
         function neu using v(a: UUID, b: UUID): Boolean pure { a != b }\n\
         function eqt using v(a: Timestamp, b: Timestamp): Boolean pure { a = b }\n\
         function net using v(a: Timestamp, b: Timestamp): Boolean pure { a != b }",
    )
    .expect("every native comparison checks");
    let all = applications(&nodes(&graph));
    for identity in [
        "filament.op.string.eq",
        "filament.op.string.ne",
        "filament.op.uuid.eq",
        "filament.op.uuid.ne",
        "filament.op.timestamp.eq",
        "filament.op.timestamp.ne",
    ] {
        let found: Vec<&&ApplicationTerm> = all
            .iter()
            .filter(|term| term.operation.identity() == identity)
            .collect();
        assert_eq!(found.len(), 1, "{identity} is one node");
        let operation = &found[0].operation;
        assert!(operation.laws().is_empty(), "{identity} laws");
        assert!(operation.leaves().is_empty(), "{identity} leaves");
        assert!(operation.member().is_none(), "{identity} member");
        assert!(operation.mode().is_none(), "{identity} mode");
        assert_eq!(found[0].arguments.len(), 2, "{identity} is binary");
    }
    assert!(
        all.iter()
            .all(|term| !term.operation.identity().starts_with("filament.op.text.")),
        "no text-profile equality is selected"
    );
}

/// TC-1028 R1 to R5, FR-056-AC-36, FR-093-AC-28: unlike operand types refuse
/// `ill_typed`/`type-mismatch` at the comparison.
#[trace("FR-056-AC-36", "FR-093-AC-28", "TC-1028")]
#[test]
fn unlike_operand_types_refuse_type_mismatch_at_the_comparison() {
    for (parameters, body) in [
        ("a: String, b: UUID", "a = b"),
        ("a: UUID, b: Timestamp", "a = b"),
        ("a: String, b: Timestamp", "a != b"),
        ("a: Timestamp, b: Integer", "a = b"),
        ("a: UUID, b: Integer", "a != b"),
    ] {
        refused_at_comparison(
            &format!("function bad using v({parameters}): Boolean pure {{ {body} }}"),
            "bad",
            IllTypedCause::TypeMismatch,
        );
    }
}

/// FSpec FR-149-AC-22: unlike `String` and `Text` operands are different types.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-22")]
#[test]
fn string_equals_text_refuses_with_the_specified_cause() {
    for (parameters, body) in [
        ("a: String, b: Text[0, 8; nfc]", "a = b"),
        ("a: Text[0, 8; nfc], b: String", "a = b"),
    ] {
        refused_at_comparison(
            &format!("function bad using v({parameters}): Boolean pure {{ {body} }}"),
            "bad",
            IllTypedCause::TypeMismatch,
        );
    }
}

/// FSpec FR-149-AC-10: a float conversion written directly as an equality
/// operand is outside the closed equality-conversion table, whether both
/// sides use it or only one side does.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-10")]
#[test]
fn two_float_conversions_under_equality_refuse_type_mismatch() {
    refused_at_equality_conversion(
        "function bad using v(a: Int[0, 1]): Boolean pure { convert<Float64[nearest-even]>(a) = convert<Float64[nearest-even]>(a) }",
    );
}

/// FSpec FR-149-AC-10: a conversion on only one equality operand is also
/// outside the closed equality-conversion table.
#[trace("FSpec-TC-194", "FSpec-FR-149-AC-10")]
#[test]
fn one_float_conversion_under_equality_refuses_type_mismatch() {
    refused_at_equality_conversion(
        "function bad using v(a: Int[0, 1], b: Float64[nearest-even]): Boolean pure { convert<Float64[nearest-even]>(a) = b }",
    );
}

/// TC-1028 R6, FR-056-AC-36 (FSpec FR-149-AC-16): ordering over two operands
/// of one native type refuses `ill_typed`/`operator-ineligible` at check time,
/// so no package exists to evaluate and no charge can precede the refusal.
#[trace("FR-056-AC-36", "TC-1028", "FSpec-TC-194", "FSpec-FR-149-AC-16")]
#[test]
fn ordering_over_native_scalars_refuses_operator_ineligible() {
    for native in ["String", "UUID", "Timestamp"] {
        for operator in ["<", "<=", ">", ">="] {
            refused_at_comparison(
                &format!(
                    "function bad using v(a: {native}, b: {native}): Boolean pure {{ a {operator} b }}"
                ),
                "bad",
                IllTypedCause::OperatorIneligible,
            );
        }
    }
}

/// TC-1028 R7: a `UUID` against a `Reference<T>` refuses
/// `ill_typed`/`type-mismatch`.
#[trace("FR-056-AC-36", "TC-1028")]
#[test]
fn a_uuid_against_a_reference_refuses_type_mismatch() {
    let declarations = admit_and_assemble_with_body(
        &tc465_document(),
        "function bad using v(a: UUID, b: Reference<Config::ConfigVersion>): Boolean pure { a = b }",
    )
    .expect("the unit assembles");
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the unit does not check");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert!(
        matches!(refusals[0].cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::TypeMismatch))
    );
    assert!(refusals[0].location.path().is_empty());
}

/// TC-1231 R14: a `Bytes` against a `Reference<T>` refuses
/// `ill_typed`/`type-mismatch`.
#[trace("FR-056-AC-36", "TC-1231")]
#[test]
fn bytes_against_a_reference_refuses_type_mismatch() {
    let declarations = admit_and_assemble_with_body(
        &tc465_document(),
        "function bad using v(a: Bytes, b: Reference<Config::ConfigVersion>): Boolean pure { a = b }",
    )
    .expect("the unit assembles");
    let refusals = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect_err("the unit does not check");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert!(
        matches!(refusals[0].cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::TypeMismatch))
    );
}

/// FSpec FR-143-AC-11 (the "no other source" clause): a `String`, `Integer`,
/// `UUID` or `Timestamp` is no source of a `Reference<T>`, so each against a
/// reference, on either side, refuses `ill_typed`/`type-mismatch`.
#[trace("FSpec-TC-188", "FSpec-FR-143-AC-11")]
#[test]
fn no_other_kind_is_a_source_of_a_reference() {
    for other in ["String", "Integer", "UUID", "Timestamp"] {
        for comparison in ["a = b", "b = a"] {
            let declarations = admit_and_assemble_with_body(
                &tc465_document(),
                &format!(
                    "function bad using v(a: {other}, b: Reference<Config::ConfigVersion>): Boolean pure {{ {comparison} }}"
                ),
            )
            .expect("the unit assembles");
            let refusals = declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &crate::reward_evaluator::ZeroRewardEvaluator,
                )
                .expect_err("the unit does not check");
            let causes: Vec<_> = refusals
                .iter()
                .map(|refusal| refusal.cause.as_ref())
                .collect();
            assert!(
                matches!(
                    causes.as_slice(),
                    [CheckCause::IllTyped(IllTypedCause::TypeMismatch)]
                ),
                "{other}: {comparison}"
            );
        }
    }
}

/// TC-1028 step 5 F1 to F7: a field read, a call result and a `let` binding
/// are comparison operands; a `Timestamp` field against a `UUID` field
/// refuses.
#[trace("FR-056-AC-36", "TC-1028")]
#[test]
fn field_call_result_and_let_operands_compare_and_a_mixed_pair_refuses() {
    let declarations = format!(
        "{EVENT}\
         function ft using v(x: Event, y: Event): Boolean pure {{ x.moment = y.moment }}\n\
         function fu using v(x: Event, y: Event): Boolean pure {{ x.id != y.id }}\n\
         function fs using v(x: Event, y: Event): Boolean pure {{ x.label = y.label }}\n\
         function stamp using v(e: Event): Timestamp pure {{ e.moment }}\n\
         function fc using v(x: Event, y: Event): Boolean pure {{ stamp(x) = stamp(y) }}\n\
         function fl using v(x: Event, y: Event): Boolean pure {{ let p = x.id in let q = y.id in p = q }}"
    );
    check(&declarations).expect("F1 to F6 check");
    refused_at_comparison(
        &format!(
            "{EVENT}function fm using v(x: Event, y: Event): Boolean pure {{ x.moment = y.id }}"
        ),
        "fm",
        IllTypedCause::TypeMismatch,
    );
}

/// TC-1028 step 4, FR-091-AC-40: a unit that declares `record UUID` and uses
/// `UUID` as a type refuses `ambiguous_declaration`/`ambiguous-name`, naming
/// the use, the record's span and the native candidate with no span.
#[trace("FR-091-AC-40", "TC-1028")]
#[test]
fn a_declared_form_named_like_a_native_type_makes_the_use_ambiguous() {
    let declarations = "record UUID { x: Integer; }\n\
                        function f using v(a: UUID): Boolean pure { true }";
    let (text, _, _) = parse(declarations);
    let span_of = |needle: &str, nth: usize| {
        let start = text.match_indices(needle).nth(nth).expect("present").0;
        Span {
            start,
            end: start + needle.len(),
        }
    };
    let record = span_of("UUID", 0);
    let used = span_of("UUID", 1);
    let refusal = assemble(declarations).expect_err("the use is ambiguous");
    let [error] = refusal.errors() else {
        panic!("one error: {refusal:?}");
    };
    assert_eq!(error.span, used);
    assert_eq!(
        error.cause,
        AssemblyCause::AmbiguousTypeName {
            name: "UUID".to_owned(),
            candidates: vec![record],
            native: true,
        }
    );
    let catalog = error.cause.catalog_code();
    assert_eq!(
        (catalog.code(), catalog.cause()),
        ("ambiguous_declaration", "ambiguous-name")
    );
}

/// FR-091: a declared form with a native name and no use of the name stays
/// admitted; only a use is ambiguous.
#[trace("FR-091-AC-40", "TC-1028")]
#[test]
fn a_declared_form_named_like_a_native_type_is_admitted_while_unused() {
    assemble("record UUID { x: Integer; }\nfunction f using v(a: Integer): Boolean pure { true }")
        .expect("no use, no ambiguity");
}

/// FR-091 "Unresolved type name": other unknown names still refuse as
/// unresolved; only the three native spellings are exempt.
#[trace("FR-091-AC-40", "TC-1028")]
#[test]
fn a_near_miss_of_a_native_name_stays_unresolved() {
    for name in ["Uuid", "string", "TimeStamp"] {
        let refusal = assemble(&format!(
            "function f using v(a: {name}): Boolean pure {{ true }}"
        ))
        .expect_err("not a native name");
        assert!(
            matches!(
                refusal.errors(),
                [error] if error.cause == AssemblyCause::UnresolvedTypeName { name: name.to_owned() }
            ),
            "{name}: {refusal:?}"
        );
    }
}

/// The four native equality functions of FR-091-AC-77, written as the unit
/// gives them.
const NATIVE_EQUALITY: &str = "function equal0 using v(a: UUID, b: UUID): Boolean pure { a = b }\n\
     function equal1 using v(a: Timestamp, b: Timestamp): Boolean pure { a = b }\n\
     function equal2 using v(a: Bytes, b: Bytes): Boolean pure { a = b }\n\
     function equal3 using v(a: JsonObject, b: JsonObject): Boolean pure { a = b }";

/// FR-091-AC-77: `Bytes` and `JsonObject` name the native types in parameter
/// and alias positions with no domain package, so the four native equality
/// functions assemble with no `UnresolvedTypeName` and check.
#[trace("FR-091-AC-77", "TC-1028")]
#[test]
fn bytes_and_json_object_name_their_native_types() {
    let declarations = assemble(&format!(
        "type B = Bytes;\ntype J = JsonObject;\n{NATIVE_EQUALITY}\n\
         function r using v(a: Bytes): Bytes pure {{ a }}"
    ))
    .expect("every native type name resolves");
    assert_eq!(
        declarations.aliases,
        [
            ("B".to_owned(), filament_exact::ValueType::Bytes),
            ("J".to_owned(), filament_exact::ValueType::JsonObject),
        ]
    );
    let graph = declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("the four native comparisons check");
    let identities: Vec<&str> = applications(&nodes(&graph))
        .iter()
        .map(|term| term.operation.identity())
        .collect();
    for identity in [
        "filament.op.uuid.eq",
        "filament.op.timestamp.eq",
        "filament.op.bytes.eq",
        "filament.op.json_object.eq",
    ] {
        assert_eq!(
            identities
                .iter()
                .filter(|found| **found == identity)
                .count(),
            1,
            "{identity}: {identities:?}"
        );
    }
}

/// FR-091-AC-77 (FSpec FR-149): a `Bytes` against a `JsonObject` refuses
/// `ill_typed`/`type-mismatch` at the comparison.
#[trace("FR-091-AC-77", "TC-1028")]
#[test]
fn bytes_against_json_object_refuses_type_mismatch() {
    refused_at_comparison(
        "function g using v(a: Bytes, b: JsonObject): Boolean pure { a = b }",
        "g",
        IllTypedCause::TypeMismatch,
    );
}

/// FR-091-AC-77: a unit declaring `record Bytes` and using `Bytes` as a type
/// refuses `ambiguous_declaration`/`ambiguous-name`, naming the use, the
/// record's span and the native candidate with no span.
#[trace("FR-091-AC-77", "TC-1028")]
#[test]
fn a_declared_bytes_record_makes_the_native_name_ambiguous() {
    let declarations = "record Bytes { x: Integer; }\n\
                        function f using v(a: Bytes): Boolean pure { true }";
    let (text, _, _) = parse(declarations);
    let span_of = |nth: usize| {
        let start = text.match_indices("Bytes").nth(nth).expect("present").0;
        Span {
            start,
            end: start + "Bytes".len(),
        }
    };
    let refusal = assemble(declarations).expect_err("the use is ambiguous");
    let [error] = refusal.errors() else {
        panic!("one error: {refusal:?}");
    };
    assert_eq!(error.span, span_of(1));
    assert_eq!(
        error.cause,
        AssemblyCause::AmbiguousTypeName {
            name: "Bytes".to_owned(),
            candidates: vec![span_of(0)],
            native: true,
        }
    );
    let catalog = error.cause.catalog_code();
    assert_eq!(
        (catalog.code(), catalog.cause()),
        ("ambiguous_declaration", "ambiguous-name")
    );
}

/// FR-495-AC-24: an equality between two integer division applications of
/// different proved ranges checks, both operands being the builtin `Integer`
/// the applications lower at.
#[trace("FR-495-AC-24", "TC-2873")]
#[test]
fn integer_division_equality_ignores_the_checked_interval_of_either_operand() {
    for body in [
        "n mod 3 = n mod 2",
        "n mod 3 != n mod 2",
        "n div 2 = n mod 3",
        "(if c then n mod 3 else n mod 2) = n mod 2",
        "(if c then n mod 3 else 0) = n mod 2",
        "let r = n mod 3 in r = n mod 2",
        "(let r = n mod 3 in r) = n mod 2",
        "(case u { Circle(r): n mod 3; Blank: 0; }) = n mod 2",
    ] {
        let declarations = format!(
            "profile d = \"filament.value.integer-division.euclidean/v1\";\n\
             union Mark {{ Circle(Integer), Blank }}\n\
             function f using v(n: Int[0, 100], c: Boolean, u: Mark): Boolean pure {{ {body} }}"
        );
        if let Err(refusals) = check(&declarations) {
            panic!("{body} checks, got {refusals:?}");
        }
    }
}

/// FR-495-AC-24: the division operand is an integer, so an equality of it
/// with an enum still refuses `ill_typed`/`type-mismatch`.
#[trace("FR-495-AC-24", "TC-2873")]
#[test]
fn integer_division_equality_against_an_enum_still_refuses() {
    let declarations = "enum Color { Red, Green }\n\
        function f using v(n: Int[0, 100], k: Color): Boolean pure { n mod 3 = k }";
    let refusals = check(declarations).expect_err("an integer is not an enum");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].cause.cause(), Some("type-mismatch"));
}
