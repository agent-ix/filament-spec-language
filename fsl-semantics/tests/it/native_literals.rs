// SPDX-License-Identifier: AGPL-3.0-or-later
//! `String`, `UUID` and `Timestamp` literals in the unit language: typing
//! (FR-091, FR-056) and lowering (FR-093).
//!
//! Every assertion compares typed causes, codes, locations and node fields,
//! never message text.

use filament_exact::IllTypedCause;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::ExpressionOwner as Origin;
use fsl_forms::build_unit;
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{
    ApplicationTerm, BindingValue, BodyTerm, CheckCause, I128Limit, IntegerOutsideI128,
    IntegerSite, LawRole, LeafTerm, LiteralValue, MemberTerm, NodeTag, OperationMode,
    SemanticCheckRefusal, SemanticNode,
};
use fsl_semantics::model::intake::SelectedModels;
use ix_trace_rs::trace;

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                      profile v = \"filament.value.complete/v1\";\n";

const U1: &str = "00112233-4455-6677-8899-aabbccddeeff";
const U2: &str = "00112233-4455-6677-8899-aabbccddeefe";
const MIN: &str = "170141183460469231731687303715884105728";
const MAX: &str = "170141183460469231731687303715884105727";

fn check(declarations: &str) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>> {
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "literals"),
        "literals.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    crate::kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    )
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

/// The kind name and printed value of a literal node, or `None` for any other node.
fn literal_of(node: &SemanticNode) -> Option<(&'static str, String)> {
    let BodyTerm::Leaf(LeafTerm::Literal { value, .. }) = node.body() else {
        return None;
    };
    match value {
        LiteralValue::String(text) => Some(("string", text.clone())),
        LiteralValue::Text(text) => Some(("text", text.clone())),
        LiteralValue::Uuid(uuid) => Some(("uuid", uuid.to_string())),
        LiteralValue::Timestamp(stamp) => Some(("timestamp", stamp.to_string())),
        _ => None,
    }
}

/// The one refusal of `declarations`.
fn refused(declarations: &str) -> SemanticCheckRefusal {
    let mut refusals = check(declarations).expect_err("the unit does not check");
    assert_eq!(refusals.len(), 1, "{declarations}: {refusals:?}");
    refusals.remove(0)
}

/// The literal nodes of `all` with `kind`, as `(node, printed value)`.
fn literals<'a>(all: &[&'a SemanticNode], kind: &str) -> Vec<(&'a SemanticNode, String)> {
    all.iter()
        .filter_map(|node| {
            let (found, value) = literal_of(node)?;
            (found == kind).then_some((*node, value))
        })
        .collect()
}

/// The name of the parameter referenced by an operation argument.
fn referenced_parameter_name(graph: &SourceCheckedGraph, argument: &MemberTerm) -> String {
    let MemberTerm::Leaf(LeafTerm::Reference { target }) = argument else {
        panic!("the operation argument is a reference: {argument:?}");
    };
    let parameter = graph
        .semantic_graph()
        .node(target.admitted().expect("admitted reference").clone())
        .expect("the parameter node exists");
    assert_eq!(parameter.semantic_form(), "parameter");
    let BodyTerm::Aggregate(body) = parameter.body() else {
        panic!("the parameter has aggregate form: {parameter:?}");
    };
    let Some(MemberTerm::Binding(binding)) = body.members.first() else {
        panic!("the parameter begins with its name: {parameter:?}");
    };
    let BindingValue::Leaf(LeafTerm::Literal {
        value: LiteralValue::Text(name),
        ..
    }) = &binding.value
    else {
        panic!("the parameter name is text: {parameter:?}");
    };
    name.clone()
}

/// FR-091-AC-41, FR-093-AC-29, TC-1052 steps 1 and 5: each literal lowers to
/// one `value`/`literal` node of the stated kind and value; equal literals
/// share a node and `Timestamp(-0)` is `Timestamp(0)`.
#[trace("FR-091-AC-41", "FR-093-AC-29", "TC-1052")]
#[test]
fn each_literal_lowers_to_one_literal_node_of_its_kind() {
    let graph = check(&format!(
        "function s1 using v(): String pure {{ \"a\\u00e9\" }}\n\
         function s2 using v(): String pure {{ \"abc\" }}\n\
         function s3 using v(): String pure {{ \"abc\" }}\n\
         function u1 using v(): UUID pure {{ UUID(\"{U1}\") }}\n\
         function t1 using v(): Timestamp pure {{ Timestamp(-5) }}\n\
         function t2 using v(): Timestamp pure {{ Timestamp(0) }}\n\
         function t3 using v(): Timestamp pure {{ Timestamp(-0) }}\n\
         function t4 using v(): Timestamp pure {{ Timestamp(-{MIN}) }}\n\
         function t5 using v(): Timestamp pure {{ Timestamp({MAX}) }}"
    ))
    .expect("every literal checks");
    let all = nodes(&graph);
    let values = |kind: &str| -> Vec<String> {
        let mut found: Vec<String> = literals(&all, kind)
            .into_iter()
            .map(|(_, value)| value)
            .collect();
        found.sort();
        found
    };
    assert_eq!(values("string"), ["abc", "a\u{e9}"]);
    assert_eq!(values("uuid"), [U1]);
    assert_eq!(
        values("timestamp"),
        [
            format!("-{MIN}"),
            "-5".to_owned(),
            "0".to_owned(),
            MAX.to_owned()
        ]
    );
    for kind in ["string", "uuid", "timestamp"] {
        for (node, _) in literals(&all, kind) {
            assert_eq!(node.node_tag(), NodeTag::Value, "{kind}");
            assert_eq!(node.semantic_form(), "literal", "{kind}");
        }
    }
}

/// FR-093-AC-29, TC-1052 step 5: a literal is the second argument of the
/// native equality node.
#[trace("FR-093-AC-29", "TC-1052")]
#[test]
fn a_literal_comparison_lowers_to_the_native_equality_with_the_literal_node() {
    let graph = check(&format!(
        "function e2 using v(a: String): Boolean pure {{ a = \"abc\" }}\n\
         function e3 using v(a: UUID): Boolean pure {{ a != UUID(\"{U1}\") }}\n\
         function e4 using v(a: Timestamp): Boolean pure {{ a = Timestamp(5) }}"
    ))
    .expect("the comparisons check");
    let all = nodes(&graph);
    for (identity, kind) in [
        ("filament.op.string.eq", "string"),
        ("filament.op.uuid.ne", "uuid"),
        ("filament.op.timestamp.eq", "timestamp"),
    ] {
        let found: Vec<&ApplicationTerm> = all
            .iter()
            .filter_map(|node| match node.body() {
                BodyTerm::Application(term) if term.operation.identity() == identity => Some(term),
                _ => None,
            })
            .collect();
        assert_eq!(found.len(), 1, "{identity}");
        let operation = &found[0].operation;
        assert!(operation.laws().is_empty(), "{identity}");
        assert!(operation.leaves().is_empty(), "{identity}");
        let arguments = &found[0].arguments;
        assert_eq!(arguments.len(), 2, "{identity}");
        let literal = literals(&all, kind)[0].0.key();
        let MemberTerm::Leaf(LeafTerm::Reference { target }) = &arguments[1] else {
            panic!("{identity}: the second argument is a reference");
        };
        assert_eq!(
            target.admitted(),
            Some(&literal),
            "{identity}: the literal's node is the second argument"
        );
    }
}

/// FR-091-AC-41, FR-056-AC-40, TC-1052 step 4: literals compare in call
/// arguments, `let` bindings and field reads.
#[trace("FR-056-AC-40", "TC-1052")]
#[test]
fn literals_compare_in_arguments_bindings_and_field_reads() {
    check(&format!(
        "record R {{ label: String; }}\n\
         function same using v(a: String, b: String): Boolean pure {{ a = b }}\n\
         function viaCall using v(): Boolean pure {{ same(\"a\", \"a\") }}\n\
         function viaLet using v(): Boolean pure {{ let x = \"a\" in x = \"a\" }}\n\
         function viaField using v(x: R): Boolean pure {{ x.label = \"a\" }}\n\
         function lits using v(): Boolean pure {{ \"\\u00e9\" = \"e\\u0301\" }}\n\
         function stamps using v(): Boolean pure {{ Timestamp(0) = Timestamp(-0) }}\n\
         function ids using v(u: UUID): Boolean pure {{ u != UUID(\"{U2}\") }}"
    ))
    .expect("every literal comparison checks");
}

/// FR-091-AC-43, TC-1052 step 3: a non-canonical UUID text refuses
/// `MalformedUuidLiteral`, naming the argument, at the call.
#[trace("FR-091-AC-43", "TC-1052")]
#[test]
fn a_non_canonical_uuid_literal_refuses_with_its_argument() {
    for text in [
        "00112233-4455-6677-8899-AABBCCDDEEFF",
        "00112233445566778899aabbccddeeff",
        "{00112233-4455-6677-8899-aabbccddeeff}",
        "urn:uuid:00112233-4455-6677-8899-aabbccddeeff",
        "00112233-4455-6677-8899-aabbccddeef",
        "00112233-4455-6677-8899-aabbccddeefg",
        "",
    ] {
        let refusal = refused(&format!(
            "function f using v(): UUID pure {{ UUID(\"{text}\") }}"
        ));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::MalformedUuidLiteral { argument: found_argument } if found_argument == &(text.to_owned())),
            "{text:?}"
        );
        assert_eq!(
            (refusal.cause.code().as_str(), refusal.cause.cause()),
            ("ill_typed", Some("type-mismatch"))
        );
        assert!(
            matches!(&refusal.location.origin, Origin::Body { function, .. } if function == "f")
        );
        assert!(refusal.location.path().is_empty(), "at the call");
    }
}

/// FR-091-AC-43, TC-1052 step 3: a count outside `i128` is the argument
/// literal's `IntegerOutsideI128`; the negated one names the positive
/// literal and the `i128::MAX` limit; the in-range maximum checks.
#[trace("FR-091-AC-43", "TC-1052")]
#[test]
fn a_timestamp_outside_i128_refuses_as_the_integer_literal() {
    let too_high = "170141183460469231731687303715884105728";
    let refusal = refused(&format!(
        "function f using v(): Timestamp pure {{ Timestamp({too_high}) }}"
    ));
    assert!(
        matches!(refusal.cause.as_ref(), CheckCause::IntegerOutsideI128(found) if found == &(IntegerOutsideI128 {
            site: IntegerSite::Literal,
            value: too_high.to_owned(),
            limit: I128Limit::Max,
        }))
    );
    assert_eq!(refusal.location.path(), [0]);
    let too_low = "170141183460469231731687303715884105729";
    let refusal = refused(&format!(
        "function f using v(): Timestamp pure {{ Timestamp(-{too_low}) }}"
    ));
    assert!(
        matches!(refusal.cause.as_ref(), CheckCause::IntegerOutsideI128(found) if found == &(IntegerOutsideI128 {
            site: IntegerSite::Literal,
            value: too_low.to_owned(),
            limit: I128Limit::Max,
        }))
    );
    assert_eq!(refusal.location.path(), [0, 0]);
    check(&format!(
        "function f using v(): Timestamp pure {{ Timestamp({MAX}) }}"
    ))
    .expect("the maximum checks");
}

/// FR-091-AC-42, TC-1052 step 2: an argument that is not the literal form,
/// or a wrong argument count, refuses `ill_typed`/`type-mismatch`, at the
/// argument or, for the count, at the call.
#[trace("FR-091-AC-42", "TC-1052")]
#[test]
fn a_call_that_is_not_the_literal_form_refuses_type_mismatch() {
    for (parameters, body, result, path) in [
        ("x: String", "UUID(x)", "UUID", vec![0]),
        ("", "UUID(5)", "UUID", vec![0]),
        ("x: Integer", "Timestamp(x)", "Timestamp", vec![0]),
        ("", "Timestamp(\"5\")", "Timestamp", vec![0]),
        ("", "Timestamp(1 + 2)", "Timestamp", vec![0]),
        ("", "Timestamp()", "Timestamp", vec![]),
        ("", "Timestamp(1, 2)", "Timestamp", vec![]),
        ("", "UUID()", "UUID", vec![]),
    ] {
        let refusal = refused(&format!(
            "function f using v({parameters}): {result} pure {{ {body} }}"
        ));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::TypeMismatch)),
            "{body}"
        );
        assert_eq!(refusal.location.path(), path, "{body}");
    }
}

/// FR-091-AC-42, TC-1052 step 2: a unit that declares `function UUID` and
/// uses `UUID("...")` refuses `ambiguous_declaration`/`ambiguous-name`,
/// naming the use and the function; a parameter named `timestamp` or `uuid`
/// stays valid.
#[trace("FR-091-AC-42", "TC-1052")]
#[test]
fn a_function_named_like_a_native_literal_makes_the_call_ambiguous() {
    let refusal = refused(&format!(
        "function UUID using v(): Boolean pure {{ true }}\n\
         function f using v(): UUID pure {{ UUID(\"{U1}\") }}"
    ));
    let CheckCause::AmbiguousName { name, loci } = refusal.cause.as_ref() else {
        panic!("ambiguous name: {:?}", refusal.cause);
    };
    assert_eq!(name, "UUID");
    assert_eq!(loci.len(), 2, "the use and the declaration");
    assert!(matches!(&loci[0].origin, Origin::Body { function, .. } if function == "f"));
    assert!(matches!(&loci[1].origin, Origin::Body { function, .. } if function == "UUID"));
    assert_eq!(
        (refusal.cause.code().as_str(), refusal.cause.cause()),
        ("ambiguous_declaration", Some("ambiguous-name"))
    );
    check(
        "function f using v(timestamp: Integer, uuid: Integer): Boolean pure { timestamp = uuid }",
    )
    .expect("the lowercase words are ordinary names");
}

/// FR-056-AC-41, TC-1052 step 4: a literal never changes type to fit its
/// slot, and the native types have no ordering.
#[trace("FR-056-AC-41", "TC-1052")]
#[test]
fn a_literal_never_adapts_to_a_slot_of_another_type() {
    for (parameters, result, body) in [
        ("x: Text[0, 8; nfc]", "Boolean", "x = \"abc\"".to_owned()),
        ("u: UUID", "Boolean", format!("u = \"{U1}\"")),
        ("x: String", "Boolean", format!("x = UUID(\"{U1}\")")),
        ("t: Timestamp", "Boolean", "t = 5".to_owned()),
        ("n: Integer", "Boolean", "n = Timestamp(5)".to_owned()),
        ("", "Timestamp", "5".to_owned()),
        ("", "String", format!("UUID(\"{U1}\")")),
        ("", "Text[0, 8; nfc]", "\"abc\"".to_owned()),
    ] {
        let refusal = refused(&format!(
            "function f using v({parameters}): {result} pure {{ {body} }}"
        ));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::TypeMismatch)),
            "{body}"
        );
    }
    for body in [
        "\"abc\" < \"abd\"".to_owned(),
        format!("UUID(\"{U1}\") <= UUID(\"{U2}\")"),
        "Timestamp(1) > Timestamp(2)".to_owned(),
    ] {
        let refusal = refused(&format!("function f using v(): Boolean pure {{ {body} }}"));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::OperatorIneligible)),
            "{body}"
        );
    }
}

/// FR-390-AC-24: native scalar members inside a record retain their exact
/// equality behavior, and native String/UUID/Timestamp values do not acquire
/// ordering operators through a protocol value profile.
#[trace("FR-390-AC-24")]
#[test]
fn native_scalars_reject_ordering() {
    for ty in ["String", "UUID", "Timestamp"] {
        for operator in ["<", "<=", ">", ">="] {
            let body = match ty {
                "String" => format!("\"a\" {operator} \"b\""),
                "UUID" => format!("UUID(\"{U1}\") {operator} UUID(\"{U2}\")"),
                "Timestamp" => format!("Timestamp(1) {operator} Timestamp(2)"),
                _ => unreachable!(),
            };
            let refusal = refused(&format!("function f using v(): Boolean pure {{ {body} }}"));
            assert!(
                matches!(refusal.cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::OperatorIneligible)),
                "{ty} rejects {operator}"
            );
        }
    }
}

/// QSL-1461, FR-056-AC-51 / FR-093-AC-50, TC-1052 steps 7–9: `Text("...")`
/// takes the `Text[..]` type from its position, retains the selected profile's
/// normalization, and can take that type from a typed equality peer.
#[trace("FR-056-AC-51", "FR-093-AC-50", "TC-1052")]
#[test]
fn text_literals_take_their_type_from_context_and_retain_under_its_profile() {
    let graph = check(
        "function a1 using v(): Text[0, 8; nfc] pure { Text(\"\\u00e9\") }\n\
         function a2 using v(): Text[0, 8; nfc] pure { Text(\"e\\u0301\") }\n\
         function a3 using v(): Text[0, 8; unicode-scalars] pure { Text(\"e\\u0301\") }\n\
         function eq using v(x: Text[0, 8; nfc]): Boolean pure { x = Text(\"e\\u0301\") }",
    )
    .expect("the explicit Text constructors have their positional types");
    let all = nodes(&graph);
    let mut values: Vec<String> = literals(&all, "text")
        .into_iter()
        .map(|(_, value)| value)
        .collect();
    values.sort();
    assert_eq!(values, ["e\u{301}", "\u{e9}"]);
    for (node, _) in literals(&all, "text") {
        assert_eq!(node.node_tag(), NodeTag::Value);
        assert_eq!(node.semantic_form(), "literal");
    }
}

/// QSL-1461, FR-091-AC-69: declaring `function Text` makes the explicit
/// constructor and declaration ambiguous, naming both the use and declaration.
#[trace("FR-091-AC-69", "TC-1052")]
#[test]
fn a_function_named_text_makes_the_constructor_call_ambiguous() {
    let refusal = refused(
        "function Text using v(): Boolean pure { true }\n\
         function f using v(): Text[0, 8; nfc] pure { Text(\"abc\") }",
    );
    let CheckCause::AmbiguousName { name, loci } = refusal.cause.as_ref() else {
        panic!("ambiguous name: {:?}", refusal.cause);
    };
    assert_eq!(name, "Text");
    assert_eq!(loci.len(), 2, "the use and the declaration");
    assert_eq!(
        (refusal.cause.code().as_str(), refusal.cause.cause()),
        ("ambiguous_declaration", Some("ambiguous-name"))
    );
}

/// QSL-1461, FR-091-AC-69: only the unqualified spelling is the native
/// constructor. A qualified `Z::Text`, `Z::UUID` or `Z::Timestamp` is an
/// ordinary name and refuses as one, identically for all three.
#[trace("FR-091-AC-69", "TC-1052")]
#[test]
fn a_qualified_constructor_name_is_an_ordinary_name() {
    let mut causes = Vec::new();
    for (result, body) in [
        ("Text[0, 8; nfc]", "Z::Text(\"a\")".to_owned()),
        ("UUID", format!("Z::UUID(\"{U1}\")")),
        ("Timestamp", "Z::Timestamp(5)".to_owned()),
    ] {
        let refusal = refused(&format!("function f using v(): {result} pure {{ {body} }}"));
        assert!(
            matches!(
                refusal.cause.as_ref(),
                CheckCause::MissingQualifiedName(_) | CheckCause::MissingName(_)
            ),
            "{body}: {:?}",
            refusal.cause
        );
        causes.push(std::mem::discriminant(refusal.cause.as_ref()));
    }
    assert!(causes.windows(2).all(|pair| pair[0] == pair[1]));
}

/// QSL-1461, FR-056-AC-51: under `binary-utf8` the length is the UTF-8 byte
/// count, so U+00E9 (two bytes) fills `Text[0, 2; binary-utf8]` and is
/// retained as written.
#[trace("FR-056-AC-51", "TC-1052")]
#[test]
fn a_two_byte_scalar_fits_a_two_byte_binary_text() {
    let graph = check("function f using v(): Text[0, 2; binary-utf8] pure { Text(\"\\u00e9\") }")
        .expect("two bytes fit the maximum of two");
    let all = nodes(&graph);
    let texts = literals(&all, "text");
    assert_eq!(texts.len(), 1);
    assert_eq!(texts[0].1, "\u{e9}");
}

/// QSL-1461, FR-093-AC-50, TC-1052 step 9: the literal's `semantic_type` is
/// its body `type`; the precomposed and decomposed spellings under `nfc`
/// lower to one node; `x = Text("é")` lowers to one text equality with the
/// `text_profile` law, the `nfc` mode and arguments `[ref(x), ref(literal)]`.
#[trace("FR-093-AC-50", "TC-1052")]
#[test]
fn text_literals_share_one_node_and_compare_by_the_profile_equality() {
    let graph = check(
        "function t1 using v(): Text[0, 8; nfc] pure { Text(\"e\\u0301\") }\n\
         function t2 using v(): Text[0, 8; nfc] pure { Text(\"\\u00e9\") }\n\
         function e3 using v(x: Text[0, 8; nfc]): Boolean pure { x = Text(\"\\u00e9\") }",
    )
    .expect("the unit checks");
    let all = nodes(&graph);
    let texts = literals(&all, "text");
    assert_eq!(texts.len(), 1, "both spellings lower to the same node");
    let (literal, value) = &texts[0];
    assert_eq!(value, "\u{e9}");
    let BodyTerm::Leaf(LeafTerm::Literal { ty, .. }) = literal.body() else {
        panic!("a literal body");
    };
    assert_eq!(
        ty.admitted(),
        literal.semantic_type().as_ref(),
        "semantic_type is the body type"
    );
    let equalities: Vec<&ApplicationTerm> = all
        .iter()
        .filter_map(|node| match node.body() {
            BodyTerm::Application(term) if term.operation.identity() == "filament.op.text.eq" => {
                Some(term)
            }
            _ => None,
        })
        .collect();
    assert_eq!(equalities.len(), 1);
    let operation = &equalities[0].operation;
    assert_eq!(operation.laws().len(), 1);
    assert_eq!(operation.laws()[0].role, LawRole::TextProfile);
    assert_eq!(
        operation.mode(),
        Some(&OperationMode::TextProfile(
            filament_exact::TextProfile::Nfc
        ))
    );
    let arguments = &equalities[0].arguments;
    assert_eq!(arguments.len(), 2);
    let MemberTerm::Leaf(LeafTerm::Reference { target }) = &arguments[1] else {
        panic!("the second argument is a reference");
    };
    assert_eq!(target.admitted(), Some(&literal.key()));
    let MemberTerm::Leaf(LeafTerm::Reference { target: first }) = &arguments[0] else {
        panic!("the first argument is a reference");
    };
    assert_ne!(first.admitted(), Some(&literal.key()), "the parameter");
}

/// FR-091-AC-78 / FR-093-AC-78, TC-1231: `length` and `concat` resolve as
/// native calls, retain source argument order, and lower without extra laws.
#[trace(
    "FR-091-AC-78",
    "FR-093-AC-78",
    "TC-1231",
    "FSpec-FR-322-AC-103",
    "FSpec-TC-280"
)]
#[test]
fn bytes_length_and_concat_lower_to_native_operations() {
    let graph = check(
        "function len using v(a: Bytes, b: Bytes): Integer pure { length(b) }\n\
         function cat using v(a: Bytes, b: Bytes): Bytes pure { concat(a, b) }",
    )
    .expect("both native calls check");
    let all = nodes(&graph);
    let operations: Vec<_> = all
        .iter()
        .filter_map(|node| match node.body() {
            BodyTerm::Application(term)
                if matches!(
                    term.operation.identity(),
                    "filament.op.bytes.length" | "filament.op.bytes.concat"
                ) =>
            {
                Some(term)
            }
            _ => None,
        })
        .collect();
    assert_eq!(operations.len(), 2);
    for operation in &operations {
        assert!(operation.operation.laws().is_empty());
        assert_eq!(operation.operation.mode(), None);
    }
    let length = operations
        .iter()
        .find(|term| term.operation.identity() == "filament.op.bytes.length")
        .expect("length operation");
    assert_eq!(length.arguments.len(), 1);
    assert_eq!(referenced_parameter_name(&graph, &length.arguments[0]), "b");
    let concat = operations
        .iter()
        .find(|term| term.operation.identity() == "filament.op.bytes.concat")
        .expect("concat operation");
    assert_eq!(concat.arguments.len(), 2);
    assert_eq!(
        concat
            .arguments
            .iter()
            .map(|argument| referenced_parameter_name(&graph, argument))
            .collect::<Vec<_>>(),
        vec!["a".to_owned(), "b".to_owned()],
        "the references are [ref(a), ref(b)] in source order"
    );
}

/// FR-091-AC-78: native operation names share ordinary declaration ambiguity
/// behavior and reject malformed argument lists and non-Bytes operands.
#[trace("FR-091-AC-78", "TC-1231")]
#[test]
fn bytes_operations_refuse_ambiguity_and_invalid_shapes() {
    let ambiguous = refused(
        "function length using v(a: Bytes): Bytes pure { a }\n\
         function use using v(a: Bytes): Integer pure { length(a) }",
    );
    assert!(
        matches!(ambiguous.cause.as_ref(), CheckCause::AmbiguousName { name, .. } if name == "length")
    );
    let ambiguous_concat = refused(
        "function concat using v(a: Bytes, b: Bytes): Bytes pure { a }\n\
         function use using v(a: Bytes, b: Bytes): Bytes pure { concat(a, b) }",
    );
    assert!(
        matches!(ambiguous_concat.cause.as_ref(), CheckCause::AmbiguousName { name, .. } if name == "concat")
    );
    let qualified = refused("function f using v(a: Bytes): Integer pure { M::length(a) }");
    assert!(matches!(
        qualified.cause.as_ref(),
        CheckCause::MissingQualifiedName(_)
    ));
    for source in [
        "function f using v(a: Bytes): Integer pure { length() }",
        "function f using v(a: String): Integer pure { length(a) }",
        "function f using v(a: Bytes): Bytes pure { concat(a) }",
        "function f using v(a: Bytes, b: String): Bytes pure { concat(a, b) }",
    ] {
        let refusal = refused(source);
        assert!(
            matches!(
                refusal.cause.as_ref(),
                CheckCause::IllTyped(IllTypedCause::TypeMismatch)
            ),
            "{refusal:?}"
        );
    }
}

/// QSL-1461, FR-056-AC-52 / TC-1052: the retained sequence determines the
/// Text bound refusal and its typed cause carries the declared profile data.
#[trace("FR-056-AC-52", "TC-1052")]
#[test]
fn a_text_literal_outside_its_retained_bounds_refuses_at_the_call() {
    for (result, literal, min, max, profile, retained_length) in [
        (
            "Text[0, 2; nfc]",
            "abc",
            0,
            2,
            filament_exact::TextProfile::Nfc,
            3,
        ),
        (
            "Text[2, 2; nfc]",
            "e\\u0301",
            2,
            2,
            filament_exact::TextProfile::Nfc,
            1,
        ),
        (
            "Text[0, 1; binary-utf8]",
            "\\u00e9",
            0,
            1,
            filament_exact::TextProfile::BinaryUtf8,
            2,
        ),
        (
            "Text[1, 8; nfc]",
            "",
            1,
            8,
            filament_exact::TextProfile::Nfc,
            0,
        ),
    ] {
        let refusal = refused(&format!(
            "function f using v(): {result} pure {{ Text(\"{literal}\") }}"
        ));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::TextLiteralOutsideBounds { argument: found_argument, min: found_min, max: found_max, profile: found_profile, retained_length: found_retained_length } if found_argument == &(literal
                    .replace("\\u0301", "\u{301}")
                    .replace("\\u00e9", "\u{e9}")) && found_min == &(min) && found_max == &(max) && found_profile == &(profile) && found_retained_length == &(retained_length))
        );
        assert!(refusal.location.path().is_empty());
        assert!(matches!(
            refusal.location.origin,
            Origin::Body { ref function, .. } if function == "f"
        ));
    }
}

/// QSL-1461, FR-056-AC-52: a `Text` constructor has no standalone type and
/// does not convert arbitrary expressions or fit a non-Text peer.
#[trace("FR-056-AC-52", "TC-1052")]
#[test]
fn text_literals_require_a_text_position_and_one_quoted_argument() {
    for (parameters, result, body, path) in [
        ("", "String", "Text(\"a\")", vec![]),
        ("", "Integer", "Text(\"a\")", vec![]),
        ("", "UUID", "Text(\"a\")", vec![]),
        ("", "Boolean", "Text(\"a\") = Text(\"a\")", vec![0]),
        ("x: String", "Boolean", "x = Text(\"a\")", vec![1]),
        ("x: String", "Text[0, 8; nfc]", "Text(x)", vec![0]),
        ("", "Text[0, 8; nfc]", "Text(5)", vec![0]),
        ("", "Text[0, 8; nfc]", "Text()", vec![]),
        ("", "Text[0, 8; nfc]", "Text(\"a\", \"b\")", vec![]),
    ] {
        let refusal = refused(&format!(
            "function f using v({parameters}): {result} pure {{ {body} }}"
        ));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::TypeMismatch)),
            "{body}"
        );
        assert_eq!(refusal.location.path(), path, "{body}");
        assert!(matches!(
            refusal.location.origin,
            Origin::Body { ref function, .. } if function == "f"
        ));
    }
}

/// FR-040-AC-3 and FSpec FR-140-AC-7 / TC-185 D25: decimal arithmetic keeps
/// one exact named Decimal type across both operands and the result. A
/// different operand type requires an explicit conversion.
#[trace("FR-040-AC-3", "FSpec-FR-140-AC-7", "FSpec-TC-185")]
#[test]
fn decimal_arithmetic_rejects_mixed_types_unless_an_operand_is_converted() {
    let refusal = refused(
        "type P = Decimal[0, 1000; 2, 2; exact];\n\
         type R = Decimal[0, 1000; 1, 1; exact];\n\
         function mixed using v(p: P, r: R): P pure { p + r }",
    );
    assert!(
        matches!(refusal.cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::TypeMismatch))
    );
    assert_eq!(
        (refusal.cause.code().as_str(), refusal.cause.cause()),
        ("ill_typed", Some("type-mismatch"))
    );

    let refusal = refused(
        "type P = Decimal[0, 1000; 2, 2; exact];\n\
         type R = Decimal[0, 1000; 1, 1; exact];\n\
         function wrongResult using v(p: P, q: P): R pure { p + q }",
    );
    assert!(
        matches!(refusal.cause.as_ref(), CheckCause::IllTyped(found) if found == &(IllTypedCause::TypeMismatch))
    );

    check(
        "type P = Decimal[0, 10000; 2, 2; exact];\n\
         type R = Decimal[0, 1000; 1, 1; exact];\n\
         function same using v(p: P, q: P): P pure { p + q }\n\
         function converted using v(p: P, r: R): P pure { p + convert<P>(r) }",
    )
    .expect("same-type operands and an explicit conversion admit");
}

/// FR-091-AC-70, TC-1052 step 10: two spellings of one text lower to one
/// literal node of each kind, so the spelling takes no part in node identity
/// or lowering; `Text` literals share a node only under one slot type.
#[trace("FR-091-AC-70", "TC-1052")]
#[test]
fn the_spelling_of_a_text_literal_takes_no_part_in_node_identity_or_lowering() {
    let graph = check(
        "function s1 using v(): String pure { \"\u{e9}\" }\n\
         function s2 using v(): String pure { \"\\u00e9\" }\n\
         function s3 using v(): String pure { \"\\u00E9\" }\n\
         function x1 using v(): Text[0, 8; nfc] pure { Text(\"\u{e9}\") }\n\
         function x2 using v(): Text[0, 8; nfc] pure { Text(\"\\u00e9\") }\n\
         function x3 using v(): Text[0, 8; nfc] pure { Text(\"\\u00E9\") }\n\
         function y1 using v(): Text[0, 8; binary-utf8] pure { Text(\"\u{e9}\") }\n\
         function y2 using v(): Text[0, 8; binary-utf8] pure { Text(\"\\u00e9\") }",
    )
    .expect("every literal checks");
    let all = nodes(&graph);
    assert_eq!(
        literals(&all, "string")
            .into_iter()
            .map(|(_, value)| value)
            .collect::<Vec<_>>(),
        ["\u{e9}"]
    );
    // One `Text` node per slot type: the `nfc` pair shares one and the
    // `binary-utf8` pair shares one.
    assert_eq!(literals(&all, "text").len(), 2);
}

/// The code and cause tag of the one refusal of `declarations`.
fn refused_as(declarations: &str) -> (&'static str, Option<&'static str>) {
    let refusal = refused(declarations);
    (refusal.cause.code().as_str(), refusal.cause.cause())
}

const TYPE_MISMATCH: (&str, Option<&str>) = ("ill_typed", Some("type-mismatch"));
const INELIGIBLE: (&str, Option<&str>) = ("ill_typed", Some("operator-ineligible"));

/// The kind name and canonical text of a Bytes or JsonObject literal node.
fn native_literals_of(graph: &SourceCheckedGraph) -> Vec<(&'static str, String)> {
    nodes(graph)
        .into_iter()
        .filter_map(|node| match node.body() {
            BodyTerm::Leaf(LeafTerm::Literal {
                value: LiteralValue::Bytes(bytes),
                ..
            }) => Some(("bytes", bytes.as_str().to_owned())),
            BodyTerm::Leaf(LeafTerm::Literal {
                value: LiteralValue::JsonObject(json),
                ..
            }) => Some(("json_object", json.as_str().to_owned())),
            _ => None,
        })
        .collect()
}

/// FR-091-AC-56, TC-1231 L1 and L3: lowercase hexadecimal and canonical JSON
/// literals of every root kind are admitted and lower to one literal node of
/// the stated kind carrying the canonical text; equal literals are one node.
#[trace("FR-091-AC-56", "TC-1231")]
#[test]
fn canonical_bytes_and_json_object_literals_lower_to_native_literal_nodes() {
    let graph = check(
        r##"function b0 using v(): Bytes pure { Bytes("") }
function b1 using v(): Bytes pure { Bytes("00ff") }
function b2 using v(): Bytes pure { Bytes("00ff") }
function j0 using v(): JsonObject pure { JsonObject("{}") }
function j1 using v(): JsonObject pure { JsonObject("[]") }
function j2 using v(): JsonObject pure { JsonObject("null") }
function j3 using v(): JsonObject pure { JsonObject("3") }
function j4 using v(): JsonObject pure { JsonObject("\"x\"") }
function j5 using v(): JsonObject pure { JsonObject("true") }
function j6 using v(): JsonObject pure { JsonObject("{\"a\":1}") }
function j7 using v(): JsonObject pure { JsonObject("{\"a\":9007199254740992}") }
function j8 using v(): JsonObject pure { JsonObject("{\"a\":1,\"b\":[true,null]}") }"##,
    )
    .expect("every canonical literal checks");
    let mut found = native_literals_of(&graph);
    found.sort();
    let mut expected = vec![
        ("bytes", ""),
        ("bytes", "00ff"),
        ("json_object", "{}"),
        ("json_object", "[]"),
        ("json_object", "null"),
        ("json_object", "3"),
        ("json_object", r#""x""#),
        ("json_object", "true"),
        ("json_object", r#"{"a":1}"#),
        ("json_object", r#"{"a":9007199254740992}"#),
        ("json_object", r#"{"a":1,"b":[true,null]}"#),
    ]
    .into_iter()
    .map(|(kind, text)| (kind, text.to_owned()))
    .collect::<Vec<_>>();
    expected.sort();
    assert_eq!(found, expected, "equal literals share one node");
}

/// FR-091-AC-56, TC-1231 L2: a Bytes text that is not lowercase hexadecimal
/// octets refuses `MalformedBytesLiteral` retaining the decoded text, at the
/// constructor call.
#[trace("FR-091-AC-56", "TC-1231")]
#[test]
fn a_noncanonical_bytes_literal_refuses_with_its_decoded_text_at_the_call() {
    for text in ["00FF", "0", "0x00", "00 ff", "gg", " 00"] {
        let refusal = refused(&format!(
            "function f using v(): Bytes pure {{ Bytes(\"{text}\") }}"
        ));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::MalformedBytesLiteral { argument: found_argument } if found_argument == &(text.to_owned())),
            "{text:?}"
        );
        assert_eq!(
            (refusal.cause.code().as_str(), refusal.cause.cause()),
            TYPE_MISMATCH
        );
        assert!(
            matches!(&refusal.location.origin, Origin::Body { function, .. } if function == "f")
        );
        assert!(refusal.location.path().is_empty(), "at the call");
    }
}

/// FR-091-AC-56, TC-1231 L4: a JsonObject text that is not the canonical
/// RFC 8785 text of its value refuses `MalformedJsonObjectLiteral` retaining
/// the decoded text, at the constructor call.
#[trace("FR-091-AC-56", "TC-1231")]
#[test]
fn a_noncanonical_json_object_literal_refuses_with_its_decoded_text_at_the_call() {
    for (spelled, decoded) in [
        (r#"{\"b\":1,\"a\":1}"#, r#"{"b":1,"a":1}"#),
        (r#"{\"a\": 1}"#, r#"{"a": 1}"#),
        ("1.0", "1.0"),
        ("", ""),
        ("{", "{"),
        (r#"{\"a\":1e999}"#, r#"{"a":1e999}"#),
        (r#"{\"a\":1,\"a\":2}"#, r#"{"a":1,"a":2}"#),
        (r#"{\"a\":9007199254740993}"#, r#"{"a":9007199254740993}"#),
    ] {
        let refusal = refused(&format!(
            "function f using v(): JsonObject pure {{ JsonObject(\"{spelled}\") }}"
        ));
        assert!(
            matches!(refusal.cause.as_ref(), CheckCause::MalformedJsonObjectLiteral { argument: found_argument } if found_argument == &(decoded.to_owned())),
            "{decoded:?}"
        );
        assert_eq!(
            (refusal.cause.code().as_str(), refusal.cause.cause()),
            TYPE_MISMATCH
        );
        assert!(
            matches!(&refusal.location.origin, Origin::Body { function, .. } if function == "f")
        );
        assert!(refusal.location.path().is_empty(), "at the call");
    }
}

/// FR-091-AC-56, TC-1231 L5 to L9: a non-literal or non-string argument, a
/// wrong argument count, a bare string at a native slot, a shadowing
/// declaration and an unresolvable qualified constructor are each refused.
#[trace("FR-091-AC-56", "TC-1231")]
#[test]
fn native_constructors_refuse_wrong_shapes_and_ambiguous_or_missing_names() {
    for source in [
        "function f using v(x: String): Bytes pure { Bytes(x) }",
        "function f using v(): Bytes pure { Bytes(5) }",
        "function f using v(x: String): JsonObject pure { JsonObject(x) }",
        "function f using v(): Bytes pure { Bytes(\"00\", \"11\") }",
        "function f using v(): Bytes pure { Bytes() }",
        "function f using v(): Bytes pure { \"00ff\" }",
    ] {
        assert_eq!(refused_as(source), TYPE_MISMATCH, "{source}");
    }
    let ambiguous = refused(
        "function Bytes using v(x: Integer): Integer pure { x }\n\
         function f using v(): Bytes pure { Bytes(\"00\") }",
    );
    assert!(
        matches!(ambiguous.cause.as_ref(), CheckCause::AmbiguousName { name, .. } if name == "Bytes"),
        "{ambiguous:?}"
    );
    let missing = refused("function f using v(): Bytes pure { M::Bytes(\"00\") }");
    assert!(
        matches!(missing.cause.as_ref(), CheckCause::MissingQualifiedName(_)),
        "{missing:?}"
    );
}

/// FR-056-AC-36, FR-091-AC-56, TC-1231 R1 to R4, R13: unlike operand
/// types never compare.
#[trace("FR-056-AC-36", "FR-091-AC-56", "TC-1231")]
#[test]
fn bytes_and_json_object_refuse_unlike_operand_types() {
    let time = "dimension Time; unit s : Time = rational(1, 1);\n";
    for source in [
        "function f using v(a: Bytes, x: JsonObject): Boolean pure { a = x }",
        "function f using v(a: Bytes, s: String): Boolean pure { a = s }",
        "function f using v(x: JsonObject, t: Text[0, 8; nfc]): Boolean pure { x = t }",
        "function f using v(a: Bytes, n: Integer): Boolean pure { a = n }",
        "function f using v(a: Bytes, u: UUID): Boolean pure { a = u }",
    ] {
        let refusals = check(source).expect_err(source);
        assert_eq!(refusals.len(), 1, "{source}: {refusals:?}");
        assert_eq!(
            (refusals[0].cause.code().as_str(), refusals[0].cause.cause()),
            TYPE_MISMATCH,
            "{source}"
        );
    }
    let duration =
        format!("{time}function f using v(a: Bytes, d: Duration): Boolean pure {{ a = d }}");
    assert_eq!(refused_as(&duration), TYPE_MISMATCH);
}

/// FR-056-AC-36, TC-1231 R5 to R7: ordering and arithmetic over `Bytes` and
/// `JsonObject` refuse `operator-ineligible`.
#[trace("FR-056-AC-36", "FR-091-AC-56", "TC-1231")]
#[test]
fn ordering_and_arithmetic_over_bytes_and_json_object_are_operator_ineligible() {
    for source in [
        "function f using v(a: Bytes, b: Bytes): Boolean pure { a < b }",
        "function f using v(a: Bytes, b: Bytes): Boolean pure { a >= b }",
        "function f using v(x: JsonObject, y: JsonObject): Boolean pure { x <= y }",
        "function f using v(x: JsonObject, y: JsonObject): Boolean pure { x > y }",
        "function f using v(a: Bytes, b: Bytes): Bytes pure { a + b }",
        "function f using v(a: Bytes, b: Bytes): Bytes pure { a - b }",
    ] {
        assert_eq!(refused_as(source), INELIGIBLE, "{source}");
    }
}

/// FR-091-AC-78, TC-1231 R8: `length` and `concat` are Bytes operations, so
/// over `JsonObject` they refuse `ill_typed`/`operator-ineligible`.
#[trace("FR-091-AC-78", "TC-1231")]
#[test]
fn length_and_concat_over_json_object_refuse() {
    for source in [
        "function f using v(x: JsonObject): Integer pure { length(x) }",
        "function f using v(x: JsonObject, y: JsonObject): JsonObject pure { concat(x, y) }",
    ] {
        let refusal = refused(source);
        assert_eq!(
            (refusal.cause.code().as_str(), refusal.cause.cause()),
            INELIGIBLE,
            "{source}: {refusal:?}"
        );
    }
}

/// FR-091-AC-78, TC-1231 R9, R10: a non-Bytes operand or a wrong argument
/// count refuses at the call.
#[trace("FR-091-AC-78", "TC-1231")]
#[test]
fn bytes_operations_refuse_wrong_operands_and_counts_at_the_call() {
    for source in [
        "function f using v(s: String): Integer pure { length(s) }",
        "function f using v(a: Bytes, s: String): Bytes pure { concat(a, s) }",
        "function f using v(a: Bytes): Integer pure { length(a, a) }",
        "function f using v(a: Bytes): Bytes pure { concat(a) }",
    ] {
        assert_eq!(refused_as(source), TYPE_MISMATCH, "{source}");
    }
}

/// FR-091-AC-56, TC-1231 R11: a member access over `JsonObject` refuses.
#[trace("FR-091-AC-56", "TC-1231")]
#[test]
fn a_member_access_over_json_object_is_operator_ineligible() {
    assert_eq!(
        refused_as("function f using v(x: JsonObject): Boolean pure { x.a = x }"),
        INELIGIBLE
    );
}

/// FR-091-AC-79, TC-1231 D1, D5, D7, D9: a `Duration` is the unit's seconds
/// quantity: the same type as a `Quantity<s>` parameter, and absent, wrongly
/// dimensioned or non-unit-scale seconds refuse.
#[trace("FR-091-AC-79", "TC-1231")]
#[test]
fn duration_resolves_to_the_units_seconds_quantity_and_refuses_unfit_seconds() {
    let time =
        "dimension Time; unit s : Time = rational(1, 1); unit ms : Time = rational(1, 1000) * s;\n";
    let graph = check(&format!(
        "{time}function d using v(d: Duration): Boolean pure {{ d = rational(3, 2) s }}\n\
         function q using v(d: Quantity<s>): Boolean pure {{ d = rational(3, 2) s }}\n\
         function plus using v(d: Duration, e: Duration): Duration pure {{ d + e }}\n\
         function lt using v(d: Duration, e: Duration): Boolean pure {{ d < e }}"
    ))
    .expect("a Duration checks over the unit's seconds");
    let declared = |name: &str| {
        let callable = graph
            .checked()
            .functions()
            .callable(name)
            .expect("a callable");
        callable.parameters()[0]
            .1
            .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage())
            .expect("copied")
    };
    assert_eq!(
        declared("d"),
        declared("q"),
        "D1: the type of a Quantity<s>"
    );
    assert_eq!(declared("plus"), declared("q"), "D8: addition and ordering");

    assert_eq!(
        refused_in_any_stage("function f using v(d: Duration): Boolean pure { true }"),
        CatalogCode::new("missing_declaration", "missing-name"),
        "D5"
    );
    for source in [
        "dimension Length; unit s : Length = rational(1, 1);\n\
         function f using v(d: Duration): Boolean pure { true }",
        "dimension Time; unit root : Time = rational(1, 1); unit s : Time = rational(2, 1) * root;\n\
         function f using v(d: Duration): Boolean pure { true }",
    ] {
        assert_eq!(
            refused_in_any_stage(source),
            CatalogCode::new("ill_typed", "operator-ineligible"),
            "D7/D9: {source}"
        );
    }
}

/// FR-091-AC-79, TC-1231 D4: a Duration compared with a `Quantity<ms>`
/// without conversion refuses; with `convert` it is admitted (D3).
#[trace("FR-091-AC-79", "TC-1231")]
#[test]
fn duration_against_milliseconds_needs_an_explicit_conversion() {
    let time =
        "dimension Time; unit s : Time = rational(1, 1); unit ms : Time = rational(1, 1000) * s;\n";
    assert_eq!(
        refused_as(&format!(
            "{time}function f using v(d: Duration, m: Quantity<ms>): Boolean pure {{ d = m }}"
        )),
        TYPE_MISMATCH
    );
    check(&format!(
        "{time}function f using v(d: Duration, m: Quantity<ms>): Boolean pure {{ d = convert<Quantity<s>>(m) }}"
    ))
    .expect("D3 checks");
}

/// The catalog code and cause of the first refusal of `declarations`,
/// whether the assembler or the checker refuses.
fn refused_in_any_stage(declarations: &str) -> CatalogCode {
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "literals"),
        "literals.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    match crate::kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    ) {
        Err(refusal) => refusal.errors()[0].cause.catalog_code(),
        Ok(declarations) => {
            let refusals = declarations
                .check(
                    CheckMode::Linked,
                    CheckingLimits::default(),
                    &crate::reward_evaluator::ZeroRewardEvaluator,
                )
                .expect_err("the unit does not check");
            CatalogCode::new(
                refusals[0].cause.code().as_str(),
                refusals[0].cause.cause().expect("a cause tag"),
            )
        }
    }
}

/// FR-091-AC-79, TC-1231 D9 (offset) and the derived-dimension clause: a
/// seconds unit with a nonzero composed offset, or on a derived dimension
/// named `Time`, refuses `ill_typed`/`operator-ineligible`.
#[trace("FR-091-AC-79", "TC-1231")]
#[test]
fn duration_refuses_offset_and_derived_time_seconds() {
    let use_duration = "function f using v(d: Duration): Boolean pure { true }";
    for source in [
        format!(
            "dimension Time; unit root : Time = rational(1, 1);\n\
             unit s : Time = rational(1, 1) * root + rational(5, 1);\n{use_duration}"
        ),
        format!(
            "dimension L; unit m : L = rational(1, 1);\n\
             dimension Time = L * L; unit s : Time = rational(1, 1);\n{use_duration}"
        ),
    ] {
        assert_eq!(
            refused_in_any_stage(&source),
            CatalogCode::new("ill_typed", "operator-ineligible"),
            "{source}"
        );
    }
}

/// FR-091-AC-79, TC-1231: a source declaration named `Duration` makes the
/// native type use ambiguous.
#[trace("FR-091-AC-79", "TC-1231")]
#[test]
fn a_source_declaration_named_duration_makes_the_native_type_ambiguous() {
    assert_eq!(
        refused_in_any_stage(
            "dimension Time; unit s : Time = rational(1, 1);\n\
             record Duration { n: Integer; }\n\
             function f using v(d: Duration): Boolean pure { true }"
        ),
        CatalogCode::new("ambiguous_declaration", "ambiguous-name")
    );
}

/// FR-091-AC-79, TC-1231 D6: a selected package and the unit each declare
/// their own valid `s`; a source `Duration` is the unit's own `Quantity<s>`
/// and the package's `s` makes it neither ambiguous nor the package's type.
#[trace("FR-091-AC-79", "TC-1231")]
#[cfg(feature = "test-support")]
#[test]
fn a_selected_packages_seconds_does_not_change_source_duration() {
    use crate::timed_declarations::{assemble_selected_as, time_package};
    let packages = [(
        "R",
        "acme/rpc",
        time_package("acme/rpc", false, &[("s", None, "1")]),
    )];
    let (_, assembled) = assemble_selected_as(
        ("agent-ix", "example"),
        &packages,
        "function d using v(d: Duration): Boolean pure { d = rational(3, 2) s }\n\
         function q using v(d: Quantity<s>): Boolean pure { d = rational(3, 2) s }",
    );
    let graph = assembled
        .unwrap_or_else(|refusal| panic!("the unit assembles: {refusal:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"));
    let parameter = |name: &str| {
        graph
            .checked()
            .functions()
            .callable(name)
            .expect("a callable")
            .parameters()[0]
            .1
            .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage())
            .expect("copied")
    };
    assert_eq!(parameter("d"), parameter("q"), "the unit's own Quantity<s>");
}
