// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-186 text profiles and declaration-qualified enum identity over the real
//! `value` boundary.
//!
//! T01–T15 follow the TC-186 procedure. Every enum node key is the structural
//! key its preimage names.

use filament_exact::{
    admit_text, compare_text, Bounds, Cancel, ComparisonOperator, EmptyTextBounds, IllTyped,
    IllTypedCause, Needed, SemanticStop, Stop, StorageBudget, StorageClass, Text, TextPayload,
    TextProfile, TextProvenance, TextType, ValueLimits,
};
use filament_exact::{CancelCause, LimitKind, Outcome, Refusal};
use filament_semantic_value::enumeration::{compare_enum, EnumValue};
use filament_semantic_value::semantic_node::{InvalidSemanticGraph, SemanticGraphCause};
use fsl_cst::{ParsedSource, SyntaxLimits};
use fsl_foundation::{Code, SourceIdentity};
use fsl_semantics::value::enumeration::{
    AdmittedEnumDeclaration, EnumDeclarationPreimage, EnumMemberPreimage,
};
use fsl_semantics::value::{NodeOwner, NominalRefusal, OwnerSelection, OwnerSubject};
use ix_trace_rs::trace;
use std::cmp::Ordering;
use unicode_normalization::UnicodeNormalization;

use ComparisonOperator::{Equal, GreaterOrEqual, Less, NotEqual};
use TextProfile::{BinaryUtf8, Nfc, Nfd, Nfkc, Nfkd, UnicodeScalars};

// ---- text helpers ----------------------------------------------------------

fn runtime(text: &str) -> filament_exact::StorageBox<TextPayload> {
    TextPayload::construct(
        &text,
        None,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("a bounded fixture text payload")
}

/// Decode a complete quoted source literal, such as `"é"`, the JSON string
/// grammar the source lexer already delegates to: lone surrogates and raw
/// controls refuse, and a spelling that is not exactly one quoted string
/// refuses too. `filament_exact::text`'s own module doc states this
/// decode step is a source-stage concern the kernel deliberately excludes
/// (only this test still exercises it); the decoded text is tagged with the
/// bounded kernel constructor while retaining the authored spelling.
fn decode_source_literal(spelling: &str) -> Result<filament_exact::StorageBox<TextPayload>, ()> {
    if !(spelling.len() >= 2 && spelling.starts_with('"') && spelling.ends_with('"')) {
        return Err(());
    }
    let text: String = serde_json::from_str(spelling).map_err(|_| ())?;
    Ok(TextPayload::construct(
        &text,
        Some(spelling),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("a bounded source-literal fixture payload"))
}

fn text_type(min: u64, max: u64, profile: TextProfile) -> TextType {
    TextType::new(min, max, profile).unwrap()
}

fn admit(text: &str, text_type: &TextType) -> Outcome<Text> {
    fsl_eval::simulation::test_route::with_ctx(|ctx| {
        admit_text(&runtime(text), text_type, ctx.bounds(), ctx.builder())
    })
}

fn value(text: &str, profile: TextProfile) -> Text {
    admit(text, &text_type(0, 64, profile)).completed().unwrap()
}

/// The length of the retained text: `payload()` is the spelling as admitted,
/// `retained()` the form the profile's length and ordering read.
fn text_length(text: &Text, profile: TextProfile) -> usize {
    match profile {
        BinaryUtf8 => text.retained().len(),
        UnicodeScalars | Nfc | Nfd | Nfkc | Nfkd => text.retained().chars().count(),
    }
}

fn compared(operator: ComparisonOperator, left: &Text, right: &Text) -> bool {
    fsl_eval::simulation::test_route::with_ctx(|ctx| {
        compare_text(operator, left, right, ctx.bounds(), ctx.builder())
    })
    .unwrap()
    .completed()
    .unwrap()
}

fn compare_with(
    limits: ValueLimits,
    operator: ComparisonOperator,
    left: &Text,
    right: &Text,
) -> Result<Outcome<bool>, IllTyped> {
    let bounds = Bounds::new(limits, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    compare_text(operator, left, right, &bounds, &storage)
}

const E_ACUTE: &str = "\u{e9}";
const E_COMBINING: &str = "e\u{301}";

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-1", "FSpec-FR-141-AC-4")]
#[test]
fn t01_scalar_profile_distinguishes_canonically_equivalent_text() {
    let (left, right) = (
        value(E_ACUTE, UnicodeScalars),
        value(E_COMBINING, UnicodeScalars),
    );
    assert!(!compared(Equal, &left, &right));
    assert!(compared(NotEqual, &left, &right));
    assert_eq!((left.retained(), right.retained()), (E_ACUTE, E_COMBINING));
    assert_eq!(
        (
            text_length(&left, UnicodeScalars),
            text_length(&right, UnicodeScalars),
        ),
        (1, 2)
    );
    assert_eq!(UnicodeScalars.table_definition(), None);
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-1")]
#[test]
fn t02_t03_normalizing_profiles_equate_equivalents_and_retain_normal_forms() {
    for (profile, retained) in [(Nfc, E_ACUTE), (Nfd, E_COMBINING)] {
        let (left, right) = (value(E_ACUTE, profile), value(E_COMBINING, profile));
        assert!(compared(Equal, &left, &right), "{profile:?}");
        assert_eq!((left.retained(), right.retained()), (retained, retained));
        assert_eq!(left.payload().as_str(), E_ACUTE);
    }
    for profile in [Nfkc, Nfkd] {
        assert!(
            compared(Equal, &value("\u{fb00}", profile), &value("ff", profile)),
            "{profile:?}"
        );
    }
    assert!(!compared(Equal, &value("\u{fb00}", Nfc), &value("ff", Nfc)));
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-3", "FSpec-FR-141-AC-4")]
#[test]
fn t04_t05_profile_length_domains_admit_exact_bounds_and_refuse_one_over() {
    let one_scalar = admit(E_ACUTE, &text_type(1, 1, Nfc)).completed().unwrap();
    assert_eq!(text_length(&one_scalar, Nfc), 1);
    assert!(matches!(
        admit(E_ACUTE, &text_type(1, 1, BinaryUtf8)),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::TextLengthOutOfDomain { .. }
        )))
    ));
    assert_eq!(
        admit(E_ACUTE, &text_type(2, 2, BinaryUtf8))
            .completed()
            .unwrap()
            .payload()
            .as_str()
            .len(),
        2
    );

    assert_eq!(
        admit("", &text_type(0, 0, Nfc))
            .completed()
            .unwrap()
            .payload()
            .as_str()
            .chars()
            .count(),
        0
    );
    assert!(matches!(
        admit("a", &text_type(0, 0, Nfc)),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::TextLengthOutOfDomain { .. }
        )))
    ));
    assert_eq!(
        admit("a", &text_type(1, 1, Nfc))
            .completed()
            .unwrap()
            .payload()
            .as_str()
            .chars()
            .count(),
        1
    );
    assert_eq!(
        TextType::new(2, 1, Nfc),
        Err(EmptyTextBounds { min: 2, max: 1 })
    );
}

fn complete_source(declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n{declarations}"
    )
}

fn parse(text: &str) -> ParsedSource {
    fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity {
            authority: "test".into(),
            identity: "test:tc-186".into(),
        },
        "tc-186.native",
        text.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap()
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-3")]
#[test]
fn t05b_text_without_bounds_is_invalid_syntax_at_source_recognition() {
    let bounded = parse(&complete_source(
        "record Reading { label: Text[0, 1; nfc]; }",
    ));
    assert!(bounded.is_admissible(), "{:?}", bounded.diagnostics());

    let unbounded_text = complete_source("record Reading { label: Text; }");
    let unbounded = parse(&unbounded_text);
    assert!(!unbounded.is_admissible());
    let diagnostic = &unbounded.diagnostics()[0];
    assert_eq!(diagnostic.code, Code::InvalidSyntax);
    let at = unbounded_text.find("Text;").unwrap() + "Text".len();
    assert_eq!(diagnostic.byte_span().unwrap().start, at);
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-3", "FSpec-FR-141-AC-4")]
#[test]
fn t06_t06b_utf8_reader_refuses_invalid_bytes_and_payloads_keep_provenance() {
    assert_eq!(
        std::str::from_utf8(&[0xc3, 0x28])
            .unwrap_err()
            .valid_up_to(),
        0
    );
    // Lone surrogates are not scalars and refuse at the source literal too.
    assert!(decode_source_literal("\"\\ud800\"").is_err());
    assert!(decode_source_literal("\"a\" \"b\"").is_err());

    let raw = decode_source_literal("\"\u{e9}\"").unwrap();
    let escaped = decode_source_literal("\"\\u00e9\"").unwrap();
    let bytes = runtime(E_ACUTE);
    let binary = text_type(2, 2, BinaryUtf8);
    let values: Vec<Text> = [&raw, &escaped, &bytes]
        .into_iter()
        .map(|payload| {
            fsl_eval::simulation::test_route::with_ctx(|ctx| {
                admit_text(payload, &binary, ctx.bounds(), ctx.builder())
            })
            .completed()
            .unwrap()
        })
        .collect();
    for left in &values {
        assert_eq!(left.retained().as_bytes(), [0xc3, 0xa9]);
        for right in &values {
            assert!(compared(Equal, left, right));
        }
    }
    assert_eq!(
        raw.provenance(),
        &TextProvenance::SourceLiteral("\"\u{e9}\"".into())
    );
    assert_eq!(
        escaped.provenance(),
        &TextProvenance::SourceLiteral("\"\\u00e9\"".into())
    );
    assert_eq!(bytes.provenance(), &TextProvenance::Runtime);
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-4")]
#[test]
fn t10_equal_payloads_under_distinct_profiles_are_ill_typed() {
    let nfc = value(E_ACUTE, Nfc);
    let binary = value(E_ACUTE, BinaryUtf8);
    for operator in ComparisonOperator::ALL {
        assert!(matches!(
            fsl_eval::simulation::test_route::with_ctx(|ctx| {
                compare_text(operator, &nfc, &binary, ctx.bounds(), ctx.builder())
            }),
            Err(IllTyped {
                cause: IllTypedCause::DistinctTextProfiles
            })
        ));
    }
    assert_eq!(IllTyped::CODE, "ill_typed");
}

const T11: ValueLimits = ValueLimits {
    integer_bits: 0,
    decimal_digits: 0,
    scale_expansion: 0,
    text_input_bytes: 5,
    text_scalars: 3,
    normalized_scalars: 2,
    unit_edges: 0,
    value_occurrences: 2,
};

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-6")]
#[test]
fn t11_text_value_bounds_are_exact_and_refuse_normalized_overflow() {
    // Each operand is admitted on its own against `normalized_scalars`: under
    // NFD both spellings normalize to two scalars, so a bound of one refuses
    // at the first operand with the exact count of that operand.
    let (left, right) = (value(E_ACUTE, Nfd), value(E_COMBINING, Nfd));
    assert_eq!(
        compare_with(T11, Equal, &left, &right),
        Ok(Outcome::Completed(true))
    );
    assert_eq!(
        compare_with(
            ValueLimits {
                normalized_scalars: 1,
                ..T11
            },
            Equal,
            &left,
            &right,
        ),
        Ok(Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::NormalizedScalars,
            bound: 1,
            needed: Needed::Exact(2),
        }))
    );
    // The bound is per operand, not a sum across both: under NFC each
    // operand normalizes to one scalar, so a bound of one completes.
    let (left, right) = (value(E_ACUTE, Nfc), value(E_COMBINING, Nfc));
    assert_eq!(
        compare_with(
            ValueLimits {
                normalized_scalars: 1,
                ..T11
            },
            Equal,
            &left,
            &right,
        ),
        Ok(Outcome::Completed(true))
    );
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-4")]
#[test]
fn t12_lexicographic_order_is_selected_by_the_profile() {
    for profile in [UnicodeScalars, Nfc, Nfd, Nfkc, Nfkd] {
        assert!(compared(Less, &value("a", profile), &value("b", profile)));
    }
    let low = admit_text(
        &runtime("\u{7f}"),
        &text_type(1, 2, BinaryUtf8),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .completed()
    .unwrap();
    let high = admit_text(
        &runtime("\u{80}"),
        &text_type(1, 2, BinaryUtf8),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .completed()
    .unwrap();
    assert!(compared(Less, &low, &high));
    assert!(!compared(GreaterOrEqual, &low, &high));
    // U+212B ANGSTROM SIGN orders above U+00C5 as scalars but is equal after
    // normalization: the profile selects the ordering domain.
    let (angstrom, ring) = ("\u{212b}", "\u{c5}");
    assert!(!compared(
        Less,
        &value(angstrom, UnicodeScalars),
        &value(ring, UnicodeScalars)
    ));
    assert!(compared(Equal, &value(angstrom, Nfc), &value(ring, Nfc)));
    assert!(!compared(
        Equal,
        &value(angstrom, BinaryUtf8),
        &value(ring, BinaryUtf8)
    ));
}

// ---- enum fixtures ---------------------------------------------------------

fn example_owner() -> NodeOwner {
    NodeOwner::Definition(OwnerSubject {
        authority: "agent-ix".into(),
        identity: "example-model".into(),
        package_name: "example-model".into(),
    })
}

fn owners() -> OwnerSelection {
    OwnerSelection::new([example_owner()])
}

/// A nominal refusal as the graph refusal every fixture here makes.
fn graph(refusal: NominalRefusal) -> InvalidSemanticGraph {
    match refusal {
        NominalRefusal::Graph(invalid) => invalid,
        other @ NominalRefusal::Stopped(_) => {
            panic!("a fixture preimage encodes: {other:?}")
        }
    }
}

fn member(declaration: &AdmittedEnumDeclaration, case: &str) -> EnumValue {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    let preimage = EnumMemberPreimage::new(declaration.key(), case, bounds, storage).unwrap();
    let key = preimage.key(bounds, storage).unwrap();
    declaration
        .admit_member(&preimage, key, bounds, storage)
        .unwrap()
}

fn declaration_preimage(
    qualified: [&str; 2],
    ordered: bool,
    members: &[&str],
) -> EnumDeclarationPreimage {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    EnumDeclarationPreimage::new(
        example_owner(),
        qualified.map(str::to_owned).to_vec(),
        ordered,
        members.iter().map(|m| (*m).to_owned()).collect(),
        bounds,
        storage,
    )
    .unwrap()
}

fn admit_declaration(
    preimage: EnumDeclarationPreimage,
    owners: &OwnerSelection,
) -> Result<AdmittedEnumDeclaration, InvalidSemanticGraph> {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    let key = preimage.key(bounds, storage).unwrap();
    AdmittedEnumDeclaration::admit(preimage, key, owners, bounds, storage).map_err(graph)
}

fn fixture_declaration(
    qualified: [&str; 2],
    ordered: bool,
    members: &[&str],
) -> AdmittedEnumDeclaration {
    admit_declaration(declaration_preimage(qualified, ordered, members), &owners()).unwrap()
}

fn enum_compared(
    operator: ComparisonOperator,
    left: &EnumValue,
    right: &EnumValue,
) -> Result<bool, IllTyped> {
    fsl_eval::simulation::test_route::with_ctx(|ctx| {
        compare_enum(operator, left, right, ctx.bounds(), ctx.builder())
    })
    .map(|outcome| outcome.completed().unwrap())
}

fn enum_outcome(
    operator: ComparisonOperator,
    left: &EnumValue,
    right: &EnumValue,
) -> Result<Outcome<bool>, IllTyped> {
    fsl_eval::simulation::test_route::with_ctx(|ctx| {
        compare_enum(operator, left, right, ctx.bounds(), ctx.builder())
    })
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-2")]
#[test]
fn t07_equal_spellings_under_distinct_declarations_are_ill_typed() {
    let enum_a = fixture_declaration(["Example", "Status"], true, &["READY", "DONE"]);
    let enum_b = fixture_declaration(["Example", "Phase"], true, &["READY", "DONE"]);
    assert_ne!(enum_a.key(), enum_b.key());
    let (ready_a, ready_b) = (member(&enum_a, "READY"), member(&enum_b, "READY"));
    assert_ne!(ready_a.member(), ready_b.member());
    for operator in ComparisonOperator::ALL {
        assert!(matches!(
            enum_outcome(operator, &ready_a, &ready_b),
            Err(IllTyped {
                cause: IllTypedCause::DistinctEnumDeclarations
            })
        ));
    }
    assert_eq!(
        enum_compared(Equal, &ready_a, &member(&enum_a, "READY")),
        Ok(true)
    );
}

/// Two declarations with one owner, path and name share a node key
/// (FR-322: the path is the qualified name); the admitted member list and
/// ordering are what tell them apart, so a value of either refuses to compare
/// with a value of the other, and a value of one declaration admitted twice
/// compares equal.
#[trace("FSpec-TC-186", "FSpec-FR-141-AC-2")]
#[test]
fn t07b_same_key_declarations_with_different_members_or_order_are_distinct() {
    let base = fixture_declaration(["Example", "Status"], true, &["READY", "DONE"]);
    let variants = [
        (
            "different case set",
            fixture_declaration(["Example", "Status"], true, &["READY", "DONE", "FAILED"]),
        ),
        (
            "different order",
            fixture_declaration(["Example", "Status"], true, &["DONE", "READY"]),
        ),
        (
            "different ordering flag and order",
            fixture_declaration(["Example", "Status"], false, &["DONE", "READY"]),
        ),
    ];
    for (label, other) in &variants {
        assert_eq!(base.key(), other.key(), "{label}: the key is the name");
        let (left, right) = (member(&base, "READY"), member(other, "READY"));
        for operator in ComparisonOperator::ALL {
            assert_eq!(
                enum_outcome(operator, &left, &right),
                Err(IllTyped {
                    cause: IllTypedCause::DistinctEnumDeclarations
                }),
                "{label}: {operator:?}"
            );
        }
    }
    // Only the ordering flag differs: the member list and its order are
    // identical (sorted, so valid for both flags).
    let sorted_ordered = fixture_declaration(["Example", "Status"], true, &["DONE", "READY"]);
    let sorted_unordered = fixture_declaration(["Example", "Status"], false, &["DONE", "READY"]);
    assert_eq!(sorted_ordered.key(), sorted_unordered.key());
    assert_eq!(
        sorted_ordered.declaration().members(),
        sorted_unordered.declaration().members()
    );
    for operator in ComparisonOperator::ALL {
        assert_eq!(
            enum_outcome(
                operator,
                &member(&sorted_ordered, "READY"),
                &member(&sorted_unordered, "READY"),
            ),
            Err(IllTyped {
                cause: IllTypedCause::DistinctEnumDeclarations
            }),
            "flag only: {operator:?}"
        );
    }
    let again = fixture_declaration(["Example", "Status"], true, &["READY", "DONE"]);
    assert_eq!(base.key(), again.key());
    assert_eq!(
        enum_compared(Equal, &member(&base, "READY"), &member(&again, "READY")),
        Ok(true)
    );
    assert_eq!(
        enum_compared(Less, &member(&base, "READY"), &member(&again, "DONE")),
        Ok(true)
    );
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-3", "FSpec-FR-141-AC-5")]
#[test]
fn t08_ordering_follows_ordered_declarations_only() {
    let ordered = fixture_declaration(["Example", "Status"], true, &["READY", "DONE"]);
    let (ready, done) = (member(&ordered, "READY"), member(&ordered, "DONE"));
    assert_eq!(enum_compared(Less, &ready, &done), Ok(true));
    assert_eq!(enum_compared(GreaterOrEqual, &ready, &done), Ok(false));
    assert_eq!(enum_compared(Equal, &ready, &done), Ok(false));

    // Declaration order, not spelling order: DONE < READY alphabetically.
    assert!("DONE" < "READY");
    let unordered = fixture_declaration(["Example", "Status"], false, &["DONE", "READY"]);
    let (ready, done) = (member(&unordered, "READY"), member(&unordered, "DONE"));
    for operator in ComparisonOperator::ALL {
        let result = enum_compared(operator, &ready, &done);
        if operator.is_ordering() {
            assert_eq!(
                result,
                Err(IllTyped {
                    cause: IllTypedCause::UnorderedEnumOrdering
                })
            );
        } else {
            assert_eq!(result, Ok(operator == NotEqual));
        }
    }
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-6")]
#[test]
fn enum_comparison_charges_no_value_counter_and_denies_by_cancellation() {
    const LIMITS: ValueLimits = ValueLimits {
        integer_bits: 0,
        decimal_digits: 0,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 2,
    };
    let status = fixture_declaration(["Example", "Status"], true, &["READY", "DONE"]);
    let (ready, done) = (member(&status, "READY"), member(&status, "DONE"));
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    let run = |bounds: &Bounds| compare_enum(Less, &ready, &done, bounds, &storage).unwrap();

    // An enumeration comparison reads declaration positions and charges no
    // value counter: it completes with every counter at zero.
    let zero = ValueLimits {
        value_occurrences: 0,
        ..LIMITS
    };
    assert_eq!(
        run(&Bounds::new(zero, Cancel::new())),
        Outcome::Completed(true)
    );
    assert_eq!(
        run(&Bounds::new(LIMITS, Cancel::new())),
        Outcome::Completed(true)
    );
    // Its named denial is cancellation, observed before any member is read.
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    assert_eq!(
        run(&Bounds::new(LIMITS, cancel)),
        Outcome::Stopped(Stop::Cancelled {
            cause: CancelCause::Deadline,
        })
    );
}

// ---- generated vectors -----------------------------------------------------

const ALPHABET: [char; 12] = [
    'a', 'e', 'f', '\u{e9}', '\u{301}', '\u{323}', '\u{fb00}', '\u{212b}', '\u{c5}', '\u{1100}',
    '\u{1161}', '\u{ac00}',
];

fn sequences() -> Vec<String> {
    let mut out = vec![String::new()];
    let mut frontier = vec![String::new()];
    for _ in 0..3 {
        frontier = frontier
            .iter()
            .flat_map(|prefix| {
                ALPHABET.iter().map(move |scalar| {
                    let mut next = prefix.clone();
                    next.push(*scalar);
                    next
                })
            })
            .collect();
        out.extend(frontier.iter().cloned());
    }
    out
}

fn oracle(profile: TextProfile, text: &str) -> String {
    match profile {
        UnicodeScalars | BinaryUtf8 => text.to_owned(),
        Nfc => text.nfc().collect(),
        Nfd => text.nfd().collect(),
        Nfkc => text.nfkc().collect(),
        Nfkd => text.nfkd().collect(),
    }
}

fn oracle_length(profile: TextProfile, retained: &str) -> u64 {
    let count = match profile {
        BinaryUtf8 => retained.len(),
        _ => retained.chars().count(),
    };
    u64::try_from(count).unwrap()
}

#[trace(
    "FSpec-TC-186",
    "FSpec-FR-141-AC-1",
    "FSpec-FR-141-AC-3",
    "FSpec-FR-141-AC-4",
    "FSpec-FR-141-AC-6"
)]
#[test]
fn generated_text_profiles_match_the_unicode_17_oracle() {
    let all = sequences();
    assert_eq!(all.len(), 1 + 12 + 144 + 1728);
    for profile in TextProfile::ALL {
        let values: Vec<Text> = all
            .iter()
            .map(|text| {
                let expected = oracle(profile, text);
                let length = oracle_length(profile, &expected);
                let exact = admit(text, &text_type(length, length, profile))
                    .completed()
                    .unwrap();
                assert_eq!(exact.retained(), expected, "{profile:?} {text:?}");
                assert_eq!(u64::try_from(text_length(&exact, profile)).unwrap(), length);
                assert!(matches!(
                    admit(text, &text_type(length + 1, length + 1, profile)),
                    Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                        Refusal::TextLengthOutOfDomain { .. }
                    )))
                ));
                if length > 0 {
                    assert!(matches!(
                        admit(text, &text_type(0, length - 1, profile)),
                        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                            Refusal::TextLengthOutOfDomain { .. }
                        )))
                    ));
                }
                exact
            })
            .collect();
        for (index, left) in values.iter().enumerate() {
            let right = &values[(index * 7 + 13) % values.len()];
            let expected = match profile {
                BinaryUtf8 => left.retained().as_bytes().cmp(right.retained().as_bytes()),
                _ => left.retained().chars().cmp(right.retained().chars()),
            };
            for operator in ComparisonOperator::ALL {
                let holds = match operator {
                    Equal => expected == Ordering::Equal,
                    NotEqual => expected != Ordering::Equal,
                    Less => expected == Ordering::Less,
                    ComparisonOperator::LessOrEqual => expected != Ordering::Greater,
                    ComparisonOperator::Greater => expected == Ordering::Greater,
                    GreaterOrEqual => expected != Ordering::Less,
                };
                assert_eq!(compared(operator, left, right), holds);
            }
        }
    }

    // Deny every admitted charge of a sample of normalizing comparisons.
    for (left, right) in [("e\u{301}\u{323}", "\u{e9}\u{323}"), ("\u{fb00}a", "ffa")] {
        for profile in [Nfc, Nfkd] {
            let (left, right) = (value(left, profile), value(right, profile));
            let expected = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                compare_text(Equal, &left, &right, ctx.bounds(), ctx.builder())
            })
            .unwrap();
            assert!(matches!(expected, Outcome::Completed(_)));
        }
    }
}

#[trace(
    "FSpec-TC-186",
    "FSpec-FR-141-AC-2",
    "FSpec-FR-141-AC-3",
    "FSpec-FR-141-AC-5",
    "FSpec-FR-141-AC-6"
)]
#[test]
fn generated_enums_follow_declaration_identity_and_order() {
    const POOL: [&str; 4] = ["ALPHA", "BETA", "DELTA", "GAMMA"];
    let mut declarations = Vec::new();
    for count in 1..=POOL.len() {
        for rotation in 0..count {
            let mut members: Vec<&str> = POOL[..count].to_vec();
            members.rotate_left(rotation);
            for ordered in [true, false] {
                if !ordered {
                    members.sort_unstable();
                }
                let name = format!("E{count}{rotation}{ordered}");
                let preimage = declaration_preimage(["Example", &name], ordered, &members);
                let admitted = admit_declaration(preimage.clone(), &owners()).unwrap();
                // An owner the selection does not contain is refused.
                assert_eq!(
                    admit_declaration(preimage, &OwnerSelection::new([]))
                        .unwrap_err()
                        .cause,
                    SemanticGraphCause::OwnerNotSelected
                );
                if !ordered && count > 1 {
                    let mut reversed = members.clone();
                    reversed.reverse();
                    assert_eq!(
                        admit_declaration(
                            declaration_preimage(["Example", &name], ordered, &reversed),
                            &owners()
                        )
                        .unwrap_err()
                        .cause,
                        SemanticGraphCause::UnsortedUnorderedMembers
                    );
                }
                declarations.push((admitted, members.clone(), ordered));
            }
        }
    }
    for (declaration, members, ordered) in &declarations {
        let values: Vec<EnumValue> = members
            .iter()
            .map(|case| member(declaration, case))
            .collect();
        for (i, left) in values.iter().enumerate() {
            for (j, right) in values.iter().enumerate() {
                for operator in ComparisonOperator::ALL {
                    let result = enum_compared(operator, left, right);
                    if operator.is_ordering() && !ordered {
                        assert_eq!(
                            result,
                            Err(IllTyped {
                                cause: IllTypedCause::UnorderedEnumOrdering
                            })
                        );
                        continue;
                    }
                    let holds = match operator {
                        Equal => i == j,
                        NotEqual => i != j,
                        Less => i < j,
                        ComparisonOperator::LessOrEqual => i <= j,
                        ComparisonOperator::Greater => i > j,
                        GreaterOrEqual => i >= j,
                    };
                    assert_eq!(result, Ok(holds));
                }
            }
        }
    }
    // Members of different declarations never compare, whatever the spelling.
    for (left, _, _) in &declarations {
        for (right, _, _) in &declarations {
            if left.key() != right.key() {
                assert_eq!(
                    enum_compared(Equal, &member(left, "ALPHA"), &member(right, "ALPHA")),
                    Err(IllTyped {
                        cause: IllTypedCause::DistinctEnumDeclarations
                    })
                );
            }
        }
    }
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-4")]
#[test]
fn t13_scalar_length_is_measured_after_normalization() {
    let one_scalar = admit(E_COMBINING, &text_type(1, 1, Nfc))
        .completed()
        .unwrap();
    assert_eq!(text_length(&one_scalar, Nfc), 1);
    for profile in [Nfd, UnicodeScalars] {
        assert!(
            matches!(
                admit(E_COMBINING, &text_type(1, 1, profile)),
                Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                    Refusal::TextLengthOutOfDomain { .. }
                )))
            ),
            "{profile:?}"
        );
    }
    let decomposed = admit(E_ACUTE, &text_type(2, 2, Nfd)).completed().unwrap();
    assert_eq!(text_length(&decomposed, Nfd), 2);
    assert_eq!(decomposed.retained(), E_COMBINING);
}

const T16: ValueLimits = ValueLimits {
    integer_bits: 0,
    decimal_digits: 0,
    scale_expansion: 0,
    text_input_bytes: 3,
    text_scalars: 2,
    normalized_scalars: 2,
    unit_edges: 0,
    value_occurrences: 1,
};

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-3", "FSpec-FR-141-AC-6")]
#[test]
fn t16_length_refusal_uses_profile_specific_value_limits() {
    let target = text_type(1, 1, Nfd);
    let bounds = Bounds::new(T16, Cancel::new());
    let storage = StorageBudget::new(StorageClass::Workspace, 1 << 24);
    assert!(matches!(
        admit_text(&runtime(E_COMBINING), &target, &bounds, &storage),
        Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
            Refusal::TextLengthOutOfDomain { .. }
        )))
    ));

    let normalized_too_small = Bounds::new(
        ValueLimits {
            normalized_scalars: 1,
            ..T16
        },
        Cancel::new(),
    );
    assert!(matches!(
        admit_text(
            &runtime(E_COMBINING),
            &target,
            &normalized_too_small,
            &storage
        ),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::NormalizedScalars,
            bound: 1,
            needed: Needed::Exact(2),
        })
    ));

    let scalar_too_small = Bounds::new(
        ValueLimits {
            text_scalars: 1,
            ..T16
        },
        Cancel::new(),
    );
    assert!(matches!(
        admit_text(
            &runtime(E_COMBINING),
            &text_type(1, 1, UnicodeScalars),
            &scalar_too_small,
            &storage,
        ),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::TextScalars,
            bound: 1,
            needed: Needed::Exact(2),
        })
    ));

    let bytes_too_small = Bounds::new(
        ValueLimits {
            text_input_bytes: 1,
            ..T16
        },
        Cancel::new(),
    );
    assert!(matches!(
        admit_text(
            &runtime(E_ACUTE),
            &text_type(1, 1, BinaryUtf8),
            &bytes_too_small,
            &storage,
        ),
        Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::TextInputBytes,
            bound: 1,
            needed: Needed::Exact(2),
        })
    ));
}

const T14: ValueLimits = ValueLimits {
    integer_bits: 0,
    decimal_digits: 0,
    scale_expansion: 0,
    text_input_bytes: 5,
    text_scalars: 3,
    normalized_scalars: 0,
    unit_edges: 0,
    value_occurrences: 2,
};

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-4", "FSpec-FR-141-AC-6")]
#[test]
fn t14_non_normalizing_profiles_charge_no_normalization() {
    for profile in [UnicodeScalars, BinaryUtf8] {
        let (left, right) = (value(E_ACUTE, profile), value(E_COMBINING, profile));
        assert_eq!(
            compare_with(T14, Equal, &left, &right).unwrap(),
            Outcome::Completed(false),
            "{profile:?}"
        );
    }
}

#[trace("FSpec-TC-186", "FSpec-FR-141-AC-3", "FSpec-FR-141-AC-5")]
#[test]
fn t15_enum_type_refusals_remain_ill_typed() {
    let unordered = fixture_declaration(["Example", "Status"], false, &["DONE", "READY"]);
    let (ready, done) = (member(&unordered, "READY"), member(&unordered, "DONE"));
    let enum_a = fixture_declaration(["Example", "Status"], true, &["READY", "DONE"]);
    let enum_b = fixture_declaration(["Example", "Phase"], true, &["READY", "DONE"]);
    let (ready_a, ready_b) = (member(&enum_a, "READY"), member(&enum_b, "READY"));
    for (operator, left, right, cause) in [
        (Less, &ready, &done, IllTypedCause::UnorderedEnumOrdering),
        (
            Equal,
            &ready_a,
            &ready_b,
            IllTypedCause::DistinctEnumDeclarations,
        ),
    ] {
        assert_eq!(enum_outcome(operator, left, right), Err(IllTyped { cause }));
    }
}
