// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-146 "Calls, measures and definedness facts": a cardinality
//! measure `decreases(size(s))` decreases across a recursive call that passes
//! a removal filter of `s` under a `contains(s, e)` membership fact.

use filament_eval::FamilyOutcome;
use filament_exact::{Integer, Meter, Outcome, ScalarLimits, Value};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{
    CheckCause, MeasureObligation, PackageDeclarations, SemanticCheckRefusal,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

/// Checks a unit of `declarations` under the complete value profile.
fn check(declarations: &str) -> Result<CheckedPackage, Vec<SemanticCheckRefusal>> {
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         tuple M(Integer, Int[0, 9]);\n\
         {declarations}\n"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the unit assembles");
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .map(CheckedPackage::link)
}

/// Checks `declarations` and evaluates its nullary function `g`.
fn evaluate(declarations: &str) -> Integer {
    let package =
        check(declarations).unwrap_or_else(|refusals| panic!("{declarations}: {refusals:?}"));
    let evaluation = package
        .call(
            &QualifiedName::unqualified("g").expect("g is an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut Meter::new(UNLIMITED),
        )
        .expect("the call runs");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) => value,
        other => panic!("{declarations}: a completed integer, not {other:?}"),
    }
}

/// The measure obligation `declarations` is refused with.
fn refused(declarations: &str) -> MeasureObligation {
    let refusals = match check(declarations) {
        Ok(_) => panic!("{declarations}: admitted"),
        Err(refusals) => refusals,
    };
    match refusals.as_slice() {
        [SemanticCheckRefusal { cause, .. }] => match cause.as_ref() {
            CheckCause::UnprovedDecrease { obligation, .. } => *obligation,
            cause => panic!("{declarations}: one unproved-decrease, not {cause:?}"),
        },
        other => panic!("{declarations}: one unproved-decrease, not {other:?}"),
    }
}

/// `drop` recurses on `argument` under `guard`; `g` calls it on `[1, 2, 3]`.
fn drop(kind: &str, literal: &str, guard: &str, argument: &str) -> String {
    format!(
        "function drop using v(s: {kind}<Int[0, 9]>, e: Int[0, 9]): Integer pure decreases(size(s)) \
         {{ if {guard} then drop({argument}, e) else size(s) }}\n\
         function g using v(): Integer pure {{ drop({literal}[1, 2, 3], 2) }}"
    )
}

/// The removal-filter clauses of FSpec FR-146-AC-15 over every collection
/// kind and every admitted predicate shape, then its refusals. The
/// `not bitIdentical(x, e)` clause over a float element type is not here:
/// the kernel refuses a float collection element (IR-1320).
// IR-1320 tracks the `not bitIdentical(x, e)` float clause of FR-146-AC-15;
// the tag stays in full and that clause is untested until IR-1320 lands.
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-15")]
#[test]
fn a_removal_filter_under_a_membership_fact_decreases_a_cardinality_measure() {
    for (kind, literal) in [
        ("Sequence", "sequence"),
        ("Set", "set"),
        ("Bag", "bag"),
        ("OrderedSet", "orderedSet"),
    ] {
        for predicate in ["x != e", "e != x", "not (x = e)"] {
            let filter = format!("filter(x in s: {predicate})");
            assert_eq!(
                evaluate(&drop(kind, literal, "contains(s, e)", &filter)),
                Integer::from(2_i64),
                "{kind} {predicate}"
            );
        }
        // The filter inside a same-kind conversion keeps its bound count.
        let converted = format!("convert<{kind}<Int[0, 9]>>(filter(x in s: x != e))");
        assert_eq!(
            evaluate(&drop(kind, literal, "contains(s, e)", &converted)),
            Integer::from(2_i64),
            "{kind} convert"
        );
    }

    // `not contains(d, x)` under a further `contains(d, e)` fact.
    assert_eq!(
        evaluate(
            "function drop using v(s: Set<Int[0, 9]>, d: Set<Int[0, 9]>, e: Int[0, 9]): Integer \
             pure decreases(size(s)) \
             { if contains(s, e) and contains(d, e) then drop(filter(x in s: not contains(d, x)), d, e) \
             else size(s) }\n\
             function g using v(): Integer pure { drop(set[1, 2, 3], set[2, 3], 2) }"
        ),
        Integer::from(1_i64)
    );

    // A lexicographic tuple mixing a cardinality and an integer position
    // decreases by the earlier-equal rule.
    let lexicographic = |shrink: &str, count: &str| {
        format!(
            "function lex using v(s: Set<Int[0, 9]>, n: Int[0, 9], e: Int[0, 9]): Integer \
             pure decreases(M(size(s), n)) \
             {{ if contains(s, e) then lex({shrink}, 9, e) else if n > 0 then lex(s, {count}, e) else size(s) }}\n\
             function g using v(): Integer pure {{ lex(set[1, 2, 3], 3, 2) }}"
        )
    };
    assert_eq!(
        evaluate(&lexicographic("filter(x in s: x != e)", "n - 1")),
        Integer::from(2_i64)
    );
    assert_eq!(
        refused(&lexicographic("filter(x in s: x != e)", "n")),
        MeasureObligation::Decrease
    );

    for (guard, argument) in [
        // `s` unchanged.
        ("contains(s, e)", "s"),
        // A removal filter without the membership fact.
        ("size(s) > 0", "filter(x in s: x != e)"),
        // A filter of another predicate shape.
        ("contains(s, e)", "filter(x in s: x < e)"),
        ("contains(s, e)", "filter(x in s: x = e)"),
        // A removal of a non-stable `e`.
        ("contains(s, e) and e < 9", "filter(x in s: x != e + 1)"),
    ] {
        assert_eq!(
            refused(&drop("Set", "set", guard, argument)),
            MeasureObligation::Decrease,
            "{guard} / {argument}"
        );
    }

    // `size` of a non-parameter operand is not a measure element.
    assert_eq!(
        refused(
            "function drop using v(s: Set<Int[0, 9]>, e: Int[0, 9]): Integer \
             pure decreases(size(filter(x in s: true))) \
             { if contains(s, e) then drop(filter(x in s: x != e), e) else 0 }"
        ),
        MeasureObligation::MeasureKind
    );
    // One position holding a cardinality element in one function and an
    // integer element in another of its component.
    assert_eq!(
        refused(
            "function f using v(s: Set<Int[0, 9]>, n: Int[0, 9], e: Int[0, 9]): Integer \
             pure decreases(size(s)) { if contains(s, e) then h(filter(x in s: x != e), n, e) else 0 }\n\
             function h using v(s: Set<Int[0, 9]>, n: Int[0, 9], e: Int[0, 9]): Integer \
             pure decreases(n) { if n > 0 then f(s, n - 1, e) else 0 }"
        ),
        MeasureObligation::MeasureKind
    );
}

/// QSL-1824: a pass-through argument widened to a wider integer parameter is
/// an exact `ConvertScalar` of the caller's parameter. It is still the equal
/// element of a lexicographic measure, so the second element's decrease
/// proves the cycle (FR-065-AC-9).
#[trace("TC-376", "FR-065-AC-9")]
#[test]
fn a_widened_pass_through_argument_is_still_an_equal_measure_element() {
    let declarations = "\
        function f using v(a: Int[0, 9], n: Int[0, 9]): Integer pure decreases(M(a, n)) \
        { if n > 0 then h(a, n - 1) else 0 }\n\
        function h using v(x: Int[0, 100], n: Int[0, 9]): Integer pure decreases(M(x, n)) \
        { if x <= 9 and n > 0 then f(x, n - 1) else 0 }\n\
        function g using v(): Integer pure { f(3, 3) }";
    assert_eq!(evaluate(declarations), Integer::from(0_i64));
}

/// `walk` recurses on `argument` under `guard`; `g` calls it on `[1, 2, 3]`.
fn walk(kind: &str, literal: &str, bound: &str, guard: &str, argument: &str) -> String {
    format!(
        "function walk using v(s: {kind}<Int[0, 9]>{bound}, e: Int[0, 9]): Integer pure \
         decreases(size(s)) {{ if {guard} then 1 + walk({argument}, e) else 0 }}\n\
         function g using v(): Integer pure {{ walk({literal}[1, 2, 3], 2) }}"
    )
}

/// The one-occurrence removal and tail clauses of FSpec FR-146-AC-16 over
/// the collection kinds each admits, then its refusals.
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-16")]
#[test]
fn a_one_occurrence_removal_or_tail_decreases_a_cardinality_measure() {
    // `removeOne(s, e)` under `contains(s, e)`: every collection kind.
    for (kind, literal) in [
        ("Sequence", "sequence"),
        ("Set", "set"),
        ("Bag", "bag"),
        ("OrderedSet", "orderedSet"),
    ] {
        assert_eq!(
            evaluate(&walk(
                kind,
                literal,
                "",
                "contains(s, e)",
                "removeOne(s, e)"
            )),
            Integer::from(1_i64),
            "{kind} removeOne"
        );
        let converted = format!("convert<{kind}<Int[0, 9]>>(removeOne(s, e))");
        assert_eq!(
            evaluate(&walk(kind, literal, "", "contains(s, e)", &converted)),
            Integer::from(1_i64),
            "{kind} convert removeOne"
        );
    }
    // `dropFirst(s)` under each fact form that proves `size(s) >= 1`.
    for (kind, literal) in [("Sequence", "sequence"), ("OrderedSet", "orderedSet")] {
        for guard in [
            "size(s) > 0",
            "size(s) >= 1",
            "1 <= size(s)",
            "contains(s, e)",
        ] {
            assert_eq!(
                evaluate(&walk(kind, literal, "", guard, "dropFirst(s)")),
                Integer::from(if guard == "contains(s, e)" { 2_i64 } else { 3 }),
                "{kind} dropFirst under {guard}"
            );
        }
        let converted = format!("convert<{kind}<Int[0, 9]>>(dropFirst(s))");
        assert_eq!(
            evaluate(&walk(kind, literal, "", "size(s) > 0", &converted)),
            Integer::from(3_i64),
            "{kind} convert dropFirst"
        );
    }
    // A declared minimum of at least 1 is the size fact, with no guard.
    assert_eq!(
        evaluate(
            "function walk using v(s: Sequence<Int[0, 9]>[1, 5]): Integer pure decreases(size(s)) \
             { if size(s) > 1 then 1 + walk(convert<Sequence<Int[0, 9]>[1, 5]>(dropFirst(s))) else 0 }\n\
             function g using v(): Integer pure { walk(sequence[1, 2, 3]) }"
        ),
        Integer::from(2_i64)
    );
    assert!(check(
        "function walk using v(s: Sequence<Int[0, 9]>[1, 5]): Integer pure decreases(size(s)) \
             { if true then 0 else walk(convert<Sequence<Int[0, 9]>[1, 5]>(dropFirst(s))) }"
    )
    .is_ok());

    for (kind, literal, guard, argument) in [
        // `dropFirst` without the size fact.
        ("Sequence", "sequence", "true", "dropFirst(s)"),
        // A fact that does not exclude zero.
        ("Sequence", "sequence", "size(s) >= 0", "dropFirst(s)"),
        ("Sequence", "sequence", "size(s) < 5", "dropFirst(s)"),
        ("OrderedSet", "orderedSet", "true", "dropFirst(s)"),
        // `removeOne` without the membership fact.
        ("Sequence", "sequence", "size(s) > 0", "removeOne(s, e)"),
        ("Bag", "bag", "true", "removeOne(s, e)"),
        // `removeOne` of a non-stable `e`.
        (
            "Bag",
            "bag",
            "contains(s, e) and e < 9",
            "removeOne(s, e + 1)",
        ),
        // The membership fact is about another element.
        ("Set", "set", "contains(s, 3)", "removeOne(s, e)"),
        // The same collection.
        ("Sequence", "sequence", "size(s) > 0", "s"),
        // A collection that can grow.
        (
            "Sequence",
            "sequence",
            "size(s) > 0",
            "(let q: Sequence<Int[0, 9]> = sequence[e, e, e] in dropFirst(q))",
        ),
        (
            "Sequence",
            "sequence",
            "size(s) > 0",
            "(let q: Sequence<Int[0, 9]> = sequence[e, e, e] in q)",
        ),
    ] {
        assert_eq!(
            refused(&walk(kind, literal, "", guard, argument)),
            MeasureObligation::Decrease,
            "{kind} {guard} / {argument}"
        );
    }
    // The size fact of a different collection does not discharge it.
    assert_eq!(
        refused(
            "function walk using v(s: Sequence<Int[0, 9]>, t: Sequence<Int[0, 9]>): Integer \
             pure decreases(size(s)) { if size(t) > 0 then 1 + walk(dropFirst(s), t) else 0 }"
        ),
        MeasureObligation::Decrease
    );
}
