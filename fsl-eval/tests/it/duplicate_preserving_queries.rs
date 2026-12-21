// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-046-AC-3 (TC-127): sequence queries over the items `[2, 2, 3]` keep
//! duplicates and source order, and `size`, `count` and `sum` read them, on
//! the checked route: source text through S1, S2, the assembler and the
//! checker, then the evaluator.

use filament_eval::FamilyOutcome;
use filament_exact::{Integer, Outcome, UnitId, Value};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::{kernel, route};

fn copy(integer: &Integer) -> Integer {
    kernel::built(integer.checked_copy(&kernel::bounds(), &kernel::storage()))
}

fn integers_of(items: &[i64]) -> Vec<Integer> {
    items.iter().copied().map(Integer::from).collect()
}

/// A copy of `unit` under the roomy fixture bounds.
fn unit_copy(unit: &UnitId) -> UnitId {
    match unit {
        UnitId::Declared(key) => UnitId::Declared(key.clone()),
        UnitId::Compound(terms) => kernel::built(UnitId::from_compound_terms(
            terms
                .iter()
                .map(|(key, exponent)| (key.clone(), copy(exponent)))
                .collect(),
            &kernel::bounds(),
            &kernel::storage(),
        )),
    }
}

/// Independently authored domains: `Amount` items 1 to 20, a sequence of
/// at most five of them, a `Total` of 0 to 100 and a `Count` of 0 to 5.
const UNIT: &str = "type Amount = Int[1, 20];\n\
    type Total = Int[0, 100];\n\
    type Count = Int[0, 5];\n\
    function amounts using v(): Sequence<Amount>[0, 5] pure { sequence[2, 2, 3] }\n\
    function twos using v(): Sequence<Amount>[0, 5] pure \
        { filter(x in amounts(): x = 2) }\n\
    function flags using v(): Sequence<Boolean>[0, 5] pure \
        { map(x in amounts(): x = 2) }\n\
    function length using v(): Count pure { size(amounts()) }\n\
    function twos_counted using v(): Count pure { count<Count>(x in amounts(): x = 2) }\n\
    function summed using v(): Total pure { sum<Total>(x in amounts(): x) }\n";

fn package() -> CheckedPackage {
    package_of(UNIT)
}

fn package_of(declarations: &str) -> CheckedPackage {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{declarations}"
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = crate::support::kernel::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the assembler builds the package declarations");
    CheckedPackage::link(
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &fsl_eval::value::S6aRewardEvaluator,
            )
            .expect("the package checks"),
    )
}

fn call(package: &CheckedPackage, name: &str) -> Value {
    let evaluation = package
        .call(
            &QualifiedName::unqualified(
                name,
                &crate::support::kernel::bounds(),
                &crate::support::kernel::storage(),
            )
            .expect("an identifier"),
            Vec::new(),
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .unwrap_or_else(|error| panic!("the {name} call runs: {error:?}"));
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => value,
        other => panic!("{name}: a completed value, not {other:?}"),
    }
}

fn integers(value: &Value) -> Vec<Integer> {
    let Value::Collection(collection) = value else {
        panic!("a collection, not {value:?}");
    };
    collection
        .elements()
        .iter()
        .map(|element| match element {
            Value::Integer(integer) => copy(integer),
            other => panic!("an integer, not {other:?}"),
        })
        .collect()
}

fn booleans(value: &Value) -> Vec<bool> {
    let Value::Collection(collection) = value else {
        panic!("a collection, not {value:?}");
    };
    collection
        .elements()
        .iter()
        .map(|element| match element {
            Value::Boolean(truth) => *truth,
            other => panic!("a Boolean, not {other:?}"),
        })
        .collect()
}

fn integer_of(value: &Value) -> Integer {
    match value {
        Value::Integer(integer) => copy(integer),
        other => panic!("an integer, not {other:?}"),
    }
}

/// FR-046-AC-3 (TC-127), the part that runs on the checked route: over the
/// items `[2, 2, 3]`, `filter` and `map` keep the duplicate and the source
/// order, and size is 3, the count of 2 is 2 and the sum is 7, evaluated from
/// source text through the checker and `CheckedPackage::link`. The nominal
/// unit `U` is [`duplicate_items_of_a_nominal_unit_survive_the_queries`].
#[trace("FR-046-AC-3", "TC-127")]
#[test]
fn duplicate_items_survive_the_queries_and_size_count_and_sum_read_them() {
    let package = package();
    let amounts: Vec<Integer> = integers_of(&[2, 2, 3]);
    assert_eq!(integers(&call(&package, "amounts")), amounts);
    assert_eq!(
        integers(&call(&package, "twos")),
        integers_of(&[2, 2]),
        "filter keeps both 2s"
    );
    assert_eq!(
        booleans(&call(&package, "flags")),
        [true, true, false],
        "map keeps one result per item, in order"
    );
    assert_eq!(integer_of(&call(&package, "length")), Integer::from(3_i64));
    assert_eq!(
        integer_of(&call(&package, "twos_counted")),
        Integer::from(2_i64)
    );
    assert_eq!(integer_of(&call(&package, "summed")), Integer::from(7_i64));
}

/// The same domains over the nominal unit `U`: `Amount` is `Quantity<U, Int[1, 20]>`,
/// `Total` is `Quantity<U, Int[0, 100]>` and `Count` stays `Int[0, 5]`. A carried
/// quantity is not summable, so the sum reads each item back as `Quantity<U>`
/// (FR-497 "Type identity").
const UNIT_U: &str = "dimension D;\n\
    unit U : D = rational(1, 1);\n\
    type Amount = Quantity<U, Int[1, 20]>;\n\
    type Total = Quantity<U, Int[0, 100]>;\n\
    type Plain = Quantity<U>;\n\
    type Count = Int[0, 5];\n\
    function two using v(): Amount pure { convert<Amount>(2 U) }\n\
    function three using v(): Amount pure { convert<Amount>(3 U) }\n\
    function amounts using v(): Sequence<Amount>[0, 5] pure { sequence[two(), two(), three()] }\n\
    function plain using v(): Sequence<Plain>[0, 5] pure \
        { map(x in amounts(): convert<Plain>(x)) }\n\
    function twos using v(): Sequence<Plain>[0, 5] pure \
        { filter(x in plain(): x = 2 U) }\n\
    function flags using v(): Sequence<Boolean>[0, 5] pure \
        { map(x in plain(): x = 2 U) }\n\
    function length using v(): Count pure { size(amounts()) }\n\
    function twos_counted using v(): Count pure { count<Count>(x in plain(): x = 2 U) }\n\
    function summed using v(): Total pure { convert<Total>(sum<Plain>(x in plain(): x)) }\n";

/// The `(numerator, denominator)` of each quantity of a collection and the
/// unit each carries.
fn quantities(value: &Value) -> Vec<((Integer, Integer), filament_exact::UnitId)> {
    let Value::Collection(collection) = value else {
        panic!("a collection, not {value:?}");
    };
    collection
        .elements()
        .iter()
        .map(|element| match element {
            Value::Quantity(quantity) => {
                let magnitude = quantity.magnitude();
                (
                    (copy(magnitude.numerator()), copy(magnitude.denominator())),
                    unit_copy(quantity.unit()),
                )
            }
            other => panic!("a quantity, not {other:?}"),
        })
        .collect()
}

/// FR-046-AC-3 (TC-127), the nominal-unit half: over `Amount` 1 to 20 of the
/// unit `U`, N = 5, `Total` 0 to 100 of `U` and `Count` 0 to 5, `[2 U, 2 U, 3 U]`
/// keeps the duplicate and the order through `filter` and `map`, and size is 3,
/// the count of `2 U` is 2 and the sum is `7 U`. The expected values are
/// literals, and every quantity carries the one unit `U`.
///
/// The admitted-artifact leg is not here: FR-531's capability inventory lists
/// `call` by `QualifiedName` as unmet parity on the bytes-only route (the
/// package holds no source declaration name), so a function's value cannot be
/// read from the admitted artifact; only a protocol slot or temporal evidence
/// can, and no query-bearing slot fixture exists yet.
#[trace("TC-127")]
#[test]
fn duplicate_items_of_a_nominal_unit_survive_the_queries() {
    let package = package_of(UNIT_U);
    let amounts = call(&package, "amounts");
    let Value::Collection(collection) = &amounts else {
        panic!("a collection, not {amounts:?}");
    };
    assert_eq!(
        collection.collection_type().element(),
        &kernel::built(filament_exact::ValueType::carried_quantity(
            filament_exact::CarriedQuantityType::new(
                unit_copy(&quantities(&amounts)[0].1),
                filament_exact::QuantityCarrier::Integer {
                    domain: kernel::built(kernel::interval(
                        Integer::from(1_i64),
                        Integer::from(20_i64)
                    )),
                    rounding: filament_exact::RoundingMode::Exact,
                },
            ),
            &kernel::bounds(),
            &kernel::storage(),
        )),
        "the items are Amount, 1 to 20 of U"
    );
    let unit = unit_copy(&quantities(&amounts)[0].1);
    let of = |numbers: &[i64]| -> Vec<((Integer, Integer), filament_exact::UnitId)> {
        numbers
            .iter()
            .map(|n| ((Integer::from(*n), Integer::one()), unit_copy(&unit)))
            .collect()
    };
    assert_eq!(quantities(&amounts), of(&[2, 2, 3]));
    assert_eq!(quantities(&call(&package, "plain")), of(&[2, 2, 3]));
    assert_eq!(
        quantities(&call(&package, "twos")),
        of(&[2, 2]),
        "filter keeps both 2 U"
    );
    assert_eq!(booleans(&call(&package, "flags")), [true, true, false]);
    assert_eq!(integer_of(&call(&package, "length")), Integer::from(3_i64));
    assert_eq!(
        integer_of(&call(&package, "twos_counted")),
        Integer::from(2_i64)
    );
    let Value::Quantity(total) = call(&package, "summed") else {
        panic!("the sum is a quantity");
    };
    assert_eq!(
        (
            copy(total.magnitude().numerator()),
            copy(total.magnitude().denominator())
        ),
        (Integer::from(7_i64), Integer::one())
    );
    assert_eq!(total.unit(), &unit, "the total is 7 U");
}

/// The domains of [`UNIT`] with the literal items `items` in that order.
fn plain_source(items: &[i64; 3]) -> String {
    UNIT.replace(
        "sequence[2, 2, 3]",
        &format!("sequence[{}, {}, {}]", items[0], items[1], items[2]),
    )
}

/// The domains of [`UNIT_U`] with the items `items` in that order.
fn unit_source(items: &[i64; 3]) -> String {
    UNIT_U.replace(
        "sequence[two(), two(), three()]",
        &format!(
            "sequence[convert<Amount>({} U), convert<Amount>({} U), convert<Amount>({} U)]",
            items[0], items[1], items[2]
        ),
    )
}

/// FR-046-AC-3 (TC-127): source order is kept, not sorted. `[3, 2, 2]` and
/// `[2, 3, 2]` come back in exactly the written order through the items,
/// `filter` and `map`, with the duplicates, and size, count and sum read them;
/// a sort anywhere in the evaluator would reorder them and fail.
#[trace("TC-127")]
#[test]
fn unsorted_items_keep_their_written_order_with_and_without_the_unit() {
    for items in [[3_i64, 2, 2], [2, 3, 2], [2, 2, 3]] {
        let expected_flags: Vec<bool> = items.iter().map(|item| *item == 2).collect();
        let expected_twos = integers_of(&[2, 2]);

        let package = package_of(&plain_source(&items));
        assert_eq!(
            integers(&call(&package, "amounts")),
            integers_of(&items),
            "{items:?}"
        );
        assert_eq!(
            integers(&call(&package, "twos")),
            expected_twos,
            "{items:?}"
        );
        assert_eq!(
            booleans(&call(&package, "flags")),
            expected_flags,
            "{items:?}"
        );
        assert_eq!(integer_of(&call(&package, "length")), Integer::from(3_i64));
        assert_eq!(
            integer_of(&call(&package, "twos_counted")),
            Integer::from(2_i64)
        );
        assert_eq!(integer_of(&call(&package, "summed")), Integer::from(7_i64));

        let package = package_of(&unit_source(&items));
        let amounts = call(&package, "amounts");
        let unit = unit_copy(&quantities(&amounts)[0].1);
        let of = |numbers: &[i64]| -> Vec<((Integer, Integer), filament_exact::UnitId)> {
            numbers
                .iter()
                .map(|n| ((Integer::from(*n), Integer::one()), unit_copy(&unit)))
                .collect()
        };
        assert_eq!(quantities(&amounts), of(&items), "{items:?}");
        assert_eq!(
            quantities(&call(&package, "plain")),
            of(&items),
            "{items:?}"
        );
        assert_eq!(
            quantities(&call(&package, "twos")),
            of(&[2, 2]),
            "{items:?}"
        );
        assert_eq!(
            booleans(&call(&package, "flags")),
            expected_flags,
            "{items:?}"
        );
        assert_eq!(integer_of(&call(&package, "length")), Integer::from(3_i64));
        assert_eq!(
            integer_of(&call(&package, "twos_counted")),
            Integer::from(2_i64)
        );
        let Value::Quantity(total) = call(&package, "summed") else {
            panic!("the sum is a quantity");
        };
        assert_eq!(total.magnitude().numerator(), &Integer::from(7_i64));
    }
}
