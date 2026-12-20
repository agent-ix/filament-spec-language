// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142-AC-10 and TC-187 U25 through the public checked-frame evaluator.

use filament_checked::node::NodeKind;
use filament_eval::{Evaluation, FamilyOutcome};
use filament_exact::{Integer, Outcome, Quantity, Rational, UnitId, Value, ValueLimits, ValueType};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::value::evaluate_closed_with_frame;
use fsl_forms::{BuiltinType, ClauseKind, Expression, TypeForm};
use fsl_semantics::check::CheckCause;
use ix_trace_rs::trace;

use super::quantity_literals::package_with;
use crate::support::{kernel, route};

fn one() -> Rational {
    kernel::whole(Integer::one())
}

/// A copy of `unit` under the roomy fixture bounds.
fn unit_copy(unit: &UnitId) -> UnitId {
    match unit {
        UnitId::Declared(key) => UnitId::Declared(key.clone()),
        UnitId::Compound(terms) => kernel::built(UnitId::from_compound_terms(
            terms
                .iter()
                .map(|(key, exponent)| {
                    (
                        key.clone(),
                        kernel::built(exponent.checked_copy(&kernel::bounds(), &kernel::storage())),
                    )
                })
                .collect(),
            &kernel::bounds(),
            &kernel::storage(),
        )),
    }
}

/// A copy of the parameter list `parameters`.
fn parameters_copy(parameters: &[(String, ValueType)]) -> Vec<(String, ValueType)> {
    parameters
        .iter()
        .map(|(name, value_type)| {
            (
                name.clone(),
                kernel::built(value_type.checked_copy(&kernel::bounds(), &kernel::storage())),
            )
        })
        .collect()
}

const SOURCE: &str = "\
    dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    dimension Length;\n\
    unit m : Length = rational(1, 1);\n\
    dimension Mass;\n\
    unit kg : Mass = rational(1, 1);\n\
    dimension Torque = Mass * Length ^ 2 / Time ^ 2;\n\
    unit N_m : Torque = rational(1, 1);\n\
    dimension Energy = Mass * Length ^ 2 / Time ^ 2;\n\
    unit J : Energy = rational(1, 1);\n\
    function form_compound using v(n: Quantity<N_m>, metre: Quantity<m>, kilogram: Quantity<kg>, second: Quantity<s>, joule: Quantity<J>): Boolean pure {\
        1 kg * 1 m * 1 m / 1 s / 1 s = 1 kg * 1 m * 1 m / 1 s / 1 s }\n";

fn evaluated(evaluation: Evaluation) -> Outcome<Value> {
    match evaluation.outcome {
        FamilyOutcome::Evaluated(outcome) => outcome,
        other => panic!("expected kernel evaluation, got {other:?}"),
    }
}

fn convert_to(name: &str) -> Expression {
    convert_from_to(name, "q")
}

fn convert_from_to(name: &str, source: &str) -> Expression {
    Expression::convert(
        TypeForm::builtin(
            BuiltinType::Quantity,
            fsl_foundation::Span { start: 0, end: 0 },
        )
        .with_arguments(vec![TypeForm::name(
            name,
            fsl_foundation::Span { start: 0, end: 0 },
        )]),
        Expression::name(source.to_owned()),
    )
}

/// TC-187 U25's full pivot sequence uses two checker-produced conversion
/// nodes in the original parameter frame. Each leg completes under the value
/// bounds of its own U25 conversion.
#[trace("FR-497-AC-9", "TC-1287", "FSpec-FR-142-AC-10", "FSpec-TC-187")]
#[test]
fn checked_conversions_run_the_compound_pivot_in_the_retained_frame() {
    let package = package_with(SOURCE).expect("the compound fixture checks");
    let graph = package.checked();
    let function = graph
        .functions()
        .function_state(0)
        .expect("the compound producer exists");
    let NodeKind::Equality(_, _, _, right) = function.body().kind() else {
        panic!("the producer's root is its equality");
    };
    let compound_node = function.body().at(*right);
    let ValueType::Quantity(compound_unit) = compound_node.value_type() else {
        panic!("the compound node has a quantity result");
    };
    let callable = graph
        .functions()
        .callable("form_compound")
        .expect("the producer is callable");
    let ValueType::Quantity(n_m) = &callable.parameters()[0].1 else {
        panic!("the producer receives N_m");
    };
    let ValueType::Quantity(metre) = &callable.parameters()[1].1 else {
        panic!("the producer also receives metres");
    };
    let ValueType::Quantity(kilogram) = &callable.parameters()[2].1 else {
        panic!("the producer also receives kilograms");
    };
    let ValueType::Quantity(second) = &callable.parameters()[3].1 else {
        panic!("the producer also receives seconds");
    };
    let ValueType::Quantity(joule) = &callable.parameters()[4].1 else {
        panic!("the producer also receives joules");
    };
    let UnitId::Compound(compound_terms) = compound_unit else {
        panic!("the pivot target is compound");
    };
    let mut expected_terms = vec![
        (
            kilogram
                .declared_key()
                .expect("kilogram has a declared identity")
                .clone(),
            Integer::one(),
        ),
        (
            metre
                .declared_key()
                .expect("metre has a declared identity")
                .clone(),
            Integer::from(2_i64),
        ),
        (
            second
                .declared_key()
                .expect("second has a declared identity")
                .clone(),
            Integer::from(-2_i64),
        ),
    ];
    expected_terms.sort_by(|left, right| left.0.cmp(&right.0));
    assert_eq!(compound_terms.as_slice(), expected_terms.as_slice());
    let arguments = || {
        vec![
            Value::Quantity(Quantity::new(one(), unit_copy(n_m))),
            Value::Quantity(Quantity::new(one(), unit_copy(metre))),
            Value::Quantity(Quantity::new(one(), unit_copy(kilogram))),
            Value::Quantity(Quantity::new(one(), unit_copy(second))),
            Value::Quantity(Quantity::new(one(), unit_copy(joule))),
        ]
    };

    let named_dimension_mismatch = package
        .checker_record()
        .check_clause_expression(
            vec![("n".to_owned(), ValueType::Quantity(unit_copy(n_m)))],
            &convert_from_to("J", "n"),
            None,
            ClauseKind::Body,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect_err("Torque-to-Energy conversion refuses despite equal base dimensions");
    assert!(matches!(
        named_dimension_mismatch.cause.as_ref(),
        CheckCause::IllTyped(_)
    ));

    let literal_result = evaluated(
        evaluate_closed_with_frame(
            &package,
            compound_node,
            function.slots(),
            arguments(),
            function.formed_units(),
            &mut route::root(&route::bounds()),
        )
        .expect("the checked compound quantity literal evaluates in the genuine function frame"),
    );
    let Outcome::Completed(Value::Quantity(compound_literal)) = literal_result else {
        panic!("the compound quantity literal evaluates: {literal_result:?}");
    };
    assert_eq!(compound_literal.unit(), compound_unit);
    assert_eq!(compound_literal.magnitude(), &one());

    let first_conversion = package
        .checker_record()
        .check_quantity_conversion(
            parameters_copy(callable.parameters()),
            &Expression::name("n".to_owned()),
            unit_copy(compound_unit),
            ClauseKind::Body,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect("the retained compound target admits the first U25 conversion");

    // Each leg converts one unit-1 magnitude: one integer bit, one unit
    // edge and one value occurrence are its whole value-size need.
    let conversion_bounds = route::bounds_of(ValueLimits {
        integer_bits: 1,
        decimal_digits: 0,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 1,
        value_occurrences: 1,
    });
    let first_result = evaluated(
        evaluate_closed_with_frame(
            &package,
            first_conversion.term().body().root(),
            first_conversion.term().slots(),
            arguments(),
            first_conversion.term().formed_units(),
            &mut route::root(&conversion_bounds),
        )
        .expect("N_m converts to the checked compound pivot in the bound frame"),
    );
    let Outcome::Completed(Value::Quantity(compound_value)) = first_result else {
        panic!("the first conversion returns the compound pivot: {first_result:?}");
    };
    assert_eq!(compound_value.unit(), compound_unit);
    assert_eq!(compound_value.magnitude(), &one());

    let second_conversion = package
        .checker_record()
        .check_clause_expression(
            vec![(
                "q".to_owned(),
                ValueType::Quantity(unit_copy(compound_unit)),
            )],
            &convert_to("J"),
            None,
            ClauseKind::Body,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect("the retained compound source admits the second U25 conversion");
    let second_result = evaluated(
        evaluate_closed_with_frame(
            &package,
            second_conversion.term().body().root(),
            second_conversion.term().slots(),
            vec![Value::Quantity(compound_value)],
            second_conversion.term().formed_units(),
            &mut route::root(&conversion_bounds),
        )
        .expect("the compound pivot converts to J in its bound frame"),
    );
    let Outcome::Completed(Value::Quantity(joule)) = second_result else {
        panic!("the second conversion returns J: {second_result:?}");
    };
    let ValueType::Quantity(joule_unit) = second_conversion.term().body().root().value_type()
    else {
        panic!("the checked second conversion targets a quantity");
    };
    assert_eq!(joule.unit(), joule_unit);
    assert_eq!(joule.magnitude(), &one());

    let unknown_compound = kernel::built(UnitId::from_compound_terms(
        vec![(crate::support::ids::node_key([0xAB]), Integer::one())],
        &kernel::bounds(),
        &kernel::storage(),
    ));
    let unknown = package
        .checker_record()
        .check_quantity_conversion(
            parameters_copy(callable.parameters()),
            &Expression::name("n".to_owned()),
            unknown_compound,
            ClauseKind::Body,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect_err("an unretained compound target refuses during checking");
    assert!(matches!(unknown.cause.as_ref(), CheckCause::IllTyped(_)));

    let mismatch = package
        .checker_record()
        .check_quantity_conversion(
            parameters_copy(callable.parameters()),
            &Expression::name("n".to_owned()),
            unit_copy(metre),
            ClauseKind::Body,
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect_err("an N_m quantity cannot convert to Length");
    assert!(
        matches!(mismatch.cause.as_ref(), CheckCause::IllTyped(_)),
        "incompatible Energy-to-Length target has a typed refusal: {mismatch:?}"
    );
}
