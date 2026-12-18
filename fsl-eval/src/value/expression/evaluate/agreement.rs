// SPDX-License-Identifier: AGPL-3.0-or-later
//! Agreement of the evaluator's scalar decisions under sufficient accounting.
use super::{short_circuit, Connective};
use filament_exact::{
    evaluate_boolean, retain_boolean, BooleanConnective, Meter, Outcome, ScalarLimits,
};
use ix_trace_rs::trace;
use std::mem::ManuallyDrop;

fn meter() -> Meter {
    Meter::new(ScalarLimits {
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
    })
}

#[derive(Clone, Copy, PartialEq)]
enum Halt {
    Refused,
    Undefined,
}

#[trace("FSpec-FR-006-AC-1")]
#[kani::proof]
fn connectives() {
    let left: bool = kani::any();
    let right: bool = kani::any();
    let (op, reference) = match kani::any::<u8>() {
        0 => (Connective::And, BooleanConnective::And(left, right)),
        1 => (Connective::Or, BooleanConnective::Or(left, right)),
        _ => (Connective::Implies, BooleanConnective::Implies(left, right)),
    };
    let decided = short_circuit(&op, left);
    let retained = retain_boolean(decided.unwrap_or(right), &mut meter()).unwrap();
    let truth = ManuallyDrop::new(evaluate_boolean(reference, &mut meter()));
    assert!(matches!(&*truth,Outcome::Completed(value) if *value==retained));

    // A stopped right operand propagates only when it is read. Distinguish
    // the two stops even though their payloads never enter this decision.
    let halt = if kani::any() {
        Halt::Refused
    } else {
        Halt::Undefined
    };
    let mut read = false;
    let mut rhs = || -> Result<bool, Halt> {
        read = true;
        Err(halt)
    };
    let machine = (|| -> Result<bool, Halt> {
        Ok(match op {
            Connective::And => left && rhs()?,
            Connective::Or => left || rhs()?,
            Connective::Implies => !left || rhs()?,
        })
    })();
    assert!(read == decided.is_none());
    assert!(machine == decided.ok_or(halt));
    kani::cover!(!read && halt == Halt::Refused);
    kani::cover!(!read && halt == Halt::Undefined);
    kani::cover!(read && halt == Halt::Refused);
    kani::cover!(read && halt == Halt::Undefined);
}

fn unexpected_general_conversion(
    _: &super::ValueType,
    _: &super::ValueType,
    _: &super::UnitScope<'_>,
) -> bool {
    panic!("integer pair entered general conversion")
}

fn unexpected_decimal(_: &super::Integer, _: u64, _: &super::Integer) -> core::cmp::Ordering {
    panic!("integer conversion entered decimal comparison")
}

// The public operand_value dispatch establishes the input of this step.
// Use its source-before-target postcondition for all integer shapes.
#[trace("FR-093-AC-67")]
#[kani::proof]
#[kani::stub(
    filament_semantic_value::declaration::general_equality_conversion,
    unexpected_general_conversion
)]
#[kani::stub(filament_exact::compare_shifted, unexpected_decimal)]
fn integer_refusal_mapping() {
    use super::{
        standalone_conversion, Integer, IntegerInterval, Refusal, Stop, UnitScope, Value, ValueType,
    };
    use filament_exact::CheckedInvariantCause::{
        EqualityOperandSourceNotAdmitted, EqualityOperandTargetNotAdmitted,
    };
    use filament_semantic_value::quantity::UnitTable;
    let n = i128::from(kani::any::<i64>());
    let (a, b, c, d): (i128, i128, i128, i128) = kani::any();
    kani::assume(a <= b && c <= d);
    let unbounded = ManuallyDrop::new(ValueType::Integer);
    let source = ManuallyDrop::new(ValueType::Int(
        IntegerInterval::new(a.into(), b.into()).unwrap(),
    ));
    let target = ManuallyDrop::new(ValueType::Int(
        IntegerInterval::new(c.into(), d.into()).unwrap(),
    ));
    let table = ManuallyDrop::new(UnitTable::default());
    let units = ManuallyDrop::new(UnitScope::new(&table));
    let accepted_source = a <= n && n <= b;
    let accepted_target = c <= n && n <= d;
    // Concrete type tags keep unrelated recursive variants out of the formula.
    let check = |source: &ValueType, target: &ValueType, source_ok: bool, target_ok: bool| {
        // Keep each discriminant concrete through the production call.
        // A merged Result forces symex to expand drops for unrelated Values.
        if !source_ok {
            let input = Err(Stop::Refused(Refusal::CheckedInvariant {
                cause: EqualityOperandSourceNotAdmitted,
            }));
            let actual = ManuallyDrop::new(standalone_conversion(input, source, target, &units));
            assert!(matches!(
                &*actual,
                Err(Stop::Refused(Refusal::CheckedInvariant {
                    cause: EqualityOperandSourceNotAdmitted,
                }))
            ));
        } else if !target_ok {
            let input = Err(Stop::Refused(Refusal::CheckedInvariant {
                cause: EqualityOperandTargetNotAdmitted,
            }));
            let actual = ManuallyDrop::new(standalone_conversion(input, source, target, &units));
            let ValueType::Int(bounds) = target else {
                panic!("unbounded target rejected an integer")
            };
            assert!(matches!(&*actual,
                Err(Stop::Refused(Refusal::IntegerOutOfDomain { target: refused }))
                    if refused.as_ref() == bounds));
        } else {
            let input = Ok(Value::Integer(Integer::from(n)));
            let actual = ManuallyDrop::new(standalone_conversion(input, source, target, &units));
            assert!(matches!(&*actual, Ok(Value::Integer(v)) if v == &Integer::from(n)));
        }
    };
    check(&unbounded, &unbounded, true, true);
    check(&source, &unbounded, accepted_source, true);
    check(&unbounded, &target, true, accepted_target);
    check(&source, &target, accepted_source, accepted_target);
    kani::cover!(accepted_source & accepted_target);
    kani::cover!(!accepted_source & !accepted_target);
    kani::cover!(accepted_source & !accepted_target);
}

/// Check the decision once the literal or witnessed branch has been selected.
#[trace("FSpec-FR-149-AC-1")]
#[kani::proof]
fn direct_integer_equality() {
    use super::{EqualityOperator, Integer};
    let x: i64 = kani::any();
    let y: i64 = kani::any();
    let inline = |v: i64| {
        if kani::any() {
            Integer::from(v)
        } else {
            Integer::from(i128::from(v))
        }
    };
    let left = ManuallyDrop::new(inline(x));
    let right = ManuallyDrop::new(inline(y));
    let negate: bool = kani::any();
    let operator = if negate {
        EqualityOperator::NotEqual
    } else {
        EqualityOperator::Equal
    };
    let actual = super::direct_integer_equality(operator, &left, &right);
    let equal = x == y;
    assert!(actual == (equal ^ negate));
    // Keep each cover in the same basic block, without short-circuit edges.
    kani::cover!(negate & !equal);
    kani::cover!(negate & equal);
    kani::cover!(!negate & !equal);
    kani::cover!(!negate & equal);
}

mod rational;
