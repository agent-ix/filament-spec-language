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
