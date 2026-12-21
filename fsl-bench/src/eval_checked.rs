// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked programs through the public replay run spine (QSL-2116).

use filament_exact::{
    from_admitted_slots, from_admitted_small_ints, Cancel, CardinalityBound, CollectionKind,
    CollectionType, Decimal, FieldValue, Integer, NodeKey, Outcome, PathSegment, Rational, Stop,
    Value, ValueType,
};
use fsl_replay::spine::{Call, CallArgument, CallOutcome, DependencyInput, SpineLimits};
use ix_trace_rs::implements;

const PACKAGE_NAME: &str = "fuzz/eval-checked";

/// A complete, checked-on-entry function program and its argument.
pub struct GeneratedProgram {
    /// Source code for the function.
    pub source: String,
    /// Generated argument, when the program takes a parameter.
    pub argument: Option<CallArgument>,
}

/// Build a small program from fuzzer input. All constants are bounded before
/// being embedded in the source or argument.
///
/// # Errors
/// Returns the original stop if a generated argument cannot be admitted.
#[implements("FR-100-AC-24")]
pub fn from_bytes(data: &[u8]) -> Result<GeneratedProgram, Stop> {
    let bounds = crate::route::bounds(crate::world::AMPLE);
    let storage = crate::route::builder();
    let value = i64::from(data.first().copied().unwrap_or(0) % 32);
    let selector = data.get(1).copied().unwrap_or(0) % 10;
    let second = i64::from(data.get(2).copied().unwrap_or(0) % 32);
    let third = i64::from(data.get(3).copied().unwrap_or(0) % 32);
    let (declarations, signature, body, argument) = match selector {
        0 => (
            "",
            "(x: Int[0, 31]): Integer",
            "x + 1",
            Some(CallArgument {
                parameter: "x".to_owned(),
                value: Value::Integer(Integer::from(value)),
            }),
        ),
        1 => {
            let denominator = data.get(2).copied().unwrap_or(0) % 2 + 1;
            let rational = Rational::from_parts(
                &Integer::one(),
                &Integer::from(i64::from(denominator)),
                &bounds,
                &storage,
            )?;
            (
                "",
                "(x: Rational[0, 1; 1, 2]): Boolean",
                "x = rational(1, 2)",
                Some(CallArgument {
                    parameter: "x".to_owned(),
                    value: Value::Rational(rational),
                }),
            )
        }
        2 => (
            "",
            "(x: Decimal[0, 9; 0, 0; exact]): Boolean",
            "x = decimal(3, 0)",
            Some(CallArgument {
                parameter: "x".to_owned(),
                value: Value::Decimal(Decimal::from_coefficient(
                    Integer::from(value % 10),
                    0,
                    &bounds,
                    &storage,
                )?),
            }),
        ),
        3 => ("", "(): Float64[exact]", "convert<Float64[exact]>(3)", None),
        4 => (
            "",
            "(x: Boolean): Boolean",
            "not x",
            Some(CallArgument {
                parameter: "x".to_owned(),
                value: Value::Boolean(data.get(2).copied().unwrap_or(0) % 2 == 0),
            }),
        ),
        5 => ("", "(): Text[0, 8; nfc]", "Text(\"text\")", None),
        6 => ("", "(): Option<Int[0, 9]>", "Some(3)", None),
        7 => {
            let bound = Some(
                CardinalityBound::new(1, 3).expect("the generated collection bound is nonempty"),
            );
            let collection = admitted(from_admitted_small_ints(
                CollectionType::new(CollectionKind::Sequence, ValueType::Integer, bound),
                &[second, third],
                &bounds,
                &storage,
            ))?;
            (
                "",
                "(xs: Sequence<Integer>[1, 3]): Boolean",
                "xs[0] >= 0",
                Some(CallArgument {
                    parameter: "xs".to_owned(),
                    value: collection,
                }),
            )
        }
        8 => {
            let declaration = NodeKey::construct(
                PACKAGE_NAME.to_owned(),
                vec![PathSegment::Text("Sample".to_owned())],
                0,
                &bounds,
                &storage,
            )?;
            let record = admitted(from_admitted_slots(
                declaration,
                vec![FieldValue::Present(Value::Integer(Integer::from(second)))].into_boxed_slice(),
                &bounds,
                &storage,
            ))?;
            (
                "record Sample { amount: Integer; }\n",
                "(sample: Sample): Boolean",
                "sample.amount >= 0",
                Some(CallArgument {
                    parameter: "sample".to_owned(),
                    value: record,
                }),
            )
        }
        _ => (
            "enum Status { OPEN, CLOSED }\n",
            "(): Boolean",
            if data.get(2).copied().unwrap_or(0) % 2 == 0 {
                "Status::OPEN = Status::CLOSED"
            } else {
                "Status::CLOSED = Status::OPEN"
            },
            None,
        ),
    };
    Ok(GeneratedProgram {
        source: format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             {declarations}function generated using v{signature} pure {{ {body} }}\n"
        ),
        argument,
    })
}

fn admitted(outcome: Outcome<Value>) -> Result<Value, Stop> {
    match outcome {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// Run a generated function through `fsl_replay::spine::run`.
#[implements("FR-100-AC-24")]
pub fn run(input: GeneratedProgram) -> Result<CallOutcome, Box<fsl_replay::spine::RunRefusal>> {
    let call = Call::new(
        "generated".to_owned(),
        input.argument.into_iter().collect(),
        crate::world::AMPLE,
        Default::default(),
    );
    fsl_replay::spine::run(fsl_replay::RunRequest::new(
        fsl_replay::CompileUnit {
            source: fsl_foundation::SourceIdentity::new("agent-ix", "fsl-bench-eval"),
            package_name: PACKAGE_NAME.to_owned(),
            path: "generated.native",
            bytes: input.source.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &call,
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        &Cancel::new(),
    ))
    .map(|execution| execution.outcome)
}

#[cfg(test)]
mod tests {
    use filament_exact::Value;
    use ix_trace_rs::trace;

    #[trace("FR-100-AC-24")]
    #[test]
    fn a_generated_program_runs_to_an_outcome() {
        for selector in 0..10 {
            let input = super::from_bytes(&[7, selector]).expect("the generated argument is admitted");
            let outcome = super::run(input)
                .unwrap_or_else(|error| panic!("selector {selector}: {error:?}"));
            assert!(
                matches!(outcome, fsl_replay::spine::CallOutcome::Completed(_)),
                "selector {selector}: {outcome:?}"
            );
        }
    }

    #[trace("FR-100-AC-24")]
    #[test]
    fn generated_non_integer_call_arguments_cover_composite_shapes() {
        let cases = [
            (1, "Rational"),
            (2, "Decimal"),
            (4, "Boolean"),
            (7, "Collection"),
            (8, "Composite"),
        ];
        for (selector, expected) in cases {
            let input = super::from_bytes(&[7, selector, 3, 5])
                .expect("the generated argument is admitted");
            let Some(argument) = input.argument.as_ref() else {
                panic!("selector {selector} must generate a call argument");
            };
            let actual = match &argument.value {
                Value::Rational(_) => "Rational",
                Value::Decimal(_) => "Decimal",
                Value::Boolean(_) => "Boolean",
                Value::Collection(_) => "Collection",
                Value::Composite(_) => "Composite",
                Value::Enum(_) => "Enum",
                _ => "other",
            };
            assert_eq!(actual, expected, "selector {selector}");
            let outcome = super::run(input).expect("the generated call is accepted");
            assert!(
                matches!(outcome, fsl_replay::spine::CallOutcome::Completed(_)),
                "selector {selector}: {outcome:?}"
            );
        }
        let enum_input = super::from_bytes(&[7, 9, 1]);
        assert!(enum_input.source.contains("enum Status { OPEN, CLOSED }"));
        assert!(enum_input.source.contains("Status::CLOSED = Status::OPEN"));
        assert!(matches!(
            super::run(&enum_input).expect("generated enum expressions run"),
            fsl_replay::spine::CallOutcome::Completed(_)
        ));
    }

    #[trace("FR-100-AC-24")]
    #[test]
    fn a_division_by_a_possibly_zero_divisor_is_refused_not_faulted() {
        let mut input = super::from_bytes(&[0, 0]);
        input.source = input.source.replace("x + 1", "x div x");
        match super::run(&input) {
            Err(refusal) => assert_ne!(
                refusal.code(),
                fsl_foundation::Code::RuntimeInvariant,
                "a possibly-zero divisor is a typed refusal"
            ),
            Ok(
                fsl_replay::spine::CallOutcome::Refused(_)
                | fsl_replay::spine::CallOutcome::Undefined { .. },
            ) => {}
            Ok(other) => panic!("a possibly-zero divisor was accepted: {other:?}"),
        }
    }
}
