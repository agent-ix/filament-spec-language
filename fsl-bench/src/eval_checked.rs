// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked programs through the public replay run spine (QSL-2116).

use filament_exact::{Cancel, Integer, Value};
use fsl_replay::spine::{Call, CallArgument, CallOutcome, DependencyInput, SpineLimits};

/// A complete, checked-on-entry function program and its argument.
pub struct GeneratedProgram {
    /// Source code for the function.
    pub source: String,
    /// Integer passed to its `x` parameter.
    pub argument: i64,
    /// Whether the program takes the generated integer argument.
    pub parameterized: bool,
}

/// Build a small program from fuzzer input. All constants are bounded before
/// being embedded in the source or argument.
pub fn from_bytes(data: &[u8]) -> GeneratedProgram {
    let value = i64::from(data.first().copied().unwrap_or(0) % 32);
    let selector = data.get(1).copied().unwrap_or(0) % 7;
    let (signature, body, parameterized) = match selector {
        0 => ("(x: Integer): Integer", "x + 1", true),
        1 => ("(): Rational[0, 1; 1, 2]", "rational(1, 2)", false),
        2 => ("(): Decimal[0, 9; 0, 0; exact]", "decimal(3, 0)", false),
        3 => ("(): Float64[exact]", "convert<Float64[exact]>(3)", false),
        4 => ("(): Boolean", "true", false),
        5 => ("(): Text[0, 8; nfc]", "Text(\"text\")", false),
        _ => ("(): Option<Int[0, 9]>", "Some(3)", false),
    };
    GeneratedProgram {
        source: format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function generated using v{signature} pure {{ {body} }}\n"
        ),
        argument: value,
        parameterized,
    }
}

/// Run a generated function through `fsl_replay::spine::run`.
pub fn run(input: &GeneratedProgram) -> Result<CallOutcome, Box<fsl_replay::spine::RunRefusal>> {
    let call = Call::new(
        "generated".to_owned(),
        if input.parameterized {
            vec![CallArgument {
                parameter: "x".to_owned(),
                value: Value::Integer(Integer::from(input.argument)),
            }]
        } else {
            Vec::new()
        },
        crate::world::AMPLE,
        Default::default(),
    );
    fsl_replay::spine::run(
        fsl_foundation::SourceIdentity::new("agent-ix", "fsl-bench-eval"),
        "fuzz/eval-checked".to_owned(),
        "generated.native",
        input.source.as_bytes(),
        &fsl_semantics::model::intake::PackageInput::new(),
        &DependencyInput::default(),
        SpineLimits::default(),
        &call,
        &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
        &Cancel::new(),
    )
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    #[trace("FR-100-AC-24")]
    #[test]
    fn a_generated_program_runs_to_an_outcome() {
        for selector in 0..7 {
            let outcome = super::run(&super::from_bytes(&[7, selector]))
                .expect("the generated program has no front-end refusal");
            assert!(
                matches!(outcome, fsl_replay::spine::CallOutcome::Completed(_)),
                "selector {selector}: {outcome:?}"
            );
        }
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
