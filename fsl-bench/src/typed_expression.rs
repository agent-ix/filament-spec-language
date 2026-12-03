// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed expression inputs for the linked checker fuzz target (QSL-2115).

use ix_trace_rs::implements;

/// One checked expression source and whether it intentionally mismatches.
#[derive(Clone, Debug)]
pub struct GeneratedExpression {
    /// Complete FSL unit sent through the parser and checker.
    pub source: String,
    /// Whether the generated body deliberately has a different type.
    pub ill_typed: bool,
}

/// Build one bounded source from fuzzer bytes.
#[implements("FR-091-AC-40")]
pub fn from_bytes(data: &[u8], ill_typed: bool) -> GeneratedExpression {
    let selector = data.first().copied().unwrap_or(0) % 6;
    let operator = data.get(2).copied().unwrap_or(0);
    let left = i16::from(data.get(3).copied().unwrap_or(0) % 17) - 8;
    let right = i16::from(data.get(4).copied().unwrap_or(0) % 5) - 2;
    let range_seed = data.get(6).copied().unwrap_or(0);
    let integer_min = -8 + i16::from(range_seed % 9);
    let integer_max = integer_min + 8;
    let rational_min = -20 + i16::from(range_seed % 11);
    let rational_max = rational_min + 40;
    let rational_max_denominator = range_seed % 9 + 1;
    let decimal_min = -16 + i16::from(range_seed % 9);
    let decimal_max = decimal_min + 32;
    let decimal_min_scale = data.get(5).copied().unwrap_or(0) % 4;
    let decimal_max_scale = decimal_min_scale + 3;
    let decimal_scale = decimal_min_scale + range_seed % 4;
    let (parameter_type, result_type, expression, mismatch) = match selector {
        0 => {
            let expression = match operator % 6 {
                0 => format!("x + {right}"),
                1 => format!("x - {right}"),
                2 => format!("x * {right}"),
                3 => format!("x < {right}"),
                4 => format!("x <= {right}"),
                _ => format!("x = {right}"),
            };
            let expression = if operator % 6 < 3 {
                format!("({expression}) = ({expression})")
            } else {
                expression
            };
            (
                format!("Int[{integer_min}, {integer_max}]"),
                "Boolean".to_owned(),
                expression,
                "3",
            )
        }
        1 => {
            let denominator =
                u8::from(data.get(4).copied().unwrap_or(0) % rational_max_denominator) + 1;
            let numerator = i16::from(data.get(3).copied().unwrap_or(0) % 5) - 2;
            let numerator = if operator % 6 == 3 && numerator == 0 {
                1
            } else {
                numerator
            };
            let literal = format!("rational({numerator}, {denominator})");
            let expression = match operator % 5 {
                0 => format!("x + {literal}"),
                1 => format!("x - {literal}"),
                2 => format!("x * {literal}"),
                3 => format!("x < {literal}"),
                _ => format!("x <= {literal}"),
            };
            let expression = if operator % 5 < 3 {
                format!("({expression}) = ({expression})")
            } else {
                expression
            };
            (
                format!("Rational[{rational_min}, {rational_max}; 1, {rational_max_denominator}]"),
                "Boolean".to_owned(),
                expression,
                "3",
            )
        }
        2 => {
            let coefficient = right;
            let literal = format!("decimal({coefficient}, {decimal_scale})");
            let expression = match operator % 5 {
                0 => format!("x + {literal}"),
                1 => format!("x - {literal}"),
                2 => format!("x * {literal}"),
                3 => format!("x < {literal}"),
                _ => format!("x <= {literal}"),
            };
            let expression = if operator % 5 < 3 {
                format!("({expression}) = ({expression})")
            } else {
                expression
            };
            (
                format!("Decimal[{decimal_min}, {decimal_max}; {decimal_min_scale}, {decimal_max_scale}; exact]"),
                "Boolean".to_owned(),
                expression,
                "3",
            )
        }
        3 => {
            let literal = format!("convert<Float64[exact]>({})", i32::from(left));
            let expression = match operator % 5 {
                0 => format!("x + {literal}"),
                1 => format!("x - {literal}"),
                2 => format!("x * {literal}"),
                3 => format!("x < {literal}"),
                _ => format!("x <= {literal}"),
            };
            let expression = if operator % 5 < 3 {
                format!("({expression}) = ({expression})")
            } else {
                expression
            };
            (
                "Float64[exact]".to_owned(),
                "Boolean".to_owned(),
                expression,
                "3",
            )
        }
        4 => {
            let boolean = if data.get(3).copied().unwrap_or(0) % 2 == 0 {
                "true"
            } else {
                "false"
            };
            let expression = match operator % 4 {
                0 => format!("x and {boolean}"),
                1 => format!("x or {boolean}"),
                2 => format!("x = {boolean}"),
                _ => format!("x != {boolean}"),
            };
            ("Boolean".to_owned(), "Boolean".to_owned(), expression, "3")
        }
        _ => {
            let literal = if data.get(3).copied().unwrap_or(0) % 2 == 0 {
                "Text(\"\")"
            } else {
                "Text(\"text\")"
            };
            let expression = if operator % 2 == 0 {
                format!("x = {literal}")
            } else {
                format!("x != {literal}")
            };
            (
                "Text[0, 8; nfc]".to_owned(),
                "Boolean".to_owned(),
                expression,
                "3",
            )
        }
    };
    let body = if ill_typed {
        mismatch.to_owned()
    } else {
        match data.get(1).copied().unwrap_or(0) % 3 {
            0 => expression,
            1 => format!("if true then {expression} else {expression}"),
            _ => format!("let generated_value = {expression} in generated_value"),
        }
    };
    GeneratedExpression {
        source: format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function generated using v(x: {parameter_type}): {result_type} pure {{ {body} }}\n"
        ),
        ill_typed,
    }
}

/// Send a generated unit through the existing S1-S4 compile driver.
pub fn check(
    input: &GeneratedExpression,
    parser: &fsl_cst::ParserContext,
) -> Result<(), fsl_replay::spine::FrontEndFailure> {
    let unit = crate::deep_input::DeepInput {
        shape: crate::deep_input::Shape::Expression(Vec::new()),
        source: input.source.clone(),
    };
    unit.compile_with_context(parser).map(|_| ())
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    #[trace("FR-091-AC-40", "TC-1028")]
    #[test]
    fn generated_operator_range_and_scale_expressions_check_linked() {
        let parser = fsl_cst::ParserContext::new();
        for selector in 0..6_u8 {
            for operator in 0..8_u8 {
                for seed in 0..3_u8 {
                    let input = super::from_bytes(
                        &[selector, seed, operator, seed, operator, seed, seed],
                        false,
                    );
                    super::check(&input, &parser)
                        .unwrap_or_else(|failure| panic!("{}\n{failure:?}", input.source));
                }
            }
        }
    }

    #[trace("FR-091-AC-40", "TC-1028")]
    #[test]
    fn a_generated_type_error_is_refused_with_type_mismatch() {
        let parser = fsl_cst::ParserContext::new();
        for selector in 0..6 {
            let input = super::from_bytes(&[selector], true);
            let failure = super::check(&input, &parser).expect_err("the expression is ill-typed");
            let refusal = failure
                .into_refused()
                .expect("an ill-typed expression is a refusal");
            assert_eq!(refusal.code(), fsl_foundation::Code::IllTyped, "{selector}");
        }
    }
}
