// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed expression inputs for the linked checker fuzz target (QSL-2115).

/// One checked expression source and whether it intentionally mismatches.
#[derive(Clone, Debug)]
pub struct GeneratedExpression {
    /// Complete FSL unit sent through the parser and checker.
    pub source: String,
    /// Whether the generated body deliberately has a different type.
    pub ill_typed: bool,
}

/// Build one bounded source from fuzzer bytes.
pub fn from_bytes(data: &[u8], ill_typed: bool) -> GeneratedExpression {
    let selector = data.first().copied().unwrap_or(0) % 6;
    let (ty, expression, mismatch) = match selector {
        0 => ("Int[0, 9]", "3", "true"),
        1 => ("Rational[0, 1; 1, 2]", "rational(1, 2)", "true"),
        2 => ("Decimal[0, 9; 0, 0; exact]", "decimal(3, 0)", "true"),
        3 => ("Float64[exact]", "convert<Float64[exact]>(3)", "true"),
        4 => ("Boolean", "3 < 4", "3"),
        _ => ("Text[0, 8; nfc]", "Text(\"text\")", "true"),
    };
    let variant = data.get(1).copied().unwrap_or(0) % 3;
    let body = if ill_typed {
        mismatch.to_owned()
    } else {
        match variant {
            0 => expression.to_owned(),
            1 => format!("if true then {expression} else {expression}"),
            _ => "let generated_value = x in generated_value".to_owned(),
        }
    };
    GeneratedExpression {
        source: format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function generated using v(x: {ty}): {ty} pure {{ {body} }}\n"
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
    fn generated_well_typed_expressions_check_linked() {
        let parser = fsl_cst::ParserContext::new();
        for selector in 0..6 {
            for variant in 0..3 {
                let input = super::from_bytes(&[selector, variant], false);
                super::check(&input, &parser)
                    .unwrap_or_else(|failure| panic!("{}\n{failure:?}", input.source));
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
