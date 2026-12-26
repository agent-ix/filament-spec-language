// SPDX-License-Identifier: AGPL-3.0-or-later
//! Parse/format round-trip boundaries and diagnostics for native syntax.
use fsl_cst::format::{
    format, format_with_limit, format_with_limits, FormatLimits, FormatRefusal, OUTPUT_BYTE_CEILING,
};
use fsl_cst::ParsedSource;
use fsl_foundation::source::MAX_SOURCE_BYTES;
use fsl_foundation::{Code, Diagnostic, Phase, Source, SourceIdentity};
use ix_trace_rs::trace;

/// A refusal from the one source intake, as a `Box<Diagnostic>`.
fn refuse_source(bytes: &[u8]) -> Result<Source, Box<Diagnostic>> {
    Source::read(
        SourceIdentity {
            authority: "test".into(),
            identity: "test:boundary".into(),
        },
        "boundary.native",
        bytes,
        MAX_SOURCE_BYTES,
    )
}

fn parse_complete(text: &str) -> ParsedSource {
    fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity {
            authority: "test".into(),
            identity: "test:boundary".into(),
        },
        "boundary.quire",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .unwrap()
}

const COMPLETE: &str = concat!(
    "language \"ix:native\" edition \"1-draft\";\n",
    "// café: a multibyte comment counts in bytes\n",
    "profile v = \"filament.value.complete/v1\";\n",
    "type Digit = Int[0, 9];\n",
    "function inc using v(x: Digit): Int[0, 10] pure { x + 1 }\n",
);

#[trace("TC-931", "FR-003-AC-4", "FR-003-AC-5", "FR-277-AC-1")]
#[test]
fn format_output_refusal_names_emitted_bytes_at_zero_and_one_short() {
    let parsed = parse_complete(COMPLETE);
    assert!(parsed.is_admissible());
    let complete = format_with_limits(
        &parsed,
        FormatLimits::default().with_output_bytes(usize::MAX),
    )
    .expect("the admitted source formats in full");
    assert!(complete.ends_with('\n'));
    assert!(complete.contains("café"));
    assert!(complete.contains("\n  x + 1\n"));
    let bytes = complete.len();
    for (bound, denied_actual) in [(0, "language".len()), (bytes - 1, bytes)] {
        let result = format_with_limits(&parsed, FormatLimits::default().with_output_bytes(bound));
        let FormatRefusal::OutputBudgetExhausted(diagnostic) = result.unwrap_err() else {
            panic!("the denied output append returns no partial string");
        };
        assert_eq!(diagnostic.code, Code::ResourceExhausted);
        assert_eq!(
            diagnostic.cause,
            fsl_cst::CompleteCause::StageLimit(fsl_foundation::diagnostic::LimitKind::InputBytes)
        );
        assert!(diagnostic.cause.is_cause_of(diagnostic.code));
        assert_eq!(diagnostic.phase, Phase::Format);
        assert_eq!(diagnostic.source, *parsed.source().identity());
        assert!(diagnostic.region.is_some());
        assert_eq!(
            diagnostic.limit(),
            Some(fsl_foundation::SyntaxLimit::SourceBytes { bound })
        );
        assert!(diagnostic.message.contains("format output-byte limit"));
        assert!(diagnostic.message.contains("format.output_bytes"));
        assert!(diagnostic.message.contains(&bound.to_string()));
        assert!(diagnostic.message.contains(&denied_actual.to_string()));
        assert!(diagnostic.message.contains("format_with_limit"));
        assert!(!diagnostic.message.contains("input bytes"));
        assert!(!diagnostic.message.contains("source bytes"));
    }
    for bound in [bytes, bytes + 1] {
        let formatted =
            format_with_limits(&parsed, FormatLimits::default().with_output_bytes(bound)).unwrap();
        assert_eq!(formatted, complete);
        let reparsed = parse_complete(&formatted);
        assert!(reparsed.is_admissible());
        assert_eq!(
            format_with_limits(&reparsed, FormatLimits::default().with_output_bytes(bound))
                .unwrap(),
            formatted
        );
    }
}

/// This covers the existing settings operation's returned mapping. The
/// formatter-field routing needs its owning interface implementation too.
#[trace("TC-931", "FR-255-AC-4", "FR-255-AC-6")]
#[test]
fn caller_settings_report_the_requested_format_output_bound() {
    use fsl_foundation::{Setting, SettingLimits};
    use fsl_replay::CallerLimits;

    let setting = Setting::from_name("format.output_bytes")
        .expect("the published format setting has a shared row");
    assert_eq!(setting.stage(), "format");
    assert_eq!(
        setting.kind(),
        fsl_foundation::diagnostic::LimitKind::InputBytes
    );
    let defaults = CallerLimits::from_operands(std::iter::empty::<&str>()).unwrap();
    assert_eq!(
        defaults
            .bounds()
            .into_iter()
            .find(|(name, _)| *name == setting),
        Some((setting, 1_048_576))
    );
    for bound in [0, 1_048_576, 1_048_577] {
        let operand = format!("format.output_bytes={bound}");
        let limits = CallerLimits::from_operands([operand.as_str()]).unwrap();
        let configured: Vec<_> = limits
            .bounds()
            .into_iter()
            .filter(|(name, _)| *name == setting)
            .collect();
        assert_eq!(configured, vec![(setting, bound)]);
        assert_eq!(
            limits
                .bounds()
                .into_iter()
                .filter(|(name, _)| *name != setting)
                .collect::<Vec<_>>(),
            defaults
                .bounds()
                .into_iter()
                .filter(|(name, _)| *name != setting)
                .collect::<Vec<_>>()
        );
    }
}

#[trace("TC-931", "FR-255-AC-5")]
#[test]
fn malformed_format_setting_operands_refuse_before_any_stage() {
    use fsl_foundation::UsageCause;
    use fsl_replay::CallerLimits;

    for (operand, cause) in [
        ("format.unknown=1", UsageCause::UnknownSetting),
        ("format.output_bytes=ten", UsageCause::NotAnInteger),
        ("format.output_bytes=-1", UsageCause::NotAnInteger),
        ("format.output_bytes=+1", UsageCause::NotAnInteger),
        ("format.output_bytes=", UsageCause::NotAnInteger),
        (
            "format.output_bytes=18446744073709551616",
            UsageCause::NotAnInteger,
        ),
    ] {
        let refusal = CallerLimits::from_operands([operand]).unwrap_err();
        assert_eq!(refusal.operand, operand);
        assert_eq!(refusal.cause, cause);
    }
    let refusal = CallerLimits::from_operands(["format.output_bytes=0", "format.output_bytes=1"])
        .unwrap_err();
    assert_eq!(refusal.operand, "format.output_bytes=1");
    assert_eq!(refusal.cause, UsageCause::Repeated);
}

#[trace("TC-931", "FR-003-AC-10", "FR-255-AC-3", "FR-255-AC-4")]
#[test]
fn the_settings_operation_supplies_the_actual_formatter_limits() {
    use fsl_foundation::{Setting, SettingLimits};
    use fsl_replay::CallerLimits;

    let parsed = parse_complete(COMPLETE);
    assert!(parsed.is_admissible());
    let complete = format(&parsed).unwrap();
    let bytes = complete.len();
    let mut limits = FormatLimits::default();
    assert_eq!(
        limits.bounds(),
        vec![(Setting::FormatOutputBytes, 1_048_576)]
    );
    assert!(!limits.set_bound(Setting::S1Tokens, 3));
    assert_eq!(limits, FormatLimits::default());
    assert!(limits.set_bound(Setting::FormatOutputBytes, u64::try_from(bytes).unwrap()));
    assert_eq!(limits.output_bytes, bytes);
    assert_eq!(
        limits.with_output_bytes(0).bounds(),
        vec![(Setting::FormatOutputBytes, 0)]
    );
    for bound in [0, bytes - 1, bytes, bytes + 1, 1_048_577] {
        let operand = format!("format.output_bytes={bound}");
        let caller = CallerLimits::from_operands([operand.as_str()]).unwrap();
        assert_eq!(caller.format.output_bytes, bound);
        let result = format_with_limits(&parsed, caller.format);
        if bound < bytes {
            assert!(matches!(
                result,
                Err(FormatRefusal::OutputBudgetExhausted(_))
            ));
        } else {
            assert_eq!(result.unwrap(), complete);
        }
    }
}

#[trace("TC-016", "FR-003-AC-5", "FR-003-AC-6", "NFR-001-M-1")]
#[test]
fn typed_format_limits_publish_a_replaceable_default() {
    assert_eq!(FormatLimits::default().output_bytes, 1_048_576);
    let parsed = parse_complete(COMPLETE);
    for bound in [0, 1_048_576, usize::MAX] {
        let limits = FormatLimits::default().with_output_bytes(bound);
        assert_eq!(limits.output_bytes, bound);
        assert_eq!(
            format_with_limits(&parsed, limits),
            format_with_limit(&parsed, bound)
        );
    }
}

#[trace("TC-016", "FR-003-AC-4", "FR-003-AC-5", "FR-003-AC-6", "FR-003-AC-12")]
#[test]
fn formatter_byte_ceiling_is_inclusive_and_counts_final_newline() {
    let parsed = parse_complete(COMPLETE);
    let expected = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "// café: a multibyte comment counts in bytes\n",
        "profile v = \"filament.value.complete/v1\";\n",
        "type Digit = Int[0, 9];\n",
        "function inc using v(x: Digit): Int[0, 10] pure {\n  x + 1\n}\n",
    );
    assert_eq!(format(&parsed).unwrap(), expected);
    assert!(expected.ends_with('\n'));
    for limit in 0..expected.len() {
        let refusal = format_with_limit(&parsed, limit).unwrap_err();
        assert!(
            matches!(refusal, FormatRefusal::OutputBudgetExhausted(_)),
            "limit {limit}"
        );
        // Formatting retains the shared InputBytes cause with its resource code.
        assert_eq!(refusal.code(), Code::ResourceExhausted, "limit {limit}");
        let diagnostic = refusal.diagnostic();
        assert_eq!(diagnostic.phase, Phase::Format);
        assert_eq!(&diagnostic.source, parsed.source().identity());
        assert!(diagnostic.byte_span().unwrap().end <= parsed.source().text().len());
    }
    for limit in [
        expected.len(),
        expected.len() + 1,
        OUTPUT_BYTE_CEILING,
        usize::MAX,
    ] {
        assert_eq!(format_with_limit(&parsed, limit).unwrap(), expected);
    }
}

#[trace("TC-016", "FR-003-AC-4", "FR-003-AC-6", "FR-003-AC-12")]
#[test]
fn formatter_uses_a_raised_content_ceiling_as_given() {
    let header = concat!(
        "language\"ix:native\"edition\"1-draft\";",
        "profile v=\"filament.value.complete/v1\";",
        "type Digit=Int[0,9];"
    );
    assert_eq!(OUTPUT_BYTE_CEILING, 1_048_576);
    // Whitespace inserted around header tokens expands an exactly admitted source.
    let text = format!(
        "{header}//{}",
        "x".repeat(OUTPUT_BYTE_CEILING - header.len() - 2)
    );
    let parsed = parse_complete(&text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(parsed.source().text().len(), OUTPUT_BYTE_CEILING);
    let refusal = format_with_limit(&parsed, OUTPUT_BYTE_CEILING).unwrap_err();
    assert_eq!(refusal.code(), Code::ResourceExhausted);
    assert_eq!(refusal.diagnostic().phase, Phase::Format);
    assert_eq!(format(&parsed).unwrap_err().code(), Code::ResourceExhausted);
    let expected_header = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "profile v = \"filament.value.complete/v1\";\n",
        "type Digit = Int[0, 9];\n",
    );
    let expected = format!(
        "{expected_header}//{}\n",
        "x".repeat(OUTPUT_BYTE_CEILING - header.len() - 2)
    );
    assert!(expected.len() > OUTPUT_BYTE_CEILING);
    for limit in [expected.len(), usize::MAX] {
        assert_eq!(format_with_limit(&parsed, limit).unwrap(), expected);
    }
    let refusal = format_with_limit(&parsed, expected.len() - 1).unwrap_err();
    assert_eq!(
        refusal.diagnostic().limit(),
        Some(fsl_foundation::SyntaxLimit::SourceBytes {
            bound: expected.len() - 1
        })
    );
    let refusal = format(&parsed).unwrap_err();
    assert!(refusal.to_string().contains("1048576"));
    assert!(refusal.to_string().contains("FormatLimits.output_bytes"));
    assert!(refusal.to_string().contains("format_with_limit"));
}

/// Everything in `fsl-cst/src/format.rs` except its `mod tests` block and comment
/// lines, for the TC-404 step-1 edge scan.
fn format_module_production_code() -> String {
    let text = include_str!("../../fsl-cst/src/format.rs");
    let production = text
        .split_once("#[cfg(test)]\nmod tests {")
        .map_or(text, |(production, _)| production);
    production
        .lines()
        .filter(|line| !line.trim_start().starts_with("//"))
        .collect::<Vec<_>>()
        .join("\n")
}

/// A `use` line of any visibility, with its visibility removed.
fn use_path(line: &str) -> Option<&str> {
    let line = line.trim_start();
    let line = ["pub(crate) ", "pub(super) ", "pub "]
        .iter()
        .find_map(|visibility| line.strip_prefix(visibility))
        .unwrap_or(line);
    line.strip_prefix("use ")
}

/// Every macro invoked as `name!(`, `name![` or `name!{`.
fn invoked_macros(code: &str) -> std::collections::BTreeSet<String> {
    let bytes = code.as_bytes();
    let mut names = std::collections::BTreeSet::new();
    for (at, window) in bytes.windows(2).enumerate() {
        if window[0] != b'!' || !matches!(window[1], b'(' | b'[' | b'{') {
            continue;
        }
        let start = code[..at]
            .rfind(|character: char| !(character.is_ascii_alphanumeric() || character == '_'))
            .map_or(0, |boundary| boundary + 1);
        if start < at {
            names.insert(code[start..at].to_owned());
        }
    }
    names
}

#[trace("FR-003-AC-7", "FR-003-AC-8", "TC-404")]
#[test]
fn format_takes_the_cst_and_depends_on_layer_1_and_f_only() {
    // The signature is the CST's parse type; this fails to compile otherwise.
    let _: fn(&ParsedSource) -> Result<String, FormatRefusal> = format;
    let _: fn(&ParsedSource, usize) -> Result<String, FormatRefusal> = format_with_limit;
    let code = format_module_production_code();
    let uses: Vec<&str> = code.lines().filter_map(use_path).collect();
    assert!(!uses.is_empty());
    for path in &uses {
        assert!(
            [
                "crate",
                "filament_exact",
                "fsl_foundation",
                "ix_trace_rs",
                "std"
            ]
            .iter()
            .any(|allowed| path.starts_with(allowed)),
            "use {path}"
        );
    }
    for forbidden in ["super::", "self::", "filament_spec_language"] {
        assert!(
            !code.contains(forbidden),
            "fsl-cst/src/format.rs names {forbidden}"
        );
    }
    // A crate-local `macro_rules!` macro reaches the root crate without a
    // path; only standard-library macros are invoked.
    for name in invoked_macros(&code) {
        assert!(
            ["matches", "format", "vec"].contains(&name.as_str()),
            "fsl-cst/src/format.rs invokes {name}!"
        );
    }
}

#[trace("FR-003-AC-7", "FR-003-AC-8", "TC-404")]
#[test]
fn format_formats_complete_v1_source() {
    let text = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "profile v = \"filament.value.complete/v1\";\n",
        "record Point { x: Int[0, 9]; y: Int[0, 9]; }\n",
        "function px using v(p: Point): Int[0, 9] pure {\n",
        "  // the nested block keeps this comment\n",
        "  if p.x > p.y then p.x else p.y }\n",
    );
    let parsed = parse_complete(text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let formatted = format(&parsed).unwrap();
    assert!(formatted.contains("// the nested block keeps this comment"));
    let reparsed = parse_complete(&formatted);
    assert!(reparsed.is_admissible(), "{formatted}");
    let significant = |parsed: &ParsedSource| -> Vec<Vec<u8>> {
        parsed
            .cst()
            .tokens()
            .iter()
            .filter(|token| token.class() != fsl_cst::TokenClass::Whitespace)
            .map(|token| token.spelling().to_vec())
            .collect()
    };
    assert_eq!(significant(&parsed), significant(&reparsed));
    assert_eq!(format(&reparsed).unwrap(), formatted);
}

#[trace("FR-003-AC-7", "FR-003-AC-8", "TC-404")]
#[test]
fn format_refuses_a_recovering_or_diagnosed_parse_without_output() {
    let recovering = parse_complete(concat!(
        "language \"ix:native\" edition \"1-draft\"; ",
        "profile v = \"filament.value.complete/v1\"; ",
        "record Broken { value: Integer }"
    ));
    assert!(!recovering.cst().recoveries().is_empty());
    let first = recovering.diagnostics()[0].clone();
    for refusal in [
        format(&recovering).unwrap_err(),
        format_with_limit(&recovering, usize::MAX).unwrap_err(),
    ] {
        let FormatRefusal::RecoveringCst(diagnostic) = refusal else {
            panic!("expected RecoveringCst, got {refusal:?}");
        };
        assert_eq!(*diagnostic, first);
        assert_eq!(diagnostic.code, Code::InvalidSyntax);
    }

    let mut diagnosed = parse_complete(COMPLETE);
    assert!(diagnosed.is_admissible());
    let profile_refusal = fsl_cst::diagnostic::error(
        diagnosed.source(),
        Code::UnknownProfile,
        fsl_cst::CompleteCause::UnsupportedSelection,
        Phase::Profile,
        0,
        0,
        "profile is not in the selected catalog",
    );
    diagnosed.prepend_diagnostic(*profile_refusal.clone());
    assert!(diagnosed.cst().recoveries().is_empty());
    for refusal in [
        format(&diagnosed).unwrap_err(),
        format_with_limit(&diagnosed, usize::MAX).unwrap_err(),
    ] {
        let FormatRefusal::DiagnosedSource(diagnostic) = refusal else {
            panic!("expected DiagnosedSource, got {refusal:?}");
        };
        assert_eq!(diagnostic, profile_refusal);
        assert_eq!(diagnostic.code, Code::UnknownProfile);
    }
}

#[trace("TC-470", "FR-096-AC-12")]
#[test]
fn only_runtime_invariant_and_output_failure_exit_as_tool_failure() {
    assert_eq!(Code::RuntimeInvariant.category().exit_code(), 30);
    assert_eq!(Code::OutputFailure.category().exit_code(), 30);
    for &code in Code::all() {
        if !matches!(code, Code::RuntimeInvariant | Code::OutputFailure) {
            assert!(matches!(code.category().exit_code(), 20..=22), "{code}");
        }
    }
}

#[trace("TC-018", "FR-010-AC-8")]
#[test]
fn native_diagnostic_propagates_as_an_error_and_codes_roundtrip() {
    fn caller() -> Result<(), Box<dyn std::error::Error>> {
        refuse_source(b"a\xffb")?;
        Ok(())
    }
    let error = caller().unwrap_err();
    // The public API returns Box<Diagnostic>; standard `?` preserves that type.
    let diagnostic = error.downcast_ref::<Box<Diagnostic>>().unwrap();
    assert_eq!(diagnostic.code, Code::InvalidUtf8);
    assert_eq!(diagnostic.source.identity, "test:boundary");
    assert_eq!(
        error.to_string(),
        format!("invalid_utf8: {}", diagnostic.message)
    );
    assert!(error.source().is_none());
    let mut seen = std::collections::BTreeSet::new();
    for &code in Code::all() {
        assert!(seen.insert(code.as_str()), "duplicate code {code}");
        assert_eq!(Code::from_code(code.as_str()), Some(code));
        assert_eq!(code.to_string(), code.as_str());
        // FR-301's exit-code ladder checks is_unsupported() before
        // is_incomplete(); that ordering is only meaningful if the two
        // categories never both claim one code.
        assert!(
            !(code.is_unsupported() && code.is_incomplete()),
            "{code} claims both unsupported and incomplete"
        );
        // A native code is never success, violation or inconclusive.
        assert!(
            matches!(code.category().exit_code(), 20..=22 | 30),
            "{code} exit_code {} outside {{20, 21, 22, 30}}",
            code.category().exit_code()
        );
        assert_eq!(
            code.category().exit_code() == 30,
            matches!(code, Code::RuntimeInvariant | Code::OutputFailure),
            "{code}"
        );
    }
    assert_eq!(Code::InvalidRuntimeInput.as_str(), "invalid_runtime_input");
    assert_eq!(
        Code::from_code("invalid_runtime_input"),
        Some(Code::InvalidRuntimeInput)
    );
    assert_eq!(Code::WrongSnapshot.as_str(), "wrong_snapshot");
    assert_eq!(Code::from_code("wrong_snapshot"), Some(Code::WrongSnapshot));
    assert_eq!(Code::IllTyped.as_str(), "ill_typed");
    assert_eq!(Code::UndefinedExpression.as_str(), "undefined_expression");
    assert_eq!(Phase::Check.as_str(), "check");
    for unknown in ["", "INVALID_SYNTAX", "future_code"] {
        assert_eq!(Code::from_code(unknown), None);
    }
}
