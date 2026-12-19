// SPDX-License-Identifier: AGPL-3.0-or-later
//! Every [`SyntaxLimits`] field is enforced as the caller supplies it,
//! above or below [`SyntaxLimits::default`] (NFR-001: an implementation ceiling is
//! not a domain bound), and [`fsl_cst::ParsedSource::effective_limits`]
//! records exactly the limits the parse was checked against. Each test goes
//! through the public [`fsl_cst::parse`]/[`fsl_cst::parse_source`] entry
//! points, so a ceiling clamped anywhere on that path turns it red.
//!
//! Bracket nesting has no ceiling of its own: the lexer and the parser keep
//! explicit stacks, so the deep-nesting test below runs on a 512 KiB thread.
use fsl_cst::diagnostic::read_source;
use fsl_cst::{CompleteCode, CompleteDiagnostic, ParsedSource, SyntaxLimits};
use fsl_foundation::{SourceIdentity, SyntaxLimit};
use ix_trace_rs::trace;

/// The smallest admissible unit prefix these fixtures grow from: an edition
/// line and the profile every function names.
const HEADER: &str = concat!(
    "language \"ix:native\" edition \"1-draft\";\n",
    "profile Complete = \"filament.value.complete/v1\";\n",
);

fn identity(id: &str) -> SourceIdentity {
    SourceIdentity {
        authority: "test".into(),
        identity: format!("test:limits:{id}"),
    }
}

/// SyntaxLimits large enough that no ceiling is reached, for measuring a source.
fn unbounded() -> SyntaxLimits {
    SyntaxLimits {
        source_bytes: usize::MAX,
        tokens: usize::MAX,
        nodes: usize::MAX,
        work_units: usize::MAX,
        ..SyntaxLimits::default()
    }
}

fn parse(id: &str, text: &str, limits: SyntaxLimits) -> Result<ParsedSource, CompleteCode> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    fsl_cst::parse(
        &qsl3309_parser_context,
        identity(id),
        "limits.native",
        text.as_bytes(),
        limits,
    )
    .map_err(|refusal| refusal.code)
}

/// A valid unit carrying `lines` comment lines: each is a comment leaf plus a
/// whitespace leaf and adds no syntax node, so the leaf count grows with no
/// node growth.
fn comment_padded(lines: usize) -> String {
    let mut text = String::from(HEADER);
    text.push_str("function f using Complete (x: Integer): Integer pure { x }\n");
    text.push_str(&"// c\n".repeat(lines));
    text
}

/// A valid unit whose one function body is a flat `+` chain of `terms`
/// operands: nesting depth 0, with syntax nodes growing faster than leaves.
fn plus_chain(terms: usize) -> String {
    let mut text = String::from(HEADER);
    text.push_str("function f using Complete (x: Integer): Integer pure { x");
    text.push_str(&"+x".repeat(terms.saturating_sub(1)));
    text.push_str(" }\n");
    text
}

/// A caller-raised `source_bytes` admits a source past the 1 MiB default,
/// with no hidden foundation-layer ceiling underneath, and the parse records
/// the raised limit.
#[trace("TC-012", "FR-001-AC-4", "NFR-001-M-2")]
#[test]
fn a_caller_raised_source_byte_ceiling_admits_past_the_default() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let mut text = comment_padded(0);
    text.push_str("// ");
    text.push_str(&"a".repeat(SyntaxLimits::default().source_bytes));
    text.push('\n');
    assert_eq!(
        parse("bytes-default", &text, SyntaxLimits::default()).unwrap_err(),
        // `source_bytes` is a `SyntaxLimit` kind the catalog
        // admits, so it now reports `stage_limit_exceeded`.
        CompleteCode::StageLimitExceeded,
        "the default source-byte ceiling must refuse a source past it"
    );

    let raised = SyntaxLimits {
        source_bytes: text.len(),
        ..SyntaxLimits::default()
    };
    let parsed = parse("bytes-raised", &text, raised)
        .expect("a caller-raised source-byte ceiling must admit a source at it");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(parsed.effective_limits(), raised);

    let refusal = fsl_cst::parse(
        &qsl3309_parser_context,
        identity("bytes-past"),
        "limits.native",
        text.as_bytes(),
        SyntaxLimits {
            source_bytes: text.len() - 1,
            ..SyntaxLimits::default()
        },
    )
    .unwrap_err();
    assert_eq!(refusal.code, CompleteCode::StageLimitExceeded);
    assert_eq!(
        refusal.limit(),
        Some(SyntaxLimit::SourceBytes {
            bound: text.len() - 1
        })
    );
}

/// A caller-raised `tokens` ceiling admits a unit with more CST leaves than
/// the 100,000 default while every other ceiling stays at its default, and
/// one leaf fewer refuses naming the kind and the raised bound.
#[trace("TC-012", "NFR-001-M-2")]
#[test]
fn a_caller_raised_token_ceiling_admits_past_the_default_and_refuses_one_less() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = comment_padded(SyntaxLimits::default().tokens / 2 + 10);
    let leaves = parse("tokens-measure", &text, unbounded())
        .unwrap()
        .cst()
        .tokens()
        .len();
    assert!(leaves > SyntaxLimits::default().tokens);
    assert_eq!(
        parse("tokens-default", &text, SyntaxLimits::default()).unwrap_err(),
        CompleteCode::StageLimitExceeded,
    );

    let raised = SyntaxLimits {
        tokens: leaves,
        ..SyntaxLimits::default()
    };
    let parsed = parse("tokens-raised", &text, raised)
        .expect("a caller-raised token ceiling must admit a unit at it");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(parsed.effective_limits(), raised);

    let refusal = fsl_cst::parse(
        &qsl3309_parser_context,
        identity("tokens-past"),
        "limits.native",
        text.as_bytes(),
        SyntaxLimits {
            tokens: leaves - 1,
            ..SyntaxLimits::default()
        },
    )
    .unwrap_err();
    assert_eq!(refusal.code, CompleteCode::StageLimitExceeded);
    assert_eq!(refusal.cause.as_str(), "token-count-exceeded");
    assert_eq!(
        refusal.limit(),
        Some(SyntaxLimit::Tokens { bound: leaves - 1 })
    );
}

/// A caller-raised `nodes` ceiling admits, through
/// [`fsl_cst::parse_source`], a unit with more syntax nodes than the 50,000
/// default while tokens stay within their default, and one node fewer
/// refuses.
#[trace("TC-012", "FR-002-AC-4", "NFR-001-M-2")]
#[test]
fn a_caller_raised_node_ceiling_admits_past_the_default_and_refuses_one_less() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    // Each `+x` operand adds five syntax nodes and two leaves.
    let text = plus_chain(SyntaxLimits::default().nodes / 5 + 100);
    let measured = parse("nodes-measure", &text, unbounded()).unwrap();
    let nodes = measured.cst().nodes().len();
    assert!(nodes > SyntaxLimits::default().nodes, "{nodes} nodes");
    assert!(measured.cst().tokens().len() <= SyntaxLimits::default().tokens);

    let source = || {
        read_source(
            identity("nodes"),
            "limits.native",
            text.as_bytes(),
            SyntaxLimits::default().source_bytes,
        )
        .unwrap()
    };
    assert_eq!(
        fsl_cst::parse_source(&qsl3309_parser_context, source(), SyntaxLimits::default())
            .unwrap_err()
            .code,
        // The node ceiling is a `SyntaxLimit` kind the catalog
        // admits, so it now reports `stage_limit_exceeded`.
        CompleteCode::StageLimitExceeded,
    );

    let raised = SyntaxLimits {
        nodes,
        ..SyntaxLimits::default()
    };
    let parsed = fsl_cst::parse_source(&qsl3309_parser_context, source(), raised)
        .expect("a caller-raised node ceiling must admit a unit at it");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(parsed.effective_limits(), raised);

    let refusal = fsl_cst::parse_source(
        &qsl3309_parser_context,
        source(),
        SyntaxLimits {
            nodes: nodes - 1,
            ..SyntaxLimits::default()
        },
    )
    .unwrap_err();
    assert_eq!(refusal.code, CompleteCode::StageLimitExceeded);
    assert_eq!(
        refusal.limit(),
        Some(SyntaxLimit::Nodes { bound: nodes - 1 })
    );
}

/// The whitespace fast path records its predecessor's limits only when the
/// edit asks for exactly those limits; any other limits fall back to a full
/// reparse (`Ok(None)`), so `effective_limits` never names a limit that was
/// not enforced against the result.
#[trace("TC-012", "NFR-001-M-2")]
#[test]
fn the_whitespace_fast_path_records_only_limits_it_enforced() {
    let text = comment_padded(3);
    let raised = SyntaxLimits {
        tokens: SyntaxLimits::default().tokens + 1,
        ..SyntaxLimits::default()
    };
    let parsed = parse("fast-path", &text, raised).unwrap();
    let at = text.len() - 1;
    let mut edited = text.clone();
    edited.insert(at, ' ');

    assert!(
        parsed
            .with_whitespace_insertion(
                identity("fast-2"),
                at,
                " ",
                edited.as_bytes(),
                SyntaxLimits::default()
            )
            .unwrap()
            .is_none(),
        "limits other than the predecessor's must fall back to a full reparse"
    );

    let fast = parsed
        .with_whitespace_insertion(identity("fast-2"), at, " ", edited.as_bytes(), raised)
        .unwrap()
        .expect("the predecessor's own limits take the fast path");
    assert_eq!(fast.effective_limits(), raised);
    assert_eq!(fast.source().text(), edited);
}

/// Run `run` on a 512 KiB thread. A stack overflow aborts the whole test
/// process, so reaching `join` at all is the stack-safety evidence.
fn on_bounded_stack<F: FnOnce() + Send + 'static>(run: F) {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("spawn a 512 KiB thread")
        .join()
        .expect("the parser must not overflow a 512 KiB stack");
}

/// A unit whose function body nests `depth` parenthesis pairs inside the
/// body's own `{ }` pair: `depth + 1` levels in all.
fn nested_parens(depth: usize) -> String {
    let mut text = String::from(HEADER);
    text.push_str("function f using Complete (x: Integer): Integer pure { ");
    text.push_str(&"(".repeat(depth));
    text.push('x');
    text.push_str(&")".repeat(depth));
    text.push_str(" }\n");
    text
}

/// A unit whose type alias nests `depth` `Option<...>` pairs.
fn nested_options(depth: usize) -> String {
    format!(
        "{HEADER}type T = {}Integer{};\n",
        "Option<".repeat(depth),
        ">".repeat(depth)
    )
}

/// `outcome` is admitted, with exactly `limits` recorded.
fn assert_admitted_under(
    outcome: Result<ParsedSource, Box<CompleteDiagnostic>>,
    limits: SyntaxLimits,
) {
    let parsed = outcome.unwrap_or_else(|refusal| panic!("expected admission, got {refusal:?}"));
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(parsed.effective_limits(), limits);
}

/// Deep brackets parse under raised token and node ceilings, which the
/// parse records. 6,000 nested parentheses (through [`fsl_cst::parse`])
/// and 6,000 nested `Option<...>` (through [`fsl_cst::parse_source`]) on a
/// 512 KiB thread are admitted outright.
#[trace("TC-722", "FR-256-AC-1")]
#[test]
fn deep_brackets_parse_under_raised_ceilings_with_the_limits_recorded() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    on_bounded_stack(move || {
        const DEPTH: usize = 6_000;
        let limits = SyntaxLimits::default()
            .with_tokens(10_000_000)
            .with_nodes(10_000_000);

        let parens = nested_parens(DEPTH);
        let outcome = fsl_cst::parse(
            &qsl3309_parser_context,
            identity("deep-parens"),
            "limits.native",
            parens.as_bytes(),
            limits,
        );
        assert_admitted_under(outcome, limits);

        let options = nested_options(DEPTH);
        let source = read_source(
            identity("deep-options"),
            "limits.native",
            options.as_bytes(),
            limits.source_bytes,
        )
        .unwrap();
        let outcome = fsl_cst::parse_source(&qsl3309_parser_context, source, limits);
        assert_admitted_under(outcome, limits);
    });
}

/// FR-521 row 11 (TC-1316): `s1.input_bytes` is the successor of the legacy
/// `source_bytes` dimension. A zero allowance refuses any non-empty source,
/// naming the bound; the source's own length admits (exact) and one byte short
/// refuses (see `a_caller_raised_source_byte_ceiling_admits_past_the_default`).
#[trace("TC-1316", "FR-001-AC-4", "FR-521-AC-5")]
#[test]
fn a_zero_source_byte_allowance_refuses_a_non_empty_source() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = "// x\n";
    let refusal = fsl_cst::parse(
        &qsl3309_parser_context,
        identity("bytes-zero"),
        "limits.native",
        text.as_bytes(),
        SyntaxLimits {
            source_bytes: 0,
            ..SyntaxLimits::default()
        },
    )
    .unwrap_err();
    assert_eq!(refusal.code, CompleteCode::StageLimitExceeded);
    assert_eq!(refusal.limit(), Some(SyntaxLimit::SourceBytes { bound: 0 }));
    let exact = SyntaxLimits {
        source_bytes: text.len(),
        ..SyntaxLimits::default()
    };
    assert!(parse("bytes-exact", text, exact).is_ok());
}
