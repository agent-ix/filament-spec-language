// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bracket nesting, chain lengths, parser-step bounds and stack safety for the
//! complete-V1 parser. Every parse runs on a 512 KiB thread at the default
//! ceilings; see `tests/it/nesting_levels.rs` in the root crate for the
//! native parser.
use fsl_cst::{
    CompleteCode, CompleteDiagnostic, ParsedSource, Production, RecoveryKind, SyntaxLimits,
};
use fsl_foundation::{Phase, SourceIdentity, SyntaxLimit};
use ix_trace_rs::trace;

fn identity(id: &str) -> SourceIdentity {
    SourceIdentity {
        authority: "test".into(),
        identity: format!("test:{id}"),
    }
}

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n";

/// Everything before a function body expression. The body's `{` is one
/// bracket pair; the parameter list's `()` closes before it.
fn function_prefix() -> String {
    format!("{HEADER}function f using Complete (x: Integer): Boolean pure {{ ")
}

fn function(body: &str) -> String {
    format!("{}{body} }}\n", function_prefix())
}

fn temporal(formula: &str) -> String {
    format!(
        "{HEADER}temporal W using Complete over (s: Integer) clock \"t\" on origin {{ {formula} }}\n"
    )
}

fn parse(text: &str) -> Result<ParsedSource, Box<CompleteDiagnostic>> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    fsl_cst::parse(
        &qsl3309_parser_context,
        identity("nesting"),
        "nesting.native",
        text.as_bytes(),
        SyntaxLimits::default(),
    )
}

/// Parse `text`, which must be admitted without diagnostics.
fn admitted(text: &str) -> ParsedSource {
    let parsed = parse(text).expect("within the default ceilings");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    parsed
}

/// Run `run` on a 512 KiB thread, the stack the verification procedure
/// names. Overflowing it aborts the test process.
fn on_bounded_stack<F: FnOnce() + Send + 'static>(run: F) {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("spawn a 512 KiB thread")
        .join()
        .expect("the parser must not overflow a 512 KiB stack");
}

/// The limit a refusal names, asserting it is a resource refusal whose
/// message renders that same limit, with code `stage_limit_exceeded` for
/// every kind.
fn refused_limit(error: &CompleteDiagnostic) -> SyntaxLimit {
    let limit = error
        .limit()
        .expect("a syntax refusal carries its typed limit");
    assert_eq!(error.code, CompleteCode::StageLimitExceeded, "{error}");
    assert_eq!(error.message, limit.to_string());
    limit
}

fn repeat_join(item: &str, separator: &str, count: usize) -> String {
    std::iter::repeat_n(item, count)
        .collect::<Vec<_>>()
        .join(separator)
}

// One chain per shape. `elements` counts operators, prefixes, `let`s or
// `if`s.
fn sum_chain(elements: usize) -> String {
    function(&repeat_join("x", " + ", elements + 1))
}
fn implies_chain(elements: usize) -> String {
    function(&repeat_join("true", " implies ", elements + 1))
}
fn not_chain(elements: usize) -> String {
    function(&format!("{}true", "not ".repeat(elements)))
}
fn let_chain(elements: usize) -> String {
    function(&format!("{}x", "let v = x in ".repeat(elements)))
}
fn if_chain(elements: usize) -> String {
    function(&format!("{}x", "if true then x else ".repeat(elements)))
}
fn let_value_chain(elements: usize) -> String {
    function(&format!(
        "{}x{}",
        "let v = ".repeat(elements),
        " in x".repeat(elements)
    ))
}
fn if_condition_chain(elements: usize) -> String {
    function(&format!(
        "{}x{}",
        "if ".repeat(elements),
        " then x else x".repeat(elements)
    ))
}
fn if_then_chain(elements: usize) -> String {
    function(&format!(
        "{}x{}",
        "if true then ".repeat(elements),
        " else x".repeat(elements)
    ))
}
fn always_chain(elements: usize) -> String {
    temporal(&format!("{}true", "always [0,1] ".repeat(elements)))
}
fn temporal_implies_chain(elements: usize) -> String {
    temporal(&repeat_join("true", " implies ", elements + 1))
}
fn temporal_not_chain(elements: usize) -> String {
    temporal(&format!("{}true", "not ".repeat(elements)))
}

/// `elements` parses, and `elements + 1` is refused naming the token or
/// syntax-node ceiling.
fn assert_longest_chain(name: &str, elements: usize, build: fn(usize) -> String) {
    if let Err(error) = parse(&build(elements)) {
        panic!("{name}: the {elements}-element chain must parse: {error}");
    }
    let error = parse(&build(elements + 1)).expect_err("one element longer exceeds a ceiling");
    let limit = refused_limit(&error);
    let defaults = SyntaxLimits::default();
    assert!(
        limit
            == SyntaxLimit::Tokens {
                bound: defaults.tokens
            }
            || limit
                == SyntaxLimit::Nodes {
                    bound: defaults.nodes
                },
        "{name}: one element longer must name the token or node ceiling, got {limit:?}"
    );
}

#[trace("TC-012", "NFR-001-M-4")]
#[test]
fn parenthesized_sum_five_deep_parses() {
    on_bounded_stack(|| {
        admitted(&function("(((((x + x) + x) + x) + x) + x)"));
    });
}

fn nested_options(depth: usize) -> String {
    format!(
        "{HEADER}type T = {}Integer{};\n",
        "Option<".repeat(depth),
        ">".repeat(depth)
    )
}

/// The deepest `Option<…>` nest whose unit `limits` admit, by bisection.
fn deepest_options(limits: SyntaxLimits) -> usize {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let (mut low, mut high) = (0_usize, 200_000_usize);
    while low + 1 < high {
        let middle = (low + high) / 2;
        let text = nested_options(middle);
        if fsl_cst::parse(
            &qsl3309_parser_context,
            identity("options"),
            "options.native",
            text.as_bytes(),
            limits,
        )
        .is_ok()
        {
            low = middle;
        } else {
            high = middle;
        }
    }
    low
}

/// `fsl_cst::SyntaxLimits` holds source bytes, tokens, nodes and parser work
/// steps, each set through its builder method; parser steps bound the
/// parse; and brackets nested 10,000 deep parse at the default limits.
#[trace("TC-723", "FR-256-AC-3")]
#[test]
fn ten_thousand_nested_brackets_parse_at_the_default_limits() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let limits = SyntaxLimits::default()
        .with_source_bytes(7)
        .with_tokens(8)
        .with_nodes(9)
        .with_steps(10);
    assert_eq!(
        limits,
        SyntaxLimits {
            source_bytes: 7,
            tokens: 8,
            nodes: 9,
            steps: 10,
            ..SyntaxLimits::default()
        }
    );
    let text = nested_options(3);
    let starved = fsl_cst::parse(
        &qsl3309_parser_context,
        identity("options"),
        "options.native",
        text.as_bytes(),
        SyntaxLimits::default().with_steps(1),
    )
    .expect_err("one parser step per token is too few to parse");
    assert!(
        matches!(refused_limit(&starved), SyntaxLimit::Steps { .. }),
        "{starved:?}"
    );
    on_bounded_stack(|| {
        admitted(&nested_options(10_000));
    });
}

/// With the node ceiling at 200,000 and every other limit at its default,
/// brackets nested to the depth the default token ceiling admits parse, and
/// one pair deeper is refused naming the token ceiling and its bound.
///
/// Partial for FR-256-AC-2: the setting name (`s1.tokens`), the count
/// reached and raising the setting through FR-255's settings operation are
/// slice B5's, with FR-255.
#[trace("TC-723", "FR-256-AC-2")]
#[test]
fn brackets_nest_to_the_default_token_ceiling() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    on_bounded_stack(move || {
        let limits = SyntaxLimits::default().with_nodes(200_000);
        let deepest = deepest_options(limits);
        let text = nested_options(deepest);
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            identity("options"),
            "options.native",
            text.as_bytes(),
            limits,
        )
        .expect("the deepest nest within the token ceiling parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let error = fsl_cst::parse(
            &qsl3309_parser_context,
            identity("options"),
            "options.native",
            nested_options(deepest + 1).as_bytes(),
            limits,
        )
        .expect_err("one pair deeper exceeds the token ceiling");
        assert_eq!(
            refused_limit(&error),
            SyntaxLimit::Tokens { bound: 100_000 }
        );
    });
}

// Each value in `f(f(...f(x,)...,),)` fails as a tuple and is read again as
// a call argument list. The parser reuses the argument it already matched,
// so the work stays linear in depth: the typo is a recoverable syntax error
// at the default ceilings, not a work-budget refusal.
#[trace("TC-012", "FSpec-TC-222", "FSpec-FR-302-AC-2")]
#[test]
fn nested_trailing_comma_typo_exposes_a_recovery_within_the_work_budget() {
    on_bounded_stack(|| {
        for body in [
            "f(g(f(g(x,)),))".to_owned(),
            format!("{}x{}", "f(".repeat(6), ",)".repeat(6)),
            format!("{}x{}", "f(".repeat(24), ",)".repeat(24)),
        ] {
            let text = function(&body);
            let parsed = parse(&text).unwrap_or_else(|error| panic!("{body}: {error:?}"));
            assert_eq!(parsed.cst().render(), text.as_bytes());
            assert!(!parsed.is_admissible(), "{body}");
            assert_eq!(
                parsed.diagnostics()[0].code,
                CompleteCode::InvalidSyntax,
                "{body}"
            );
            assert!(!parsed.cst().recoveries().is_empty(), "{body}");
        }
    });
}

// The diagnostic locates the innermost offending token. FR-762 separately
// defines the recovery region as the whole skipped declaration; that region
// is not the diagnostic's token span (FSpec FR-302-AC-2).
#[trace("TC-012", "FSpec-TC-222", "FSpec-FR-302-AC-2")]
#[test]
fn nested_trailing_comma_typo_recovery_points_at_the_offending_comma() {
    on_bounded_stack(|| {
        let body = "f(g(f(g(x,)),))";
        let text = function(body);
        let parsed = parse(&text).unwrap_or_else(|error| panic!("{error:?}"));
        assert!(!parsed.is_admissible());
        let recoveries = parsed.cst().recoveries();
        assert_eq!(recoveries.len(), 1, "{recoveries:?}");
        // `f(g(f(g(x,)),))`: the innermost trailing comma is the `,` right
        // after `x`; the token right after it is the `)` that closes `g(`.
        let comma = body.find("x,").expect("the innermost trailing comma") + 1;
        let offending = function_prefix().len() + comma + 1;
        assert_eq!(
            (recoveries[0].span.start, recoveries[0].span.end),
            (HEADER.len(), text.trim_end().len()),
            "FR-762 recovers the whole failed declaration"
        );
        let diagnostic = parsed.diagnostics().first().expect("located grammar error");
        assert_eq!(
            diagnostic.byte_span(),
            Some(fsl_foundation::Span {
                start: offending,
                end: offending + 1,
            })
        );
        assert_eq!(&text[offending..offending + 1], ")");
        assert_eq!(recoveries[0].kind, RecoveryKind::Delete);
    });
}

// NFR-001 and FR-255: a caller-selected parser-step bound is honored independently
// of the parser's memoization and the default allowance per source token.
#[trace("TC-012")]
#[test]
fn a_parser_step_bound_refusal_names_the_step_limit() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    on_bounded_stack(move || {
        let text = function("not not not not true");
        assert!(parse(&text)
            .expect("valid under default limits")
            .is_admissible());
        let error = fsl_cst::parse(
            &qsl3309_parser_context,
            identity("work-limit"),
            "work-limit.native",
            text.as_bytes(),
            SyntaxLimits::default().with_steps(1),
        )
        .expect_err("the selected parser-step bound is exhausted");
        assert!(
            matches!(refused_limit(&error), SyntaxLimit::Steps { .. }),
            "{error:?}"
        );
        assert_eq!(error.phase, Phase::Parse);
    });
}

#[trace("TC-012", "NFR-001-M-3")]
#[test]
fn exhausting_the_node_ceiling_names_the_node_ceiling() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let limits = SyntaxLimits {
        nodes: 20,
        ..SyntaxLimits::default()
    };
    let error = fsl_cst::parse(
        &qsl3309_parser_context,
        identity("nodes"),
        "nodes.native",
        function("x + x + x + x").as_bytes(),
        limits,
    )
    .expect_err("20 nodes cannot hold the unit");
    assert_eq!(refused_limit(&error), SyntaxLimit::Nodes { bound: 20 });
}

#[trace("TC-012", "NFR-001-M-2")]
#[test]
fn exhausting_the_token_ceiling_names_the_token_ceiling() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let limits = SyntaxLimits {
        tokens: 40,
        ..SyntaxLimits::default()
    };
    let error = fsl_cst::parse(
        &qsl3309_parser_context,
        identity("tokens"),
        "tokens.native",
        function("x + x + x + x").as_bytes(),
        limits,
    )
    .expect_err("40 leaves cannot hold the unit");
    assert_eq!(refused_limit(&error), SyntaxLimit::Tokens { bound: 40 });
    assert_eq!(error.phase, Phase::Lex);
}

/// The longest chain of each shape the default ceilings admit parses, and
/// one element more names the ceiling it hits.
///
/// Partial for FR-256-AC-2: the setting name, the count reached and
/// raising the setting through FR-255's settings operation are slice B5's,
/// with FR-255.
#[trace("TC-012", "NFR-001-M-2", "NFR-001-M-3", "TC-723", "FR-256-AC-2")]
#[test]
fn longest_chains_parse_and_one_longer_names_a_ceiling() {
    on_bounded_stack(|| {
        assert_longest_chain("+", 9_995, sum_chain);
        assert_longest_chain("implies", 5_553, implies_chain);
        assert_longest_chain("not", 49_978, not_chain);
        assert_longest_chain("let", 4_164, let_chain);
        assert_longest_chain("if", 2_271, if_chain);
        assert_longest_chain("let value", 4_164, let_value_chain);
        assert_longest_chain("if condition", 2_173, if_condition_chain);
        assert_longest_chain("if then", 2_271, if_then_chain);
    });
}

#[trace("TC-012", "NFR-001-M-2", "NFR-001-M-3")]
#[test]
fn longest_temporal_chains_parse_and_one_longer_names_a_ceiling() {
    on_bounded_stack(|| {
        assert_longest_chain("always", 12_493, always_chain);
        assert_longest_chain("temporal implies", 8_330, temporal_implies_chain);
        assert_longest_chain("temporal not", 49_975, temporal_not_chain);
    });
}

// A failed parse discards the matches of a deep chain without recursing.
#[trace("TC-012")]
#[test]
fn a_deep_chain_that_fails_to_parse_is_discarded_on_a_bounded_stack() {
    on_bounded_stack(|| {
        let parsed = parse(&function(&format!("{}x true", "not ".repeat(20_000))))
            .expect("a syntax error is a recovered parse, not a refusal");
        assert!(!parsed.is_admissible());
        assert!(!parsed.cst().recoveries().is_empty());
    });
}

// A long chain yields a deep CST; rendering and identity work stay
// iterative on it.
#[trace("TC-012", "FSpec-TC-222", "FSpec-FR-302-AC-1")]
#[test]
fn a_deep_cst_renders_and_resolves_identities_on_a_bounded_stack() {
    on_bounded_stack(|| {
        let text = not_chain(20_000);
        let parsed = admitted(&text);
        let cst = parsed.cst();
        assert_eq!(cst.render(), text.as_bytes());
        let root = cst.root();
        assert_eq!(cst.render_node(root).expect("own node"), text.as_bytes());
        // The operand under every `not` is the deepest node.
        let deepest = cst
            .nodes()
            .iter()
            .find(|node| node.production() == Production::Primary)
            .expect("the operand");
        assert!(cst.structural_path(deepest).len() > 20_000);
    });
}

fn longest_admitted(build: fn(usize) -> String) -> usize {
    let (mut low, mut high) = (0_usize, 60_000_usize);
    while low + 1 < high {
        let middle = (low + high) / 2;
        if parse(&build(middle)).is_ok() {
            low = middle;
        } else {
            high = middle;
        }
    }
    low
}

// Re-derives the lengths `assert_longest_chain` uses:
// `cargo test -p fsl-cst --test it nesting_levels::probe -- --ignored --nocapture`.
#[test]
#[ignore = "make parser-nesting-probes: probe, prints the longest chain of each shape the default ceilings admit"]
fn probe_longest_chains_at_default_ceilings() {
    on_bounded_stack(|| {
        for (name, build) in [
            ("+", sum_chain as fn(usize) -> String),
            ("implies", implies_chain),
            ("not", not_chain),
            ("let", let_chain),
            ("if", if_chain),
            ("let value", let_value_chain),
            ("if condition", if_condition_chain),
            ("if then", if_then_chain),
            ("always", always_chain),
            ("temporal implies", temporal_implies_chain),
            ("temporal not", temporal_not_chain),
        ] {
            println!("{name}: {}", longest_admitted(build));
        }
    });
}

// Chains parse in time and memory linear in their length:
// `cargo test --profile benchmark -p fsl-cst --test it nesting_levels::probe_chain -- --ignored --nocapture`.
#[test]
#[ignore = "make parser-nesting-probes: probe, wall-clock timings belong outside the default test run"]
fn probe_chain_parse_time() {
    on_bounded_stack(|| {
        for (name, text) in [
            ("not x 20000", not_chain(20_000)),
            ("always x 10000", always_chain(10_000)),
            ("not x 10000", not_chain(10_000)),
            ("always x 5000", always_chain(5_000)),
        ] {
            let started = std::time::Instant::now();
            let parsed = admitted(&text);
            let elapsed = started.elapsed();
            println!(
                "{name}: {elapsed:?}, {} nodes, {} tokens",
                parsed.cst().nodes().len(),
                parsed.cst().tokens().len()
            );
            assert!(elapsed < std::time::Duration::from_secs(1), "{name}");
        }
    });
}
