// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-450: the shared grammar's `abstraction-decl` -- `abstraction
//! <name> using <alias> { <binding>+ }` with `type`, `population` and
//! `operation` bindings -- parses to one `AbstractionDeclaration` node
//! (TC-811, the S1 half). The Rust positions are quoted strings: an unquoted
//! one is refused at its token. FR-304-AC-8 also needs the compile path, which
//! this test does not exercise.
use fsl_cst::{CompleteCode, ParsedSource, Production, SyntaxLimits};
use fsl_foundation::{SourceIdentity, Span};
use ix_trace_rs::trace;

fn source(declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n{declarations}"
    )
}

fn parse(text: &str) -> ParsedSource {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity {
            authority: "test".into(),
            identity: "test:abstraction-declaration".into(),
        },
        "abstraction.native",
        text.as_bytes(),
        SyntaxLimits::default(),
    )
    .expect("S1 reads the unit")
}

fn spans_of(parsed: &ParsedSource, production: Production) -> Vec<Span> {
    parsed
        .cst()
        .nodes()
        .iter()
        .filter(|node| node.production() == production)
        .map(|node| node.span())
        .collect()
}

fn slice(text: &str, span: Span) -> &str {
    &text[span.start..span.end]
}

/// TC-811 step 1 (S1 half): one declaration with an object binding naming two
/// fields, a population binding and an operation binding with two parameters
/// parses to one `AbstractionDeclaration`, three binding nodes, two
/// `FieldBinding`s and two `ParameterBinding`s, each spanning through its own
/// last token.
#[test]
fn an_abstraction_declaration_parses_its_three_binding_forms() {
    let object = "type M::Thing to \"store::Thing\" { ready to \"is_ready\"; label to \"0\"; };";
    let population = "population M::Things to \"things\";";
    let frame = "operation M::Thing::act to \"store::act\" receiver \"self\" (amount to \"amount\", extra to \"extra\") result means Boolean;";
    let declaration =
        format!("abstraction Link using Complete {{ {object} {population} {frame} }}");
    let text = source(&declaration);
    let parsed = parse(&text);
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());

    let declarations = spans_of(&parsed, Production::AbstractionDeclaration);
    let [whole] = declarations[..] else {
        panic!("one abstraction declaration: {declarations:?}");
    };
    assert_eq!(slice(&text, whole), declaration);

    let single = |production| {
        let spans = spans_of(&parsed, production);
        let [span] = spans[..] else {
            panic!("one {production:?}: {spans:?}");
        };
        slice(&text, span).to_owned()
    };
    assert_eq!(single(Production::ObjectBinding), object);
    assert_eq!(single(Production::PopulationBinding), population);
    assert_eq!(single(Production::FrameBinding), frame);
    assert_eq!(single(Production::ResultView), "result means Boolean");

    let fields: Vec<&str> = spans_of(&parsed, Production::FieldBinding)
        .into_iter()
        .map(|span| slice(&text, span))
        .collect();
    assert_eq!(fields, ["ready to \"is_ready\";", "label to \"0\";"]);
    let parameters: Vec<&str> = spans_of(&parsed, Production::ParameterBinding)
        .into_iter()
        .map(|span| slice(&text, span))
        .collect();
    assert_eq!(parameters, ["amount to \"amount\"", "extra to \"extra\""]);
}

/// TC-811 steps 3 and 4 (S1 half): a declaration with no binding, a `type`
/// binding whose Rust path is unquoted, and an operation with an unquoted
/// receiver each fail at the first token the grammar does not admit, and S1
/// reports it as invalid syntax.
#[test]
fn a_malformed_abstraction_declaration_fails_at_the_token_the_grammar_refuses() {
    for (declaration, offending) in [
        ("abstraction Link using Complete { }", "}"),
        (
            "abstraction Link using Complete { type M::Thing to store::Thing; }",
            "store",
        ),
        (
            "abstraction Link using Complete { population M::Things to things; }",
            "things",
        ),
        (
            "abstraction Link using Complete { operation M::Thing::act to \"act\" receiver self (); }",
            "self",
        ),
        (
            "abstraction Link using Complete { operation M::Thing::act to \"act\" receiver \"self\" () result means Boolean;; }",
            ";",
        ),
    ] {
        let text = source(declaration);
        let parsed = parse(&text);
        assert!(!parsed.is_admissible(), "{declaration}");
        let diagnostic = &parsed.diagnostics()[0];
        assert_eq!(
            diagnostic.code,
            CompleteCode::InvalidSyntax,
            "{declaration}"
        );
        let located = diagnostic.byte_span().expect("located");
        assert_eq!(slice(&text, located), offending, "{declaration}");
    }
}

/// FSpec shared grammar "Abstraction relation declaration": `field`, `source`,
/// `target`, `source_position` and `target_position` are keywords only in
/// their abstraction-binding positions and identifiers elsewhere.
#[trace("FSpec-TC-180", "FSpec-FR-339-AC-1")]
#[test]
fn abstraction_selector_words_are_identifiers_outside_their_bindings() {
    let binding = "relationship M::Owns to \"owns\" { source field \"s\"; target field \"t\"; source_position field \"sp\"; target_position field \"tp\"; };";
    let object = "type M::Thing to \"store::Thing\" identity field \"id\";";
    let text = source(&format!(
        "abstraction Link using Complete {{ {object} {binding} }}"
    ));
    let parsed = parse(&text);
    assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    assert_eq!(spans_of(&parsed, Production::RelationshipSelector).len(), 4);

    for word in [
        "field",
        "source",
        "target",
        "source_position",
        "target_position",
    ] {
        let text = source(&format!(
            "record {word} {{ {word}: Integer; }}\nfunction {word} using Complete({word}: Integer): Integer pure {{ let {word} = {word} in {word} }}"
        ));
        let parsed = parse(&text);
        assert!(parsed.is_admissible(), "{text}: {:?}", parsed.diagnostics());
    }
}

#[trace("FSpec-FR-450-AC-13", "FSpec-FR-450-AC-14")]
#[test]
fn abstraction_adapter_suffixes_are_located_and_required_parts_cannot_be_omitted() {
    let declaration = r#"abstraction Link using Complete {
        type M::Wallet to "Wallet" construct "Wallet::new"(amount) {
            amount to get "Wallet::amount" via "to_model" inverse "from_model";
        };
        operation M::Wallet::update to "Wallet::update" receiver "self" ()
            result means M::Outcome cases { "Err::Short" as short; "Ok" as success; }
            types ("Currency") effects () executor "run";
    }"#;
    let text = source(declaration);
    let parsed = parse(&text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    for (production, expected) in [
        (
            Production::BindingConstructor,
            r#"construct "Wallet::new"(amount)"#,
        ),
        (Production::BindingGetter, r#"get "Wallet::amount""#),
        (
            Production::BindingConversion,
            r#"via "to_model" inverse "from_model""#,
        ),
        (
            Production::BindingOutcomes,
            r#"cases { "Err::Short" as short; "Ok" as success; }"#,
        ),
        (Production::BindingTypeArguments, r#"types ("Currency")"#),
        (Production::BindingEffects, "effects ()"),
        (Production::BindingExecutor, r#"executor "run""#),
    ] {
        let spans = spans_of(&parsed, production);
        assert_eq!(spans.len(), 1);
        assert_eq!(slice(&text, spans[0]), expected);
    }
    let outcomes = spans_of(&parsed, Production::BindingOutcome);
    assert_eq!(outcomes.len(), 2);
    assert_eq!(slice(&text, outcomes[0]), r#""Err::Short" as short;"#);
    for (before, after) in [
        ("(amount)", "()"),
        (r#" inverse "from_model""#, ""),
        (r#"types ("Currency")"#, "types ()"),
    ] {
        let changed = source(&declaration.replace(before, after));
        assert!(!parse(&changed).is_admissible(), "{changed}");
    }
}
