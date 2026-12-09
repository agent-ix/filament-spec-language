// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-171: the shared grammar's `hyper-clause` over `behaviours` -- object
//! parameters, `of` quantifiers with fairness, `align skip`, `match` with step
//! labels and `stutter`, and trace-indexed reads -- parses to its productions,
//! and the finite trace domain keeps its meaning (TC-596).
use fsl_cst::{SyntaxLimits, ParsedSource, Production};
use fsl_foundation::{SourceIdentity, Span};
use ix_trace_rs::trace;

fn source(declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile inf = \"filament.temporal.infinite-trace/v1\";\n{declarations}"
    )
}

fn parse(text: &str) -> ParsedSource {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity {
            authority: "test".into(),
            identity: "test:hyper-clause".into(),
        },
        "hyper.native",
        text.as_bytes(),
        SyntaxLimits::default(),
    )
    .expect("S1 reads the unit")
}

fn texts<'t>(text: &'t str, parsed: &ParsedSource, production: Production) -> Vec<&'t str> {
    parsed
        .cst()
        .nodes()
        .iter()
        .filter(|node| node.production() == production)
        .map(|node| {
            let Span { start, end } = node.span();
            &text[start..end]
        })
        .collect()
}

/// FR-171-AC-1, AC-2: a clause over `behaviours` with an object parameter,
/// two quantifiers (one with a fairness constraint), an `align skip` list, a
/// `match` block of step labels and a body of indexed reads parses to one
/// node of each production.
#[trace("TC-596", "FR-171-AC-1", "FR-171-AC-2")]
#[test]
fn a_clause_over_behaviours_parses_to_its_productions() {
    let text = source(
        "hyper NonInterference using inf over behaviours (v: V::Vault)\n\
         forall trace a of V fair weak V::Vault::step;\n\
         forall trace b of V\n\
         align skip { V::Vault::mix }\n\
         match { a.step.op = b.step.op and a.step.V::Vault::step.i = b.step.V::Vault::step.i \
         and not (a.step.receiver = stutter) }\n\
         { always holds(v.l @ a = v.l @ b) }",
    );
    let parsed = parse(&text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(
        texts(&text, &parsed, Production::BehavioursDomain),
        ["behaviours (v: V::Vault)"]
    );
    assert_eq!(
        texts(&text, &parsed, Production::Quantifier),
        [
            "forall trace a of V fair weak V::Vault::step;",
            "forall trace b of V"
        ]
    );
    assert_eq!(
        texts(&text, &parsed, Production::AlignSkip),
        ["align skip { V::Vault::mix }"]
    );
    assert_eq!(texts(&text, &parsed, Production::MatchBlock).len(), 1);
    assert_eq!(
        texts(&text, &parsed, Production::StepLabel),
        [
            "a.step.op",
            "b.step.op",
            "a.step.V::Vault::step.i",
            "b.step.V::Vault::step.i",
            "a.step.receiver"
        ]
    );
    assert_eq!(
        texts(&text, &parsed, Production::IndexedRead),
        ["v.l @ a", "v.l @ b"]
    );
}

/// FR-171 "Behavior": the finite trace domain `t in Q bounded N` keeps its
/// meaning, even when a trace variable is named `behaviours`.
#[trace("TC-596", "FR-171-AC-1")]
#[test]
fn a_finite_trace_domain_still_parses_as_a_trace_domain() {
    for domain in ["traces", "behaviours"] {
        let text = source(&format!(
            "hyper Secret using inf over {domain} in M::Execution bounded 2 forall trace a exists trace b {{ true }}"
        ));
        let parsed = parse(&text);
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        assert_eq!(texts(&text, &parsed, Production::TraceDomain).len(), 1);
        assert!(texts(&text, &parsed, Production::BehavioursDomain).is_empty());
    }
}

/// An indexed read is a syntax of a hyper clause: in a function body, `@` is
/// not a token the grammar admits.
#[trace("TC-596", "FR-171-AC-1")]
#[test]
fn an_indexed_read_outside_a_hyper_or_temporal_condition_is_a_syntax_error() {
    let text = source("function f using inf(x: Integer): Integer pure { x @ a }");
    let parsed = parse(&text);
    assert!(!parsed.is_admissible());
    assert_eq!(
        parsed.diagnostics()[0].byte_span().expect("located").start,
        text.find('@').expect("the read")
    );
}

/// FR-091 "Integer power spelling" with FR-171: `@` binds tighter than every
/// operator, so an indexed read is the base of a power, `v.l @ a ^ 2` being
/// `(v.l @ a) ^ 2`; a power is no operand of `@`, so `v.l ^ 2 @ a` is a
/// syntax error at the `@`.
#[trace("TC-596", "FR-171-AC-1", "FR-091-AC-3")]
#[test]
fn an_indexed_read_is_the_base_of_a_power_and_a_power_is_not_indexed() {
    let clause = |condition: &str| {
        source(&format!(
            "hyper NonInterference using inf over behaviours (v: V::Vault)\n\
             forall trace a of V forall trace b of V\n\
             {{ always holds({condition}) }}"
        ))
    };
    let text = clause("v.l @ a ^ 2 = v.l @ b ^ -1");
    let parsed = parse(&text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(
        texts(&text, &parsed, Production::IndexedRead),
        ["v.l @ a", "v.l @ b"]
    );
    let text = clause("v.l ^ 2 @ a = v.l");
    let parsed = parse(&text);
    assert!(!parsed.is_admissible());
    assert_eq!(
        parsed.diagnostics()[0].byte_span().expect("located").start,
        text.find('@').expect("the read")
    );
}

/// FSpec FR-501-AC-2 (parse half; FR-612 owns the S3 refusal): an indexed read
/// in an ordinary temporal clause's `holds(...)` is recognized by the same
/// expression grammar as in a hyper body, so S1 reports no syntax error and
/// the refusal is the checker's named `unsupported_construct`.
#[trace("FSpec-TC-1003", "FSpec-FR-501-AC-2")]
#[test]
fn an_indexed_read_in_an_ordinary_temporal_clause_parses_for_the_checker_refusal() {
    let text = source("temporal T using inf over (v: M::V) on origin { always holds(v.l @ a) }");
    let parsed = parse(&text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(texts(&text, &parsed, Production::IndexedRead), ["v.l @ a"]);
}

/// FSpec FR-501-AC-8 and QSL-2599: an empty `align skip` list parses; FR-172 refuses it at S3.
#[trace("FSpec-TC-1008", "FSpec-FR-501-AC-8")]
#[test]
fn an_empty_align_skip_list_parses_for_the_s3_refusal() {
    let nonempty = source(
        "hyper NI using inf over behaviours (v: V::Vault)\n\
         forall trace a of V forall trace b of V\n\
         align skip { M::T::op }\n\
         { always holds(v.l @ a = v.l @ b) }",
    );
    assert!(parse(&nonempty).is_admissible(), "{nonempty}");

    let text = source(
        "hyper NI using inf over behaviours (v: V::Vault)\n\
         forall trace a of V forall trace b of V\n\
         align skip {}\n\
         { always holds(v.l @ a = v.l @ b) }",
    );
    let parsed = parse(&text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
}

/// FR-171 "Behavior", FR-631-AC-4: a clause over `behaviours` with an empty
/// object-parameter list parses to a domain with no `Parameter`, as the bare
/// `behaviours` does.
#[trace("TC-596", "FR-171-AC-1")]
#[test]
fn a_clause_over_behaviours_with_no_object_parameter_parses() {
    for domain in ["behaviours ()", "behaviours"] {
        let text = source(&format!(
            "hyper Whole using inf over {domain} \
             forall trace a of V forall trace b of V {{ always holds(true) }}"
        ));
        let parsed = parse(&text);
        assert!(
            parsed.is_admissible(),
            "{domain}: {:?}",
            parsed.diagnostics()
        );
        assert_eq!(
            texts(&text, &parsed, Production::BehavioursDomain),
            [domain]
        );
        assert!(texts(&text, &parsed, Production::Parameter).is_empty());
    }
}
