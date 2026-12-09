// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete-V1 document analysis and canonical-format round-tripping.
use filament_spec_language::complete::{
    self, analyze_document, format_document, DocumentBinding, SourceEdit,
};
use fsl_cst::{
    parse, CompleteCause, CompleteCode, CompleteDiagnostic, HostCause, SyntaxLimits, TokenClass,
};
use fsl_foundation::diagnostic::LimitKind;
use fsl_foundation::selection::ProfileCatalog;
use fsl_foundation::{SourceIdentity, Span};
use fsl_semantics::value::{DefinitionRole, HeaderLayer};
use ix_trace_rs::trace;

fn ugly(profile: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\"; profile Complete=\"{profile}\"; record Reading{{datum:Decimal[-2,4;18,4;nearest-even];}} function Bits using Complete ():Float32[nearest-even] pure{{float32(bits:0x7fc00001)}}",
    )
}

fn identity() -> SourceIdentity {
    SourceIdentity {
        authority: "test".into(),
        identity: "test:editor".into(),
    }
}

fn binding(profile: &str) -> DocumentBinding {
    DocumentBinding {
        source: identity(),
        profile: profile.to_owned(),
    }
}

fn catalog() -> (ProfileCatalog, String) {
    let selected = "filament.value.complete/v1".to_owned();
    (ProfileCatalog::new([selected.clone()]).unwrap(), selected)
}

/// The built-in header catalog admits all six lock layers, including the
/// temporal layer, while leaving unknown identities outside the catalog.
#[trace("FR-110-AC-13", "TC-490")]
#[test]
fn the_header_profile_catalog_admits_the_temporal_layer() {
    let catalog = complete::header_profile_catalog();
    for layer in HeaderLayer::ALL {
        assert!(catalog.contains(layer.identity()), "missing {layer:?}");
    }
    assert!(!catalog.contains("test:unknown-profile"));
    assert!(!catalog.contains(DefinitionRole::IeeeProfile.identity()));

    let source = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "profile t = \"filament.temporal.complete/v1\";\n",
        "record Reading { datum: Integer; }\n",
    )
    .as_bytes();
    let parsed = complete::parse_with_catalog(
        &complete::CompleteParser::new(),
        identity(),
        "temporal.native",
        source,
        &catalog,
        SyntaxLimits::default(),
    )
    .expect("the source is readable");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
}

/// The complete-V1 entry object reuses its process-owned parser across inputs.
#[trace("NFR-141-AC-10")]
#[test]
fn one_complete_parser_handles_repeated_profile_checked_inputs() {
    let parser = complete::CompleteParser::new();
    let catalog = complete::header_profile_catalog();
    let source = concat!(
        "language \"ix:native\" edition \"1-draft\";\n",
        "profile Complete = \"filament.value.complete/v1\";\n",
        "function f using Complete (): Integer pure { 1 }\n",
    );
    for identity in ["test:one", "test:two"] {
        let parsed = parser
            .parse_with_catalog(
                SourceIdentity {
                    authority: "test".into(),
                    identity: identity.to_owned(),
                },
                "reused.native",
                source.as_bytes(),
                &catalog,
                SyntaxLimits::default(),
            )
            .expect("valid source parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    }
}

#[trace("FSpec-TC-223", "FSpec-FR-303-AC-1")]
#[test]
fn formatting_is_idempotent_and_preserves_semantic_tokens() {
    let (catalog, profile) = catalog();
    let source = ugly(&profile);
    let parsed = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        source.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let first = format_document(
        &complete::CompleteParser::new(),
        &parsed,
        binding(&profile),
        &catalog,
        SyntaxLimits::default(),
    )
    .unwrap();
    assert_eq!(first.edits.len(), 1);
    let formatted = complete::apply_edits(
        &complete::CompleteParser::new(),
        &parsed,
        identity(),
        &first.edits,
        SyntaxLimits::default(),
    )
    .unwrap();
    assert!(formatted.is_admissible(), "{:?}", formatted.diagnostics());
    assert!(formatted.source().text().contains("nearest-even"));
    assert!(!formatted.source().text().contains("nearest - even"));
    assert!(formatted.source().text().contains("0x7fc00001"));
    assert!(!formatted.source().text().contains("0x 7"));
    let second = format_document(
        &complete::CompleteParser::new(),
        &formatted,
        binding(&profile),
        &catalog,
        SyntaxLimits::default(),
    )
    .unwrap();
    assert!(second.edits.is_empty());
}

#[trace("FSpec-TC-184", "FSpec-FR-134-AC-1")]
#[test]
fn lf_crlf_and_absent_final_newline_retain_format_correspondence() {
    let (catalog, profile) = catalog();
    let source = ugly(&profile);
    let ugly = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        source.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    let seed = format_document(
        &complete::CompleteParser::new(),
        &ugly,
        binding(&profile),
        &catalog,
        SyntaxLimits::default(),
    )
    .unwrap();
    let canonical = seed.edits[0].replacement.clone();
    let variants = [
        canonical.clone(),
        canonical.replace('\n', "\r\n"),
        canonical.trim_end_matches('\n').to_string(),
    ];
    for source in variants {
        let parsed = parse(
            &fsl_cst::ParserContext::new(),
            identity(),
            "editor.native",
            source.as_bytes(),
            SyntaxLimits::default(),
        )
        .unwrap();
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let response = format_document(
            &complete::CompleteParser::new(),
            &parsed,
            binding(&profile),
            &catalog,
            SyntaxLimits::default(),
        )
        .unwrap();
        let formatted = complete::apply_edits(
            &complete::CompleteParser::new(),
            &parsed,
            identity(),
            &response.edits,
            SyntaxLimits::default(),
        )
        .unwrap();
        for mapping in response.correspondence {
            assert_eq!(
                parsed.source().slice(mapping.original),
                formatted.source().slice(mapping.formatted)
            );
        }
    }
}

#[trace("FSpec-TC-223", "FSpec-FR-303-AC-2")]
#[test]
fn incremental_and_full_reparse_publish_identical_language_outputs() {
    let (catalog, profile) = catalog();
    let source = ugly(&profile);
    let parsed = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        source.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    let record = source.find("record Reading").unwrap();
    let incremental = complete::apply_edit(
        &complete::CompleteParser::new(),
        &parsed,
        identity(),
        SourceEdit {
            range: Span {
                start: record - 1,
                end: record - 1,
            },
            replacement: " ".into(),
        },
        SyntaxLimits::default(),
    )
    .unwrap();
    assert!(incremental.is_incremental_result());
    let full = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        incremental.source().text().as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    assert_eq!(
        analyze_document(&incremental, binding(&profile), false, &catalog).unwrap(),
        analyze_document(&full, binding(&profile), false, &catalog).unwrap()
    );
    let snapshot = analyze_document(&full, binding(&profile), false, &catalog).unwrap();
    assert!(!snapshot.navigation.is_empty());
    assert!(snapshot
        .completions
        .iter()
        .any(|item| item.spelling == "record"));
    assert!(snapshot
        .completions
        .iter()
        .any(|item| item.spelling == "Complete"));
    for word in ["machine", "step", "population", "occurs"] {
        assert!(
            snapshot
                .completions
                .iter()
                .any(|item| item.spelling == word),
            "{word} is offered as a contextual keyword"
        );
    }
}

#[trace("FSpec-TC-223", "FSpec-FR-303-AC-2")]
#[test]
fn non_lexical_whitespace_falls_back_and_matches_full_reparse() {
    let (catalog, profile) = catalog();
    let source = ugly(&profile);
    let parsed = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        source.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    let record = source.find("record Reading").unwrap();
    for (_case, replacement) in [("nbsp", "\u{00a0}"), ("bare-cr", "\r")] {
        let edited = complete::apply_edit(
            &complete::CompleteParser::new(),
            &parsed,
            identity(),
            SourceEdit {
                range: Span {
                    start: record - 1,
                    end: record - 1,
                },
                replacement: replacement.into(),
            },
            SyntaxLimits::default(),
        )
        .unwrap();
        assert!(!edited.is_incremental_result());
        let full = parse(
            &fsl_cst::ParserContext::new(),
            identity(),
            "editor.native",
            edited.source().text().as_bytes(),
            SyntaxLimits::default(),
        )
        .unwrap();
        assert_eq!(
            analyze_document(&edited, binding(&profile), false, &catalog).unwrap(),
            analyze_document(&full, binding(&profile), false, &catalog).unwrap()
        );
    }
}

#[trace("FSpec-TC-223", "FSpec-FR-303-AC-2")]
#[test]
fn lowered_parse_limits_force_full_incremental_validation() {
    let (_, profile) = catalog();
    let source = ugly(&profile);
    let parsed = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        source.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    let record = source.find("record Reading").unwrap();
    for (_case, limits) in [
        (
            "node-limit",
            SyntaxLimits {
                nodes: 1,
                ..SyntaxLimits::default()
            },
        ),
        (
            "token-limit",
            SyntaxLimits {
                tokens: 1,
                ..SyntaxLimits::default()
            },
        ),
    ] {
        let edit = SourceEdit {
            range: Span {
                start: record - 1,
                end: record - 1,
            },
            replacement: " ".into(),
        };
        let incremental = complete::apply_edit(
            &complete::CompleteParser::new(),
            &parsed,
            identity(),
            edit,
            limits,
        )
        .unwrap_err();
        let mut candidate = source.clone();
        candidate.insert(record - 1, ' ');
        let full = parse(
            &fsl_cst::ParserContext::new(),
            identity(),
            "editor.native",
            candidate.as_bytes(),
            limits,
        )
        .unwrap_err();
        assert_eq!(incremental.code, full.code);
        assert_eq!(incremental.region, full.region);
    }
}

#[trace("TC-424", "FR-001-AC-12")]
#[test]
fn stale_profile_and_cancelled_editor_requests_are_typed() {
    let (catalog, profile) = catalog();
    let source = ugly(&profile);
    let parsed = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        source.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    let mut stale = binding(&profile);
    stale.source.identity = "test:stale".into();
    let unbound = analyze_document(&parsed, stale, false, &catalog).unwrap_err();
    assert_eq!(
        (unbound.code, unbound.cause),
        (
            CompleteCode::InvalidSourceMap,
            CompleteCause::Host(HostCause::RequestRevision)
        )
    );
    assert_eq!(unbound.region, None);
    let mut wrong_profile = binding(&profile);
    wrong_profile.profile = "unknown".to_owned();
    let unknown = format_document(
        &complete::CompleteParser::new(),
        &parsed,
        wrong_profile,
        &catalog,
        SyntaxLimits::default(),
    )
    .unwrap_err();
    assert_eq!(
        (unknown.code, unknown.cause),
        (
            CompleteCode::UnknownProfile,
            CompleteCause::UnsupportedSelection
        )
    );
    let cancelled = analyze_document(&parsed, binding(&profile), true, &catalog).unwrap_err();
    assert_eq!(
        (cancelled.code, cancelled.cause),
        (CompleteCode::Cancelled, CompleteCause::CallerCancelled)
    );
}

#[test]
fn formatter_reparse_uses_the_callers_explicit_limits() {
    let (catalog, profile) = catalog();
    let source = ugly(&profile);
    let parsed = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        source.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let refusal = format_document(
        &complete::CompleteParser::new(),
        &parsed,
        binding(&profile),
        &catalog,
        SyntaxLimits {
            source_bytes: source.len(),
            ..SyntaxLimits::default()
        },
    )
    .unwrap_err();
    // FR-277's format.output_bytes exception reports the typed
    // resource-exhausted diagnostic while preserving the shared input-bytes
    // limit cause.
    assert_eq!(
        (refusal.code, refusal.cause),
        (
            CompleteCode::ResourceExhausted,
            CompleteCause::StageLimit(LimitKind::InputBytes)
        )
    );
}

#[test]
fn every_catalog_aware_editor_path_refuses_the_exact_failing_profile_selection() {
    let (catalog, profile) = catalog();
    let (revision, selected_identity, expected_code, expected_cause) = (
        "unknown-profile",
        "acme.unknown.complete/v1",
        CompleteCode::UnknownProfile,
        CompleteCause::UnsupportedSelection,
    );
    let source = ugly(&profile).replacen(
        " record Reading",
        &format!(" profile Secondary = \"{selected_identity}\"; record Reading"),
        1,
    );
    let parsed = parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        source.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let failing_span = parsed.selections().profiles[1].identity_span;
    let assert_failure = |failure: &CompleteDiagnostic| {
        assert_eq!(failure.code, expected_code, "{revision}");
        assert_eq!(failure.cause, expected_cause, "{revision}");
        assert_eq!(failure.source, *parsed.source().identity(), "{revision}");
        assert_eq!(
            failure.byte_span().unwrap().start,
            failing_span.start,
            "{revision}"
        );
        assert_eq!(
            failure.byte_span().unwrap().end,
            failing_span.end,
            "{revision}"
        );
    };

    assert_failure(
        analyze_document(&parsed, binding(&profile), false, &catalog)
            .unwrap_err()
            .as_ref(),
    );
    assert_failure(
        format_document(
            &complete::CompleteParser::new(),
            &parsed,
            binding(&profile),
            &catalog,
            SyntaxLimits::default(),
        )
        .unwrap_err()
        .as_ref(),
    );

    let record = source.find(" record Reading").unwrap() + 1;
    let edit = SourceEdit {
        range: Span {
            start: record,
            end: record,
        },
        replacement: " ".into(),
    };
    assert_failure(
        complete::apply_edit_with_catalog(
            &complete::CompleteParser::new(),
            &parsed,
            identity(),
            edit.clone(),
            &catalog,
            SyntaxLimits::default(),
        )
        .unwrap_err()
        .as_ref(),
    );
    assert_failure(
        complete::apply_edit_with_catalog(
            &complete::CompleteParser::new(),
            &parsed,
            identity(),
            edit,
            &catalog,
            SyntaxLimits::default(),
        )
        .unwrap_err()
        .as_ref(),
    );
}

#[test]
fn formatter_checks_trailing_comment_and_newline_capacity_before_append() {
    let (catalog, profile) = catalog();
    for (revision, source, expected_failure_span) in [
        ("trailing-newline", ugly(&profile), None),
        (
            "trailing-comment",
            format!("{} // trailing comment retained exactly", ugly(&profile)),
            Some(TokenClass::Comment),
        ),
    ] {
        let parsed = parse(
            &fsl_cst::ParserContext::new(),
            identity(),
            "editor.native",
            source.as_bytes(),
            SyntaxLimits::default(),
        )
        .unwrap();
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unrestricted = format_document(
            &complete::CompleteParser::new(),
            &parsed,
            binding(&profile),
            &catalog,
            SyntaxLimits::default(),
        )
        .unwrap();
        let formatted = &unrestricted.edits[0].replacement;
        let exact = SyntaxLimits {
            source_bytes: formatted.len(),
            ..SyntaxLimits::default()
        };
        let exact_response = format_document(
            &complete::CompleteParser::new(),
            &parsed,
            binding(&profile),
            &catalog,
            exact,
        )
        .unwrap();
        assert_eq!(
            exact_response.edits[0].replacement, *formatted,
            "{revision}"
        );

        let one_short = format_document(
            &complete::CompleteParser::new(),
            &parsed,
            binding(&profile),
            &catalog,
            SyntaxLimits {
                source_bytes: formatted.len() - 1,
                ..SyntaxLimits::default()
            },
        )
        .unwrap_err();
        assert_eq!(one_short.code, CompleteCode::ResourceExhausted);
        let expected = expected_failure_span.map_or(
            Span {
                start: source.len(),
                end: source.len(),
            },
            |class| {
                parsed
                    .cst()
                    .tokens()
                    .iter()
                    .find(|token| token.class() == class)
                    .unwrap()
                    .span()
            },
        );
        assert_eq!(
            one_short.byte_span().unwrap().start,
            expected.start,
            "{revision}"
        );
        assert_eq!(
            one_short.byte_span().unwrap().end,
            expected.end,
            "{revision}"
        );
    }
}
