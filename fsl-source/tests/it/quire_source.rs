// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-011 §2.1 I3 / FR-030-AC-2 to AC-5: pure extraction against the original document —
//! preflight, fence location and exact byte-boundary verification. This adapter never
//! reaches the native compiler. FR-030-AC-1 ("reaches spine compilation") and the
//! extracted-body run cases are tested by `fsl-replay` in
//! `src/spine/clause/tests.rs`.

use fsl_foundation::{Code, Source, SourceIdentity, Span};
use fsl_source::{
    extract, extract_filament_fences, Cause, PreflightFailure, SemanticContext, SourceReadLimits,
    SourceSelection, CONTRACT_VERSION, MAX_LINES, MAX_SOURCE_BYTES,
};
use ix_trace_rs::trace;
use quire_rs::semantic::{extract_clauses, read_semantic_block, BundleIndex};
use serde_json::json;

/// The authored requirement's owning package, which the Quire context names too.
const PACKAGE: &str = "example/runtime-rules";

fn identity() -> SourceIdentity {
    SourceIdentity {
        authority: "test".into(),
        identity: "ix://example/runtime-rules/spec".into(),
    }
}

fn source(text: &str) -> Source {
    Source::read(identity(), "rules.md", text.as_bytes(), text.len()).unwrap()
}

#[test]
#[trace("TC-901", "FR-355-AC-5")]
fn non_filament_only_artifact_has_an_empty_filament_fence_list() {
    let original = source("# Spec\n\n## Notes\n\n```text\nplain text\n```\n");
    let fences =
        extract_filament_fences(&original, &context(), PACKAGE, SourceReadLimits::default())
            .expect("a text-only fence is a valid empty Quire extraction");
    assert!(fences.is_empty());
}

#[test]
#[trace("TC-901", "FR-355-AC-7")]
fn unavailable_quire_extraction_is_not_a_successful_empty_list() {
    let original = source(
        "# Spec\n\n## Invariants\n\n### duplicate\n\n```filament\nx\n```\n\n### duplicate\n\n```filament\ny\n```\n",
    );
    let error =
        extract_filament_fences(&original, &context(), PACKAGE, SourceReadLimits::default())
            .expect_err("an unavailable Quire extraction must fail as whole-input intake");
    assert_eq!(error.code(), Code::InvalidModelBinding);
    assert!(error.extraction().is_some());
}

#[test]
#[trace("FR-030-AC-6", "FR-355-AC-10")]
#[trace("FSpec-FR-154-AC-55")]
fn filament_fences_preserve_authored_identity_and_obsolete_tags_refuse() {
    let prefix = "# Ω original\n\n## Invariants\n\n";
    let valid = "### authored\n\n```filament\n  true\n```\n";
    let original = source(&format!("{prefix}{valid}"));
    let fences =
        extract_filament_fences(&original, &context(), PACKAGE, SourceReadLimits::default())
            .expect("exact Filament clause selected");
    assert_eq!(fences.len(), 1);
    let fence = &fences[0];
    assert_eq!(fence.clause, "authored");
    assert_eq!(fence.map.body().text(), "  true");
    assert_eq!(
        fence.map.body().identity().identity,
        "ix://example/runtime-rules/spec#authored"
    );
    assert_eq!(fence.first_line, 8);
    for language in [
        "quire",
        "fsl",
        "Filament",
        "QUIRE",
        "",
        "unknown",
        "acme:",
        ":tla",
        "acme:tla:extra",
    ] {
        let obsolete = format!("### obsolete\n\n```{language}\nfalse\n```\n");
        for text in [
            format!("{prefix}{obsolete}"),
            format!("{prefix}{valid}\n{obsolete}"),
        ] {
            let original = source(&text);
            let error = extract_filament_fences(
                &original,
                &context(),
                PACKAGE,
                SourceReadLimits::default(),
            )
            .expect_err("invalid-only and mixed tags must not produce an empty/partial success");
            assert_eq!(error.code(), Code::InvalidModelBinding, "{language:?}");
            let extraction = error.extraction().expect("real Quire refusal retained");
            if language == "quire" {
                assert!(extraction
                    .diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.code == "semantic.clause-language-invalid"));
            }
            assert!(matches!(
                extraction.availability.state,
                fsl_source::AvailabilityState::Unavailable
            ));
            assert!(
                extraction
                    .diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.code.starts_with("semantic.clause-language-")),
                "{language:?}: {:?}",
                extraction.diagnostics
            );
            assert_eq!(
                error.selection().body.identity,
                "ix://example/runtime-rules/spec#filament"
            );
        }
    }
    for language in ["ocl", "sysml", "fretish", "acme:tla", "ix:native"] {
        let original = source(&format!(
            "{prefix}### carried\n\n```{language}\nnot an expression (((\n```\n"
        ));
        assert!(extract_filament_fences(
            &original,
            &context(),
            PACKAGE,
            SourceReadLimits::default()
        )
        .expect("admitted foreign clauses remain opaque")
        .is_empty());
    }
    for language in ["text", "quire", "fsl", "Filament", "QUIRE", "", "unknown"] {
        let original = source(&format!(
            "# Original\n\n## Notes\n\n```{language}\nnonsemantic bytes\n```\n"
        ));
        assert!(extract_filament_fences(
            &original,
            &context(),
            PACKAGE,
            SourceReadLimits::default()
        )
        .expect("Notes is outside semantic clause scope")
        .is_empty());
    }
}

fn context() -> SemanticContext {
    // Use Quire's real module validator, not an invented semantic context decoder.
    let module = read_semantic_block(
        &json!({
            "contract_version": CONTRACT_VERSION,
            "package": PACKAGE,
            "exports": ["entity"],
            "targets": ["markdown", "java", "csharp", "c99"],
        }),
        &["entity".to_owned()],
    )
    .unwrap();
    SemanticContext::new(module, "rules.md", BundleIndex::default())
        .with_source_identity(identity().identity)
}

fn selection() -> SourceSelection {
    SourceSelection {
        clause_id: "population_rule".into(),
        package: PACKAGE.into(),
        body: SourceIdentity {
            authority: "test".into(),
            identity: "test:quire-body".into(),
        },
    }
}

fn document(expression: &str, crlf: bool) -> Source {
    // Authored input fixture. Only the production Quire extractor selects its body.
    let text = format!(
        "# Ω authored document\n\n## Invariants\n\n### population_rule\n  ```ix:native\n  language \"ix:native\" edition \"0-draft\";\n  profile \"state-finite/0-draft\";\n  model M = \"example/rule-tests\";\n  invariant Rule on M::Node at current {{ {expression} }}\n  ```\n\n### unselected\n```ix:native\nopaque body remains unparsed by Quire\n```\n\n## Notes\nλ unselected prose.\n",
    );
    source(&if crlf {
        text.replace('\n', "\r\n")
    } else {
        text
    })
}

#[test]
#[trace("TC-108", "FR-030-AC-3", "FR-030-AC-4", "FR-030-AC-2", "FR-031-AC-2")]

fn stale_foreign_unavailable_and_inconsistent_source_selections_refuse() {
    let original = document("true", false);
    let ctx = context();

    for text in [
        original
            .text()
            .replace("### population_rule", "### missing_rule"),
        format!("{}\n## Invariants\n", original.text()),
        original
            .text()
            .replace("### unselected", "### population_rule"),
        "# No invariants\n".to_owned(),
    ] {
        let input = source(&text);
        let expected = extract_clauses(input.text(), &ctx);
        let error = extract(input, &ctx, selection(), SourceReadLimits::default()).unwrap_err();
        assert_eq!(error.code(), Code::InvalidModelBinding);
        assert_eq!(error.extraction(), Some(&expected));
    }
    let mut reused = selection();
    reused.body = original.identity().clone();
    let error = extract(original.clone(), &ctx, reused, SourceReadLimits::default()).unwrap_err();
    assert_eq!(error.code(), Code::InvalidSourceMap);
    assert!(error.extraction().is_some());
}

#[test]
#[trace("TC-108", "FR-030-AC-4", "FR-030-AC-5", "FR-030-AC-2")]
fn source_coordinates_and_limits_keep_exact_boundaries_and_fresh_retries() {
    let ctx = context();
    for crlf in [false, true] {
        let original = document("true", crlf);
        // Quire's byte column and native scalar columns differ for this valid
        // closing fence. Its trailing Unicode whitespace must remain accepted.
        let (closing, spaced) = if crlf {
            ("  ```\r\n", "  ```\u{a0}\r\n")
        } else {
            ("  ```\n", "  ```\u{a0}\n")
        };
        let original = source(&original.text().replacen(closing, spaced, 1));
        let upstream = extract_clauses(original.text(), &ctx);
        let exact = SourceReadLimits {
            source_bytes: original.text().len(),
            lines: original.position(original.text().len()).unwrap().line,
        };
        let extracted = extract(original.clone(), &ctx, selection(), exact).unwrap();
        assert_eq!(extracted.extraction(), &upstream);
        let map = extracted.map();
        let body_end = map.body().text().len();
        let eof = map
            .map_span(
                map.body(),
                Span {
                    start: body_end,
                    end: body_end,
                },
            )
            .unwrap();
        assert_eq!(eof.len(), 1);
        assert_eq!(eof[0].start, eof[0].end);
        assert_eq!(
            original
                .slice(Span {
                    start: eof[0].end.byte,
                    end: map.region().end
                })
                .unwrap(),
            if crlf { "\r\n" } else { "\n" }
        );
        assert!(map
            .map_span(
                map.body(),
                Span {
                    start: 0,
                    end: usize::MAX
                }
            )
            .is_err());
        let mut byte_stop = exact;
        byte_stop.source_bytes -= 1;
        let mut line_stop = exact;
        line_stop.lines -= 1;
        for (limits, expected) in [
            (
                byte_stop,
                PreflightFailure::SourceBytes {
                    actual: original.text().len(),
                    maximum: byte_stop.source_bytes,
                },
            ),
            (
                line_stop,
                PreflightFailure::SourceLines {
                    actual: Some(exact.lines),
                    maximum: line_stop.lines,
                },
            ),
        ] {
            let error = extract(original.clone(), &ctx, selection(), limits).unwrap_err();
            assert_eq!(error.code(), Code::ResourceExhausted);
            assert!(error.extraction().is_none());
            let Cause::Preflight(actual) = &error.cause else {
                panic!("expected typed input ceiling");
            };
            assert_eq!(**actual, expected);
        }
        assert!(extract(original, &ctx, selection(), exact).is_ok());
    }
    let many_lines = source(&format!(
        "{}{}",
        "\n".repeat(4096),
        document("true", false).text()
    ));
    // The default line ceiling refuses it, naming that ceiling; a caller
    // who raises the ceiling gets it enforced as given, not clamped back.
    let error = extract(
        many_lines.clone(),
        &ctx,
        selection(),
        SourceReadLimits::default(),
    )
    .unwrap_err();
    assert_eq!(error.code(), Code::ResourceExhausted);
    assert!(error.extraction().is_none());
    let Cause::Preflight(actual) = &error.cause else {
        panic!("expected the default line ceiling");
    };
    assert!(matches!(
        **actual,
        PreflightFailure::SourceLines {
            maximum: MAX_LINES,
            ..
        }
    ));
    let raised = SourceReadLimits {
        lines: many_lines.position(many_lines.text().len()).unwrap().line,
        ..SourceReadLimits::default()
    };
    assert!(
        extract(many_lines, &ctx, selection(), raised).is_ok(),
        "a caller-raised line ceiling must be used as given"
    );

    // The same for bytes: past the 1 MiB default, refused by default and
    // admitted under a caller-raised byte ceiling.
    let large = source(&format!(
        "{}\n{}",
        "a".repeat(MAX_SOURCE_BYTES),
        document("true", false).text()
    ));
    let error = extract(
        large.clone(),
        &ctx,
        selection(),
        SourceReadLimits::default(),
    )
    .unwrap_err();
    let Cause::Preflight(actual) = &error.cause else {
        panic!("expected the default byte ceiling");
    };
    assert!(matches!(
        **actual,
        PreflightFailure::SourceBytes {
            maximum: MAX_SOURCE_BYTES,
            ..
        }
    ));
    let raised = SourceReadLimits {
        source_bytes: large.text().len(),
        ..SourceReadLimits::default()
    };
    assert!(
        extract(large, &ctx, selection(), raised).is_ok(),
        "a caller-raised byte ceiling must be used as given"
    );
}

#[test]
#[trace("TC-108", "FR-030-AC-3")]
fn each_foreign_context_refuses_with_its_own_typed_preflight_cause() {
    #[derive(Debug)]
    enum Foreign {
        Identity,
        Path,
        Package,
        Contract,
    }
    let original = document("true", false);
    for change in [
        Foreign::Identity,
        Foreign::Path,
        Foreign::Package,
        Foreign::Contract,
    ] {
        let mut foreign = context();
        let expected = match change {
            Foreign::Identity => {
                foreign.source_identity = None;
                PreflightFailure::SourceIdentity {
                    actual: None,
                    expected: identity().identity,
                }
            }
            Foreign::Path => {
                foreign.path = "foreign.md".into();
                PreflightFailure::SourcePath {
                    actual: "foreign.md".into(),
                    expected: "rules.md".into(),
                }
            }
            Foreign::Package => {
                foreign.bundle.package = "example/foreign".into();
                PreflightFailure::Package {
                    actual: "example/foreign".into(),
                    expected: PACKAGE.into(),
                }
            }
            Foreign::Contract => {
                foreign.module.contract_version = "future".into();
                PreflightFailure::ContractVersion {
                    actual: "future".into(),
                    expected: CONTRACT_VERSION,
                }
            }
        };
        let error = extract(
            original.clone(),
            &foreign,
            selection(),
            SourceReadLimits::default(),
        )
        .unwrap_err();
        let Cause::Preflight(actual) = &error.cause else {
            panic!("{change:?}: expected preflight refusal, got {error:?}");
        };
        assert_eq!(**actual, expected, "{change:?}");
        assert_eq!(error.code(), expected.code());
        assert!(error.extraction().is_none());
        assert_eq!(error.original().identity(), original.identity());
        assert_eq!(error.original().path(), original.path());
        assert_eq!(error.original().text(), original.text());
    }
}
