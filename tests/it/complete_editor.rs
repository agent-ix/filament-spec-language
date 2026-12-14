// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public authoring requests over the same lossless parser and real compiler.
use std::sync::Arc;

use filament_exact::{Cancel, CancelCause};
use filament_spec_language::complete::{
    self, AuthoringDocument, DocumentAnswer, DocumentBinding, DocumentRequest, DocumentResult,
    DocumentSnapshot, FormatResponse, SourceEdit,
};
use fsl_cst::{SyntaxLimits, TokenClass};
use fsl_foundation::{selection::ProfileCatalog, Setting, SourceIdentity, Span};
use fsl_replay::spine::DependencyInput;
use fsl_replay::{CompileRequest, CompileUnit, ReplayLimits, StageLimits};
use fsl_semantics::{
    model::intake::ModelPackageInput,
    value::{DefinitionRole, HeaderLayer},
};
use ix_trace_rs::trace;

const PROFILE: &str = "filament.value.complete/v1";

fn identity() -> SourceIdentity {
    SourceIdentity::new("test", "test:editor")
}
fn source(body: &str) -> String {
    format!("language \"ix:native\" edition \"1-draft\"; profile p=\"{PROFILE}\"; {body}")
}
fn open(text: &str) -> AuthoringDocument {
    let source = fsl_cst::diagnostic::read_source(
        identity(),
        "editor.native",
        text.as_bytes(),
        SyntaxLimits::default().source_bytes,
    )
    .unwrap();
    AuthoringDocument::open(
        Arc::new(complete::CompleteParser::new()),
        source,
        SyntaxLimits::default(),
    )
}
fn request(
    document: &AuthoringDocument,
    profile: &str,
    catalog: &ProfileCatalog,
    limits: StageLimits,
    cancel: &Cancel,
) -> DocumentRequest {
    document.request(
        profile,
        catalog,
        CompileRequest::new(
            CompileUnit {
                source: identity(),
                package_name: "editor".into(),
                path: "editor.native",
                bytes: document.text().as_bytes(),
            },
            &ModelPackageInput::new(),
            &DependencyInput::default(),
            limits,
            ReplayLimits::default(),
        ),
        cancel,
    )
}
fn current<T: std::fmt::Debug>(
    document: &AuthoringDocument,
    answer: DocumentAnswer<T>,
) -> (DocumentBinding, T) {
    match document.receive(answer) {
        DocumentResult::Current {
            requested,
            outcome: Ok(value),
        } => (requested, value),
        other => panic!("expected a current successful result: {other:?}"),
    }
}
fn syntax_tokens(text: &str) -> Vec<Vec<u8>> {
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        identity(),
        "editor.native",
        text.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap();
    parsed
        .cst()
        .tokens()
        .iter()
        .filter(|token| token.class() != TokenClass::Whitespace)
        .map(|token| token.spelling().to_owned())
        .collect()
}

#[test]
#[trace("FR-110-AC-13", "TC-490")]
fn the_header_profile_catalog_admits_the_temporal_layer() {
    let catalog = complete::header_profile_catalog();
    for layer in HeaderLayer::ALL {
        assert!(catalog.contains(layer.identity()));
    }
    assert!(!catalog.contains("test:unknown-profile"));
    assert!(!catalog.contains(DefinitionRole::IeeeProfile.identity()));
}

#[test]
#[trace("NFR-141-AC-10")]
fn one_complete_parser_handles_repeated_profile_checked_inputs() {
    let parser = complete::CompleteParser::new();
    let catalog = complete::header_profile_catalog();
    let text = source("function f using p(): Integer pure { 1 }");
    for label in ["test:one", "test:two"] {
        let parsed = parser
            .parse_with_catalog(
                SourceIdentity::new("test", label),
                "editor.native",
                text.as_bytes(),
                &catalog,
                SyntaxLimits::default(),
            )
            .unwrap();
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    }
}

#[test]
#[trace("FSpec-FR-303-AC-1", "FR-003-AC-9")]
fn formatting_is_idempotent_and_preserves_semantic_tokens() {
    let original = source("// retained\nfunction f using p():Integer pure{1}");
    let mut document = open(&original);
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let first = request(
        &document,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &cancel,
    );
    let (_, formatted): (_, FormatResponse) = current(&document, complete::format_document(&first));
    assert!(matches!(
        document.apply_format(formatted),
        DocumentResult::Current { outcome: Ok(_), .. }
    ));
    let once = document.text().to_owned();
    assert_eq!(syntax_tokens(&original), syntax_tokens(&once));
    assert!(once.contains("// retained"));
    let second = request(
        &document,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &cancel,
    );
    let (_, formatted) = current(&document, complete::format_document(&second));
    assert!(matches!(
        document.apply_format(formatted),
        DocumentResult::Current { outcome: Ok(_), .. }
    ));
    assert_eq!(document.text(), once);
}

#[test]
#[trace("FSpec-FR-303-AC-2")]
fn incremental_and_full_reparse_publish_identical_language_outputs() {
    let text = source("function f using p(): Integer pure { 1 }");
    let mut incremental = open(&text);
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let initial = request(
        &incremental,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &cancel,
    );
    let position = text.rfind('1').unwrap();
    assert!(matches!(
        incremental.edit(
            &initial,
            &[SourceEdit {
                range: Span {
                    start: position,
                    end: position + 1
                },
                replacement: "2".into()
            }],
            &catalog,
            SyntaxLimits::default()
        ),
        DocumentResult::Current { outcome: Ok(_), .. }
    ));
    let full = open(incremental.text());
    let changed = request(
        &incremental,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &cancel,
    );
    let rebuilt = request(&full, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (_, a): (_, DocumentSnapshot) = current(&incremental, complete::analyze_document(&changed));
    let (_, b) = current(&full, complete::analyze_document(&rebuilt));
    assert_eq!(a.diagnostics, b.diagnostics);
    assert_eq!(a.symbols, b.symbols);
    assert_eq!(a.navigation, b.navigation);
    assert_eq!(a.completions, b.completions);
}

#[test]
#[trace("FSpec-FR-302-AC-2", "FSpec-FR-303-AC-2")]
fn an_incomplete_document_keeps_real_recoveries_without_a_checked_artifact() {
    let text = source("function f using p(): Integer pure {");
    let document = open(&text);
    let catalog = complete::header_profile_catalog();
    let incomplete = request(
        &document,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &Cancel::new(),
    );
    let (_, snapshot) = current(&document, complete::analyze_document(&incomplete));
    assert!(!snapshot.diagnostics.is_empty());
    assert!(snapshot
        .diagnostics
        .iter()
        .all(|diagnostic| diagnostic.source == identity()));
    assert!(matches!(
        document.receive(complete::format_document(&incomplete)),
        DocumentResult::Current {
            outcome: Err(_),
            ..
        }
    ));
    let valid = source("function f using p(): Integer pure { 1 }");
    let mut edited = open(&valid);
    let origin = request(
        &edited,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &Cancel::new(),
    );
    let start = valid.find(" 1 }").unwrap();
    assert!(matches!(
        edited.edit(
            &origin,
            &[SourceEdit {
                range: Span {
                    start,
                    end: valid.len()
                },
                replacement: String::new()
            }],
            &catalog,
            SyntaxLimits::default()
        ),
        DocumentResult::Current { outcome: Ok(_), .. }
    ));
    assert_eq!(edited.text(), text);
    let edited_request = request(
        &edited,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &Cancel::new(),
    );
    let (_, incremental) = current(&edited, complete::analyze_document(&edited_request));
    assert_eq!(
        incremental.diagnostics, snapshot.diagnostics,
        "recovery diagnostics retain exact ordered loci after editing"
    );
    assert_eq!(incremental.symbols, snapshot.symbols);
}

#[test]
#[trace("FR-003-AC-4", "FR-003-AC-5")]
fn the_authoring_formatter_consumes_its_explicit_output_ceiling() {
    let document = open(&source("function f using p():Integer pure{1}"));
    let catalog = complete::header_profile_catalog();
    let limited = StageLimits::from_iter([(Setting::FormatOutputBytes, 0)]);
    let request = request(&document, PROFILE, &catalog, limited, &Cancel::new());
    assert!(matches!(
        document.receive(complete::format_document(&request)),
        DocumentResult::Current {
            outcome: Err(complete::DocumentFailure::Cst(_)),
            ..
        }
    ));
}

#[test]
#[trace("FSpec-FR-134-AC-1", "FSpec-FR-303-AC-1", "FR-003-AC-9")]
fn lf_crlf_and_absent_final_newline_retain_format_correspondence() {
    let original = source("// retain\nfunction f using p():Integer pure{1}");
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let mut outputs = Vec::new();
    for text in [
        original.clone(),
        original.replace('\n', "\r\n"),
        format!("{original}\n"),
    ] {
        let mut owner = open(&text);
        let request = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
        let (_, format) = current(&owner, complete::format_document(&request));
        assert!(matches!(
            owner.apply_format(format),
            DocumentResult::Current { outcome: Ok(_), .. }
        ));
        assert_eq!(syntax_tokens(&text), syntax_tokens(owner.text()));
        outputs.push(owner.text().to_owned());
    }
    assert!(outputs.windows(2).all(|pair| pair[0] == pair[1]));
}

#[test]
#[trace("FSpec-FR-303-AC-2")]
fn non_lexical_whitespace_falls_back_and_matches_full_reparse() {
    let text = source("function f using p(): Integer pure { 1 }");
    let mut owner = open(&text);
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let first = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let position = text.find("function").unwrap();
    let changed = owner.edit(
        &first,
        &[SourceEdit {
            range: Span {
                start: position,
                end: position,
            },
            replacement: "// note\n".into(),
        }],
        &catalog,
        SyntaxLimits::default(),
    );
    assert!(matches!(
        changed,
        DocumentResult::Current { outcome: Ok(_), .. }
    ));
    let full = open(owner.text());
    let a = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let b = request(&full, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (_, a) = current(&owner, complete::analyze_document(&a));
    let (_, b) = current(&full, complete::analyze_document(&b));
    assert_eq!(a.diagnostics, b.diagnostics);
    assert_eq!(a.symbols, b.symbols);
    assert_eq!(a.navigation, b.navigation);
    assert_eq!(a.completions, b.completions);
}

#[test]
#[trace("FSpec-FR-303-AC-2", "FSpec-FR-303-AC-3")]
fn lowered_parse_limits_force_full_incremental_validation() {
    let text = source("function f using p(): Integer pure { 1 }");
    let mut owner = open(&text);
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let first = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (binding, _) = current(&owner, complete::analyze_document(&first));
    let limits = SyntaxLimits {
        source_bytes: text.len() - 1,
        ..SyntaxLimits::default()
    };
    let edit = owner.edit(
        &first,
        &[SourceEdit {
            range: Span { start: 0, end: 0 },
            replacement: " ".into(),
        }],
        &catalog,
        limits,
    );
    assert!(matches!(
        edit,
        DocumentResult::Current {
            outcome: Err(complete::DocumentFailure::Cst(_)),
            ..
        }
    ));
    assert_eq!(owner.text(), text, "denied edits leave the snapshot intact");
    let (unchanged, _) = current(&owner, complete::analyze_document(&first));
    assert_eq!(unchanged.revision, binding.revision);
}

#[test]
#[trace("FSpec-FR-303-AC-1", "FR-003-AC-9")]
fn formatter_reparse_uses_the_callers_explicit_limits() {
    let text = source("function f using p():Integer pure{1}");
    let owner = open(&text);
    let catalog = complete::header_profile_catalog();
    let limits =
        StageLimits::from_iter([(Setting::S1InputBytes, u64::try_from(text.len()).unwrap())]);
    let request = request(&owner, PROFILE, &catalog, limits, &Cancel::new());
    match owner.receive(complete::format_document(&request)) {
        DocumentResult::Current {
            outcome: Err(complete::DocumentFailure::FormatCandidate { source, refusal }),
            ..
        } => {
            assert!(source.text().len() > text.len());
            assert!(matches!(*refusal, complete::DocumentFailure::Cst(_)));
        }
        other => panic!("candidate reparse must keep caller source limits: {other:?}"),
    }
}

#[test]
#[trace("FR-110-AC-13", "FSpec-FR-303-AC-2")]
fn every_catalog_aware_editor_path_refuses_the_exact_failing_profile_selection() {
    let text = source(
        "profile other = \"filament.model.complete/v1\"; function f using p():Integer pure{1}",
    );
    let owner = open(&text);
    let catalog = ProfileCatalog::new([PROFILE.to_owned()]).unwrap();
    let request = request(
        &owner,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &Cancel::new(),
    );
    for failure in [
        failure(owner.receive(complete::analyze_document(&request))),
        failure(owner.receive(complete::format_document(&request))),
    ] {
        let complete::DocumentFailure::Cst(diagnostic) = failure else {
            panic!("profile catalog retains the source producer")
        };
        let literal = "\"filament.model.complete/v1\"";
        let at = text.find(literal).unwrap();
        assert_eq!(
            diagnostic.byte_span(),
            Some(Span {
                start: at,
                end: at + literal.len()
            })
        );
        assert_eq!(diagnostic.code, fsl_cst::CompleteCode::UnknownProfile);
    }
}

fn failure<T: std::fmt::Debug>(result: DocumentResult<T>) -> complete::DocumentFailure {
    match result {
        DocumentResult::Current {
            outcome: Err(failure),
            ..
        } => failure,
        other => panic!("expected current refusal: {other:?}"),
    }
}

#[test]
#[trace("FR-003-AC-4", "FR-003-AC-5", "FSpec-FR-303-AC-1")]
fn formatter_checks_trailing_comment_and_newline_capacity_before_append() {
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    for comment in [false, true] {
        let original = source(if comment {
            "function f using p():Integer pure{1}// λ"
        } else {
            "function f using p():Integer pure{1}"
        });
        let mut full = open(&original);
        let first = request(&full, PROFILE, &catalog, StageLimits::default(), &cancel);
        let (_, format) = current(&full, complete::format_document(&first));
        assert!(matches!(
            full.apply_format(format),
            DocumentResult::Current { outcome: Ok(_), .. }
        ));
        let bound = u64::try_from(full.text().len()).unwrap();
        assert!(full.text().ends_with('\n'));
        let expected = full.text().to_owned();
        for limit in [bound, bound - 1] {
            let mut owner = open(&original);
            let limited = request(
                &owner,
                PROFILE,
                &catalog,
                StageLimits::from_iter([(Setting::FormatOutputBytes, limit)]),
                &cancel,
            );
            match owner.receive(complete::format_document(&limited)) {
            DocumentResult::Current { outcome: Ok(response), .. } if limit == bound => {
                assert!(matches!(owner.apply_format(response), DocumentResult::Current { outcome: Ok(_), .. }));
                assert_eq!(owner.text(), expected, "the exact bound applies unrestricted bytes");
            }
            DocumentResult::Current { outcome: Err(complete::DocumentFailure::Cst(error)), .. } if limit == bound - 1 => {
                assert_eq!(error.code, fsl_cst::CompleteCode::ResourceExhausted);
                assert_eq!(error.cause, fsl_cst::CompleteCause::StageLimit(fsl_foundation::diagnostic::LimitKind::InputBytes));
                assert_eq!(error.limit(), Some(fsl_foundation::SyntaxLimit::SourceBytes { bound: usize::try_from(limit).unwrap() }));
                let expected_span = if comment { let start = original.find("// λ").unwrap(); Span { start, end: original.len() } } else { Span { start: original.len(), end: original.len() } };
                assert_eq!(error.byte_span(), Some(expected_span));
                assert_eq!(error.source, identity());
                assert_eq!(owner.text(), original);
            }
            other => panic!("exact/one-short formatter boundary, trailing comment {comment}, limit {limit}: {other:?}"),
        }
        }
    }
}

#[test]
#[trace("FSpec-FR-303-AC-2")]
fn incomplete_request_obeys_exact_and_one_short_source_byte_limits() {
    let text = source("function f using p(): Integer pure {");
    let owner = open(&text);
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let exact = request(
        &owner,
        PROFILE,
        &catalog,
        StageLimits::from_iter([(Setting::S1InputBytes, u64::try_from(text.len()).unwrap())]),
        &cancel,
    );
    let (_, snapshot) = current(&owner, complete::analyze_document(&exact));
    assert!(
        !snapshot.diagnostics.is_empty(),
        "the exact bound still admits recovering syntax"
    );
    let short = request(
        &owner,
        PROFILE,
        &catalog,
        StageLimits::from_iter([(
            Setting::S1InputBytes,
            u64::try_from(text.len() - 1).unwrap(),
        )]),
        &cancel,
    );
    match owner.receive(complete::analyze_document(&short)) {
        DocumentResult::Current {
            requested,
            outcome: Err(complete::DocumentFailure::Cst(error)),
        } => {
            assert_eq!(requested.source, identity());
            assert_eq!(requested.profile, PROFILE);
            assert_eq!(error.code, fsl_cst::CompleteCode::StageLimitExceeded);
            assert_eq!(
                error.cause,
                fsl_cst::CompleteCause::StageLimit(
                    fsl_foundation::diagnostic::LimitKind::InputBytes
                )
            );
            assert_eq!(
                error.limit(),
                Some(fsl_foundation::SyntaxLimit::SourceBytes {
                    bound: text.len() - 1
                })
            );
            assert!(error.region.is_none());
            assert_eq!(error.source, identity());
        }
        other => panic!("one-short recovering input must refuse before parsing: {other:?}"),
    }
    assert_eq!(owner.text(), text);
}

#[test]
#[trace("FSpec-FR-303-AC-2", "FSpec-FR-303-AC-3")]
fn cancellation_during_recovering_parse_keeps_the_owner_cause_and_late_answer_stale() {
    use std::sync::{
        atomic::{AtomicUsize, Ordering},
        OnceLock,
    };
    let text = source("function f using p(): Integer pure {");
    let mut owner = open(&text);
    let catalog = complete::header_profile_catalog();
    let polls = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&polls);
    let baseline = Cancel::observing(move || {
        count.fetch_add(1, Ordering::SeqCst);
    });
    let baseline_request = request(&owner, PROFILE, &catalog, StageLimits::default(), &baseline);
    let (_, snapshot) = current(&owner, complete::analyze_document(&baseline_request));
    assert!(!snapshot.diagnostics.is_empty());
    let last_parse_charge = polls.load(Ordering::SeqCst);
    assert!(
        last_parse_charge > 2,
        "there are parser charges after the public entry poll"
    );
    let slot = Arc::new(OnceLock::<Cancel>::new());
    let held = Arc::downgrade(&slot);
    let polls = Arc::new(AtomicUsize::new(0));
    let count = Arc::clone(&polls);
    let cancel = Cancel::observing(move || {
        if count.fetch_add(1, Ordering::SeqCst) + 1 == last_parse_charge {
            held.upgrade()
                .unwrap()
                .get()
                .unwrap()
                .cancel(CancelCause::Deadline);
        }
    });
    slot.set(cancel.clone()).unwrap();
    let pending = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    assert_eq!(polls.load(Ordering::SeqCst), 0);
    let binding = match owner.receive(complete::analyze_document(&pending)) {
        DocumentResult::Current {
            requested,
            outcome: Err(complete::DocumentFailure::Compiler(failure)),
        } => {
            assert!(matches!(
                *failure,
                fsl_foundation::diagnostic::StageFailure::Cancelled(CancelCause::Deadline)
            ));
            requested
        }
        other => panic!("the original cancellation during recovery must win: {other:?}"),
    };
    assert_eq!(polls.load(Ordering::SeqCst), last_parse_charge);
    let late = complete::analyze_document(&pending);
    let changed = match owner.edit(
        &pending,
        &[SourceEdit {
            range: Span {
                start: text.len(),
                end: text.len(),
            },
            replacement: "1 }".into(),
        }],
        &catalog,
        SyntaxLimits::default(),
    ) {
        DocumentResult::Current {
            outcome: Ok(binding),
            ..
        } => binding,
        other => panic!("raw edits remain separate from cancelled analysis: {other:?}"),
    };
    match owner.receive(late) {
        DocumentResult::Stale { requested, current } => {
            assert_eq!(requested, binding);
            assert_eq!(current, changed.revision);
        }
        other => panic!("the late cancelled answer must be stale: {other:?}"),
    }
}
