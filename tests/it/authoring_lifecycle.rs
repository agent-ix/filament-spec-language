// SPDX-License-Identifier: AGPL-3.0-or-later
//! One external-consumer-shaped lifecycle exercises the registered boundary.
use filament_exact::{Cancel, CancelCause};
use filament_spec_language::complete::{
    self, AuthoringDocument, DocumentAnswer, DocumentBinding, DocumentFailure, DocumentRequest,
    DocumentResult, DocumentRevision, DocumentSnapshot, FormatResponse, SourceEdit,
};
use fsl_cst::SyntaxLimits;
use fsl_foundation::{
    diagnostic::StageFailure, selection::ProfileCatalog, Setting, SourceIdentity, Span,
};
use fsl_replay::spine::{CompileRefusal, DependencyInput};
use fsl_replay::{CompileRequest, CompileUnit, ReplayLimits, StageLimits};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::trace;
use std::sync::Arc;

const PROFILE: &str = "filament.value.complete/v1";
const SECOND: &str = "filament.model.complete/v1";
fn identity() -> SourceIdentity {
    SourceIdentity::new("host", "host:document")
}
fn text(body: &str) -> String {
    format!("language \"ix:native\" edition \"1-draft\";profile p=\"{PROFILE}\";profile m=\"{SECOND}\";{body}")
}
fn open(text: &str) -> AuthoringDocument {
    let source = fsl_cst::diagnostic::read_source(
        identity(),
        "host.native",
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
    owner: &AuthoringDocument,
    profile: &str,
    catalog: &ProfileCatalog,
    limits: StageLimits,
    cancel: &Cancel,
) -> DocumentRequest {
    owner.request(
        profile,
        catalog,
        CompileRequest::new(
            CompileUnit {
                source: identity(),
                package_name: "host/document".into(),
                path: "host.native",
                bytes: owner.text().as_bytes(),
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
    owner: &AuthoringDocument,
    answer: DocumentAnswer<T>,
) -> (DocumentBinding, T) {
    match owner.receive(answer) {
        DocumentResult::Current {
            requested,
            outcome: Ok(value),
        } => (requested, value),
        other => panic!("expected current success: {other:?}"),
    }
}
fn edit(
    owner: &mut AuthoringDocument,
    origin: &DocumentRequest,
    old: &str,
    new: &str,
    catalog: &ProfileCatalog,
) -> DocumentBinding {
    let start = owner.text().rfind(old).unwrap();
    match owner.edit(
        origin,
        &[SourceEdit {
            range: Span {
                start,
                end: start + old.len(),
            },
            replacement: new.into(),
        }],
        catalog,
        SyntaxLimits::default(),
    ) {
        DocumentResult::Current {
            outcome: Ok(binding),
            ..
        } => binding,
        other => panic!("valid edit must apply: {other:?}"),
    }
}
fn stale<T: std::fmt::Debug>(
    result: DocumentResult<T>,
    requested: &DocumentBinding,
    current: &DocumentRevision,
) {
    match result {
        DocumentResult::Stale {
            requested: actual,
            current: revision,
        } => {
            assert_eq!(
                actual, *requested,
                "stale must retain the full requested binding"
            );
            assert_eq!(revision, *current);
        }
        other => panic!("obsolete result must expose no applicable payload: {other:?}"),
    }
}
fn refusal(failure: &fsl_replay::spine::FrontEndFailure) -> &CompileRefusal {
    match failure {
        StageFailure::Refused(refusal) => refusal,
        StageFailure::RefusedWithPayload(refusal, _) => refusal,
        other => panic!("expected original compiler refusal: {other:?}"),
    }
}

#[test]
#[trace(
    "FSpec-FR-303-AC-1",
    "FSpec-FR-303-AC-2",
    "FSpec-FR-303-AC-3",
    "FR-001-AC-12",
    "FR-003-AC-9",
    "FR-060-AC-11"
)]
fn one_host_lifecycle_drives_the_registered_authoring_boundary() {
    let original = text("// keep\nfunction f using p():Integer pure{1}");
    let mut owner: AuthoringDocument = open(&original);
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let first: DocumentRequest =
        request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let second_profile = request(&owner, SECOND, &catalog, StageLimits::default(), &cancel);
    // Neither initial analysis has been processed or received when the host edits.
    let changed = edit(&mut owner, &first, "1", "2", &catalog);
    let first_answer: DocumentAnswer<DocumentSnapshot> = complete::analyze_document(&first);
    let binding = match owner.receive(first_answer) {
        DocumentResult::Stale { requested, current } => {
            assert_eq!(current, changed.revision);
            requested
        }
        other => panic!("first pending analysis must become stale: {other:?}"),
    };
    assert_eq!(binding.source, identity());
    assert_eq!(binding.profile, PROFILE);
    let old_revision: DocumentRevision = binding.revision.clone();
    let second_binding = match owner.receive(complete::analyze_document(&second_profile)) {
        DocumentResult::Stale { requested, current } => {
            assert_eq!(current, changed.revision);
            requested
        }
        other => panic!("second profile retains its own stale tuple: {other:?}"),
    };
    assert_eq!(second_binding.revision, old_revision);
    assert_ne!(second_binding.profile, binding.profile);
    assert_ne!(changed.revision, old_revision);
    stale(
        owner.edit(&first, &[], &catalog, SyntaxLimits::default()),
        &binding,
        &changed.revision,
    );
    stale(
        owner.receive(complete::analyze_document(&first)),
        &binding,
        &changed.revision,
    );
    stale(
        owner.receive(complete::analyze_document(&second_profile)),
        &second_binding,
        &changed.revision,
    );

    let formatting = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (current_binding, snapshot) = current(&owner, complete::analyze_document(&formatting));
    assert_eq!(snapshot.binding, current_binding);
    let (format_binding, format): (_, FormatResponse) =
        current(&owner, complete::format_document(&formatting));
    let newest = edit(&mut owner, &formatting, "2", "3", &catalog);
    let preserved = owner.text().to_owned();
    stale(
        owner.apply_format(format),
        &format_binding,
        &newest.revision,
    );
    assert_eq!(
        owner.text(),
        preserved,
        "same-length edit survives stale formatting"
    );
    let formatting = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (_, format) = current(&owner, complete::format_document(&formatting));
    assert!(matches!(
        owner.apply_format(format),
        DocumentResult::Current { outcome: Ok(_), .. }
    ));
    let once = owner.text().to_owned();
    assert!(once.contains("// keep"));
    let formatting = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (_, format) = current(&owner, complete::format_document(&formatting));
    assert!(matches!(
        owner.apply_format(format),
        DocumentResult::Current { outcome: Ok(_), .. }
    ));
    assert_eq!(owner.text(), once, "second format preserves bytes");

    let mut aba = open(&original);
    let a = request(&aba, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (a_binding, _) = current(&aba, complete::analyze_document(&a));
    edit(&mut aba, &a, "1", "2", &catalog);
    let b = request(&aba, PROFILE, &catalog, StageLimits::default(), &cancel);
    let again = edit(&mut aba, &b, "2", "1", &catalog);
    assert_eq!(aba.text(), original);
    assert_ne!(
        again.revision, a_binding.revision,
        "content equality is not freshness"
    );
    stale(
        aba.receive(complete::analyze_document(&a)),
        &a_binding,
        &again.revision,
    );
    let reopened = open(&original);
    let reopened_request = request(
        &reopened,
        PROFILE,
        &catalog,
        StageLimits::default(),
        &cancel,
    );
    let (reopened_binding, _) = current(&reopened, complete::analyze_document(&reopened_request));
    assert_ne!(reopened_binding.revision, a_binding.revision);
    stale(
        reopened.receive(complete::analyze_document(&a)),
        &a_binding,
        &reopened_binding.revision,
    );

    let unknown = request(
        &owner,
        "host:unknown-profile",
        &catalog,
        StageLimits::default(),
        &cancel,
    );
    match owner.receive(complete::analyze_document(&unknown)) {
        DocumentResult::Current {
            requested,
            outcome: Err(DocumentFailure::Cst(error)),
        } => {
            assert_eq!(requested.profile, "host:unknown-profile");
            assert_eq!(error.code, fsl_cst::CompleteCode::UnknownProfile);
            assert!(
                error.region.is_none(),
                "a request-only profile has no authored locus"
            );
        }
        other => panic!("original profile refusal: {other:?}"),
    }

    let invalid = format!("// λ\r\n{}", text("function bad using p():Boolean pure{1}"));
    let mut bad = open(&invalid);
    let bad_request = request(&bad, PROFILE, &catalog, StageLimits::default(), &cancel);
    let bad_binding = match bad.receive(complete::analyze_document(&bad_request)) {
        DocumentResult::Current {
            requested,
            outcome: Err(DocumentFailure::Compiler(failure)),
        } => {
            let refusal = refusal(&failure);
            let region = refusal.region().expect("checker failure is located");
            let source = fsl_cst::diagnostic::read_source(
                identity(),
                "host.native",
                invalid.as_bytes(),
                SyntaxLimits::default().source_bytes,
            )
            .unwrap();
            let located = source
                .render(region)
                .expect("the region belongs to the exact source");
            assert_eq!(
                region.start(),
                u64::try_from(invalid.rfind('1').unwrap()).unwrap()
            );
            assert_eq!(region.end(), region.start() + 1);
            assert!(located.start.line > 1);
            requested
        }
        other => panic!("real semantic checker failure: {other:?}"),
    };
    let changed_bad = edit(&mut bad, &bad_request, "1", "true", &catalog);
    stale(
        bad.receive(complete::analyze_document(&bad_request)),
        &bad_binding,
        &changed_bad.revision,
    );

    let stopping = Cancel::new();
    let now = request(&owner, PROFILE, &catalog, StageLimits::default(), &stopping);
    let late = request(&owner, PROFILE, &catalog, StageLimits::default(), &stopping);
    stopping.cancel(CancelCause::Requested);
    let stopped_binding = match owner.receive(complete::analyze_document(&now)) {
        DocumentResult::Current {
            requested,
            outcome: Err(DocumentFailure::Compiler(failure)),
        } => {
            assert!(matches!(
                *failure,
                StageFailure::Cancelled(CancelCause::Requested)
            ));
            requested
        }
        other => panic!("current cancellation preserves the owner stop: {other:?}"),
    };
    let stop_changed = edit(&mut owner, &now, "3", "4", &catalog);
    stale(
        owner.receive(complete::analyze_document(&late)),
        &stopped_binding,
        &stop_changed.revision,
    );

    let dense = text("function f using p():Integer pure{1}");
    let limited = open(&dense);
    let bound =
        StageLimits::from_iter([(Setting::S1InputBytes, u64::try_from(dense.len()).unwrap())]);
    let limited_request = request(&limited, PROFILE, &catalog, bound, &cancel);
    match limited.receive(complete::format_document(&limited_request)) {
        DocumentResult::Current {
            outcome: Err(DocumentFailure::FormatCandidate { source, refusal }),
            ..
        } => {
            assert!(source.text().len() > dense.len());
            let error = match *refusal {
                DocumentFailure::Cst(error) => error,
                other => panic!("original candidate source-stage refusal: {other:?}"),
            };
            assert_eq!(error.source, *source.identity());
            assert_eq!(error.path, source.path());
            assert!(
                error.region.is_none(),
                "candidate byte-budget refusals stay unlocated, never original byte zero"
            );
            assert!(error.limit().is_some());
            assert_eq!(source.identity(), &identity());
        }
        other => panic!("candidate-only bound preserves candidate bytes/coordinates: {other:?}"),
    }
}

fn compiler_error(
    owner: &AuthoringDocument,
    request: &DocumentRequest,
) -> (DocumentBinding, Box<fsl_replay::spine::FrontEndFailure>) {
    match owner.receive(complete::analyze_document(request)) {
        DocumentResult::Current {
            requested,
            outcome: Err(DocumentFailure::Compiler(failure)),
        } => (requested, failure),
        other => panic!("the real compiler must refuse: {other:?}"),
    }
}

fn related(failure: &fsl_replay::spine::FrontEndFailure) -> Vec<Span> {
    let CompileRefusal::Check { refusals } = refusal(failure) else {
        panic!("a real checker refusal: {failure:?}")
    };
    refusals
        .iter()
        .find_map(|entry| {
            let fsl_semantics::check::CheckCause::Probabilistic(cause) = &*entry.cause else {
                return None;
            };
            (!cause.related().is_empty()).then(|| cause.related().to_vec())
        })
        .expect("duplicate workload has both original related spans")
}

#[test]
#[trace("FSpec-FR-303-AC-2")]
fn incremental_checker_records_keep_exact_non_ascii_crlf_primary_and_related_spans() {
    let text = format!("// λ\r\n{}", text("profile t=\"filament.temporal.complete/v1\";object O{n:Integer;operation step() modifies self.n;}workload W on O{weight O::step=1;}workload W on O{weight O::step=1;}"));
    let mut owner = open(&text);
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let first = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (_, first_failure) = compiler_error(&owner, &first);
    let first_related = related(&first_failure);
    let positions: Vec<_> = text
        .match_indices("workload W")
        .map(|(start, _)| Span {
            start: start + "workload ".len(),
            end: start + "workload W".len(),
        })
        .collect();
    assert_eq!(first_related, positions);
    let region = refusal(&first_failure).region().unwrap();
    assert_eq!(region.source().authority(), "host");
    assert_eq!(region.source().identity(), "host:document");
    assert_eq!(usize::try_from(region.start()).unwrap(), positions[1].start);
    assert_eq!(usize::try_from(region.end()).unwrap(), positions[1].end);
    edit(&mut owner, &first, "// λ\r\n", "// λλ\r\n", &catalog);
    let after = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (_, incremental) = compiler_error(&owner, &after);
    let fresh = open(owner.text());
    let full = request(&fresh, PROFILE, &catalog, StageLimits::default(), &cancel);
    let (_, complete) = compiler_error(&fresh, &full);
    assert_eq!(related(&incremental), related(&complete));
    assert_eq!(refusal(&incremental).region(), refusal(&complete).region());
    assert_eq!(
        serde_json::to_value(refusal(&incremental).outcome_diagnostics()).unwrap(),
        serde_json::to_value(refusal(&complete).outcome_diagnostics()).unwrap()
    );
    assert_eq!(
        related(&incremental)[0].start,
        first_related[0].start + "λ".len()
    );
}

#[test]
#[trace("FSpec-FR-303-AC-2")]
fn compiler_failures_retain_dependency_owner_and_unlocated_cause() {
    let catalog = complete::header_profile_catalog();
    let cancel = Cancel::new();
    let owner = open(&text(
        "import \"test/dependency\" as d;function f using p():Integer pure{1}",
    ));
    let library_identity = SourceIdentity::new("dependency", "broken-library");
    let library = text("function bad using p():Boolean pure{1}");
    let dependencies = DependencyInput::new(vec![fsl_replay::spine::SuppliedLibrary {
        identity: "test/dependency".into(),
        source: library_identity.clone(),
        path: "dependency.native".into(),
        bytes: library.as_bytes().to_vec(),
    }])
    .unwrap();
    let dependency_request = owner.request(
        PROFILE,
        &catalog,
        CompileRequest::new(
            CompileUnit {
                source: identity(),
                package_name: "host/document".into(),
                path: "host.native",
                bytes: owner.text().as_bytes(),
            },
            &ModelPackageInput::new(),
            &dependencies,
            StageLimits::default(),
            ReplayLimits::default(),
        ),
        &cancel,
    );
    let (binding, failure) = compiler_error(&owner, &dependency_request);
    assert_eq!(binding.source, identity());
    let original = refusal(&failure);
    assert!(
        matches!(original, CompileRefusal::Dependency { .. }),
        "the dependency wrapper remains: {original:?}"
    );
    let region = original
        .region()
        .expect("dependency checker refusal is located");
    assert_eq!(region.source().authority(), "dependency");
    assert_eq!(region.source().identity(), "broken-library");
    assert_eq!(
        usize::try_from(region.start()).unwrap(),
        library.rfind('1').unwrap()
    );
    let shared = DependencyInput::new(vec![fsl_replay::spine::SuppliedLibrary {
        identity: "test/dependency".into(),
        source: identity(),
        path: "same-owner.native".into(),
        bytes: text("function library using p():Integer pure{1}").into_bytes(),
    }])
    .unwrap();
    let shared_request = owner.request(
        PROFILE,
        &catalog,
        CompileRequest::new(
            CompileUnit {
                source: identity(),
                package_name: "host/document".into(),
                path: "host.native",
                bytes: owner.text().as_bytes(),
            },
            &ModelPackageInput::new(),
            &shared,
            StageLimits::default(),
            ReplayLimits::default(),
        ),
        &cancel,
    );
    let (_, shared_failure) = compiler_error(&owner, &shared_request);
    let shared_refusal = refusal(&shared_failure);
    assert!(
        shared_refusal.region().is_none(),
        "a closure-level owner refusal stays unlocated"
    );
    match shared_refusal {
        CompileRefusal::DependencyInput(
            fsl_replay::spine::DependencyInputRefusal::SharedOwner {
                first,
                second,
                authority,
                identity,
            },
        ) => {
            assert!(matches!(first, fsl_replay::spine::SourceHolder::Unit));
            assert_eq!(second.as_str(), "test/dependency");
            assert_eq!(authority, "host");
            assert_eq!(identity, "host:document");
        }
        other => panic!("original unlocated shared-owner cause: {other:?}"),
    }
    // A separate valid document reaches emission, retaining the real typed limit.
    let valid = open(&text("function f using p():Integer pure{1}"));
    let limit = request(
        &valid,
        PROFILE,
        &catalog,
        StageLimits::from_iter([(Setting::EmitOutputBytes, 0)]),
        &cancel,
    );
    match valid.receive(complete::format_document(&limit)) {
        DocumentResult::Current {
            requested,
            outcome: Err(DocumentFailure::Compiler(failure)),
        } => {
            assert_eq!(requested.source, identity());
            assert_eq!(requested.profile, PROFILE);
            match *failure {
                StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => {
                    assert_eq!(limit.setting(), Setting::EmitOutputBytes);
                    assert_eq!(limit.configured_bound(), 0);
                    assert_eq!(limit.actual(), 1);
                }
                other => panic!("original emission limit: {other:?}"),
            }
        }
        other => panic!("emission limit is retained: {other:?}"),
    }
}
