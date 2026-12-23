// SPDX-License-Identifier: AGPL-3.0-or-later
//! One external-consumer-shaped lifecycle exercises the registered boundary.
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::CatalogCoded;
use filament_spec_language::complete::{
    self, AuthoringDocument, CheckedSourceSpan, DocumentAnswer, DocumentBinding, DocumentFailure, DocumentPositionRequest,
    DocumentRequest, DocumentResult, DocumentRevision, DocumentSnapshot, FormatResponse,
    NavigationAnswer, PositionAnswer, PositionBinding, PositionResult, SourceEdit,
};
use fsl_cst::SyntaxLimits;
use fsl_foundation::{
    budget::{OutputAdmissionFailure, OutputAdmissionLimits},
    diagnostic::StageFailure,
    selection::ProfileCatalog,
    Setting, SourceIdentity, Span,
};
use fsl_replay::spine::{
    self, CompileRefusal, DependencyInput, ParseRequest, PositionCheckOptions,
    PreparedPositionInputs, SpineLimits, SuppliedLibrary, UnitCheckOptions,
};
use fsl_replay::{CallerLimits, CompileRequest, CompileUnit, ReplayLimits, StageLimits};
use fsl_replay_base::limits::{default_value_limits, CallerLimitsExt};
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_base::test_support::prelude::*;
use fsl_semantics::check::{
    builtin_boolean_type_key, builtin_integer_type_key, AuthoringDeclarationIdentity,
    CheckedCompletion, CompletionAnswer, HyperBindingSlot, PositionProfile,
    ResolvedDeclarationType,
};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::trace;
use std::sync::Arc;

const PROFILE: &str = "filament.value.complete/v1";
const SECOND: &str = "filament.model.complete/v1";
const TEMPORAL: &str = "filament.temporal.complete/v1";
const STATE_CORE: &str = "filament.state.core/v1";
const STATE_QUERIES: &str = "filament.state.queries/v1";
const EVENT: &str = "filament.temporal.event-position.false-extension/v1";
const PROTOCOL: &str = "filament.protocol.finite-global/v1";
const HOST_PACKAGE: &str = "host/document";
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
    request_with_dependencies(
        owner,
        profile,
        catalog,
        limits,
        cancel,
        &DependencyInput::default(),
    )
}

fn request_with_dependencies(
    owner: &AuthoringDocument,
    profile: &str,
    catalog: &ProfileCatalog,
    limits: StageLimits,
    cancel: &Cancel,
    dependencies: &DependencyInput,
) -> DocumentRequest {
    owner.request(
        profile,
        catalog,
        CompileRequest::new(
            CompileUnit {
                source: identity(),
                package_name: HOST_PACKAGE.into(),
                path: "host.native",
                bytes: owner.text().as_bytes(),
            },
            &ModelPackageInput::new(),
            dependencies,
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
    "FSpec-FR-303-AC-4",
    "FSpec-FR-303-AC-5",
    "FSpec-TC-223",
    "FR-001-AC-12",
    "FR-003-AC-9",
    "FR-060-AC-11",
    "FR-255-AC-72",
    "TC-720"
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

    checked_scope_and_stale_receipts(&catalog);
    imported_checked_queries(&catalog);
    a_multi_unit_import_keeps_its_declaring_source();
    qualified_completion_checks_each_member_and_owner(&catalog);
    aliases_and_enum_cases_keep_their_declaration_identity(&catalog);
    profile_governs_checked_queries(&catalog);
    derived_profile_governs_its_body(&catalog);
    reference_type_completion_uses_the_object_namespace();
    dedicated_checked_binders();
    hyper_behaviour_and_execution_binders();
    record_selector_keeps_its_checked_owner(&catalog);
    checked_model_members_share_the_declaring_identity();
    imported_relationship_has_no_admitted_source_token();
    a_named_bound_retains_its_resolved_value_type();
    measure_and_tuple_keep_checked_declarations(&catalog);
    prepared_extension_keeps_one_source();
    checked_query_failures(&catalog);
}

struct Positions<'a> {
    owner: &'a AuthoringDocument,
    inputs: Arc<PreparedPositionInputs>,
}

fn position_inputs<'a>(
    owner: &'a AuthoringDocument,
    limits: StageLimits,
    cancel: &Cancel,
) -> Positions<'a> {
    position_inputs_with_dependencies(owner, limits, cancel, &DependencyInput::default())
}

fn position_inputs_with_dependencies<'a>(
    owner: &'a AuthoringDocument,
    limits: StageLimits,
    cancel: &Cancel,
    dependencies: &DependencyInput,
) -> Positions<'a> {
    position_inputs_with_models(
        owner,
        limits,
        cancel,
        dependencies,
        &ModelPackageInput::new(),
    )
}

fn position_inputs_with_models<'a>(
    owner: &'a AuthoringDocument,
    limits: StageLimits,
    cancel: &Cancel,
    dependencies: &DependencyInput,
    model_packages: &ModelPackageInput,
) -> Positions<'a> {
    let bounds = filament_exact::Bounds::new(default_value_limits(), cancel.clone());
    let storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 32);
    let limits =
        CallerLimits::for_request(&limits, default_value_limits(), ReplayLimits::default());
    let source = fsl_cst::diagnostic::read_source(
        identity(),
        "host.native",
        owner.text().as_bytes(),
        SyntaxLimits::default().source_bytes,
    )
    .unwrap();
    let result = spine::parse(
        &ParseRequest {
            source: source.identity(),
            path: source.path(),
            bytes: source.text().as_bytes(),
        },
        limits.spine.source,
        cancel,
    )
    .and_then(|parsed| {
        let parsed = parsed.into_value();
        let models = spine::select(
            &parsed,
            model_packages,
            limits.spine.model,
            &bounds,
            &storage,
        )?;
        Ok((parsed, models.into_value()))
    });
    let inputs = match result {
        Ok((parsed, models)) => PreparedPositionInputs::admitted(
            parsed,
            models,
            dependencies.clone(),
            PositionCheckOptions {
                package_name: HOST_PACKAGE.into(),
                limits: limits.spine,
                output_limits: OutputAdmissionLimits {
                    projected_nodes: limits.spine.package.projected_nodes,
                },
                bounds,
                storage,
                integer_division: None,
                execution_points: None,
                temporal_selections: Vec::new(),
            },
        ),
        Err(failure) => PreparedPositionInputs::refused(
            source,
            failure,
            OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
            cancel.clone(),
        ),
    };
    Positions {
        owner,
        inputs: Arc::new(inputs),
    }
}

fn position(document: &Positions<'_>, byte_offset: usize) -> DocumentPositionRequest {
    document
        .owner
        .position_request(Arc::clone(&document.inputs), byte_offset)
}

fn scoped(effective: &str, provider: &str) -> Option<PositionProfile> {
    Some(PositionProfile::Scoped {
        effective: effective.into(),
        provider: provider.into(),
    })
}

#[track_caller]
fn current_position<T: std::fmt::Debug>(
    owner: &AuthoringDocument,
    answer: PositionAnswer<T>,
) -> (PositionBinding, T) {
    match owner.receive_position(answer) {
        PositionResult::Current {
            requested,
            outcome: Ok(value),
        } => (requested, value),
        other => panic!("expected current position success: {other:?}"),
    }
}

fn current_completion(
    owner: &AuthoringDocument,
    answer: PositionAnswer<CompletionAnswer>,
) -> (PositionBinding, Vec<CheckedCompletion>) {
    let (binding, answer) = current_position(owner, answer);
    (binding, answer.candidates)
}

fn stale_position<T: std::fmt::Debug>(
    result: PositionResult<T>,
    requested: &PositionBinding,
    current: &DocumentRevision,
) {
    match result {
        PositionResult::Stale {
            requested: actual,
            current: revision,
        } => {
            assert_eq!(actual, *requested);
            assert_eq!(revision, *current);
        }
        other => panic!("obsolete position must expose no applicable payload: {other:?}"),
    }
}

fn span_in(source: &str, marker: &str, spelling: &str) -> Span {
    let start = source.find(marker).expect("fixture contains its marker")
        + marker.find(spelling).expect("marker includes the name");
    Span {
        start,
        end: start + spelling.len(),
    }
}

fn assert_source_span(actual: &CheckedSourceSpan, bytes: &str, span: Span) {
    assert_eq!(actual.source.text(), bytes);
    assert_eq!(actual.span, span);
}

fn candidate<'a>(rows: &'a [CheckedCompletion], name: &str) -> &'a CheckedCompletion {
    let mut named = rows.iter().filter(|row| row.spelling == name);
    let row = named
        .next()
        .unwrap_or_else(|| panic!("{name} must be in {rows:?}"));
    assert!(
        named.next().is_none(),
        "{name} must have one visible binding"
    );
    row
}

fn checked_scope_and_stale_receipts(catalog: &ProfileCatalog) {
    let source = format!(
        "// λ x\r\n{}",
        text("function f using p(x: Integer, unused: Boolean): Boolean pure {\n  if x = 0 then (let x: Boolean = x = 0 in x) else x = 1\n}")
    );
    let mut owner = open(&source);
    let cancel = Cancel::new();
    let request_a = position_inputs(&owner, StageLimits::default(), &cancel);
    let parameter = span_in(&source, "x: Integer", "x");
    let shadow = span_in(&source, "let x", "x");
    let guard = span_in(&source, "if x", "x");
    let initializer = span_in(&source, "Boolean = x", "x");
    let inner_use = span_in(&source, "in x)", "x");
    let later_use = span_in(&source, "else x", "x");

    let (binding, answer) = current_position(
        &owner,
        complete::navigate_document(&position(&request_a, parameter.start)),
    );
    let NavigationAnswer::Bound {
        declaration: outer,
        definition,
        references,
    } = answer
    else {
        panic!("the formal parameter declaration must navigate to its own checked binding");
    };
    let AuthoringDeclarationIdentity::Checked(formal) = &outer else {
        panic!("the formal parameter has a checked node occurrence");
    };
    assert_eq!(formal.origin().role().as_str(), "expression");
    assert_eq!(binding.source, identity());
    assert_eq!(binding.profile, scoped(PROFILE, PROFILE));
    assert_source_span(&definition, &source, parameter);
    assert_eq!(definition.source.path(), "host.native");
    let [guard_ref, initializer_ref, later_ref] = references.as_slice() else {
        panic!("only the three reads of the parameter belong to it: {references:?}");
    };
    for (actual, expected) in [
        (guard_ref, guard),
        (initializer_ref, initializer),
        (later_ref, later_use),
    ] {
        assert_source_span(actual, &source, expected);
    }

    let (navigate_binding, answer) = current_position(
        &owner,
        complete::navigate_document(&position(&request_a, inner_use.start)),
    );
    assert_eq!(navigate_binding, binding);
    let NavigationAnswer::Bound {
        declaration: inner,
        definition,
        references,
    } = answer
    else {
        panic!("the read inside the let body must bind to the shadowing declaration");
    };
    assert_ne!(inner, outer);
    assert_source_span(&definition, &source, shadow);
    let [inner_ref] = references.as_slice() else {
        panic!("only the read of the inner x belongs to its binder: {references:?}");
    };
    assert_source_span(inner_ref, &source, inner_use);

    let integer = builtin_integer_type_key(
        HOST_PACKAGE,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture integer key is bounded");
    let boolean = builtin_boolean_type_key(
        HOST_PACKAGE,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture boolean key is bounded");
    for (offset, declaration, resolved_type) in [
        (guard.start, &outer, &integer),
        (initializer.start, &outer, &integer),
        (inner_use.start - 1, &inner, &boolean),
        (inner_use.start, &inner, &boolean),
        (later_use.start, &outer, &integer),
    ] {
        let (complete_binding, answer) = current_position(
            &owner,
            complete::complete_document(&position(&request_a, offset)),
        );
        assert_eq!(complete_binding, binding);
        let expected_replacement = if offset == inner_use.start - 1 {
            Span {
                start: offset,
                end: offset,
            }
        } else {
            Span {
                start: offset,
                end: offset + 1,
            }
        };
        assert_eq!(answer.replacement, expected_replacement);
        let x = candidate(&answer.candidates, "x");
        let unused = candidate(&answer.candidates, "unused");
        assert_eq!(&x.declaration, declaration);
        assert_eq!(x.owner, unused.owner);
        assert_ne!(unused.declaration, x.declaration);
        assert!(
            matches!(&x.resolved_type, ResolvedDeclarationType::SemanticType(key) if key == resolved_type)
        );
        assert!(
            matches!(&unused.resolved_type, ResolvedDeclarationType::SemanticType(key) if key == &boolean)
        );
    }

    let (_, comment) = current_position(
        &owner,
        complete::navigate_document(&position(&request_a, span_in(&source, "λ x", "x").start)),
    );
    assert!(matches!(comment, NavigationAnswer::Unbound));

    let old_navigation = complete::navigate_document(&position(&request_a, inner_use.start));
    let old_completion = complete::complete_document(&position(&request_a, initializer.start));
    let fresh_owner = open(&source);
    let fresh_request = position_inputs(&fresh_owner, StageLimits::default(), &cancel);
    let (fresh_binding, _) = current_position(
        &fresh_owner,
        complete::navigate_document(&position(&fresh_request, guard.start)),
    );
    stale_position(
        fresh_owner.receive_position(old_navigation),
        &binding,
        &fresh_binding.revision,
    );
    stale_position(
        fresh_owner.receive_position(old_completion),
        &binding,
        &fresh_binding.revision,
    );

    let captured = position(&request_a, guard.start);
    let edit_request = request(&owner, PROFILE, catalog, StageLimits::default(), &cancel);
    let edit_b = edit(
        &mut owner,
        &edit_request,
        "else x = 1",
        "else x = 2",
        catalog,
    );
    stale_position(
        owner.receive_position(complete::navigate_document(&captured)),
        &binding,
        &edit_b.revision,
    );
    stale_position(
        owner.receive_position(complete::complete_document(&captured)),
        &binding,
        &edit_b.revision,
    );
    let request_b = request(&owner, PROFILE, catalog, StageLimits::default(), &cancel);
    let edit_a = edit(&mut owner, &request_b, "else x = 2", "else x = 1", catalog);
    assert_eq!(owner.text(), source);
    stale_position(
        owner.receive_position(complete::navigate_document(&captured)),
        &binding,
        &edit_a.revision,
    );
    stale_position(
        owner.receive_position(complete::complete_document(&captured)),
        &binding,
        &edit_a.revision,
    );
}

fn imported_checked_queries(_catalog: &ProfileCatalog) {
    const LIBRARY: &str = "test/authoring-library";
    let imported_source = SourceIdentity::new("library", "checked:import");
    let source = text("import \"test/authoring-library\" as lib;\nfunction choose using p(x: Boolean): Boolean pure { x }\nfunction useIt using p(x: Boolean): Boolean pure { lib::choose(x) }");
    let owner = open(&source);
    let cancel = Cancel::new();
    let initial_library = text("function choose using p(x: Boolean): Boolean pure { x }");
    let changed_library = format!("// shifted λ\r\n{initial_library}");
    let imported_use = span_in(&source, "lib::choose(x)", "lib::choose");
    let expected_type = builtin_boolean_type_key(
        LIBRARY,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture boolean key is bounded");

    for bytes in [&initial_library, &changed_library] {
        let dependencies = DependencyInput::new(vec![SuppliedLibrary {
            identity: LIBRARY.into(),
            source: imported_source.clone(),
            path: "library.native".into(),
            bytes: bytes.as_bytes().to_vec(),
        }])
        .unwrap();
        let request = position_inputs_with_dependencies(
            &owner,
            StageLimits::default(),
            &cancel,
            &dependencies,
        );
        let (navigation_binding, navigation) = current_position(
            &owner,
            complete::navigate_document(&position(&request, imported_use.start + "lib::".len())),
        );
        let NavigationAnswer::Bound {
            declaration,
            definition,
            references,
        } = navigation
        else {
            panic!("qualified reference must resolve to the supplied library");
        };
        let AuthoringDeclarationIdentity::Checked(occurrence) = &declaration else {
            panic!("the imported function has a checked declaration occurrence");
        };
        assert_eq!(occurrence.node().package(), LIBRARY);
        assert_eq!(definition.source.identity(), &imported_source);
        assert_eq!(definition.source.path(), "library.native");
        assert_source_span(
            &definition,
            bytes,
            span_in(bytes, "function choose", "choose"),
        );
        let [reference] = references.as_slice() else {
            panic!("only the requesting document's qualified use belongs in the result: {references:?}");
        };
        assert_source_span(reference, &source, imported_use);
        assert_eq!(reference.source.identity(), &identity());

        let (complete_binding, rows) = current_completion(
            &owner,
            complete::complete_document(&position(&request, imported_use.start + "lib::".len())),
        );
        assert_eq!(complete_binding, navigation_binding);
        let [import] = rows.as_slice() else {
            panic!("the qualifier admits only the library's single exported declaration: {rows:?}");
        };
        assert_eq!(import.spelling, "lib::choose");
        assert_eq!(import.declaration, declaration);
        assert_eq!(import.owner, import.declaration);
        let ResolvedDeclarationType::Callable { parameters, result } = &import.resolved_type else {
            panic!("the admitted function has its full checked signature");
        };
        assert_eq!(parameters, std::slice::from_ref(&expected_type));
        assert_eq!(result, &expected_type);
    }
}

fn a_multi_unit_import_keeps_its_declaring_source() {
    const LIBRARY: &str = "test/multi-authoring";
    let primary = SuppliedLibrary {
        identity: LIBRARY.into(),
        source: SourceIdentity::new("library", "a-primary"),
        path: "primary.native".into(),
        bytes: text("function different using p(x: Boolean): Boolean pure { x }").into_bytes(),
    };
    let declaration =
        text("// second source λ\r\nfunction choose using p(x: Boolean): Boolean pure { x }");
    let secondary = SuppliedLibrary {
        identity: LIBRARY.into(),
        source: SourceIdentity::new("library", "b-secondary"),
        path: "secondary.native".into(),
        bytes: declaration.as_bytes().to_vec(),
    };
    let dependencies = DependencyInput::new([primary.clone()])
        .unwrap()
        .with_library_units(LIBRARY, vec![primary, secondary.clone()])
        .unwrap();
    let source = text("import \"test/multi-authoring\" as lib;\nfunction probe using p(x: Boolean): Boolean pure { lib::choose(x) }");
    let owner = open(&source);
    let request = position_inputs_with_dependencies(
        &owner,
        StageLimits::default(),
        &Cancel::new(),
        &dependencies,
    );
    let usage = span_in(&source, "lib::choose(x)", "lib::choose");
    let (_, answer) = current_position(
        &owner,
        complete::navigate_document(&position(&request, usage.start)),
    );
    let NavigationAnswer::Bound {
        definition,
        references,
        ..
    } = answer
    else {
        panic!("the second unit export owns its definition: {answer:?}");
    };
    assert_eq!(definition.source.identity(), &secondary.source);
    assert_eq!(definition.source.path(), secondary.path);
    assert_source_span(
        &definition,
        &declaration,
        span_in(&declaration, "function choose", "choose"),
    );
    let [reference] = references.as_slice() else {
        panic!("exact requesting use: {references:?}");
    };
    assert_source_span(reference, &source, usage);
}

fn reference_type_completion_uses_the_object_namespace() {
    use filament_exact::ValueType;

    let source = text("type Scalar = Boolean; object Pivot { population pivots; } object Spare { population spares; }\nfunction probe using m(pivot: Reference<Pivot>): Boolean pure { let referenceCopy: Reference<Pivot> = pivot in true }");
    let owner = open(&source);
    let query = position_inputs(&owner, StageLimits::default(), &Cancel::new());
    let use_span = span_in(&source, "Reference<Pivot>", "Pivot");
    let (binding, answer) = current_position(
        &owner,
        complete::complete_document(&position(&query, use_span.start)),
    );
    assert_eq!(binding.profile, scoped(SECOND, SECOND));
    assert_eq!(answer.replacement, use_span);
    let [pivot, spare] = answer.candidates.as_slice() else {
        panic!("only the object namespace is in scope: {answer:?}");
    };
    assert_eq!((&*pivot.spelling, &*spare.spelling), ("Pivot", "Spare"));
    for row in [pivot, spare] {
        assert_eq!(row.owner, row.declaration);
        assert!(matches!(
            &row.resolved_type,
            ResolvedDeclarationType::AdmittedValue(value)
                if matches!(**value, ValueType::Reference(_))
        ));
    }
    let mut changed = source.clone();
    changed.replace_range(
        answer.replacement.start..answer.replacement.end,
        &spare.spelling,
    );
    assert!(changed.contains("Reference<Spare>"));
    let (_, navigation) = current_position(
        &owner,
        complete::navigate_document(&position(&query, use_span.start)),
    );
    let NavigationAnswer::Bound {
        declaration,
        definition,
        references,
    } = navigation
    else {
        panic!("the object use is bound: {navigation:?}");
    };
    assert_eq!(declaration, pivot.declaration);
    assert_source_span(
        &definition,
        &source,
        span_in(&source, "object Pivot", "Pivot"),
    );
    let [formal, local] = references.as_slice() else {
        panic!("exact inner tokens of the formal type and local annotation: {references:?}");
    };
    assert_source_span(formal, &source, use_span);
    let annotation = span_in(&source, "referenceCopy: Reference<Pivot>", "Pivot");
    assert_source_span(local, &source, annotation);
    let (_, local_answer) = current_position(
        &owner,
        complete::complete_document(&position(&query, annotation.start)),
    );
    assert_eq!(local_answer.replacement, annotation);
    assert_eq!(local_answer.candidates, answer.candidates);
}

fn dedicated_checked_binders() {
    let temporal = text(&format!("profile t=\"{EVENT}\"; temporal Watch using t over (signal: Boolean) clock \"events\" on origin {{ capture spare: Boolean = true; holds(signal and signal) }}"));
    dedicated_boolean_binders(
        &temporal,
        EVENT,
        "signal: Boolean",
        "signal and signal",
        ["signal", "spare"],
    );
    dedicated_refusal_and_revision(&temporal, "signal and signal", "signal", EVENT);
    let shadowed = temporal.replace(
        "signal and signal",
        "if signal then (let signal: Boolean = spare in signal) else signal",
    );
    let owner = open(&shadowed);
    let query = position_inputs(&owner, StageLimits::default(), &Cancel::new());
    let local_use = span_in(&shadowed, "in signal", "signal");
    let (_, rows) = current_completion(
        &owner,
        complete::complete_document(&position(&query, local_use.start)),
    );
    let [local, unused] = rows.as_slice() else {
        panic!("the captured spare and the shadowing local: {rows:?}");
    };
    assert_eq!((&*local.spelling, &*unused.spelling), ("signal", "spare"));
    assert!(matches!(
        local.declaration,
        AuthoringDeclarationIdentity::Checked(_)
    ));
    let (binding, answer) = current_position(
        &owner,
        complete::navigate_document(&position(&query, local_use.start)),
    );
    assert_eq!(binding.profile, scoped(EVENT, EVENT));
    let NavigationAnswer::Bound {
        declaration,
        definition,
        references,
    } = answer
    else {
        panic!("the nested local keeps its own occurrence: {answer:?}");
    };
    assert_eq!(declaration, local.declaration);
    assert_source_span(
        &definition,
        &shadowed,
        span_in(&shadowed, "let signal:", "signal"),
    );
    let [reference] = references.as_slice() else {
        panic!("only the nested reference: {references:?}");
    };
    assert_source_span(reference, &shadowed, local_use);
    let (_, outer) = current_position(
        &owner,
        complete::navigate_document(&position(
            &query,
            span_in(&shadowed, "if signal", "signal").start,
        )),
    );
    let NavigationAnswer::Bound {
        declaration: outer,
        definition,
        references,
    } = outer
    else {
        panic!("the formal remains bound outside the nested local: {outer:?}");
    };
    assert_ne!(outer, declaration);
    assert_source_span(
        &definition,
        &shadowed,
        span_in(&shadowed, "over (signal", "signal"),
    );
    let [condition, otherwise] = references.as_slice() else {
        panic!("exactly the outer references: {references:?}");
    };
    assert_source_span(
        condition,
        &shadowed,
        span_in(&shadowed, "if signal", "signal"),
    );
    assert_source_span(
        otherwise,
        &shadowed,
        span_in(&shadowed, "else signal", "signal"),
    );

    let protocol = text(&format!("profile pp=\"{PROTOCOL}\"; object Actor {{ population actors; }} protocol Pipe using pp over (input: Boolean) on origin {{ role R on Actor; run sequence Main {{ }} finish End as (outcome: Boolean) {{ input and input }}; }}"));
    dedicated_boolean_binders(
        &protocol,
        PROTOCOL,
        "input: Boolean",
        "input and input",
        ["input", "outcome"],
    );
    dedicated_refusal_and_revision(&protocol, "input and input", "input", PROTOCOL);

    let hyper = text(&format!("profile t=\"{EVENT}\"; record Frame {{ signal: Boolean; spare: Boolean; }} hyper Pair using t over traces in Frame bounded 2 forall trace a exists trace b {{ a.signal and a.signal }}"));
    let owner = open(&hyper);
    let query = position_inputs(&owner, StageLimits::default(), &Cancel::new());
    let use_span = span_in(&hyper, "a.signal and a.signal", "a");
    let (binding, answer) = current_position(
        &owner,
        complete::complete_document(&position(&query, use_span.start)),
    );
    assert_eq!(binding.profile, scoped(EVENT, EVENT));
    let [a, b] = answer.candidates.as_slice() else {
        panic!("two actual trace binders: {answer:?}");
    };
    let AuthoringDeclarationIdentity::HyperBinding {
        owner: claim,
        binding: HyperBindingSlot::Trace(0),
    } = &a.declaration
    else {
        panic!("first admitted quantifier identity: {a:?}");
    };
    assert_eq!(
        b.declaration,
        AuthoringDeclarationIdentity::HyperBinding {
            owner: claim.clone(),
            binding: HyperBindingSlot::Trace(1)
        }
    );
    assert_eq!((&*a.spelling, &*b.spelling), ("a", "b"));
    assert_eq!(
        a.owner,
        AuthoringDeclarationIdentity::Checked(claim.clone())
    );
    assert_eq!(b.owner, a.owner);
    assert_eq!(a.resolved_type, b.resolved_type);
    assert!(matches!(
        &a.resolved_type,
        ResolvedDeclarationType::AdmittedValue(value)
            if matches!(**value, filament_exact::ValueType::Composite(_))
    ));
    let (_, nav) = current_position(
        &owner,
        complete::navigate_document(&position(&query, use_span.start)),
    );
    let trace_start = hyper.find("trace a").unwrap() + "trace ".len();
    assert_two_binder_references(
        nav,
        &hyper,
        Span {
            start: trace_start,
            end: trace_start + 1,
        },
        "a.signal and a.signal",
        "a",
        &a.declaration,
    );
    let member = span_in(&hyper, "a.signal and a.signal", "signal");
    let (_, fields) = current_completion(
        &owner,
        complete::complete_document(&position(&query, member.start)),
    );
    let [signal, spare] = fields.as_slice() else {
        panic!("exact finite record fields: {fields:?}");
    };
    assert_eq!((&*signal.spelling, &*spare.spelling), ("signal", "spare"));
    assert_eq!(signal.owner, spare.owner);
    let boolean = ResolvedDeclarationType::SemanticType(
        builtin_boolean_type_key(
            HOST_PACKAGE,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture boolean key is bounded"),
    );
    assert_eq!(signal.resolved_type, boolean);
    assert_eq!(spare.resolved_type, boolean);
    let (_, field_navigation) = current_position(
        &owner,
        complete::navigate_document(&position(&query, member.start)),
    );
    assert_two_binder_references(
        field_navigation,
        &hyper,
        span_in(&hyper, "signal: Boolean; spare", "signal"),
        "a.signal and a.signal",
        "signal",
        &signal.declaration,
    );
    dedicated_refusal_and_revision(&hyper, "a.signal and a.signal", "signal", EVENT);
}

fn dedicated_refusal_and_revision(source: &str, expression: &str, spelling: &str, profile: &str) {
    let mut owner = open(source);
    let cancel = Cancel::new();
    let catalog = ProfileCatalog::new([PROFILE, SECOND, profile]).unwrap();
    let position_at = span_in(source, expression, spelling);
    let query = position_inputs(&owner, StageLimits::default(), &cancel);
    let request_at = position(&query, position_at.start);
    let navigation = complete::navigate_document(&request_at);
    let completion = complete::complete_document(&request_at);
    let (binding, _) = current_completion(&owner, complete::complete_document(&request_at));
    assert_eq!(binding.profile, scoped(profile, profile));
    let revision_request = request(&owner, PROFILE, &catalog, StageLimits::default(), &cancel);
    let revision = edit(
        &mut owner,
        &revision_request,
        expression,
        &expression.replacen(spelling, "missingName", 1),
        &catalog,
    );
    stale_position(
        owner.receive_position(navigation),
        &binding,
        &revision.revision,
    );
    stale_position(
        owner.receive_position(completion),
        &binding,
        &revision.revision,
    );

    let original_cancel = Cancel::new();
    let changed = position_inputs(&owner, StageLimits::default(), &original_cancel);
    let changed = position(&changed, position_at.start);
    let (binding, answer) = current_position(&owner, complete::navigate_document(&changed));
    assert_eq!(binding.profile, scoped(profile, profile));
    assert!(matches!(answer, NavigationAnswer::Unbound));
    let (_, failure) = current_position_failure(&owner, complete::complete_document(&changed));
    assert!(matches!(failure, DocumentFailure::Compiler(_)));
    original_cancel.cancel(CancelCause::Requested);
    let (_, failure) = current_position_failure(&owner, complete::navigate_document(&changed));
    let DocumentFailure::Compiler(failure) = failure else {
        panic!("original cancellation: {failure:?}");
    };
    assert!(matches!(
        failure.as_ref(),
        StageFailure::Cancelled(CancelCause::Requested)
    ));
}

fn dedicated_boolean_binders(
    source: &str,
    profile: &str,
    definition: &str,
    expression: &str,
    names: [&str; 2],
) {
    let owner = open(source);
    let query = position_inputs(&owner, StageLimits::default(), &Cancel::new());
    let usage = span_in(source, expression, names[0]);
    let (binding, rows) = current_completion(
        &owner,
        complete::complete_document(&position(&query, usage.start)),
    );
    assert_eq!(binding.profile, scoped(profile, profile));
    let [used, spare] = rows.as_slice() else {
        panic!("exact dedicated scope: {rows:?}");
    };
    assert_eq!([used.spelling.as_str(), spare.spelling.as_str()], names);
    let ty = ResolvedDeclarationType::SemanticType(
        builtin_boolean_type_key(
            HOST_PACKAGE,
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture boolean key is bounded"),
    );
    assert_eq!(used.resolved_type, ty);
    assert_eq!(spare.resolved_type, ty);
    assert_eq!(used.owner, spare.owner);
    assert!(matches!(
        used.owner,
        AuthoringDeclarationIdentity::Checked(_)
    ));
    for offset in [usage.start, span_in(source, definition, names[0]).start] {
        let (nav_binding, nav) = current_position(
            &owner,
            complete::navigate_document(&position(&query, offset)),
        );
        assert_eq!(nav_binding.profile, scoped(profile, profile));
        assert_two_binder_references(
            nav,
            source,
            span_in(source, definition, names[0]),
            expression,
            names[0],
            &used.declaration,
        );
    }
}

fn hyper_behaviour_same_spelling_roles(
    models: &ModelPackageInput,
    cancel: &Cancel,
    dependencies: &DependencyInput,
) {
    const INFINITE: &str = "filament.temporal.infinite-trace/v1";
    let behaviour = text(&format!(
        "profile t=\"{INFINITE}\"; model V = \"example/config-version\";
         hyper Equal using t over behaviours (chosen: V::ConfigVersion, spare: V::ConfigVersion)
           forall trace chosen of V forall trace spareTrace of V
           {{ always holds(chosen.versionNumber @ chosen = chosen.versionNumber @ chosen) }}"
    ));
    let owner = open(&behaviour);
    let query =
        position_inputs_with_models(&owner, StageLimits::default(), cancel, dependencies, models);
    let limits = SpineLimits::default();
    let fixture = FixtureContext::new().with_cancel((*cancel).clone());
    let parsed = spine::parse(
        &ParseRequest {
            source: &identity(),
            path: "host.native",
            bytes: behaviour.as_bytes(),
        },
        limits.source,
        cancel,
    )
    .unwrap()
    .into_value();
    let selected = spine::select(
        &parsed,
        models,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap()
    .into_value();
    let ordinary = spine::check(
        &parsed,
        UnitCheckOptions::new(
            HOST_PACKAGE.into(),
            &selected,
            dependencies,
            limits,
            fixture.bounds(),
            fixture.storage(),
        ),
    )
    .unwrap()
    .into_value();
    let graph = ordinary.package().checker_record();
    let [clause] = ordinary.package().checked().hyper_clauses() else {
        panic!("one authored hyper claim");
    };
    assert_eq!(clause.name(), "Equal");
    let claim = clause.occurrence().expect("the settled authored claim");
    let mut roots = graph.model_roots();
    let (_, trace_domain) = roots.next().expect("the admitted trace domain");
    assert!(roots.next().is_none());
    let trace_type = ResolvedDeclarationType::SemanticType(trace_domain);
    let reference_type = |index: usize| {
        ResolvedDeclarationType::AdmittedValue(
            filament_exact::StorageBox::admitted(
                filament_exact::ValueType::Reference(
                    clause.parameters()[index].object().clone(),
                ),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("reference value type fits fixture bounds"),
        )
    };
    let row = |spelling: &str, slot, resolved_type| CheckedCompletion {
        spelling: spelling.into(),
        owner: AuthoringDeclarationIdentity::Checked(claim.clone()),
        declaration: AuthoringDeclarationIdentity::HyperBinding {
            owner: claim.clone(),
            binding: slot,
        },
        resolved_type,
    };
    for (definition, markers, rows) in [
        (
            "chosen: V::",
            ["(chosen.versionNumber", "= chosen.versionNumber"],
            [
                row("chosen", HyperBindingSlot::Parameter(0), reference_type(0)),
                row("spare", HyperBindingSlot::Parameter(1), reference_type(1)),
            ],
        ),
        (
            "chosen of V",
            ["@ chosen =", "@ chosen)"],
            [
                row("chosen", HyperBindingSlot::Trace(0), trace_type.clone()),
                row("spareTrace", HyperBindingSlot::Trace(1), trace_type),
            ],
        ),
    ] {
        let references = markers.map(|marker| span_in(&behaviour, marker, "chosen"));
        let definition = span_in(&behaviour, definition, "chosen");
        let (binding, completion) = current_position(
            &owner,
            complete::complete_document(&position(&query, references[0].start)),
        );
        assert_eq!(binding.profile, scoped(INFINITE, INFINITE));
        assert_eq!(completion.replacement, references[0]);
        assert_eq!(completion.candidates, rows);
        for at in [definition, references[0], references[1]] {
            let (binding, nav) = current_position(
                &owner,
                complete::navigate_document(&position(&query, at.start)),
            );
            assert_eq!(binding.profile, scoped(INFINITE, INFINITE));
            assert_binder_references(
                nav,
                &behaviour,
                definition,
                &references,
                &rows[0].declaration,
            );
        }
    }
}

fn hyper_behaviour_and_execution_binders() {
    let models = fsl_model_intake::package_input(
        [include_bytes!("../../examples/config-version/model.semantic-ir.json").as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .unwrap();
    let cancel = Cancel::new();
    let dependencies = DependencyInput::default();
    hyper_behaviour_same_spelling_roles(&models, &cancel, &dependencies);

    let relation = text(
        "model V = \"example/config-version\";
         relation Compare using m over
            (left: V::ConfigVersion::attemptUpdate, right: V::ConfigVersion::attemptUpdate)
            { left.result and left.result }",
    );
    let owner = open(&relation);
    let query = position_inputs_with_models(
        &owner,
        StageLimits::default(),
        &cancel,
        &dependencies,
        &models,
    );
    let expression = "left.result and left.result";
    let role = span_in(&relation, expression, "left");
    let (binding, rows) = current_completion(
        &owner,
        complete::complete_document(&position(&query, role.start)),
    );
    assert_eq!(binding.profile, scoped(SECOND, SECOND));
    let [left, right] = rows.as_slice() else {
        panic!("two checked execution roles: {rows:?}");
    };
    assert_eq!((&*left.spelling, &*right.spelling), ("left", "right"));
    let AuthoringDeclarationIdentity::HyperBinding {
        owner: claim,
        binding: HyperBindingSlot::Execution(0),
    } = &left.declaration
    else {
        panic!("an execution's own declaration belongs to its checked relation: {left:?}");
    };
    assert_eq!(
        right.declaration,
        AuthoringDeclarationIdentity::HyperBinding {
            owner: claim.clone(),
            binding: HyperBindingSlot::Execution(1)
        }
    );
    assert_eq!(left.owner, right.owner);
    assert_eq!(
        left.owner,
        AuthoringDeclarationIdentity::Checked(claim.clone())
    );
    assert_eq!(left.resolved_type, right.resolved_type);
    let definition = span_in(&relation, "left: V::", "left");
    for offset in [role.start, definition.start] {
        let (_, nav) = current_position(
            &owner,
            complete::navigate_document(&position(&query, offset)),
        );
        assert_two_binder_references(
            nav,
            &relation,
            definition,
            expression,
            "left",
            &left.declaration,
        );
    }
    let member = span_in(&relation, expression, "result");
    let (_, fields) = current_completion(
        &owner,
        complete::complete_document(&position(&query, member.start)),
    );
    let [result, receiver] = fields.as_slice() else {
        panic!("the admitted execution projects result and receiver: {fields:?}");
    };
    assert_eq!((&*result.spelling, &*receiver.spelling), ("result", "self"));
    assert_eq!(result.owner, left.owner);
    assert_eq!(receiver.owner, left.owner);
    assert!(matches!(
        result.declaration,
        AuthoringDeclarationIdentity::Checked(_)
    ));
    assert_eq!(
        result.resolved_type,
        ResolvedDeclarationType::SemanticType(
            builtin_boolean_type_key(
                HOST_PACKAGE,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("fixture boolean key is bounded"),
        )
    );
    let (_, failure) = current_position_failure(
        &owner,
        complete::navigate_document(&position(&query, member.start)),
    );
    // The selected model supplies the result type but no authored result name.
    assert!(matches!(failure, DocumentFailure::NoCheckedView { .. }));
}

fn assert_two_binder_references(
    answer: NavigationAnswer,
    source: &str,
    token: Span,
    expression: &str,
    spelling: &str,
    expected: &AuthoringDeclarationIdentity,
) {
    let base = source.find(expression).unwrap();
    let spans: Vec<_> = expression
        .match_indices(spelling)
        .filter(|(at, _)| {
            (*at == 0 || !expression.as_bytes()[at - 1].is_ascii_alphanumeric())
                && !expression
                    .as_bytes()
                    .get(at + spelling.len())
                    .is_some_and(u8::is_ascii_alphanumeric)
        })
        .map(|(at, _)| Span {
            start: base + at,
            end: base + at + spelling.len(),
        })
        .collect();
    assert_eq!(spans.len(), 2);
    assert_binder_references(answer, source, token, &spans, expected);
}

fn assert_binder_references(
    answer: NavigationAnswer,
    source: &str,
    token: Span,
    spans: &[Span],
    expected: &AuthoringDeclarationIdentity,
) {
    let NavigationAnswer::Bound {
        declaration,
        definition,
        references,
    } = answer
    else {
        panic!("the checked binder is bound: {answer:?}");
    };
    assert_eq!(&declaration, expected);
    assert_source_span(&definition, source, token);
    assert_eq!(references.len(), spans.len());
    for (reference, &span) in references.iter().zip(spans) {
        assert_source_span(reference, source, span);
    }
}

fn qualified_completion_checks_each_member_and_owner(_catalog: &ProfileCatalog) {
    const LIBRARY: &str = "test/overlapping-members";
    let library = text("record Payload { ok: Boolean; }\nfunction both using p(x: Boolean, n: Integer): Boolean pure { x }\nfunction inspect using p(x: Boolean, n: Integer): Boolean pure { x }\nfunction ineligible using p(x: Payload, n: Integer): Boolean pure { x.ok }");
    let dependencies = DependencyInput::new(vec![SuppliedLibrary {
        identity: LIBRARY.into(),
        source: SourceIdentity::new("library", "overlapping-members"),
        path: "overlapping-members.native".into(),
        bytes: library.into_bytes(),
    }])
    .unwrap();
    let source = text("import \"test/overlapping-members\" as g;\nunion g { both(Boolean, Integer), make(Boolean, Integer) }\nfunction useUnion using p(x: Boolean): g pure { g::make(x, 1) }");
    let owner = open(&source);
    let cancel = Cancel::new();
    let query =
        position_inputs_with_dependencies(&owner, StageLimits::default(), &cancel, &dependencies);
    let use_span = span_in(&source, "g::make(x, 1)", "g::make");
    let at = use_span.start + "g::".len();
    let (_, completion) =
        current_position(&owner, complete::complete_document(&position(&query, at)));
    assert_eq!(completion.replacement, use_span);
    let [inspect, make] = completion.candidates.as_slice() else {
        panic!("admit exactly the disjoint callable names and exclude the overlap and ineligible export: {completion:?}");
    };
    assert_eq!(inspect.spelling, "g::inspect");
    assert_eq!(make.spelling, "g::make");
    let mut replaced = source.clone();
    replaced.replace_range(
        completion.replacement.start..completion.replacement.end,
        &inspect.spelling,
    );
    assert_eq!(
        replaced,
        source.replace("g::make(x, 1)", "g::inspect(x, 1)")
    );
    let AuthoringDeclarationIdentity::Checked(import_owner) = &inspect.owner else {
        panic!("the imported function owns its declaration: {inspect:?}");
    };
    let AuthoringDeclarationIdentity::Checked(union_owner) = &make.owner else {
        panic!("the union constructor belongs to the checked union: {make:?}");
    };
    assert_eq!(import_owner.node().package(), LIBRARY);
    assert_eq!(union_owner.node().package(), HOST_PACKAGE);
    assert_eq!(inspect.owner, inspect.declaration);
    assert_ne!(make.owner, make.declaration);
    let imported_bool = builtin_boolean_type_key(
        LIBRARY,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture boolean key is bounded");
    let imported_int = builtin_integer_type_key(
        LIBRARY,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture integer key is bounded");
    assert!(
        matches!(&inspect.resolved_type, ResolvedDeclarationType::Callable { parameters, result }
        if parameters == &[imported_bool.clone(), imported_int] && result == &imported_bool)
    );
    let local_bool = builtin_boolean_type_key(
        HOST_PACKAGE,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture boolean key is bounded");
    let local_int = builtin_integer_type_key(
        HOST_PACKAGE,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture integer key is bounded");
    assert!(
        matches!(&make.resolved_type, ResolvedDeclarationType::Callable { parameters, result }
        if parameters == &[local_bool, local_int] && result == union_owner.node())
    );
    let AuthoringDeclarationIdentity::UnionMember { union, member } = &make.declaration else {
        panic!("the constructor carries an actual settled union member identity");
    };
    assert_eq!(union, union_owner.node());
    assert_eq!(
        member,
        &fsl_semantics::check::mint_union_member_key(
            union,
            "make",
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture union member key is bounded")
    );
    let (_, answer) = current_position(&owner, complete::navigate_document(&position(&query, at)));
    let NavigationAnswer::Bound {
        declaration,
        definition,
        references,
    } = answer
    else {
        panic!("the checked constructor use resolves to its original member token");
    };
    assert_eq!(declaration, make.declaration);
    assert_source_span(
        &definition,
        &source,
        span_in(&source, "make(Boolean", "make"),
    );
    let [reference] = references.as_slice() else {
        panic!("expected the only g::make use")
    };
    assert_source_span(reference, &source, use_span);

    let ambiguous_source = source.replace("g::make(x, 1)", "g::both(x, 1)");
    let ambiguous = open(&ambiguous_source);
    let query = position_inputs_with_dependencies(
        &ambiguous,
        StageLimits::default(),
        &cancel,
        &dependencies,
    );
    let at = span_in(&ambiguous_source, "g::both(x, 1)", "both").start;
    let (_, failure) = current_position_failure(
        &ambiguous,
        complete::navigate_document(&position(&query, at)),
    );
    let DocumentFailure::Compiler(failure) = failure else {
        panic!("an actual use of the overlap preserves the checker refusal");
    };
    let CompileRefusal::Check { refusals } = refusal(&failure) else {
        panic!("expected qualified checker ambiguity: {failure:?}");
    };
    assert!(refusals
        .iter()
        .any(|located| matches!(located.cause.as_ref(),
        fsl_semantics::check::CheckCause::AmbiguousQualified(cause)
            if cause.name == "g::both" && cause.candidates.len() == 2)));
}

fn aliases_and_enum_cases_keep_their_declaration_identity(_catalog: &ProfileCatalog) {
    let source = text("type First = Integer; type Second = Integer;\nfunction total using p(a: First, b: Second): Integer pure { a + b }\nenum Color { Blue, Red }\nfunction paint using p(): Color pure { Color::Red }");
    let owner = open(&source);
    let cancel = Cancel::new();
    let query = position_inputs(&owner, StageLimits::default(), &cancel);
    let alias_rhs = span_in(&source, "type First = Integer", "Integer");
    let (binding, alias_choices) = current_completion(
        &owner,
        complete::complete_document(&position(&query, alias_rhs.start)),
    );
    assert_eq!(binding.profile, Some(PositionProfile::Independent));
    assert_eq!(
        alias_choices
            .iter()
            .map(|row| row.spelling.as_str())
            .collect::<Vec<_>>(),
        ["Color", "First", "Second"]
    );
    let first_use = span_in(&source, "a: First", "First");
    let (_, rows) = current_completion(
        &owner,
        complete::complete_document(&position(&query, first_use.start)),
    );
    assert_eq!(
        rows.iter()
            .map(|row| row.spelling.as_str())
            .collect::<Vec<_>>(),
        ["Color", "First", "Second"]
    );
    let first = candidate(&rows, "First");
    let second = candidate(&rows, "Second");
    assert_ne!(first.declaration, second.declaration);
    let integer = builtin_integer_type_key(
        HOST_PACKAGE,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("fixture integer key is bounded");
    for (row, use_span, definition_marker) in [
        (first, first_use, "type First"),
        (
            second,
            span_in(&source, "b: Second", "Second"),
            "type Second",
        ),
    ] {
        let (_, answer) = current_position(
            &owner,
            complete::navigate_document(&position(&query, use_span.start)),
        );
        let NavigationAnswer::Bound {
            declaration,
            definition,
            references,
        } = answer
        else {
            panic!("the type reference must retain its transparent alias binding");
        };
        assert_eq!(declaration, row.declaration);
        assert_eq!(row.owner, row.declaration);
        assert!(
            matches!(&row.resolved_type, ResolvedDeclarationType::SemanticType(key) if key == &integer)
        );
        let AuthoringDeclarationIdentity::SourceAlias {
            source: owner_source,
            index,
        } = declaration
        else {
            panic!("transparent aliases have their distinct admitted source rows");
        };
        assert_eq!(owner_source, *definition.source.reference());
        assert_eq!(index, usize::from(row.spelling == "Second"));
        assert_source_span(
            &definition,
            &source,
            span_in(&source, definition_marker, &row.spelling),
        );
        let [reference] = references.as_slice() else {
            panic!("the other alias of Integer does not share these references: {references:?}");
        };
        assert_source_span(reference, &source, use_span);
    }

    let red_use = span_in(&source, "{ Color::Red }", "Color::Red");
    let at = red_use.start + "Color::".len();
    let (_, rows) = current_completion(&owner, complete::complete_document(&position(&query, at)));
    let [blue, red] = rows.as_slice() else {
        panic!("both enum cases are visible, including the unused one: {rows:?}");
    };
    assert_eq!(blue.spelling, "Color::Blue");
    assert_eq!(red.spelling, "Color::Red");
    let (_, answer) = current_position(&owner, complete::navigate_document(&position(&query, at)));
    let NavigationAnswer::Bound {
        declaration,
        definition,
        references,
    } = answer
    else {
        panic!("the enum case resolves to the original named declaration token");
    };
    assert_eq!(declaration, red.declaration);
    let (
        AuthoringDeclarationIdentity::EnumCase {
            enumeration,
            member: red_member,
        },
        AuthoringDeclarationIdentity::EnumCase {
            enumeration: blue_enum,
            member: blue_member,
        },
        AuthoringDeclarationIdentity::Checked(enum_owner),
    ) = (&red.declaration, &blue.declaration, &red.owner)
    else {
        panic!("cases carry checker-owned nominal members and their source enum");
    };
    assert_eq!(enumeration, blue_enum);
    assert_eq!(enumeration, enum_owner.node());
    assert_ne!(red_member, blue_member);
    assert_eq!(red.owner, blue.owner);
    for row in [blue, red] {
        assert!(
            matches!(&row.resolved_type, ResolvedDeclarationType::SemanticType(key) if key == enumeration)
        );
    }
    assert_source_span(&definition, &source, span_in(&source, "Blue, Red", "Red"));
    let [reference] = references.as_slice() else {
        panic!("only the actual Red reference is reported: {references:?}");
    };
    assert_source_span(reference, &source, red_use);
}

fn profile_governs_checked_queries(_catalog: &ProfileCatalog) {
    let source = text(&format!("profile c = \"{STATE_CORE}\"; profile q = \"{STATE_QUERIES}\";\nobject Cell {{ ready: Boolean; population cells; }}\npredicate Ready using q(flag: Boolean): Boolean {{ flag }}\ninvariant Narrow using c on Cell at current {{ true }}\ninvariant Wide using q on Cell at current {{ true and Ready(true) }}"));
    let owner = open(&source);
    let cancel = Cancel::new();
    let narrow = span_in(&source, "current { true }", "true").start;
    let wide = span_in(&source, "current { true and", "true").start;
    let wide_reference = span_in(&source, "Ready(true)", "Ready");
    let narrow_request = position_inputs(&owner, StageLimits::default(), &cancel);
    let wide_request = position_inputs(&owner, StageLimits::default(), &cancel);

    let (narrow_binding, rows) = current_completion(
        &owner,
        complete::complete_document(&position(&narrow_request, narrow)),
    );
    assert_eq!(narrow_binding.profile, scoped(STATE_CORE, STATE_CORE));
    assert!(rows.iter().all(|row| row.spelling != "Ready"));
    let (wide_binding, rows) = current_completion(
        &owner,
        complete::complete_document(&position(&wide_request, wide)),
    );
    assert_eq!(wide_binding.profile, scoped(STATE_QUERIES, STATE_QUERIES));
    let ready = candidate(&rows, "Ready");
    let (_, answer) = current_position(
        &owner,
        complete::navigate_document(&position(&wide_request, wide_reference.start)),
    );
    let NavigationAnswer::Bound {
        declaration,
        definition,
        references,
    } = answer
    else {
        panic!("the wider profile admits the actual predicate reference");
    };
    assert_eq!(ready.declaration, declaration);
    assert_eq!(ready.owner, declaration);
    assert_source_span(
        &definition,
        &source,
        span_in(&source, "predicate Ready", "Ready"),
    );
    let [reference] = references.as_slice() else {
        panic!("the predicate has one reference: {references:?}");
    };
    assert_source_span(reference, &source, wide_reference);

    let source = source.replace("current { true }", "current { Ready(true) }");
    let prohibited = open(&source);
    let refused_request = position_inputs(&prohibited, StageLimits::default(), &cancel);
    let at = span_in(&source, "Ready(true)", "Ready").start;
    let (_, failure) = current_position_failure(
        &prohibited,
        complete::navigate_document(&position(&refused_request, at)),
    );
    let DocumentFailure::Compiler(failure) = failure else {
        panic!("an authored prohibited use preserves the original checker refusal");
    };
    assert!(refusal(&failure).outcome_diagnostics().iter().any(|item| {
        item.code() == "unsupported_construct" && item.cause() == Some("expression-form")
    }));
}

fn derived_profile_governs_its_body(_catalog: &ProfileCatalog) {
    let source = format!("language \"ix:native\" edition \"1-draft\"; profile p=\"{PROFILE}\"; profile t=\"{TEMPORAL}\"; record Data {{ ready: Boolean; }}\nobject Pivot {{ population pivots; }}\nfunction read using p(r: Data): Boolean pure {{ r.ready }}\ninvariant Derive using t on Pivot at current {{ read(Data {{ ready: true }}) }}");
    let owner = open(&source);
    let cancel = Cancel::new();
    let scalar = format!(
        "language \"ix:native\" edition \"1-draft\";
         profile p=\"{PROFILE}\"; profile m=\"{SECOND}\"; profile t=\"{TEMPORAL}\";
         object Pivot {{ population pivots; }}
         function keep using p(valueFlag: Boolean): Boolean pure {{ valueFlag }}
         invariant Caller using t on Pivot at current {{ keep(true) }}"
    );
    let scalar_owner = open(&scalar);
    let scalar_inputs = position_inputs(&scalar_owner, StageLimits::default(), &cancel);
    let scalar_position = span_in(&scalar, "{ valueFlag }", "valueFlag").start;
    let (binding, rows) = current_completion(
        &scalar_owner,
        complete::complete_document(&position(&scalar_inputs, scalar_position)),
    );
    assert_eq!(binding.profile, scoped(PROFILE, PROFILE));
    let [formal] = rows.as_slice() else {
        panic!("exact scalar helper scope: {rows:?}");
    };
    assert_eq!(formal.spelling, "valueFlag");
    let (nav_binding, _) = current_position(
        &scalar_owner,
        complete::navigate_document(&position(&scalar_inputs, scalar_position)),
    );
    assert_eq!(nav_binding.profile, scoped(PROFILE, PROFILE));
    let query = position_inputs(&owner, StageLimits::default(), &cancel);
    let body = span_in(&source, "{ r.ready }", "r").start;
    let signature = span_in(&source, "r: Data", "Data").start;
    let (binding, rows) =
        current_completion(&owner, complete::complete_document(&position(&query, body)));
    assert_eq!(binding.profile, scoped(SECOND, TEMPORAL));
    let [r] = rows.as_slice() else {
        panic!("the receiver scope contains exactly the bound parameter: {rows:?}");
    };
    assert_eq!(r.spelling, "r");
    let (_, answer) =
        current_position(&owner, complete::navigate_document(&position(&query, body)));
    assert!(
        matches!(answer, NavigationAnswer::Bound { declaration, .. } if declaration == r.declaration)
    );
    let (signature_binding, types) = current_completion(
        &owner,
        complete::complete_document(&position(&query, signature)),
    );
    assert_eq!(signature_binding.profile, scoped(PROFILE, PROFILE));
    let [data] = types.as_slice() else {
        panic!("the authored signature admits the declared record: {types:?}");
    };
    assert_eq!(data.spelling, "Data");

    let ambiguous_source = source.replace(
        "record Data",
        &format!("profile m=\"{SECOND}\"; record Data"),
    );
    let ambiguous_owner = open(&ambiguous_source);
    let ambiguous = position_inputs(&ambiguous_owner, StageLimits::default(), &cancel);
    let offset = span_in(&ambiguous_source, "{ r.ready }", "r").start;
    let (binding, failure) = current_position_failure(
        &ambiguous_owner,
        complete::complete_document(&position(&ambiguous, offset)),
    );
    assert_eq!(binding.profile, None);
    let DocumentFailure::AmbiguousPositionProfiles { candidates } = failure else {
        panic!("distinct admitted providers require an ambiguous result: {failure:?}");
    };
    assert_eq!(
        candidates.into_iter().map(Some).collect::<Vec<_>>(),
        [scoped(SECOND, SECOND), scoped(SECOND, TEMPORAL)]
    );
    let (_, navigate_failure) = current_position_failure(
        &ambiguous_owner,
        complete::navigate_document(&position(&ambiguous, offset)),
    );
    assert!(
        matches!(navigate_failure, DocumentFailure::AmbiguousPositionProfiles { candidates } if candidates.len() == 2)
    );

    let header = span_in(&source, "edition \"1-draft\"", "1-draft").start;
    let (binding, failure) = current_position_failure(
        &owner,
        complete::complete_document(&position(&query, header)),
    );
    assert_eq!(binding.profile, None);
    assert!(
        matches!(failure, DocumentFailure::NoCheckedView { diagnostics } if diagnostics.is_empty())
    );
}

#[track_caller]
fn current_position_failure<T: std::fmt::Debug>(
    owner: &AuthoringDocument,
    answer: PositionAnswer<T>,
) -> (PositionBinding, DocumentFailure) {
    match owner.receive_position(answer) {
        PositionResult::Current {
            requested,
            outcome: Err(failure),
        } => (requested, failure),
        other => panic!("expected current checked-query failure: {other:?}"),
    }
}

fn record_selector_keeps_its_checked_owner(_catalog: &ProfileCatalog) {
    let source = format!(
        "language \"ix:native\" edition \"1-draft\"; profile p=\"{PROFILE}\"; profile t=\"{TEMPORAL}\";\nrecord Data {{ ready: Boolean; spare: Integer; }}\nfunction read using p(r: Data): Boolean pure {{ r.ready }}\nfunction init using p(): Data pure {{ Data {{ ready: true, spare: 1 }} }}"
    );
    let owner = open(&source);
    let cancel = Cancel::new();
    let request = position_inputs(&owner, StageLimits::default(), &cancel);
    let selector = span_in(&source, "r.ready }", "ready");
    let initializer = span_in(&source, "Data { ready: true", "ready");
    let (_, complete) = current_position(
        &owner,
        complete::complete_document(&position(&request, selector.start)),
    );
    assert_eq!(complete.replacement, selector);
    let [ready, spare] = complete.candidates.as_slice() else {
        panic!("the selector admits both record fields, including unused spare: {complete:?}");
    };
    assert_eq!(ready.spelling, "ready");
    assert_eq!(spare.spelling, "spare");
    assert_eq!(ready.owner, spare.owner);
    let AuthoringDeclarationIdentity::Checked(record) = &ready.owner else {
        panic!("both fields belong to the authored record occurrence");
    };
    let AuthoringDeclarationIdentity::RecordField(field) = &ready.declaration else {
        panic!("record member identity carries the checked field handle");
    };
    assert_eq!(field.declaration(), *record.node());
    assert_eq!(field.name(), "ready");
    assert_eq!(
        ready.resolved_type,
        ResolvedDeclarationType::SemanticType(
            builtin_boolean_type_key(
                HOST_PACKAGE,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("fixture boolean key is bounded"),
        )
    );
    assert_eq!(
        spare.resolved_type,
        ResolvedDeclarationType::SemanticType(
            builtin_integer_type_key(
                HOST_PACKAGE,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("fixture integer key is bounded"),
        )
    );
    let (_, initialized) = current_position(
        &owner,
        complete::complete_document(&position(&request, initializer.start)),
    );
    assert_eq!(initialized.replacement, initializer);
    assert_eq!(initialized.candidates.as_slice(), [ready.clone()]);
    let (_, answer) = current_position(
        &owner,
        complete::navigate_document(&position(&request, selector.start)),
    );
    let NavigationAnswer::Bound {
        declaration,
        definition,
        references,
    } = answer
    else {
        panic!("record selector resolves to its declared field");
    };
    assert_eq!(declaration, ready.declaration);
    assert_source_span(
        &definition,
        &source,
        span_in(&source, "ready: Boolean;", "ready"),
    );
    let [first, second] = references.as_slice() else {
        panic!("the selector and initializer both bind the field: {references:?}");
    };
    assert_source_span(first, &source, selector);
    assert_source_span(second, &source, initializer);
}

fn checked_model_members_share_the_declaring_identity() {
    use filament_exact::{IntegerInterval, ValueType};

    let source = text(
        "object Order identity (total) {
            total: Int[0, 9]; ready: Boolean; population orders;
            operation size(): Integer;
            operation count(): Integer;
        }
        body Size using m on Order::size() { 1 }
        body Count using m on Order::count() { 2 }
        invariant Check using m on Order at current {
            self.total >= 0 and self.size() = 1
        }",
    );
    let owner = open(&source);
    let fixture = FixtureContext::new();
    let cancel = Cancel::new();
    let input = position_inputs(&owner, StageLimits::default(), &cancel);
    let total_use = span_in(&source, "self.total", "total");
    let size_use = span_in(&source, "self.size()", "size");
    let (_, fields) = current_position(
        &owner,
        complete::complete_document(&position(&input, total_use.start)),
    );
    let (_, operations) = current_position(
        &owner,
        complete::complete_document(&position(&input, size_use.start)),
    );
    assert_eq!(fields.replacement, total_use);
    assert_eq!(operations.replacement, size_use);
    let [ready, total] = fields.candidates.as_slice() else {
        panic!("exact field scope: {fields:?}");
    };
    let [count, size] = operations.candidates.as_slice() else {
        panic!("exact dispatch scope: {operations:?}");
    };
    assert_eq!(
        (
            &*ready.spelling,
            &*total.spelling,
            &*count.spelling,
            &*size.spelling
        ),
        ("ready", "total", "count", "size")
    );
    assert_eq!(ready.owner, total.owner);
    assert_eq!(count.owner, size.owner);
    assert_eq!(total.owner, size.owner);
    assert!(matches!(
        total.declaration,
        AuthoringDeclarationIdentity::ModelField(_)
    ));
    assert!(matches!(
        size.declaration,
        AuthoringDeclarationIdentity::ModelOperation { .. }
    ));
    assert_eq!(
        ready.resolved_type,
        ResolvedDeclarationType::AdmittedValue(
            filament_exact::StorageBox::admitted(
                ValueType::Boolean,
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("boolean value type fits fixture bounds"),
        )
    );
    assert_eq!(
        total.resolved_type,
        ResolvedDeclarationType::AdmittedValue(
            filament_exact::StorageBox::admitted(
                ValueType::Int(
                    IntegerInterval::construct(
                        fixture_integer_value(0),
                        fixture_integer_value(9),
                        fixture.bounds(),
                        fixture.storage(),
                    )
                    .expect("fixture integer interval admits"),
                ),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("integer value type fits fixture bounds"),
        )
    );
    for operation in [count, size] {
        assert!(matches!(
            &operation.resolved_type,
            ResolvedDeclarationType::AdmittedCallable { parameters, result }
                if parameters.is_empty() && **result == ValueType::Integer
        ));
    }
    for (row, usage, written) in [
        (total, total_use, span_in(&source, "total: Int", "total")),
        (size, size_use, span_in(&source, "operation size", "size")),
    ] {
        let (_, result) = current_position(
            &owner,
            complete::navigate_document(&position(&input, usage.start)),
        );
        let NavigationAnswer::Bound {
            declaration,
            definition,
            references,
        } = result
        else {
            panic!("bound model member: {result:?}");
        };
        assert_eq!(declaration, row.declaration);
        assert_source_span(&definition, &source, written);
        let [reference] = references.as_slice() else {
            panic!("one exact model member reference: {references:?}");
        };
        assert_source_span(reference, &source, usage);
    }
}

fn imported_relationship_has_no_admitted_source_token() {
    use filament_exact::ValueType;

    let source = text(
        "model M = \"acme/orders\";
        invariant Check using m on M::Widget at current {
            self.widget = self.widget
        }",
    );
    let owner = open(&source);
    let cancel = Cancel::new();
    let models = fsl_model_intake::package_input(
        [include_bytes!("../fixtures/spine-model-relationship.semantic-ir.json").as_slice()],
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("admit the authored model package");
    let input = position_inputs_with_models(
        &owner,
        StageLimits::default(),
        &cancel,
        &DependencyInput::default(),
        &models,
    );
    let usage = span_in(&source, "self.widget", "widget");
    let (_, answer) = current_position(
        &owner,
        complete::complete_document(&position(&input, usage.start)),
    );
    assert_eq!(answer.replacement, usage);
    let [field, end] = answer.candidates.as_slice() else {
        panic!("exact admitted model scope: {answer:?}");
    };
    assert_eq!(field.spelling, "code");
    assert_eq!(end.spelling, "widget");
    let AuthoringDeclarationIdentity::RelationshipEnd {
        relationship,
        near: filament_checked::node::EndSide::Source,
    } = &end.declaration
    else {
        panic!("the original relationship source end was selected: {end:?}");
    };
    assert_eq!(
        end.owner,
        AuthoringDeclarationIdentity::ModelRelationship(relationship.clone())
    );
    assert!(matches!(
        &end.resolved_type,
        ResolvedDeclarationType::AdmittedValue(value)
            if matches!(**value, ValueType::Reference(_))
    ));
    let (_, failure) = current_position_failure(
        &owner,
        complete::navigate_document(&position(&input, usage.start)),
    );
    assert!(
        matches!(failure, DocumentFailure::NoCheckedView { diagnostics } if diagnostics.is_empty())
    );
}

fn a_named_bound_retains_its_resolved_value_type() {
    use filament_exact::{IntegerInterval, ValueType};

    let source =
        text("type Small = Int[0, 9]; function keepSmall using p(x: Small): Small pure { x }");
    let owner = open(&source);
    let fixture = FixtureContext::new();
    let cancel = Cancel::new();
    let input = position_inputs(&owner, StageLimits::default(), &cancel);
    let start = span_in(&source, "x: Small", "Small").start;
    let (_, rows) = current_completion(
        &owner,
        complete::complete_document(&position(&input, start)),
    );
    let [small] = rows.as_slice() else {
        panic!("exact named type scope: {rows:?}");
    };
    assert_eq!(small.spelling, "Small");
    assert_eq!(
        small.resolved_type,
        ResolvedDeclarationType::AdmittedValue(
            filament_exact::StorageBox::admitted(
                ValueType::Int(
                    IntegerInterval::construct(
                        fixture_integer_value(0),
                        fixture_integer_value(9),
                        fixture.bounds(),
                        fixture.storage(),
                    )
                    .expect("fixture integer interval admits"),
                ),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("integer value type fits fixture bounds"),
        )
    );
}

fn prepared_extension_keeps_one_source() {
    use fsl_command::command::{self, CheckExtensionInput, CheckInputs};
    use std::collections::BTreeMap;

    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("edited.native");
    let extension = directory.path().join("retention.json");
    let definition = serde_json::json!({
        "grammar_schema": {"productions": [{"keyword": "retention", "clauses": ["subject", "days"]}]},
        "typed_node_schema": {"nodes": [{
            "keyword": "retention", "node_kind": "retention",
            "clauses": [{"name": "subject", "type": "Text"}, {"name": "days", "type": "Int[1, 3650]"}]
        }]}
    });
    let overlays = BTreeMap::from([(extension.clone(), serde_json::to_vec(&definition).unwrap())]);
    let inputs = CheckInputs {
        extensions: vec![CheckExtensionInput {
            authority: "agent-ix".into(),
            identity: "ext.retention".into(),
            file: extension,
            depends_on: Vec::new(),
            capabilities: Vec::new(),
        }],
        ..CheckInputs::default()
    };
    let source = text("profile r = \"ext.retention\";\nretention Audit { subject: \"audit\", days: 30 }\nfunction keep using p(x: Boolean): Boolean pure { x }");
    let cancel = Cancel::new();
    let prepared = Arc::new(
        command::prepare_check_position(&path, &inputs, source.as_bytes(), &overlays, &cancel)
            .unwrap_or_else(|failure| {
                panic!("the command must prepare the selected extension: {failure:?}")
            }),
    );
    let owner = AuthoringDocument::open_prepared(
        Arc::new(complete::CompleteParser::new()),
        Arc::clone(&prepared),
    );
    assert_eq!(owner.text(), source);
    let name = span_in(&source, "{ x }", "x");
    let request = owner.position_request(prepared, name.start);
    let (binding, result) = current_position(&owner, complete::navigate_document(&request));
    assert_eq!(
        binding.source,
        SourceIdentity::new("filament", path.to_string_lossy())
    );
    let NavigationAnswer::Bound {
        definition,
        references,
        ..
    } = result
    else {
        panic!("the extension-aware checked input has the function's preserved binding");
    };
    assert_source_span(&definition, &source, span_in(&source, "x: Boolean", "x"));
    assert_eq!(references.len(), 1);
    assert_source_span(&references[0], &source, name);

    let changed = format!("{source}\n// later");
    let mismatch = Arc::new(
        command::prepare_check_position(&path, &inputs, changed.as_bytes(), &overlays, &cancel)
            .unwrap_or_else(|failure| panic!("the changed bytes also prepare: {failure:?}")),
    );
    let request = owner.position_request(mismatch, name.start);
    let (_, failure) = current_position_failure(&owner, complete::navigate_document(&request));
    assert!(matches!(failure, DocumentFailure::Cst(diagnostic)
        if diagnostic.code == fsl_cst::CompleteCode::InvalidSourceMap));

    let no_model =
        text("model Missing = \"test/unavailable\"; function f using p(): Boolean pure { true }");
    let refused = Arc::new(
        command::prepare_check_position(
            &path,
            &CheckInputs::default(),
            no_model.as_bytes(),
            &BTreeMap::new(),
            &cancel,
        )
        .unwrap(),
    );
    let owner = AuthoringDocument::open_prepared(
        Arc::new(complete::CompleteParser::new()),
        Arc::clone(&refused),
    );
    let request = owner.position_request(refused, no_model.find("true").unwrap());
    let (_, failure) = current_position_failure(&owner, complete::complete_document(&request));
    assert!(
        matches!(failure, DocumentFailure::PositionPreparation(failure)
        if matches!(failure.as_ref(), StageFailure::Refused(_) | StageFailure::RefusedWithPayload(_, _)))
    );
}

fn measure_and_tuple_keep_checked_declarations(_catalog: &ProfileCatalog) {
    let source = text("tuple Pair(Boolean, Integer);\ntuple Other(Boolean, Integer);\nfunction tupleUse using p(x: Boolean): Pair pure { Pair(x, 1) }\nfunction remain using p(n: Int[0, 9]): Integer pure decreases(n) { if n = 0 then 0 else remain(n - 1) }");
    let owner = open(&source);
    let cancel = Cancel::new();
    let query = position_inputs(&owner, StageLimits::default(), &cancel);
    let declared = span_in(&source, "p(n: Int", "n");
    let in_measure = span_in(&source, "decreases(n)", "n");
    let (_, parameter) = current_position(
        &owner,
        complete::navigate_document(&position(&query, declared.start)),
    );
    let (_, measure) = current_position(
        &owner,
        complete::navigate_document(&position(&query, in_measure.start)),
    );
    let NavigationAnswer::Bound {
        definition,
        references,
        ..
    } = &measure
    else {
        panic!("the formal parameter's read in the measure must navigate");
    };
    assert_source_span(definition, &source, declared);
    assert!(references
        .iter()
        .any(|reference| reference.span == in_measure));
    let NavigationAnswer::Bound { declaration, .. } = parameter else {
        panic!("the declared formal parameter must navigate");
    };
    assert!(
        matches!(measure, NavigationAnswer::Bound { declaration: actual, .. } if actual == declaration)
    );

    let constructor = span_in(&source, "Pair(x, 1)", "Pair");
    let (_, completion) = current_completion(
        &owner,
        complete::complete_document(&position(&query, constructor.start)),
    );
    assert_eq!(
        completion
            .iter()
            .map(|row| row.spelling.as_str())
            .collect::<Vec<_>>(),
        ["Other", "Pair"]
    );
    let pair = candidate(&completion, "Pair");
    let (_, target) = current_position(
        &owner,
        complete::navigate_document(&position(&query, constructor.start)),
    );
    let NavigationAnswer::Bound {
        declaration,
        definition,
        ..
    } = target
    else {
        panic!("tuple constructor must navigate to its declaration");
    };
    assert_eq!(pair.declaration, declaration);
    assert_source_span(&definition, &source, span_in(&source, "tuple Pair", "Pair"));
    let AuthoringDeclarationIdentity::Checked(tuple) = &pair.owner else {
        panic!("tuple constructor owns its declaration occurrence");
    };
    let ResolvedDeclarationType::Callable { parameters, result } = &pair.resolved_type else {
        panic!("tuple constructor supplies its ordered payload");
    };
    assert_eq!(result, tuple.node());
    assert_eq!(
        parameters,
        &[
            builtin_boolean_type_key(
                HOST_PACKAGE,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("fixture boolean key is bounded"),
            builtin_integer_type_key(
                HOST_PACKAGE,
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage(),
            )
            .expect("fixture integer key is bounded")
        ]
    );
}

fn checked_query_failures(catalog: &ProfileCatalog) {
    let cancel = Cancel::new();
    let unbound = text("function earlier using p(hidden: Boolean): Boolean pure { hidden }\nfunction useMissing using p(): Boolean pure { hidden }");
    let missing = open(&unbound);
    let missing_request = position_inputs(&missing, StageLimits::default(), &cancel);
    let missing_position = span_in(
        &unbound,
        "useMissing using p(): Boolean pure { hidden }",
        "hidden",
    )
    .start;
    let (_, result) = current_position(
        &missing,
        complete::navigate_document(&position(&missing_request, missing_position)),
    );
    assert!(matches!(result, NavigationAnswer::Unbound));
    let (_, failure) = current_position_failure(
        &missing,
        complete::complete_document(&position(&missing_request, missing_position)),
    );
    let DocumentFailure::Compiler(failure) = failure else {
        panic!("a refused check has no settled completion candidates");
    };
    assert!(matches!(refusal(&failure), CompileRefusal::Check { .. }));

    let source = text("function partial using p(x: Boolean): Boolean pure {");
    let incomplete = open(&source);
    let incomplete_request = position_inputs(&incomplete, StageLimits::default(), &cancel);
    let (_, failure) = current_position_failure(
        &incomplete,
        complete::complete_document(&position(&incomplete_request, source.len())),
    );
    assert!(
        matches!(failure, DocumentFailure::NoCheckedView { diagnostics } if !diagnostics.is_empty())
    );

    let source = format!(
        "// λ\r\n{}",
        text("function f using p(x: Boolean): Boolean pure { x }")
    );
    let mut owner = open(&source);
    let bound = span_in(&source, "{ x }", "x").start;
    let full = position_inputs(&owner, StageLimits::default(), &cancel);
    let (binding, _) =
        current_position(&owner, complete::navigate_document(&position(&full, bound)));
    current_completion(&owner, complete::complete_document(&position(&full, bound)));
    let at_type = span_in(&source, "x: Boolean", "Boolean").start;
    let (_, empty) = current_completion(
        &owner,
        complete::complete_document(&position(&full, at_type)),
    );
    assert!(
        empty.is_empty(),
        "the admitted type namespace has no authored declarations"
    );
    for offered in [source.find('λ').unwrap() + 1, source.len() + 1] {
        let (requested, failure) = current_position_failure(
            &owner,
            complete::navigate_document(&position(&full, offered)),
        );
        assert_eq!(requested.source, binding.source);
        assert_eq!(requested.revision, binding.revision);
        assert_eq!(requested.profile, None);
        assert!(
            matches!(failure, DocumentFailure::InvalidPosition { byte_offset } if byte_offset == offered)
        );
    }

    for (setting, expected_cause) in [("output.projected_nodes", "node-count-exceeded")] {
        let limits = StageLimits::default().with_named(setting, 0).unwrap();
        let denied = position_inputs(&owner, limits, &cancel);
        for (requested, failure) in [
            current_position_failure(
                &owner,
                complete::navigate_document(&position(&denied, bound)),
            ),
            current_position_failure(
                &owner,
                complete::complete_document(&position(&denied, bound)),
            ),
        ] {
            assert_eq!(requested.source, binding.source);
            assert_eq!(requested.revision, binding.revision);
            assert_eq!(requested.profile, None);
            let DocumentFailure::OutputLimit { cause, region } = failure else {
                panic!("the authoring output owner must retain the original denial for {setting}");
            };
            let attempted = match &cause {
                OutputAdmissionFailure::ProjectedNodes {
                    limit: 0,
                    consumed: 0,
                    requested,
                } => *requested,
                _ => panic!("wrong output denial owner or counters: {cause:?}"),
            };
            assert!(attempted > 0);
            assert_eq!(region.source().authority(), "host");
            assert_eq!(region.source().identity(), "host:document");
            assert_eq!(region.start(), u64::try_from(bound).unwrap());
            assert_eq!(region.end(), region.start());
            assert_eq!(
                cause.catalog_code().to_string(),
                format!("stage_limit_exceeded/{expected_cause}")
            );
            let fields = cause.catalog_fields().unwrap();
            assert_eq!(fields["setting"], setting);
            assert_eq!(fields["bound"], "0");
            assert_eq!(fields["actual"], attempted.to_string());
        }
    }

    let stop = Cancel::new();
    let stopped = position_inputs(&owner, StageLimits::default(), &stop);
    stop.cancel(CancelCause::Requested);
    let (requested, failure) = current_position_failure(
        &owner,
        complete::complete_document(&position(&stopped, bound)),
    );
    assert_eq!(requested.source, binding.source);
    assert_eq!(requested.revision, binding.revision);
    assert_eq!(requested.profile, None);
    assert!(
        matches!(failure, DocumentFailure::Compiler(failure) if matches!(*failure, StageFailure::Cancelled(CancelCause::Requested)))
    );
    let denied = position_inputs(
        &owner,
        StageLimits::default()
            .with_named("output.projected_nodes", 0)
            .unwrap(),
        &cancel,
    );
    let late = complete::complete_document(&position(&denied, bound));
    let edit_request = request(&owner, PROFILE, catalog, StageLimits::default(), &cancel);
    let edit = edit(&mut owner, &edit_request, "{ x }", "{ true }", catalog);
    let refused_binding = PositionBinding {
        profile: None,
        ..binding
    };
    stale_position(
        owner.receive_position(late),
        &refused_binding,
        &edit.revision,
    );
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
