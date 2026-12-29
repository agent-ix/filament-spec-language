// SPDX-License-Identifier: AGPL-3.0-or-later
//! A compiled package the strict reader refuses settles the model-check
//! route with the reader's own typed refusal and that code's exit, never as
//! a runtime invariant (exit 30).

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use filament_exact::Cancel;
use fsl_analyze::analyze::{
    analyze, AnalyzeLimits, AnalyzeRefusal, AnalyzeRequest, DeadlineSupply, Engines,
    SourceProvision, SubjectBinding,
};
use fsl_foundation::diagnostic::{Code, StageFailure};
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::trace;

use crate::counter::{document, package, universe, CONTRACT};

/// The Counter unit selects the `test/counter` domain package, and a binding
/// whose `packages` leave that package out makes the strict reader refuse the
/// package it reads back with `missing_import`.
#[test]
#[trace("FR-286-AC-2", "TC-3199", "FR-286-AC-40")]
fn a_package_the_reader_refuses_settles_the_model_check_route_as_its_own_refusal() {
    let document = document(false);
    let checked = package(&document, CONTRACT);
    let mut documents = ModelDocuments::new(document);
    let initial = vec![documents.start("c0", &[("c", 0)])];
    let supplied = ModelPackageInput::new();
    let request = AnalyzeRequest {
        binding: SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &supplied,
            snapshots: &documents.snapshots,
            initial,
            universes: universe(&["c"]),
        },
        provision: SourceProvision::default(),
        items: Vec::new(),
        certification: Default::default(),
        invocation: None,
    };
    let failure = analyze(
        &checked,
        &request,
        &Engines::fsl().expect("they register"),
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    )
    .expect_err("the reader refuses the package");
    let StageFailure::Refused(AnalyzeRefusal::Package(refusal)) = failure else {
        panic!("wrong refusal: {failure:?}")
    };
    assert_eq!(refusal.code, Code::MissingImport);
    assert_eq!(refusal.identity.as_deref(), Some("test/counter"));
    assert!(
        refusal
            .pointer
            .as_deref()
            .is_some_and(|pointer| pointer.starts_with("/semantic_graph/nodes/")),
        "{refusal:?}"
    );
    let document = AnalyzeRefusal::Package(refusal).document();
    let schema: serde_json::Value =
        serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
    let schema = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .unwrap();
    let whole: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
    )
    .unwrap();
    assert!(schema.is_valid(&whole), "{whole}");
    assert_eq!(document.category().exit_code(), 20);
    let diagnostic = document.diagnostics().first().expect("one diagnostic");
    assert_eq!(diagnostic.code(), "missing_import");
    let wire = serde_json::to_value(diagnostic).unwrap();
    assert_eq!(wire["cause"], "missing-selection", "{wire}");
    assert_eq!(wire["selection"], "package-reference", "{wire}");
    assert_eq!(
        wire["hint"],
        "Supply the domain package or library that the package names, in the request's models or libraries member.",
        "{wire}"
    );
}

/// The document entry must reach the same native reader before spending a
/// normalization allowance or visiting an admitted operation.
#[test]
#[trace("FR-286-AC-40")]
fn missing_import_precedes_normalization_and_the_document_admission_callback() {
    use fsl_analyze::analyze::document::{
        resolve_items, with_admitted_analyze, AnalyzeDocumentError, AnalyzeRun, ItemSelection,
        Negotiate, ResolvedItem, SubjectSelection,
    };

    struct ObservedNegotiation(std::cell::Cell<usize>);
    impl Negotiate for ObservedNegotiation {
        fn negotiate(
            &mut self,
            item: &fsl_analyze::analyze::ClaimItem,
            candidates: &fsl_route::CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            self.0.set(self.0.get() + 1);
            crate::analyze_cli_support::Fr290
                .negotiate(item, candidates, _bounds, _storage, _cancel)
        }
    }

    for reductions in [false, true] {
        let document = document(false);
        let checked = crate::counter::bounded_package_with_clauses(
            &document,
            &[("Bounded", "", "always[0,3] holds(c.value <= 3)")],
        );
        let mut documents = ModelDocuments::new(document);
        let initial = vec![documents.start("c0", &[("c", 0)])];
        let supplied = ModelPackageInput::new();
        let engines = Engines::fsl().expect("the built-in engines register");
        let mut registry = fsl_route::Registry::new();
        for descriptor in engines.registrations() {
            registry
                .register(descriptor.clone())
                .expect("unique built-in backend");
        }
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        limits.subject.normalization.declaration_records = 0;
        let binding = SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &supplied,
            snapshots: &documents.snapshots,
            initial,
            universes: universe(&["c"]),
        };
        let selections: Vec<ItemSelection> = if reductions {
            vec![ItemSelection {
                claim: Some("Bounded".to_owned()),
                reductions: Some(serde_json::json!({"symmetry": "declared"})),
                ..ItemSelection::default()
            }]
        } else {
            Vec::new()
        };
        let items = resolve_items(
            &checked,
            &SubjectSelection::default(),
            Some(&selections),
            &registry,
            &[checked.checker_record().source().clone()],
            &binding,
            &limits,
            &mut crate::route::TestRoot::new().exec(),
        );
        if reductions {
            assert!(
                matches!(&items[..], [ResolvedItem::Claim(claim)] if matches!(
                    &claim.item.form,
                    Some(fsl_analyze::analyze::ItemForm::Temporal(form)) if form.pending_reductions.is_some()
                )),
                "the real temporal item reaches reduction admission"
            );
        }
        let cancel = Cancel::new();
        let mut negotiation = ObservedNegotiation(std::cell::Cell::new(0));
        let mut visited = false;
        let result = crate::analyze_cli_support::with_admitted_analyze_for_test(
            AnalyzeRun {
                source_observation: None,
                selections: &selections,
                package: &checked,
                binding,
                provision: SourceProvision::default(),
                items,
                engines: &engines,
                limits,
                certification: Default::default(),
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                invocation: None,
            },
            &registry,
            &mut negotiation,
            &cancel,
            |_| visited = true,
        );
        assert_eq!(
            negotiation.0.get(),
            0,
            "the native refusal precedes negotiation"
        );
        assert!(
            !visited,
            "the native read refused before operation admission"
        );
        let refusal = match result {
            Err(AnalyzeDocumentError::Refused(refused)) => match *refused {
                AnalyzeRefusal::Package(refusal) => refusal,
                other => panic!("the original native missing import must win: {other:?}"),
            },
            other => panic!("the original native missing import must win: {other:?}"),
        };
        assert_eq!(refusal.code, Code::MissingImport);
        assert_eq!(refusal.identity.as_deref(), Some("test/counter"));
        assert!(
            refusal
                .pointer
                .as_deref()
                .is_some_and(|pointer| pointer.starts_with("/semantic_graph/nodes/")),
            "{refusal:?}"
        );
        let document = AnalyzeRefusal::Package(refusal).document();
        assert_eq!(document.category().exit_code(), 20);
        let diagnostic =
            serde_json::to_value(document.diagnostics().first().expect("one diagnostic")).unwrap();
        assert_eq!(diagnostic["cause"], "missing-selection", "{diagnostic}");
        assert_eq!(diagnostic["selection"], "package-reference", "{diagnostic}");
    }
}

/// The graph a request reader resolves a document-held id against comes from
/// the same strict read: a package the reader refuses is that refusal, with
/// its own code, and never a resource limit.
#[test]
#[trace("TC-2700", "FR-960-AC-9")]
fn the_document_graph_of_a_package_the_reader_refuses_is_the_readers_refusal() {
    let document = document(false);
    let checked = package(&document, CONTRACT);
    let refusal = fsl_analyze::analyze::DocumentGraphs::of_package(
        &checked,
        &ModelPackageInput::new(),
        AnalyzeLimits::published(DeadlineSupply::Unbounded)
            .subject
            .emit,
        AnalyzeLimits::published(DeadlineSupply::Unbounded).read,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &Cancel::new(),
    )
    .expect_err("the reader refuses the package");
    let AnalyzeRefusal::Package(refusal) = refusal else {
        panic!("wrong refusal: {refusal:?}")
    };
    assert_eq!(refusal.code, Code::MissingImport);
}
