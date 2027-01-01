// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-281 (TC-762, TC-763) and FR-280-AC-1 (TC-761): the `analyze`
//! operation over the layer-A engines it has item adapters for, EN-1 and
//! EN-4. Every verdict comes from the engine's own run, certificate checker
//! and counterexample replay; no test hands `analyze` a verdict.
//!
//! FR-281-AC-2 and AC-6 over a real authored clause are in `clause_item.rs`.
//! The deadlock case here is TC-762 step 2's refuted item.
//!
//! EN-5's FR-281-AC-1 and AC-6 items are in `exact_probabilistic_item.rs`.
//! Not covered: the EN-5 half of FR-281-AC-3 (EN-1 runs it here). Not covered:
//! FR-281-AC-7's replay of the undefined value through a real authored
//! clause (the replay exists, QSL-1096, but the test supplies the replay
//! result by hand); its settlement from a replay result that reproduces the
//! undefined value is.

use crate::counter::CounterStarts as _;
use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_exact::{Cancel, CancelCause, Undefined};
use filament_semantic_value::catalog::Category;
use fsl_analyze::analyze::{
    analyze as analyze_request, analyze_items, model_item, Aggregate, AggregateGap,
    AnalysisSettlement, AnalyzeItem, AnalyzeLimits, AnalyzeRefusal, AnalyzeRequest, ClaimItem,
    DeadlineSupply, DispositionKind, Engine, Engines, ItemForm, ItemOptions, NegotiatedItem,
    Payload, ProbabilisticItem, ProbabilisticLimits,
};
use fsl_eval::simulation::ExplorationLimits;
use fsl_eval::temporal::UndefinedCause;
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    settle_model_check, CertificateRule, Certification, CounterexampleKind, IncompleteCause,
    InconclusiveCause, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome, ModelTraceObservation,
    ModelTraceValue, ProofBasis, RunStats, TemporalCounterexample, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureContext};
use fsl_route::{request::ExtentClassification, routing::RouteDisposition};
use fsl_route::{Candidate, EvidenceKind, ManifestMembers, Mode, ProviderOrigin};
use fsl_semantics::check::capability_wire;
use fsl_semantics::model::observation::AdmissionFailure;
use ix_trace_rs::trace;

use crate::closure_certificate::world;
use crate::counter::{clause_text, CONTRACT};
use crate::derived_request_support::{counter_body, derived_deadlock};
use crate::model_settle_support::{case, kernel_case, replay};
use crate::provider_test_support::CountingUnknownProvider;
use crate::route::TestRoot;

fn index(at: usize) -> RequestIndex {
    RequestIndex::new(at)
}

/// The published limits with generous value limits.
fn unmetered_limits() -> AnalyzeLimits {
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    limits.value = crate::prob_world::UNLIMITED;
    limits
}

fn en1() -> Engines {
    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
        .expect("one engine");
    engines
}

fn only(
    mut records: Vec<fsl_analyze::analyze::AnalyzeRecord>,
) -> fsl_analyze::analyze::AnalyzeRecord {
    assert_eq!(records.len(), 1);
    records.remove(0)
}

fn value(record: &fsl_analyze::analyze::AnalyzeRecord) -> &TerminalValue {
    record.terminal().expect("a terminal record").value()
}

fn assert_same_measured_record(
    actual: &fsl_replay::TerminalRecord,
    expected: &fsl_replay::TerminalRecord,
    bounds: &filament_exact::Bounds,
) {
    assert_eq!(actual.request_index(), expected.request_index());
    assert_eq!(
        actual.protocol_analysis_key(),
        expected.protocol_analysis_key()
    );
    assert!(
        actual.protocol_analysis_root().is_none() && expected.protocol_analysis_root().is_none()
    );
    assert!(actual.exact_certificate().is_none() && expected.exact_certificate().is_none());
    assert_eq!(
        actual.exact_certificate_document(),
        expected.exact_certificate_document()
    );
    assert_eq!(
        actual.exact_counterpart_document(),
        expected.exact_counterpart_document()
    );
    assert_eq!(actual.warning_copy_bytes(), expected.warning_copy_bytes());
    assert_eq!(
        actual.verdict_cancellation(),
        expected.verdict_cancellation()
    );
    assert_eq!(
        actual.replay_result().is_some(),
        expected.replay_result().is_some()
    );
    assert_eq!(
        actual.settled_by_disposition(),
        expected.settled_by_disposition()
    );
    assert_eq!(actual.disposition_detail(), expected.disposition_detail());
    let actual_terminal = actual;
    let expected_terminal = expected;
    assert_eq!(actual_terminal.backend(), expected_terminal.backend());
    assert_eq!(actual_terminal.diagnostic(), expected_terminal.diagnostic());
    assert_eq!(
        actual_terminal.diagnostic_detail(),
        expected_terminal.diagnostic_detail()
    );
    assert_eq!(
        actual_terminal.load_buffering_diagnostics().is_some(),
        expected_terminal.load_buffering_diagnostics().is_some()
    );
    let actual_warnings: Vec<_> = actual_terminal.warnings().collect();
    let expected_warnings: Vec<_> = expected_terminal.warnings().collect();
    assert_eq!(actual_warnings.len(), expected_warnings.len());
    for (actual, expected) in actual_warnings.iter().zip(&expected_warnings) {
        assert!(actual.equal_using(expected, bounds).unwrap());
    }
    let (TerminalValue::Measured(actual), TerminalValue::Measured(expected)) =
        (actual_terminal.value(), expected_terminal.value())
    else {
        panic!("both records must carry measured values");
    };
    assert_eq!(actual, expected);
}

fn assert_same_limited_value(
    actual: &fsl_replay::TerminalRecord,
    expected: &fsl_replay::TerminalRecord,
) {
    assert_eq!(actual.request_index(), expected.request_index());
    assert_eq!(actual.warning_copy_bytes(), expected.warning_copy_bytes());
    assert_eq!(
        actual.verdict_cancellation(),
        expected.verdict_cancellation()
    );
    assert_eq!(
        actual.settled_by_disposition(),
        expected.settled_by_disposition()
    );
    assert_eq!(actual.disposition_detail(), expected.disposition_detail());
    assert_eq!(actual.backend(), expected.backend());
    let (
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop: actual_stop }),
        TerminalValue::Incomplete(IncompleteCause::Stopped {
            stop: expected_stop,
        }),
    ) = (actual.value(), expected.value())
    else {
        panic!("both records must carry an incomplete limit result");
    };
    assert_eq!(actual_stop.setting, expected_stop.setting);
    assert_eq!(actual_stop.bound, expected_stop.bound);
    assert_eq!(actual_stop.needed, expected_stop.needed);
}

/// TC-762 step 2 for EN-1's deadlock-freedom item, which the Counter subject
/// breaks at its last state: the item settles `refuted`, the record carries
/// the counterexample, and `replay` reproduces it. FR-281-AC-2 stays open
/// (see the module header).
#[trace("TC-762")]
#[test]
fn a_broken_item_settles_refuted_and_its_counterexample_replays() {
    let case = case(&counter_body(""), &[0]);
    let record = only({
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::new();
        analyze_items(
            &en1(),
            vec![derived_deadlock(case.model_item())],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    });
    assert!(matches!(value(&record), TerminalValue::Refuted));
    let terminal = record.terminal().expect("a terminal record");
    assert_eq!(terminal.backend().map(BackendId::as_str), Some("en-1"));
    assert_eq!(terminal.value().category(), Category::Violation);
    let counterexample = record
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample())
        .expect("the record carries the counterexample");
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    let replayed = replay(&case, counterexample, &filament_exact::Cancel::new())
        .expect("the counterexample replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                ..
            }
        ),
        "{:?}",
        replayed.settlement()
    );
}

/// FR-281-AC-3 (TC-762 step 3), with EN-1 for the item an engine proves: a
/// request of three items, one whose claim kind no engine advertises, one
/// EN-1 proves and one it refutes, returns three records in request order,
/// the first `unsupported` with a cause naming the claim kind.
#[trace("TC-762", "FR-281-AC-3", "FR-281-AC-9")]
#[test]
fn three_items_give_three_records_the_first_unsupported_naming_its_kind() {
    let world = world("", &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let broken = case(&counter_body(""), &[0]);
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("the layer-A manifests register"),
            vec![
                AnalyzeItem::unadapted(
                    index(0),
                    Capability::Monitorability,
                    Some(DeclarationFamily::Protocol),
                ),
                derived_deadlock(broken.model_item()),
                model_item(
                    index(2),
                    invariant.model_item(&world, ModelCheckLimits::default()),
                )
                .expect("a clause run"),
            ],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(
        records.iter().map(|r| r.request_index).collect::<Vec<_>>(),
        [index(0), index(1), index(2)]
    );
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(unsupported) = &records[0].settlement
    else {
        panic!("expected a disposition: {:?}", records[0].settlement);
    };
    assert_eq!(unsupported.kind, DispositionKind::Unsupported);
    assert_eq!(unsupported.backend, None);
    let diagnostic = unsupported.diagnostic.as_ref().expect("a diagnostic");
    assert_eq!(
        diagnostic.code.to_string(),
        "unsupported_projection/unsupported-requested-capability"
    );
    assert_eq!(
        diagnostic.payload,
        Payload::Kind(Capability::Monitorability)
    );
    assert!(matches!(value(&records[1]), TerminalValue::Refuted));
    assert!(matches!(
        value(&records[2]),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    ));
}

/// FR-281-AC-9: the analyze route refuses an undeclared population before
/// settling any of the three request items.
#[trace("TC-762", "FR-281-AC-9")]
#[test]
fn analyze_refuses_an_undeclared_population_before_running_items() {
    let document = crate::counter::document(false);
    let source = crate::counter::unit_text("");
    let package = crate::counter::package_with_mode(
        &document,
        "",
        filament_semantic_value::checking::CheckMode::Linked,
    );
    let mut documents = crate::shared_world::ModelDocuments::new(document);
    let initial = documents.start("binding", &[("c", 0)]);
    let subject = crate::counter::subject(&package, &documents, vec![initial.clone()], &["c"]);
    let mut binding = fsl_analyze::analyze::SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &documents.packages,
        snapshots: &documents.snapshots,
        initial: vec![initial],
        universes: subject.simulation.universes,
    };
    binding.universes[0]
        .population
        .node
        .push_str("/UndeclaredPopulation");
    let backend = Candidate::new(BackendId::new("fsl.test-binding"));
    let domains = [fsl_foundation::bound::DomainKind::Integer.to_wire()];
    let descriptor = fsl_route::descriptor_from_manifest(
        backend.clone(),
        ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [
            (
                Some(capability_wire(Capability::ValueValidity)),
                Some(Mode::Bounded.to_wire()),
            ),
            (
                Some(capability_wire(Capability::ValueValidity)),
                Some(Mode::Unbounded.to_wire()),
            ),
        ],
        ManifestMembers {
            domains: Some(&domains),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the counting provider has a valid descriptor");
    let provider = CountingUnknownProvider::new();
    let mut engines = Engines::default();
    engines
        .with(
            Engine::external(
                descriptor,
                fsl_analyze::analyze::BackendTool::new("binding-test", "1")
                    .expect("a tool identity"),
                Box::new(provider.clone()),
            )
            .expect("the counting provider registers"),
        )
        .expect("one engine");
    let claim = filament_semantic_value::provenance::OccurrenceKey::generated(
        package
            .checker_record()
            .semantic_graph()
            .nodes()
            .next()
            .expect("the unit has a checked node")
            .key(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the generated occurrence fits fixture bounds");
    let items = (0..3)
        .map(|request_index| NegotiatedItem {
            item: ClaimItem {
                request_index: index(request_index),
                claim: claim.clone(),
                kind: Capability::ValueValidity,
                extent: ExtentClassification::Bounded,
                backend: Some(backend.id().clone()),
                candidates: vec![backend.clone()],
                options: ItemOptions::default(),
                form: None,
            },
            disposition: RouteDisposition::Supported(backend.clone()),
            diagnostic: None,
        })
        .collect();
    let request = AnalyzeRequest {
        binding,
        provision: fsl_analyze::analyze::SourceProvision::single(
            package.checker_record().source(),
            source.as_bytes(),
        ),
        items,
        certification: Default::default(),
        invocation: None,
    };

    let result = analyze_request(
        &package,
        &request,
        &engines,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &Cancel::new(),
    );
    let record = match result {
        Err(StageFailure::Refused(AnalyzeRefusal::Binding(AdmissionFailure::Refused(record)))) => {
            record
        }
        other => panic!("the route refuses the invalid binding: {other:?}"),
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "wrong-role-mapping");
    assert_eq!(provider.calls(), 0, "no engine starts");
}

/// FR-281-AC-4 (TC-763 steps 1 and 2), over EN-1: the invariant item proves
/// and its closure certificate is accepted (`certified`); offered a
/// certificate request for another item, the core checker rejects the
/// certificate and the item settles `inconclusive` with `CertificateRejected`.
#[trace("TC-763", "FR-281-AC-4")]
#[test]
fn a_rejected_certificate_is_inconclusive_and_an_accepted_one_certified() {
    let world = world(CONTRACT, &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let run = |item| {
        only({
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let root = TestRoot::new();
            analyze_items(
                &en1(),
                vec![model_item(index(0), item).expect("a clause run")],
                root.bounds().cancel(),
                &root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        })
    };
    let accepted = run(invariant.model_item(&world, ModelCheckLimits::default()));
    assert!(matches!(
        value(&accepted),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    ));

    let mut foreign = invariant.model_item(&world, ModelCheckLimits::default());
    foreign.certificate = Some(
        invariant.request_with(&world, fsl_replay::CheckItem::DeadlockFreedom),
    );
    let rejected = run(foreign);
    assert!(
        matches!(
            value(&rejected),
            TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected {
                rule: CertificateRule::ShapeMismatch,
                ..
            })
        ),
        "{:?}",
        value(&rejected)
    );
}

/// FR-281-AC-4 (TC-763 step 2): a proof from an engine whose result no core
/// checker covers settles `proved`, category success, `uncertified`, naming
/// that engine. EN-1 under partial-order reduction is such an engine: a
/// reduced graph has no core checker (ADR-021 RV-1, FR-160), so its proof
/// carries no certificate to check. The same item unreduced settles
/// `certified`, so the label comes from the missing checker and not from the
/// engine.
#[trace("TC-763", "FR-281-AC-4")]
#[test]
fn a_proof_with_no_core_checker_settles_proved_uncertified_naming_its_engine() {
    let world = world(CONTRACT, &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let run = |reduced: bool| {
        let mut item = invariant.model_item(&world, ModelCheckLimits::default());
        item.request.reductions.partial_order = reduced;
        only({
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            let root = TestRoot::new();
            analyze_items(
                &en1(),
                vec![model_item(index(0), item).expect("a clause run")],
                root.bounds().cancel(),
                &root.exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        })
    };
    let reduced = run(true);
    let TerminalValue::Proved {
        basis: ProofBasis::Reduced { .. },
        certification,
    } = value(&reduced)
    else {
        panic!("expected a reduced proof: {:?}", value(&reduced));
    };
    assert_eq!(*certification, Certification::Uncertified);
    let terminal = reduced.terminal().expect("a terminal record");
    assert_eq!(terminal.value().category(), Category::Success);
    assert_eq!(terminal.backend().map(BackendId::as_str), Some("en-1"));
    assert!(matches!(
        value(&run(false)),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        }
    ));
}

/// FR-281-AC-5 (TC-763 step 3), over EN-1's refuted deadlock item: a
/// counterexample the real replay does not reproduce (its prefix truncated)
/// settles `inconclusive` with `replay_parity`; the unaltered one settles
/// `refuted`.
#[trace("TC-763", "FR-281-AC-5")]
#[test]
fn a_counterexample_settles_refuted_only_when_replay_reproduces_it() {
    let case = case(&counter_body(""), &[0]);
    let run = |alter: fn(&mut TemporalCounterexample)| {
        let mut payload = crate::model_settle_support::counterexample(&case);
        alter(&mut payload);
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = crate::route::TestRoot::new();
        settle_model_check(
            ModelCheckOutcome::Violated {
                counterexample: Box::new(payload),
                stats: case.outcome.stats(),
            },
            fsl_replay::ModelSettlementRequest {
                certificate: &case.request(),
                limits: &ModelCheckLimits::default(),
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                reading: None,
                replay: Ok(case.replay_data()),
            },
            &mut output_admission,
            &mut root.exec(),
        )
        .expect("the declared analysis output allowance admits this request")
    };

    assert!(matches!(
        run(|payload| {
            payload.prefix.pop();
        })
        .value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(_))
    ));
    assert!(matches!(run(|_| {}).value(), TerminalValue::Refuted));
}

/// FR-281-AC-6 (TC-763 step 4), over EN-1: the proved item with its
/// engine's state budget set to 1 settles `incomplete` with the state-budget
/// cause. A cancelled handle settles each routed item `incomplete`, keeping
/// the cancellation cause.
#[trace("TC-763", "FR-281-AC-6")]
#[test]
fn a_state_budget_of_one_and_a_cancelled_handle_settle_incomplete() {
    let world = world("", &[("c", 0)]);
    let invariant = world.invariant("always holds(c.value <= 3)", |v| Some(v <= 3));
    let limits = ModelCheckLimits {
        limits: ExplorationLimits {
            max_states: 1,
            ..ExplorationLimits::default()
        },
        ..ModelCheckLimits::default()
    };
    let record = only({
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::new();
        analyze_items(
            &en1(),
            vec![model_item(index(0), invariant.model_item(&world, limits)).expect("a clause run")],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    });
    assert!(matches!(
        value(&record),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                && stop.bound == Some(1)
                && stop.needed.is_none()
    ));

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::with_cancel(&cancel);
        analyze_items(
            &en1(),
            vec![model_item(
                index(0),
                invariant.model_item(&world, ModelCheckLimits::default()),
            )
            .expect("a clause run")],
            &cancel,
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert!(matches!(
        value(&records[0]),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

/// FR-281-AC-7: an authored precondition's division by zero is independently
/// reproduced and written as a refutation with its actual location and cause.
#[trace("TC-763", "FR-281-AC-7")]
#[test]
fn an_undefined_claim_evaluation_settles_refuted_with_the_undefined_cause() {
    const GUARD: &str = "pre CanInc using v on M::Counter::inc { q(2 - self.value) >= 0 }\n\
        post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";
    let body = format!(
        "{GUARD}{}",
        clause_text("Bounded", "", "always holds(c.value <= 3)")
    );
    let case = kernel_case(
        &body,
        "function q using v(x: Integer): Integer pure { 6 mod x }\n",
        &[2],
    );
    let counterexample = crate::model_settle_support::counterexample(&case);
    let last = counterexample.prefix.len() as u64;
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("the native precondition evaluation is undefined: {counterexample:?}");
    };
    assert_eq!(
        evaluation.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let settled = settle_model_check(
        ModelCheckOutcome::Violated {
            counterexample: Box::new(
                counterexample
                    .copy_within(fixture_bounds(), fixture_storage())
                    .expect("a bounded counterexample copy"),
            ),
            stats: RunStats::default(),
        },
        fsl_replay::ModelSettlementRequest {
            certificate: &case.request(),
            limits: &ModelCheckLimits::default(),
            clocks: fsl_replay::SettlementClockSelection::RetainedNative,
            reading: None,
            replay: Ok(case.replay_data()),
        },
        &mut output_admission,
        &mut root.exec(),
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(settled.value(), TerminalValue::Refuted));
    // The undefined counterexample rides the record `analyze` settles for an
    // EN-1 item whose run violated it and whose replay reproduced it.
    let mut record = only({
        let root = TestRoot::new();
        analyze_items(
            &en1(),
            vec![derived_deadlock(case.model_item())],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    });
    assert!(matches!(value(&record), TerminalValue::Refuted));
    let (node, origin, _) = case
        .checked()
        .checker_record()
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("fixture occurrences admitted")
        .next()
        .expect("the package holds an occurrence");
    record.claim = Some(filament_semantic_value::provenance::OccurrenceKey::new(
        node, origin,
    ));
    let item = record
        .outcome_item(case.checked(), &root.exec(), &mut output_admission)
        .expect("an item")
        .expect("the counterexample is spelled");
    assert_eq!(item.category(), Category::Violation);
    let written = serde_json::to_value(&item).expect("writes");
    assert_eq!(written["result"], "refuted");
    assert_eq!(written["category"], "violation");
    assert_eq!(written["cause"]["kind"], "undefined-evaluation");
    assert_eq!(written["cause"]["cause"], "division-by-zero");
    assert!(
        written["cause"]["where"]
            .as_str()
            .is_some_and(|at| at.starts_with(&format!("position {last}, state "))),
        "{written}"
    );
    assert!(!written.to_string().contains("\"undefined\""));
}

/// FR-281-AC-25 (TC-763 step 11): an undefined evaluation at the successor
/// state names both that position and the guarded transition. The item is
/// refuted and its serialized outcome uses the undefined-evaluation cause,
/// never an `undefined` result label.
#[trace("TC-763", "FR-281-AC-25")]
#[test]
fn an_undefined_step_evaluation_settles_refuted_with_its_successor_and_transition() {
    const UNDEFINED_STEP_GUARD: &str = "pre CanInc using v on M::Counter::inc { q(2 - self.value) >= 0 }\n\
                                         post Inc using v on M::Counter::inc { self.value - pre(self.value) = 1 }\n";
    const DIVIDE: &str = "function q using v(x: Integer): Integer pure { 6 mod x }\n";
    let body = format!(
        "{UNDEFINED_STEP_GUARD}{}",
        clause_text("Bounded", "", "always holds(c.value <= 3)")
    );
    let case = kernel_case(&body, DIVIDE, &[0]);
    let expected = crate::model_settle_support::counterexample(&case);
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &expected.kind else {
        panic!("the precondition is undefined at its successor: {expected:?}");
    };
    assert_eq!(evaluation.site.position, 2);
    assert!(evaluation.site.transition.is_some());

    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let mut record = only({
        let root = TestRoot::new();
        analyze_items(
            &en1(),
            vec![derived_deadlock(case.model_item())],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    });
    assert!(matches!(value(&record), TerminalValue::Refuted));
    let counterexample = record
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample())
        .expect("the record carries the counterexample");
    assert_eq!(counterexample.kind, expected.kind);
    let (node, origin, _) = case
        .checked()
        .checker_record()
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("fixture occurrences admitted")
        .next()
        .expect("the package holds an occurrence");
    record.claim = Some(filament_semantic_value::provenance::OccurrenceKey::new(
        node, origin,
    ));

    let item = record
        .outcome_item(
            case.checked(),
            &TestRoot::new().exec(),
            &mut output_admission,
        )
        .expect("an item")
        .expect("the counterexample is spelled");
    assert_eq!(item.category(), Category::Violation);
    let written = serde_json::to_value(&item).expect("writes");
    assert_eq!(written["result"], "refuted");
    assert_eq!(written["cause"]["kind"], "undefined-evaluation");
    let where_ = written["cause"]["where"]
        .as_str()
        .expect("the undefined cause identifies its location");
    assert!(where_.starts_with("position 2, state "), "{written}");
    assert!(
        written["counterexample"]["kind"]["where"]["transition"].is_object(),
        "{written}"
    );
    assert_eq!(written["cause"]["cause"], "division-by-zero");
    assert!(!written.to_string().contains("\"undefined\""));
}

/// FR-280-AC-1 (TC-761 step 1) for EN-1: its manifest converts into a
/// descriptor advertising exactly the claim kinds it settles,
/// `temporal-satisfaction` in both extent modes and, for an `invariant`
/// state clause over a model subject, `operation-contract` in the same
/// modes (FR-489, FR-625-AC-4).
#[trace("TC-761", "FR-280-AC-1")]
#[trace("TC-1585", "FR-625-AC-4")]
#[test]
fn en1_advertises_exactly_its_temporal_and_invariant_pairs() {
    use fsl_analyze::model_check::manifest;
    let descriptor =
        manifest::descriptor(ProviderOrigin::Linked).expect("EN-1's own manifest is admitted");
    assert_eq!(descriptor.id().as_str(), manifest::BACKEND_ID);
    let advertised = descriptor.advertises().collect::<Vec<_>>();
    assert_eq!(advertised.len(), 4);
    assert!(advertised.contains(&(Capability::TemporalSatisfaction, Mode::Bounded)));
    assert!(advertised.contains(&(Capability::TemporalSatisfaction, Mode::Unbounded)));
    assert!(advertised.contains(&(Capability::OperationContract, Mode::Bounded)));
    assert!(advertised.contains(&(Capability::OperationContract, Mode::Unbounded)));
}

/// FR-226-AC-2 (TC-671 step 2): EN-1's registered provider manifest
/// descriptor carries `memory_models` `sc`, `tso` and `ra`.
#[trace("TC-671", "FR-226-AC-2")]
#[test]
fn en1_advertises_the_memory_models_sc_tso_and_ra() {
    use filament_semantic_value::memory::MemoryModelName::{Ra, Sc, Tso};
    use fsl_analyze::model_check::manifest;
    let descriptor =
        manifest::descriptor(ProviderOrigin::Linked).expect("EN-1's own manifest is admitted");
    assert_eq!(
        descriptor.memory_models(),
        &std::collections::BTreeSet::from([Sc, Tso, Ra])
    );
}

fn service_request<'w>(
    world: &'w crate::prob_world::World,
) -> fsl_analyze::statistical::StatisticalRequest<'w> {
    fsl_analyze::statistical::StatisticalRequest {
        workers: 1,
        audit_samples: None,
        subject: world.subject(),
        claim: world.claim("Two"),
        method: fsl_replay::statistical::StatisticalMethod::Okamoto,
        seed: 7,
        sampler: filament_semantic_value::selection::DefinitionRef::new(
            "agent-ix",
            "filament.simulation.sampler/v1",
        )
        .expect("a valid DefinitionRef"),
        limits: fsl_replay::statistical::StatisticalLimits::default(),
        max_witnesses: 3,
        symmetry: Vec::new(),
        timed_sampling: fsl_replay::statistical::TimedSampling::default(),
    }
}

pub(crate) fn routed_service_item(world: &crate::prob_world::World) -> NegotiatedItem {
    let request = service_request(world);
    let candidate = Candidate::new(BackendId::new("en-4"));
    NegotiatedItem {
        item: ClaimItem {
            request_index: index(0),
            claim: request
                .claim
                .claim()
                .occurrence()
                .expect("authored claim")
                .clone(),
            kind: Capability::ProbabilisticSatisfaction,
            extent: ExtentClassification::Unbounded {
                finite_bound_available: true,
            },
            backend: Some(BackendId::new("en-4")),
            candidates: vec![candidate.clone()],
            options: ItemOptions {
                required: false,
                ..ItemOptions::default()
            },
            form: Some(ItemForm::Probabilistic(ProbabilisticItem {
                evidence: EvidenceKind::Statistical,
                method: Some(request.method),
                seed: Some(request.seed),
                sampler: Some(request.sampler),
                limits: ProbabilisticLimits::Statistical(request.limits),
                max_witnesses: Some(request.max_witnesses),
                workers: None,
                audit_samples: None,
                symmetry: request.symmetry,
                timed_sampling: Some(request.timed_sampling),
            })),
        },
        disposition: RouteDisposition::Supported(candidate),
        diagnostic: None,
    }
}

fn routed_service_items(world: &crate::prob_world::World, count: usize) -> Vec<NegotiatedItem> {
    (0..count)
        .map(|request_index| {
            let mut item = routed_service_item(world);
            item.item.request_index = index(request_index);
            item
        })
        .collect()
}

fn run_service_with_checkpoint(
    world: &crate::prob_world::World,
    items: Vec<NegotiatedItem>,
    limits: &AnalyzeLimits,
    stop_at_second: Option<CancelCause>,
) -> Vec<fsl_replay::TerminalRecord> {
    settle_service_with_checkpoint(world, items, Vec::new(), limits, stop_at_second).records
}

fn settle_service_with_checkpoint(
    world: &crate::prob_world::World,
    items: Vec<NegotiatedItem>,
    simulations: Vec<fsl_analyze::analyze::SimulationItem>,
    limits: &AnalyzeLimits,
    stop_at_second: Option<CancelCause>,
) -> fsl_analyze::analyze::document::SettledRun {
    use fsl_analyze::analyze::document::{
        settle_run_with_checkpoint, AnalyzeRun, ResolvedClaim, ResolvedItem, SubjectSelection,
    };
    let engines = Engines::fsl().expect("they register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let binding = world.binding();
    let subject = SubjectSelection::default_over(binding.snapshots);
    let items = items
        .into_iter()
        .map(|routed| {
            let candidates = registry.candidates_for_evidence(
                routed.item.kind,
                &fsl_route::ItemEvidence::Kind(EvidenceKind::Statistical),
                routed.item.backend.as_ref(),
            );
            ResolvedItem::Claim(Box::new(ResolvedClaim {
                item: routed.item,
                claim_name: "Two".to_owned(),
                candidates,
                subject: subject.clone(),
                unrouted: false,
            }))
        })
        .chain(
            simulations
                .into_iter()
                .map(|item| ResolvedItem::Simulation(Box::new(item))),
        )
        .collect();
    let fixture = FixtureContext::new();
    let cancel = fixture.bounds().cancel();
    crate::analyze_cli_support::settle_run_with_checkpoint_for_test(
        AnalyzeRun {
            package: &world.package,
            binding,
            provision: world.extra.provision.clone(),
            items,
            engines: &engines,
            limits: *limits,
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
            source_observation: None,
            selections: &[],
        },
        &mut crate::analyze_cli_support::Fr290,
        cancel,
        fsl_replay::Operation::Analyze,
        &|request_index| {
            if request_index == index(1) {
                if let Some(cause) = stop_at_second {
                    cancel.cancel(cause);
                }
            }
            cancel.tripped()
        },
    )
    .expect("the service analysis settles")
}

/// FR-276-AC-4: a handle cancelled while the second claim is due keeps the
/// first claim's settled rejection and its witnesses, settles the open items
/// `incomplete`, and writes a document holding all three, the simulation
/// after them included.
#[trace("TC-757", "FR-276-AC-4")]
#[test]
fn an_interrupt_before_a_simulation_keeps_the_settled_claim() {
    use crate::prob_world::{self, World};
    use fsl_analyze::analyze::{SimulationItem, SimulationMode, SimulationSelection};
    use fsl_replay::statistical::Decision;

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let simulation = SimulationItem {
        index: index(2),
        settings: SimulationSelection {
            mode: SimulationMode::Sample,
            seed: Some(7),
            samples: None,
            max_steps: std::num::NonZeroU64::new(4),
            max_states: None,
            max_state_key_bytes: None,
        },
        subject: None,
    };

    let run = settle_service_with_checkpoint(
        &world,
        routed_service_items(&world, 2),
        vec![simulation],
        &unmetered_limits(),
        Some(CancelCause::Requested),
    );

    assert!(matches!(
        run.records[0].value(),
        TerminalValue::Measured(verdict) if verdict.decision == Decision::Rejected
    ));
    assert!(matches!(
        run.records[1].value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
    assert_eq!(
        run.items
            .iter()
            .map(|item| item["request_index"].as_u64())
            .collect::<Vec<_>>(),
        [Some(0), Some(1), Some(2)]
    );
}

/// FR-276-AC-4: a handle cancelled while the third item is negotiating keeps
/// the two records settled before it, one settled at resolution and one by
/// negotiation, and settles the third `incomplete`.
#[trace("TC-757", "FR-276-AC-4")]
#[test]
fn an_interrupt_during_negotiation_keeps_the_settled_records() {
    use crate::prob_world::{self, World};
    use fsl_analyze::analyze::document::{
        AnalyzeRun, Negotiate, ResolvedClaim, ResolvedItem, SubjectSelection,
    };
    use fsl_analyze::analyze::DispositionDiagnostic;

    /// Negotiates the first item and cancels the run at the next.
    struct CancelAtSecond(usize);

    impl Negotiate for CancelAtSecond {
        fn negotiate(
            &mut self,
            item: &ClaimItem,
            candidates: &fsl_route::CandidateOutcome,
            bounds: &filament_exact::Bounds,
            storage: &filament_exact::StorageBudget,
            cancel: &Cancel,
        ) -> Result<(RouteDisposition, Option<DispositionDiagnostic>), filament_exact::Stop>
        {
            self.0 += 1;
            if self.0 == 1 {
                return crate::analyze_cli_support::Fr290
                    .negotiate(item, candidates, bounds, storage, cancel);
            }
            cancel.cancel(CancelCause::Requested);
            Err(filament_exact::Stop::Cancelled {
                cause: CancelCause::Requested,
            })
        }
    }

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let engines = Engines::fsl().expect("they register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let binding = world.binding();
    let subject = SubjectSelection::default_over(binding.snapshots);
    let mut items = vec![ResolvedItem::Settled {
        claim_name: Some("Missing".to_owned()),
        scoped: false,
        record: Box::new(fsl_replay::TerminalRecord::disposition_unsupported(
            index(0),
            filament_semantic_value::catalog::CatalogCode::new(
                "unsupported_construct",
                "not-yet-implemented",
            ),
            serde_json::Map::new(),
        )),
    }];
    // The first claim has no in-process route, so negotiation settles it.
    items.extend(
        routed_service_items(&world, 3)
            .into_iter()
            .skip(1)
            .enumerate()
            .map(|(position, routed)| {
                let candidates = registry.candidates_for_evidence(
                    routed.item.kind,
                    &fsl_route::ItemEvidence::Kind(EvidenceKind::Statistical),
                    routed.item.backend.as_ref(),
                );
                ResolvedItem::Claim(Box::new(ResolvedClaim {
                    item: routed.item,
                    claim_name: "Two".to_owned(),
                    candidates,
                    subject: subject.clone(),
                    unrouted: position == 0,
                }))
            }),
    );
    let fixture = FixtureContext::new();

    let run = crate::analyze_cli_support::settle_run_with_checkpoint_for_test(
        AnalyzeRun {
            package: &world.package,
            binding,
            provision: world.extra.provision.clone(),
            items,
            engines: &engines,
            limits: unmetered_limits(),
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
            source_observation: None,
            selections: &[],
        },
        &mut CancelAtSecond(0),
        fixture.bounds().cancel(),
        fsl_replay::Operation::Analyze,
        &|_| None,
    )
    .expect("the interrupted negotiation settles");

    assert!(matches!(
        run.records[0].value(),
        TerminalValue::Unsupported(_)
    ));
    assert!(matches!(
        run.records[1].value(),
        TerminalValue::Unsupported(_)
    ));
    assert!(matches!(
        run.records[2].value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

/// The `analyze` half of FR-280-AC-5 (TC-761 step 4); FR-280-AC-2 stays
/// open for EN-1, which has no provider entry yet: over
/// `Service`, whose checked package S4 emits, the record `analyze`
/// settles for the `2 ms` claim (EN-4, `statistical`, Okamoto, seed 7,
/// `max_witnesses` 3) is `measured` and rejected with its three witnesses,
/// and equals the record the provider entry returns for the same item,
/// package, binding and limits. Both reach one `check_statistical` and one
/// settlement; the witnesses replay `Reproduced` in
/// `statistical_witness_replay`.
#[trace("TC-761", "FR-280-AC-5")]
#[trace("FR-185-AC-7")]
#[test]
fn analyze_and_the_provider_entry_settle_one_record_for_one_en4_item() {
    use crate::prob_world::{self, World};
    use fsl_replay::statistical::Decision;

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let before = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("S4 emits Service with its random parameters, reward and workload");
    assert!(!before.package().bytes().is_empty());

    let engines = Engines::fsl().expect("they register");
    let limits = unmetered_limits();
    let analyzed = analyze_request(
        &world.package,
        &AnalyzeRequest {
            binding: world.binding(),
            provision: world.extra.provision.clone(),
            items: vec![routed_service_item(&world)],
            certification: Default::default(),
            invocation: None,
        },
        &engines,
        &limits,
        &Cancel::new(),
    )
    .expect("Service's binding admits")
    .into_value()
    .records
    .remove(0);
    let served = fsl_analyze::provider::run(
        &world.package,
        &world.binding(),
        &world.extra.provision,
        &[routed_service_item(&world)],
        &engines,
        &limits,
        &Cancel::new(),
        Default::default(),
    )
    .records
    .remove(0);

    assert_same_measured_record(&analyzed, &served, &fixture_bounds());
    assert_eq!(analyzed.backend().map(BackendId::as_str), Some("en-4"));
    let TerminalValue::Measured(verdict) = analyzed.value() else {
        panic!("expected measured, got {:?}", analyzed.value());
    };
    assert_eq!(verdict.decision, Decision::Rejected);
    assert_eq!(verdict.witnesses.len(), 3);
    for witness in &verdict.witnesses {
        assert_eq!(
            crate::statistical_witness_support::replay(
                &world,
                "Two",
                &verdict.provenance,
                witness,
            )
            .expect("provider witness replays"),
            fsl_replay::statistical::SampledWitnessReplay::Reproduced
        );
    }
    let after = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("Service still emits after both provider entries settle");
    assert_eq!(after.package().bytes(), before.package().bytes());
}

/// FR-280-AC-6 (TC-761 step 5): a provider binding that omits a required
/// population returns a declined record for the routed item.
#[trace("TC-761", "FR-280-AC-6")]
#[test]
fn provider_entry_settles_an_incomplete_binding_per_item() {
    use crate::prob_world::{self, World};
    use fsl_replay::{ProofRefusalCause, TerminalValue};

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let mut binding = world.binding();
    binding.initial[0].identity.push_str("-missing");
    let limits = unmetered_limits();
    let records = fsl_analyze::provider::run(
        &world.package,
        &binding,
        &world.extra.provision,
        &[routed_service_item(&world)],
        &Engines::fsl().expect("they register"),
        &limits,
        &Cancel::new(),
        Default::default(),
    )
    .records;

    assert_eq!(records.len(), 1);
    assert!(matches!(
        records[0].value(),
        TerminalValue::Declined {
            cause: ProofRefusalCause::IncompleteInput,
            ..
        }
    ));
    assert_eq!(records[0].backend(), None);
    assert_eq!(
        records[0].diagnostic().map(|code| code.to_string()),
        Some("unavailable_observation/missing-required-artifact".to_owned())
    );
}

/// FR-280-AC-6 (TC-761 step 5): a refused undeclared-population binding
/// settles each item in input order and no engine is invoked.
#[trace("TC-761", "FR-280-AC-6")]
#[test]
fn provider_entry_refuses_undeclared_population_before_running_items_in_input_order() {
    use crate::prob_world::{self, World};
    use fsl_replay::{ProofRefusalCause, TerminalValue};

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let mut binding = world.binding();
    binding.universes[0]
        .population
        .node
        .push_str("/UndeclaredPopulation");

    let first = routed_service_item(&world);
    let mut second = routed_service_item(&world);
    second.item.request_index = index(1);
    let first = NegotiatedItem {
        item: ClaimItem {
            request_index: index(0),
            ..first.item
        },
        ..first
    };
    let fixture = FixtureContext::new();
    let records = fsl_analyze::provider::run(
        &world.package,
        &binding,
        &world.extra.provision,
        &[second, first],
        &Engines::fsl().expect("they register"),
        &unmetered_limits(),
        fixture.bounds().cancel(),
        Default::default(),
    )
    .records;

    assert_eq!(
        records
            .iter()
            .map(|record| record.request_index())
            .collect::<Vec<_>>(),
        [index(1), index(0)]
    );
    for record in &records {
        assert!(matches!(
            record.value(),
            TerminalValue::Declined {
                cause: ProofRefusalCause::InvalidInput,
                ..
            }
        ));
        assert_eq!(record.backend(), None);
        assert_eq!(
            record.diagnostic().map(|code| code.to_string()),
            Some("invalid_runtime_input/wrong-role-mapping".to_owned())
        );
    }
}

/// A zero-millisecond deadline is enforced by the frontend before entry.
/// The provider observes that shared cancellation and retains its cause.
#[trace("TC-763", "FR-281-AC-12")]
#[test]
fn provider_entry_settles_a_zero_millisecond_deadline_as_incomplete() {
    use crate::prob_world::{self, World};
    use fsl_replay::{IncompleteCause, TerminalValue};

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let fixture = FixtureContext::new().with_deadline();
    let cancel = fixture.bounds().cancel();
    let records = fsl_analyze::provider::run(
        &world.package,
        &world.binding(),
        &world.extra.provision,
        &[routed_service_item(&world)],
        &Engines::fsl().expect("they register"),
        &AnalyzeLimits {
            deadline: DeadlineSupply::Milliseconds(0),
            ..unmetered_limits()
        },
        cancel,
        Default::default(),
    )
    .records;

    assert_eq!(records.len(), 1);
    assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
    assert!(matches!(
        records[0].value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
    ));
}

/// TC-763: the finite deadline is request-wide; a prior result survives, and
/// every later open item settles incomplete with the deadline cause.
#[trace("TC-763", "FR-281-AC-12")]
#[test]
fn finite_deadline_preserves_settled_records_and_cancels_each_open_item() {
    use crate::prob_world::{self, World};
    use fsl_replay::{IncompleteCause, TerminalValue};

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let items = routed_service_items(&world, 3);
    let limits = AnalyzeLimits {
        deadline: DeadlineSupply::Milliseconds(60_000),
        ..unmetered_limits()
    };
    let completed = run_service_with_checkpoint(
        &world,
        routed_service_items(&world, 1),
        &AnalyzeLimits {
            deadline: DeadlineSupply::Unbounded,
            ..limits
        },
        None,
    );
    assert!(matches!(completed[0].value(), TerminalValue::Measured(_)));

    let records = run_service_with_checkpoint(&world, items, &limits, Some(CancelCause::Deadline));

    assert_eq!(records.len(), 3);
    assert_same_measured_record(&records[0], &completed[0], &fixture_bounds());
    for record in &records[1..] {
        assert!(matches!(
            record.value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
        ));
    }
}

/// TC-763: caller cancellation that wins the race keeps its cause for open
/// items and preserves the result already settled.
#[trace("TC-763", "FR-281-AC-12")]
#[test]
fn caller_cancellation_preserves_settled_records_and_cause_for_open_items() {
    use crate::prob_world::{self, World};
    use fsl_replay::{IncompleteCause, TerminalValue};

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let items = routed_service_items(&world, 3);
    let limits = AnalyzeLimits {
        deadline: DeadlineSupply::Milliseconds(60_000),
        ..unmetered_limits()
    };
    let completed = run_service_with_checkpoint(
        &world,
        routed_service_items(&world, 1),
        &AnalyzeLimits {
            deadline: DeadlineSupply::Unbounded,
            ..limits
        },
        None,
    );
    let records = run_service_with_checkpoint(&world, items, &limits, Some(CancelCause::Requested));

    assert_eq!(records.len(), 3);
    assert_same_measured_record(&records[0], &completed[0], &fixture_bounds());
    for record in &records[1..] {
        assert!(matches!(
            record.value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ));
    }
}

/// TC-763: an engine limit reached before the deadline keeps its typed limit
/// result while the deadline cancels later open items.
#[trace("TC-763", "FR-281-AC-12")]
#[test]
fn engine_limit_before_deadline_keeps_its_typed_result() {
    use crate::prob_world::{self, World};
    use fsl_replay::statistical::StatisticalLimit;
    use fsl_replay::{IncompleteCause, ModelCheckLimit, TerminalValue};

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let limited_items = |count| {
        let mut items = routed_service_items(&world, count);
        let Some(ItemForm::Probabilistic(form)) = &mut items[0].item.form else {
            panic!("a statistical item");
        };
        let ProbabilisticLimits::Statistical(limits) = &mut form.limits else {
            panic!("statistical budgets");
        };
        limits.max_draws = 0;
        items
    };
    let limits = AnalyzeLimits {
        deadline: DeadlineSupply::Milliseconds(60_000),
        ..unmetered_limits()
    };
    let limited = run_service_with_checkpoint(
        &world,
        limited_items(1),
        &AnalyzeLimits {
            deadline: DeadlineSupply::Unbounded,
            ..limits
        },
        None,
    );
    assert!(matches!(
        limited[0].value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::Statistical(StatisticalLimit::MaxDraws).setting())
    ));

    let records = run_service_with_checkpoint(
        &world,
        limited_items(3),
        &limits,
        Some(CancelCause::Deadline),
    );

    assert_eq!(records.len(), 3);
    assert_same_limited_value(&records[0], &limited[0]);
    for record in &records[1..] {
        assert!(matches!(
            record.value(),
            TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
                if stop.cause == fsl_foundation::stop_record::StopCause::Deadline
        ));
    }
}

/// FR-507-AC-5 through `analyze`: aggregate availability is joined from the
/// settled records to the request's required indices. An engine the registry
/// does not hold settles every item `invalid-request`, so a required item
/// makes the aggregate unavailable while an optional one does not; a
/// request that repeats an index yields no aggregate.
#[trace("TC-1302", "FR-507-AC-5")]
#[test]
fn analyze_joins_required_items_to_the_aggregate() {
    use crate::prob_world::{self, World};

    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let limits = unmetered_limits();
    let run = |engines: &Engines, required: &[bool], indices: &[usize]| {
        let items = indices
            .iter()
            .zip(required)
            .map(|(at, required)| {
                let mut item = routed_service_item(&world);
                item.item.request_index = index(*at);
                item.item.options.required = *required;
                item
            })
            .collect();
        analyze_request(
            &world.package,
            &AnalyzeRequest {
                binding: world.binding(),
                provision: world.extra.provision.clone(),
                items,
                certification: Default::default(),
                invocation: None,
            },
            engines,
            &limits,
            &Cancel::new(),
        )
        .expect("Service's binding admits")
        .into_value()
    };
    let absent = Engines::default();
    let present = Engines::fsl().expect("they register");

    let refused = run(&absent, &[true, false], &[0, 1]);
    assert_eq!(refused.records.len(), 2);
    assert_eq!(
        refused.aggregate,
        Ok(Aggregate::Unavailable {
            request_index: index(0)
        })
    );
    assert_eq!(
        run(&absent, &[false, false], &[0, 1]).aggregate,
        Ok(Aggregate::Attainable)
    );
    assert_eq!(
        run(&present, &[true, true], &[0, 1]).aggregate,
        Ok(Aggregate::Attainable)
    );
    assert_eq!(
        run(&present, &[true, false], &[1, 1]).aggregate,
        Err(AggregateGap::Duplicate(index(1)))
    );
}

/// FR-281-AC-26: the published limits, and a caller's candidate bound
/// replacing that one field.
#[trace("FR-281-AC-26")]
#[test]
fn published_limits_hold_the_tabulated_defaults() {
    use fsl_analyze::analyze::SimulationLimits;
    use fsl_eval::simulation::model::ExpansionLimits;

    let published = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    assert_eq!(published.subject.expansion.max_candidates, 200_000);
    assert_eq!(
        published.simulation,
        SimulationLimits {
            max_states: 10_000_000,
            max_transitions: 100_000_000,
            max_steps: 16_777_216,
        }
    );
    assert_eq!(published.position_limit, 10_000);
    let mut replaced = published;
    replaced.subject.expansion = ExpansionLimits { max_candidates: 7 };
    assert_eq!(replaced.simulation, published.simulation);
    assert_eq!(replaced.position_limit, published.position_limit);
    assert_eq!(replaced.value, published.value);
    assert_eq!(replaced.engines, published.engines);
    assert_eq!(replaced.deadline, DeadlineSupply::Unbounded);
}
