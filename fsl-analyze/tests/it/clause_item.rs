// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-281-AC-2 (TC-762) over a real authored clause, with supplementary EN-1
//! state-budget and refusal cases (FR-281-AC-6 and TC-763 are the EN-5
//! item's, tagged in `exact_probabilistic_item.rs`): the
//! EN-1 clause item (`ClauseSubject`) is built from the compiled unit's
//! bytes, the subject binding and the clause's occurrence, and runs through
//! `analyze_items`. No closure, letters or verdict is supplied by the test:
//! the counterexample replays through the production `replay_model_trace`.

use crate::route::TestRoot;
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::analyze::{
    analyze_items, AnalyzeLimits, ClauseExplorationLimits, ClauseItemRefusal, ClauseSubject,
    DeadlineSupply, Engine, Engines, SourceProvision,
};
use fsl_eval::simulation::ExplorationLimits;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_replay::{
    CounterexampleKind, IncompleteCause, InconclusiveCause, ModelCheckLimit, ModelTraceObservation,
    ModelTraceValue, TerminalValue,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_storage,
    prelude::{FixtureCheckedCopy, FixtureContext},
};
use ix_trace_rs::trace;
use serde_json::json;

use crate::counter::CONTRACT;
use crate::model_world::{self, Clause, World, INFINITE};

fn output_admission() -> fsl_foundation::budget::OutputAdmission {
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    crate::analyze_cli_support::output_admission_for_limits(&limits)
}

fn copy_node_key(
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> filament_exact::NodeKey {
    fsl_foundation::node_wire::node_key_from_view(
        node.identity().view(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("fixture clause identity copies within bounds")
}

fn occurrence(
    node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
) -> OccurrenceKey {
    let bounds = fixture_bounds();
    let storage = fixture_storage();
    let role =
        filament_exact::Role::construct(node.claim().role().as_str().to_owned(), &bounds, &storage)
            .expect("fixture claim role copies within bounds");
    let origin = filament_exact::Origin::construct(role, node.claim().ordinal(), &bounds, &storage)
        .expect("fixture claim origin copies within bounds");
    OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(node.identity().view(), bounds, storage)
            .expect("fixture clause identity copies within bounds"),
        origin,
    )
}

fn cancelled_fixture(cause: CancelCause) -> FixtureContext {
    match cause {
        CancelCause::Requested => {
            let cancel = Cancel::new();
            cancel.cancel(CancelCause::Requested);
            FixtureContext::new().with_cancel(cancel)
        }
        CancelCause::Deadline => FixtureContext::new().with_deadline(),
    }
}

fn assert_replay_cancelled(
    result: Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>,
    cause: CancelCause,
) {
    let record = match result {
        Err(fsl_replay::ReplayRefusal::Stopped(record)) => record,
        Err(fsl_replay::ReplayRefusal::ValueMaterialization(filament_exact::Stop::Cancelled {
            cause: actual,
        })) => {
            assert_eq!(actual, cause);
            return;
        }
        other => panic!("the replay preserves its cancellation stop: {other:?}"),
    };
    let expected = match cause {
        CancelCause::Requested => fsl_foundation::stop_record::StopCause::Cancelled,
        CancelCause::Deadline => fsl_foundation::stop_record::StopCause::Deadline,
    };
    assert_eq!(record.cause, expected);
}

#[test]
#[trace("FR-1051-AC-43", "FR-640-AC-3")]
fn clock_preflight_binds_the_complete_selected_declarations_rows() {
    let world = World::new(
        model_world::counter(),
        CONTRACT,
        "filament.temporal.event-position.false-extension/v1",
        &[Clause {
            activation: "on origin",
            formula: "always[0, 1] holds(c.value >= 0)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let node = &world.package.checked().temporal_clauses()[0];
    let claim = occurrence(node);
    let facts = world
        .package
        .checker_record()
        .temporal_clause_facts_of(node)
        .unwrap();
    let row = fsl_package::temporal_clock_selection(
        world.package.checker_record().source().clone(),
        facts.span(),
        fsl_package::ClockConfiguration::EventPosition {
            sequence_authority: "events".into(),
        },
    );
    let native = world.subject(&["c"]);
    let selected = fsl_analyze::analyze::checked_model_subject(&native, &TestRoot::new().exec())
        .expect("the fixture proof bounds copy")
        .expect("the fixture's checked subject");
    let item = fsl_replay::CheckItem::Clause { claim: &claim };
    let check = |rows: Vec<fsl_package_base::TemporalClockSelection>| {
        fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
            &selected,
            item,
            std::slice::from_ref(&row),
            &fsl_replay::SettlementClockSelection::Configured(rows),
            &TestRoot::new().exec(),
        )
    };
    check(vec![row.clone()]).expect("the original configured source reading is admitted");
    assert!(
        check(Vec::new()).is_err(),
        "required configuration is not an empty selection"
    );
    assert!(
        check(vec![row.clone(), row.clone()]).is_err(),
        "duplicate declaration rows refuse"
    );
    for changed in ["source", "span", "trace", "definition", "clock"] {
        let mut wrong = row.clone();
        match changed {
            "source" => {
                wrong.source =
                    fsl_foundation::source::provenance::RawSourceRef::new("foreign", "source")
                        .unwrap()
            }
            "span" => wrong.declaration_span.start += 1,
            "trace" => wrong.trace = Some("foreign".into()),
            "definition" => wrong.definition.identity = "foreign-profile".into(),
            "clock" => {
                wrong.clock = fsl_package::ClockConfiguration::EventPosition {
                    sequence_authority: "different-events".into(),
                }
            }
            _ => unreachable!(),
        }
        assert!(check(vec![wrong]).is_err(), "{changed}");
    }
    assert!(
        fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks(
            &selected,
            item,
            &[],
            &fsl_replay::SettlementClockSelection::RetainedNative,
            &TestRoot::new().exec()
        )
        .is_err(),
        "a configuration-required declaration cannot select retained native emptiness"
    );
}

trait ReplayWithFixtureOutput {
    fn replay_with_fixture_output(
        &self,
        payload: &fsl_replay::TemporalCounterexample,
        cancel: &Cancel,
    ) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>;
}

impl ReplayWithFixtureOutput for ClauseSubject<'_> {
    fn replay_with_fixture_output(
        &self,
        payload: &fsl_replay::TemporalCounterexample,
        cancel: &Cancel,
    ) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
        let mut output = output_admission();
        ClauseSubject::replay_counterexample(self, payload, cancel, &mut output)
    }
}

impl ReplayWithFixtureOutput for fsl_analyze::analyze::PackageClauseSubject<'_> {
    fn replay_with_fixture_output(
        &self,
        payload: &fsl_replay::TemporalCounterexample,
        cancel: &Cancel,
    ) -> Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal> {
        let mut output = output_admission();
        fsl_analyze::analyze::PackageClauseSubject::replay_counterexample(
            self,
            payload,
            cancel,
            &mut output,
        )
    }
}

/// The Counter world with `always holds(c.value <= 1)`: `inc` breaks it at
/// value 2.
pub(crate) fn world() -> World {
    World::new(
        model_world::counter(),
        CONTRACT,
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 1)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    )
}

pub(crate) fn subject(world: &World, limits: ClauseExplorationLimits) -> ClauseSubject<'_> {
    let node = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    ClauseSubject::new(
        &fsl_analyze::analyze::RunInput::source(&world.package),
        world.binding(&["c"]),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &world.extra.provision,
        &key,
        limits,
    )
    .expect("the package holds the clause")
}

fn run(world: &World, limits: ClauseExplorationLimits) -> fsl_analyze::analyze::AnalyzeRecord {
    let subject = subject(world, limits);
    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
        .expect("one engine");
    let mut records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![subject.item(RequestIndex::new(0))],
            &Cancel::new(),
            &TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(records.len(), 1);
    records.remove(0)
}

/// A source invocation with its caller-owned bounds and storage, matching the package
/// fixture's retained output context while keeping the two admissions separate.
fn subject_with_native_budget(world: &World, limits: ClauseExplorationLimits) -> ClauseSubject<'_> {
    let mut input = fsl_analyze::analyze::RunInput::source(&world.package);
    let (bounds, storage) =
        fsl_package::V2ReadLimits::fixture().execution_resources(fixture_bounds().cancel());
    input.model = input.model.with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            &bounds, &storage,
        )),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let node = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    ClauseSubject::new(
        &input,
        world.binding(&["c"]),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &world.extra.provision,
        &key,
        limits,
    )
    .expect("the source holds the clause")
}

fn run_with_native_budget(
    world: &World,
    limits: ClauseExplorationLimits,
) -> fsl_analyze::analyze::AnalyzeRecord {
    let subject = subject_with_native_budget(world, limits);
    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1's manifest admits"))
        .expect("one engine");
    let mut records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![subject.item(RequestIndex::new(0))],
            &Cancel::new(),
            &TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(records.len(), 1);
    records.remove(0)
}

/// FR-281-AC-2: the invariant a transition breaks settles `refuted`, the
/// record carries the counterexample, and the production replay reproduced
/// it before the item settled (a replay that disagreed or refused would not
/// settle `refuted`).
#[trace("TC-762", "FR-281-AC-2")]
#[test]
fn a_clause_a_transition_breaks_settles_refuted_with_a_replayed_counterexample() {
    let world = world();
    let record = run(&world, ClauseExplorationLimits::default());
    let terminal = record.terminal().expect("a terminal record");
    assert!(matches!(terminal.value(), TerminalValue::Refuted));
    assert_eq!(terminal.value().category(), Category::Violation);
    assert_eq!(terminal.backend().map(BackendId::as_str), Some("en-1"));
    let counterexample = record
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample().map(FixtureCheckedCopy::fixture_copy))
        .map(Box::new)
        .expect("the record carries the counterexample");
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    let found = {
        let mut engines = Engines::default();
        engines
            .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
            .expect("one engine");
        let records = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![subject(&world, ClauseExplorationLimits::default()).item(RequestIndex::new(0))],
                &Cancel::new(),
                &TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        fsl_analyze::analyze::split_records(records, &world.package, &TestRoot::new().exec()).1
    };
    let [found] = found.as_slice() else {
        panic!("one counterexample")
    };
    let spelled = found.wire.as_ref().expect("spelled");
    assert_eq!(spelled["kind"], "formula");
    assert_eq!(spelled["over_binding"]["type"], "reference");
    assert!(spelled["interval"].is_null());
    let replay = subject(&world, ClauseExplorationLimits::default())
        .replay_with_fixture_output(&counterexample, &filament_exact::Cancel::new())
        .expect("the counterexample replays");
    assert!(
        matches!(
            replay.settlement(),
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                ..
            }
        ),
        "{:?}",
        replay.settlement()
    );
}

/// FR-281-AC-7 over a real authored clause: a claim whose evaluation divides
/// by zero at the one initial state settles `refuted`; its counterexample is
/// the `undefined-evaluation` envelope naming that state and the zero modulus,
/// the production replay reproduces the undefined value there, and the
/// record is no `undefined` label.
#[trace("TC-763", "FR-281-AC-7")]
#[test]
fn a_claim_that_takes_a_modulus_by_zero_settles_refuted_with_a_replayed_undefined_counterexample() {
    let world = World::with_kernel_functions(
        model_world::counter(),
        CONTRACT,
        "function q using v(x: Integer): Integer pure { 6 mod x }\n",
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(q(2 - c.value) >= 0)",
        }],
        &[("c", json!({"value": {"integer": "2"}}))],
    );
    let record = run(&world, ClauseExplorationLimits::default());
    let terminal = record.terminal().expect("a terminal record");
    assert!(matches!(terminal.value(), TerminalValue::Refuted));
    assert_eq!(terminal.value().category(), Category::Violation);
    let counterexample = record
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample().map(FixtureCheckedCopy::fixture_copy))
        .map(Box::new)
        .expect("the record carries the counterexample");
    let CounterexampleKind::UndefinedEvaluation(evaluation) = &counterexample.kind else {
        panic!("an undefined evaluation: {:?}", counterexample.kind);
    };
    assert_eq!(evaluation.site.position, 0);
    let replay = subject(&world, ClauseExplorationLimits::default())
        .replay_with_fixture_output(&counterexample, &filament_exact::Cancel::new())
        .expect("the counterexample replays");
    assert!(
        matches!(
            replay.settlement(),
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Undefined(reproduced),
                ..
            } if reproduced.cause == evaluation.cause && reproduced.site == evaluation.site
        ),
        "{:?}",
        replay.settlement()
    );
    let (mut terminals, found) = {
        let subject = subject(&world, ClauseExplorationLimits::default());
        let mut engines = Engines::default();
        engines
            .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
            .expect("one engine");
        let records = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![subject.item(RequestIndex::new(0))],
                &Cancel::new(),
                &TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        fsl_analyze::analyze::split_records(records, &world.package, &TestRoot::new().exec())
    };
    let [found_one] = found.as_slice() else {
        panic!("one counterexample")
    };
    let wire = found_one.wire.clone().expect("the envelope is spelled");
    assert_eq!(wire["kind"]["type"], "undefined-evaluation");
    assert_eq!(wire["kind"]["cause"], "division-by-zero");
    assert_eq!(wire["kind"]["where"]["position"], 0);
    assert!(wire["kind"]["where"]["state_key"]["key"].is_string());
    assert!(wire["kind"]["where"]["locus"]["node"].is_object());
    assert_eq!(
        wire["kind"]["where"]["locus"]["occurrence"]["role"],
        "claim"
    );
    assert_eq!(wire["trace_position"], 0);
    // The item the document writes keeps the cause beside the counterexample:
    // `refuted`, never `undefined`, and FR-285 maps it to exit 10.
    let mut item_output = output_admission();
    let item = fsl_analyze::analyze::analyze_item(
        &mut terminals[0],
        &found,
        &TestRoot::new().exec(),
        &mut item_output,
    )
    .expect("an item");
    assert_eq!(item.category(), Category::Violation);
    assert_eq!(item.category().exit_code(), 10);
    let written = serde_json::to_value(&item).expect("an item is JSON");
    assert_eq!(written["result"], "refuted");
    assert_eq!(written["cause"]["kind"], "undefined-evaluation");
    assert_eq!(written["cause"]["cause"], "division-by-zero");
    assert!(
        written["cause"]["where"]
            .as_str()
            .is_some_and(|at| at.starts_with("position 0, state ")),
        "{written}"
    );
    assert_eq!(written["counterexample"], wire);
}

/// FR-281 and FR-286 on the real path: a refuted record whose counterexample
/// was not kept is no item (`MissingCounterexample`), and one whose
/// counterexample has no wire spelling settles `failed`, so one such item
/// leaves the rest of the document intact.
#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn an_unspelled_counterexample_fails_its_item_and_not_the_document() {
    let world = World::with_kernel_functions(
        model_world::counter(),
        CONTRACT,
        "function q using v(x: Integer): Integer pure { 6 mod x }\n",
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(q(2 - c.value) >= 0)",
        }],
        &[("c", json!({"value": {"integer": "2"}}))],
    );
    let item = |world: &World| {
        let mut engines = Engines::default();
        engines
            .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
            .expect("one engine");
        {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![subject(world, ClauseExplorationLimits::default()).item(RequestIndex::new(0))],
                &Cancel::new(),
                &TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
    };
    // The real record, its counterexample not handed on.
    let records = item(&world);
    let mut terminals = fsl_analyze::analyze::terminal_records(records);
    assert!(matches!(terminals[0].value(), TerminalValue::Refuted));
    let mut item_output = output_admission();
    assert!(matches!(
        fsl_analyze::analyze::analyze_item(
            &mut terminals[0],
            &[],
            &TestRoot::new().exec(),
            &mut item_output,
        ),
        Err(fsl_replay::OutcomeItemError::MissingCounterexample)
    ));
    let mut document_output = output_admission();
    assert!(matches!(
        fsl_analyze::analyze::analyze_document(
            &mut terminals,
            &[],
            &TestRoot::new().exec(),
            &mut document_output,
        ),
        Err(fsl_replay::OutcomeItemError::MissingCounterexample)
    ));
    // The same record with no claim to locate its undefined evaluation.
    let mut records = item(&world);
    records[0].claim = None;
    let (mut terminals, found) =
        fsl_analyze::analyze::split_records(records, &world.package, &TestRoot::new().exec());
    assert!(found.is_empty());
    assert!(matches!(terminals[0].value(), TerminalValue::Failed));
    let mut document_output = output_admission();
    let document = fsl_analyze::analyze::analyze_document(
        &mut terminals,
        &found,
        &TestRoot::new().exec(),
        &mut document_output,
    )
    .expect("a failed item is an item");
    let written: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).expect("a document writes"),
    )
    .expect("a document is JSON");
    assert_eq!(written["items"][0]["result"], "failed");
    assert!(written["items"][0].get("counterexample").is_none());
}

/// Supplementary EN-1 case (FR-281-AC-6's budget row is the EN-5 item's): the
/// same clause under `max_states` 1 settles `incomplete` with the
/// state-budget cause, not a verdict.
#[test]
fn the_same_clause_under_one_state_settles_incomplete_naming_the_state_budget() {
    let record = run(
        &world(),
        ClauseExplorationLimits {
            limits: ExplorationLimits {
                max_states: 1,
                ..ExplorationLimits::default()
            },
            ..ClauseExplorationLimits::default()
        },
    );
    let terminal = record.terminal().expect("a terminal record");
    assert!(matches!(
        terminal.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                && stop.bound == Some(1)
    ));
}

fn refused(world: &World, key: &OccurrenceKey) -> ClauseItemRefusal {
    ClauseSubject::new(
        &fsl_analyze::analyze::RunInput::source(&world.package),
        world.binding(&["c"]),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &world.extra.provision,
        key,
        ClauseExplorationLimits::default(),
    )
    .err()
    .expect("the subject is refused")
}

/// A key naming the clause's node under a claim occurrence it does not have
/// is no clause of the package.
#[test]
fn a_key_with_another_claim_occurrence_is_an_unknown_clause() {
    let world = world();
    let node = &world.package.checked().temporal_clauses()[0];
    let key = OccurrenceKey::new(
        copy_node_key(node),
        fsl_replay_base::test_support::fixture_origin("claim", 99),
    );
    assert_eq!(refused(&world, &key), ClauseItemRefusal::UnknownClause);
}

/// A complete source provision preserves real replay for a package assembled
/// from two source units; no single-unit restriction discards the extra unit.
#[test]
fn a_package_of_two_source_units_replays_from_its_complete_provision() {
    use fsl_replay::spine::{
        admit_parsed_unit_list, check_units, parse, select_units, DependencyInput, ParseRequest,
        SpineLimits,
    };
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let world = world();
    let text = String::from_utf8(world.extra.unit.clone()).expect("a text unit");
    let extra = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
                 profile v = \"filament.value.complete/v1\";\n\
                 profile t = \"{INFINITE}\";\n\
                 function Extra using v(): Boolean pure {{ true }}\n"
    );
    let units: Vec<_> = [("safety", text.as_str()), ("extra", extra.as_str())]
        .into_iter()
        .map(|(identity, source)| {
            let identity = fsl_foundation::SourceIdentity::new("agent-ix", identity);
            parse(
                &ParseRequest {
                    source: &identity,
                    path: "unit.native",
                    bytes: source.as_bytes(),
                },
                fsl_cst::SyntaxLimits::default(),
                &Cancel::new(),
            )
            .expect("S1 and S2 parse the unit")
            .into_value()
        })
        .collect();
    let dependencies = DependencyInput::default();
    let units =
        admit_parsed_unit_list(units, &dependencies).expect("both headers and source labels admit");
    let packages = fsl_model_intake::package_input(
        [world.extra.domain.document.as_slice()],
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("admits");
    let selected = select_units(
        &units,
        &packages,
        ModelNormalizationLimits::default(),
        fsl_cst::SyntaxLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the model selection admits")
    .into_value();
    let checked = check_units(
        &units,
        fsl_replay::spine::UnitCheckOptions::new(
            "package".to_owned(),
            &selected,
            &dependencies,
            SpineLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        ),
    )
    .expect("the qualified frontend checks both source units")
    .into_value();
    let package = checked.first().expect("the checked aggregate").package();
    assert_eq!(package.checker_record().sources().len(), 2);
    let node = &package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    let mut provision = SourceProvision::default();
    for source in package.checker_record().sources() {
        provision.insert(
            source,
            match source.identity() {
                "safety" => text.as_bytes().to_vec(),
                "extra" => extra.as_bytes().to_vec(),
                other => panic!("unexpected source {other}"),
            },
        );
    }
    let subject = ClauseSubject::new(
        &fsl_analyze::analyze::RunInput::source(package),
        world.binding(&["c"]),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &provision,
        &key,
        ClauseExplorationLimits::default(),
    )
    .expect("the complete multi-unit subject is accepted");
    let replay_subject = ClauseSubject::new(
        &fsl_analyze::analyze::RunInput::source(package),
        world.binding(&["c"]),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &provision,
        &key,
        ClauseExplorationLimits::default(),
    )
    .expect("the complete multi-unit replay subject is accepted");
    let mut raw_subject = world.subject(&["c"]);
    raw_subject.simulation.input = fsl_eval::simulation::model::ModelCheckInput::source(package);
    let system = fsl_eval::simulation::model::ModelSystem::new(
        raw_subject.simulation.clone(),
        &mut TestRoot::new().exec(),
    )
    .expect("the multi-unit system admits");
    let letters = system
        .clause_letters(node, &TestRoot::new().exec())
        .expect("the multi-unit clause letters");
    let raw = fsl_analyze::model_check::check_model(
        fsl_analyze::model_check::ModelCheckRequest {
            native_prepare_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            subject: raw_subject,
            temporal_clock_selections: &[],
            item: fsl_replay::ModelCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            max_depth: None,
            limits: fsl_replay::ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the model checker produces a real candidate");
    let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = raw else {
        panic!("the same counterexample exists")
    };
    subject
        .replay_with_fixture_output(&counterexample, &filament_exact::Cancel::new())
        .expect("the operation-built multi-unit request replays the native candidate");
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().expect("the engines register"),
            vec![subject.item(RequestIndex::new(0))],
            &Cancel::new(),
            &TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    assert_eq!(records.len(), 1);
    assert!(matches!(
        records[0].terminal().expect("terminal record").value(),
        TerminalValue::Refuted
    ));
    let counterexample = records[0]
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample())
        .expect("a real counterexample");
    let replayed = replay_subject
        .replay_with_fixture_output(counterexample, &filament_exact::Cancel::new())
        .expect("the supplied sources replay");
    assert!(matches!(
        replayed.settlement(),
        ModelTraceObservation::Reproduced {
            value: ModelTraceValue::Truth(false),
            ..
        }
    ));
}

/// A counterexample outside the subject, or replayed over other source bytes
/// than the package was checked from, is refused by the production replay:
/// no `Reproduced` result exists for `settle_model_check` to settle `refuted`
/// from. This drives `replay_counterexample`, not the item's own closure
/// (the item settles through the same replay). `UnnamedClause` has no test:
/// `Identifier` is ASCII, and whether S1 admits a non-ASCII clause name is
/// not checked here.
#[test]
fn a_tampered_counterexample_or_another_unit_is_refused_by_the_replay() {
    let world = world();
    let record = run(&world, ClauseExplorationLimits::default());
    let counterexample = record
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample().map(FixtureCheckedCopy::fixture_copy))
        .map(Box::new)
        .expect("the record carries the counterexample");

    let mut outside = counterexample.fixture_copy();
    outside.initial_state = 1;
    assert!(subject(&world, ClauseExplorationLimits::default())
        .replay_with_fixture_output(&outside, &filament_exact::Cancel::new())
        .is_err());

    let node = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    let other_unit = b"language \"ix:native\" edition \"1-draft\";\n";
    let other_provision =
        SourceProvision::single(world.package.checker_record().source(), other_unit);
    let wrong = ClauseSubject::new(
        &fsl_analyze::analyze::RunInput::source(&world.package),
        world.binding(&["c"]),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &other_provision,
        &key,
        ClauseExplorationLimits::default(),
    )
    .expect("construction does not compare the bytes");
    assert!(wrong
        .replay_with_fixture_output(&counterexample, &filament_exact::Cancel::new())
        .is_err());
}

/// FR-850-AC-2, FR-940-AC-5 (QSL-2406 bytes-only replay): over the package
/// a Counter unit with domain operations is written to, the package route's
/// clause item refutes the clause with the source route's record, and its
/// counterexample replays from the package bytes and the handoff's identity
/// and equality files alone: the replay request carries no source entry.
#[trace("TC-2410", "FR-850-AC-2")]
#[trace("TC-2958", "FR-940-AC-5")]
#[test]
fn a_package_route_refutation_replays_from_the_handoff_as_the_source_refutation() {
    use fsl_package::{BarePackage, BareSupply, V2ReadLimits};
    let world = World::new(
        model_world::counter(),
        "",
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter)",
            formula: "always holds(c.value <= 1)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let source = run_with_native_budget(&world, ClauseExplorationLimits::default());
    assert!(matches!(
        source.terminal().expect("a terminal record").value(),
        TerminalValue::Refuted
    ));
    let binding = world.binding(&["c"]);
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the package emits");
    let bytes = emission.package().bytes().to_vec();
    let admitted =
        fsl_package::admit_checked_package(&bytes, binding.packages, V2ReadLimits::fixture())
            .expect("the strict reader admits the bytes");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
    let identities =
        fsl_package::identity_rows(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("the identity rows");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("the equality rows");
    let identity_bytes = identities
        .to_bytes(&admitted, witness_bounds, &witness_storage)
        .expect("identities.json");
    let equality_bytes = equality
        .to_bytes(&admitted, witness_bounds, &witness_storage)
        .expect("equality.json");
    let bare = BarePackage::new(&admitted)
        .with_canonical_bytes(&bytes)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("the supply joins");
    let input = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        &bare,
        binding.packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        witness_bounds,
        &witness_storage,
    )
    .expect("the package route reads every form")
    .with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            witness_bounds,
            &witness_storage,
        )),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let clause = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(clause);
    let definition_catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let subject = fsl_analyze::analyze::PackageClauseSubject::new(
        &input,
        &bytes,
        fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &identity_bytes,
            equality: Some(&equality_bytes),
            definition_catalog: &definition_catalog,
        },
        world.binding(&["c"]),
        AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &key,
        ClauseExplorationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package holds the clause");
    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
        .expect("one engine");
    let mut records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![subject.item(RequestIndex::new(0))],
            &Cancel::new(),
            &TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let package = records.remove(0);
    assert_eq!(format!("{package:?}"), format!("{source:?}"));
}

/// Run `check` over the package route's model-check input of `world`'s
/// emitted package, its bytes and its handoff supply.
fn over_package_route(
    world: &World,
    check: impl FnOnce(
        &fsl_eval::simulation::model::PackageModelInput<'_>,
        &[u8],
        fsl_replay::HandoffSupply<'_>,
    ),
) {
    use fsl_package::{BarePackage, BareSupply, V2ReadLimits};
    let binding = world.binding(&["c"]);
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the package emits");
    let bytes = emission.package().bytes().to_vec();
    let admitted =
        fsl_package::admit_checked_package(&bytes, binding.packages, V2ReadLimits::fixture())
            .expect("the strict reader admits the bytes");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = V2ReadLimits::fixture().execution_resources(witness_bounds.cancel());
    let identities =
        fsl_package::identity_rows(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("the identity rows");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, witness_bounds, &witness_storage)
            .expect("the equality rows");
    let identity_bytes = identities
        .to_bytes(&admitted, witness_bounds, &witness_storage)
        .expect("identities.json");
    let equality_bytes = equality
        .to_bytes(&admitted, witness_bounds, &witness_storage)
        .expect("equality.json");
    let bare = BarePackage::new(&admitted)
        .with_canonical_bytes(&bytes)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("the supply joins");
    let input = fsl_eval::simulation::model::PackageModelInput::of_bounded(
        &bare,
        binding.packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        witness_bounds,
        &witness_storage,
    )
    .expect("the package route reads every form")
    .with_reference_budget(
        std::sync::Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
            witness_bounds,
            &witness_storage,
        )),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    check(
        &input,
        &bytes,
        fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &identity_bytes,
            equality: Some(&equality_bytes),
            definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        },
    );
}

/// Package fairness and defined unread captures settle through the public item
/// route with the source record while consuming the invocation's original ledger.
#[trace("TC-2958", "FR-940-AC-6", "FR-337-AC-11", "FR-531-AC-69")]
#[test]
fn package_fairness_and_capture_items_match_source_with_the_original_budget() {
    let formula = "fair weak M::Counter::inc; eventually holds(c.value = 3)";
    let world = World::new(
        model_world::counter(),
        "",
        INFINITE,
        &[Clause {
            activation: "on each (q: M::Counter) when (true)",
            formula,
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let source = run_with_native_budget(&world, ClauseExplorationLimits::default());
    let terminal = source.terminal().expect("the source clause settles");
    assert!(matches!(terminal.value(), TerminalValue::Refuted));
    assert_eq!(terminal.value().category().exit_code(), 10);
    let clause = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(clause);
    over_package_route(&world, |input, bytes, supply| {
        let subject = fsl_analyze::analyze::PackageClauseSubject::new(
            input,
            bytes,
            supply,
            world.binding(&["c"]),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &key,
            ClauseExplorationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("fairness is an admitted package fact");
        let mut engines = Engines::default();
        engines
            .with(Engine::model_check().expect("EN-1's manifest admits"))
            .expect("one engine");
        let mut records = {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![subject.item(RequestIndex::new(0))],
                &Cancel::new(),
                &TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        };
        assert_eq!(records.len(), 1);
        let package = records.remove(0);
        assert_eq!(
            package
                .terminal()
                .expect("the package clause settles")
                .value()
                .category()
                .exit_code(),
            10,
            "{package:?}"
        );
        assert_eq!(format!("{package:?}"), format!("{source:?}"));
    });

    {
        let formula = "capture n: Int[0, 3] = c.value; always holds(c.value <= 1)";
        let world = World::new(
            model_world::counter(),
            "",
            INFINITE,
            &[Clause {
                activation: "on each (q: M::Counter) when (true)",
                formula,
            }],
            &[("c", json!({"value": {"integer": "0"}}))],
        );
        let clause = &world.package.checked().temporal_clauses()[0];
        let key = occurrence(clause);
        let source = run_with_native_budget(&world, ClauseExplorationLimits::default());
        assert_eq!(
            source
                .terminal()
                .expect("the source capture clause settles")
                .value()
                .category()
                .exit_code(),
            10,
            "{source:?}",
        );
        over_package_route(&world, |input, bytes, supply| {
            let subject = fsl_analyze::analyze::PackageClauseSubject::new(
                input,
                bytes,
                supply,
                world.binding(&["c"]),
                AnalyzeLimits::published(DeadlineSupply::Unbounded),
                &key,
                ClauseExplorationLimits::default(),
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("captures are admitted package facts");
            let mut engines = Engines::default();
            engines
                .with(Engine::model_check().expect("EN-1's manifest admits"))
                .expect("one engine");
            let mut records = {
                let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                    fsl_analyze::analyze::DeadlineSupply::Unbounded,
                );
                let mut output_admission =
                    crate::analyze_cli_support::output_admission_for_limits(&output_limits);
                analyze_items(
                    &engines,
                    vec![subject.item(RequestIndex::new(0))],
                    &Cancel::new(),
                    &TestRoot::new().exec(),
                    fsl_replay::CertificationPolicy::AdmitAny,
                    &mut output_admission,
                )
                .expect("the declared analysis output allowance admits this request")
            };
            assert_eq!(records.len(), 1);
            let package = records.remove(0);
            assert_eq!(
                without_live_storage(&format!("{package:?}")),
                without_live_storage(&format!("{source:?}"))
            );
        });
    }
}

/// FR-940-AC-22 (QSL-2698): a failed emission of an admitted package at the
/// replay settles the replaying item `failed`, the internal fault
/// `analyze`/`package-emission`, never a replay refusal. The run's
/// `emit.output_bytes` is the test-only emitter: the checker admitted the
/// package, and the replay's own emission is held below its length. The
/// record shows an internal fault as `runtime_invariant`; the cause name
/// `package-emission` stays on the `ReplayRefusal::Fault` and is not on the record.
#[trace("TC-2958", "FR-940-AC-22")]
#[test]
fn a_failed_replay_emission_settles_failed_with_the_package_emission_fault() {
    let world = world();
    let node = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    limits.subject.emit = fsl_package::EmitLimits::new(1);
    let subject = ClauseSubject::new(
        &fsl_analyze::analyze::RunInput::source(&world.package),
        world.binding(&["c"]),
        limits,
        &world.extra.provision,
        &key,
        ClauseExplorationLimits::default(),
    )
    .expect("the package holds the clause");
    let mut engines = Engines::default();
    engines
        .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
        .expect("one engine");
    let records = {
        let output_limits = limits;
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![subject.item(RequestIndex::new(0))],
            &Cancel::new(),
            &TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let terminal = records[0].terminal().expect("a terminal record");
    assert!(
        matches!(terminal.value(), TerminalValue::Failed),
        "{terminal:?}"
    );
    assert_eq!(
        terminal
            .diagnostic()
            .map(|code| (code.code(), code.cause())),
        Some(("runtime_invariant", "established-invariant-broken")),
        "{terminal:?}"
    );
}

/// A missing emission changes only an item whose ids need its graph.
#[trace("TC-3154", "FR-621-AC-17", "FR-621-AC-30")]
#[test]
fn a_package_over_the_emit_limit_reports_the_typed_cause_not_a_nested_id() {
    use filament_checked::model::capability::Capability;
    use fsl_analyze::analyze::document::{
        settle_run, AnalyzeRun, ResolvedClaim, ResolvedItem, SubjectSelection,
    };
    use fsl_analyze::analyze::{ClaimItem, ItemOptions};
    use fsl_route::request::ExtentClassification;

    let world = world();
    let node = &world.package.checked().temporal_clauses()[0];
    let claim = occurrence(node);
    let engines = Engines::fsl().expect("the manifests register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let candidates = registry.candidates_for_evidence(
        Capability::TemporalSatisfaction,
        &fsl_route::ItemEvidence::Absent,
        None,
    );
    let fsl_route::CandidateOutcome::Candidates(set) = &candidates else {
        panic!("temporal satisfaction has a candidate");
    };
    let binding = world.binding(&["c"]);
    let subject = SubjectSelection::default_over(binding.snapshots);
    let run = |limits: fsl_analyze::analyze::AnalyzeLimits, graph_free_only: bool| {
        let mut items = vec![ResolvedItem::Claim(Box::new(ResolvedClaim {
            item: ClaimItem {
                request_index: RequestIndex::new(0),
                claim: claim.clone(),
                kind: Capability::TemporalSatisfaction,
                extent: ExtentClassification::Bounded,
                backend: None,
                candidates: set.candidates().to_vec(),
                options: ItemOptions {
                    required: true,
                    ..ItemOptions::default()
                },
                form: None,
            },
            claim_name: "Bounded".to_owned(),
            candidates: candidates.clone(),
            subject: subject.clone(),
            unrouted: false,
        }))];
        if graph_free_only {
            items.clear();
        }
        items.push(ResolvedItem::Settled {
            claim_name: Some("Missing".to_owned()),
            scoped: false,
            record: Box::new(fsl_replay::TerminalRecord::disposition_invalid_request(
                RequestIndex::new(items.len()),
                filament_semantic_value::catalog::CatalogCode::new(
                    "invalid_capability",
                    "unknown-claim",
                ),
                serde_json::Map::from_iter([("name".to_owned(), json!("Missing"))]),
            )),
        });
        crate::analyze_cli_support::settle_run_for_test(
            AnalyzeRun {
                source_observation: None,
                selections: &[],
                package: &world.package,
                binding: world.binding(&["c"]),
                provision: world.extra.provision.clone(),
                items,
                engines: &engines,
                limits,
                certification: Default::default(),
                invocation: None,
            },
            &mut crate::analyze_cli_support::Fr290,
            &Cancel::new(),
        )
    };
    let published = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let settled = run(published, false).expect("a settled run");
    crate::analyze_cli_support::assert_no_nested_node_ids(&settled.document);
    let mut limited = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    limited.subject.emit = fsl_package::EmitLimits::new(1);
    assert_eq!(
        run(limited, true).expect("graph-free limited run").document,
        run(published, true)
            .expect("graph-free published run")
            .document
    );
    let limited = run(limited, false).expect("graph failure is local to its item");
    let item = &limited.document["items"][0];
    assert_eq!(item["claim_name"], "Bounded", "{item}");
    assert_eq!(item["record"]["result"], "incomplete", "{item}");
    assert_eq!(item["record"]["settled_by"], "disposition", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "stage_limit_exceeded",
        "{item}"
    );
    assert!(
        item["record"]["diagnostic"]["cause"]
            .as_str()
            .is_some_and(|cause| cause.ends_with("-exceeded")),
        "{item}"
    );
    assert_eq!(limited.document["items"][1], settled.document["items"][1]);
    assert_eq!(limited.document["last_stage"], "S6b");
    assert_eq!(
        limited.document["aggregate"]["gaps"]
            .as_array()
            .unwrap()
            .len(),
        2
    );
    assert_eq!(limited.records[0].value().category(), Category::Incomplete);
    assert_eq!(
        limited.exit_code, 20,
        "the sibling's refusal contributes its severity"
    );
    crate::analyze_cli_support::assert_no_nested_node_ids(&limited.document);
    let bytes = fsl_foundation::canonical_json::encode(&limited.document).expect("outcome bytes");
    fsl_replay::read_outcome_document(&bytes)
        .expect("item-local graph stops retain the strict outcome shape");
}

#[trace("TC-3154", "FR-621-AC-31")]
#[trace("FR-640-AC-3")]
#[test]
fn an_unused_temporal_clock_selection_does_not_change_independent_items() {
    use crate::analyze_cli_support::{analyze, bounded, counter_request, Workspace};

    let ws = Workspace::new("item-local-temporal-selection");
    let body = format!(
        "{}\nrecord Sample {{ ok: Boolean; }}\n\
        temporal Unused using ep over (s: Sample) clock \"events\" on origin {{\n\
            always[0, 1] holds(s.ok)\n}}\n",
        bounded()
    );
    let path = counter_request(
        &ws,
        &body,
        json!([{"claim": "Bounded"}, {"claim": "Missing"},
            {"claim": "Unused", "kind": "temporal-satisfaction"}]),
    );
    let unit = std::fs::read_to_string(ws.path("program.fsl")).expect("source");
    ws.write("program.fsl", unit.replace(
        "profile t0 = \"filament.temporal.infinite-trace/v1\";",
        "profile t0 = \"filament.temporal.infinite-trace/v1\";\nprofile ep = \"filament.temporal.event-position.false-extension/v1\";",
    ).as_bytes());
    let without = analyze(&path);
    let mut request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
    request["request"]["clocks"] =
        json!({"events": {"kind": "event_position", "sequence_authority": "events"}});
    let with = analyze(&ws.write("selected.json", request.to_string().as_bytes()));
    for (name, clocks, cause) in [
        (
            "wrong-kind",
            json!({"events": {"kind": "timestamped_event", "timestamp_unit": "ms"}}),
            "clock-kind-mismatch",
        ),
        (
            "unused",
            json!({"events": {"kind": "event_position", "sequence_authority": "events"},
            "spare": {"kind": "event_position", "sequence_authority": "spare"}}),
            "unused-clock-selection",
        ),
    ] {
        let mut invalid = request.clone();
        invalid["request"]["clocks"] = clocks;
        let invalid = analyze(&ws.write(&format!("{name}.json"), invalid.to_string().as_bytes()));
        assert_eq!(
            invalid.document()["items"],
            json!([]),
            "{}",
            invalid.document()
        );
        assert_eq!(
            invalid.document()["diagnostics"][0]["cause"],
            cause,
            "{}",
            invalid.document()
        );
    }
    let compile = json!({"format": "native-compile/1", "request": {
        "models": request["request"]["models"], "program": request["request"]["program"]}});
    let compile = fsl_command::command::compile(&fsl_command::command::CompileRequest::new(
        &ws.write("compile-missing.json", compile.to_string().as_bytes()),
    ))
    .map(|outcome| outcome.package_bytes().to_vec())
    .expect_err("ordinary compile still requires the configured clock");
    assert_eq!(
        compile.value().expect("refusal")["details"]["cause"],
        "missing-clock-selection"
    );
    assert_eq!(
        with.item(0)["record"]["result"],
        "proved",
        "{}",
        with.document()
    );
    assert_eq!(without.item(0), with.item(0), "{}", without.document());
    assert_eq!(without.item(1), with.item(1));
    let unavailable = without.item(2);
    assert_eq!(unavailable["request_index"], 2);
    assert_eq!(unavailable["claim_name"], "Unused");
    assert_eq!(
        unavailable["record"]["diagnostic"]["code"], "missing_declaration",
        "{unavailable}"
    );
    assert_eq!(
        unavailable["record"]["diagnostic"]["cause"], "missing-selection",
        "{unavailable}"
    );
    let reason = unavailable["record"]["diagnostic"]["detail"]["reason"]
        .as_str()
        .expect("the original refusal message");
    assert!(
        reason.contains("Unused") && reason.contains("bytes"),
        "{reason}"
    );
    assert!(!reason.contains("RawSourceRef"), "{reason}");
    assert_eq!(without.document()["category"], "refusal");
    assert_eq!(
        without.exit, 20,
        "the missing declarations contribute refusal"
    );
    assert_eq!(with.document()["category"], "internal-failure");
    assert_eq!(
        with.exit, 30,
        "FR-285 maps the configured sibling's existing internal failure to 30"
    );
    crate::analyze_cli_support::assert_no_nested_node_ids(&without.document());
    fsl_replay::read_outcome_document(
        &serde_json::to_vec(&without.document()).expect("outcome bytes"),
    )
    .expect("mixed available and unavailable declarations retain the strict outcome shape");
}

/// FR-128-AC-15: over the Counter world, the closure lasso at the initial state
/// (empty stem) replays to `reproduced-with-evaluated-witness` from the source
/// route and from the package route alike, for an item whose
/// `temporal.stutter_closure` is true, and both refuse the closure step at
/// `/loop/0/transition/type` for the same item without the flag. The package
/// route replays the lasso; a refusal there would not satisfy the criterion.
#[trace("TC-523", "FR-128-AC-15")]
#[test]
fn a_closure_lasso_replays_alike_on_the_source_and_the_package_routes() {
    use fsl_analyze::analyze::{PackageClauseSubject, TemporalItem};
    use fsl_eval::simulation::TransitionSystem;
    use fsl_replay::{ClosureStutter, Lasso, ModelTraceRefusal, ReplayRefusal, StepSite};

    let world = World::new(
        model_world::counter(),
        CONTRACT,
        INFINITE,
        &[Clause {
            activation: "on origin",
            formula: "always eventually holds(c.value = 3)",
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let node = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    let temporal = |selected: bool| TemporalItem {
        stutter_closure: Some(selected),
        fairness: node.clause().fairness().to_vec(),
        ..TemporalItem::default()
    };

    // The key of the initial state, the loop's entry.
    let binding = world.binding(&["c"]);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let system = fsl_eval::simulation::model::ModelSystem::new(
        fsl_eval::simulation::model::ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
            packages: binding.packages,
            snapshots: binding.snapshots,
            initial: binding.initial.clone(),
            universes: binding.universes.clone(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(
                ),
                observation: fsl_semantics::model::observation::ObservationLimits::default(),
                expansion: fsl_eval::simulation::model::ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: fsl_package::EmitLimits::fixture(),
            },
        },
        &mut exec,
    )
    .expect("the subject admits");
    let initial = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let entry = fsl_eval::simulation::StateKey::from_canonical_bytes(
        system
            .state_key(
                &initial,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &exec,
            )
            .expect("the state encodes")
            .0,
    );
    let payload = fsl_replay::TemporalCounterexample {
        initial_state: 0,
        prefix: Vec::new(),
        over_binding: Some(fsl_eval::model_subject::ModelInstance {
            population: world.extra.domain.key(world.extra.domain.population),
            key: "c".to_owned(),
        }),
        fairness: node.clause().fairness().to_vec(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: vec![ClosureStutter {
            site: StepSite::Loop(0),
            post_state: entry,
            delay: None,
        }],
    };

    let source = |selected: bool| {
        subject_with_native_budget(&world, ClauseExplorationLimits::default())
            .configured(temporal(selected))
            .replay_with_fixture_output(&payload, &filament_exact::Cancel::new())
    };
    let package = |selected: bool| {
        let mut replayed = None;
        over_package_route(&world, |input, bytes, supply| {
            replayed = Some(
                PackageClauseSubject::new(
                    input,
                    bytes,
                    supply,
                    world.binding(&["c"]),
                    AnalyzeLimits::published(DeadlineSupply::Unbounded),
                    &key,
                    ClauseExplorationLimits::default(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("the package holds the clause")
                .configured(temporal(selected))
                .replay_with_fixture_output(&payload, &filament_exact::Cancel::new()),
            );
        });
        replayed.expect("the package route ran")
    };

    let from_source = source(true).expect("the source route replays the closure lasso");
    let from_package = package(true).expect("the package route replays the closure lasso");
    for replay in [&from_source, &from_package] {
        assert!(matches!(
            replay.settlement(),
            ModelTraceObservation::Reproduced {
                value: ModelTraceValue::Truth(false),
                trace_position: Some(0),
            }
        ));
    }
    assert_eq!(from_source.hints(), from_package.hints());
    assert_eq!(from_source.terminals(), from_package.terminals());

    for refused in [source(false), package(false)] {
        let Err(ReplayRefusal::ModelTrace(refusal)) = refused else {
            panic!("an item that does not select the flag refuses the step: {refused:?}");
        };
        assert!(
            matches!(
                refusal.as_ref(),
                ModelTraceRefusal::ClosureStutter { pointer, .. }
                    if pointer == "/loop/0/transition/type"
            ),
            "{refusal:?}"
        );
    }
}

/// The doc of both closure round trips below, over the Counter world, where
/// no model step repeats, so the only loops that violate `formula` are closure
/// stutters. For an item that selects `stutter_closure` both routes settle it
/// `refuted`; the engine's lasso is the closure-only form after at least
/// `stem` model steps, it is written with the closure tag and the item's
/// `over` reference, read back by the auditor's reader, and the read-back
/// object, not the engine's, replays to a reproduction over each route.
fn closure_round_trip(formula: &str, stem: usize) {
    use fsl_analyze::analyze::{PackageClauseSubject, TemporalItem};

    let world = World::new(
        model_world::counter(),
        CONTRACT,
        INFINITE,
        &[Clause {
            activation: "on origin",
            formula,
        }],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let node = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    let temporal = || TemporalItem {
        stutter_closure: Some(true),
        fairness: node.clause().fairness().to_vec(),
        ..TemporalItem::default()
    };
    fn settle(item: fsl_analyze::analyze::AnalyzeItem<'_>) -> fsl_analyze::analyze::AnalyzeRecord {
        let mut engines = Engines::default();
        engines
            .with(Engine::model_check().expect("EN-1's own manifest is admitted"))
            .expect("one engine");
        {
            let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
                fsl_analyze::analyze::DeadlineSupply::Unbounded,
            );
            let mut output_admission =
                crate::analyze_cli_support::output_admission_for_limits(&output_limits);
            analyze_items(
                &engines,
                vec![item],
                &Cancel::new(),
                &TestRoot::new().exec(),
                fsl_replay::CertificationPolicy::AdmitAny,
                &mut output_admission,
            )
            .expect("the declared analysis output allowance admits this request")
        }
        .remove(0)
    }

    let source_subject = subject_with_native_budget(&world, ClauseExplorationLimits::default())
        .configured(temporal());
    let replay_subject = subject_with_native_budget(&world, ClauseExplorationLimits::default())
        .configured(temporal());
    let source = settle(source_subject.item(RequestIndex::new(0)));
    assert!(
        matches!(
            source.terminal().expect("a terminal record").value(),
            TerminalValue::Refuted
        ),
        "{source:?}"
    );
    let found = source
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample())
        .expect("the record carries the counterexample");
    assert!(found.closure_loop().is_some(), "{found:?}");

    assert!(found.prefix.len() >= stem, "{found:?}");

    // The auditor's reader reads FSpec FR-364's formula-kind, unfair subset
    // with a null `over_binding` (the item fixes the instance, never the
    // document), so the lasso is written unbound and the item's own instance
    // is restored on the read-back object before it replays.
    let mut unbound = found.fixture_copy();
    unbound.over_binding = None;
    let wire = fsl_replay::temporal_wire(&unbound, None, None).expect("the lasso is spelled");
    assert_eq!(wire["loop"][0]["transition"]["type"], "closure-stutter");
    assert_eq!(wire["loop"].as_array().map(Vec::len), Some(1));
    // The checked package's operations are the ones the lasso names.
    let operations = fsl_replay::OperationIdentities::from_identity_texts(
        unbound
            .prefix
            .iter()
            .map(|step| step.transition.operation()),
    );
    let mut read = fsl_replay::read_temporal_counterexample_in::<
        filament_semantic_value::model_transition::ModelTransition,
    >(&wire, &operations)
    .expect("the auditor's reader reads the written lasso");
    assert_eq!(
        &read, &unbound,
        "the reader returns the lasso the engine wrote"
    );
    read.over_binding = found.over_binding.clone();
    let reproduces =
        |replayed: Result<fsl_replay::ModelTraceReplayResult, fsl_replay::ReplayRefusal>| {
            assert!(
                matches!(
                    replayed.expect("the read-back lasso replays").settlement(),
                    ModelTraceObservation::Reproduced {
                        value: ModelTraceValue::Truth(false),
                        ..
                    }
                ),
                "the read-back lasso reproduces"
            );
        };
    reproduces(replay_subject.replay_with_fixture_output(&read, &filament_exact::Cancel::new()));

    over_package_route(&world, |input, bytes, supply| {
        let package = PackageClauseSubject::new(
            input,
            bytes,
            supply,
            world.binding(&["c"]),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &key,
            ClauseExplorationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package holds the clause")
        .configured(temporal());
        // The read-back lasso replays over the package bytes before the package
        // item settles, so a mismatch names its stage.
        reproduces(package.replay_with_fixture_output(&read, &filament_exact::Cancel::new()));
        let record = settle(package.item(RequestIndex::new(0)));
        // A package item that fails after its engine refuted names where: the
        // engine's value and the `over` reference its wire is spelled with.
        assert!(
            matches!(
                record.terminal().expect("a terminal record").value(),
                TerminalValue::Refuted
            ),
            "engine {:?}, over {:?}",
            record.model_check.as_ref().map(|model| model.value()),
            record.over_reference
        );
        assert_eq!(
            without_live_storage(&format!("{record:?}")),
            without_live_storage(&format!("{source:?}"))
        );
    });
}

/// `debug` with each storage owner's live byte count blanked: the two routes
/// run under their own owners, so that count is not part of the record.
fn without_live_storage(debug: &str) -> String {
    const COUNTER: &str = "live: Mutex { data: ";
    let mut parts = debug.split(COUNTER);
    let mut text = parts.next().unwrap_or_default().to_owned();
    for part in parts {
        text.push_str(COUNTER);
        text.push_str(part.trim_start_matches(|digit: char| digit.is_ascii_digit()));
    }
    text
}

/// FR-128-AC-14, AC-15 with FR-1030-AC-6's mechanism (`StuckTwo`'s shape): the
/// violation is the closure stutter at the initial state.
#[trace("TC-523", "FR-128-AC-14", "FR-128-AC-15")]
#[trace("TC-2920", "FR-1030-AC-6")]
#[test]
fn a_closure_violation_settles_refuted_through_its_written_and_replayed_lasso() {
    closure_round_trip("always eventually holds(c.value = 3)", 0);
}

/// FR-1030-AC-7's mechanism (`PendingTwo`'s shape): the violation is the
/// closure stutter after one real step to value 1, so the written lasso keeps
/// that step before its closure-only loop.
#[trace("TC-523", "FR-128-AC-14")]
#[trace("TC-2920", "FR-1030-AC-7")]
#[test]
fn a_closure_violation_after_a_real_step_settles_refuted_through_its_replayed_lasso() {
    closure_round_trip(
        "always (holds(c.value = 1) implies eventually holds(c.value = 3))",
        1,
    );
}

/// FR-255-AC-57: every replay request the analysis builds carries the run's
/// `i2.*` bounds through the one helper, and no setting native replay
/// refuses (FR-255-AC-52).
#[trace("FR-255-AC-57")]
#[test]
fn the_replay_stage_limits_are_the_runs_i2_bounds_and_nothing_else() {
    use fsl_foundation::SettingLimits;
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut expected = std::collections::BTreeMap::new();
    for (offset, (setting, _)) in limits.read.bounds().into_iter().enumerate() {
        let bound = 7 + offset as u64;
        assert!(limits.read.set_bound(setting, bound));
        expected.insert(setting.name().to_owned(), bound);
    }
    let carried = limits.replay_stage_limits();
    assert_eq!(carried, expected);
    assert!(carried.keys().all(|name| name.starts_with("i2.")));
    assert_eq!(carried.len(), 8);
    // The request decodes every entry: none is refused as unknown.
    let _decoded = carried
        .iter()
        .try_fold(
            fsl_replay::StageLimits::default(),
            |limits, (name, bound)| limits.with_named(name, *bound),
        )
        .expect("replay carries every i2 setting");
}

/// Whether `value` ends with the call `name`..`)`, whose parentheses balance
/// at the value's last character, so no adapter follows the call.
fn ends_with_call(value: &str, name: &str) -> bool {
    let Some(start) = value.find(name) else {
        return false;
    };
    let mut depth = 0_usize;
    for (offset, character) in value[start + name.len() - 1..].char_indices() {
        match character {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth == 0 {
                    return start + name.len() - 1 + offset + 1 == value.len();
                }
            }
            _ => {}
        }
    }
    false
}

/// FR-255-AC-57: the call matcher of the site lint refuses a call followed by
/// an adapter that could empty the map.
#[trace("FR-255-AC-57")]
#[test]
fn the_stage_limits_site_lint_refuses_a_call_with_a_trailing_adapter() {
    let name = ".replay_stage_limits_with_zone_certificate(";
    assert!(ends_with_call(
        "read.limits.replay_stage_limits_with_zone_certificate(c.is_some())",
        name
    ));
    assert!(!ends_with_call(
        "read.limits.replay_stage_limits_with_zone_certificate(c).into_iter().filter(|_| false).collect()",
        name
    ));
}

/// FR-255-AC-57 at every site that builds a replay request: each
/// `stage_limits` member of a replay request in these files is built by
/// `replay_stage_limits()` of the run's limits, never an empty or default
/// literal. The count of sites is not pinned. The state-graph and hyper-route
/// sites need a whole model-check run to reach, so this guards them (and the
/// shape-based clause site) against reverting to an empty map.
#[trace("FR-255-AC-57")]
#[test]
fn every_replay_request_site_carries_the_runs_stage_limits() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("src/analyze");
    let mut sites = 0;
    for file in ["clause_item.rs", "state_graph_item.rs", "hyper_route.rs"] {
        let source = std::fs::read_to_string(root.join(file)).expect("the site source");
        let mut lines = source.lines();
        while let Some(line) = lines.next() {
            let Some(first) = line.trim().strip_prefix("stage_limits:") else {
                continue;
            };
            sites += 1;
            // A formatted member may continue over several lines, up to the
            // comma that ends it.
            let mut value = first.trim().to_owned();
            while !value.ends_with(',') {
                let Some(next) = lines.next() else { break };
                value.push_str(next.trim());
            }
            let value = value.trim_end_matches(',');
            // The run's helper, or its zone-certificate form, which extends
            // the same `replay_stage_limits()` map with the check bounds. The
            // call must end the value: nothing may follow its closing paren.
            assert!(
                value.ends_with(".replay_stage_limits()")
                    || ends_with_call(value, ".replay_stage_limits_with_zone_certificate("),
                "{file}: a replay request's stage_limits is `{value}`, not the run's replay_stage_limits()"
            );
        }
    }
    assert!(sites > 0, "the scan found no replay request site");
}

/// Both public caller routes retain the original requested/deadline cause;
/// an honest witness still reproduces under the corresponding live handle.
#[trace("FR-128-AC-20")]
#[test]
fn source_and_package_model_replay_preserve_the_original_cancellation() {
    let world = world();
    let record = run_with_native_budget(&world, ClauseExplorationLimits::default());
    let payload = record
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample())
        .expect("the actual violated clause carries its native witness");
    let node = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    let source = subject_with_native_budget(&world, ClauseExplorationLimits::default());
    assert!(matches!(
        source
            .replay_with_fixture_output(payload, &Cancel::new())
            .expect("the uncancelled source witness replays")
            .settlement(),
        ModelTraceObservation::Reproduced { .. }
    ));
    for cause in [
        filament_exact::CancelCause::Requested,
        filament_exact::CancelCause::Deadline,
    ] {
        let fixture = cancelled_fixture(cause);
        let cancel = fixture.bounds().cancel();
        assert_replay_cancelled(source.replay_with_fixture_output(payload, cancel), cause);
        assert_eq!(cancel.cause(), Some(cause));
    }
    over_package_route(&world, |input, bytes, supply| {
        let package = fsl_analyze::analyze::PackageClauseSubject::new(
            input,
            bytes,
            supply,
            world.binding(&["c"]),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &key,
            ClauseExplorationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the admitted package owns the actual clause");
        assert!(matches!(
            package
                .replay_with_fixture_output(payload, &Cancel::new())
                .expect("the uncancelled package witness replays")
                .settlement(),
            ModelTraceObservation::Reproduced { .. }
        ));
        for cause in [
            filament_exact::CancelCause::Requested,
            filament_exact::CancelCause::Deadline,
        ] {
            let fixture = cancelled_fixture(cause);
            let cancel = fixture.bounds().cancel();
            assert_replay_cancelled(package.replay_with_fixture_output(payload, cancel), cause);
            assert_eq!(cancel.cause(), Some(cause));
        }
    });
}

/// Cancellation precedes real producer emission and package-byte admission;
/// live calls still return their original typed factory denials.
#[trace("FR-128-AC-20")]
#[test]
fn pre_cancelled_model_factories_refuse_before_zero_byte_denials() {
    let world = world();
    let record = run_with_native_budget(&world, ClauseExplorationLimits::default());
    let payload = record
        .model_check
        .as_ref()
        .and_then(|model| model.counterexample())
        .expect("a genuine model counterexample");
    let node = &world.package.checked().temporal_clauses()[0];
    let key = occurrence(node);
    let mut source_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    source_limits.subject.emit = fsl_package::EmitLimits::new(0);
    let source = ClauseSubject::new(
        &fsl_analyze::analyze::RunInput::source(&world.package),
        world.binding(&["c"]),
        source_limits,
        &world.extra.provision,
        &key,
        ClauseExplorationLimits::default(),
    )
    .expect("the checked source owns the clause before replay emission");
    assert!(matches!(
        source.replay_with_fixture_output(payload, &Cancel::new()),
        Err(fsl_replay::ReplayRefusal::Fault(_))
    ));
    for cause in [
        filament_exact::CancelCause::Requested,
        filament_exact::CancelCause::Deadline,
    ] {
        let fixture = cancelled_fixture(cause);
        let cancel = fixture.bounds().cancel();
        assert_replay_cancelled(source.replay_with_fixture_output(payload, cancel), cause);
        assert_eq!(cancel.cause(), Some(cause));
    }
    over_package_route(&world, |input, bytes, supply| {
        let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
        limits.replay.input_bytes = 0;
        let package = fsl_analyze::analyze::PackageClauseSubject::new(
            input,
            bytes,
            supply,
            world.binding(&["c"]),
            limits,
            &key,
            ClauseExplorationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the native package owns the clause before replay byte admission");
        assert!(matches!(
            package.replay_with_fixture_output(payload, &Cancel::new()),
            Err(fsl_replay::ReplayRefusal::Request(
                fsl_replay::ReplayRequestRefusal::BoundExceeded(fsl_replay::BoundExceeded {
                    bound: 0,
                    ..
                })
            ))
        ));
        for cause in [
            filament_exact::CancelCause::Requested,
            filament_exact::CancelCause::Deadline,
        ] {
            let fixture = cancelled_fixture(cause);
            let cancel = fixture.bounds().cancel();
            assert_replay_cancelled(package.replay_with_fixture_output(payload, cancel), cause);
            assert_eq!(cancel.cause(), Some(cause));
        }
    });
}
