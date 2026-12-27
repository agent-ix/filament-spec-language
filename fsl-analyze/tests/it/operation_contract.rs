// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-483 and FR-485 (TC-972, TC-974): the `operation-contract` check
//! arm over ADR-022 §7.1's `ConfigVersion` model (`versionNumber: Int[0, 3]`,
//! operation `attemptUpdate`), with the universe `{a}`.
//!
//! The arm evaluates the claim at every initial state and at every pre-state
//! of the declared types: `a` absent, or a `ConfigVersion` with each of the
//! four values.

mod false_claim;
mod implementation;

use std::num::NonZeroU64;

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_exact::Cancel;
use filament_semantic_value::temporal::StateClauseKind;
use fsl_analyze::analyze::{analyze_items, contract_item, AnalyzeItem, AnalyzeRecord, Engines};
use fsl_analyze::contract_check::{manifest, ContractRequest, ContractTarget};
use fsl_engine_kernel::contract_selection::select_contract;
use fsl_eval::simulation::model::{ModelSimulationRequest, ModelSystem, PopulationUniverse};
use fsl_foundation::RequestIndex;
use fsl_replay::contract_check::{
    CaseVerdict, ContractCase, ContractCounterexampleDocument, ContractObligation,
    ContractSelection, ReadDocument,
};
use fsl_replay::{
    Certification, IncompleteCause, InconclusiveCause, ModelCheckLimit, OccurrenceKey, ProofBasis,
    ReportedInconclusiveCause, TerminalValue, UnavailabilityCause,
};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_origin, fixture_storage, FixtureCheckedCopy, FixtureNumberExt,
};
use fsl_semantics::model::observation::{document_reference, DocumentProvision};
use ix_trace_rs::trace;

use crate::graph_world::{
    config_kernel_world_over, config_version, config_world_over, World, CONFIG_CONTRACT,
};
use crate::prob_world::source_population;
use crate::source_value_support::source_color;

/// The world with `extra` declarations and one initial state `a` at
/// `start`.
fn world(extra: &str, start: i64) -> World {
    config_world_over(extra, "", &["a"], &[vec![start]])
}

/// The claim occurrence of the state clause `name`.
fn clause(world: &World, name: &str) -> OccurrenceKey {
    let clause = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == name)
        .unwrap_or_else(|| panic!("the clause {name} is checked"));
    OccurrenceKey::new(clause.identity().clone(), clause.claim().clone())
}

fn run(world: &World, claim: &OccurrenceKey, max_cases: Option<u64>) -> AnalyzeRecord {
    run_over(world, claim, max_cases, &["a"]).0
}

/// [`run`] over the universe `keys`.
fn run_over(
    world: &World,
    claim: &OccurrenceKey,
    max_cases: Option<u64>,
    keys: &[&str],
) -> (AnalyzeRecord, fsl_foundation::budget::OutputAdmission) {
    let request = select_contract(&world.package, claim, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .map(|selected| ContractRequest {
            package: Some(&world.package),
            input: None,
            claim: selected,
            subject: world.subject(keys).simulation,
            abstract_subject: None,
            max_cases: max_cases.and_then(NonZeroU64::new),
        });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    let record = analyze_items(
        &Engines::fsl().expect("the linked engines register"),
        vec![contract_item(
            RequestIndex::new(0),
            &world.package,
            claim,
            request,
            &[],
            *analysis_root.bounds().limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    (record, output_admission)
}

fn terminal(record: &AnalyzeRecord) -> &TerminalValue {
    record
        .terminal()
        .expect("the item settles a terminal record")
        .value()
}

fn assert_proved(record: &AnalyzeRecord) {
    let TerminalValue::Proved {
        basis,
        certification,
    } = terminal(record)
    else {
        panic!("expected proved: {:?}", terminal(record));
    };
    assert_eq!(*basis, ProofBasis::Exhaustive);
    assert_eq!(*certification, Certification::Uncertified);
}

fn assert_same_terminal_record(
    actual: &fsl_replay::TerminalRecord,
    expected: &fsl_replay::TerminalRecord,
    _output_owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.request_index(), expected.request_index());
    assert_eq!(actual.backend(), expected.backend());
    assert_eq!(actual.diagnostic(), expected.diagnostic());
    assert_eq!(
        actual.protocol_analysis_key(),
        expected.protocol_analysis_key()
    );
    assert!(actual.protocol_analysis_root().is_none());
    assert!(expected.protocol_analysis_root().is_none());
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
        actual.settled_by_disposition(),
        expected.settled_by_disposition()
    );
    assert_eq!(
        actual.disposition_detail().is_some(),
        expected.disposition_detail().is_some()
    );
    assert_eq!(
        actual.diagnostic_detail().is_some(),
        expected.diagnostic_detail().is_some()
    );
    assert_eq!(
        actual.replay_result().is_some(),
        expected.replay_result().is_some()
    );
    assert_eq!(
        actual.load_buffering_diagnostics().is_some(),
        expected.load_buffering_diagnostics().is_some()
    );
    let actual_warnings: Vec<_> = actual.warnings().collect();
    let expected_warnings: Vec<_> = expected.warnings().collect();
    assert_eq!(actual_warnings.len(), expected_warnings.len());
    let comparison_root = crate::route::TestRoot::new();
    for (actual, expected) in actual_warnings.iter().zip(&expected_warnings) {
        assert!(actual
            .equal_using(expected, comparison_root.bounds())
            .unwrap());
    }
    match (actual.value(), expected.value()) {
        (
            TerminalValue::Proved {
                basis: actual_basis,
                certification: actual_certification,
            },
            TerminalValue::Proved {
                basis: expected_basis,
                certification: expected_certification,
            },
        ) => {
            assert_eq!(actual_basis, expected_basis);
            assert_eq!(actual_certification, expected_certification);
        }
        _ => panic!("both state-clause records must retain their proved values"),
    }
}

#[trace("TC-1302", "TC-115", "FR-507-AC-2", "FR-057-AC-11")]
#[test]
fn an_inapplicable_request_does_not_change_the_state_clause_record() {
    let world = world("invariant Stable using v on Config::ConfigVersion at current { self.versionNumber <= 3 }\n", 0);
    let claim = clause(&world, "Stable");
    let baseline = run(&world, &claim, None);

    let request = select_contract(&world.package, &claim, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .map(|selected| ContractRequest {
            package: Some(&world.package),
            input: None,
            claim: selected,
            subject: world.subject(&["a"]).simulation,
            abstract_subject: None,
            max_cases: None,
        });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    let records = analyze_items(
        &Engines::fsl().expect("the linked engines register"),
        vec![
            contract_item(
                RequestIndex::new(0),
                &world.package,
                &claim,
                request,
                &[],
                *analysis_root.bounds().limits(),
            ),
            AnalyzeItem::unadapted(
                RequestIndex::new(1),
                Capability::FiniteReplay,
                Some(DeclarationFamily::StateModel),
            ),
        ],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");

    assert_eq!(records.len(), 2);
    assert_eq!(records[0].request_index, RequestIndex::new(0));
    assert_same_terminal_record(
        records[0].terminal().expect("the state clause settles"),
        baseline
            .terminal()
            .expect("the baseline state clause settles"),
        &mut output_admission,
    );
    assert_eq!(records[1].request_index, RequestIndex::new(1));
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &records[1].settlement
    else {
        panic!("finite-replay on a state claim is inapplicable");
    };
    assert_eq!(
        disposed
            .diagnostic
            .as_ref()
            .map(|diagnostic| diagnostic.code),
        Some(filament_semantic_value::catalog::CatalogCode::new(
            "invalid_capability",
            "inapplicable-kind"
        ))
    );
}

fn refuted(record: &AnalyzeRecord) -> &fsl_replay::contract_check::ContractCounterexample {
    assert!(
        matches!(terminal(record), TerminalValue::Refuted),
        "expected refuted: {:?}",
        record.settlement
    );
    let counterexample = record
        .contract_check
        .as_deref()
        .expect("a refuted item keeps its counterexample");
    assert!(!counterexample.bound, "the arm's own oracle is unbound");
    counterexample
}

fn version(state: &fsl_semantics::model::state::ModelState) -> i64 {
    let objects = state.populations.values().next().expect("one population");
    let object = objects.get("a").expect("a is present");
    let filament_exact::Value::Integer(value) =
        &**object.fields.values().next().expect("one field")
    else {
        panic!("an integer field");
    };
    let value = value
        .fixture_to_string()
        .parse::<u64>()
        .expect("a nonnegative version");
    i64::try_from(value).expect("a small value")
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-2")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-1")]
#[test]
fn an_invariant_that_holds_initially_and_is_preserved_is_proved() {
    // attemptUpdate moves 0 -> 1 -> 2 -> 0: every pre-state at most 2 stays
    // at most 2.
    let world = world(
        "invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        0,
    );
    assert_proved(&run(&world, &clause(&world, "Small"), None));
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-2")]
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-3")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-1")]
#[test]
fn an_operation_that_breaks_an_invariant_from_a_satisfying_pre_state_is_refuted() {
    // The pre-state versionNumber = 1 satisfies the invariant and is not
    // reachable from the initial state 0 only through it: preservation is
    // over the declared types, not the reachable states.
    let world = world(
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n",
        0,
    );
    let record = run(&world, &clause(&world, "Low"), None);
    let counterexample = refuted(&record);
    assert_eq!(counterexample.obligation, ContractObligation::Preservation);
    assert_eq!(counterexample.violated, clause(&world, "Low"));
    let [execution] = counterexample.executions.as_slice() else {
        panic!("one execution");
    };
    assert_eq!(version(&execution.pre_state), 1);
    assert_eq!(
        version(execution.post_state.as_ref().expect("a post-state")),
        2
    );
    assert!(execution.transition.is_some());
    assert!(execution.operation.is_some(), "the operation's anchor");
}

#[trace("TC-770", "FR-286-AC-14")]
#[test]
fn a_refuted_contract_item_is_spelled_and_its_counterexample_replays() {
    let world = world(
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n",
        0,
    );
    let claim = clause(&world, "Low");
    let selected = select_contract(&world.package, &claim, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .expect("selects");
    let (record, mut output_admission) = run_over(&world, &claim, None, &["a"]);
    let (mut records, counterexamples) = fsl_analyze::analyze::split_records(
        vec![record],
        &world.package,
        &crate::route::TestRoot::new().exec(),
    );
    let [item] = counterexamples.as_slice() else {
        panic!("one refuted item");
    };
    let wire = item
        .wire
        .as_ref()
        .expect("a contract counterexample is spelled");
    assert_eq!(wire["type"], "contract-counterexample");
    assert_eq!(wire["obligation"], "preservation");
    assert_eq!(wire["bound"], false);
    assert!(wire["violated"]["node"].is_object() || wire["violated"]["node"].is_string());
    assert_eq!(wire["violated"]["occurrence"]["ordinal"], 0);
    let [execution] = wire["executions"]
        .as_array()
        .expect("executions")
        .as_slice()
    else {
        panic!("one execution");
    };
    assert!(execution["operation"].is_object() || execution["operation"].is_string());
    assert_eq!(execution["pre_state"]["type"], "record");
    assert_eq!(execution["post_state"]["type"], "record");
    assert_ne!(execution["pre_state"], execution["post_state"]);
    assert!(execution["result"].is_null() || execution["result"].is_object());
    assert!(execution["arguments"].is_array());
    // The document carries it, and the recorded execution replays.
    let document = fsl_analyze::analyze::analyze_document(
        &mut records,
        &counterexamples,
        &crate::route::TestRoot::new().exec(),
        &mut output_admission,
    )
    .expect("a refuted item with its counterexample");
    let written: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document)
            .expect("the edge writer serializes the outcome"),
    )
    .expect("outcome JSON");
    assert_eq!(written["items"][0]["counterexample"], *wire);
    let fsl_analyze::analyze::Counterexample::Contract(counterexample) = &item.counterexample
    else {
        panic!("a contract counterexample");
    };
    let subject_for_replay = world.subject(&["a"]).simulation;
    let checked =
        fsl_replay::checked_subject(&subject_for_replay, Vec::new()).expect("checked owner");
    let system = ModelSystem::new(
        subject_for_replay,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let target = ContractTarget::new(
        selected,
        &world.package,
        &system,
        None,
        &crate::route::TestRoot::new().exec(),
    )
    .expect("no fault")
    .expect("decided");
    assert!(fsl_replay::contract_check::replay_contract_counterexample(
        &replay_request(&checked, target.claim()),
        counterexample,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap()
    .is_some());
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-2")]
#[test]
fn an_initial_state_that_breaks_an_invariant_is_refuted_with_no_operation() {
    let world = world(
        "invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        3,
    );
    let record = run(&world, &clause(&world, "Small"), None);
    let counterexample = refuted(&record);
    assert_eq!(counterexample.obligation, ContractObligation::InitialState);
    let [execution] = counterexample.executions.as_slice() else {
        panic!("one execution");
    };
    assert!(execution.operation.is_none());
    assert!(execution.transition.is_none());
    assert_eq!(version(&execution.pre_state), 3);
}

/// The wire document of the one refuted item of `world`'s claim `name`.
fn written(world: &World, name: &str) -> serde_json::Value {
    written_over(world, name, &["a"])
}

/// [`written`] over the universe `keys`.
fn written_over(world: &World, name: &str, keys: &[&str]) -> serde_json::Value {
    let (record, _output_admission) = run_over(world, &clause(world, name), None, keys);
    let (_, counterexamples) = fsl_analyze::analyze::split_records(
        vec![record],
        &world.package,
        &crate::route::TestRoot::new().exec(),
    );
    let [found] = counterexamples.as_slice() else {
        panic!("one refuted item");
    };
    found.wire.clone().expect("the violation is spelled")
}

/// The typed document written from the genuine counterexample by the native target.
fn received_document(world: &World, name: &str, keys: &[&str]) -> ContractCounterexampleDocument {
    let claim = clause(world, name);
    let (record, _) = run_over(world, &claim, None, keys);
    let root = crate::route::TestRoot::new();
    let mut ctx = root.exec();
    let selected = select_contract(&world.package, &claim, ctx.bounds(), ctx.builder())
        .expect("the selection fits fixture bounds")
        .expect("selects");
    let system = ModelSystem::new(world.subject(keys).simulation, &mut ctx)
        .expect("the original subject admits");
    let target = ContractTarget::new(selected, &world.package, &system, None, &ctx)
        .expect("the original target fits fixture bounds")
        .expect("the original target is supported");
    let document = target
        .document(refuted(&record), &ctx)
        .expect("the original counterexample is spelled");
    assert_eq!(
        serde_json::to_value(&document).unwrap(),
        record
            .contract_check
            .as_ref()
            .unwrap()
            .wire
            .as_ref()
            .unwrap()
            .clone()
    );
    document
}

const LOW: &str =
    "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n";

/// FSpec FR-485-AC-15, AC-16: a `preservation` state is the record named by
/// the context's declaration-key text, the context object's fields first and
/// the population map after, and the execution names its receiver.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-15")]
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-16")]
#[test]
fn a_preservation_state_is_the_record_of_the_context_with_its_receiver_named() {
    let world = world(LOW, 0);
    let wire = written(&world, "Low");
    let execution = &wire["executions"][0];
    let reference = &execution["context_object"];
    assert_eq!(reference["type"], "reference", "{execution}");
    for member in ["pre_state", "post_state"] {
        let state = &execution[member];
        assert_eq!(state["type"], "record", "{state}");
        let name = state["name"].as_str().expect("a name");
        let key: serde_json::Value = serde_json::from_str(name).expect("a declaration-key text");
        assert_eq!(key["package"], "test/config", "{name}");
        let fields = state["fields"].as_array().expect("fields");
        // The object's field, then the population `config_history`.
        assert_eq!(fields.len(), 2, "{state}");
        assert_eq!(
            fields[0]["name"]
                .as_str()
                .map(|n| n.ends_with("versionNumber")),
            Some(true)
        );
        assert_eq!(fields[1]["name"], "config_history", "{state}");
        let entries = fields[1]["value"]["entries"].as_array().expect("entries");
        assert!(
            entries.iter().any(|entry| entry["key"] == *reference),
            "the map holds the context object: {state}"
        );
    }
    assert!(execution.get("abstract_arguments").is_none(), "{execution}");
}

/// FSpec FR-485-AC-16: an `initial-state` violation names the violating
/// object, and the first part of the state is that object's record.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-16")]
#[test]
fn an_initial_state_violation_names_its_object_as_the_context_object() {
    let world = world(
        "invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        3,
    );
    let wire = written(&world, "Small");
    let execution = &wire["executions"][0];
    assert_eq!(wire["obligation"], "initial-state");
    assert!(execution["operation"].is_null(), "{execution}");
    assert_eq!(
        execution["context_object"]["type"], "reference",
        "{execution}"
    );
    let state = &execution["pre_state"];
    let fields = state["fields"].as_array().expect("fields");
    let entries = fields[1]["value"]["entries"].as_array().expect("entries");
    let held = entries
        .iter()
        .find(|entry| entry["key"] == execution["context_object"])
        .expect("the map holds the context object");
    assert_eq!(held["value"]["fields"][0], fields[0], "{state}");
}

/// FSpec FR-485-AC-19, AC-18: the replay boundary reads the written document
/// under the strict rules and reproduces it; a document whose context object
/// is dropped, or whose population is not a map, does not reproduce.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-18")]
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-19")]
#[test]
fn the_replay_boundary_reproduces_the_written_document_and_refuses_a_broken_one() {
    let world = world(LOW, 0);
    let claim = clause(&world, "Low");
    let document = received_document(&world, "Low", &["a"]);
    let subject_for_replay = world.subject(&["a"]).simulation;
    let checked =
        fsl_replay::checked_subject(&subject_for_replay, Vec::new()).expect("checked owner");
    let read = |document: &ContractCounterexampleDocument| {
        fsl_replay::contract_check::read_contract_counterexample_document(
            &replay_request(&checked, &claim),
            document,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("no fault")
    };
    assert!(matches!(read(&document), ReadDocument::Reproduced(_)));

    let mut nulled = document.clone();
    nulled.executions[0].context_object = None;
    assert!(matches!(read(&nulled), ReadDocument::NotReproduced(_)));

    let mut not_a_map = document.clone();
    not_a_map.executions[0].pre_state["fields"][1]["value"] =
        serde_json::json!({"type": "set", "elements": []});
    // The refusal is the strict reading of the context the record names.
    assert!(matches!(
        read(&not_a_map),
        ReadDocument::NotReproduced(Some(
            fsl_replay::contract_check::state_read::StateRecordRefusal::MemberForm
        ))
    ));

    let wire = serde_json::to_value(&nulled).unwrap();
    assert_eq!(
        wire["executions"][0].get("context_object"),
        Some(&serde_json::Value::Null),
        "the required nullable context has a wire member"
    );
}

/// The contract target of `world`'s claim `name` over its universe `keys`.
fn read_received(
    world: &World,
    name: &str,
    keys: &[&str],
    document: &ContractCounterexampleDocument,
) -> fsl_replay::contract_check::ReadDocument {
    let subject_for_replay = world.subject(keys).simulation;
    let checked =
        fsl_replay::checked_subject(&subject_for_replay, Vec::new()).expect("checked owner");
    fsl_replay::contract_check::read_contract_counterexample_document(
        &replay_request(&checked, &clause(world, name)),
        document,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("no fault")
}

/// FSpec FR-485-AC-18: replay evaluates the `initial-state` obligation at
/// the object `context_object` names in the recorded state. In an initial
/// state where both `a` and `b` break `Small`, the arm names `a`; a received
/// counterexample naming `b`, with `b`'s record as the first part, is a
/// violation the records reproduce although the arm would not write it.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-18")]
#[test]
fn an_initial_state_counterexample_is_replayed_at_the_object_its_records_name() {
    use fsl_replay::contract_check::ReadDocument;
    const SMALL: &str =
        "invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n";
    let world = config_world_over(SMALL, "", &["a", "b"], &[vec![3, 3]]);
    let document = received_document(&world, "Small", &["a", "b"]);
    assert_eq!(document.obligation, ContractObligation::InitialState);
    let execution = &document.executions[0];
    let entries = execution.pre_state["fields"][1]["value"]["entries"]
        .as_array()
        .expect("the population map");
    let other = entries
        .iter()
        .find(|entry| Some(&entry["key"]) != execution.context_object.as_ref())
        .expect("the population holds a second object");
    let mut renamed = document.clone();
    renamed.executions[0].context_object = Some(other["key"].clone());
    renamed.executions[0].pre_state["fields"][0] = other["value"]["fields"][0].clone();
    assert!(
        matches!(
            read_received(&world, "Small", &["a", "b"], &renamed),
            ReadDocument::Reproduced(_)
        ),
        "the records name b, where Small is false"
    );

    // The same records naming an object at which Small holds do not
    // reproduce: the obligation is evaluated at that object only.
    let world = config_world_over(SMALL, "", &["a", "b"], &[vec![3, 0]]);
    let document = received_document(&world, "Small", &["a", "b"]);
    let execution = &document.executions[0];
    let entries = execution.pre_state["fields"][1]["value"]["entries"]
        .as_array()
        .expect("the population map");
    let other = entries
        .iter()
        .find(|entry| Some(&entry["key"]) != execution.context_object.as_ref())
        .expect("the population holds a second object");
    let mut renamed = document.clone();
    renamed.executions[0].context_object = Some(other["key"].clone());
    renamed.executions[0].pre_state["fields"][0] = other["value"]["fields"][0].clone();
    assert!(matches!(
        read_received(&world, "Small", &["a", "b"], &renamed),
        ReadDocument::NotReproduced(_)
    ));
    assert!(matches!(
        read_received(&world, "Small", &["a", "b"], &document),
        ReadDocument::Reproduced(_)
    ));
}

/// Add one object of version 0 under each missing key, in canonical key order.
fn with_idle_objects(state: &mut serde_json::Value, keys: &[&str]) {
    let entries = state["fields"][1]["value"]["entries"]
        .as_array_mut()
        .expect("the population map");
    let template = entries[0].clone();
    for key in keys {
        // A reference identity is the hexadecimal of its UTF-8 bytes.
        let identity: String = key.bytes().map(|byte| format!("{byte:02x}")).collect();
        if entries
            .iter()
            .any(|entry| entry["key"]["identity"] == identity.as_str())
        {
            continue;
        }
        let mut entry = template.clone();
        entry["key"]["identity"] = serde_json::Value::String(identity);
        entry["value"]["fields"][0]["value"] = serde_json::json!({"type": "integer", "value": "0"});
        entries.push(entry);
    }
    // The references differ only in identity, so their RFC 8785 order is
    // the order of the identities.
    entries.sort_by(|left, right| {
        left["key"]["identity"]
            .as_str()
            .cmp(&right["key"]["identity"].as_str())
    });
}

/// FSpec FR-485-AC-18, "Replay": a `preservation` counterexample replays the
/// one application it records, at its receiver, from the recorded pre-state.
/// Its pre-state holds four objects; under a candidate budget that the walk
/// over every receiver of that state exceeds, the recorded application at
/// its receiver alone still reproduces, and the same document with another
/// post-state does not.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-18")]
#[test]
fn a_step_counterexample_replays_its_recorded_application_alone() {
    let keys = ["a", "b", "c", "d"];
    let world = config_world_over(LOW, "", &keys, &[vec![0, 0, 0, 0]]);
    let mut received = received_document(&world, "Low", &keys);
    assert_eq!(received.obligation, ContractObligation::Preservation);
    with_idle_objects(&mut received.executions[0].pre_state, &keys);
    with_idle_objects(
        received.executions[0]
            .post_state
            .as_mut()
            .expect("the recorded post-state"),
        &keys,
    );
    let claim = clause(&world, "Low");
    let mut subject = world.subject(&keys).simulation;
    // One application's argument vector and candidate post-states fit; the
    // applications at all four receivers do not.
    subject.limits.expansion = fsl_eval::simulation::model::ExpansionLimits { max_candidates: 8 };
    let subject_for_replay = subject;
    let checked =
        fsl_replay::checked_subject(&subject_for_replay, Vec::new()).expect("checked owner");
    let read = |document: &ContractCounterexampleDocument| {
        fsl_replay::contract_check::read_contract_counterexample_document(
            &replay_request(&checked, &claim),
            document,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("no fault")
    };
    assert!(
        matches!(read(&received), ReadDocument::Reproduced(_)),
        "{received:?}"
    );

    // The receiver at 3 after `attemptUpdate` from 1: not an outcome of it.
    let mut other_post = received.clone();
    let receiver = other_post.executions[0]
        .context_object
        .clone()
        .expect("the receiver");
    let post = other_post.executions[0]
        .post_state
        .as_mut()
        .expect("the recorded post-state");
    let three = serde_json::json!({"type": "integer", "value": "3"});
    post["fields"][0]["value"] = three.clone();
    for entry in post["fields"][1]["value"]["entries"]
        .as_array_mut()
        .expect("the population map")
    {
        if entry["key"] == receiver {
            entry["value"]["fields"][0]["value"] = three.clone();
        }
    }
    assert!(matches!(read(&other_post), ReadDocument::NotReproduced(_)));
}

/// FSpec FR-485-AC-18, "Replay": a precondition `definedness`
/// counterexample replays the one application it records, at its receiver,
/// from the recorded pre-state. `Ratio` is undefined at version 2; the
/// pre-state holds four objects and the candidate budget admits fewer
/// argument vectors than the walk over every receiver needs, yet the
/// recorded application alone reproduces. The same records naming another
/// receiver, at version 0 where `Ratio` is defined, do not.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-18")]
#[test]
fn a_precondition_counterexample_replays_its_recorded_application_alone() {
    let keys = ["a", "b", "c", "d"];
    let world = config_kernel_world_over(
        "",
        "pre Ratio using v on Config::ConfigVersion::attemptUpdate \
         { quotient(2 - self.versionNumber) >= 0 }\n",
        &keys,
        &[vec![0, 0, 0, 0]],
    );
    let mut received = received_document(&world, "Ratio", &keys);
    assert_eq!(received.obligation, ContractObligation::Definedness);
    assert!(received.executions[0].post_state.is_none(), "{received:?}");
    with_idle_objects(&mut received.executions[0].pre_state, &keys);
    let claim = clause(&world, "Ratio");
    let mut subject = world.subject(&keys).simulation;
    // One argument vector fits; the vectors at all four receivers do not.
    subject.limits.expansion = fsl_eval::simulation::model::ExpansionLimits { max_candidates: 2 };
    let subject_for_replay = subject;
    let checked =
        fsl_replay::checked_subject(&subject_for_replay, Vec::new()).expect("checked owner");
    let read = |document: &ContractCounterexampleDocument| {
        fsl_replay::contract_check::read_contract_counterexample_document(
            &replay_request(&checked, &claim),
            document,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("no fault")
    };
    assert!(
        matches!(read(&received), ReadDocument::Reproduced(_)),
        "{received:?}"
    );

    // Another receiver, at version 0: its record as the first part.
    let mut other = received.clone();
    let execution = &mut other.executions[0];
    let receiver = execution.context_object.clone().expect("the receiver");
    let idle = execution.pre_state["fields"][1]["value"]["entries"]
        .as_array()
        .expect("the population map")
        .iter()
        .find(|entry| entry["key"] != receiver)
        .expect("another object")
        .clone();
    execution.context_object = Some(idle["key"].clone());
    execution.pre_state["fields"][0] = idle["value"]["fields"][0].clone();
    assert!(matches!(read(&other), ReadDocument::NotReproduced(_)));
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-4")]
#[test]
fn an_unbound_postcondition_undefined_at_a_case_is_refuted_for_definedness() {
    // 2 div (2 - v) is undefined at the post-state v = 2.
    let world = config_kernel_world_over(
        "",
        "post Ratio using v on Config::ConfigVersion::attemptUpdate \
         { quotient(2 - self.versionNumber) >= 0 }\n",
        &["a"],
        &[vec![0]],
    );
    let record = run(&world, &clause(&world, "Ratio"), None);
    let counterexample = refuted(&record);
    assert_eq!(counterexample.obligation, ContractObligation::Definedness);
    assert!(counterexample.undefined.is_some());
    let [execution] = counterexample.executions.as_slice() else {
        panic!("one execution");
    };
    assert_eq!(
        version(execution.post_state.as_ref().expect("a post-state")),
        2
    );
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-4")]
#[test]
fn an_unbound_precondition_undefined_at_a_pre_state_is_refuted_for_definedness() {
    let world = config_kernel_world_over(
        "",
        "pre Ratio using v on Config::ConfigVersion::attemptUpdate \
         { quotient(2 - self.versionNumber) >= 0 }\n",
        &["a"],
        &[vec![0]],
    );
    let record = run(&world, &clause(&world, "Ratio"), None);
    let counterexample = refuted(&record);
    assert_eq!(counterexample.obligation, ContractObligation::Definedness);
    let [execution] = counterexample.executions.as_slice() else {
        panic!("one execution");
    };
    assert_eq!(version(&execution.pre_state), 2);
    assert!(execution.post_state.is_none());
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-4")]
#[test]
fn a_clause_defined_at_every_case_is_proved() {
    let world = world(
        "post Bounded using v on Config::ConfigVersion::attemptUpdate \
         { self.versionNumber >= 0 }\n",
        0,
    );
    assert_proved(&run(&world, &clause(&world, "Bounded"), None));
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-2")]
#[test]
fn a_defined_false_precondition_does_not_cover_its_operation() {
    let with_guard = |guard| {
        world(
            &format!(
                "pre Guard using v on Config::ConfigVersion::attemptUpdate {{ {guard} }}\n\
                 post Bounded using v on Config::ConfigVersion::attemptUpdate \
                 {{ self.versionNumber >= 0 }}\n"
            ),
            0,
        )
    };
    let disabled = with_guard("self.versionNumber > 3");
    assert_proved(&run(&disabled, &clause(&disabled, "Guard"), None));
    let post = run(&disabled, &clause(&disabled, "Bounded"), None);
    assert!(
        matches!(
            terminal(&post).inconclusive_cause(),
            Some(ReportedInconclusiveCause::KaniVacuousProof)
        ),
        "{:?}",
        terminal(&post)
    );

    let enabled = with_guard("self.versionNumber <= 3");
    assert_proved(&run(&enabled, &clause(&enabled, "Bounded"), None));
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-2")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-1")]
#[trace("FR-1051-AC-37")]
#[test]
fn a_clause_whose_premises_hold_at_no_case_is_vacuous() {
    // No ConfigVersion satisfies the context invariant, so the clause is
    // evaluated at no case.
    let world = world(
        "invariant Never using v on Config::ConfigVersion at current { self.versionNumber > 3 }\n\
         pre Any using v on Config::ConfigVersion::attemptUpdate { self.versionNumber >= 0 }\n",
        0,
    );
    let record = run(&world, &clause(&world, "Any"), None);
    assert!(!matches!(
        terminal(&record),
        TerminalValue::Proved {
            certification: Certification::Certified,
            ..
        }
    ));
    assert!(
        matches!(
            terminal(&record).inconclusive_cause(),
            Some(ReportedInconclusiveCause::KaniVacuousProof)
        ),
        "{:?}",
        terminal(&record)
    );
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-4")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-1")]
#[test]
fn the_case_budget_settles_incomplete_naming_max_cases() {
    let world = world(
        "invariant Small using v on Config::ConfigVersion at current { self.versionNumber <= 2 }\n",
        0,
    );
    let record = run(&world, &clause(&world, "Small"), Some(2));
    let TerminalValue::Incomplete(IncompleteCause::Stopped { stop }) = terminal(&record) else {
        panic!("expected limit-reached: {:?}", terminal(&record));
    };
    assert_eq!(
        stop.setting,
        Some(ModelCheckLimit::ContractCheckMaxCases.setting())
    );
    assert_eq!(stop.bound, Some(2));
    let engines = Engines::fsl().unwrap();
    let descriptor = engines
        .registrations()
        .find(|d| d.id().as_str() == manifest::BACKEND_ID)
        .expect("the arm is registered");
    assert_eq!(descriptor.max_cases(), Some(manifest::DEFAULT_MAX_CASES));
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-1")]
#[test]
fn a_claim_that_selects_no_form_is_declined_invalid_input() {
    let world = world(
        "invariant Stable using v on Config::ConfigVersion at current { self.versionNumber <= 3 }\n",
        0,
    );
    // A node the package does not hold has no family, so FR-507 refuses it
    // before the arm; a state clause's node at an occurrence the clause does
    // not have is a `state-model` claim that selects no form.
    let absent = OccurrenceKey::new(
        crate::fixture_ids::node_key([7]),
        fixture_origin("claim", 0),
    );
    assert_eq!(
        select_contract(&world.package, &absent, fixture_bounds(), fixture_storage()).unwrap(),
        Err(ContractSelection::NoForm)
    );
    let real = clause(&world, "Stable");
    let claim = OccurrenceKey::new(real.node().clone(), fixture_origin("claim", 99));
    assert_eq!(
        select_contract(&world.package, &claim, fixture_bounds(), fixture_storage()).unwrap(),
        Err(ContractSelection::NoForm)
    );
    let record = run(&world, &claim, None);
    let TerminalValue::Declined { cause, .. } = terminal(&record) else {
        panic!("declined, not {:?}", terminal(&record));
    };
    assert_eq!(cause.as_str(), "invalid-input");
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-6")]
#[trace("FSpec-FR-331-AC-87")]
#[test]
fn an_unbound_frame_item_is_unsupported_with_no_contract_level_reading() {
    let world = world("", 0);
    let graph = world.package.checker_record();
    let clause = graph
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.kind() == StateClauseKind::Postcondition)
        .expect("CONFIG_CONTRACT's postcondition");
    let operation = clause.operation().expect("a post names its operation");
    let anchor = graph
        .checked()
        .operation_frames()
        .iter()
        .find(|frame| {
            frame.operation().declaring() == operation.declaring()
                && frame.operation().declaration().name() == operation.declaration().name()
        })
        .map(|frame| frame.anchor().clone())
        .expect("the operation has an anchor");
    let claim = OccurrenceKey::new(anchor.clone(), fixture_origin("anchor", 0));
    let record = run(&world, &claim, None);
    let TerminalValue::Unsupported(UnavailabilityCause::ContractCheck { form, reason }) =
        terminal(&record)
    else {
        panic!("expected unsupported: {:?}", terminal(&record));
    };
    assert_eq!(form.as_str(), "frame");
    assert_eq!(reason.as_str(), "no-contract-level-reading");
    let request = fsl_replay::contract_check::ContractReplayRequest {
        subject: fsl_replay::checked_subject(&world.subject(&["a"]).simulation, Vec::new())
            .expect("the original checked frame subject"),
        claim,
        abstract_initial: Vec::new(),
    };
    let native = fsl_engine_arms::contract_check::check_contract_record(
        &request,
        None,
        NonZeroU64::new(10).unwrap(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the existing unsupported form wins before preparing a model subject");
    assert!(
        matches!(native.outcome(), Err(fsl_analyze::contract_check::ContractRefusal::Unsupported(
        form, reason,
    )) if form.as_str() == "frame" && reason.as_str() == "no-contract-level-reading")
    );
}

/// The target of `name` over `world`'s system, and the counterexample the
/// arm finds for it.
fn target_and_violation(
    world: &World,
    name: &str,
) -> (
    fsl_replay::contract_check::ContractClaim,
    fsl_replay::contract_check::ContractCounterexample,
) {
    let selected = select_contract(
        &world.package,
        &clause(world, name),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the selection fits fixture bounds")
    .expect("selects");
    let record = run(world, &clause(world, name), None);
    refuted(&record);
    (
        selected,
        *record
            .contract_check
            .expect("the refutation has evidence")
            .found,
    )
}

#[trace("FSpec-TC-972", "FSpec-FR-483-AC-3")]
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-10")]
#[test]
fn a_counterexample_the_replay_does_not_reproduce_is_not_a_refutation() {
    let world = world(
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n",
        0,
    );
    let (selected, counterexample) = target_and_violation(&world, "Low");
    let subject_for_replay = world.subject(&["a"]).simulation;
    let checked =
        fsl_replay::checked_subject(&subject_for_replay, Vec::new()).expect("checked owner");
    let system = ModelSystem::new(
        subject_for_replay,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let target = ContractTarget::new(
        selected,
        &world.package,
        &system,
        None,
        &crate::route::TestRoot::new().exec(),
    )
    .expect("no fault")
    .expect("decided");
    assert!(fsl_replay::contract_check::replay_contract_counterexample(
        &replay_request(&checked, target.claim()),
        &counterexample,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap()
    .is_some());
    // The recorded post-state is replaced by one the operation does not
    // reach: the replay does not reproduce it.
    let mut tampered = counterexample;
    tampered.executions[0].post_state = Some(tampered.executions[0].pre_state.clone());
    assert!(fsl_replay::contract_check::replay_contract_counterexample(
        &replay_request(&checked, target.claim()),
        &tampered,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap()
    .is_none());
    // A case that holds is no violation.
    let holds = declared_states_of(&system)
        .into_iter()
        .find(|state| {
            state
                .state()
                .populations
                .values()
                .all(|objects| objects.is_empty())
        })
        .expect("the empty pre-state");
    assert!(matches!(
        target
            .evaluate(
                &ContractCase::Declared(holds),
                &mut crate::route::TestRoot::new().exec()
            )
            .unwrap(),
        CaseVerdict::Inapplicable | CaseVerdict::Holds
    ));
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-13")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-3")]
#[test]
fn a_reader_with_no_implementation_engine_refuses_a_bound_counterexample() {
    let world = world(
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n",
        0,
    );
    let counterexample = received_document(&world, "Low", &["a"]);
    let claim = clause(&world, "Low");
    let subject_for_replay = world.subject(&["a"]).simulation;
    let checked =
        fsl_replay::checked_subject(&subject_for_replay, Vec::new()).expect("checked owner");
    let mut bound = counterexample.clone();
    bound.bound = true;
    assert!(matches!(
        fsl_replay::contract_check::read_contract_counterexample_document(
            &replay_request(&checked, &claim),
            &bound,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap(),
        ReadDocument::ReplayRefused
    ));
    let refused = fsl_replay::contract_check::read_contract_counterexample_document(
        &replay_request(&checked, &claim),
        &bound,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap()
    .inconclusive_cause();
    assert!(
        matches!(refused, Some(InconclusiveCause::ReplayRefused(_))),
        "{refused:?}"
    );
    let unbound = fsl_replay::contract_check::read_contract_counterexample_document(
        &replay_request(&checked, &claim),
        &counterexample,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    assert!(matches!(unbound, ReadDocument::Reproduced(_)));
    assert!(unbound.inconclusive_cause().is_none(), "it settles refuted");
}

// ---- simulation: ADR-020 §8's `CasRefinesCounter` ----

mod simulation {
    use super::*;
    use crate::refinement_fixture::{
        cas_refines_counter, lost_update_refinement, Variant, World as Cas,
    };
    use filament_semantic_value::step_simulation::StepObligation;
    use fsl_analyze::contract_check::AbstractSubject;

    /// The occurrence of the step-simulation item whose obligation is the
    /// initial rule (`None`) or the step row of the concrete operation
    /// `operation`.
    fn item(world: &Cas, operation: Option<&str>) -> OccurrenceKey {
        let refinement = world.refinement();
        refinement
            .facts()
            .step_simulations()
            .iter()
            .find(|entry| match (entry.record().obligation, operation) {
                (StepObligation::Initial, None) => true,
                (StepObligation::Step { row }, Some(name)) => usize::try_from(row.index())
                    .ok()
                    .and_then(|source| refinement.facts().step(source))
                    .and_then(|step| step.concrete_operation())
                    .is_some_and(|(_, operation)| operation == name),
                _ => false,
            })
            .map(|entry| entry.occurrence().clone())
            .expect("the item exists")
    }

    fn run(world: &Cas, claim: &OccurrenceKey) -> AnalyzeRecord {
        let request = select_contract(world.package(), claim, fixture_bounds(), fixture_storage())
            .expect("the selection fits fixture bounds")
            .map(|selected| ContractRequest {
                package: Some(world.package()),
                input: None,
                claim: selected,
                subject: world.concrete_request(),
                abstract_subject: Some(AbstractSubject {
                    package: world.package(),
                    initial: vec![world.abstract_initial()],
                }),
                max_cases: None,
            });
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        analyze_items(
            &Engines::fsl().expect("the linked engines register"),
            vec![contract_item(
                RequestIndex::new(0),
                world.package(),
                claim,
                request,
                &[],
                *analysis_root.bounds().limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0)
    }

    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-9")]
    #[test]
    fn the_initial_rule_is_ordinal_zero_and_holds_when_initial_states_map() {
        let world = Cas::new(&cas_refines_counter());
        let claim = item(&world, None);
        assert_eq!(claim.origin().ordinal(), 0);
        assert_proved(&run(&world, &claim));
    }

    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-9")]
    #[test]
    fn an_initial_state_that_maps_to_no_abstract_initial_state_refutes_the_initial_rule() {
        let world = Cas::with(
            Variant {
                concrete_value: 1,
                ..Variant::CAS
            },
            &cas_refines_counter(),
        );
        let record = run(&world, &item(&world, None));
        let counterexample = refuted(&record);
        assert_eq!(
            counterexample.obligation,
            ContractObligation::SimulationInitial
        );
        assert!(counterexample.executions[0].operation.is_none());
    }

    #[trace("FSpec-FR-485-AC-9", "FSpec-FR-485-AC-18")]
    #[test]
    fn the_native_simulation_handoff_reproduces_an_initial_mapping_failure() {
        let world = Cas::with(
            Variant {
                concrete_value: 1,
                ..Variant::CAS
            },
            &cas_refines_counter(),
        );
        let claim = item(&world, None);
        let request = ContractRequest {
            package: Some(world.package()),
            input: None,
            claim: select_contract(world.package(), &claim, fixture_bounds(), fixture_storage())
                .expect("the selection fits fixture bounds")
                .expect("selects the initial rule"),
            subject: world.concrete_request(),
            abstract_subject: Some(AbstractSubject {
                package: world.package(),
                initial: vec![world.abstract_initial()],
            }),
            max_cases: None,
        };
        let outcome = fsl_analyze::contract_check::check_contract(
            request,
            &mut crate::route::TestRoot::new().exec(),
            |request, candidate, wire, ctx| {
                fsl_replay::contract_check::replay_contract_counterexample(request, candidate, ctx)
                    .map(|reproduced| {
                        reproduced.map(|reproduced| {
                            let wire = wire(reproduced.counterexample(), ctx);
                            (reproduced, wire)
                        })
                    })
            },
        );
        assert!(
            matches!(
                outcome,
                Ok(fsl_analyze::contract_check::ContractOutcome::Refuted(..))
            ),
            "native simulation handoff: {outcome:?}",
        );
    }

    /// An initial state of two counters has no context object: the violation
    /// is refuted and its state is the FR-485 record, whose first part is
    /// empty and whose population map holds both counters (FR-485-AC-16).
    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-16")]
    #[test]
    fn a_two_object_initial_state_that_maps_to_no_abstract_state_is_refuted_with_a_state_record() {
        let world = Cas::with_keys(
            Variant {
                concrete_value: 1,
                ..Variant::CAS
            },
            &cas_refines_counter(),
            &["c0", "c1"],
        );
        let record = run(&world, &item(&world, None));
        assert_eq!(
            refuted(&record).obligation,
            ContractObligation::SimulationInitial
        );
        let (_, counterexamples) = fsl_analyze::analyze::split_records(
            vec![record],
            world.package(),
            &crate::route::TestRoot::new().exec(),
        );
        let [found] = counterexamples.as_slice() else {
            panic!("one refuted item");
        };
        let wire = found.wire.as_ref().expect("the violation is spelled");
        let execution = &wire["executions"][0];
        assert!(execution["context_object"].is_null(), "{execution}");
        let state = &execution["pre_state"];
        assert_eq!(state["type"], "record", "{state}");
        let fields = state["fields"].as_array().expect("fields");
        assert_eq!(
            fields.len(),
            1,
            "an empty first part, one population: {state}"
        );
        let entries = fields[0]["value"]["entries"]
            .as_array()
            .expect("map entries");
        assert_eq!(entries.len(), 2, "{state}");
    }

    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-9")]
    #[test]
    fn a_compare_and_set_commit_simulates_inc_from_every_declared_pre_state() {
        let world = Cas::new(&cas_refines_counter());
        let claim = item(&world, Some("commitA"));
        assert!(claim.origin().ordinal() >= 1, "step row k is ordinal k + 1");
        assert_proved(&run(&world, &claim));
        assert_proved(&run(&world, &item(&world, Some("beginA"))));
    }

    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-9")]
    #[test]
    fn a_lost_update_commit_is_refuted_never_inconclusive() {
        let world = Cas::with(Variant::LOST_UPDATE, &lost_update_refinement());
        let record = run(&world, &item(&world, Some("commitA")));
        let counterexample = refuted(&record);
        assert_eq!(
            counterexample.obligation,
            ContractObligation::SimulationStep
        );
        let [execution] = counterexample.executions.as_slice() else {
            panic!("one execution");
        };
        assert!(execution.transition.is_some());
        assert!(execution.post_state.is_some());
        assert!(
            execution.abstract_arguments.is_some(),
            "a simulation-step execution records the abstract arguments"
        );
    }

    /// FSpec FR-485 "Counterexample": the context object, state records and
    /// abstract arguments of every evidence document the arm writes for each
    /// obligation form conform to the provider schema (FR-181-AC-21 spells a
    /// reference identity as lowercase hex).
    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-15")]
    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-16")]
    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-21")]
    #[test]
    fn the_written_evidence_documents_of_every_obligation_conform_to_the_provider_schema() {
        use crate::provider_schema_support::{assert_valid, provider_definition};
        let typed = provider_definition("TypedValue");
        let reference = provider_definition("ContractReference");
        let documents = [
            (
                "preservation",
                super::written(&super::world(super::LOW, 0), "Low"),
            ),
            (
                "initial-state",
                super::written(
                    &super::world(
                        "invariant Small using v on Config::ConfigVersion at current \
                         { self.versionNumber <= 2 }\n",
                        3,
                    ),
                    "Small",
                ),
            ),
            ("simulation-step", {
                let world = Cas::with(Variant::LOST_UPDATE, &lost_update_refinement());
                let record = run(&world, &item(&world, Some("commitA")));
                let (_, found) = fsl_analyze::analyze::split_records(
                    vec![record],
                    world.package(),
                    &crate::route::TestRoot::new().exec(),
                );
                found[0].wire.clone().expect("spelled")
            }),
            ("simulation-initial", {
                let world = Cas::with_keys(
                    Variant {
                        concrete_value: 1,
                        ..Variant::CAS
                    },
                    &cas_refines_counter(),
                    &["c0", "c1"],
                );
                let record = run(&world, &item(&world, None));
                let (_, found) = fsl_analyze::analyze::split_records(
                    vec![record],
                    world.package(),
                    &crate::route::TestRoot::new().exec(),
                );
                found[0].wire.clone().expect("spelled")
            }),
        ];
        for (obligation, document) in &documents {
            assert_eq!(document["obligation"], *obligation);
            let execution = &document["executions"][0];
            if !execution["context_object"].is_null() {
                assert_valid(&reference, &execution["context_object"], obligation);
            }
            for member in ["pre_state", "post_state"] {
                if !execution[member].is_null() {
                    assert_valid(&typed, &execution[member], obligation);
                }
            }
            for argument in execution["abstract_arguments"]
                .as_array()
                .into_iter()
                .flatten()
            {
                assert_valid(&typed, &argument["value"], obligation);
            }
        }
    }

    /// FSpec FR-485-AC-20: the cross-model refusal follows what the item
    /// reads, not what the state lists. An invariant of `Impl::Counter` that
    /// ranges over `Spec::counters` and `Third::counters` is violated in the
    /// initial state, whose `Impl` system lists neither population; the item
    /// settles `unsupported` with one `cross-model-state` cause whose models
    /// are the context model, then `Spec` and `Third` in ascending
    /// declaration key, and keeps no counterexample.
    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-20")]
    #[test]
    fn an_item_reading_two_other_models_is_refused_naming_both() {
        use crate::refinement_fixture::{CAS, SPEC, THIRD};
        let source = format!(
            "{}\ninvariant Cross using v on Impl::Counter at current \
             {{ self.value > 5 and forall(x in Spec::counters : x.value < 9) \
             and forall(y in Third::counters : y.value < 9) }}\n",
            cas_refines_counter()
        );
        let world = Cas::new(&source);
        let clause = world
            .package()
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == "Cross")
            .expect("the clause Cross is checked");
        let claim = OccurrenceKey::new(clause.identity().clone(), clause.claim().clone());
        let request = select_contract(world.package(), &claim, fixture_bounds(), fixture_storage())
            .expect("the selection fits fixture bounds")
            .map(|selected| ContractRequest {
                package: Some(world.package()),
                input: None,
                claim: selected,
                subject: world.concrete_request(),
                abstract_subject: None,
                max_cases: None,
            });
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        let record = analyze_items(
            &Engines::fsl().expect("the linked engines register"),
            vec![contract_item(
                RequestIndex::new(0),
                world.package(),
                &claim,
                request,
                &[],
                *analysis_root.bounds().limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0);
        let TerminalValue::Unsupported(UnavailabilityCause::ContractCrossModelState {
            form,
            models,
        }) = terminal(&record)
        else {
            panic!("expected cross-model-state: {:?}", terminal(&record));
        };
        assert_eq!(form.as_str(), "invariant");
        assert_eq!(
            models,
            &[CAS, SPEC, THIRD],
            "one cause: the context model, then each other model"
        );
        assert!(
            record.contract_check.is_none(),
            "no counterexample is recorded"
        );
    }

    /// FSpec FR-485-AC-21: a `simulation-step` execution writes its
    /// `abstract_arguments`, and a simulation-step whose pre-state does not
    /// map still writes the operation (the schema refuses `null`).
    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-21")]
    #[test]
    fn a_simulation_step_document_writes_abstract_arguments_and_an_operation() {
        let world = Cas::with(Variant::LOST_UPDATE, &lost_update_refinement());
        let record = run(&world, &item(&world, Some("commitA")));
        let (_, counterexamples) = fsl_analyze::analyze::split_records(
            vec![record],
            world.package(),
            &crate::route::TestRoot::new().exec(),
        );
        let [found] = counterexamples.as_slice() else {
            panic!("one refuted item");
        };
        let wire = found.wire.as_ref().expect("the violation is spelled");
        let execution = &wire["executions"][0];
        assert!(execution["operation"].is_object() || execution["operation"].is_string());
        assert!(execution["abstract_arguments"].is_array(), "{execution}");
    }

    /// FSpec FR-485-AC-21: a received `simulation-step` document replays from
    /// its records with the rule's arguments read from the recorded
    /// `abstract_arguments`: the written document reproduces, and the same
    /// document with no `abstract_arguments`, or with a value the row's
    /// argument does not take, does not.
    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-21")]
    #[test]
    fn a_simulation_step_document_replays_with_its_recorded_abstract_arguments() {
        use fsl_replay::contract_check::{DocumentArgument, ReadDocument};
        let world = Cas::with(Variant::LOST_UPDATE, &lost_update_refinement());
        let claim = item(&world, Some("commitA"));
        let record = run(&world, &claim);
        let root = crate::route::TestRoot::new();
        let mut ctx = root.exec();
        let concrete = world.concrete_system(&mut ctx);
        let abstract_system = world.abstract_system(&mut ctx);
        let selected = select_contract(world.package(), &claim, ctx.bounds(), ctx.builder())
            .unwrap()
            .expect("the simulation rule selects");
        let refinement = world.refinement();
        let operations = (0..refinement.refinement().steps().len())
            .map(|index| {
                let Some((declaring, name)) = refinement
                    .facts()
                    .step(index)
                    .and_then(|step| step.concrete_operation())
                else {
                    return None;
                };
                let Some(anchor) = world
                    .package()
                    .checker_record()
                    .operation_anchor_of(declaring.clone(), name)
                else {
                    return None;
                };
                Some(fsl_replay::contract_check::ContractOperationIdentity {
                    declaring,
                    name: name.to_owned(),
                    anchor,
                })
            })
            .collect::<Vec<_>>();
        let abstract_initial = vec![world.abstract_initial()];
        let simulation = fsl_replay::contract_check::ContractSimulationData {
            refinement: &refinement,
            proof_eligible: refinement.facts().proof_eligible(),
            world: world.package(),
            operations: &operations,
            abstract_initial: &abstract_initial,
        };
        let target = fsl_replay::contract_check::ContractTargetData {
            claim: selected,
            package: Some(world.package()),
            simulation: Some(&simulation),
            concrete: &concrete,
            abstract_system: Some(&abstract_system),
        };
        let document =
            fsl_replay::contract_check::contract_target_document(&target, refuted(&record), &ctx)
                .expect("the violation is spelled");
        let replay = fsl_replay::contract_check::ContractReplayRequest {
            subject: fsl_replay::checked_subject(&world.concrete_request(), Vec::new())
                .expect("checked owner"),
            claim: claim.clone(),
            abstract_initial: vec![world.abstract_initial()],
        };
        let read = |document: &ContractCounterexampleDocument| {
            fsl_replay::contract_check::read_contract_counterexample_document(
                &replay,
                document,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("no fault")
        };
        assert!(
            matches!(read(&document), ReadDocument::Reproduced(_)),
            "{document:?}"
        );

        let mut missing = document.clone();
        missing.executions[0].abstract_arguments = None;
        assert!(matches!(read(&missing), ReadDocument::NotReproduced(_)));

        let mut wrong = document;
        let arguments = wrong.executions[0]
            .abstract_arguments
            .as_mut()
            .expect("the abstract arguments");
        if arguments.is_empty() {
            arguments.push(DocumentArgument {
                parameter: "{\"node\":\"none\",\"package\":\"none\"}".to_owned(),
                value: serde_json::json!({"type": "boolean", "value": true}),
            });
        } else {
            arguments[0].value = serde_json::json!({"type": "boolean", "value": true});
        }
        assert!(matches!(read(&wrong), ReadDocument::NotReproduced(_)));
    }

    /// FSpec FR-485-AC-21: when the first concrete pre-state does not map,
    /// an open object argument is selected from the concrete objects lifted
    /// through the refinement's same-key object row.
    #[trace("FSpec-TC-974", "FSpec-FR-485-AC-21")]
    #[test]
    fn a_simulation_step_document_lifts_an_open_object_argument_without_an_abstract_pre_state() {
        let refinement = "refinement OpenObjectArgument using inf abstract Spec concrete Impl {\n\
             population Spec::counters from Impl::counters;\n\
             object Spec::Counter from Impl::Counter { value = self.value mod self.value; }\n\
             step Impl::Counter::ping -> Spec::Counter::visit(self, _);\n\
             }";
        let world = Cas::with(Variant::OBJECT_ARGUMENT, refinement);
        let claim = item(&world, Some("ping"));
        let record = run(&world, &claim);
        assert!(
            matches!(terminal(&record), TerminalValue::Refuted),
            "expected a refuted simulation-step with a spelled document, got {:?}; wire: {:?}; diagnostic: {:?}",
            terminal(&record),
            record
                .contract_check
                .as_ref()
                .map(|counterexample| &counterexample.wire),
            record
                .terminal()
                .map(|terminal| (terminal.diagnostic(), terminal.diagnostic_detail())),
        );
        let counterexample = record
            .contract_check
            .as_deref()
            .expect("the refuted item keeps its counterexample");
        assert_eq!(
            counterexample.obligation,
            ContractObligation::SimulationStep
        );
        let counterexample_wire = record
            .contract_check
            .as_ref()
            .map(|spelled| format!("{:?}", spelled.wire));
        let (terminals, counterexamples) = fsl_analyze::analyze::split_records(
            vec![record],
            world.package(),
            &crate::route::TestRoot::new().exec(),
        );
        let [found] = counterexamples.as_slice() else {
            panic!(
                "one refuted item; terminals: {terminals:#?}; counterexample wire: {counterexample_wire:#?}"
            );
        };
        let execution = &found.wire.as_ref().expect("the violation is spelled")["executions"][0];
        let arguments = execution["abstract_arguments"]
            .as_array()
            .expect("the open abstract argument is recorded");
        assert_eq!(arguments.len(), 1, "one open object argument: {execution}");
        assert_eq!(
            arguments[0]["value"]["identity"], execution["context_object"]["identity"],
            "the abstract target argument is the same-key lift of the receiver: {execution}"
        );
    }
}

// ---- implementation bindings (FR-353) ----

/// FR-304-AC-1's relation over the ConfigVersion package, binding
/// `attemptUpdate`; with `typed`, also `ConfigVersion` and its field.
fn relation(typed: bool) -> String {
    let typed = if typed {
        "type Config::ConfigVersion to \"store::Version\" { versionNumber to \"number\" means Int[0, 3]; };\n"
    } else {
        ""
    };
    format!(
        "abstraction A using v {{\n{typed}\
         population Config::config_history to \"store::history\";\n\
         operation Config::ConfigVersion::attemptUpdate to \"store::update\" receiver \"self\" ();\n\
         }}\n"
    )
}

const BOUNDED_POST: &str = "post Bounded using v on Config::ConfigVersion::attemptUpdate \
     { self.versionNumber >= 0 }\n";

/// Every declared pre-state of `system`, built under a generous route root.
fn declared_states_of(system: &ModelSystem<'_>) -> Vec<fsl_eval::simulation::model::ModelSimState> {
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    let mut declared = system.declared_states(&exec).expect("enumerable");
    let mut states = Vec::new();
    while let Some(state) = declared.next_state(&exec) {
        states.push(state.expect("enumerates"));
    }
    states
}

/// The world with `body` and an abstraction relation, under the model
/// profile that admits it.
fn bound_world(body: &str) -> World {
    World::with_profiles(
        config_version(),
        "profile m = \"filament.model.complete/v1\";\n",
        &format!("{CONFIG_CONTRACT}{body}"),
        &[&[("a", &[("versionNumber", 0)])]],
    )
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-5")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-1")]
#[test]
fn a_bound_clause_is_unsupported_with_no_implementation_engine() {
    let world = bound_world(&format!("{BOUNDED_POST}{}", relation(true)));
    let claim = clause(&world, "Bounded");
    assert!(
        select_contract(&world.package, &claim, fixture_bounds(), fixture_storage())
            .unwrap()
            .expect("selects")
            .bound()
    );
    let record = run(&world, &claim, None);
    let TerminalValue::Unsupported(UnavailabilityCause::ContractCheck { form, reason }) =
        terminal(&record)
    else {
        panic!("expected unsupported: {:?}", terminal(&record));
    };
    assert_eq!(form.as_str(), "clause");
    assert_eq!(reason.as_str(), "no-implementation-engine");
    // FR-483-AC-1: an arm outcome `unsupported` is a result on a `supported`
    // disposition, not a disposition.
    assert!(matches!(
        record.settlement,
        fsl_analyze::analyze::AnalysisSettlement::Terminal(_)
    ));
    assert!(record.contract_check.is_none());
}

/// SR FND-001 (FSpec FR-485 "The oracle"): an invariant whose context has an
/// operation with an implementation binding settles `unsupported`
/// `no-implementation-engine` and records no counterexample. The invariant
/// is one the contract relation breaks (`attemptUpdate` takes 1 to 2), and
/// the same invariant with no binding is refuted, so the arm ran no check.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-5")]
#[trace("FSpec-TC-972", "FSpec-FR-483-AC-1")]
#[test]
fn an_invariant_over_a_bound_operation_is_unsupported_and_runs_no_check() {
    const LOW: &str =
        "invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n";
    let unbound = world(LOW, 0);
    assert!(matches!(
        terminal(&run(&unbound, &clause(&unbound, "Low"), None)),
        TerminalValue::Refuted
    ));
    let bound = bound_world(&format!("{LOW}{}", relation(true)));
    let claim = clause(&bound, "Low");
    let selected = select_contract(&bound.package, &claim, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .expect("selects");
    assert_eq!(selected.form().as_str(), "invariant");
    let record = run(&bound, &claim, None);
    let TerminalValue::Unsupported(UnavailabilityCause::ContractCheck { form, reason }) =
        terminal(&record)
    else {
        panic!("expected unsupported: {:?}", terminal(&record));
    };
    assert_eq!(form.as_str(), "invariant");
    assert_eq!(reason.as_str(), "no-implementation-engine");
    assert!(matches!(
        record.settlement,
        fsl_analyze::analyze::AnalysisSettlement::Terminal(_)
    ));
    assert!(record.contract_check.is_none(), "no counterexample");
}

/// FSpec FR-485-AC-12: an `operation-contract` item over an operation whose
/// context population has no maximum is `unbounded` with one `population`
/// domain, the arm a candidate in its `bounded` mode; with a cardinality
/// bound on that population the item is `bounded`.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-12")]
#[test]
fn a_clause_item_over_an_unbounded_population_is_unbounded_with_one_population_domain() {
    use fsl_foundation::bound::DomainKind;
    use fsl_route::request::{items_from_requirements, ExtentClassification};
    use fsl_semantics::family::ClaimExtent;

    const POST: &str = "post Bounded using v on Config::ConfigVersion::attemptUpdate \
         { self.versionNumber >= 0 }\n";
    let engines = Engines::fsl().expect("the linked engines register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry.register(descriptor.clone()).expect("registers");
    }
    let item_of = |world: &World| {
        let claim = clause(world, "Bounded");
        let graph = world.package.checker_record();
        let record = graph.requirements().get(&claim).expect("its record");
        assert_eq!(
            record.requirements().kind(),
            filament_checked::model::capability::Capability::OperationContract
        );
        let extent = record.requirements().extent().clone();
        let item = items_from_requirements(graph.requirements(), &registry, None)
            .into_iter()
            .find(|item| item.occurrence() == &claim)
            .expect("the clause's item");
        (extent, item)
    };

    let (extent, item) = item_of(&world(POST, 0));
    let ClaimExtent::Unbounded(domains) = extent else {
        panic!("unbounded: {extent:?}");
    };
    let kinds: Vec<DomainKind> = domains.iter().map(|(_, kind)| kind).collect();
    assert_eq!(kinds, [DomainKind::Population]);
    assert_eq!(
        item.extent(),
        ExtentClassification::Unbounded {
            finite_bound_available: true
        }
    );

    let bounded = world(
        &format!("{POST}bound HistoryBound on Config::config_history [2]\n"),
        0,
    );
    let (extent, item) = item_of(&bounded);
    assert_eq!(extent, ClaimExtent::Bounded);
    assert_eq!(item.extent(), ExtentClassification::Bounded);
}

#[trace("FSpec-TC-974", "FSpec-FR-485-AC-7")]
#[test]
fn a_bound_clause_reading_an_unbound_element_is_declined_incomplete_input() {
    let world = bound_world(&format!("{BOUNDED_POST}{}", relation(false)));
    let claim = clause(&world, "Bounded");
    assert!(matches!(
        select_contract(&world.package, &claim, fixture_bounds(), fixture_storage()).unwrap(),
        Err(ContractSelection::Unbound(_))
    ));
    let record = run(&world, &claim, None);
    let TerminalValue::Declined { cause, .. } = terminal(&record) else {
        panic!("declined, not {:?}", terminal(&record));
    };
    assert_eq!(cause.as_str(), "incomplete-input");
}

// ---- a refinement with no per-step reading (FSpec FR-485-AC-14) ----

/// Run the simulation items of `refinement` at ordinal 0 (OC-24, the
/// initial rule) and 1 (OC-23, step row 0) and assert each settles
/// `unsupported` `no-contract-level-reading` with the FR-483 diagnostic,
/// runs no check and records no counterexample.
fn assert_no_per_step_reading(
    package: &fsl_package::CheckedPackage,
    refinement: &fsl_replay::SourceRefinement<'_>,
    subject: fsl_eval::simulation::model::ModelSimulationRequest<'_>,
    abstract_initial: fsl_semantics::model::observation::DocumentRef,
) {
    use fsl_analyze::contract_check::AbstractSubject;

    assert!(!refinement.facts().proof_eligible());
    assert!(refinement.facts().step_simulations().is_empty());
    let node = refinement.identity().expect("emits").clone();
    for ordinal in [0, 1] {
        let claim = OccurrenceKey::new(node.clone(), fixture_origin("generated", ordinal));
        let request = select_contract(package, &claim, fixture_bounds(), fixture_storage())
            .expect("the selection fits fixture bounds")
            .map(|selected| ContractRequest {
                package: Some(package),
                input: None,
                claim: selected,
                subject: subject.clone(),
                abstract_subject: Some(AbstractSubject {
                    package,
                    initial: vec![abstract_initial.clone()],
                }),
                // A budget of one case: a check that ran would reach it.
                max_cases: NonZeroU64::new(1),
            });
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let analysis_root = crate::route::TestRoot::new();
        let record = analyze_items(
            &Engines::fsl().expect("the linked engines register"),
            vec![contract_item(
                RequestIndex::new(0),
                package,
                &claim,
                request,
                &[],
                *analysis_root.bounds().limits(),
            )],
            analysis_root.bounds().cancel(),
            &analysis_root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0);
        let TerminalValue::Unsupported(cause) = terminal(&record) else {
            panic!(
                "ordinal {ordinal}: expected unsupported: {:?}",
                terminal(&record)
            );
        };
        assert_eq!(cause.code(), Some("unsupported_projection"));
        assert_eq!(cause.as_str(), "unsupported-requested-capability");
        let UnavailabilityCause::ContractCheck { form, reason } = cause else {
            panic!("the arm's own cause: {cause:?}");
        };
        assert_eq!(form.as_str(), "simulation");
        assert_eq!(reason.as_str(), "no-contract-level-reading");
        assert!(record.contract_check.is_none(), "no counterexample");
    }
}

/// FSpec FR-485-AC-14 (OC-23, OC-24): FR-141-AC-4's `Coin` with `side`
/// hidden. A refinement with a history field has a V2 node, but is ineligible
/// and exposes only its declaration occurrence, with no generated history
/// occurrence for an individual rule.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-14")]
#[test]
fn a_rule_of_a_refinement_with_a_hidden_field_has_no_contract_level_reading() {
    use crate::refinement_aux::{coin_refines, Unit};
    let unit = Unit::coin(1);
    let world = unit.world(&coin_refines(""));
    assert_no_per_step_reading(
        world.package(),
        &world.refinement(),
        world.concrete_request(),
        world.abstract_initial(),
    );
}

/// FSpec FR-485-AC-14 (OC-23, OC-24): the lost-update refinement with its
/// commit rows `-> any`.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-14")]
#[test]
fn a_rule_of_a_refinement_with_an_any_row_has_no_contract_level_reading() {
    use crate::refinement_fixture::{lost_update_refinement, Variant, World as Cas};
    let any = lost_update_refinement()
        .replace(
            "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitA -> any;",
        )
        .replace(
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitB -> any;",
        );
    let world = Cas::with(Variant::LOST_UPDATE, &any);
    assert_no_per_step_reading(
        world.package(),
        &world.refinement(),
        world.concrete_request(),
        world.abstract_initial(),
    );
}

/// FSpec FR-485 "Forms" over an FSL-emitted step relation (FR-180): with
/// `attemptUpdate` bound by the abstraction relation, FSL writes the
/// relation's operation-contract code claim beside its model claim. The
/// code claim selects the `step-relation` form and, the arm holding no
/// implementation engine, settles `unsupported` `no-implementation-engine`;
/// the model claim, a `temporal-satisfaction` item, selects no form.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-8")]
#[test]
fn a_bound_step_relation_is_unsupported_with_no_implementation_engine() {
    let world = World::with_profiles(
        config_version(),
        "profile m = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n",
        &format!(
            "{CONFIG_CONTRACT}\
             relation Det using t over (x: Config::ConfigVersion::attemptUpdate, \
             y: Config::ConfigVersion::attemptUpdate) \
             {{ pre(x.self.versionNumber) = pre(y.self.versionNumber) \
             implies x.self.versionNumber = y.self.versionNumber }}\n{}",
            relation(true)
        ),
        &[&[("a", &[("versionNumber", 0)])]],
    );
    let graph = world.package.checker_record();
    let [relation] = graph.checked().step_relations() else {
        panic!("one step relation");
    };
    let node = relation.identity().expect("assembled").clone();
    let code: Vec<&OccurrenceKey> = graph
        .requirements()
        .iter()
        .filter(|(occurrence, record)| {
            occurrence.node() == &node
                && record.requirements().kind()
                    == filament_checked::model::capability::Capability::OperationContract
        })
        .map(|(occurrence, _)| occurrence)
        .collect();
    let [code] = code[..] else {
        panic!("one code claim: {code:?}");
    };
    let selected = select_contract(&world.package, code, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .expect("selects");
    assert_eq!(selected.form().as_str(), "step-relation");
    assert!(selected.bound());
    let record = run(&world, code, None);
    let TerminalValue::Unsupported(UnavailabilityCause::ContractCheck { form, reason }) =
        terminal(&record)
    else {
        panic!("expected unsupported: {:?}", terminal(&record));
    };
    assert_eq!(form.as_str(), "step-relation");
    assert_eq!(reason.as_str(), "no-implementation-engine");

    let model = relation.occurrence().expect("the shared claim occurrence");
    assert_eq!(model, code, "the code and model items share one occurrence");
}

/// A contract counterexample whose execution holds source `enum` values as an
/// argument and as the result writes them in FR-181's typed enum form. The
/// values are substituted into a witness over a domain package's operation, so
/// this pins the spelling of both members with chosen values; the source
/// operation test below produces such values through the analyzer.
#[test]
fn a_source_enum_argument_and_result_are_spelled_in_a_contract_counterexample() {
    let world = world(
        "enum Color { red, blue }\n\
         invariant Low using v on Config::ConfigVersion at current { self.versionNumber <= 1 }\n",
        0,
    );
    let claim = clause(&world, "Low");
    let record = run(&world, &claim, None);
    refuted(&record);
    let mut counterexample = *record
        .contract_check
        .expect("the refutation has evidence")
        .found;
    let [execution] = counterexample.executions.as_mut_slice() else {
        panic!("one execution");
    };
    execution.result = Some(source_color(&world.package, "blue"));

    let selected = select_contract(&world.package, &claim, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .expect("selects");
    let subject_for_replay = world.subject(&["a"]).simulation;
    let system = ModelSystem::new(
        subject_for_replay,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let target = ContractTarget::new(
        selected,
        &world.package,
        &system,
        None,
        &crate::route::TestRoot::new().exec(),
    )
    .expect("no fault")
    .expect("decided");
    let wire = target
        .wire(&counterexample, &crate::route::TestRoot::new().exec())
        .expect("the source enum values are spelled");
    let color = |member: &str| {
        serde_json::json!({"type": "enum", "name": r#"{"node":"Color","package":"package"}"#,
            "member": member})
    };
    assert_eq!(wire["executions"][0]["result"], color("blue"));
}

/// A refuted invariant over an object of the unit's own type `Lamp` writes the
/// source `enum` argument and result of the source operation that breaks it in
/// FR-181's typed enum form. `paint` admits a successor only for the argument
/// `Color::blue` and the result `Color::red`.
#[test]
fn a_source_enum_argument_and_result_are_spelled_in_a_source_operation_counterexample() {
    let world = world(
        "enum Color { red, blue }\n\
         object Lamp { lit: Boolean; population lamps; \
         operation paint(c: Color): Color modifies self.lit; }\n\
         post Lit using v on Lamp::paint \
         { self.lit and c = Color::blue and result = Color::red }\n\
         invariant Dim using v on Lamp at current { not self.lit }\n",
        0,
    );
    let claim = clause(&world, "Dim");
    let base = world.subject(&["a"]).simulation;
    // The initial snapshot lists the lamps' population, with no lamp, and the
    // declared pre-states range over the one lamp key.
    let snapshots = base
        .snapshots
        .values()
        .map(|bytes| {
            let mut snapshot: serde_json::Value =
                serde_json::from_slice(bytes).expect("a snapshot is JSON");
            snapshot["populations"]
                .as_array_mut()
                .expect("a snapshot lists populations")
                .push(serde_json::json!({"population": "lamps", "complete": true,
                    "objects": []}));
            let bytes = snapshot.to_string().into_bytes();
            (
                document_reference(&bytes).expect("a document names itself"),
                bytes,
            )
        })
        .collect::<DocumentProvision>();
    let mut universes = base.universes.clone();
    universes.push(PopulationUniverse {
        population: source_population(&world.package, "lamps"),
        keys: vec!["l".to_owned()],
    });
    let request = select_contract(&world.package, &claim, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .map(|selected| ContractRequest {
            package: Some(&world.package),
            input: None,
            claim: selected,
            subject: ModelSimulationRequest {
                snapshots: &snapshots,
                universes,
                ..base
            },
            abstract_subject: None,
            max_cases: None,
        });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    let record = analyze_items(
        &Engines::fsl().expect("the linked engines register"),
        vec![contract_item(
            RequestIndex::new(0),
            &world.package,
            &claim,
            request,
            &[],
            *analysis_root.bounds().limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert_eq!(
        refuted(&record).obligation,
        ContractObligation::Preservation
    );
    let wire = record
        .contract_check
        .as_ref()
        .expect("a refuted item keeps its counterexample")
        .wire
        .clone()
        .expect("the source enum values are spelled");
    assert_eq!(
        wire["executions"][0]["arguments"],
        serde_json::json!([{
            "parameter": r#"{"node":"ix://source/package/Lamp/paint/c","package":"source/package"}"#,
            "value": {"type": "enum",
                "name": r#"{"node":"Color","package":"package"}"#, "member": "blue"}}])
    );
    assert_eq!(
        wire["executions"][0]["result"],
        serde_json::json!({"type": "enum",
            "name": r#"{"node":"Color","package":"package"}"#, "member": "red"})
    );
}

/// FSpec FR-485-AC-18, "Replay": a received `preservation` counterexample
/// over `paint(c: Color)` replays with its recorded argument read against
/// the operation's parameter. The written document reproduces; with the
/// argument `red` (a value of the domain at which `paint` has no such
/// outcome) it does not; and a value that is no member of `Color`, a
/// parameter identity that is not `paint`'s, or one argument too many are
/// no recorded application of `paint` and do not reproduce.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-18")]
#[test]
fn a_recorded_argument_that_is_not_the_operations_does_not_reproduce() {
    let world = world(
        "enum Color { red, blue }\n\
         object Lamp { lit: Boolean; population lamps; \
         operation paint(c: Color): Color modifies self.lit; }\n\
         post Lit using v on Lamp::paint \
         { self.lit and c = Color::blue and result = Color::red }\n\
         invariant Dim using v on Lamp at current { not self.lit }\n",
        0,
    );
    let claim = clause(&world, "Dim");
    let base = world.subject(&["a"]).simulation;
    let snapshots = base
        .snapshots
        .values()
        .map(|bytes| {
            let mut snapshot: serde_json::Value =
                serde_json::from_slice(bytes).expect("a snapshot is JSON");
            snapshot["populations"]
                .as_array_mut()
                .expect("a snapshot lists populations")
                .push(serde_json::json!({"population": "lamps", "complete": true,
                    "objects": []}));
            let bytes = snapshot.to_string().into_bytes();
            (
                document_reference(&bytes).expect("a document names itself"),
                bytes,
            )
        })
        .collect::<DocumentProvision>();
    let mut universes = base.universes.clone();
    universes.push(PopulationUniverse {
        population: source_population(&world.package, "lamps"),
        keys: vec!["l".to_owned()],
    });
    let subject = || ModelSimulationRequest {
        snapshots: &snapshots,
        universes: universes.clone(),
        ..world.subject(&["a"]).simulation
    };
    let request = select_contract(&world.package, &claim, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .map(|selected| ContractRequest {
            package: Some(&world.package),
            input: None,
            claim: selected,
            subject: subject(),
            abstract_subject: None,
            max_cases: None,
        });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    let record = analyze_items(
        &Engines::fsl().expect("the linked engines register"),
        vec![contract_item(
            RequestIndex::new(0),
            &world.package,
            &claim,
            request,
            &[],
            *analysis_root.bounds().limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    let wire = record
        .contract_check
        .as_ref()
        .expect("a refuted item keeps its counterexample")
        .wire
        .clone()
        .expect("the counterexample is spelled");
    assert_eq!(wire["obligation"], "preservation", "{wire}");
    let subject_for_replay = subject();
    let checked =
        fsl_replay::checked_subject(&subject_for_replay, Vec::new()).expect("checked owner");
    let system = ModelSystem::new(
        subject_for_replay,
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("admits");
    let target = ContractTarget::new(
        select_contract(&world.package, &claim, fixture_bounds(), fixture_storage())
            .expect("the selection fits fixture bounds")
            .expect("selects"),
        &world.package,
        &system,
        None,
        &crate::route::TestRoot::new().exec(),
    )
    .expect("no fault")
    .expect("decided");
    let document = target
        .document(refuted(&record), &crate::route::TestRoot::new().exec())
        .expect("the native counterexample is spelled");
    let read = |document: &ContractCounterexampleDocument| {
        fsl_replay::contract_check::read_contract_counterexample_document(
            &replay_request(&checked, target.claim()),
            document,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("no fault")
    };
    assert!(
        matches!(read(&document), ReadDocument::Reproduced(_)),
        "{wire}"
    );

    let with_argument = |edit: &dyn Fn(&mut Vec<fsl_replay::contract_check::DocumentArgument>)| {
        let mut edited = document.clone();
        edit(&mut edited.executions[0].arguments);
        read(&edited)
    };
    let color = |member: &str| {
        serde_json::json!({"type": "enum", "name": r#"{"node":"Color","package":"package"}"#,
            "member": member})
    };
    // A value of the parameter's domain at which `paint` reaches no such
    // post-state: the bound application has no matching outcome.
    assert!(matches!(
        with_argument(&|arguments| arguments[0].value = color("red")),
        ReadDocument::NotReproduced(_)
    ));
    // No member of `Color`: the value is not one of the parameter's type.
    assert!(matches!(
        with_argument(&|arguments| arguments[0].value = color("green")),
        ReadDocument::NotReproduced(_)
    ));
    // A parameter identity that is not `paint`'s.
    assert!(matches!(
        with_argument(&|arguments| {
            arguments[0].parameter =
                r#"{"node":"ix://source/package/Lamp/paint/d","package":"source/package"}"#
                    .to_owned();
        }),
        ReadDocument::NotReproduced(_)
    ));
    // One argument more than `paint` has.
    assert!(matches!(
        with_argument(&|arguments| {
            let extra = arguments[0].clone();
            arguments.push(extra);
        }),
        ReadDocument::NotReproduced(_)
    ));
}

/// The item `claim` over `world` with the unit's own populations `declared`
/// (a population name and the one key its universe ranges over) listed,
/// empty, in every initial snapshot.
fn source_populations_record(
    world: &World,
    claim: &OccurrenceKey,
    declared: &[(&str, &str)],
) -> AnalyzeRecord {
    let base = world.subject(&["a"]).simulation;
    let snapshots = base
        .snapshots
        .values()
        .map(|bytes| {
            let mut snapshot: serde_json::Value =
                serde_json::from_slice(bytes).expect("a snapshot is JSON");
            let populations = snapshot["populations"]
                .as_array_mut()
                .expect("a snapshot lists populations");
            for (name, _) in declared {
                populations.push(serde_json::json!({"population": name, "complete": true,
                    "objects": []}));
            }
            let bytes = snapshot.to_string().into_bytes();
            (
                document_reference(&bytes).expect("a document names itself"),
                bytes,
            )
        })
        .collect::<DocumentProvision>();
    let mut universes = base.universes.clone();
    universes.extend(declared.iter().map(|(name, key)| PopulationUniverse {
        population: source_population(&world.package, name),
        keys: vec![(*key).to_owned()],
    }));
    let request = select_contract(&world.package, claim, fixture_bounds(), fixture_storage())
        .expect("the selection fits fixture bounds")
        .map(|selected| ContractRequest {
            package: Some(&world.package),
            input: None,
            claim: selected,
            subject: ModelSimulationRequest {
                snapshots: &snapshots,
                universes,
                ..base
            },
            abstract_subject: None,
            max_cases: None,
        });
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let analysis_root = crate::route::TestRoot::new();
    analyze_items(
        &Engines::fsl().expect("the linked engines register"),
        vec![contract_item(
            RequestIndex::new(0),
            &world.package,
            claim,
            request,
            &[],
            *analysis_root.bounds().limits(),
        )],
        analysis_root.bounds().cancel(),
        &analysis_root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0)
}

/// The unit's declarations of the two-model worlds below: the domain package
/// `Config` and the unit's own source model, whose objects `Zed` and `Alpha`
/// declare the populations `zeds` and `alphas` in that source order, the
/// reverse of their declaration keys' order.
const TWO_OBJECT_SOURCE: &str = "enum Color { red, blue }\n\
     object Zed { lit: Boolean; population zeds; \
     operation paint(c: Color): Color modifies self.lit; }\n\
     object Alpha { lit: Boolean; population alphas; }\n\
     post Lit using v on Zed::paint \
     { self.lit and c = Color::blue and result = Color::red }\n\
     invariant Dim using v on Zed at current { not self.lit }\n";

/// [`TWO_OBJECT_SOURCE`] whose invariant also ranges over the population of
/// the domain package `Config`, a second model.
const CROSS_MODEL_SOURCE: &str = "enum Color { red, blue }\n\
     object Zed { lit: Boolean; population zeds; \
     operation paint(c: Color): Color modifies self.lit; }\n\
     object Alpha { lit: Boolean; population alphas; }\n\
     post Lit using v on Zed::paint \
     { self.lit and c = Color::blue and result = Color::red }\n\
     invariant Dim using v on Zed at current \
     { not self.lit and forall(x in Config::config_history : x.versionNumber < 9) }\n";

/// FSpec FR-485-AC-20: an item that reads the populations of a second model
/// settles `unsupported` with one `cross-model-state` cause, the context
/// model's name then the other model's, and keeps no counterexample.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-20")]
#[test]
fn a_state_listing_a_second_models_population_is_refused_as_cross_model_state() {
    let world = world(CROSS_MODEL_SOURCE, 0);
    let claim = clause(&world, "Dim");
    let record = source_populations_record(&world, &claim, &[("zeds", "z"), ("alphas", "p")]);
    let TerminalValue::Unsupported(UnavailabilityCause::ContractCrossModelState { form, models }) =
        terminal(&record)
    else {
        panic!("expected cross-model-state: {:?}", terminal(&record));
    };
    assert_eq!(form.as_str(), "invariant");
    // The context model, the unit's source model, then `Config`.
    assert_eq!(models, &["source/package", "test/config"], "{models:?}");
    assert!(
        record.contract_check.is_none(),
        "no counterexample is recorded"
    );
}

/// FSpec FR-485-AC-15: a source-declared model's populations are written in
/// the order of its source, not by declaration key.
#[trace("FSpec-TC-974", "FSpec-FR-485-AC-15")]
#[test]
fn a_source_declared_models_populations_follow_its_source_order() {
    let world = world(TWO_OBJECT_SOURCE, 0);
    let claim = clause(&world, "Dim");
    let record = source_populations_record(&world, &claim, &[("zeds", "z"), ("alphas", "p")]);
    let wire = record
        .contract_check
        .as_ref()
        .expect("a refuted item keeps its counterexample")
        .wire
        .clone()
        .expect("the violation is spelled");
    let fields = wire["executions"][0]["pre_state"]["fields"]
        .as_array()
        .expect("fields");
    let names: Vec<&str> = fields
        .iter()
        .filter_map(|field| field["name"].as_str())
        .collect();
    assert_eq!(names, ["lit", "zeds", "alphas"], "{wire}");
}

fn replay_request<'a>(
    subject: &fsl_replay::CheckedSubject<'a>,
    claim: &OccurrenceKey,
) -> fsl_replay::contract_check::ContractReplayRequest<'a> {
    fsl_replay::contract_check::ContractReplayRequest {
        subject: fsl_replay::CheckedSubject {
            package: subject.package,
            binding: subject.binding.clone(),
            limits: subject.limits,
            proof_bounds: subject
                .proof_bounds
                .iter()
                .map(FixtureCheckedCopy::fixture_copy)
                .collect(),
            expansions: Default::default(),
            reference_budget: subject.reference_budget.clone(),
        },
        claim: claim.clone(),
        abstract_initial: Vec::new(),
    }
}
