// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native task readmission failures survive the shipped report settlement.

use super::*;
use crate::test_context::TestRoot;
use filament_exact::{Cancel, CancelCause};
use fsl_eval::simulation::model::{TaskProductSystem, TimedSystem};
use fsl_foundation::stop_record::{StopCause, StopRecord};
use ix_trace_rs::trace;

fn output_owner() -> OutputAdmission {
    OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: 100_000,
        output_bytes: 1_000_000,
    })
}

const STOP_SETTING: &str = "task_product.readmission";

fn bound_stop() -> StopRecord {
    StopRecord {
        cause: StopCause::SearchLimit,
        setting: Some(STOP_SETTING),
        bound: Some(3),
        needed: None,
        location: None,
        call_stack: Vec::new(),
        position: None,
        steps: None,
    }
}

fn assert_stop_diagnostic(diagnostic: &serde_json::Value) {
    assert_eq!(diagnostic["code"], "resource_exhausted");
    assert_eq!(diagnostic["cause"], "insufficient-next-charge");
    let row = filament_specification::NATIVE_DIAGNOSTICS
        .lines()
        .find(|line| line.starts_with("| `resource_exhausted` |"))
        .expect("the existing closed code/cause catalog row");
    let causes = row.split('|').nth(2).unwrap().split(';').next().unwrap();
    assert!(causes
        .split('`')
        .enumerate()
        .any(|(index, text)| index % 2 == 1 && Some(text) == diagnostic["cause"].as_str()));
    assert_eq!(
        &diagnostic["details"],
        &serde_json::json!({
            "stage": "value-evaluation",
            "setting": STOP_SETTING,
            "limit": 3,
        })
    );
}

fn world() -> crate::timed_world::World {
    crate::timed_world::world(
        &crate::timed_world::document(&[], &[("fire", &["phase"])]),
        "",
        &format!(
            "{}\
         pre Ready using v on M::Call::fire {{ self.phase = 0 }}\n\
         post Fired using v on M::Call::fire {{ self.phase = 1 }}\n\
         taskset S {{ task a sporadic 10 ms deadline 2 ms bcet 3 ms wcet 3 ms priority 1 lo; }}\n\
         release S.a on M::Call::fire;\n\
         schedulable SFp on S under fixed_priority;\n",
            crate::timed_world::DENSE
        ),
    )
}

fn candidate(
    world: &crate::timed_world::World,
) -> (
    OccurrenceKey,
    (
        fsl_replay::TemporalCounterexample<TaskProductTransition>,
        serde_json::Value,
    ),
) {
    let product_root = TestRoot::new();
    let product_exec = product_root.exec();
    let claim = fsl_semantics::source::schedule_claim_occurrence(
        &world.package.checked().task_sets().claims()[0],
        product_exec.bounds(),
        product_exec.builder(),
    );
    let claim = match claim {
        Ok(Some(claim)) => claim,
        Ok(None) => panic!("the fixture has a schedule claim occurrence"),
        Err(stop) => std::panic::panic_any(stop),
    };
    let system = world.system();
    let mut product_exec = product_root.exec();
    let product = TaskProductSystem::new(
        TimedSystem::new(&system, "M", &product_exec).unwrap(),
        "SFp",
        &product_exec,
    )
    .unwrap();
    let check_root = TestRoot::new();
    let mut check_exec = check_root.exec();
    let outcome = crate::zone_check::check_task_product(
        &product,
        crate::zone_check::TaskProductSearchLimits { max_work: 4096 },
        &mut check_exec,
    )
    .unwrap();
    let crate::zone_check::TaskProductSearchOutcome::Refuted(refutation) = outcome else {
        panic!("the one-shot overload has a real miss");
    };
    let candidate = task_counterexample(&product, &refutation.trace, &claim, &mut product_exec)
        .expect("the real miss has a positive continuation");
    (claim, candidate)
}

fn public_refusal(refusal: Refusal) -> super::super::AnalyzeRefusal {
    let engine = super::super::Engine::zone_check().unwrap();
    let mut output = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: 100_000,
        output_bytes: 100_000,
    });
    let result = super::super::settle(
        RequestIndex::new(0),
        Capability::Schedulability,
        &engine,
        EngineReport::Refused(refusal),
        &mut output,
    );
    assert_eq!(
        output.output_bytes(),
        0,
        "a refusal creates no result evidence"
    );
    result.expect_err("the native refusal reaches the public analyze envelope")
}

#[trace("FR-237-AC-16", "FR-289-AC-3")]
#[test]
fn task_readmission_executes_the_public_native_replay_refusal_variant() {
    let world = world();
    let (claim, _) = candidate(&world);
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product_root = TestRoot::new();
    let mut product_exec = product_root.exec();
    let product = TaskProductSystem::new(
        TimedSystem::new(&system, "M", &product_exec).unwrap(),
        "SFp",
        &product_exec,
    )
    .unwrap();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    for cancelled in [false, true] {
        let (_, candidate) = candidate(&world);
        let root = if cancelled {
            TestRoot::with_cancel(&cancel)
        } else {
            TestRoot::new()
        };
        let mut exec = root.exec();
        let result = readmit_task_counterexample(
            RequestIndex::new(0),
            &product,
            &subject,
            &claim,
            Some(candidate),
            &mut fsl_replay::TaskReplayResources {
                exec: &mut exec,
                identity: system.identity_limits(),
            },
            &mut output_owner(),
        );
        if cancelled {
            let original = result.expect_err("a cancelled context stops the replay");
            let error = public_refusal(original);
            assert!(
                matches!(error, super::super::AnalyzeRefusal::TaskReplay(ref native)
                if matches!(native.as_ref(), fsl_replay::outcome::TaskProductTraceReplayRefusal::Resources(_))),
                "{error:?}"
            );
            assert_eq!(
                error.document().category(),
                filament_semantic_value::catalog::Category::Incomplete
            );
        } else {
            let (_, _, terminal) = result
                .unwrap_or_else(|_| panic!("the honest complete counterexample replays"))
                .expect("the honest miss is decisive");
            assert!(matches!(
                terminal.value().native_value(),
                fsl_replay::TerminalValue::Refuted
            ));
            let context = terminal
                .transfer_context()
                .expect("the native issuer retains its own request");
            assert_eq!(context.claim, claim);
            assert_eq!(context.kind, Capability::Schedulability);
            assert!(context.matches_value(terminal.value()));
        }
    }
}

#[trace("FR-289-AC-3", "FR-237-AC-16", "FSpec-FR-331-AC-87")]
#[test]
fn task_native_seal_keeps_the_original_output_retention_first_denial() {
    let world = world();
    let (claim, candidate) = candidate(&world);
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product_root = TestRoot::new();
    let mut product_exec = product_root.exec();
    let product = TaskProductSystem::new(
        TimedSystem::new(&system, "M", &product_exec).unwrap(),
        "SFp",
        &product_exec,
    )
    .unwrap();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut output = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: 3,
        output_bytes: 0,
    });
    output.admit_work(3).unwrap();
    let refused = readmit_task_counterexample(
        RequestIndex::new(0),
        &product,
        &subject,
        &claim,
        Some(candidate),
        &mut fsl_replay::TaskReplayResources {
            exec: &mut exec,
            identity: system.identity_limits(),
        },
        &mut output,
    );
    let Err(Refusal::ReplayMaterialization(original)) = refused else {
        panic!("retaining the checked context must return its original owner refusal");
    };
    assert!(matches!(
        *original,
        fsl_replay::ReplayRefusal::OutputAdmission(
            fsl_foundation::budget::OutputAdmissionFailure::Work {
                limit: 3,
                consumed: 3,
                requested: 1
            }
        )
    ));
    assert_eq!(output.work_units(), 3);
    assert_eq!(output.output_bytes(), 0);
}

#[trace("FR-237-AC-16")]
#[test]
fn task_readmission_executes_the_public_native_wire_refusal_variant() {
    let world = world();
    let (claim, mut candidate) = candidate(&world);
    candidate.1["prefix"] = serde_json::json!("not an array");
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product_root = TestRoot::new();
    let mut product_exec = product_root.exec();
    let product = TaskProductSystem::new(
        TimedSystem::new(&system, "M", &product_exec).unwrap(),
        "SFp",
        &product_exec,
    )
    .unwrap();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let original = readmit_task_counterexample(
        RequestIndex::new(0),
        &product,
        &subject,
        &claim,
        Some(candidate),
        &mut fsl_replay::TaskReplayResources {
            exec: &mut exec,
            identity: system.identity_limits(),
        },
        &mut output_owner(),
    )
    .expect_err("the actual wire reader refuses its malformed prefix");
    let error = public_refusal(original);
    assert!(
        matches!(error, super::super::AnalyzeRefusal::TaskCounterexampleWire(ref native)
        if matches!(native.as_ref(), fsl_replay::TemporalCounterexampleReadRefusal::MalformedWire { pointer, .. } if pointer == "/prefix")),
        "{error:?}"
    );
    assert_eq!(
        error.document().category(),
        filament_semantic_value::catalog::Category::Refusal
    );
}

#[trace(
    "FR-237-AC-16",
    "FR-621-AC-11",
    "FSpec-FR-272-AC-16",
    "FSpec-FR-272-AC-19"
)]
#[test]
fn a_readmission_bound_stop_keeps_the_index_native_limit_and_entered_stage() {
    use super::super as analysis;
    let world = world();
    let (claim, _) = candidate(&world);
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product_root = TestRoot::new();
    let mut product_exec = product_root.exec();
    let product = TaskProductSystem::new(
        TimedSystem::new(&system, "M", &product_exec).unwrap(),
        "SFp",
        &product_exec,
    )
    .unwrap();
    let invoke = || {
        let (_, candidate) = candidate(&world);
        let check_root = TestRoot::new();
        let mut check_exec = check_root.exec();
        let outcome = crate::zone_check::check_task_product(
            &product,
            crate::zone_check::TaskProductSearchLimits { max_work: 4096 },
            &mut check_exec,
        )
        .unwrap();
        let root = TestRoot::new();
        let mut exec = root.exec();
        readmitted_report(
            RequestIndex::new(0),
            &product,
            &subject,
            &claim,
            Some(candidate),
            &mut fsl_replay::TaskReplayResources {
                exec: &mut exec,
                identity: system.identity_limits(),
            },
            outcome,
            &mut output_owner(),
        )
    };
    let pre_entry = || {
        let check_root = TestRoot::new();
        let mut check_exec = check_root.exec();
        let outcome = crate::zone_check::check_task_product(
            &product,
            crate::zone_check::TaskProductSearchLimits { max_work: 0 },
            &mut check_exec,
        )
        .unwrap();
        assert!(matches!(
            outcome,
            crate::zone_check::TaskProductSearchOutcome::Stopped { .. }
        ));
        let root = TestRoot::new();
        let mut exec = root.exec();
        let report = readmitted_report(
            RequestIndex::new(0),
            &product,
            &subject,
            &claim,
            None,
            &mut fsl_replay::TaskReplayResources {
                exec: &mut exec,
                identity: system.identity_limits(),
            },
            outcome,
            &mut output_owner(),
        )
        .unwrap_or_else(|_| panic!("an earlier search stop never enters readmission"));
        assert!(!report.readmission_entered && report.readmission_stop.is_none());
        report
    };
    let emit = |report: TaskProductReport, sibling: Option<TaskProductReport>| {
        let stop_address = report.readmission_stop.as_deref().map(std::ptr::from_ref);
        let mut records = Vec::new();
        if let Some(sibling) = sibling {
            records.push(analysis::settle_frames::task_product(
                RequestIndex::new(83),
                analysis::BackendId::new(crate::zone_check::manifest::BACKEND_ID),
                Box::new(sibling),
                None,
            ));
        }
        records.push(analysis::settle_frames::task_product(
            RequestIndex::new(7),
            analysis::BackendId::new(crate::zone_check::manifest::BACKEND_ID),
            Box::new(report),
            None,
        ));
        let diagnostic_items = records
            .iter()
            .map(analysis::AnalyzeRecord::diagnostic_context)
            .collect();
        let mut details: Vec<_> = records.iter_mut().map(analysis::ItemDetail::of).collect();
        details.reverse();
        assert_eq!(
            details
                .iter()
                .find(|detail| detail.request_index == RequestIndex::new(7))
                .unwrap()
                .readmission_stop
                .as_deref()
                .map(std::ptr::from_ref),
            stop_address
        );
        let cancel = filament_exact::Cancel::new();
        let route_root = analysis::AnalyzeLimits::published(
            analysis::DeadlineSupply::Unbounded,
        )
        .route_root(&cancel);
        let exec = route_root.exec();
        let (records, counterexamples, recording_settlements) =
            analysis::split_records_over_retaining(records, Some(&world.package), &exec);
        drop(exec);
        let mut outcome = analysis::AnalyzeOutcome {
            route_root,
            records,
            precomputed_outcomes: Default::default(),
            counterexamples,
            recording_settlements,
            diagnostic_items,
            details,
            aggregate: Ok(analysis::Aggregate::Attainable),
            shared_recording_outputs: Default::default(),
            diagnostics: Vec::new(),
            item_diagnostics: Default::default(),
            protocol_conformance: Default::default(),
            closed_form: Default::default(),
            graphs: Default::default(),
            output_admission: std::cell::RefCell::new(OutputAdmission::new(
                fsl_foundation::budget::OutputAdmissionLimits {
                    work_units: 1_000_000,
                    output_bytes: 1_000_000,
                },
            )),
        };
        let document = outcome
            .document()
            .expect("the usual public outcome writer retains the actual report");
        serde_json::from_slice::<serde_json::Value>(
            &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
        )
        .unwrap()
    };
    let report = invoke().unwrap_or_else(|_| panic!("the honest original replay is admitted"));
    assert!(
        report.readmission_entered
            && report.readmission_stop.is_none()
            && report.counterexample.is_some()
    );
    let positive = emit(report, Some(pre_entry()));
    assert_eq!(positive["last_stage"], "S8");
    let items = positive["items"].as_array().unwrap();
    assert_eq!(items.len(), 2);
    let item = items
        .iter()
        .find(|item| item["request_index"] == 7)
        .unwrap();
    assert_eq!(item["result"], "refuted");
    assert!(item.get("counterexample").is_some());

    let mut report = invoke().unwrap_or_else(|_| panic!("the honest original replay is admitted"));
    report.counterexample = None;
    report.temporal_counterexample = None;
    report.readmission_stop = Some(Box::new(bound_stop()));
    let wire = emit(report, Some(pre_entry()));
    assert_eq!(wire["last_stage"], "S8");
    let items = wire["items"].as_array().unwrap();
    assert_eq!(items.len(), 2);
    let item = items
        .iter()
        .find(|item| item["request_index"] == 7)
        .unwrap();
    assert_eq!(item["result"], "incomplete");
    assert!(item.get("counterexample").is_none() && item.get("replay").is_none());
    assert_stop_diagnostic(&item["diagnostics"][0]);
    let sibling = items
        .iter()
        .find(|item| item["request_index"] == 83)
        .unwrap();
    assert_eq!(sibling["result"], "incomplete");
    assert!(sibling.get("counterexample").is_none() && sibling.get("replay").is_none());

    let before = emit(pre_entry(), None);
    assert_eq!(before["last_stage"], "S6c");
    let item = &before["items"][0];
    assert_eq!(item["request_index"], 7);
    assert_eq!(item["result"], "incomplete");
    assert!(item.get("counterexample").is_none() && item.get("replay").is_none());
}

#[trace("FR-237-AC-16", "FSpec-FR-272-AC-16", "FSpec-FR-272-AC-19")]
#[test]
fn readmission_projection_names_the_stopped_setting_and_bound() {
    let stop = bound_stop();
    let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: 100_000,
        output_bytes: 100_000,
    });
    let diagnostic = readmission_diagnostic(&stop, &mut owner).unwrap();
    let wire = serde_json::to_value(diagnostic).unwrap();
    assert_stop_diagnostic(&wire);
}

#[trace("FR-237-AC-16")]
#[test]
fn readmission_keeps_a_native_semantic_refusal_after_accounting_settlement_changes() {
    let world = world();
    let (claim, mut candidate) = candidate(&world);
    let prefix = candidate.1["prefix"].as_array_mut().unwrap();
    let task = prefix
        .iter_mut()
        .find(|step| step["transition"]["type"] == "task-transition")
        .unwrap();
    task["transition"]["generation"] = serde_json::json!(99);
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product_root = TestRoot::new();
    let mut product_exec = product_root.exec();
    let product = TaskProductSystem::new(
        TimedSystem::new(&system, "M", &product_exec).unwrap(),
        "SFp",
        &product_exec,
    )
    .unwrap();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let result = readmission_result(readmit_task_counterexample(
        RequestIndex::new(0),
        &product,
        &subject,
        &claim,
        Some(candidate),
        &mut fsl_replay::TaskReplayResources {
            exec: &mut exec,
            identity: system.identity_limits(),
        },
        &mut output_owner(),
    ));
    let error = public_refusal(result.unwrap_err());
    assert!(
        matches!(error, super::super::AnalyzeRefusal::TaskReplay(_)),
        "{error:?}"
    );
    assert_eq!(
        error.document().category(),
        filament_semantic_value::catalog::Category::Refusal
    );
}
