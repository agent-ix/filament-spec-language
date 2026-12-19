// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native task readmission failures survive the shipped report settlement.

use super::*;
use filament_exact::{Cancel, Meter};
use fsl_eval::simulation::model::{TaskProductSystem, TimedSystem};
use ix_trace_rs::trace;

/// The published `storage.checker_bytes` default each replay's checker holds.
const CHECKER_BYTES: u64 = 1_073_741_824;

fn output_owner() -> OutputAdmission {
    OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        work_units: 100_000,
        output_bytes: 1_000_000,
    })
}

fn scalar_fields(stop: &filament_exact::Incomplete) -> serde_json::Value {
    serde_json::json!({
        "stage": "value-evaluation",
        "accounting_contract": "filament.value.accounting/v1",
        "limit_kind": stop.limit_kind.as_str(),
        "limit": stop.limit,
        "consumed": stop.consumed,
        "next_charge": stop.next_charge.to_string(),
        "charge_point": stop.charge_point.as_str(),
    })
}

/// Where a held stop's native payload lives, which moving the report keeps.
fn held_address(stop: Option<&ReadmissionStop>) -> Option<*const ()> {
    stop.map(|stop| match stop {
        ReadmissionStop::Accounting(stop) => std::ptr::from_ref(&**stop).cast(),
        ReadmissionStop::Storage(record) => std::ptr::from_ref(&**record).cast(),
    })
}

fn assert_scalar_diagnostic(diagnostic: &serde_json::Value, fields: &serde_json::Value) {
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
        &diagnostic["details"], fields,
        "all seven original scalar fields, without stage-limit aliases"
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
    let claim = fsl_semantics::source::schedule_claim_occurrence(
        &world.package.checked().task_sets().claims()[0],
    )
    .unwrap();
    let system = world.system();
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "SFp").unwrap();
    let outcome = crate::zone_check::check_task_product(
        &product,
        crate::zone_check::TaskProductSearchLimits { max_work: 4096 },
    )
    .unwrap();
    let crate::zone_check::TaskProductSearchOutcome::Refuted(refutation) = outcome else {
        panic!("the one-shot overload has a real miss");
    };
    let candidate = task_counterexample(&product, &refutation.trace, &claim)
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
    let (claim, candidate) = candidate(&world);
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "SFp").unwrap();
    let cancel = Cancel::new();
    let checker_bounds = fsl_replay::checker_bounds(&cancel);
    let checker = fsl_foundation::exec::Exec::route_root(
        &checker_bounds,
        fsl_replay::checker_storage(CHECKER_BYTES),
    );
    for work in [100_000_000, 0] {
        let mut limits = world.request().limits.meter;
        limits.work_units = work;
        let mut meter = Meter::new(limits).with_cancel(cancel.clone());
        let result = readmit_task_counterexample(
            RequestIndex::new(0),
            &product,
            &subject,
            &claim,
            Some(candidate.clone()),
            &mut fsl_replay::TaskReplayResources {
                accounting: &mut meter,
                identity: system.identity_limits(),
                cancel: &cancel,
                exec: &checker,
            },
            &mut output_owner(),
        );
        if work == 0 {
            let original = result.expect_err("the replay stage's original meter refuses");
            let error = public_refusal(original);
            assert!(
                matches!(error, super::super::AnalyzeRefusal::TaskReplay(ref native)
                if matches!(native.as_ref(), fsl_replay::outcome::TaskProductTraceReplayRefusal::Resources(fsl_replay::TaskReplayResourceRefusal::Accounting(_)))),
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
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "SFp").unwrap();
    let cancel = Cancel::new();
    let checker_bounds = fsl_replay::checker_bounds(&cancel);
    let checker = fsl_foundation::exec::Exec::route_root(
        &checker_bounds,
        fsl_replay::checker_storage(CHECKER_BYTES),
    );
    let mut meter = Meter::new(world.request().limits.meter).with_cancel(cancel.clone());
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
            accounting: &mut meter,
            identity: system.identity_limits(),
            cancel: &cancel,
            exec: &checker,
        },
        &mut output,
    );
    let Err(Refusal::ReplayMaterialization(original)) = refused else {
        panic!("retaining the checked context must return its original owner refusal");
    };
    assert!(matches!(*original, fsl_replay::ReplayRefusal::OutputAdmission(
        fsl_foundation::budget::OutputAdmissionFailure::Work { limit: 3, consumed: 3, requested: 1 }
    )));
    assert_eq!(output.work_units(), 3);
    assert_eq!(output.output_bytes(), 0);
    assert!(meter.consumed(filament_exact::LimitKind::WorkUnits) > 0,
        "the one independent replay precedes the new retained context");
}

#[trace("FR-237-AC-16")]
#[test]
fn task_readmission_executes_the_public_native_wire_refusal_variant() {
    let world = world();
    let (claim, mut candidate) = candidate(&world);
    candidate.1["prefix"] = serde_json::json!("not an array");
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "SFp").unwrap();
    let cancel = Cancel::new();
    let checker_bounds = fsl_replay::checker_bounds(&cancel);
    let checker = fsl_foundation::exec::Exec::route_root(
        &checker_bounds,
        fsl_replay::checker_storage(CHECKER_BYTES),
    );
    let mut meter = Meter::new(world.request().limits.meter).with_cancel(cancel.clone());
    let original = readmit_task_counterexample(
        RequestIndex::new(0),
        &product,
        &subject,
        &claim,
        Some(candidate),
        &mut fsl_replay::TaskReplayResources {
            accounting: &mut meter,
            identity: system.identity_limits(),
            cancel: &cancel,
            exec: &checker,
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
    "FSpec-FR-272-AC-19",
    "TC-3312",
    "FR-255-AC-74"
)]
#[test]
fn readmission_one_below_needed_keeps_the_index_native_limit_and_entered_stage() {
    use super::super as analysis;
    use filament_exact::{Charge, ChargePoint, Integer, LimitKind};
    let world = world();
    let (claim, candidate) = candidate(&world);
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "SFp").unwrap();
    let cancel = Cancel::new();
    let checker_bounds = fsl_replay::checker_bounds(&cancel);
    let checker = fsl_foundation::exec::Exec::route_root(
        &checker_bounds,
        fsl_replay::checker_storage(CHECKER_BYTES),
    );
    let invoke = |meter: &mut Meter, checker_bytes: u64| {
        let checker_bounds = fsl_replay::checker_bounds(&cancel);
        let checker = fsl_foundation::exec::Exec::route_root(
            &checker_bounds,
            fsl_replay::checker_storage(checker_bytes),
        );
        let outcome = crate::zone_check::check_task_product(
            &product,
            crate::zone_check::TaskProductSearchLimits { max_work: 4096 },
        )
        .unwrap();
        readmitted_report(
            RequestIndex::new(0),
            &product,
            &subject,
            &claim,
            Some(candidate.clone()),
            &mut fsl_replay::TaskReplayResources {
                accounting: meter,
                identity: system.identity_limits(),
                cancel: &cancel,
                exec: &checker,
            },
            outcome,
            &mut output_owner(),
        )
    };
    let pre_entry = || {
        let outcome = crate::zone_check::check_task_product(
            &product,
            crate::zone_check::TaskProductSearchLimits { max_work: 0 },
        )
        .unwrap();
        assert!(matches!(
            outcome,
            crate::zone_check::TaskProductSearchOutcome::Stopped { .. }
        ));
        let mut limits = world.request().limits.meter;
        limits.work_units = 0;
        let mut meter = Meter::new(limits).with_cancel(cancel.clone());
        let report = readmitted_report(
            RequestIndex::new(0),
            &product,
            &subject,
            &claim,
            None,
            &mut fsl_replay::TaskReplayResources {
                accounting: &mut meter,
                identity: system.identity_limits(),
                cancel: &cancel,
                exec: &checker,
            },
            outcome,
            &mut output_owner(),
        )
        .unwrap_or_else(|_| panic!("an earlier search stop never enters readmission"));
        assert_eq!(meter.consumed(LimitKind::WorkUnits), 0);
        assert!(!report.readmission_entered && report.readmission_stop.is_none());
        report
    };
    let emit = |report: TaskProductReport, sibling: Option<TaskProductReport>| {
        let stop_address = held_address(report.readmission_stop.as_ref());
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
                .as_ref()
                .and_then(|stop| held_address(Some(stop))),
            stop_address
        );
        let (records, counterexamples, recording_settlements) =
            analysis::split_records_over_retaining(records, Some(&world.package));
        let mut outcome = analysis::AnalyzeOutcome {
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
    let mut limits = world.request().limits.meter;
    limits.work_units = 1_000_000;
    let mut measured = Meter::new(limits).with_cancel(cancel.clone());
    let report =
        invoke(&mut measured, CHECKER_BYTES).unwrap_or_else(|_| panic!("the honest original replay is admitted"));
    assert!(
        report.readmission_entered
            && report.readmission_stop.is_none()
            && report.counterexample.is_some()
    );
    let needed = measured.consumed(LimitKind::WorkUnits);
    assert!(needed > 1 && needed < limits.work_units);
    eprintln!("readmission honest measured work N={needed}");

    limits.work_units = needed;
    let mut exact = Meter::new(limits).with_cancel(cancel.clone());
    let report = invoke(&mut exact, CHECKER_BYTES)
        .unwrap_or_else(|_| panic!("a separate invocation at measured N completes"));
    assert_eq!(exact.consumed(LimitKind::WorkUnits), needed);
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

    for (kind, allowance, precharged) in [
        (LimitKind::WorkUnits, needed - 1, 0_u64),
        (LimitKind::WorkUnits, 0, 0),
        (LimitKind::WorkUnits, 3, 3),
    ] {
        limits = world.request().limits.meter;
        limits.work_units = allowance;
        let mut meter = Meter::new(limits).with_cancel(cancel.clone());
        if precharged != 0 {
            meter
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(precharged)))
                .unwrap();
        }
        let report =
            invoke(&mut meter, CHECKER_BYTES)
                .unwrap_or_else(|_| panic!("the accounting stop retains its item"));
        assert!(report.readmission_entered);
        assert!(report.counterexample.is_none() && report.temporal_counterexample.is_none());
        let Some(ReadmissionStop::Accounting(stop)) = report.readmission_stop.as_ref() else {
            panic!("production report keeps the native denial");
        };
        assert_eq!(stop.limit_kind, kind);
        assert_eq!(stop.limit, allowance);
        assert_eq!(stop.consumed, meter.consumed(kind));
        let original_fields = scalar_fields(stop);
        let wire = emit(report, Some(pre_entry()));
        assert_eq!(wire["last_stage"], "S8");
        let items = wire["items"].as_array().unwrap();
        assert_eq!(items.len(), 2);
        let item = items
            .iter()
            .find(|item| item["request_index"] == 7)
            .unwrap();
        assert_eq!(item["result"], "incomplete");
        assert_eq!(item["cause"]["kind"], "limit-reached");
        assert_eq!(
            item["cause"]["setting"],
            format!("accounting.{}", kind.as_str())
        );
        assert_eq!(item["cause"]["value"], allowance);
        assert!(item.get("counterexample").is_none() && item.get("replay").is_none());
        assert_scalar_diagnostic(&item["diagnostics"][0], &original_fields);
        let sibling = items
            .iter()
            .find(|item| item["request_index"] == 83)
            .unwrap();
        assert_eq!(sibling["result"], "incomplete");
        assert!(sibling.get("counterexample").is_none() && sibling.get("replay").is_none());
    }

    // FR-255-AC-74: a replay whose checker needs more than
    // `storage.checker_bytes` holds its item with the storage stop; the
    // request is not refused and the sibling still settles.
    let mut meter = Meter::new(world.request().limits.meter).with_cancel(cancel.clone());
    let report = invoke(&mut meter, 0)
        .unwrap_or_else(|_| panic!("the checker storage stop retains its item"));
    assert!(report.readmission_entered);
    assert!(report.counterexample.is_none() && report.temporal_counterexample.is_none());
    let Some(ReadmissionStop::Storage(record)) = report.readmission_stop.as_ref() else {
        panic!("production report keeps the checker storage stop");
    };
    assert_eq!(
        record.cause,
        fsl_foundation::stop_record::StopCause::StorageLimit
    );
    assert_eq!(record.setting, Some("storage.checker_bytes"));
    assert_eq!(record.bound, Some(0));
    let wire = emit(report, Some(pre_entry()));
    assert_eq!(wire["last_stage"], "S8");
    let items = wire["items"].as_array().unwrap();
    assert_eq!(items.len(), 2);
    let item = items
        .iter()
        .find(|item| item["request_index"] == 7)
        .unwrap();
    assert_eq!(item["result"], "incomplete");
    assert_eq!(item["cause"]["kind"], "limit-reached");
    assert_eq!(item["cause"]["setting"], "storage.checker_bytes");
    assert_eq!(item["cause"]["value"], 0);
    assert!(item.get("counterexample").is_none() && item.get("replay").is_none());

    let before = emit(pre_entry(), None);
    assert_eq!(before["last_stage"], "S6c");
    let item = &before["items"][0];
    assert_eq!(item["request_index"], 7);
    assert_eq!(item["result"], "incomplete");
    assert!(item.get("counterexample").is_none() && item.get("replay").is_none());
}

#[trace("FR-237-AC-16", "FSpec-FR-272-AC-16", "FSpec-FR-272-AC-19")]
#[test]
fn scalar_readmission_projection_keeps_nonwork_and_larger_than_u64_charges() {
    use filament_exact::{Charge, ChargePoint, Integer, LimitKind};
    let world = world();
    let mut limits = world.request().limits.meter;
    limits.result_units = 0;
    let huge = Integer::from(u64::MAX).add(&Integer::from(1_u64));
    for charge in [
        Charge::new(ChargePoint::GraphResultRetain).results(1),
        Charge::new(ChargePoint::GraphResultRetain).exact_size(LimitKind::IntegerBits, huge),
    ] {
        let mut meter = Meter::new(limits);
        let stop = meter
            .charge(charge)
            .expect_err("the original non-work scalar counter denies");
        assert!(matches!(
            stop.limit_kind,
            LimitKind::ResultUnits | LimitKind::IntegerBits
        ));
        let fields = scalar_fields(&stop);
        let mut owner = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: 100_000,
        });
        let diagnostic = readmission_diagnostic(&stop, &mut owner).unwrap();
        let wire = serde_json::to_value(diagnostic).unwrap();
        assert_scalar_diagnostic(&wire, &fields);
        if stop.limit_kind == LimitKind::IntegerBits {
            assert_eq!(wire["details"]["next_charge"], "18446744073709551616");
        }
    }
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
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "SFp").unwrap();
    let cancel = Cancel::new();
    let checker_bounds = fsl_replay::checker_bounds(&cancel);
    let checker = fsl_foundation::exec::Exec::route_root(
        &checker_bounds,
        fsl_replay::checker_storage(CHECKER_BYTES),
    );
    let mut meter = Meter::new(world.request().limits.meter).with_cancel(cancel.clone());
    let result = readmission_result(readmit_task_counterexample(
        RequestIndex::new(0),
        &product,
        &subject,
        &claim,
        Some(candidate),
        &mut fsl_replay::TaskReplayResources {
            accounting: &mut meter,
            identity: system.identity_limits(),
            cancel: &cancel,
            exec: &checker,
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
