// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native task readmission failures survive the shipped report settlement.

use super::*;
use filament_exact::{Cancel, Meter};
use fsl_eval::simulation::model::{TaskProductSystem, TimedSystem};
use ix_trace_rs::trace;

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

#[trace("FR-237-AC-16")]
#[test]
fn task_readmission_executes_the_public_native_replay_refusal_variant() {
    let world = world();
    let (claim, candidate) = candidate(&world);
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "SFp").unwrap();
    let cancel = Cancel::new();
    for work in [100_000_000, 0] {
        let mut limits = world.request().limits.meter;
        limits.work_units = work;
        let mut meter = Meter::new(limits).with_cancel(cancel.clone());
        let result = readmit_task_counterexample(
            &product,
            &subject,
            &claim,
            Some(candidate.clone()),
            &mut fsl_replay::TaskReplayResources {
                accounting: &mut meter,
                identity: system.identity_limits(),
                cancel: &cancel,
            },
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
            assert!(
                matches!(result, Ok(Some(_))),
                "the honest complete counterexample replays"
            );
        }
    }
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
    let mut meter = Meter::new(world.request().limits.meter).with_cancel(cancel.clone());
    let original = readmit_task_counterexample(
        &product,
        &subject,
        &claim,
        Some(candidate),
        &mut fsl_replay::TaskReplayResources {
            accounting: &mut meter,
            identity: system.identity_limits(),
            cancel: &cancel,
        },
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

#[trace("FR-237-AC-16")]
#[test]
fn readmission_one_below_needed_keeps_the_index_native_limit_and_entered_stage() {
    use filament_exact::{Charge, ChargePoint, Integer, LimitKind};
    let world = world();
    let (claim, candidate) = candidate(&world);
    let subject = fsl_replay::checked_subject(&world.request(), Vec::new()).unwrap();
    let system = world.system();
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "SFp").unwrap();
    let cancel = Cancel::new();
    let invoke = |meter: &mut Meter| {
        readmission_result(readmit_task_counterexample(
            &product,
            &subject,
            &claim,
            Some(candidate.clone()),
            &mut fsl_replay::TaskReplayResources {
                accounting: meter,
                identity: system.identity_limits(),
                cancel: &cancel,
            },
        ))
    };
    let mut limits = world.request().meter;
    limits.work_units = 1_000_000;
    let mut honest = Meter::new(limits).with_cancel(cancel.clone());
    let (reproduced, stop) =
        invoke(&mut honest).unwrap_or_else(|_| panic!("the honest default replay is admitted"));
    assert!(reproduced.is_some() && stop.is_none());
    let needed = honest.consumed(LimitKind::WorkUnits);
    assert!(needed > 1 && needed < limits.work_units);

    for (allowance, precharged) in [(needed - 1, 0_u64), (0, 0), (3, 3)] {
        limits.work_units = allowance;
        let mut meter = Meter::new(limits).with_cancel(cancel.clone());
        if precharged != 0 {
            meter
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(precharged)))
                .unwrap();
        }
        let (reproduced, stop) =
            invoke(&mut meter).unwrap_or_else(|_| panic!("the accounting stop retains its item"));
        assert!(reproduced.is_none());
        let stop = stop.expect("the native denial is moved into this item");
        assert_eq!(stop.limit_kind, LimitKind::WorkUnits);
        assert_eq!(stop.limit, allowance);
        assert_eq!(stop.consumed, meter.consumed(LimitKind::WorkUnits));
        let original_address = std::ptr::from_ref(stop.as_ref());
        let original_point = stop.charge_point;
        let original_next = stop.next_charge.to_string();
        let outcome = crate::zone_check::check_task_product(
            &product,
            crate::zone_check::TaskProductSearchLimits { max_work: 4096 },
        )
        .unwrap();
        assert!(matches!(
            outcome,
            crate::zone_check::TaskProductSearchOutcome::Refuted(_)
        ));
        let index = RequestIndex::new(7);
        let mut record = super::super::settle_frames::task_product(
            index,
            super::super::BackendId::new(crate::zone_check::manifest::BACKEND_ID),
            Box::new(TaskProductReport {
                readmission_entered: true,
                readmission_stop: Some(stop),
                outcome,
                counterexample: None,
                temporal_counterexample: None,
                task_search: None,
                backend_counterexample: None,
                backend_task_search: None,
                backend_certificate: None,
                proof: None,
            }),
            None,
        );
        assert_eq!(
            std::ptr::from_ref(
                record
                    .task_product
                    .as_ref()
                    .unwrap()
                    .readmission_stop
                    .as_ref()
                    .unwrap()
                    .as_ref()
            ),
            original_address
        );
        let detail = super::super::ItemDetail::of(&mut record);
        let super::super::AnalysisSettlement::Terminal(terminal) = record.settlement else {
            panic!("the stopped item retains its terminal")
        };
        assert!(
            matches!(terminal.value().incomplete_cause(), Some(fsl_replay::IncompleteCause::LimitReached { limit: fsl_replay::ModelCheckLimit::EvaluationMeter { counter: LimitKind::WorkUnits }, value, .. }) if *value == allowance)
        );
        let other = fsl_replay::TerminalRecord::incomplete(
            RequestIndex::new(8),
            super::super::BackendId::new(crate::zone_check::manifest::BACKEND_ID),
            fsl_replay::IncompleteCause::UnresolvedDynamics,
        );
        let mut output = OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 100_000,
            output_bytes: 100_000,
        });
        let document = super::super::analyze_document_routed_with_conformance(
            &mut [*terminal, other],
            &[],
            &[(index, super::super::ItemRoute::InProcess)]
                .into_iter()
                .collect(),
            Default::default(),
            &Default::default(),
            &Default::default(),
            [&detail].into_iter(),
            &mut output,
        )
        .unwrap();
        let wire: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
        )
        .unwrap();
        assert_eq!(wire["last_stage"], "S8");
        assert_eq!(wire["items"].as_array().unwrap().len(), 2);
        let item = &wire["items"][0];
        assert!(item.get("counterexample").is_none() && item.get("replay").is_none());
        let details = &item["diagnostics"][0]["details"];
        assert_eq!(details["setting"], "accounting.work_units");
        assert_eq!(details["value"], allowance);
        assert_eq!(details["consumed"], meter.consumed(LimitKind::WorkUnits));
        assert_eq!(details["next_charge"], original_next);
        assert_eq!(details["charge_point"], original_point.as_str());
        assert_eq!(details["stage"], "S8");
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
    let mut meter = Meter::new(world.request().meter).with_cancel(cancel.clone());
    let result = readmission_result(readmit_task_counterexample(
        &product,
        &subject,
        &claim,
        Some(candidate),
        &mut fsl_replay::TaskReplayResources {
            accounting: &mut meter,
            identity: system.identity_limits(),
            cancel: &cancel,
        },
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
