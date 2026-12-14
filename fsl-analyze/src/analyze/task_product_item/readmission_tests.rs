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
