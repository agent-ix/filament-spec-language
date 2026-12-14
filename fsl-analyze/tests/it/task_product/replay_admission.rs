// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete task replay borrows original resources and checked bindings.

use super::*;
use filament_exact::{CancelCause, Charge, ChargePoint, Integer, LimitKind, Meter};
use fsl_replay::outcome::TaskProductTraceReplayRefusal as Refused;
use fsl_replay::{TaskReplayResourceRefusal, TaskReplayResources};

#[trace("FR-237-AC-16")]
#[test]
fn public_task_replay_uses_zero_precharged_and_original_cancel_resources() {
    let world = tick_world(&["a", "b"]);
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").unwrap();
    let product = TaskProductSystem::new(timed, "TwoFp").unwrap();
    let payload = refutation_of(&product);
    let (subject, claim) = replay_inputs(&world);
    for (allowance, precharged, cancelled) in [
        (0, 0, false),
        (3, 3, false),
        (100_000_000, 0, true),
        (100_000_000, 0, false),
    ] {
        let cancel = filament_exact::Cancel::new();
        let mut limits = world.request().meter;
        limits.work_units = allowance;
        let mut meter = Meter::new(limits).with_cancel(cancel.clone());
        if precharged != 0 {
            meter
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(precharged)))
                .unwrap();
        }
        if cancelled {
            cancel.cancel(CancelCause::Deadline);
        }
        let result = fsl_replay::replay_task_product_counterexample(
            &subject,
            &claim,
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            &payload,
            &mut TaskReplayResources {
                accounting: &mut meter,
                identity: system.identity_limits(),
                cancel: &cancel,
            },
        );
        if cancelled {
            assert!(
                matches!(
                    result,
                    Err(Refused::Resources(TaskReplayResourceRefusal::Cancelled(
                        CancelCause::Deadline
                    )))
                ),
                "{result:?}"
            );
        } else if allowance == precharged {
            assert!(
                matches!(
                    result,
                    Err(Refused::Resources(TaskReplayResourceRefusal::Accounting(_)))
                ),
                "{result:?}"
            );
            assert_eq!(meter.consumed(LimitKind::WorkUnits), precharged);
        } else {
            assert!(
                matches!(
                    result
                        .as_ref()
                        .map(fsl_replay::ModelTraceSettlement::observation),
                    Ok(fsl_replay::ModelTraceObservation::Reproduced { .. })
                ),
                "{result:?}"
            );
            assert!(meter.consumed(LimitKind::WorkUnits) > 0);
        }
    }
}

#[trace("FR-249-AC-18", "FR-237-AC-16")]
#[test]
fn concrete_replay_keeps_same_model_alias_releases_and_refuses_a_foreign_binding() {
    let original = tick_world(&["a", "b"]);
    let system = original.system();
    let product = TaskProductSystem::new(TimedSystem::new(&system, "M").unwrap(), "TwoFp").unwrap();
    let payload = refutation_of(&product);
    for foreign in [false, true] {
        let doc = document(&[], &[("tick", &["phase"])]);
        let other = crate::timed_world::renamed_package(&doc, "test/other");
        let identity = if foreign { "test/other" } else { "test/timed" };
        let world = crate::timed_world::world_built_with_packages(
            &doc,
            &[&other],
            crate::zone_search::TIMED,
            &format!(
                "model N = \"{identity}\";\n{DENSE}\
             pre TickReady using v on M::Call::tick {{ self.phase = 0 }}\n\
             post TickFired using v on M::Call::tick {{ self.phase = 1 }}\n\
             taskset Two {{ task a sporadic 10 ms deadline 2 ms bcet 3 ms wcet 3 ms priority 1 lo; \
             task b sporadic 10 ms deadline 10 ms bcet 1 ms wcet 1 ms priority 2 lo; }}\n\
             release Two.a on M::Call::tick;\nrelease Two.b on N::Call::tick;\n\
             schedulable TwoFp on Two under fixed_priority;\n"
            ),
        );
        let (subject, claim) = replay_inputs(&world);
        let cancel = filament_exact::Cancel::new();
        let mut meter = Meter::new(world.request().meter).with_cancel(cancel.clone());
        let result = fsl_replay::replay_task_product_trace(
            &subject,
            &claim,
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            &payload,
            &mut TaskReplayResources {
                accounting: &mut meter,
                identity: world.system().identity_limits(),
                cancel: &cancel,
            },
        );
        if foreign {
            assert!(
                matches!(
                    result,
                    Err(Refused::Plan(
                        fsl_eval::simulation::model::TaskProductPlanRefusal::UnknownTimedOperation
                    ))
                ),
                "{result:?}"
            );
        } else {
            assert!(
                result.is_ok(),
                "same checked model under another alias: {result:?}"
            );
        }
    }
}
