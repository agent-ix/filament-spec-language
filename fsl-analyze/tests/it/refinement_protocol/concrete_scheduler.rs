// SPDX-License-Identifier: AGPL-3.0-or-later
//! A concrete protocol whose second branch implements the required abstract step.
use crate::refinement_aux::{Unit, World, UNLIMITED};
use filament_exact::Cancel;
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::{ModelInstance, ModelSubject, RoleBinding};
use fsl_eval::simulation::protocol::{FairnessOrigin, ResolvedMemory};
use fsl_replay::{
    checked_subject, replay_refinement_trace, ConcreteTransition, LivenessHalf, ModelCheckLimits,
    ModelCheckOutcome, ModelTraceRefusal, ProtocolBindingData, RefinementRead,
    RefinementReplayRequest, ReplayRefusal, SafetyOutcome, SimulationCertificateRequest,
    TemporalCounterexample,
};
use ix_trace_rs::trace;

fn unit() -> Unit {
    Unit::hidden_fairness_model_over(
        1,
        0,
        &["flip", "other"],
        (&["tick", "tock"], &[]),
        super::STARVING_CONTRACTS,
    )
}

fn world<'u>(unit: &'u Unit, scheduler: &str) -> World<'u> {
    unit.world(&format!(
        "protocol Forever using p over (m: Impl::M) on origin {{
        role w on Impl::M; {scheduler}
        run parallel Both {{
            branch a sequence A {{ repeat LA by w visible () while {{ true }}
                attempt Tick by w on Impl::M::tick contracts [] as (t: Impl::M) {{ true }}; }}
            branch b sequence B {{ repeat LB by w visible () while {{ true }}
                attempt Tock by w on Impl::M::tock contracts [] as (u: Impl::M) {{ true }}; }}
        }} join all [a, b];
        finish Done as (d: Boolean) {{ true }};
    }}
    refinement FairRun using inf abstract Spec concrete Impl {{
        population Spec::ms from Impl::ms;
        object Spec::M from Impl::M {{ v = self.v; }}
        step fork Impl::Forever::Both -> stutter;
        step join Impl::Forever::Both -> stutter;
        step memory drain -> stutter;
        step Impl::Forever::Done -> stutter;
        step Impl::M::tick -> Spec::M::flip(self);
        step Impl::M::tock -> Spec::M::other(self);
        ensure fair weak Spec::M::other;
    }}"
    ))
}

fn binding(unit: &Unit, world: &World<'_>) -> ProtocolBindingData {
    ProtocolBindingData {
        protocol: "Forever".to_owned(),
        over: ModelInstance {
            population: unit.concrete_key("ms"),
            key: "m".to_owned(),
        },
        roles: vec![RoleBinding {
            role: "w".to_owned(),
            model: "example/hidden-fairness-impl".to_owned(),
        }],
        memory: ResolvedMemory::resolve(
            world
                .package()
                .checked()
                .protocol("Forever")
                .expect("protocol"),
            &[],
        )
        .expect("SC"),
        capacities: Vec::new(),
    }
}

fn run(unit: &Unit, world: &World<'_>) -> ModelCheckOutcome<ConcreteTransition> {
    let result = check_refinement(
        RefinementCheckRequest {
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(UNLIMITED),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            concrete_protocol_binding: Some(binding(unit, world)),
            abstract_protocol_binding: None,
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            retained: None,
            limits: ModelCheckLimits::default(),
        },
        &Cancel::new(),
    )
    .expect("both subjects admit");
    assert!(
        matches!(result.safety, SafetyOutcome::Holds { .. }),
        "{:?}",
        result.safety
    );
    let Some(LivenessHalf::Checked(outcome)) = result.liveness else {
        panic!("liveness required")
    };
    outcome
}

fn starving(unit: &Unit) -> Box<TemporalCounterexample<ConcreteTransition>> {
    let outcome = run(unit, &world(unit, "scheduling adversarial;"));
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("branch B may starve: {outcome:?}")
    };
    counterexample
}

#[trace("FR-143-AC-5")]
#[test]
fn protocol_scc_fair_scheduler_has_no_violation() {
    let unit = unit();
    let outcome = run(&unit, &world(&unit, ""));
    assert!(
        matches!(outcome, ModelCheckOutcome::HoldsReduced { .. }),
        "{outcome:?}"
    );
}

#[trace("FR-143-AC-5")]
#[test]
fn protocol_scc_adversarial_scheduler_returns_violation() {
    let trace = starving(&unit());
    assert!(trace.lasso.is_some());
    assert!(matches!(
        trace.refinement,
        Some(fsl_replay::RefinementFailure::HiddenUnfair { .. })
    ));
}

#[trace("FR-143-AC-5", "FR-145-AC-4")]
#[test]
fn protocol_unfair_trace_is_refused_by_replay() {
    let unit = unit();
    let trace = starving(&unit);
    let fair = world(&unit, "");
    let cancel = Cancel::new();
    let request = RefinementReplayRequest {
        cancel: &cancel,
        subject: SimulationCertificateRequest {
            concrete: checked_subject(&fair.concrete_request(UNLIMITED), Vec::new())
                .expect("subject"),
            refinement: fair.refinement().name().to_owned(),
            abstract_initial: vec![fair.abstract_initial()].into(),
            concrete_protocol_binding: Some(binding(&unit, &fair)),
            abstract_protocol_binding: None,
        },
        retained: None,
        limits: ModelCheckLimits::default(),
    };
    let replay = replay_refinement_trace(&request, &trace);
    let Err(ReplayRefusal::ModelTrace(failure)) = replay else {
        panic!("unfair trace: {replay:?}")
    };
    assert!(
        matches!(failure.as_ref(),ModelTraceRefusal::UnfairProtocolLasso {constraint} if constraint.origin()==FairnessOrigin::Scheduler),
        "{failure:?}"
    );
}
