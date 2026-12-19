// SPDX-License-Identifier: AGPL-3.0-or-later
//! A concrete protocol whose second branch implements the required abstract step.
use crate::refinement_aux::{Unit, World};
use filament_exact::Cancel;
use fsl_analyze::test_context::TestRoot;
use fsl_foundation::exec::Exec;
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

fn concrete_protocol(name: &str, scheduler: &str) -> String {
    format!(
        "protocol {name} using p over (m: Impl::M) on origin {{
        role w on Impl::M; {scheduler}
        run parallel Both {{
            branch a sequence A {{ repeat LA by w visible () while {{ true }}
                attempt Tick by w on Impl::M::tick contracts [] as (t: Impl::M) {{ true }}; }}
            branch b sequence B {{ repeat LB by w visible () while {{ true }}
                attempt Tock by w on Impl::M::tock contracts [] as (u: Impl::M) {{ true }}; }}
        }} join all [a, b];
        finish Done as (d: Boolean) {{ true }};
    }}"
    )
}

fn world<'u>(unit: &'u Unit, scheduler: &str) -> World<'u> {
    let concrete = concrete_protocol("Forever", scheduler);
    unit.world(&format!(
        "{concrete}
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

fn binding(unit: &Unit, world: &World<'_>, name: &str) -> ProtocolBindingData {
    ProtocolBindingData {
        protocol: name.to_owned(),
        over: ModelInstance {
            population: unit.concrete_key("ms"),
            key: "m".to_owned(),
        },
        roles: vec![RoleBinding {
            role: "w".to_owned(),
            model: "example/hidden-fairness-impl".to_owned(),
        }],
        memory: ResolvedMemory::resolve(
            world.package().checked().protocol(name).expect("protocol"),
            &[],
        )
        .expect("SC"),
        capacities: Vec::new(),
    }
}

fn run(unit: &Unit, world: &World<'_>) -> ModelCheckOutcome<ConcreteTransition> {
    let result = checked_run(unit, world, "Forever", None);
    checked_liveness(result)
}

fn checked_run(
    unit: &Unit,
    world: &World<'_>,
    name: &str,
    abstract_protocol_binding: Option<ProtocolBindingData>,
) -> fsl_replay::RefinementOutcome {
    check_refinement(
        RefinementCheckRequest {
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            concrete_protocol_binding: Some(binding(unit, world, name)),
            abstract_protocol_binding,
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            retained: None,
            limits: ModelCheckLimits::default(),
        },
        &Cancel::new(),
    )
    .expect("both subjects admit")
}

fn checked_liveness(
    result: fsl_replay::RefinementOutcome,
) -> ModelCheckOutcome<ConcreteTransition> {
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

#[trace("FR-143-AC-5", "FR-145-AC-11")]
#[test]
fn protocol_unfair_trace_is_refused_by_replay() {
    let unit = unit();
    let mut trace = starving(&unit);
    let fair = world(&unit, "");
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let exec = root.exec();
    let request = RefinementReplayRequest {
        cancel: &cancel,
        exec: &exec,
        subject: SimulationCertificateRequest {
            concrete: checked_subject(&fair.concrete_request(), Vec::new()).expect("subject"),
            refinement: fair.refinement().name().to_owned(),
            abstract_initial: vec![fair.abstract_initial()].into(),
            concrete_protocol_binding: Some(binding(&unit, &fair, "Forever")),
            abstract_protocol_binding: None,
        },
        retained: None,
        limits: ModelCheckLimits::default(),
    };
    // The adversarial envelope carries no scheduler assumptions. Separate
    // that mismatch from the unfair loop under the target's actual set.
    let mismatch = replay_refinement_trace(&request, &trace);
    let Err(ReplayRefusal::ModelTrace(reason)) = mismatch else {
        panic!("expected the scheduler assumptions to differ: {mismatch:?}");
    };
    let ModelTraceRefusal::ProtocolFairnessSet {
        payload,
        recompiled,
    } = *reason
    else {
        panic!("expected a fairness set mismatch: {reason:?}");
    };
    assert!(payload.is_empty());
    assert!(recompiled
        .iter()
        .any(|member| member.origin() == FairnessOrigin::Scheduler));
    trace.fairness = recompiled
        .into_iter()
        .map(fsl_replay::ConcreteFairness::Protocol)
        .collect();
    let replay = replay_refinement_trace(&request, &trace);
    let Err(ReplayRefusal::ModelTrace(failure)) = replay else {
        panic!("unfair trace: {replay:?}")
    };
    assert!(
        matches!(failure.as_ref(),ModelTraceRefusal::UnfairProtocolLasso {constraint} if constraint.origin()==FairnessOrigin::Scheduler),
        "{failure:?}"
    );
}

fn two_protocol_world<'u>(unit: &'u Unit, scheduler: &str, tick: &str, ensure: &str) -> World<'u> {
    let concrete = concrete_protocol("Running", scheduler);
    let refinement = super::forever_refinement(ensure).replace(
        "step Impl::M::tick -> Spec::M::flip(self);",
        &format!(
            "step fork Impl::Running::Both -> stutter;
                  step join Impl::Running::Both -> stutter;
                  step memory drain -> stutter;
                  step Impl::Running::Done -> stutter;
                  step Impl::M::tick -> {tick};"
        ),
    );
    unit.world_with_internals(
        &format!("{concrete}\n{refinement}"),
        super::forever_internals(),
    )
}

fn two_protocol_run(unit: &Unit, world: &World<'_>) -> fsl_replay::RefinementOutcome {
    checked_run(
        unit,
        world,
        "Running",
        Some(super::forever_binding(unit, world)),
    )
}

fn two_protocol_request<'p, 'r>(
    unit: &Unit,
    world: &'p World<'_>,
    cancel: &'r Cancel,
    exec: &'r Exec<'r>,
) -> RefinementReplayRequest<'p, 'r> {
    let mut request = super::native_replay_request(
        world.concrete_request(),
        world.refinement().name(),
        vec![world.abstract_initial()],
        super::forever_binding(unit, world),
        cancel,
        exec,
    );
    request.subject.concrete_protocol_binding = Some(binding(unit, world, "Running"));
    request
}

#[trace("FR-145-AC-12")]
#[test]
fn two_protocol_bindings_replay_in_owner_order() {
    let unit = unit();
    let world = two_protocol_world(
        &unit,
        "scheduling adversarial;",
        "Spec::M::flip(self)",
        "ensure fair weak Spec::M::other;",
    );
    let outcome = two_protocol_run(&unit, &world);
    assert!(
        matches!(outcome.safety, SafetyOutcome::HoldsUncertified { .. }),
        "{:?}",
        outcome.safety
    );
    let Some(LivenessHalf::Checked(ModelCheckOutcome::Violated { counterexample, .. })) =
        outcome.liveness
    else {
        panic!(
            "Running may starve Forever's other branch: {:?}",
            outcome.liveness
        )
    };
    assert!(matches!(
        counterexample.refinement,
        Some(fsl_replay::RefinementFailure::HiddenUnfair { .. })
    ));
    let cancel = Cancel::new();
    let root = TestRoot::with_cancel(&cancel);
    let exec = root.exec();
    let mut request = two_protocol_request(&unit, &world, &cancel, &exec);
    let replay =
        replay_refinement_trace(&request, &counterexample).expect("paired protocol replay");
    assert!(
        matches!(&replay, fsl_replay::RefinementTraceSettlement::Reproduced {failure, ..} if Some(failure) == counterexample.refinement.as_ref()),
        "{replay:?}"
    );
    std::mem::swap(
        &mut request.subject.concrete_protocol_binding,
        &mut request.subject.abstract_protocol_binding,
    );
    let refused = replay_refinement_trace(&request, &counterexample);
    assert!(
        matches!(&refused, Err(ReplayRefusal::RefinementSubject(reason)) if matches!(reason.as_ref(), fsl_replay::ProtocolSystemsRefusal::Subject(fsl_replay::SubjectRefusal::ProtocolAbstractSide))),
        "{refused:?}"
    );
}

#[trace("FR-145-AC-11")]
#[test]
fn observable_divergence_precedes_default_scheduler_fairness() {
    let unit = unit();
    let world = two_protocol_world(&unit, "", "stutter", "");
    let outcome = two_protocol_run(&unit, &world);
    assert!(outcome.liveness.is_none());
    let SafetyOutcome::Violated { counterexample, .. } = outcome.safety else {
        panic!(
            "Tick starves Tock while an observable step remains enabled: {:?}",
            outcome.safety
        )
    };
    let failure = counterexample.refinement.as_ref().expect("safety evidence");
    assert!(matches!(
        failure,
        fsl_replay::RefinementFailure::Divergence {
            constraint: None,
            protocol_class: Some(_)
        }
    ));
    let replay = replay_refinement_trace(
        &two_protocol_request(&unit, &world, &Cancel::new(), &TestRoot::new().exec()),
        &counterexample,
    )
    .expect("safety evidence is independent of scheduler fairness");
    assert!(
        matches!(&replay, fsl_replay::RefinementTraceSettlement::Reproduced {failure: actual,..} if actual == failure),
        "{replay:?}"
    );
}
