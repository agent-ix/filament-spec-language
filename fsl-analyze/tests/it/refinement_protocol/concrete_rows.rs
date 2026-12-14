// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete rows with operation fallback or no operation at all.

use super::{compensated_increment, protocol_refinement, run_binding, run_peeks};
use crate::refinement_fixture::{Variant, World, UNLIMITED};
use filament_exact::Cancel;
use fsl_eval::simulation::protocol::{ProtocolTransition, StepKind};
use fsl_replay::{
    check_simulation_certificate, ConcreteTransition, ModelCheckLimits, SafetyOutcome,
    SimulationCertificate, SimulationCertificateRequest, Taken, TemporalCertificateCheck,
};
use ix_trace_rs::trace;

fn certified(world: World) -> SimulationCertificate {
    let outcome = run_peeks(&world);
    let SafetyOutcome::Holds { certificate, .. } = outcome else {
        panic!("expected a complete simulation: {outcome:?}");
    };
    let request = SimulationCertificateRequest {
        concrete: fsl_analyze::analyze::checked_subject(
            &world.concrete_request(UNLIMITED),
            Vec::new(),
        )
        .expect("checked"),
        refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
        abstract_initial: vec![world.abstract_initial()].into(),
        concrete_protocol_binding: Some(run_binding(&world)),
        abstract_protocol_binding: None,
    };
    let result = check_simulation_certificate(
        &request,
        &certificate,
        &ModelCheckLimits::default(),
        &Cancel::new(),
    )
    .expect("the protocol opens independently");
    assert!(
        matches!(result, TemporalCertificateCheck::Accepted),
        "{result:?}"
    );
    *certificate
}

fn edges(
    proof: &SimulationCertificate,
    kind: StepKind,
) -> impl Iterator<Item = (&ProtocolTransition, &Taken)> {
    proof.successors.iter().flatten().filter_map(move |edge| {
        let Some(ConcreteTransition::Protocol(step)) = &edge.transition else {
            return None;
        };
        (step.kind() == kind).then_some((step, &edge.taken))
    })
}

#[test]
#[trace("FR-214-AC-8")]
fn protocol_cattempt_fallback_by_application() {
    let (protocol, _) = compensated_increment()
        .split_once("refinement ")
        .expect("protocol");
    let source = format!(
        "{}{}",
        protocol
            .replace("Comp using", "Run using")
            .replace("Spec::Counter", "Impl::Counter")
            .replace("::inc", "::peek"),
        r#"refinement CompRefines using inf abstract Spec concrete Impl {
        population Spec::counters from Impl::counters;
        object Spec::Counter from Impl::Counter { value = self.value; }
        step Impl::Run::a1 -> stutter;
        step Impl::Counter::peek -> stutter;
        step Impl::Run::Paid -> stutter;
        step Impl::Run::Fail -> stutter;
        step Impl::Run::Done -> stutter;
        step cend Impl::Run::Undo -> stutter;
        step cfail Impl::Run::Undo -> stutter;
        step ctimeout Impl::Run::Undo -> stutter;
        step cexpire Impl::Run::Undo -> stutter;
    }"#
    );
    let proof = certified(World::new(&source));
    for kind in [StepKind::CAttempt, StepKind::CFail, StepKind::CTimeout] {
        let (_, taken) = edges(&proof, kind)
            .next()
            .unwrap_or_else(|| panic!("missing {kind:?}"));
        assert!(matches!(taken, Taken::Stutter));
    }
}

#[test]
#[trace("FR-214-AC-8")]
fn protocol_two_channels_lose_rows_resolve_separately() {
    let source = protocol_refinement()
        .replace("protocol Run", "record Notice { flag: Boolean; }\nprotocol Run")
        .replace("run sequence Main { }", "channel A from w to w carries Notice ordering unordered delivery at-most-once capacity 1 overflow reject;
        channel B from w to w carries Notice ordering unordered delivery at-most-once capacity 1 overflow reject;
        run sequence Main {
            send First via A as (sentA: Notice) { sentA.flag };
            send Second via B as (sentB: Notice) { sentB.flag };
        }")
        .replace("value = self.value;", "")
        .replace("step Impl::Counter::peek -> stutter;", "step Impl::Run::First -> stutter;
            step Impl::Run::Second -> stutter;
            step lose Impl::Run::A -> stutter;
            step lose Impl::Run::B -> any;");
    let proof = certified(World::new(&source));
    for (channel, advances) in [("Run::A", false), ("Run::B", true)] {
        let (_, taken) = edges(&proof, StepKind::Lose)
            .find(|(step, _)| {
                step.channel_queue()
                    .is_some_and(|(name, _)| name == channel)
            })
            .expect("each channel may lose its message");
        let Taken::CandidateSteps(steps) = taken else {
            panic!("hidden counter: {taken:?}");
        };
        assert_eq!(steps.iter().any(|step| step.transition.is_some()), advances);
    }
}

#[test]
#[trace("FR-214-AC-8")]
fn protocol_memory_class_row_resolves_without_node() {
    let source = protocol_refinement()
        .replace("run sequence Main { }", "run sequence Main {
            parallel Pair memory tso {
                branch left attempt Start by w on Impl::Counter::tick ordering relaxed contracts [TickReady, TickOne] as (started: Boolean) { true };
                branch right attempt Peek by w on Impl::Counter::tick ordering relaxed contracts [TickReady, TickOne] as (seen: Boolean) { true };
            } join all [left, right];
        }")
        .replace("step Impl::Counter::peek -> stutter;", "step Impl::Counter::peek -> stutter;
            step Impl::Counter::tick -> stutter;
            step fork Impl::Run::Pair -> stutter;
            step join Impl::Run::Pair -> stutter;
            step memory flush -> stutter;
            step memory drain -> stutter;");
    let proof = certified(World::with(
        Variant {
            tick: true,
            lost_update: true,
            ..Variant::CAS
        },
        &source.replace("value = self.value;", "id = self.id; value = self.w;"),
    ));
    let (step, taken) = edges(&proof, StepKind::Memory)
        .next()
        .expect("buffered write");
    assert_eq!(step.node(), None);
    assert!(matches!(taken, Taken::Stutter));
}
