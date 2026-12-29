// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-149 and FR-144-AC-7 (TC-556): EN-1 hands over the simulation relation
//! of a holding refinement safety half, the core's checker accepts a true one
//! and rejects each tampered or false one, and settlement labels the proof
//! `Certified` only after the checker accepts.

mod completion_boundaries;

use crate::route::TestRoot;
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
#[cfg(feature = "handoff-allocation")]
use fsl_analyze::model_check::{check_refinement_with_probe_counters, ModelCheckProbe};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{operation_identity_text, ModelSimState, ModelSystem};
use fsl_eval::simulation::{StateKeyMap, TransitionSystem};
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::refinement::{check_step, map_state, open_systems};
use fsl_replay::{
    check_simulation_certificate, settle_refinement_safety, CertificateLocus, CertificateRule,
    Certification, CertifiedEdge, CertifiedPosition, ConcreteStep, FailedStep, HistoryValues,
    IncompleteCause, InconclusiveCause, ModelCheckLimit, ModelCheckLimits, ProofBasis,
    RefinementFailure, RefinementPosition, SafetyOutcome, SettlementBasis, SimulationCertificate,
    SimulationCertificateRequest, SimulationRefusal, StaleIdentity, StepRejection, StepVerdict,
    Taken, TemporalCertificateCheck, TerminalValue,
};
use fsl_replay::{UndefinedEvaluation, UndefinedLocus, UndefinedSite};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::FixtureContext};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::trace;

use crate::certificate_rejection_support::state_locus;
use crate::provider_schema_support::{assert_valid, provider_definition};
use crate::refinement_fixture::{
    cas_refines_counter, cas_state, key, lost_update_refinement, mutated, Variant, World, CAS, SPEC,
};

fn request(world: &World) -> SimulationCertificateRequest<'_> {
    SimulationCertificateRequest {
        concrete: fsl_analyze::analyze::checked_subject(&world.concrete_request(), Vec::new())
            .expect("the concrete input names its package"),
        refinement: fsl_replay::RefinementRead::name(&world.refinement()).to_owned(),
        abstract_initial: vec![world.abstract_initial()].into(),
        concrete_protocol_binding: None,
        abstract_protocol_binding: None,
    }
}

/// A send changes the queue without touching the counter. Both choices of
/// the Boolean field are enabled, giving distinct edges at one position.
pub(crate) fn protocol_world(value: i64) -> World {
    let source = r#"profile p = "filament.protocol.finite-global/v1";
record Notice { flag: Boolean; }
protocol Transfer using p over (c: Impl::Counter) on origin {
role sender on Impl::Counter;
role reader on Impl::Counter;
channel Mail from sender to reader carries Notice
    ordering unordered delivery exactly-once-premise capacity 2 overflow reject;
run sequence Main {
send Sent via Mail as (sent: Notice) { true };
receive Read via Mail of Sent as (seen: Notice) { true };
}
finish Done as (done: Boolean) { true };
}
refinement TransferRefinesCounter using inf abstract Spec concrete Impl {
population Spec::counters from Impl::counters;
object Spec::Counter from Impl::Counter { value = self.value; }
step Impl::Transfer::Sent -> stutter;
step Impl::Transfer::Read -> stutter;
step Impl::Transfer::Done -> stutter;
}"#;
    World::with(
        Variant {
            concrete_value: value,
            ..Variant::CAS
        },
        source,
    )
}

pub(crate) fn concrete_binding() -> fsl_replay::ProtocolBindingData {
    fsl_replay::ProtocolBindingData {
        protocol: "Transfer".to_owned(),
        over: fsl_eval::model_subject::ModelInstance {
            population: key(CAS, "counters"),
            key: "c".to_owned(),
        },
        roles: ["sender", "reader"]
            .into_iter()
            .map(|role| fsl_eval::model_subject::RoleBinding {
                role: role.to_owned(),
                model: CAS.to_owned(),
            })
            .collect(),
        capacities: Vec::new(),
        memory: Default::default(),
    }
}

pub(crate) fn protocol_request(world: &World) -> SimulationCertificateRequest<'_> {
    SimulationCertificateRequest {
        concrete_protocol_binding: Some(concrete_binding()),
        ..request(world)
    }
}

pub(crate) fn protocol_outcome(world: &World) -> SafetyOutcome {
    let root = TestRoot::new();
    let mut exec = root.exec();
    check_refinement(
        RefinementCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            concrete_protocol_binding: Some(concrete_binding()),
            abstract_protocol_binding: None,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut exec,
    )
    .expect("concrete protocol opens")
    .safety
}

/// `CasRefinesCounter` without its `ensure` row: the item FR-149-AC-1 names.
fn safety_only() -> World {
    World::new(&mutated(
        &cas_refines_counter(),
        "ensure fair weak each Spec::Counter::inc;",
        "",
    ))
}

/// The outcome of the safety run of `world`.
fn run(world: &World) -> SafetyOutcome {
    let root = TestRoot::new();
    let mut exec = root.exec();
    check_refinement(
        RefinementCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut exec,
    )
    .expect("the refinement is checked")
    .safety
}

/// The certificate of a holding run, and the product states it stored.
fn certificate(world: &World) -> (SimulationCertificate, u64) {
    let SafetyOutcome::Holds { certificate, stats } = run(world) else {
        panic!("the safety half holds");
    };
    (*certificate, stats.product_states)
}

fn check(world: &World, certificate: &SimulationCertificate) -> TemporalCertificateCheck {
    check_with(world, certificate, &ModelCheckLimits::default())
}

fn check_with(
    world: &World,
    certificate: &SimulationCertificate,
    limits: &ModelCheckLimits,
) -> TemporalCertificateCheck {
    let root = TestRoot::new();
    let mut exec = root.exec();
    check_simulation_certificate(&request(world), certificate, limits, &mut exec)
        .expect("the certificate is checked")
}

fn rejected(check: TemporalCertificateCheck) -> (CertificateRule, CertificateLocus) {
    let TemporalCertificateCheck::Rejected(rejection) = check else {
        panic!("the certificate is rejected: {check:?}");
    };
    (rejection.rule, rejection.at)
}

fn assert_rejected_at(
    check: TemporalCertificateCheck,
    expected_rule: CertificateRule,
    expected_position: u64,
    expected_edge: Option<u64>,
) {
    let (rule, locus) = rejected(check);
    assert_eq!(rule, expected_rule);
    assert!(matches!(
        locus,
        CertificateLocus::SimulationStep {
            position,
            edge,
            verdict: None,
        } if position == expected_position && edge == expected_edge
    ));
}

fn protocol_certificate(world: &World) -> SimulationCertificate {
    let safety = protocol_outcome(world);
    let SafetyOutcome::Holds { certificate, .. } = safety else {
        panic!("the concrete protocol refines the model: {safety:?}");
    };
    *certificate
}

fn check_protocol(world: &World, proof: &SimulationCertificate) -> TemporalCertificateCheck {
    let root = TestRoot::new();
    let mut exec = root.exec();
    check_simulation_certificate(
        &protocol_request(world),
        proof,
        &ModelCheckLimits::default(),
        &mut exec,
    )
    .expect("the checker opens the protocol independently")
}

#[test]
#[trace("FR-149-AC-13", "FR-149-AC-14")]
fn protocol_certificate_baseline_is_accepted() {
    let world = protocol_world(0);
    let proof = protocol_certificate(&world);
    assert_accepted(check_protocol(&world, &proof));
    let edges = &proof.successors[0];
    assert_eq!(edges.len(), 2);
    let records = edges
        .iter()
        .map(|edge| {
            let Some(fsl_replay::ConcreteTransition::Protocol(step)) = &edge.transition else {
                panic!("a protocol send must be retained")
            };
            assert_eq!(step.kind(), fsl_eval::simulation::protocol::StepKind::Send);
            step.send_record().expect("the send has an outcome")
        })
        .collect::<Vec<_>>();
    assert_ne!(records[0], records[1]);
    let mut duplicate = protocol_request(&world);
    let roles = &mut duplicate
        .concrete_protocol_binding
        .as_mut()
        .expect("selected")
        .roles;
    roles.push(roles[0].clone());
    let root = TestRoot::new();
    let mut exec = root.exec();
    assert!(matches!(
        check_simulation_certificate(&duplicate, &proof, &ModelCheckLimits::default(), &mut exec),
        Err(SimulationRefusal::Subject(_))
    ));
    let mut wrong = protocol_request(&world);
    wrong
        .concrete_protocol_binding
        .as_mut()
        .expect("concrete protocol")
        .protocol = "Another".into();
    assert!(matches!(
        check_simulation_certificate(&wrong, &proof, &ModelCheckLimits::default(), &mut exec),
        Err(SimulationRefusal::Subject(_))
    ));
}

#[cfg(feature = "handoff-allocation")]
#[test]
#[trace("FR-149-AC-13", "FR-149-AC-14")]
fn protocol_certificate_probe_handoff_matches_and_is_accepted() {
    let world = protocol_world(0);
    let expected = protocol_certificate(&world);
    assert_accepted(check_protocol(&world, &expected));

    let root = TestRoot::new();
    let mut exec = root.exec();
    let probe = ModelCheckProbe::default();
    let outcome = check_refinement_with_probe_counters(
        RefinementCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            concrete_protocol_binding: Some(concrete_binding()),
            abstract_protocol_binding: None,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &probe,
        &mut exec,
    )
    .expect("concrete protocol opens");
    let SafetyOutcome::Holds { certificate, .. } = outcome.safety else {
        panic!(
            "the concrete protocol refines the model: {:?}",
            outcome.safety
        );
    };
    assert_eq!(*certificate, expected);
    assert_accepted(check_protocol(&world, &certificate));

    let snapshot = probe.snapshot();
    eprintln!("refinement_certificate_handoff={snapshot:?}");
    assert!(snapshot.refinement_certificate_transfer_peak_net_live_bytes > 0);
    assert!(snapshot.refinement_certificate_transfer_node_capacity_slots > 0);
    assert!(snapshot.refinement_certificate_transfer_output_vec_capacity_slots > 0);
}

#[test]
#[trace("FR-217-AC-12")]
fn protocol_certificate_prefix_retains_finish_summary_on_the_concrete_wire() {
    let proof = protocol_certificate(&protocol_world(0));
    let mut position = usize::try_from(proof.initial[0]).unwrap();
    let mut prefix = Vec::new();
    for _ in 0..3 {
        let edge = &proof.successors[position][0];
        position = usize::try_from(edge.post).unwrap();
        prefix.push(fsl_replay::ModelStep {
            transition: edge.transition.clone().expect("send, receive, finish"),
            post_state: proof.positions[position].concrete.clone(),
            delay: None,
        });
    }
    let trace = fsl_replay::TemporalCounterexample {
        initial_state: 0,
        prefix,
        over_binding: None,
        fairness: Vec::new(),
        kind: fsl_replay::CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let wire = fsl_replay::temporal_wire(&trace, None, None).expect("a concrete trace");
    let steps = &wire["prefix"];
    assert!(steps[0]["send_record"].is_object());
    assert_eq!(steps[2]["transition"]["step"], "finish");
    assert_eq!(steps[2]["recovery_summary"], "untriggered");
    assert!(steps[2]["transition"].get("recovery_summary").is_none());
}

#[test]
#[trace("FR-149-AC-13", "FR-141-AC-18")]
fn protocol_certificate_changed_queue_at_initial_and_non_initial_post() {
    let world = protocol_world(0);
    let mut proof = protocol_certificate(&world);
    let edges = &proof.successors[0];
    let first = usize::try_from(edges[0].post).unwrap();
    let second = usize::try_from(edges[1].post).unwrap();
    assert_ne!(
        proof.positions[first].concrete,
        proof.positions[second].concrete
    );
    assert_eq!(
        proof.positions[first].abstract_states,
        proof.positions[second].abstract_states
    );
    let original = proof.positions[first].concrete.clone();
    proof.positions[first].concrete = proof.positions[second].concrete.clone();
    assert_rejected_at(
        check_protocol(&world, &proof),
        CertificateRule::PostDiffers,
        0,
        Some(0),
    );
    proof.positions[first].concrete = original;
    proof.positions[0].concrete = proof.positions[second].concrete.clone();
    assert_rejected_at(
        check_protocol(&world, &proof),
        CertificateRule::InitialMismatch,
        0,
        None,
    );
}

#[test]
#[trace("FR-149-AC-14")]
fn protocol_certificate_reordered_repeated_and_missing_edges_are_rejected() {
    let world = protocol_world(0);
    let mut proof = protocol_certificate(&world);
    proof.successors[0].swap(0, 1);
    assert_rejected_at(
        check_protocol(&world, &proof),
        CertificateRule::SuccessorsDiffer,
        0,
        None,
    );
    proof.successors[0].swap(0, 1);
    let duplicate = proof.successors[0][0].clone();
    proof.successors[0].push(duplicate);
    assert_rejected_at(
        check_protocol(&world, &proof),
        CertificateRule::SuccessorsDiffer,
        0,
        None,
    );
    proof.successors[0].pop();
    proof.successors[0][0].taken = Taken::Abstract(Vec::new());
    assert_rejected_at(
        check_protocol(&world, &proof),
        CertificateRule::PostDiffers,
        0,
        Some(0),
    );
    proof.successors[0][0].taken = Taken::Stutter;
    let terminal = proof
        .successors
        .iter()
        .position(|edges| edges.len() == 1 && edges[0].transition.is_none())
        .unwrap();
    proof.successors[terminal].clear();
    assert_rejected_at(
        check_protocol(&world, &proof),
        CertificateRule::SuccessorsDiffer,
        u64::try_from(terminal).unwrap(),
        None,
    );
}

/// Both commits change history. The mapped value is one commit behind,
/// so only the second commit takes the operation row's increment.
fn commit_protocol(override_target: &str) -> World {
    let source = r#"profile p = "filament.protocol.finite-global/v1";
protocol Transfer using p over (c: Impl::Counter) on origin {
role sender on Impl::Counter;
role reader on Impl::Counter;
run sequence Main {
attempt First by sender on Impl::Counter::beginA contracts [BeginAPre, BeginAPost] as (r1: Impl::Counter) { true };
attempt Override by sender on Impl::Counter::commitA contracts [CommitAPre, CommitAPost] as (r2: Impl::Counter) { true };
attempt Second by reader on Impl::Counter::beginA contracts [BeginAPre, BeginAPost] as (r3: Impl::Counter) { true };
attempt Fallback by reader on Impl::Counter::commitA contracts [CommitAPre, CommitAPost] as (r4: Impl::Counter) { true };
}
finish Done as (done: Boolean) { true };
}
refinement TransferRefinesCounter using inf abstract Spec concrete Impl {
population Spec::counters from Impl::counters;
object Spec::Counter from Impl::Counter { value = self.last; }
history Impl::Counter.last : Int[0, 2] = 0 { on Impl::Counter::commitA : pre(self.value); }
history Impl::Counter.currentValue : Int[0, 2] = 0 { on Impl::Counter::commitA : self.value; }
step Impl::Transfer::Override -> TARGET;
step Impl::Counter::beginA -> stutter;
step Impl::Counter::commitA -> Spec::Counter::inc(self);
step Impl::Transfer::Done -> stutter;
}"#;
    World::new(&source.replace("TARGET", override_target))
}

#[test]
#[trace("FR-149-AC-14", "FR-214-AC-8")]
fn protocol_certificate_taken_changed_to_fallback_where_override_applies() {
    let world = commit_protocol("stutter");
    let mut proof = protocol_certificate(&world);
    assert_accepted(check_protocol(&world, &proof));
    let fallback = proof.successors[3][0].taken.clone();
    assert!(matches!(&fallback, Taken::Abstract(steps) if steps.len() == 1));
    assert_eq!(proof.successors[1][0].taken, Taken::Stutter);
    proof.successors[1][0].taken = fallback;
    assert_rejected_at(
        check_protocol(&world, &proof),
        CertificateRule::PostDiffers,
        1,
        Some(0),
    );
}

#[test]
#[trace("FR-214-AC-8")]
fn protocol_history_updates_on_both_override_and_fallback() {
    for target in ["stutter", "any"] {
        let world = commit_protocol(target);
        let proof = protocol_certificate(&world);
        assert_accepted(check_protocol(&world, &proof));
        for index in [1, 3] {
            let post = usize::try_from(proof.successors[index][0].post).unwrap();
            assert_ne!(
                proof.positions[index].history,
                proof.positions[post].history
            );
        }
    }
}

/// A genuine send returns to the same model value with a new queue.
#[test]
#[trace("FR-141-AC-18")]
fn protocol_lasso_with_drifting_queue_does_not_close() {
    use fsl_replay::{
        replay_refinement_trace, CounterexampleKind, Lasso, ModelStep, ModelTraceRefusal,
        RefinementReplayRequest, ReplayRefusal, TemporalCounterexample,
    };

    let world = protocol_world(0);
    let proof = protocol_certificate(&world);
    let send = &proof.successors[0][0];
    let post = &proof.positions[usize::try_from(send.post).unwrap()];
    let payload = TemporalCounterexample {
        initial_state: 0,
        prefix: vec![ModelStep {
            transition: send.transition.clone().expect("a send"),
            post_state: post.concrete.clone(),
            delay: None,
        }],
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: Some(Lasso {
            entry: 0,
            terminal_stutter: false,
            terminal_stutter_delay: None,
        }),
        refinement: Some(RefinementFailure::Divergence {
            constraint: None,
            protocol_class: Some("Transfer::Sent".into()),
        }),
        blocked: Vec::new(),
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let root = TestRoot::new();
    let mut exec = root.exec();
    let request = RefinementReplayRequest {
        subject: protocol_request(&world),
        limits: ModelCheckLimits::default(),
        retained: None,
    };
    let Err(ReplayRefusal::ModelTrace(refusal)) =
        replay_refinement_trace(&request, &payload, &mut exec)
    else {
        panic!("a pending message prevents a loop")
    };
    assert_eq!(*refusal, ModelTraceRefusal::LoopDrifts { entry: 0 });
}

fn assert_accepted(check: TemporalCertificateCheck) {
    assert!(matches!(check, TemporalCertificateCheck::Accepted));
}

fn output_admission() -> fsl_foundation::budget::OutputAdmission {
    let limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    crate::analyze_cli_support::output_admission_for_limits(&limits)
}

/// The state key of the concrete state `state` in `system`.
fn state_key(system: &ModelSystem<'_>, state: &ModelState) -> fsl_eval::simulation::StateKey {
    let (bytes, _) = system
        .state_key_of(state, &crate::route::TestRoot::new().exec())
        .expect("a key");
    fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)
}

/// The index of the certificate position of the concrete state
/// `(value, tmpA, busyA, tmpB, busyB)`.
fn position_of(world: &World, certificate: &SimulationCertificate, at: [i64; 5]) -> u64 {
    let concrete = world.concrete_system(&mut crate::route::TestRoot::new().exec());
    let wanted = state_key(
        &concrete,
        &cas_state(at[0], at[1], at[2] == 1, at[3], at[4] == 1),
    );
    let found = certificate
        .positions
        .iter()
        .position(|position| position.concrete == wanted)
        .expect("the state is a position");
    u64::try_from(found).expect("an index")
}

/// The index of the edge of `operation` out of position `from`.
fn edge_of(certificate: &SimulationCertificate, from: u64, operation: &str) -> usize {
    let text = operation_identity_text(&key(CAS, &format!("Counter/{operation}"))).expect("a text");
    certificate.successors[usize::try_from(from).expect("an index")]
        .iter()
        .position(|edge| {
            edge.transition
                .as_ref()
                .and_then(fsl_replay::ConcreteTransition::application)
                .is_some_and(|transition| transition.operation() == text)
        })
        .expect("the position has the edge")
}

fn edge_mut(certificate: &mut SimulationCertificate, from: u64, edge: usize) -> &mut CertifiedEdge {
    &mut certificate.successors[usize::try_from(from).expect("an index")][edge]
}

fn step(position: u64, edge: Option<u64>) -> CertificateLocus {
    CertificateLocus::SimulationStep {
        position,
        edge,
        verdict: None,
    }
}

/// FR-149-AC-1 (TC-556 step 1): the certificate holds one position per
/// stored product state, and the checker returns `Accepted`.
#[trace("TC-556", "FR-149-AC-1")]
#[test]
fn the_engines_certificate_is_accepted() {
    let world = safety_only();
    let (certificate, stored) = certificate(&world);
    assert_eq!(
        u64::try_from(certificate.positions.len()).expect("a count"),
        stored
    );
    assert_eq!(certificate.successors.len(), certificate.positions.len());
    assert_accepted(check(&world, &certificate));
}

/// FR-149-AC-2 (TC-556 step 2): the `Taken` of the `commitA` edge from
/// `(0, 0, t, 0, f)` changed to `Stutter` is rejected `PostDiffers` at that
/// position and edge.
#[trace("TC-556", "FR-149-AC-2")]
#[test]
fn a_changed_taken_is_rejected() {
    let world = safety_only();
    let (mut certificate, _) = certificate(&world);
    let from = position_of(&world, &certificate, [0, 0, 1, 0, 0]);
    let edge = edge_of(&certificate, from, "commitA");
    edge_mut(&mut certificate, from, edge).taken = Taken::Stutter;
    assert_rejected_at(
        check(&world, &certificate),
        CertificateRule::PostDiffers,
        from,
        Some(u64::try_from(edge).expect("an index")),
    );
}

/// FR-149-AC-2 (TC-556 step 2): that edge's post index pointing at the
/// initial position is rejected `PostDiffers`.
#[trace("TC-556", "FR-149-AC-2")]
#[test]
fn a_post_index_at_the_initial_position_is_rejected() {
    let world = safety_only();
    let (mut certificate, _) = certificate(&world);
    let from = position_of(&world, &certificate, [0, 0, 1, 0, 0]);
    let edge = edge_of(&certificate, from, "commitA");
    let initial = certificate.initial[0];
    edge_mut(&mut certificate, from, edge).post = initial;
    assert_rejected_at(
        check(&world, &certificate),
        CertificateRule::PostDiffers,
        from,
        Some(u64::try_from(edge).expect("an index")),
    );
}

/// FR-149-AC-2 (TC-556 step 2): one listed edge removed is rejected
/// `SuccessorsDiffer` at that position.
#[trace("TC-556", "FR-149-AC-2")]
#[test]
fn a_removed_edge_is_rejected() {
    let world = safety_only();
    let (mut certificate, _) = certificate(&world);
    let from = position_of(&world, &certificate, [0, 0, 1, 0, 0]);
    let edge = edge_of(&certificate, from, "commitA");
    certificate.successors[usize::try_from(from).expect("an index")].remove(edge);
    assert_rejected_at(
        check(&world, &certificate),
        CertificateRule::SuccessorsDiffer,
        from,
        None,
    );
}

/// FR-282-AC-7 (TC-764 step 6): the certificate of a holding safety half is
/// accepted, and rejected with any one position's relation pair removed: for
/// an initial position `InitialMismatch` at that position, and otherwise
/// `PostDiffers` at the first edge in check order whose post position lost
/// the pair.
#[trace("TC-556", "TC-764", "FR-282-AC-7")]
#[test]
fn a_removed_relation_pair_is_rejected_where_its_position_is_first_compared() {
    let world = safety_only();
    let (certificate, _) = certificate(&world);
    assert_accepted(check(&world, &certificate));

    let (mut initial, mut stepped) = (0, 0);
    for (lost, at) in (0_u64..).zip(0..certificate.positions.len()) {
        let mut removed = certificate.clone();
        assert_eq!(removed.positions[at].abstract_states.len(), 1);
        removed.positions[at].abstract_states.remove(0);
        let expected = if certificate.initial.contains(&lost) {
            initial += 1;
            (CertificateRule::InitialMismatch, step(lost, None))
        } else {
            stepped += 1;
            let (from, edge) = (0_u64..)
                .zip(&certificate.successors)
                .find_map(|(from, edges)| {
                    (0_u64..)
                        .zip(edges)
                        .find(|(_, edge)| edge.post == lost)
                        .map(|(number, _)| (from, number))
                })
                .expect("a step reaches a position that is not initial");
            (CertificateRule::PostDiffers, step(from, Some(edge)))
        };
        let (expected_rule, expected_locus) = expected;
        let CertificateLocus::SimulationStep { position, edge, .. } = expected_locus else {
            panic!("the expected locus is a simulation step");
        };
        assert_rejected_at(check(&world, &removed), expected_rule, position, edge);
    }
    assert!(initial > 0 && stepped > 0);
}

/// FR-149-AC-2 (TC-556 step 2): an edge's transition changed, an edge
/// appended, and the edges of a position reordered are each rejected
/// `SuccessorsDiffer`.
#[trace("TC-556", "FR-149-AC-2")]
#[test]
fn a_changed_added_or_reordered_edge_is_rejected() {
    let world = safety_only();
    let (certificate, _) = certificate(&world);
    let from = position_of(&world, &certificate, [0, 0, 1, 0, 0]);
    let at = usize::try_from(from).expect("an index");
    assert!(certificate.successors[at].len() > 1);

    let mut changed = certificate.clone();
    changed.successors[at][0].transition = None;
    let mut added = certificate.clone();
    let extra = added.successors[at][0].clone();
    added.successors[at].push(extra);
    let mut reordered = certificate.clone();
    reordered.successors[at].swap(0, 1);
    for tampered in [changed, added, reordered] {
        assert_rejected_at(
            check(&world, &tampered),
            CertificateRule::SuccessorsDiffer,
            from,
            None,
        );
    }
}

/// FR-149-AC-2 (TC-556 step 2): every field of a certificate, corrupted, is
/// rejected: the initial list, a position's concrete state key and abstract
/// state keys, a post index, and a `Taken`.
#[trace("TC-556", "FR-149-AC-2")]
#[test]
fn each_corrupted_field_is_rejected() {
    let world = safety_only();
    let (certificate, _) = certificate(&world);
    let other = certificate.positions[1].clone();

    let mut initial = certificate.clone();
    initial.initial[0] = 1;
    assert_rejected_at(check(&world, &initial), CertificateRule::Malformed, 0, None);
    let mut beyond = certificate.clone();
    beyond.initial[0] = u64::MAX;
    assert_rejected_at(check(&world, &beyond), CertificateRule::Malformed, 0, None);

    // The initial position's concrete state key, its abstract state keys.
    let mut concrete = certificate.clone();
    concrete.positions[0].concrete = other.concrete;
    assert_eq!(
        rejected(check(&world, &concrete)).0,
        CertificateRule::InitialMismatch
    );
    let mut mapped = certificate.clone();
    mapped.positions[0].abstract_states.clear();
    assert_eq!(
        rejected(check(&world, &mapped)).0,
        CertificateRule::InitialMismatch
    );

    // A later position's state keys are met as the post of an edge.
    let mut later = certificate.clone();
    later.positions[1].concrete = certificate.positions[0].concrete.clone();
    assert_eq!(
        rejected(check(&world, &later)).0,
        CertificateRule::PostDiffers
    );
    let mut abstract_later = certificate.clone();
    abstract_later.positions[1].abstract_states = vec![];
    assert_eq!(
        rejected(check(&world, &abstract_later)).0,
        CertificateRule::PostDiffers
    );

    // A post index out of range, and one at another position, on the last
    // position's first edge so that no position loses its only way in.
    let last = certificate.positions.len() - 1;
    let mut out_of_range = certificate.clone();
    out_of_range.successors[last][0].post = u64::MAX;
    assert_rejected_at(
        check(&world, &out_of_range),
        CertificateRule::PostDiffers,
        u64::try_from(last).expect("an index"),
        Some(0),
    );
    let mut elsewhere = certificate.clone();
    let post = elsewhere.successors[last][0].post;
    elsewhere.successors[last][0].post = u64::from(post == 0);
    assert_rejected_at(
        check(&world, &elsewhere),
        CertificateRule::PostDiffers,
        u64::try_from(last).expect("an index"),
        Some(0),
    );

    // Every edge's `Taken`, changed in turn, is rejected at that edge.
    for (at, edges) in certificate.successors.iter().enumerate() {
        for (number, edge) in edges.iter().enumerate() {
            let mut tampered = certificate.clone();
            tampered.successors[at][number].taken = match edge.taken {
                Taken::Stutter => Taken::Abstract(Vec::new()),
                Taken::Abstract(_) => Taken::Stutter,
                Taken::CandidateSteps(_) => Taken::Stutter,
                Taken::Protocol(_) => Taken::Stutter,
                Taken::ProtocolTraces(_) | Taken::ProtocolPathRefs(_) | Taken::Failing => {
                    Taken::Stutter
                }
            };
            let (rule, _) = rejected(check(&world, &tampered));
            assert_eq!(rule, CertificateRule::PostDiffers);
        }
    }
}

/// FR-149 (TC-556): a certificate whose lists do not match, or that lists a
/// position nothing reaches, is rejected `Malformed`.
#[trace("TC-556")]
#[test]
fn a_malformed_certificate_is_rejected() {
    let world = safety_only();
    let (certificate, _) = certificate(&world);
    let count = u64::try_from(certificate.positions.len()).expect("a count");

    let mut short = certificate.clone();
    short.successors.pop();
    assert_rejected_at(
        check(&world, &short),
        CertificateRule::Malformed,
        count - 1,
        None,
    );
    let mut doubled = certificate.clone();
    doubled.initial.push(0);
    assert_eq!(
        rejected(check(&world, &doubled)).0,
        CertificateRule::Malformed
    );
    let mut stray = certificate.clone();
    stray.positions.push(CertifiedPosition {
        concrete: certificate.positions[0].concrete.clone(),
        history: Vec::new(),
        abstract_states: Vec::new(),
        candidate_blocks: None,
        candidate_clock_blocks: None,
    });
    stray.successors.push(Vec::new());
    assert_rejected_at(
        check(&world, &stray),
        CertificateRule::Malformed,
        count,
        None,
    );
}

/// The certificate of every concrete state the model reaches, built by
/// listing them in breadth-first order with the mapped state of each and the
/// `Taken` that `check_step` gives, as the lost-update model has no engine
/// certificate because its safety half does not hold.
fn listed(world: &World) -> SimulationCertificate {
    let systems = open_systems(
        &world.refinement(),
        &world.concrete_request(),
        world.package(),
        vec![world.abstract_initial()],
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subjects open");
    let concrete = &systems.concrete;
    let abstract_system = &systems.abstract_system;
    let position = |state: &ModelState| RefinementPosition {
        concrete_protocol: None,
        concrete: state.clone(),
        history: HistoryValues::default(),
        abstract_states: vec![
            map_state(
                &world.refinement(),
                concrete,
                abstract_system,
                state,
                &HistoryValues::default(),
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("the state maps")
            .expect("the state maps")
            .visible,
        ],
        candidate_clock_blocks: vec![0],
        abstract_protocol_states: Vec::new(),
    };
    let certified = |position: &RefinementPosition| CertifiedPosition {
        concrete: state_key(concrete, &position.concrete),
        history: position.history.key(concrete).expect("a key"),
        abstract_states: position
            .abstract_states
            .iter()
            .map(|state| {
                let (bytes, _) = abstract_system
                    .state_key_of(state, &crate::route::TestRoot::new().exec())
                    .expect("a key");
                fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)
            })
            .collect(),
        candidate_blocks: None,
        candidate_clock_blocks: None,
    };
    let mut index = StateKeyMap::<u64>::default();
    let mut states = Vec::new();
    let mut positions = Vec::new();
    let mut add =
        |state: &ModelSimState, states: &mut Vec<_>, positions: &mut Vec<CertifiedPosition>| {
            let at = position(state.state());
            let certified = certified(&at);
            let key = certified.concrete.clone();
            if let Some(&stored) = index.get(&key) {
                return stored;
            }
            states.push((state.clone(), at));
            positions.push(certified);
            let stored = u64::try_from(positions.len() - 1).expect("an index");
            index.insert(key, stored);
            stored
        };
    let initial: Vec<u64> = concrete
        .initial_states(&crate::route::TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")
        .iter()
        .map(|state| add(state, &mut states, &mut positions))
        .collect();
    let mut successors = Vec::new();
    let mut at = 0;
    while at < states.len() {
        let (state, pre) = &states[at];
        let state = state.clone();
        let pre = pre
            .copy_within(fixture_bounds(), fixture_storage())
            .expect("the fixture position fits");
        let mut edges = concrete
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .expect("the state expands")
            .successors
            .into_iter()
            .map(|(transition, post)| {
                let order = concrete.transition_key(&transition).expect("a key");
                let key = concrete
                    .state_key(
                        &post,
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &crate::route::TestRoot::new().exec(),
                    )
                    .expect("a key")
                    .0;
                (
                    order,
                    key,
                    Some(fsl_replay::ConcreteTransition::Model(transition)),
                    post,
                )
            })
            .collect::<Vec<_>>();
        edges.sort_by(|left, right| left.0.cmp(&right.0).then(left.1.cmp(&right.1)));
        if edges.is_empty() {
            edges.push((Vec::new(), Vec::new(), None, state.clone()));
        }
        let mut row = Vec::new();
        for (_, _, transition, post) in edges {
            let taken = match check_step(
                &world.refinement(),
                concrete,
                abstract_system,
                &pre,
                &ConcreteStep {
                    position: 0,
                    transition: transition.as_ref(),
                    post: &post,
                },
                &mut crate::route::TestRoot::new().exec(),
            )
            .verdict
            {
                StepVerdict::Passes { taken, .. } => *taken,
                StepVerdict::Fails(_) | StepVerdict::Undefined(_) => Taken::Stutter,
                stopped => panic!("the fixture step must not stop or fault: {stopped:?}"),
            };
            row.push(CertifiedEdge {
                transition,
                post: add(&post, &mut states, &mut positions),
                taken,
            });
        }
        successors.push(row);
        at += 1;
    }
    SimulationCertificate {
        refinement: world.refinement().name().to_owned(),
        positions,
        initial,
        successors,
    }
}

/// FR-149-AC-3 (TC-556 step 3): the lost-update model's listed states are
/// rejected `StepFails` at the `commitB` edge from `(1, 0, f, 0, t)`, with
/// the verdict `AbstractStepRejected{inc(c), Postcondition}` in the locus.
///
/// FR-1051-AC-16, route R-44 (simulation relation): the lost-update model
/// does not refine the counter, so no simulation relation exists; the
/// certificate here is forged, listing every reachable concrete state with
/// its mapped abstract state, each edge with the `Taken` the step check
/// gives where the step passes and `Stutter` where it fails (so the `commitB`
/// edge below carries `Stutter`), as if the listing were a relation.
///
/// Hand derivation: in `(value 1, tmpA 0, busyA f, tmpB 0, busyB t)` the
/// writer B began when `value` was 0 (`tmpB = 0`) and A has since committed
/// (`value = 1`). `commitB` sets `value = tmpB + 1 = 1`, an unchanged
/// mapped value, while the abstract `inc` must set `value = pre(value) + 1 =
/// 2`, so its postcondition is false: the edge `commitB` out of that state
/// has no abstract step and the check rejects the listing at it with
/// `StepFails`, never accepting a proof of the false refinement. Analysis of
/// the false refinement is a violation, never `Holds`, so no certificate of
/// its own exists.
#[trace("TC-556", "FR-149-AC-3")]
#[trace("FR-1051-AC-16")]
#[test]
fn a_false_relation_is_rejected_with_its_step_verdict() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    assert!(
        matches!(run(&world), SafetyOutcome::Violated { .. }),
        "analysis violates the lost-update refinement and proves nothing"
    );
    let certificate = listed(&world);
    let (rule, at) = rejected(check(&world, &certificate));
    assert_eq!(rule, CertificateRule::StepFails);
    let from = position_of(&world, &certificate, [1, 0, 0, 0, 1]);
    let edge = edge_of(&certificate, from, "commitB");
    let CertificateLocus::SimulationStep {
        position,
        edge: at_edge,
        verdict: Some(verdict),
    } = at
    else {
        panic!("a step locus with a verdict: {at:?}");
    };
    let FailedStep::Fails(RefinementFailure::AbstractStepRejected {
        transition, cause, ..
    }) = *verdict
    else {
        panic!("a rejected abstract step: {verdict:?}");
    };
    assert_eq!((position, at_edge), (from, u64::try_from(edge).ok()));
    assert_eq!(
        transition.operation(),
        operation_identity_text(&key(SPEC, "Counter/inc")).expect("a text")
    );
    assert_eq!(cause, StepRejection::Postcondition);
}

/// FR-149-AC-4 (TC-556 step 4): the certificate checked with
/// `max_transitions` 1 stops at that limit.
#[trace("TC-556", "FR-149-AC-4")]
#[test]
fn a_transition_limit_stops_the_check() {
    let world = safety_only();
    let (certificate, _) = certificate(&world);
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_transitions = 1;
    assert!(matches!(
        check_with(&world, &certificate, &limits),
        TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxTransitions.setting())
                && stop.bound == Some(1)
    ));
    let mut states = ModelCheckLimits::default();
    states.limits.max_states = 1;
    assert!(matches!(
        check_with(&world, &certificate, &states),
        TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                && stop.bound == Some(1)
    ));
}

/// FR-149-AC-12 (TC-556): a certificate naming another refinement than the
/// claim's is refused `stale_dependency`/`content-mismatch`.
#[trace("TC-556", "FR-149-AC-4", "FR-149-AC-12")]
#[test]
fn another_refinement_is_refused_and_a_check_repeats() {
    let world = safety_only();
    let (mut certificate, _) = certificate(&world);
    assert_accepted(check(&world, &certificate));
    assert_accepted(check(&world, &certificate));
    certificate.refinement = "OtherRefinement".to_owned();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let refusal = check_simulation_certificate(
        &request(&world),
        &certificate,
        &ModelCheckLimits::default(),
        &mut exec,
    )
    .expect_err("the certificate names another refinement");
    assert!(matches!(refusal, SimulationRefusal::Undeclared { .. }));
    assert!(refusal
        .to_string()
        .starts_with("stale_dependency/content-mismatch"));
}

/// FR-144-AC-7 (TC-556 step 5): `CasRefinesCounter` without its `ensure` row
/// settles its safety half `proved`, `closed-scope`, `Certified`, after the
/// checker accepts the certificate.
#[trace("TC-556", "FR-144-AC-7")]
#[test]
fn an_accepted_certificate_settles_certified() {
    let world = safety_only();
    let outcome = run(&world);
    let mut output_owner = output_admission();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let record = settle_refinement_safety(
        outcome,
        &fsl_replay::RefinementReplayRequest {
            subject: request(&world),
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut output_owner,
        &mut exec,
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value(),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified
        }
    ));
    assert_eq!(record.basis(), SettlementBasis::ClosedScope);
    assert_eq!(record.method(), "explicit-state");
}

/// FR-144-AC-7 (TC-556 step 5): with the `Taken` for the `commitA` edge from
/// `(0, 0, t, 0, f)` changed to `Stutter`, the half settles `inconclusive`,
/// `CertificateRejected{PostDiffers, ..}`, never `proved`.
#[trace("TC-556", "FR-144-AC-7")]
#[test]
fn a_rejected_certificate_settles_inconclusive() {
    let world = safety_only();
    let SafetyOutcome::Holds {
        mut certificate,
        stats,
    } = run(&world)
    else {
        panic!("the safety half holds");
    };
    let from = position_of(&world, &certificate, [0, 0, 1, 0, 0]);
    let edge = edge_of(&certificate, from, "commitA");
    edge_mut(&mut certificate, from, edge).taken = Taken::Stutter;
    let mut output_owner = output_admission();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let record = settle_refinement_safety(
        SafetyOutcome::Holds { certificate, stats },
        &fsl_replay::RefinementReplayRequest {
            subject: request(&world),
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut output_owner,
        &mut exec,
    )
    .expect("the fixture native construction succeeds");
    let TerminalValue::Inconclusive(InconclusiveCause::CertificateRejected { rule, at }) =
        record.value()
    else {
        panic!("expected certificate rejection: {:?}", record.value());
    };
    assert_eq!(*rule, CertificateRule::PostDiffers);
    assert!(matches!(
        at.as_locus(),
        CertificateLocus::SimulationStep {
            position,
            edge: Some(actual_edge),
            verdict: None,
        } if *position == from && *actual_edge == u64::try_from(edge).expect("an index")
    ));
    assert_eq!(record.basis(), SettlementBasis::Unsettled);
}

/// FR-144 Settlement (TC-556): a certificate for another refinement settles
/// `StaleDependency` with both refinement names, and a check that a limit
/// stops settles V-7 naming the limit.
#[trace("TC-556", "FR-149-AC-4", "FR-127-AC-18")]
#[test]
fn a_stale_or_stopped_check_settles_without_a_proof() {
    let world = safety_only();
    let SafetyOutcome::Holds {
        mut certificate,
        stats,
    } = run(&world)
    else {
        panic!("the safety half holds");
    };
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_transitions = 1;
    let mut output_owner = output_admission();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let stopped = settle_refinement_safety(
        SafetyOutcome::Holds {
            certificate: certificate.clone(),
            stats,
        },
        &fsl_replay::RefinementReplayRequest {
            subject: request(&world),
            limits,
            retained: None,
        },
        &mut output_owner,
        &mut exec,
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        stopped.value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxTransitions.setting())
                && stop.bound == Some(1)
    ));
    certificate.refinement = "OtherRefinement".to_owned();
    let mut output_owner = output_admission();
    let stale = settle_refinement_safety(
        SafetyOutcome::Holds { certificate, stats },
        &fsl_replay::RefinementReplayRequest {
            subject: request(&world),
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut output_owner,
        &mut exec,
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        stale.value(),
        TerminalValue::Inconclusive(InconclusiveCause::StaleDependency {
            requested: StaleIdentity::Refinement(requested),
            recompiled: StaleIdentity::Refinement(recompiled),
        }) if requested == "OtherRefinement" && recompiled == "CasRefinesCounter"
    ));
}

/// `CasRefinesCounter` without its `ensure` row, with `peek` and `beginB`
/// never enabled: a chain of six states ending in a terminal state at depth
/// 5, whose stutter step ADR-018 SM-4 adds.
fn terminal_world() -> World {
    let text = mutated(
        &cas_refines_counter(),
        "ensure fair weak each Spec::Counter::inc;",
        "",
    );
    World::new(&format!(
        "pre PeekNever using v on Impl::Counter::peek {{ false }}\n\
         pre BeginBNever using v on Impl::Counter::beginB {{ false }}\n{text}"
    ))
}

fn run_to(world: &World, max_depth: Option<usize>) -> SafetyOutcome {
    let root = TestRoot::new();
    let mut exec = root.exec();
    check_refinement(
        RefinementCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            max_depth,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut exec,
    )
    .expect("the refinement is checked")
    .safety
}

/// FR-149 Behavior "Production" and "Successors" (TC-556): the certificate
/// of a model with a terminal state lists the stutter step of ADR-018 SM-4
/// and is accepted; with that edge removed it is rejected `SuccessorsDiffer`.
#[trace("TC-556", "FR-149-AC-6")]
#[test]
fn a_terminal_state_lists_its_stutter_step() {
    let world = terminal_world();
    let SafetyOutcome::Holds { certificate, .. } = run_to(&world, None) else {
        panic!("the safety half holds");
    };
    assert_accepted(check(&world, &certificate));
    let terminal = certificate
        .successors
        .iter()
        .position(|edges| edges.iter().all(|edge| edge.transition.is_none()) && !edges.is_empty())
        .expect("a terminal state lists a stutter step");
    let mut removed = certificate.clone();
    removed.successors[terminal].clear();
    assert_rejected_at(
        check(&world, &removed),
        CertificateRule::SuccessorsDiffer,
        u64::try_from(terminal).expect("an index"),
        None,
    );
}

/// FR-142 horizon and FR-149 Production (TC-556): a horizon at the depth of
/// a terminal state still gives a certificate that its checker accepts, at
/// every horizon at which the run holds.
#[trace("TC-556")]
#[test]
fn a_horizon_at_a_terminal_state_gives_an_accepted_certificate() {
    let world = terminal_world();
    let mut held = Vec::new();
    for depth in 0..=8 {
        if let SafetyOutcome::Holds { certificate, .. } = run_to(&world, Some(depth)) {
            assert!(
                matches!(
                    check(&world, &certificate),
                    TemporalCertificateCheck::Accepted
                ),
                "max_depth {depth}"
            );
            held.push(depth);
        }
    }
    assert!(
        held.contains(&5),
        "the terminal state is at depth 5: {held:?}"
    );
}

/// FR-149 Behavior "Successors" and FR-149-AC-7's `BadState` fixture
/// (TC-556): a position whose expansion leaves a contract undetermined has
/// unknown successors, so it is rejected `BadState`. Here `peek`'s
/// precondition is undefined at `value` 2, and `successors()` drops the
/// transition, so only `BadState` stops a certificate that leaves it out.
#[trace("TC-556", "FR-149-AC-7")]
#[test]
fn an_undetermined_contract_is_a_bad_state() {
    let (certificate, _) = certificate(&safety_only());
    let text = mutated(
        &cas_refines_counter(),
        "ensure fair weak each Spec::Counter::inc;",
        "",
    );
    let source = format!(
        "function peek_defined using v(n: Int[0, 2]): Boolean pure {{ 6 mod (2 - n) >= 0 }}\n\
         pre PeekDefined using v on Impl::Counter::peek {{ peek_defined(self.value) }}\n{text}"
    );
    let guarded = World::with_mode(Variant::CAS, &source, CheckMode::Kernel);
    assert_eq!(
        rejected(check(&guarded, &certificate)).0,
        CertificateRule::BadState
    );
}

/// FR-149 Behavior "ExplorationLimits" (TC-556): a cancelled check is `Stopped` with
/// the cancellation, never `Accepted` or `Rejected`.
#[trace("TC-556", "FR-149-AC-10")]
#[test]
fn a_cancelled_check_stops() {
    let world = safety_only();
    let (certificate, _) = certificate(&world);
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    let mut exec = fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage());
    let check = check_simulation_certificate(
        &request(&world),
        &certificate,
        &ModelCheckLimits::default(),
        &mut exec,
    )
    .expect("the certificate is checked");
    assert!(matches!(
        check,
        TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop })
            if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

/// FR-144 Settlement (TC-556): a subject with no initial state settles
/// `Inconclusive(NoInitialState)`, not `failed`.
#[trace("TC-556")]
#[test]
fn a_subject_with_no_initial_state_settles_no_initial_state() {
    let world = safety_only();
    let SafetyOutcome::Holds { certificate, stats } = run(&world) else {
        panic!("the safety half holds");
    };
    let empty = SimulationCertificateRequest {
        concrete: fsl_analyze::analyze::checked_subject(
            &world.request(CAS, Vec::new()),
            Vec::new(),
        )
        .expect("the concrete input names its package"),
        ..request(&world)
    };
    let mut output_owner = output_admission();
    let root = TestRoot::new();
    let mut exec = root.exec();
    let record = settle_refinement_safety(
        SafetyOutcome::Holds { certificate, stats },
        &fsl_replay::RefinementReplayRequest {
            subject: empty,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut output_owner,
        &mut exec,
    )
    .expect("the fixture native construction succeeds");
    assert!(matches!(
        record.value(),
        TerminalValue::Inconclusive(InconclusiveCause::NoInitialState)
    ));
}

/// FR-149-AC-7 (TC-556): a position that only an edge listed at a
/// higher-indexed position reaches is `Malformed` at that position, before
/// any recomputation.
#[trace("TC-556", "FR-149-AC-7")]
#[test]
fn a_position_reached_only_from_a_later_position_is_malformed() {
    let world = safety_only();
    let (mut certificate, _) = certificate(&world);
    let last = certificate.positions.len() - 1;
    let last_index = u64::try_from(last).expect("an index");
    for edges in &mut certificate.successors[..last] {
        for edge in edges.iter_mut().filter(|edge| edge.post == last_index) {
            edge.post = 0;
        }
    }
    assert_rejected_at(
        check(&world, &certificate),
        CertificateRule::Malformed,
        last_index,
        None,
    );
}

/// FR-149-AC-8 (TC-556): the locus of AC-3's rejection and AC-2's, and one
/// verdict of each other kind but `Undetermined` (its serialization is a unit
/// test of `fsl-replay`), serialize as the wire-form table lists, and
/// FR-120-AC-40: a name identity is written as the bare name.
#[trace("TC-556", "FR-149-AC-8", "TC-471", "FR-120-AC-40")]
#[test]
fn a_rejection_serializes_its_locus_and_verdict() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let (_, at) = rejected(check(&world, &listed(&world)));
    let wire = serde_json::to_value(&at).expect("a locus serializes");
    let CertificateLocus::SimulationStep {
        verdict: Some(verdict),
        ..
    } = &at
    else {
        panic!("a verdict");
    };
    let FailedStep::Fails(RefinementFailure::AbstractStepRejected {
        position,
        transition,
        ..
    }) = verdict.as_ref()
    else {
        panic!("a rejected abstract step");
    };
    let mut identity: serde_json::Value = serde_json::from_slice(
        &transition
            .canonical_bytes(filament_canonical::Limits::new(u64::MAX))
            .expect("an identity"),
    )
    .expect("a document");
    identity["receiver"]["identity"] = serde_json::json!("63");
    // FSpec FR-181: the operation is written as the `node` URI.
    identity["operation"] = serde_json::json!("ix://example/counter-spec/Counter/inc");
    assert_eq!(
        wire["verdict"],
        serde_json::json!({
            "kind": "AbstractStepRejected",
            "position": position.to_string(),
            "transition": identity,
            "cause": {"kind": "Postcondition"},
        })
    );
    assert!(wire["position"].is_string() && wire["edge"].is_string());

    let plain = safety_only();
    let (mut certificate, _) = certificate(&plain);
    let from = position_of(&plain, &certificate, [0, 0, 1, 0, 0]);
    let edge = edge_of(&certificate, from, "commitA");
    edge_mut(&mut certificate, from, edge).taken = Taken::Stutter;
    let (_, at) = rejected(check(&plain, &certificate));
    let wire = serde_json::to_value(&at).expect("a locus serializes");
    assert!(wire["verdict"].is_null());
    assert_eq!(wire["position"], from.to_string());
    assert_eq!(wire["edge"], edge.to_string());

    let kinds = [
        (
            FailedStep::Fails(RefinementFailure::InitialNotAbstract { initial: 1 }),
            serde_json::json!({"kind": "InitialNotAbstract", "initial": "1"}),
        ),
        (
            FailedStep::Fails(RefinementFailure::StutterChanged { position: 2 }),
            serde_json::json!({"kind": "StutterChanged", "position": "2"}),
        ),
        (
            FailedStep::Fails(RefinementFailure::AbstractClockGuard {
                position: 5,
                operation: "Spec::tick".to_owned(),
            }),
            serde_json::json!({
                "kind": "AbstractClockGuard",
                "position": "5",
                "operation": "Spec::tick",
            }),
        ),
        (
            FailedStep::Fails(RefinementFailure::AbstractTimeInvariant {
                position: 6,
                model: "Spec".to_owned(),
            }),
            serde_json::json!({
                "kind": "AbstractTimeInvariant",
                "position": "6",
                "model": "Spec",
            }),
        ),
        (
            FailedStep::Fails(RefinementFailure::UndefinedContract {
                position: 7,
                clause: "pre".to_owned(),
            }),
            serde_json::json!({"kind": "UndefinedContract", "position": "7"}),
        ),
        (
            FailedStep::NoAbstractMatch {
                position: 3,
                transition: filament_semantic_value::model_transition::ModelTransition::new(
                    "\"commitA\"".to_owned(),
                    None,
                    Vec::new(),
                    filament_canonical::Limits::new(u64::MAX),
                )
                .expect("the concrete transition identity is valid"),
            },
            serde_json::json!({
                "kind": "NoAbstractMatch",
                "position": "3",
                "transition": {
                    "type": "transition",
                    "operation": "commitA",
                    "receiver": null,
                    "arguments": []
                }
            }),
        ),
    ];
    for (verdict, expected) in kinds {
        let wire = serde_json::to_value(&verdict).expect("serializes");
        assert_eq!(wire, expected);
        assert_valid(
            &provider_definition("StepVerdict"),
            &wire,
            "a serialized FR-149 step verdict",
        );
    }
}

/// FR-149-AC-8 (TC-556): an `UndefinedEvaluation` verdict writes its state as
/// FSpec FR-331's State locus, in a step verdict the provider schema admits.
#[trace("TC-556", "FR-149-AC-8")]
#[test]
fn an_undefined_step_verdict_writes_a_state_locus() {
    let state_key = fsl_eval::simulation::StateKey::from_canonical_bytes(b"state".to_vec());
    let verdict = FailedStep::Undefined(Box::new(UndefinedEvaluation {
        site: UndefinedSite {
            position: 4,
            state_key: state_key.clone(),
            locus: UndefinedLocus::Activation,
            transition: None,
            time: None,
        },
        cause: UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
    }));
    let wire = serde_json::to_value(&verdict).expect("a verdict serializes");
    assert_eq!(
        wire,
        serde_json::json!({
            "kind": "UndefinedEvaluation",
            "where": {
                "position": "4",
                "state_key": state_locus(&state_key),
                "locus": "activation",
            },
            "cause": "kernel",
        })
    );
    assert_valid(
        &provider_definition("StepVerdict"),
        &wire,
        "the undefined verdict",
    );
}

/// FR-149-AC-8 (TC-556): the checker's `NoAbstractMatch` verdict writes the
/// step's position and the concrete transition left unmatched.
#[trace("TC-556", "FR-149-AC-8")]
#[test]
fn an_unmatched_concrete_step_names_its_transition_in_the_checker_diagnostic() {
    let refinement = lost_update_refinement()
        .replace(
            "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitA -> any;",
        )
        .replace(
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitB -> any;",
        );
    let world = World::with(Variant::LOST_UPDATE, &refinement);
    let certificate = listed(&world);
    let (rule, at) = rejected(check(&world, &certificate));
    assert_eq!(rule, CertificateRule::StepFails);
    let CertificateLocus::SimulationStep {
        position,
        edge,
        verdict: Some(verdict),
    } = &at
    else {
        panic!("the unmatched step has a simulation verdict: {at:?}");
    };
    let certificate_edge = &certificate.successors[usize::try_from(*position).expect("a position")]
        [usize::try_from(edge.expect("an edge")).expect("an edge index")];
    let expected_transition = certificate_edge
        .transition
        .as_ref()
        .and_then(fsl_replay::ConcreteTransition::application)
        .expect("the rejected certificate edge names its concrete transition");
    let expected_post = certificate_edge.post;
    let FailedStep::NoAbstractMatch {
        position,
        transition,
    } = verdict.as_ref()
    else {
        panic!("the checker identifies the missing abstract match: {verdict:?}");
    };
    assert_eq!(*position, expected_post);
    assert_eq!(transition, expected_transition);

    let mut expected_transition_wire: serde_json::Value = serde_json::from_slice(
        &expected_transition
            .canonical_bytes(filament_canonical::Limits::new(u64::MAX))
            .expect("the concrete transition identity encodes"),
    )
    .expect("the concrete transition is canonical JSON");
    expected_transition_wire["receiver"]["identity"] = serde_json::json!("63");
    // FSpec FR-181: the operation is written as the `node` URI.
    expected_transition_wire["operation"] =
        serde_json::json!("ix://example/counter-cas/Counter/commitB");
    let wire = serde_json::to_value(&at).expect("the checker locus serializes");
    assert_eq!(
        wire["verdict"],
        serde_json::json!({
            "kind": "NoAbstractMatch",
            "position": expected_post.to_string(),
            "transition": expected_transition_wire,
        }),
        "the serialized checker diagnostic retains the exact concrete transition"
    );
    assert_valid(
        &provider_definition("StepVerdict"),
        &wire["verdict"],
        "the unmatched concrete step verdict",
    );
}

/// FR-149-AC-12, FR-1051 "No producer objects" (QSL-3551): the checker reads
/// the refinement from the checked package. A certificate of the holding
/// `CasRefinesCounter`, checked against a package whose own refinement of the
/// same name is the `commitB -> stutter` one (which does not hold), is not
/// accepted.
#[trace("TC-556", "FR-149-AC-12")]
#[test]
fn a_refinement_the_checked_package_does_not_declare_is_not_accepted() {
    let producer = safety_only();
    let (certificate, _) = certificate(&producer);
    let package = World::new(&mutated(
        &cas_refines_counter(),
        "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitB -> stutter;",
    ));
    assert!(
        !matches!(run(&package), SafetyOutcome::Holds { .. }),
        "the package's own refinement does not hold"
    );
    assert!(
        matches!(
            check(&producer, &certificate),
            TemporalCertificateCheck::Accepted
        ),
        "the certificate is accepted against its own package"
    );
    let request = SimulationCertificateRequest {
        concrete: fsl_analyze::analyze::checked_subject(&package.concrete_request(), Vec::new())
            .expect("the concrete input names its package"),
        refinement: fsl_replay::RefinementRead::name(&package.refinement()).to_owned(),
        abstract_initial: vec![package.abstract_initial()].into(),
        concrete_protocol_binding: None,
        abstract_protocol_binding: None,
    };
    let root = TestRoot::new();
    let mut exec = root.exec();
    let outcome = check_simulation_certificate(
        &request,
        &certificate,
        &ModelCheckLimits::default(),
        &mut exec,
    );
    assert!(
        !matches!(outcome, Ok(TemporalCertificateCheck::Accepted)),
        "a refinement the package does not declare was accepted: {outcome:?}"
    );
}

/// [`protocol_world`] with `constraint` on the receive node: the send is
/// taken, and the receive is where the two differ.
fn protocol_world_receiving(constraint: &str) -> World {
    let source = r#"profile p = "filament.protocol.finite-global/v1";
record Notice { flag: Boolean; }
protocol Transfer using p over (c: Impl::Counter) on origin {
role sender on Impl::Counter;
role reader on Impl::Counter;
channel Mail from sender to reader carries Notice
    ordering unordered delivery exactly-once-premise capacity 2 overflow reject;
run sequence Main {
send Sent via Mail as (sent: Notice) { true };
receive Read via Mail of Sent as (seen: Notice) { CONSTRAINT };
}
finish Done as (done: Boolean) { true };
}
refinement TransferRefinesCounter using inf abstract Spec concrete Impl {
population Spec::counters from Impl::counters;
object Spec::Counter from Impl::Counter { value = self.value; }
step Impl::Transfer::Sent -> stutter;
step Impl::Transfer::Read -> stutter;
step Impl::Transfer::Done -> stutter;
}"#;
    World::with(
        Variant {
            concrete_value: 0,
            ..Variant::CAS
        },
        &source.replace("CONSTRAINT", constraint),
    )
}

/// A certificate that ends the behaviour at a state whose next protocol step
/// could not be decided is rejected: the state is not terminal, its
/// successors are unknown.
#[test]
#[trace("FR-149-AC-13", "FR-149-AC-14")]
fn a_protocol_certificate_stopping_at_an_undecided_node_is_rejected() {
    let holding = protocol_world_receiving("true");
    let mut proof = protocol_certificate(&holding);
    let undecided = protocol_world_receiving("6 mod c.value >= 0");
    let safety = protocol_outcome(&undecided);
    assert!(
        !matches!(safety, SafetyOutcome::Holds { .. }),
        "the engine does not hold past an undecided node: {safety:?}"
    );

    // The forged proof keeps the sends and makes each state after one a
    // terminal state, which is what a successor list without the undecided
    // receive looks like.
    let initial = usize::try_from(proof.initial[0]).unwrap();
    let sent = proof.successors[initial]
        .iter()
        .map(|edge| usize::try_from(edge.post).unwrap())
        .collect::<Vec<_>>();
    for &position in &sent {
        proof.successors[position] = vec![CertifiedEdge {
            transition: None,
            post: u64::try_from(position).unwrap(),
            taken: Taken::Stutter,
        }];
    }
    let kept = sent.iter().copied().max().unwrap() + 1;
    proof.positions.truncate(kept);
    proof.successors.truncate(kept);
    assert_rejected_at(
        check_protocol(&undecided, &proof),
        CertificateRule::BadState,
        u64::try_from(*sent.iter().min().unwrap()).unwrap(),
        None,
    );
}
