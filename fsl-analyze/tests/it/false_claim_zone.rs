// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051 false-claim corpus entries for the zone routes of the Routes
//! table (QSL-3550). Each test names a model whose truth is derived by hand
//! in its doc, builds a self-consistent certificate for a false claim from
//! the search's own certificate of a true neighbour model (the same
//! transitions, a different post-state or guard, and the same obligation
//! identity), and asserts that `check_zone_certificate` rejects it with the
//! semantic rule the doc names, and that EN-6 never settles the claim
//! `Holds`.

use filament_exact::Cancel;
use fsl_analyze::zone_check::{ZoneCheckLimits, ZoneCheckOutcome};
use fsl_replay::{
    CertificateCheckLimits, CertificateRejection, CertificateRule, ZoneCertificateVerdict,
};
use fsl_replay_base::test_support::FixtureCheckedCopy;
use fsl_route::deadlock::ObligationKind;
use ix_trace_rs::trace;

use crate::timed_world::{document, world, DENSE};
use crate::zone_certificate::summary;
use crate::zone_certificate::{flip, node, rejected, retarget, verdict};
use crate::zone_search::{claim, deadlock, proved, Outcome, INFINITE};

/// Whether EN-6 leaves the outcome short of a proof.
fn never_holds(outcome: &Outcome) -> bool {
    !matches!(
        outcome,
        ZoneCheckOutcome::Holds { .. } | ZoneCheckOutcome::HoldsReduced { .. }
    )
}

/// R-22, clause safety: `NoTwo`, `always holds(not (c.phase = 2))`, over a
/// `flip` that moves phase 0 to phase 1 or, in the false model, to 1 or 2.
///
/// Hand derivation: the initial state has phase 0 and `flip` is enabled
/// there at every time; its post-state is `phase = 2` in the nondeterministic
/// model, so a behaviour with `flip` at time 0 reaches phase 2 and the claim
/// is false. In the deterministic model `flip` reaches only phase 1, and
/// `back` returns, so phase 2 is never reached and the claim holds. The
/// deterministic model's certificate lists one successor for `flip`; over the
/// nondeterministic model the successor with phase 2 is matched by no edge
/// (`SuccessorMissing` at the initial node), and EN-6 refutes the claim.
#[trace("FR-1051-AC-16")]
#[test]
fn r22_a_clause_certificate_forged_for_a_nondeterministic_flip_is_rejected_successor_missing() {
    let false_model = flip(true);
    let true_model = flip(false);
    assert_eq!(
        summary(&claim(
            &true_model,
            ZoneCheckLimits::default(),
            &Cancel::new()
        )),
        "Holds"
    );
    let honest = claim(&false_model, ZoneCheckLimits::default(), &Cancel::new());
    assert_eq!(summary(&honest), "Violated");
    assert!(never_holds(&honest));
    let certificate = retarget(
        proved(claim(
            &true_model,
            ZoneCheckLimits::default(),
            &Cancel::new(),
        )),
        &false_model,
    );
    crate::zone_certificate::assert_verdict(
        &verdict(&false_model, &certificate),
        &rejected(CertificateRule::SuccessorMissing, node(0)),
    );
}

/// R-23, deadlock freedom: `go` is enabled only while `x <= 1 ms` and the
/// model has no invariant.
///
/// Hand derivation: waiting from the initial state to `x = 2 ms` is allowed
/// (no invariant), and at `x = 2 ms` `go` is disabled and no other operation
/// exists, so the state is a deadlock and deadlock freedom is false. The
/// certificate of the claim over the same subject (zones cover the time that
/// can pass) is made self-consistent for the false item by capping every
/// zone at `x <= 1`, which would cover every valuation under an aLU
/// simulation if deadlocks were not preserved; the check recomputes coverage
/// under the aM bisimulation, which preserves deadlocks, and rejects it
/// `InitialMissing`.
#[trace("FR-1051-AC-16")]
#[test]
fn r23_a_deadlock_freedom_certificate_capped_below_the_deadlock_is_rejected_initial_missing() {
    let guarded = world(
        &document(&["x"], &[("go", &[])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.x <= 1 ms }}\n\
             temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(c.phase = 0) }}\n"
        ),
    );
    assert!(never_holds(&deadlock(&guarded)));
    let mut certificate = proved(claim(&guarded, ZoneCheckLimits::default(), &Cancel::new()));
    certificate.obligation.kind = ObligationKind::DeadlockFreedom;
    let scale = certificate.scale.fixture_copy();
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    for listed in &mut certificate.nodes {
        crate::timed_zone_checker::edit_zone(&mut listed.zone, |zone| {
            zone.constrain(1, 0, &scale, false, &exec).expect("a clock");
        });
    }
    let checked = verdict(&guarded, &certificate);
    assert!(
        matches!(
            checked,
            ZoneCertificateVerdict::Rejected(CertificateRejection {
                rule: CertificateRule::InitialMissing,
                ..
            })
        ),
        "{checked:?}"
    );
}

/// R-24, time-lock freedom: `Lock` with a `back` step from `B` (phase 1) to
/// `A` (phase 0) guarded `x < 1 ms`, `B` held by the invariant `x <= 1 ms`,
/// and `ping`, which resets nothing.
///
/// Hand derivation: at `B` with `x = 1 ms` time cannot pass (the invariant is
/// tight), `back` needs `x < 1 ms`, and `ping` is enabled but changes no
/// clock and no state: no behaviour from there lets time diverge, so
/// time-lock freedom is false. The certificate of the claim over the same
/// subject, read as the time-lock item with every node's divergence path
/// taken through `back` to the quiescent `A`, holds only from `x < 1`; the
/// check recomputes each witness from the node's every valuation and rejects
/// it `WitnessFails` at the `B` node.
#[trace("FR-1051-AC-16")]
#[test]
fn r24_a_divergence_part_forged_for_a_time_locked_state_is_rejected_witness_fails() {
    use crate::zone_live_certificate::lock_with_back;
    use crate::zone_search::time_lock_item;
    use fsl_replay::{DivergenceWitness, DivergentTarget};
    let world = lock_with_back();
    let honest = time_lock_item(&world);
    assert!(matches!(honest, ZoneCheckOutcome::Violated { .. }));
    assert!(never_holds(&honest));
    let mut forged = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    forged.obligation.kind = ObligationKind::TimeLockFreedom;
    let state_of = |node: usize| forged.nodes[node].state_key.clone();
    let a = forged.initials[0];
    let b = (0..forged.nodes.len())
        .find(|&node| state_of(node) != state_of(a))
        .expect("a `B` node");
    let back = forged
        .edges
        .iter()
        .position(|edge| edge.from == b && state_of(edge.to) == state_of(a))
        .expect("a `back` edge");
    let to_a = forged.edges[back].to;
    let witness = |node: usize| {
        if state_of(node) == state_of(a) {
            DivergenceWitness {
                start: node,
                path: Vec::new(),
                target: DivergentTarget::Quiescent(node),
            }
        } else {
            DivergenceWitness {
                start: node,
                path: vec![back],
                target: DivergentTarget::Quiescent(to_a),
            }
        }
    };
    forged.divergence = Some((0..forged.nodes.len()).map(witness).collect());
    crate::zone_certificate::assert_verdict(
        &verdict(&world, &forged),
        &rejected(CertificateRule::WitnessFails, node(b)),
    );
}

/// R-31, task product: a job needs 2 ms but its deadline is 1 ms.
/// The authored certificate includes the reachable release, dispatch and
/// deadline-miss prefix. The checker rejects its missed state as `BadState`;
/// the producer stops at the miss instead of emitting a proof.
#[trace("FR-1051-AC-16")]
#[test]
fn r31_a_task_product_closure_over_a_reachable_deadline_miss_is_rejected_bad_state() {
    use crate::task_product_certificate::{
        correctness_limits, forged_deadline_miss_certificate, rejected, verdict, world_for,
    };
    use fsl_analyze::zone_check::{explore_task_symbolic, SymbolicStop, ZoneCheckLimits};
    use fsl_eval::simulation::model::{TaskAutomaton, TaskProductSystem, TimedSystem};
    let world = world_for(
        "O",
        &["q"],
        "taskset O { task q sporadic 2 ms deadline 1 ms bcet 2 ms wcet 2 ms priority 1 lo; }\n\
         schedulable OFp on O under fixed_priority;\n",
    );
    let certificate = forged_deadline_miss_certificate(&world, "OFp");
    let (rule, _) = rejected(verdict(&world, "OFp", &certificate, correctness_limits()));
    assert_eq!(rule, CertificateRule::BadState);
    // Analysis does not settle it proved: the symbolic pass stops at the miss
    // and no certificate is built.
    let model = world.system();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&model, "M", &exec).expect("dense timed model");
    let product = TaskProductSystem::new(timed, "OFp", &exec).expect("checked task product");
    let automaton = TaskAutomaton::new(&product, &exec).expect("checked task automaton");
    assert!(matches!(
        explore_task_symbolic(
            &automaton,
            ZoneCheckLimits::default(),
            &mut exec,
            <fsl_replay::TaskTransitionTemplate as fsl_replay::TaskTransitionTemplateWire>::same_identity,
        ),
        Err(SymbolicStop::Missed)
    ));
}

/// R-30, free delay: an untimed concrete `M` whose `send` is always enabled,
/// refining a timed `A` whose `send` is guarded by its auxiliary clock `y`.
///
/// Hand derivation: the concrete model may send at once (free delay 0), when
/// the abstract clock `y` is still 0. With the abstract guard `y > 0 ms`
/// the matching abstract `send` is not enabled then, so the refinement is
/// false. The certificate of the true refinement (guard `y >= 0 ms`, the
/// abstract send always enabled) names the same initial node and edges; the
/// free-delay check of it against the false refinement rejects it
/// `SuccessorMissing` at zone node 0, the initial node: the check recomputes
/// the successors of that node under the false guard, and the concrete
/// delay-0 send has no matching abstract step (`y = 0` fails `y > 0 ms`), so
/// the node lacks the successor the certificate must list.
#[trace("FR-1051-AC-16")]
#[test]
fn r30_a_free_delay_certificate_forged_for_a_guard_that_fails_at_delay_zero_is_rejected() {
    use crate::timed_refinement::{
        certificate_request, free_delay_world, obligation, refinement_provisions, safety_request,
    };
    use fsl_analyze::zone_check::{check_free_delay_refinement, TimedSafetyOutcome};
    use fsl_replay::check_free_delay_zone_certificate;
    let holding = free_delay_world("self.y >= 0 ms");
    let certificate = match check_free_delay_refinement(
        safety_request(&holding),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the free-delay refinement is admitted")
    .safety
    {
        TimedSafetyOutcome::Holds { certificate, .. } => *certificate,
        other => panic!("the guard always holds: {other:?}"),
    };
    let false_world = free_delay_world("self.y > 0 ms");
    let violated = check_free_delay_refinement(
        safety_request(&false_world),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the free-delay refinement is admitted")
    .safety;
    assert!(
        matches!(violated, TimedSafetyOutcome::Violated { .. }),
        "the zero-delay send violates the guard: {violated:?}"
    );
    let (provision, abstract_package) = refinement_provisions(&false_world);
    let checked = check_free_delay_zone_certificate(
        certificate_request(&false_world, &provision, abstract_package),
        &obligation(&false_world),
        &fsl_replay::read_stored_certificate(&certificate, &crate::route::TestRoot::new().exec())
            .expect("a matrix"),
        CertificateCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the forged certificate is checked");
    let ZoneCertificateVerdict::Rejected(rejection) = checked else {
        panic!("the forged certificate is rejected: {checked:?}");
    };
    assert_eq!(
        rejection.rule,
        CertificateRule::SuccessorMissing,
        "{rejection:?}"
    );
}
