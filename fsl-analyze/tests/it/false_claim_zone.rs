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
    CertificateCheckLimits, CertificateRejection, CertificateRule,
    ZoneCertificateVerdict,
};
use fsl_route::deadlock::ObligationKind;
use ix_trace_rs::trace;

use crate::timed_world::{document, world, DENSE};
use crate::zone_certificate::{flip, node, rejected, retarget, verdict};
use crate::zone_search::{claim, deadlock, proved, Outcome, INFINITE};
use crate::zone_certificate::summary;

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
        summary(&claim(&true_model, ZoneCheckLimits::default(), &Cancel::new())),
        "Holds"
    );
    let honest = claim(&false_model, ZoneCheckLimits::default(), &Cancel::new());
    assert_eq!(summary(&honest), "Violated");
    assert!(never_holds(&honest));
    let certificate = retarget(
        proved(claim(&true_model, ZoneCheckLimits::default(), &Cancel::new())),
        &false_model,
    );
    assert_eq!(
        verdict(&false_model, &certificate),
        rejected(CertificateRule::SuccessorMissing, node(0))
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
    let mut certificate =
        proved(claim(&guarded, ZoneCheckLimits::default(), &Cancel::new()));
    certificate.obligation.kind = ObligationKind::DeadlockFreedom;
    let scale = certificate.scale.clone();
    for listed in &mut certificate.nodes {
        listed.zone.constrain(1, 0, &scale, false).expect("a clock");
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
    assert_eq!(
        verdict(&world, &forged),
        rejected(CertificateRule::WitnessFails, node(b))
    );
}

/// R-29, liveness: `Serve` has a clock `x` never reset, `idle` with no guard
/// and no data change, and `serve`, guarded `x >= 1 ms`, which sets
/// `retried`. The claim is `eventually holds(c.retried)`.
///
/// Hand derivation: with no fairness a behaviour may take `idle` forever,
/// letting time pass; `retried` never becomes true, so the claim is false
/// (EN-6 refutes it with a lasso of `idle` steps). Under `fair weak serve`
/// `serve` is enabled from `x >= 1` on, so a fair behaviour takes it and the
/// claim holds. The certificate of the fair model (components with the weak
/// reason naming its fairness constraint) is made for the unfair model by
/// retargeting its obligation, and the check of the unfair model rejects it
/// `InitialMissing` at a model state.
#[trace("FR-1051-AC-16")]
#[test]
fn r29_a_liveness_certificate_forged_for_the_unfair_model_is_rejected() {
    use crate::zone_liveness::{decide, serve};
    let fair = serve(">= 1 ms", "fair weak M::Call::serve;");
    let free = serve(">= 1 ms", "");
    let honest = decide(&free);
    assert!(never_holds(&honest));
    let certificate = retarget(proved(decide(&fair)), &free);
    let checked = verdict(&free, &certificate);
    let ZoneCertificateVerdict::Rejected(rejection) = checked else {
        panic!("the forged certificate is rejected: {checked:?}");
    };
    assert_eq!(rejection.rule, CertificateRule::InitialMissing, "{rejection:?}");
}

/// R-31, task product: two fixed-priority periodic tasks `p` and `q`, each
/// with period and deadline 3 ms and execution time 2 ms.
///
/// Hand derivation: both are released at 0 and need 4 ms of the processor
/// before their deadline at 3 ms, so whichever runs second finishes at 4 ms
/// and misses: the schedulability claim is false. The closure the product
/// builds from its own quotient is self-consistent (every node covers its
/// successors); a reachable missed deadline is a bad state of the claim, and
/// the check rejects the certificate `BadState`.
#[trace("FR-1051-AC-16")]
#[test]
fn r31_a_task_product_closure_over_a_reachable_deadline_miss_is_rejected_bad_state() {
    use crate::task_product_certificate::{build, over_utilised, rejected, verdict};
    use fsl_replay::CertificateCheckLimits;
    let world = over_utilised();
    let built = build(&world, "OFp");
    assert!(
        built.quotient.vertices.iter().any(|vertex| vertex.missed),
        "the product reaches a missed deadline"
    );
    let (rule, _) = rejected(verdict(
        &world,
        "OFp",
        &built.certificate,
        CertificateCheckLimits::default(),
    ));
    assert_eq!(rule, CertificateRule::BadState);
}

/// R-30, free delay: an untimed concrete `M` whose `send` is always enabled,
/// refining a timed `A` whose `send` is guarded by its auxiliary clock `y`.
///
/// Hand derivation: the concrete model may send at once (free delay 0), when
/// the abstract clock `y` is still 0. With the abstract guard `y > 0 ms`
/// the matching abstract `send` is not enabled then, so the refinement is
/// false. The certificate of the true refinement (guard `y >= 0 ms`, the
/// abstract send always enabled) names the same initial node and edges; the
/// free-delay check of it against the false refinement rejects it.
#[trace("FR-1051-AC-16")]
#[test]
fn r30_a_free_delay_certificate_forged_for_a_guard_that_fails_at_delay_zero_is_rejected() {
    use crate::timed_refinement::{
        certificate_request, free_delay_world, obligation, safety_request,
    };
    use fsl_analyze::zone_check::{
        certificate_item, check_free_delay_refinement, TimedSafetyOutcome,
    };
    use fsl_replay::check_free_delay_zone_certificate;
    let holding = free_delay_world("self.y >= 0 ms");
    let certificate = match check_free_delay_refinement(safety_request(&holding), &Cancel::new())
        .expect("the free-delay refinement is admitted")
        .safety
    {
        TimedSafetyOutcome::Holds { certificate, .. } => *certificate,
        other => panic!("the guard always holds: {other:?}"),
    };
    let false_world = free_delay_world("self.y > 0 ms");
    let violated = check_free_delay_refinement(safety_request(&false_world), &Cancel::new())
        .expect("the free-delay refinement is admitted")
        .safety;
    assert!(
        matches!(violated, TimedSafetyOutcome::Violated { .. }),
        "the zero-delay send violates the guard: {violated:?}"
    );
    let checked = check_free_delay_zone_certificate(
        certificate_request(&false_world),
        &obligation(&false_world),
        certificate_item,
        &certificate,
        CertificateCheckLimits::default(),
        &Cancel::new(),
    )
    .expect("the forged certificate is checked");
    let ZoneCertificateVerdict::Rejected(rejection) = checked else {
        panic!("the forged certificate is rejected: {checked:?}");
    };
    assert_eq!(rejection.rule, CertificateRule::SuccessorMissing, "{rejection:?}");
}
