// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-239 (TC-694, TC-710) and FR-241's finite paths (TC-696): EN-6's
//! symbolic zone search over the timed fixtures of `crate::timed_world`.

use crate::zone_support::exact;
use std::collections::BTreeSet;

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Meter, Rational, Undefined};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::zone_check::{
    check_timed_model, ZoneCheckItem, ZoneCheckLimit, ZoneCheckLimits, ZoneCheckOutcome,
    ZoneCheckRefusal, ZoneCheckRequest, ZoneStop, ZoneUndecided,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem, TimedBehaviour, TimedSystem};
use fsl_eval::temporal::{
    evaluate_timed_at, AtomReading, InsufficientData, LetterStop, TemporalLetters, TemporalOutcome,
    TemporalPosition, TimedTrace, UndefinedCause,
};
use fsl_replay::{
    check_zone_certificate, CertEdge, CertificateCheckLimits, CertifiedItem, CounterexampleKind,
    DivergentTarget, TemporalCounterexample, TimedPoint, UndefinedLocus, ZoneCertificate,
    ZoneCertificateRefusal, ZoneCertificateRequest, ZoneCertificateVerdict,
};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::reductions::Reductions;
use fsl_semantics::check::footprint::{FootprintRefusal, SymbolicLocation};
use fsl_semantics::check::FormulaNode;
use ix_trace_rs::trace;

use crate::timed_world::{document, world, World, DENSE, PACKAGE};

pub(crate) const INFINITE: &str = "profile inf = \"filament.temporal.infinite-trace/v1\";\n";
pub(crate) const TIMED: &str = "profile tt = \"filament.temporal.timed/v1\";\n";

pub(crate) fn rpc_document() -> Vec<u8> {
    rpc_document_with(&[])
}

/// [`rpc_document`] with the operations `extra` after `Rpc`'s own.
pub(crate) fn rpc_document_with(extra: &[(&str, &[&str])]) -> Vec<u8> {
    let mut operations: Vec<(&str, &[&str])> = vec![
        ("send", &["phase", "inflight", "late", "x"]),
        ("reply", &["phase", "inflight", "late"]),
        ("timeout", &["phase"]),
        ("reset", &["phase"]),
    ];
    operations.extend_from_slice(extra);
    document(&["x"], &operations)
}

/// ADR-026 §11's `Rpc` with client deadline `t` ms and the claim
/// `NoLateReply` under infinite-trace.
pub(crate) fn rpc(t: u32) -> World {
    rpc_claim(
        t,
        INFINITE,
        "temporal NoLateReply using inf over (c: M::Call) clock \"model-steps\" on origin \
         { always holds(not c.late) }\n",
    )
}

/// ADR-026 §11's `Rpc` with client deadline `t` ms, under the profile
/// lines `profiles`, with `claim` as its one temporal clause.
pub(crate) fn rpc_claim(t: u32, profiles: &str, claim: &str) -> World {
    rpc_variant(t, ">= 1", ">=", profiles, claim)
}

/// [`rpc_claim`] with a declared `pp` alias absent from selected profiles,
/// for FR-368's no-protocol-profile route case.
pub(crate) fn rpc_claim_without_protocol_profile(
    t: u32,
    temporal_profiles: &str,
    claim: &str,
) -> World {
    let profiles =
        format!("{temporal_profiles}profile pp = \"filament.protocol.finite-global/v1\";\n");
    let document = rpc_document();
    let body = format!(
        "{DENSE}\
         pre SendIdle using v on M::Call::send {{ self.phase = 0 }}\n\
         post Send using v on M::Call::send {{ \
             self.phase = 1 and self.inflight and not self.late and self.x = 0 ms }}\n\
         pre Reply using v on M::Call::reply {{ self.inflight and self.x >= 1 ms }}\n\
         post Replied using v on M::Call::reply {{ not self.inflight and \
             self.late = (pre(self.phase) = 3) and \
             (pre(self.phase) = 1 implies self.phase = 2) and \
             (pre(self.phase) != 1 implies self.phase = pre(self.phase)) }}\n\
         pre Timeout using v on M::Call::timeout {{ self.phase = 1 and self.x >= {t} ms }}\n\
         post TimedOut using v on M::Call::timeout {{ self.phase = 3 }}\n\
         pre Reset using v on M::Call::reset {{ \
             not self.inflight and (self.phase = 2 or self.phase = 3) }}\n\
         post ResetIdle using v on M::Call::reset {{ self.phase = 0 }}\n\
         time invariant ServerDeadline when {{ self.inflight }} {{ self.x <= 3 ms }}\n\
         time invariant ClientDeadline when {{ self.phase = 1 }} {{ self.x <= {t} ms }}\n\
         {claim}"
    );
    crate::timed_world::world_built_in_without_protocol_profile(
        PACKAGE,
        &document,
        &profiles,
        &body,
        &["c"],
        &[],
        &serde_json::json!({}),
    )
}

/// [`rpc_claim`] with `reply` guarded by `self.x {reply} ms` and `timeout`
/// by `self.x {timeout} {t} ms`: ADR-026 §11's strict-guard variant is
/// `("> 3", ">")`.
pub(crate) fn rpc_variant(
    t: u32,
    reply: &str,
    timeout: &str,
    profiles: &str,
    claim: &str,
) -> World {
    rpc_model(&rpc_document(), t, reply, timeout, profiles, claim)
}

/// `Rpc` over `document`, which declares at least its operations, with
/// `claim` holding any further model text and the temporal clause.
pub(crate) fn rpc_world(document: &[u8], t: u32, profiles: &str, claim: &str) -> World {
    rpc_model(document, t, ">= 1", ">=", profiles, claim)
}

fn rpc_model(
    document: &[u8],
    t: u32,
    reply: &str,
    timeout: &str,
    profiles: &str,
    claim: &str,
) -> World {
    world(
        document,
        profiles,
        &format!(
            "{DENSE}\
             pre SendIdle using v on M::Call::send {{ self.phase = 0 }}\n\
             post Send using v on M::Call::send {{ \
                 self.phase = 1 and self.inflight and not self.late and self.x = 0 ms }}\n\
             pre Reply using v on M::Call::reply {{ self.inflight and self.x {reply} ms }}\n\
             post Replied using v on M::Call::reply {{ not self.inflight and \
                 self.late = (pre(self.phase) = 3) and \
                 (pre(self.phase) = 1 implies self.phase = 2) and \
                 (pre(self.phase) != 1 implies self.phase = pre(self.phase)) }}\n\
             pre Timeout using v on M::Call::timeout {{ self.phase = 1 and self.x {timeout} {t} ms }}\n\
             post TimedOut using v on M::Call::timeout {{ self.phase = 3 }}\n\
             pre Reset using v on M::Call::reset {{ \
                 not self.inflight and (self.phase = 2 or self.phase = 3) }}\n\
             post ResetIdle using v on M::Call::reset {{ self.phase = 0 }}\n\
             time invariant ServerDeadline when {{ self.inflight }} {{ self.x <= 3 ms }}\n\
             time invariant ClientDeadline when {{ self.phase = 1 }} {{ self.x <= {t} ms }}\n\
             {claim}"
        ),
    )
}

/// The subject every item here is over.
pub(crate) const SUBJECT: &str = "c";

/// An outcome over [`SUBJECT`].
pub(crate) type Outcome = ZoneCheckOutcome<&'static str>;

/// The `claim` occurrence of `world`'s first clause.
pub(crate) fn claim_occurrence(world: &World) -> OccurrenceKey {
    fsl_replay::node_occurrence(&world.package.graph().temporal_clauses()[0])
}

/// The first clause of `world`, decided by EN-6 under `limits`.
pub(crate) fn claim(world: &World, limits: ZoneCheckLimits, cancel: &Cancel) -> Outcome {
    claim_with(world, limits, cancel, &Reductions::default())
}

/// [`claim`] selecting `reductions`.
pub(crate) fn claim_with(
    world: &World,
    limits: ZoneCheckLimits,
    cancel: &Cancel,
    reductions: &Reductions,
) -> Outcome {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let node = &world.package.graph().temporal_clauses()[0];
    let letters = system.clause_letters(node).expect("letters");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: SUBJECT,
                kind: ObligationKind::Authored(claim_occurrence(world)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits,
            reductions,
        },
        cancel,
    )
    .expect("EN-6 takes the claim")
}

pub(crate) fn deadlock(world: &World) -> Outcome {
    deadlock_with(world, &Reductions::default())
}

/// [`deadlock`] selecting `reductions`.
pub(crate) fn deadlock_with(world: &World, reductions: &Reductions) -> Outcome {
    deadlock_result(world, reductions).expect("EN-6 takes the item")
}

/// [`deadlock_with`], or EN-6's refusal.
pub(crate) fn deadlock_result(
    world: &World,
    reductions: &Reductions,
) -> Result<Outcome, ZoneCheckRefusal> {
    let system: ModelSystem<'_> = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::DeadlockFreedom,
            obligation: ItemObligation {
                subject: SUBJECT,
                kind: ObligationKind::DeadlockFreedom,
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions,
        },
        &Cancel::new(),
    )
}

/// FR-232's time-lock-freedom item over `world`, decided by EN-6.
pub(crate) fn time_lock_item(world: &World) -> Outcome {
    time_lock_item_under(world, ZoneCheckLimits::default())
}

/// [`time_lock_item`] under `limits`.
fn time_lock_item_under(world: &World, limits: ZoneCheckLimits) -> Outcome {
    time_lock_item_with(world, limits, &Reductions::default())
}

/// [`time_lock_item`] under `limits`, selecting `reductions`.
pub(crate) fn time_lock_item_with(
    world: &World,
    limits: ZoneCheckLimits,
    reductions: &Reductions,
) -> Outcome {
    let system: ModelSystem<'_> = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::TimeLockFreedom,
            obligation: ItemObligation {
                subject: SUBJECT,
                kind: ObligationKind::TimeLockFreedom,
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits,
            reductions,
        },
        &Cancel::new(),
    )
    .expect("EN-6 takes the item")
}

pub(crate) fn violated(outcome: Outcome) -> TemporalCounterexample {
    match outcome {
        ZoneCheckOutcome::Violated { counterexample, .. } => *counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
}

pub(crate) fn delays(counterexample: &TemporalCounterexample) -> Vec<Rational> {
    counterexample
        .prefix
        .iter()
        .map(|step| step.delay.clone().expect("a timed step carries its delay"))
        .collect()
}

pub(crate) fn operations(counterexample: &TemporalCounterexample) -> Vec<String> {
    counterexample
        .prefix
        .iter()
        .map(|step| {
            let operation = step.transition.operation();
            [
                "send",
                "reply",
                "timeout",
                "reset",
                "heartbeat",
                "tick",
                "retry",
                "step",
                "go",
                "ping",
                "idle",
                "serve",
                "echo",
                "work",
                "spin",
                "grow",
                "arm",
                "disarm",
                "block",
            ]
            .into_iter()
            .find(|name| operation.contains(&format!("Call/{name}\"")))
            .unwrap_or("?")
            .to_owned()
        })
        .collect()
}

/// FR-239-AC-1 and FR-241-AC-1: `NoLateReply` holds over `Rpc` with
/// `T = 4 ms`, with a certificate, and, with `T = 3 ms`, is violated at
/// `trace_position` 3 by `send`, `timeout`, `reply` with the least delays
/// `0`, `3`, `0`; the deadlock-freedom item holds under both. Each step's
/// `post_state` is the state key of the timed state the subject reaches by the
/// same steps after the same delays; with `fsl-eval`'s
/// `a_timed_post_state key_changes_with_its_clock_value_alone`, this is
/// FR-236-AC-1.
#[trace("TC-694", "FR-239-AC-1")]
#[trace("TC-696", "FR-241-AC-1")]
#[trace("TC-691", "FR-236-AC-1")]
#[test]
fn no_late_reply_holds_at_four_and_is_refuted_at_three() {
    let four = rpc(4);
    let ZoneCheckOutcome::Holds { certificate, stats } =
        claim(&four, ZoneCheckLimits::default(), &Cancel::new())
    else {
        panic!("NoLateReply holds at T = 4");
    };
    assert_eq!(
        stats.symbolic_states,
        u64::try_from(certificate.nodes.len()).unwrap()
    );
    assert!(certificate.nodes.iter().all(|node| !node.locked));
    assert_edges_cover(&four, &certificate);

    let three = rpc(3);
    let counterexample = violated(claim(&three, ZoneCheckLimits::default(), &Cancel::new()));
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert_eq!(counterexample.trace_position(), Some(3));
    assert_eq!(operations(&counterexample), ["send", "timeout", "reply"]);
    assert_eq!(
        delays(&counterexample),
        [exact(0, 1), exact(3, 1), exact(0, 1)]
    );
    assert_eq!(counterexample.final_delay, None);
    assert!(counterexample.over_binding.is_some());

    // FR-236-AC-1: each step's `post_state` is the state key of the timed
    // state the subject reaches by taking the same steps after the same
    // delays.
    let system = three.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let [initial] = <[_; 1]>::try_from(
        timed
            .initial()
            .expect("the fixture native initial domain constructs"),
    )
    .expect("one initial state");
    let mut behaviour = TimedBehaviour::new(initial);
    for step in &counterexample.prefix {
        behaviour
            .advance(
                &timed,
                step.delay.as_ref().expect("a timed step carries its delay"),
                &step.transition,
            )
            .expect("the counterexample's step is admitted");
        assert_eq!(
            timed
                .state_key(behaviour.last().state())
                .expect("a state_key"),
            step.post_state
        );
    }

    for world in [&four, &three] {
        assert_edges_cover(world, &proved(deadlock(world)));
    }
}

/// ADR-026 §9's retry model: `heartbeat` while `x < 1` resets `y`, and
/// `retry` when `x > 1 and y < 1` sets `retried`.
fn retry() -> World {
    world(
        &document(
            &["x", "y"],
            &[("heartbeat", &["y"]), ("retry", &["retried"])],
        ),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Beat using v on M::Call::heartbeat {{ self.x < 1 ms }}\n\
             post Beaten using v on M::Call::heartbeat {{ self.y = 0 ms }}\n\
             pre Retry using v on M::Call::retry {{ \
                 not self.retried and self.x > 1 ms and self.y < 1 ms }}\n\
             post Retried using v on M::Call::retry {{ self.retried }}\n\
             temporal NoRetry using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(not c.retried) }}\n"
        ),
    )
}

/// FR-239-AC-2, and part of FR-241-AC-2 (TC-696): the retry is reachable in
/// dense time, by a heartbeat after `d1` in `(0, 1)` and a retry after
/// `d2 < 1` with `d1 + d2 > 1`, each exact; two runs give equal
/// counterexamples. Not covered: its replay to
/// `reproduced-with-evaluated-witness` (FR-237).
#[trace("TC-694", "FR-239-AC-2")]
#[trace("TC-696")]
#[test]
fn the_retry_that_integer_time_misses_is_found() {
    let world = retry();
    let counterexample = violated(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_eq!(operations(&counterexample), ["heartbeat", "retry"]);
    let [d1, d2] = &delays(&counterexample)[..] else {
        panic!("two delays");
    };
    let (zero, one) = (exact(0, 1), exact(1, 1));
    assert!(d1 > &zero && d1 < &one, "{d1:?}");
    assert!(d2 < &one && d1.add(d2) > one, "{d2:?}");
    assert_eq!(
        counterexample,
        violated(claim(&world, ZoneCheckLimits::default(), &Cancel::new()))
    );
}

/// A model whose clock `x` is compared only with `bound` ms: `go` needs
/// `x >= bound` and sets `retried`, `work` changes nothing, and `x` is
/// never reset.
fn unbounded_growth(bound: &str) -> World {
    world(
        &document(&["x"], &[("go", &["retried"]), ("work", &[])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ not self.retried and self.x >= {bound} ms }}\n\
             post Gone using v on M::Call::go {{ self.retried }}\n\
             temporal Fine using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(c.phase = 0) }}\n"
        ),
    )
}

/// FR-239-AC-3: with `x` compared only with 5, and growing without bound
/// in a loop, the search stores finitely many symbolic states, and as many
/// with the constant `10^12`.
#[trace("TC-694", "FR-239-AC-3")]
#[test]
fn stored_states_do_not_grow_with_the_constant() {
    let count = |bound: &str| match claim(
        &unbounded_growth(bound),
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ) {
        ZoneCheckOutcome::Holds { stats, .. } => stats.symbolic_states,
        other => panic!("expected a proof, got {other:?}"),
    };
    let small = count("5");
    assert!(small > 0);
    assert_eq!(small, count("1000000000000"));
}

/// Part of FR-239-AC-4 (TC-694): `max_symbolic_states` 2 stops naming the
/// value 2, a cancelled handle stops `Cancelled`, and two runs give equal
/// outcomes, over `NoLateReply`; `Settles` is
/// `crate::zone_mitl::settles_stops_at_its_budgets_and_repeats`, and the
/// `RequiresBound` refusal `crate::zone_mitl::an_unbounded_root_requires_a_bound`.
#[trace("TC-694")]
#[test]
fn budgets_and_cancellation_stop_the_search() {
    let world = rpc(4);
    let limits = ZoneCheckLimits {
        max_symbolic_states: 2,
        ..ZoneCheckLimits::default()
    };
    let ZoneCheckOutcome::Stopped { cause, stats } = claim(&world, limits, &Cancel::new()) else {
        panic!("a budget of 2 stops");
    };
    assert_eq!(
        cause,
        ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicStates(2))
    );
    assert_eq!(stats.symbolic_states, 2);

    let cancel = Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let ZoneCheckOutcome::Stopped { cause, .. } =
        claim(&world, ZoneCheckLimits::default(), &cancel)
    else {
        panic!("a cancelled run stops");
    };
    assert_eq!(cause, ZoneStop::Cancelled);

    let summary = |outcome: Outcome| format!("{outcome:?}");
    assert_eq!(
        summary(claim(&world, ZoneCheckLimits::default(), &Cancel::new())),
        summary(claim(&world, ZoneCheckLimits::default(), &Cancel::new()))
    );
}

/// A covered successor is stored nowhere, so budgets that `NoLateReply`'s
/// search and divergence checks fill exactly still prove it, and a budget the
/// search alone fills accepts each covered successor before the divergence
/// check is denied.
#[trace("TC-694", "FR-239-AC-16")]
#[test]
fn a_full_budget_accepts_a_covered_successor() {
    let world = rpc(4);
    let run = |limits| claim(&world, limits, &Cancel::new());
    let ZoneCheckOutcome::Holds { certificate, stats } = run(ZoneCheckLimits::default()) else {
        panic!("NoLateReply holds at T = 4");
    };
    // Breadth first, the last stored node is expanded with every node stored,
    // so an edge out of it is a covered successor met at a full search.
    let last = certificate.nodes.len() - 1;
    assert!(certificate.edges.iter().any(|edge| edge.from == last));

    let states = stats.symbolic_states + stats.divergence_states;
    let at = ZoneCheckLimits {
        max_symbolic_states: states,
        max_zone_bytes: stats.zone_bytes,
        ..ZoneCheckLimits::default()
    };
    let ZoneCheckOutcome::Holds { stats: fitted, .. } = run(at) else {
        panic!("the filled budgets prove it");
    };
    assert_eq!(fitted, stats);
    let stopped = |limits| match run(limits) {
        ZoneCheckOutcome::Stopped { cause, stats } => (cause, stats),
        other => panic!("expected a stop, got {other:?}"),
    };
    let fewer_states = ZoneCheckLimits {
        max_symbolic_states: states - 1,
        ..at
    };
    assert_eq!(
        stopped(fewer_states).0,
        ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicStates(states - 1))
    );
    let fewer_bytes = ZoneCheckLimits {
        max_zone_bytes: stats.zone_bytes - 1,
        ..at
    };
    assert_eq!(
        stopped(fewer_bytes).0,
        ZoneStop::LimitReached(ZoneCheckLimit::MaxZoneBytes(stats.zone_bytes - 1))
    );

    // The search alone, at a full state budget and then a full byte budget:
    // every edge, covered ones included, is retained before the stop.
    let (cause, searched) = stopped(ZoneCheckLimits {
        max_symbolic_states: stats.symbolic_states,
        ..ZoneCheckLimits::default()
    });
    assert_eq!(
        cause,
        ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicStates(stats.symbolic_states))
    );
    assert_eq!(searched.symbolic_states, stats.symbolic_states);
    assert_eq!(searched.retained_edges, stats.retained_edges);
    let (cause, bytes) = stopped(ZoneCheckLimits {
        max_zone_bytes: searched.zone_bytes,
        ..ZoneCheckLimits::default()
    });
    assert_eq!(
        cause,
        ZoneStop::LimitReached(ZoneCheckLimit::MaxZoneBytes(searched.zone_bytes))
    );
    assert_eq!(bytes.symbolic_states, stats.symbolic_states);
    assert_eq!(bytes.retained_edges, stats.retained_edges);
}

/// The `Ticker` model: `step` while `n < 2` (here `phase`) needs `x >= 1`,
/// resets `x` and increments `n`; the time invariant `x <= 1` applies while
/// `n < 2`, or always when `locked`.
pub(crate) fn ticker(locked: bool) -> World {
    ticker_with(locked, "always holds(6 mod (2 - c.phase) >= 0)")
}

/// [`ticker`] with `body` as its clause on origin, under the timed profile.
pub(crate) fn ticker_with(locked: bool, body: &str) -> World {
    let when = if locked { "true" } else { "self.phase < 2" };
    let body = body.replace("6 mod (2 - c.phase) >= 0", "mod_defined(c.phase)");
    crate::timed_world::world_with_mode(
        &document(&["x"], &[("step", &["phase", "x"])]),
        TIMED,
        &format!(
            "{DENSE}\
             function mod_defined using v(n: Int[0, 3]): Boolean pure {{ 6 mod (2 - n) >= 0 }}\n\
             pre Step using v on M::Call::step {{ self.phase < 2 and self.x >= 1 ms }}\n\
             post Stepped using v on M::Call::step {{ \
                 (pre(self.phase) = 0 implies self.phase = 1) and \
                 (pre(self.phase) = 1 implies self.phase = 2) and self.x = 0 ms }}\n\
             time invariant Tick when {{ {when} }} {{ self.x <= 1 ms }}\n\
             temporal Defined using tt over (c: M::Call) clock \"model-time\" on origin \
             {{ {body} }}\n"
        ),
        CheckMode::Kernel,
    )
}

/// FR-239-AC-5 (TC-710): over `Ticker`, `6 mod (2 - n)` is undefined at
/// `n = 2`, reached by `step` after delay 1 twice, and the state there is
/// quiescent, so the search is violated with an undefined evaluation of
/// cause `division-by-zero` at position 2, time stamp 2 and `x = 0`, keyed
/// by the model state alone. With the unconditional invariant that state is
/// a time-lock, and no behaviour diverges: `NoAdmittedBehaviour`, and the
/// time-lock-freedom item is refuted. Its first time-lock in canonical
/// order is the initial state itself, every continuation of which ends at
/// the local time-lock.
#[trace("TC-710", "FR-239-AC-5")]
#[test]
fn an_undefined_atom_refutes_only_where_time_diverges() {
    let counterexample = violated(claim(
        &ticker(false),
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    assert_eq!(operations(&counterexample), ["step", "step"]);
    assert_eq!(delays(&counterexample), [exact(1, 1), exact(1, 1)]);
    let CounterexampleKind::UndefinedEvaluation(undefined) = &counterexample.kind else {
        panic!(
            "expected an undefined evaluation, got {:?}",
            counterexample.kind
        );
    };
    assert_eq!(undefined.site.position, 2);
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    assert!(matches!(undefined.site.locus, UndefinedLocus::Atom(_)));
    assert_eq!(
        undefined.site.time,
        Some(Box::new(TimedPoint {
            stamp: exact(2, 1),
            clocks: vec![exact(0, 1)],
        }))
    );
    // The site's key names the model state; the step's post-state key
    // names it with its clocks.
    assert_ne!(
        undefined.site.state_key,
        counterexample.prefix[1].post_state
    );

    match claim(&ticker(true), ZoneCheckLimits::default(), &Cancel::new()) {
        ZoneCheckOutcome::Undecided { cause, .. } => {
            assert!(matches!(cause, ZoneUndecided::NoAdmittedBehaviour));
        }
        other => panic!("expected no admitted behaviour, got {other:?}"),
    }
    let locked = violated(time_lock_item(&ticker(true)));
    assert_eq!(locked.kind, CounterexampleKind::TimeLock);
    assert!(locked.prefix.is_empty());
    assert_eq!(locked.final_delay, Some(exact(0, 1)));
    assert!(matches!(
        time_lock_item(&ticker(false)),
        ZoneCheckOutcome::Holds { .. }
    ));
}

/// FR-240-AC-3 (TC-695): the strict-guard `Rpc` variant's
/// time-lock-freedom item is violated by a local time-lock, stem `send` at
/// 0 and final delay 3; the unmodified `Rpc` holds under `T = 3 ms` and
/// `T = 4 ms`. `Stall` is violated by a non-local time-lock, confirmed by a
/// fresh exploration from its point zone: the stem is empty and the least
/// delay reaches it. Two runs give equal counterexamples. A trap that holds
/// only part of a zone is found: in `Hold`, `go` leaves for a quiescent
/// state while `x <= 1`, and past 1 only `ping` loops, Zeno under `x <= 2`,
/// so the valuations `1 < x <= 2` are trapped, reached after the midpoint
/// delay 3/2.
#[trace("TC-695", "FR-240-AC-3")]
#[test]
fn time_locks_are_found_local_and_non_local() {
    let strict = rpc_variant(3, "> 3", ">", INFINITE, "");
    let locked = violated(time_lock_item(&strict));
    assert_eq!(locked.kind, CounterexampleKind::TimeLock);
    assert_eq!(operations(&locked), ["send"]);
    assert_eq!(delays(&locked), [exact(0, 1)]);
    assert_eq!(locked.final_delay, Some(exact(3, 1)));
    assert_eq!(violated(time_lock_item(&strict)), locked);
    for t in [3, 4] {
        assert!(
            matches!(time_lock_item(&rpc(t)), ZoneCheckOutcome::Holds { .. }),
            "T = {t}"
        );
    }

    let stall = stall();
    let trapped = violated(time_lock_item(&stall));
    assert_eq!(trapped.kind, CounterexampleKind::TimeLock);
    assert!(trapped.prefix.is_empty());
    assert_eq!(trapped.final_delay, Some(exact(0, 1)));
    assert_eq!(violated(time_lock_item(&stall)), trapped);
    // With `ping` resetting `x`, time diverges through it.
    assert!(matches!(
        time_lock_item(&stall_resetting()),
        ZoneCheckOutcome::Holds { .. }
    ));

    let hold = world(
        &document(&["x"], &[("go", &["phase"]), ("ping", &[])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.phase = 0 and self.x <= 1 ms }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
             pre Ping using v on M::Call::ping {{ self.phase = 0 and self.x > 1 ms }}\n\
             time invariant Hold when {{ self.phase = 0 }} {{ self.x <= 2 ms }}\n"
        ),
    );
    let partial = violated(time_lock_item(&hold));
    assert_eq!(partial.kind, CounterexampleKind::TimeLock);
    assert!(partial.prefix.is_empty());
    assert_eq!(partial.final_delay, Some(exact(3, 2)));
}

/// FR-236-AC-2 (TC-691): the strict-guard variant's time-lock
/// counterexample has one step, `send` with delay 0, `final_delay` 3,
/// `kind: TimeLock` and no lasso; a `Formula` counterexample has
/// `final_delay: None`.
#[trace("TC-691", "FR-236-AC-2")]
#[test]
fn a_time_lock_counterexample_carries_its_final_delay() {
    let locked = violated(time_lock_item(&rpc_variant(3, "> 3", ">", INFINITE, "")));
    assert_eq!(locked.kind, CounterexampleKind::TimeLock);
    assert_eq!(locked.prefix.len(), 1);
    assert_eq!(operations(&locked), ["send"]);
    assert_eq!(delays(&locked), [exact(0, 1)]);
    assert_eq!(locked.final_delay, Some(exact(3, 1)));
    assert_eq!(locked.lasso, None);
    assert_eq!(locked.over_binding, None);

    let formula = violated(claim(&rpc(3), ZoneCheckLimits::default(), &Cancel::new()));
    assert_eq!(formula.kind, CounterexampleKind::Formula);
    assert_eq!(formula.final_delay, None);
}

/// FR-232-AC-3's `Stall`: one object, clock `x` never reset,
/// `time invariant when true { x <= 1 ms }`, and `ping` with no guard that
/// changes no data field; the claim is `always holds(true)`.
pub(crate) fn stall() -> World {
    windowed(
        &["x"],
        &[("ping", &[])],
        "time invariant Stall when { true } { self.x <= 1 ms }\n",
        "always holds(true)",
    )
}

/// [`stall`] with `ping` resetting `x`.
pub(crate) fn stall_resetting() -> World {
    windowed(
        &["x"],
        &[("ping", &["x"])],
        "post Pinged using v on M::Call::ping { self.x = 0 ms }\n\
         time invariant Stall when { true } { self.x <= 1 ms }\n",
        "always holds(true)",
    )
}

/// The deadlock-freedom item over a quiescent state with no step: `go`
/// sets `retried`, after which nothing is enabled, and none intends the
/// state. With `go` guarded by `x <= 1 ms` and `work` enabled once
/// `retried` holds, the initial valuations past 1 are deadlocked only after
/// a delay, which no position names.
#[trace("TC-694")]
#[test]
fn a_quiescent_terminal_state_is_a_deadlock_over_time() {
    let counterexample = violated(deadlock(&world(
        &document(&["x"], &[("go", &["retried"])]),
        "",
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ not self.retried }}\n\
             post Gone using v on M::Call::go {{ self.retried }}\n"
        ),
    )));
    assert_eq!(counterexample.kind, CounterexampleKind::Deadlock);
    assert_eq!(operations(&counterexample), ["go"]);
    assert_eq!(delays(&counterexample), [exact(0, 1)]);

    let delayed = deadlock(&world(
        &document(&["x"], &[("go", &["retried"]), ("work", &[])]),
        "",
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ not self.retried and self.x <= 1 ms }}\n\
             post Gone using v on M::Call::go {{ self.retried }}\n\
             pre Work using v on M::Call::work {{ self.retried }}\n"
        ),
    ));
    match delayed {
        ZoneCheckOutcome::Undecided { cause, .. } => {
            assert!(matches!(cause, ZoneUndecided::DeadlockAfterDelay));
        }
        other => panic!("expected a deadlock after a delay, got {other:?}"),
    }
}

/// FR-239's aLU coverage never hides a deadlock from the deadlock-freedom
/// item. `a` enters phase 1 at `x = 0`, and `b` enters it at `x >= 2`;
/// `b`'s successor is covered by `a`'s and never judged. Where `go` leaves
/// phase 1 only while `x <= 1`, the covered valuations are deadlocked, but
/// so are the stored node's after a delay, and the item is not proved. Where
/// `go` has no upper bound, no valuation of phase 1 is deadlocked, covered
/// or stored, and the item holds. A quiescent zone is closed under delay
/// and every guard is a bound on one clock, so the enabling zones cover a
/// stored quiescent zone only when one is the universe, which then covers
/// every valuation of that model state.
#[trace("TC-694")]
#[test]
fn a_covered_successor_hides_no_deadlock() {
    let entered = |go: &str| {
        deadlock(&world(
            &document(
                &["x"],
                &[
                    ("a", &["phase", "x"]),
                    ("b", &["phase"]),
                    ("go", &["phase"]),
                    ("rest", &[]),
                ],
            ),
            "",
            &format!(
                "{DENSE}\
                 pre A using v on M::Call::a {{ self.phase = 0 }}\n\
                 post Entered using v on M::Call::a {{ self.phase = 1 and self.x = 0 ms }}\n\
                 pre B using v on M::Call::b {{ self.phase = 0 and self.x >= 2 ms }}\n\
                 post Late using v on M::Call::b {{ self.phase = 1 }}\n\
                 pre Go using v on M::Call::go {{ self.phase = 1 and self.x {go} }}\n\
                 post Gone using v on M::Call::go {{ self.phase = 2 }}\n\
                 pre Rest using v on M::Call::rest {{ self.phase = 2 }}\n"
            ),
        ))
    };
    match entered("<= 1 ms") {
        ZoneCheckOutcome::Undecided { cause, .. } => {
            assert!(matches!(cause, ZoneUndecided::DeadlockAfterDelay));
        }
        other => panic!("expected the item not proved, got {other:?}"),
    }
    let certificate = proved(entered(">= 0 ms"));
    let covering = certificate
        .edges
        .iter()
        .filter(|edge| edge.from == 0)
        .map(|edge| edge.to)
        .collect::<Vec<_>>();
    // `a` and `b` both lead to the one stored phase-1 node.
    assert_eq!(covering.len(), 2);
    assert_eq!(covering[0], covering[1]);
}

/// FR-239 "Admitted behaviour" over the `Lock` model: `go` moves `A` (`0`)
/// to `B` (`1`), `x <= 1 ms` while in `B`, and `ping`, enabled in `B`,
/// changes nothing. `always holds(c.phase = 0)` fails only in `B`, where
/// every behaviour is Zeno: the violation is kept as a `locked` node and
/// the claim holds. When `ping` resets `x`, `B` diverges and the claim is
/// refuted by `go` after delay 0.
#[trace("TC-694")]
#[test]
fn a_violation_on_time_locked_states_holds_vacuously() {
    let lock = |ping_resets: bool| {
        let (modifies, post): (&[&str], &str) = if ping_resets {
            (
                &["x"],
                "post Pinged using v on M::Call::ping { self.x = 0 ms }\n",
            )
        } else {
            (&[], "")
        };
        world(
            &document(&["x"], &[("go", &["phase"]), ("ping", modifies)]),
            INFINITE,
            &format!(
                "{DENSE}\
                 pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
                 post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
                 pre Ping using v on M::Call::ping {{ self.phase = 1 }}\n{post}\
                 time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
                 temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
                 {{ always holds(c.phase = 0) }}\n"
            ),
        )
    };
    let ZoneCheckOutcome::Holds { certificate, .. } =
        claim(&lock(false), ZoneCheckLimits::default(), &Cancel::new())
    else {
        panic!("the claim holds vacuously in B");
    };
    assert_eq!(
        certificate.nodes.iter().filter(|node| node.locked).count(),
        1
    );
    assert_edges_cover(&lock(false), &certificate);

    let counterexample = violated(claim(
        &lock(true),
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    assert_eq!(operations(&counterexample), ["go"]);
    assert_eq!(delays(&counterexample), [exact(0, 1)]);
}

/// FR-239 "Vacuity" under a tick source (FR-231 "Digital time"): with the
/// tick operation never enabled and `work` enabled forever, no behaviour
/// takes a tick, so none diverges and the claim is `NoAdmittedBehaviour`;
/// with the tick enabled the claim holds.
#[trace("TC-694")]
#[test]
fn a_tick_source_admits_only_behaviours_that_tick() {
    let ticks = |enabled: bool| {
        world(
            &document(&[], &[("work", &[]), ("tick", &[])]),
            INFINITE,
            &format!(
                "dimension Time;\nunit s : Time = rational(1, 1);\n\
                 unit ms : Time = rational(1, 1000) * s;\n\
                 time M tick M::Call::tick period 5 ms unit ms;\n\
                 pre Tick using v on M::Call::tick {{ {enabled} }}\n\
                 temporal Quiet using inf over (c: M::Call) clock \"model-steps\" on origin \
                 {{ always holds(not c.retried) }}\n"
            ),
        )
    };
    match claim(&ticks(false), ZoneCheckLimits::default(), &Cancel::new()) {
        ZoneCheckOutcome::Undecided { cause, .. } => {
            assert!(matches!(cause, ZoneUndecided::NoAdmittedBehaviour));
        }
        other => panic!("expected no admitted behaviour, got {other:?}"),
    }
    let ticking = ticks(true);
    assert_edges_cover(
        &ticking,
        &proved(claim(&ticking, ZoneCheckLimits::default(), &Cancel::new())),
    );
}

/// FR-241: a counterexample ends at a valuation with a time-divergent
/// continuation. `go` (`x > 2 ms`) moves `A` to `B`, where `x <= 4 ms`, and
/// `ping` (`x < 3 ms`) leaves `B` for the quiescent `C`. `B` violates
/// `always holds(c.phase = 0)`; entered at `x = 3` it is time-locked, so the
/// counterexample takes `go` after `5/2`, from where `ping` escapes.
#[trace("TC-696")]
#[test]
fn a_counterexample_ends_where_time_can_diverge() {
    let counterexample = violated(claim(
        &world(
            &document(&["x"], &[("go", &["phase"]), ("ping", &["phase"])]),
            INFINITE,
            &format!(
                "{DENSE}\
                 pre Go using v on M::Call::go {{ self.phase = 0 and self.x > 2 ms }}\n\
                 post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
                 pre Ping using v on M::Call::ping {{ self.phase = 1 and self.x < 3 ms }}\n\
                 post Pinged using v on M::Call::ping {{ self.phase = 2 }}\n\
                 time invariant InB when {{ self.phase = 1 }} {{ self.x <= 4 ms }}\n\
                 temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
                 {{ always holds(c.phase = 0) }}\n"
            ),
        ),
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    assert_eq!(operations(&counterexample), ["go"]);
    assert_eq!(delays(&counterexample), [exact(5, 2)]);
}

/// FR-239's budgets bound the divergence checks with the search (SR-1599001
/// FND-009): over the `Lock` model, whose claim holds vacuously after a
/// divergence check of `B`, a `max_symbolic_states` that the search alone
/// fits stops once the checks' states are charged with it.
#[trace("TC-694")]
#[test]
fn a_tight_budget_stops_a_divergence_check() {
    let lock = world(
        &document(&["x"], &[("go", &["phase"]), ("ping", &[])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
             pre Ping using v on M::Call::ping {{ self.phase = 1 }}\n\
             time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
             temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(c.phase = 0) }}\n"
        ),
    );
    let ZoneCheckOutcome::Holds { certificate, .. } =
        claim(&lock, ZoneCheckLimits::default(), &Cancel::new())
    else {
        panic!("the claim holds vacuously in B");
    };
    let searched = u64::try_from(certificate.nodes.len()).expect("a small graph");
    let limits = ZoneCheckLimits {
        max_symbolic_states: searched,
        ..ZoneCheckLimits::default()
    };
    let ZoneCheckOutcome::Stopped { cause, .. } = claim(&lock, limits, &Cancel::new()) else {
        panic!("the divergence check exceeds the budget");
    };
    assert_eq!(
        cause,
        ZoneStop::LimitReached(ZoneCheckLimit::MaxSymbolicStates(searched))
    );
}

/// The `Lock` model of FR-244-AC-4: `go` moves `A` (`0`) to `B` (`1`) with
/// no guard, `x <= 1 ms` while in `B`, and `ping`, enabled in `B`, changes
/// no data field; the claim is `always holds(c.phase = 0)`.
pub(crate) fn lock() -> World {
    world(
        &document(&["x"], &[("go", &["phase"]), ("ping", &[])]),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 }}\n\
             pre Ping using v on M::Call::ping {{ self.phase = 1 }}\n\
             time invariant Locked when {{ self.phase = 1 }} {{ self.x <= 1 ms }}\n\
             temporal StaysA using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(c.phase = 0) }}\n"
        ),
    )
}

/// The certificate of a `Holds` outcome.
pub(crate) fn proved(outcome: Outcome) -> Certificate {
    match outcome {
        ZoneCheckOutcome::Holds { certificate, .. } => *certificate,
        other => panic!("expected a proof, got {other:?}"),
    }
}

/// The operation an edge's transition names.
fn operation(certificate: &Certificate, edge: usize) -> &'static str {
    let Some(transition) = &certificate.edges[edge].transition else {
        return "stutter";
    };
    let operation = transition.operation();
    [
        "send", "reply", "timeout", "reset", "go", "ping", "tock", "back", "tick", "work", "alpha",
    ]
    .into_iter()
    .find(|name| operation.contains(&format!("Call/{name}\"")))
    .unwrap_or("?")
}

/// FR-244's certificate of a proof of an item over [`SUBJECT`].
pub(crate) type Certificate = ZoneCertificate<ItemObligation<&'static str>>;

/// FR-245's check of `certificate` against `world`'s subject, for the item
/// its obligation names: the first clause, or a derived item.
pub(crate) fn check(
    world: &World,
    certificate: &Certificate,
    limits: CertificateCheckLimits,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<ItemObligation<&'static str>>> {
    check_over(world, world.request(), certificate, limits)
}

/// [`check`] of `world`'s item over the subject `simulation` admits.
pub(crate) fn check_over(
    world: &World,
    simulation: fsl_eval::simulation::model::ModelSimulationRequest<'_>,
    certificate: &Certificate,
    limits: CertificateCheckLimits,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<ItemObligation<&'static str>>> {
    let node = &world.package.graph().temporal_clauses()[0];
    let item = match certificate.obligation.kind {
        ObligationKind::DeadlockFreedom => CertifiedItem::DeadlockFreedom,
        ObligationKind::TimeLockFreedom => CertifiedItem::TimeLockFreedom,
        _ => CertifiedItem::Clause {
            claim: fsl_replay::node_occurrence(node),
        },
    };
    check_zone_certificate(
        ZoneCertificateRequest {
            subject: fsl_replay::checked_subject(&simulation, Vec::new())
                .expect("the zone subject names its package"),
            model: "M",
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item,
        },
        &certificate.obligation,
        certificate,
        limits,
        &Cancel::new(),
    )
}

/// FR-244 "Reachability part", checked by the core (FR-245): every edge's
/// successor is covered by its target, and the certificate is accepted.
pub(crate) fn assert_edges_cover(world: &World, certificate: &Certificate) {
    assert!(matches!(
        check(world, certificate, CertificateCheckLimits::default()),
        Ok(ZoneCertificateVerdict::Accepted)
    ));
}

/// Part of FR-244-AC-1 (TC-699): `NoLateReply` over `Rpc` with `T = 4 ms`
/// is proved with a certificate naming the claim's obligation, with a
/// reachability part in which every edge's target zone covers its
/// successor, and an `admitted` path from the initial node to the
/// quiescent `Idle` node; it has no components. FR-245 accepts it in
/// `crate::zone_certificate::the_search_certificates_are_accepted`.
#[trace("TC-699", "FR-244-AC-1")]
#[test]
fn a_safety_proof_carries_a_reachability_certificate() {
    let four = rpc(4);
    let certificate = proved(claim(&four, ZoneCheckLimits::default(), &Cancel::new()));
    assert_eq!(certificate.obligation.subject, SUBJECT);
    assert_eq!(
        certificate.obligation.kind,
        ObligationKind::Authored(claim_occurrence(&four))
    );
    assert_eq!(certificate.initials, [0]);
    assert_eq!(certificate.lu_bounds.lower.len(), 1);
    assert!(certificate.nodes.len() > 1);
    assert!(certificate.components.is_none());
    // Edges by source in discovery order.
    assert!(certificate
        .edges
        .windows(2)
        .all(|pair| pair[0].from <= pair[1].from));
    assert_edges_cover(&four, &certificate);
    // `Idle`, the initial state with no invariant, is quiescent.
    let admitted = certificate.admitted.as_ref().unwrap();
    assert_eq!(admitted.start, 0);
    assert!(admitted.path.is_empty());
    assert_eq!(admitted.target, DivergentTarget::Quiescent(0));
    assert_eq!(
        certificate,
        proved(claim(&four, ZoneCheckLimits::default(), &Cancel::new()))
    );

    let deadlock_free = proved(deadlock(&four));
    assert_eq!(
        deadlock_free.obligation.kind,
        ObligationKind::DeadlockFreedom
    );
    assert_edges_cover(&four, &deadlock_free);
}

/// FR-244-AC-4: over `Lock`, `always holds(c.phase = A)` is proved, and its
/// certificate lists the node `(B, x <= 1)` marked `locked`. Its `ping`
/// edges stay in locked `B` nodes, so they reach no quiescent node; and
/// every node they reach bounds `x` by 1, which no edge among them resets,
/// so no cycle there has positive total delay on repetition. The
/// `admitted` witness is the quiescent initial node `A` and enters no
/// locked node.
#[trace("TC-699", "FR-244-AC-4")]
#[test]
fn a_locked_node_is_listed_with_its_edges() {
    let world = lock();
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_edges_cover(&world, &certificate);
    let locked: Vec<usize> = (0..certificate.nodes.len())
        .filter(|&node| certificate.nodes[node].locked)
        .collect();
    let [b] = locked.as_slice() else {
        panic!("one locked node: {locked:?}");
    };
    // `x <= 1` in scaled units: the upper bound of `x` is the scale.
    let one = Ok(Some((certificate.scale.clone(), false)));
    assert_eq!(certificate.nodes[*b].zone.bound(1, 0), one);
    // Everything `B` reaches.
    let mut reached = vec![*b];
    let mut at = 0;
    while let Some(&node) = reached.get(at) {
        at += 1;
        for edge in certificate.edges.iter().filter(|edge| edge.from == node) {
            assert_eq!(
                operation(&certificate, edge_index(&certificate, edge)),
                "ping"
            );
            if !reached.contains(&edge.to) {
                reached.push(edge.to);
            }
        }
    }
    for &node in &reached {
        let node = &certificate.nodes[node];
        assert!(node.locked);
        assert_eq!(node.zone.bound(1, 0), one);
    }
    assert_eq!(
        certificate.admitted.as_ref().unwrap().target,
        DivergentTarget::Quiescent(0)
    );
    assert!(certificate
        .admitted
        .as_ref()
        .unwrap()
        .path
        .iter()
        .all(|&edge| !certificate.nodes[certificate.edges[edge].to].locked));
}

fn edge_index(certificate: &Certificate, edge: &CertEdge) -> usize {
    certificate
        .edges
        .iter()
        .position(|other| other == edge)
        .expect("a listed edge")
}

/// The witness's cycle, checked to close at the path's end.
fn witness_cycle(certificate: &Certificate) -> Vec<&'static str> {
    let admitted = certificate.admitted.as_ref().unwrap();
    let DivergentTarget::Cycle(cycle) = &admitted.target else {
        panic!("a cycle witness: {admitted:?}");
    };
    assert!(!cycle.is_empty());
    let end = admitted
        .path
        .last()
        .map_or(admitted.start, |&edge| certificate.edges[edge].to);
    assert_eq!(certificate.edges[cycle[0]].from, end);
    assert_eq!(certificate.edges[*cycle.last().expect("an edge")].to, end);
    for pair in cycle.windows(2) {
        assert_eq!(
            certificate.edges[pair[0]].to,
            certificate.edges[pair[1]].from
        );
    }
    cycle
        .iter()
        .map(|&edge| operation(certificate, edge))
        .collect()
}

/// A claim that holds over `body`'s model, with clocks `clocks` and
/// operations `operations`.
pub(crate) fn quiet(
    clocks: &[&str],
    operations: &[(&str, &[&str])],
    profile: &str,
    time: &str,
    body: &str,
) -> World {
    world(
        &document(clocks, operations),
        INFINITE,
        &format!(
            "{time}{body}{profile}\
             temporal Quiet using inf over (c: M::Call) clock \"model-steps\" on origin \
             {{ always holds(not c.retried) }}\n"
        ),
    )
}

/// FR-244 "Admitted part" with no quiescent state: `x <= 1 ms` always holds
/// as an invariant and `ping`, which needs `x >= 1 ms`, resets `x`, so time
/// diverges only around the `ping` loop. The certificate's `admitted` part
/// is a cycle of its own `ping` edges, closed at the path's end.
#[trace("TC-699")]
#[test]
fn a_proof_with_no_quiescent_state_is_admitted_by_a_cycle() {
    let heartbeat = quiet(
        &["x"],
        &[("ping", &["x"])],
        "",
        DENSE,
        "pre Ping using v on M::Call::ping { self.x >= 1 ms }\n\
         post Pinged using v on M::Call::ping { self.x = 0 ms }\n\
         time invariant Beat when { true } { self.x <= 1 ms }\n",
    );
    let certificate = proved(claim(
        &heartbeat,
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    assert_edges_cover(&heartbeat, &certificate);
    assert!(witness_cycle(&certificate).iter().all(|op| *op == "ping"));
}

/// SR-1627001 FND-001: in phase 0, `x <= 1 ms` with `x` never reset there
/// and a no-op `ping`, a Zeno loop; `go` to phase 1, where `tock` after
/// `x >= 1 ms` resets `x` and returns, a divergent loop. Neither phase is
/// quiescent. The witness is the divergent `go`/`tock` cycle, never the
/// `ping` loop alone.
#[trace("TC-699")]
#[test]
fn a_zeno_loop_is_never_the_admitted_witness() {
    let world = quiet(
        &["x"],
        &[("ping", &[]), ("go", &["phase"]), ("tock", &["phase", "x"])],
        "",
        DENSE,
        "pre Ping using v on M::Call::ping { self.phase = 0 }\n\
         pre Go using v on M::Call::go { self.phase = 0 }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         pre Tock using v on M::Call::tock { self.phase = 1 and self.x >= 1 ms }\n\
         post Tocked using v on M::Call::tock { self.phase = 0 and self.x = 0 ms }\n\
         time invariant Bounded when { true } { self.x <= 1 ms }\n",
    );
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_edges_cover(&world, &certificate);
    let cycle = witness_cycle(&certificate);
    assert!(
        cycle.contains(&"go") && cycle.contains(&"tock"),
        "{cycle:?}"
    );
}

/// SR-1627001 FND-002: phase 0 admits no delay (`x <= 0 ms`) and has a
/// zero-delay `ping` self-loop; `go` moves to phase 1, which bounds `x` by
/// 2 ms, and `back`, after `x >= 1 ms`, resets `x` and returns. No state is
/// quiescent, and the claim holds, admitted by the divergent `go`/`back`
/// cycle, never by the Zeno `ping` loop.
#[trace("TC-699")]
#[test]
fn an_urgent_zero_delay_loop_does_not_hide_the_divergent_one() {
    let world = quiet(
        &["x"],
        &[("ping", &[]), ("go", &["phase"]), ("back", &["phase", "x"])],
        "",
        DENSE,
        "pre Ping using v on M::Call::ping { self.phase = 0 }\n\
         pre Go using v on M::Call::go { self.phase = 0 }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         pre Back using v on M::Call::back { self.phase = 1 and self.x >= 1 ms }\n\
         post Returned using v on M::Call::back { self.phase = 0 and self.x = 0 ms }\n\
         time invariant Urgent when { self.phase = 0 } { self.x <= 0 ms }\n\
         time invariant Bounded when { self.phase = 1 } { self.x <= 2 ms }\n",
    );
    let certificate = proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    assert_edges_cover(&world, &certificate);
    let cycle = witness_cycle(&certificate);
    assert!(
        cycle.contains(&"go") && cycle.contains(&"back"),
        "{cycle:?}"
    );
    assert!(!cycle.contains(&"ping"), "{cycle:?}");
}

/// SR-1627001 FND-003 and FND-008: under a tick source, phase 0 enables
/// `alpha`, which changes nothing, and `go` to phase 1, and phase 1
/// enables only `tick`, back to phase 0. Staying in phase 0 never ticks,
/// so the witness is the cycle `go`, `tick`, which leaves its start by the
/// tick edge's own state change. The claim and the deadlock-freedom item
/// are both proved, each admitted by that cycle.
#[trace("TC-699")]
#[test]
fn a_tick_source_admits_by_a_tick() {
    let world = quiet(
        &[],
        &[("alpha", &[]), ("go", &["phase"]), ("tick", &["phase"])],
        "",
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M tick M::Call::tick period 5 ms unit ms;\n",
        "pre Alpha using v on M::Call::alpha { self.phase = 0 }\n\
         pre Go using v on M::Call::go { self.phase = 0 }\n\
         post Gone using v on M::Call::go { self.phase = 1 }\n\
         pre Tick using v on M::Call::tick { self.phase = 1 }\n\
         post Ticked using v on M::Call::tick { self.phase = 0 }\n",
    );
    for certificate in [
        proved(claim(&world, ZoneCheckLimits::default(), &Cancel::new())),
        proved(deadlock(&world)),
    ] {
        assert_edges_cover(&world, &certificate);
        let admitted = certificate.admitted.as_ref().unwrap();
        assert!(
            !matches!(admitted.target, DivergentTarget::Quiescent(_)),
            "a tick source has no quiescent witness: {admitted:?}"
        );
        let cycle = witness_cycle(&certificate);
        assert!(
            cycle.contains(&"tick") && cycle.contains(&"go"),
            "{cycle:?}"
        );
    }
}

/// FR-244: a certificate names its item's obligation, so a request whose
/// obligation is not its item's is refused: a clause with
/// `deadlock-freedom`, the deadlock-freedom item with a claim's.
#[trace("TC-699")]
#[test]
fn a_request_obligation_must_be_its_items() {
    let world = rpc(4);
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let node = &world.package.graph().temporal_clauses()[0];
    let letters = system.clause_letters(node).expect("letters");
    let refused = check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: SUBJECT,
                kind: ObligationKind::DeadlockFreedom,
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &Cancel::new(),
    );
    assert!(matches!(refused, Err(ZoneCheckRefusal::ObligationMismatch)));
    let refused = check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::DeadlockFreedom,
            obligation: ItemObligation {
                subject: SUBJECT,
                kind: ObligationKind::Authored(claim_occurrence(&world)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &Cancel::new(),
    );
    assert!(matches!(refused, Err(ZoneCheckRefusal::ObligationMismatch)));
}

/// `body` as the clause `W` under the timed profile, read over model time
/// on origin, over a model with clocks `clocks` and `operations` whose
/// constraints are `model`.
pub(crate) fn windowed(
    clocks: &[&str],
    operations: &[(&str, &[&str])],
    model: &str,
    body: &str,
) -> World {
    windowed_under(DENSE, clocks, operations, model, body)
}

/// [`windowed`] under the time units and source `time`.
fn windowed_under(
    time: &str,
    clocks: &[&str],
    operations: &[(&str, &[&str])],
    model: &str,
    body: &str,
) -> World {
    world(
        &document(clocks, operations),
        TIMED,
        &format!(
            "{time}{model}\
             temporal W using tt over (c: M::Call) clock \"model-time\" on origin {{ {body} }}\n"
        ),
    )
}

/// The first clause of `world` put to EN-6, refused or decided.
pub(crate) fn request(world: &World) -> Result<Outcome, ZoneCheckRefusal> {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let node = &world.package.graph().temporal_clauses()[0];
    let letters = system.clause_letters(node).expect("letters");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: SUBJECT,
                kind: ObligationKind::Authored(claim_occurrence(world)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &Cancel::new(),
    )
}

/// `go` sets `retried` at exactly `at` ms, after which nothing happens.
pub(crate) fn retried_at(at: &str) -> World {
    retried_at_with(at, "eventually[2 ms, 2 ms] holds(c.retried)")
}

/// [`retried_at`] with `body` as its clause.
fn retried_at_with(at: &str, body: &str) -> World {
    windowed(
        &["x"],
        &[("go", &["phase", "retried"])],
        &format!(
            "pre Go using v on M::Call::go {{ self.phase = 0 and self.x >= {at} }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 and self.retried }}\n\
             time invariant Wait when {{ self.phase = 0 }} {{ self.x <= {at} }}\n"
        ),
        body,
    )
}

/// FR-242-AC-2: `eventually[2 ms, 2 ms] holds(q)` on origin translates
/// with a horizon clock. Over a model where `q` first holds at exactly 2 ms
/// EN-6 proves it, with automaton states counted; where `q` first holds at
/// 5/2 ms it is violated, at the step that passes the window.
#[trace("TC-697", "FR-242-AC-2")]
#[test]
fn a_punctual_window_is_decided_by_a_horizon_clock() {
    let punctual = retried_at("2 ms");
    match claim(&punctual, ZoneCheckLimits::default(), &Cancel::new()) {
        ZoneCheckOutcome::Holds { stats, certificate } => {
            assert!(stats.automaton_states > 0);
            // The core rebuilds the window automaton and accepts the proof
            // (FR-245).
            assert_edges_cover(&punctual, &certificate);
        }
        other => panic!("expected a proof, got {other:?}"),
    }
    let late = violated(claim(
        &retried_at("rational(5, 2) ms"),
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    assert_eq!(late.kind, CounterexampleKind::Formula);
    assert_eq!(operations(&late), ["go"]);
    assert_eq!(delays(&late), [exact(5, 2)]);
}

/// FR-240's divergence check must not retain the TT-2 horizon clock: the
/// 200 ms window still produces a checked proof.
#[trace("TC-697", "FR-242-AC-2", "FR-240-AC-1")]
#[test]
fn timed_within_200_preserves_divergence_certificate_and_zone_count() {
    timed_horizon_proof("200", 206)
}

/// The adjacent 201 ms horizon takes the same number of model zones.
#[trace("TC-697", "FR-242-AC-2", "FR-240-AC-1")]
#[test]
fn timed_within_201_preserves_divergence_certificate_and_zone_count() {
    timed_horizon_proof("201", 207)
}

fn timed_horizon_proof(horizon: &str, expected_divergence_states: u64) {
    let world = retried_at_with(
        &format!("{horizon} ms"),
        &format!("eventually[{horizon} ms, {horizon} ms] holds(c.retried)"),
    );
    match claim(&world, ZoneCheckLimits::default(), &Cancel::new()) {
        ZoneCheckOutcome::Holds { stats, certificate } => {
            assert_eq!(stats.symbolic_states, 2, "model zone count at {horizon} ms");
            assert_eq!(
                stats.divergence_states, expected_divergence_states,
                "divergence zone count at {horizon} ms"
            );
            assert_edges_cover(&world, &certificate);
        }
        other => panic!("expected a proof for {horizon} ms, got {other:?}"),
    }
}

/// Model letters that read every false `holds` atom as a window aggregate
/// short of data (ADR-024 WA-4), as no TT-2 clause can author today.
struct ShortOfData<'a>(&'a dyn ModelLetters);

impl ModelLetters for ShortOfData<'_> {
    fn atom(
        &self,
        atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        Ok(match self.0.atom(atom, instance, state, meter)? {
            AtomReading::False => AtomReading::Undefined(short_of_data()),
            reading => reading,
        })
    }

    fn activation(
        &self,
        instance: &ModelInstance,
        state: &ModelSimState,
        meter: &mut Meter,
    ) -> Result<AtomReading, AtomStop> {
        self.0.activation(instance, state, meter)
    }

    fn activation_reads(&self) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        self.0.activation_reads()
    }

    fn reads(&self, atom: FormulaNodeId) -> Result<BTreeSet<SymbolicLocation>, FootprintRefusal> {
        self.0.reads(atom)
    }
}

fn short_of_data() -> UndefinedCause {
    UndefinedCause::InsufficientData(InsufficientData {
        count: 0,
        min_count: 1,
    })
}

/// Part of FR-242-AC-2 (TC-697): a window that read short of data is not
/// proved. Where every false reading of `retried` is instead a window
/// short of data, the evaluator reports `eventually[2 ms, 2 ms]` over
/// `retried` first holding at 5/2 ms `InsufficientData`, and EN-6 leaves
/// the claim undecided with that cause, never `Holds`. Not covered: an
/// authored aggregate atom, which no TT-2 clause has yet.
#[trace("TC-697")]
#[test]
fn a_window_short_of_data_is_insufficient_data_not_holds() {
    let world = retried_at("rational(5, 2) ms");
    let unrolled = Unrolled {
        stamps: vec![exact(0, 1), exact(5, 2)],
        p: Vec::new(),
        q: vec![false, true],
        odd: vec![Some(short_of_data()), None],
    };
    let node = &world.package.graph().temporal_clauses()[0];
    let clause = node.clause().evaluator_view();
    let trace = TimedTrace::new(unrolled.stamps.clone()).expect("a timed trace");
    let mut meter = Meter::new(world.system().meter_limits());
    let reference = evaluate_timed_at(
        &clause,
        &trace,
        TemporalPosition::new(0),
        &mut Lasso {
            unrolled: &unrolled,
            p: None,
        },
        &mut meter,
    )
    .expect("the evaluator reads the trace");
    assert!(
        matches!(reference, TemporalOutcome::InsufficientData(_)),
        "{reference:?}"
    );

    match short_of_data_claim(&world) {
        ZoneCheckOutcome::Undecided {
            cause: ZoneUndecided::InsufficientData(_),
            ..
        } => {}
        other => panic!("expected InsufficientData, got {other:?}"),
    }
}

/// The first clause of `world` put to EN-6 over [`ShortOfData`] letters.
pub(crate) fn short_of_data_claim(world: &World) -> Outcome {
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let node = &world.package.graph().temporal_clauses()[0];
    let letters = system.clause_letters(node).expect("letters");
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &ShortOfData(&letters),
            },
            obligation: ItemObligation {
                subject: SUBJECT,
                kind: ObligationKind::Authored(claim_occurrence(world)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &Cancel::new(),
    )
    .expect("EN-6 takes the claim")
}

/// FR-242-AC-3: over ADR-026 §11's `Rpc` (TC-697's fixture), `always
/// holds(not c.late)` under the timed profile is TT-1: with `T = 3 ms` and
/// `T = 4 ms` it builds no automaton and decides on discrete states, with
/// zero automaton states counted.
#[trace("TC-697", "FR-242-AC-3")]
#[test]
fn a_timed_invariant_builds_no_automaton() {
    for t in [3, 4] {
        let timed = rpc_claim(
            t,
            TIMED,
            "temporal NoLateReply using tt over (c: M::Call) clock \"model-time\" on origin \
             { always holds(not c.late) }\n",
        );
        let stats = match claim(&timed, ZoneCheckLimits::default(), &Cancel::new()) {
            ZoneCheckOutcome::Holds { stats, certificate } => {
                assert!(certificate
                    .nodes
                    .iter()
                    .all(|node| node.automaton_state == 0));
                assert_edges_cover(&timed, &certificate);
                stats
            }
            ZoneCheckOutcome::Violated { stats, .. } => stats,
            other => panic!("expected a decision, got {other:?}"),
        };
        assert_eq!(stats.automaton_states, 0, "T = {t}");
    }
    // As under infinite-trace (FR-239-AC-1): proved at 4, refuted at 3.
    let four = rpc_claim(
        4,
        TIMED,
        "temporal NoLateReply using tt over (c: M::Call) clock \"model-time\" on origin \
         { always holds(not c.late) }\n",
    );
    assert!(matches!(
        claim(&four, ZoneCheckLimits::default(), &Cancel::new()),
        ZoneCheckOutcome::Holds { .. }
    ));
}

/// A model whose `go`, guarded `x >= 1 ms`, sets `late` for good, forced by
/// `x <= {deadline} ms` at phase 0, under the TT-2 claim `body`.
fn going_late(deadline: u32, body: &str) -> World {
    windowed(
        &["x"],
        &[("go", &["phase", "late"])],
        &format!(
            "pre Go using v on M::Call::go {{ self.phase = 0 and self.x >= 1 ms }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 and self.late }}\n\
             time invariant Hurry when {{ self.phase = 0 }} {{ self.x <= {deadline} ms }}\n"
        ),
        body,
    )
}

/// FR-242: a TT-2 window that nests an interval operator under another is
/// read by the timed claim automaton, one clock per operator. With `go`
/// forced by 2 ms, `eventually[0 ms, 3 ms] always[0 ms, 1 ms]
/// holds(c.late)` holds; with it allowed until 4 ms, `go` after 7/2 ms
/// refutes it, and the counterexample replays. A punctual interval the
/// negation starts at many positions is refused.
#[trace("TC-697")]
#[test]
fn a_nested_window_is_read_by_the_timed_claim_automaton() {
    let body = "eventually[0 ms, 3 ms] always[0 ms, 1 ms] holds(c.late)";
    let early = going_late(2, body);
    assert!(matches!(
        claim(&early, ZoneCheckLimits::default(), &Cancel::new()),
        ZoneCheckOutcome::Holds { .. }
    ));
    let late = going_late(4, body);
    let counterexample = violated(claim(&late, ZoneCheckLimits::default(), &Cancel::new()));
    let settlement = crate::zone_replay::replay(&late, &counterexample).expect("replays");
    assert!(
        crate::zone_replay::reproduced(&settlement),
        "{settlement:?}"
    );
    let punctual = going_late(2, "eventually[0 ms, 3 ms] always[1 ms, 1 ms] holds(c.late)");
    assert!(matches!(
        request(&punctual),
        Err(ZoneCheckRefusal::UnsupportedForm)
    ));
}

/// FR-242: a claim needing more automaton clocks than the construction
/// builds (`[32 ms, 33 ms]` started at many positions takes 130) is no
/// form EN-6 decides, and the FR-245 checker refuses it alike, as an
/// unsupported item.
#[trace("TC-697")]
#[test]
fn a_claim_past_the_clock_limit_is_refused_alike() {
    let wide = going_late(2, "eventually always[32 ms, 33 ms] holds(c.late)");
    assert!(matches!(
        request(&wide),
        Err(ZoneCheckRefusal::UnsupportedForm)
    ));
    // A certificate of another claim, renamed to the wide claim's
    // obligation so that the checker rebuilds its automaton.
    let mut certificate = proved(claim(
        &going_late(2, "eventually always holds(c.late)"),
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    certificate.obligation = ItemObligation {
        subject: SUBJECT,
        kind: ObligationKind::Authored(claim_occurrence(&wide)),
        reductions: fsl_route::reductions::ObligationReductions::default(),
    };
    let checked = check(&wide, &certificate, CertificateCheckLimits::default());
    assert!(
        matches!(checked, Err(ZoneCertificateRefusal::UnsupportedItem)),
        "{checked:?}"
    );
}

/// [`going_late`] with a free `ping` that changes nothing.
fn going_late_with_pings(deadline: u32, body: &str) -> World {
    windowed(
        &["x"],
        &[("go", &["phase", "late"]), ("ping", &[])],
        &format!(
            "pre Go using v on M::Call::go {{ self.phase = 0 and self.x >= 1 ms }}\n\
             post Gone using v on M::Call::go {{ self.phase = 1 and self.late }}\n\
             time invariant Hurry when {{ self.phase = 0 }} {{ self.x <= {deadline} ms }}\n"
        ),
        body,
    )
}

/// the requirement's bounded copies on the zone product: the negation of
/// `eventually[0 ms, 1 ms] always[1 ms, 2 ms] holds(c.late)` starts
/// `eventually[1 ms, 2 ms]` at every position in its first millisecond,
/// read by blocks of two clocks each. With `go` forced by 2 ms and nothing
/// else, it holds, and the core accepts the certificate, rebuilding the
/// blocks; with a free `ping` and `go` allowed until 4 ms, a `ping` before
/// `go` within `[1 ms, 2 ms]` refutes it, and the counterexample replays.
#[trace("TC-697")]
#[test]
fn a_repeated_interval_is_read_by_bounded_copies() {
    let body = "eventually[0 ms, 1 ms] always[1 ms, 2 ms] holds(c.late)";
    let early = going_late(2, body);
    let certificate = proved(claim(&early, ZoneCheckLimits::default(), &Cancel::new()));
    assert!(matches!(
        check(&early, &certificate, CertificateCheckLimits::default()),
        Ok(ZoneCertificateVerdict::Accepted)
    ));
    let pinged = going_late_with_pings(4, body);
    let counterexample = violated(claim(&pinged, ZoneCheckLimits::default(), &Cancel::new()));
    let settlement = crate::zone_replay::replay(&pinged, &counterexample).expect("replays");
    assert!(
        crate::zone_replay::reproduced(&settlement),
        "{settlement:?}"
    );
}

/// A deterministic stream of pseudo-random numbers (xorshift64).
struct Stream(u64);

impl Stream {
    fn below(&mut self, bound: u64) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0 % bound
    }
}

/// A timed lasso unrolled past every window: each position's stamp, in
/// quarters of a ms, its `p` and `q`, and what an odd reading of `q` there
/// gives: an undefined value or a window short of data.
struct Unrolled {
    stamps: Vec<Rational>,
    p: Vec<bool>,
    q: Vec<bool>,
    odd: Vec<Option<UndefinedCause>>,
}

/// A random lasso of length at most 8 with stamps in steps of 1/4 ms,
/// starting at 0 and with a loop of positive total delay, unrolled until
/// its stamps pass `beyond` ms. One position in 25 reads `q` oddly.
fn lasso(stream: &mut Stream, beyond: u64) -> Unrolled {
    let length = usize::try_from(stream.below(8) + 1).expect("small");
    let entry = usize::try_from(stream.below(length as u64)).expect("small");
    // `delay[i]`: quarters from position i - 1 to i; `delay[entry]` closes
    // the loop on repetition.
    let mut delay: Vec<u64> = (0..length).map(|_| stream.below(5)).collect();
    let mut wrap = stream.below(5);
    if wrap + delay[entry + 1..].iter().sum::<u64>() == 0 {
        wrap = 1;
    }
    delay[0] = 0;
    let p: Vec<bool> = (0..length).map(|_| stream.below(2) == 1).collect();
    let q: Vec<bool> = (0..length).map(|_| stream.below(2) == 1).collect();
    let odd: Vec<Option<UndefinedCause>> = (0..length)
        .map(|_| match stream.below(50) {
            0 => Some(UndefinedCause::Kernel(Undefined::DivisionByZero)),
            1 => Some(UndefinedCause::InsufficientData(InsufficientData {
                count: 0,
                min_count: 1,
            })),
            _ => None,
        })
        .collect();
    let mut unrolled = Unrolled {
        stamps: Vec::new(),
        p: Vec::new(),
        q: Vec::new(),
        odd: Vec::new(),
    };
    let (mut at, mut quarters) = (0, 0_u64);
    while quarters <= 4 * beyond + 4 {
        unrolled
            .stamps
            .push(exact(i64::try_from(quarters).expect("small"), 4));
        unrolled.p.push(p[at]);
        unrolled.q.push(q[at]);
        unrolled.odd.push(odd[at].clone());
        if at + 1 < length {
            at += 1;
            quarters += delay[at];
        } else {
            at = entry;
            quarters += wrap;
        }
    }
    unrolled
}

/// Reads `p` (the first `holds` atom of a two-atom formula) and `q` (the
/// other, or the only one) at each position of an unrolled lasso.
struct Lasso<'a> {
    unrolled: &'a Unrolled,
    p: Option<FormulaNodeId>,
}

impl Lasso<'_> {
    fn reading(&self, atom: FormulaNodeId, at: usize) -> AtomReading {
        let value = if Some(atom) == self.p {
            self.unrolled.p[at]
        } else if let Some(cause) = &self.unrolled.odd[at] {
            return AtomReading::Undefined(cause.clone());
        } else {
            self.unrolled.q[at]
        };
        if value {
            AtomReading::True
        } else {
            AtomReading::False
        }
    }
}

impl TemporalLetters for Lasso<'_> {
    fn atom(
        &mut self,
        atom: FormulaNodeId,
        position: TemporalPosition,
        _meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        let at = usize::try_from(position.index()).expect("a small position");
        Ok(self.reading(atom, at))
    }

    fn activation(
        &mut self,
        _position: TemporalPosition,
        _meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        panic!("these clauses have no `when` condition");
    }
}

/// Part of FR-242-AC-1 (TC-697): for `eventually[0 ms, 3 ms] holds(q)`,
/// `eventually[0 ms, 3 ms) holds(q)` and `holds(p) until(1 ms, 2 ms]
/// holds(q)`, and for `always`, `release`, a punctual window under `and`,
/// past operators on origin and boolean combinations of windows, on 1,000
/// random timed lassos each (stamps in steps of 1/4 ms, length at most 8,
/// unrolled past every window, `q` now and then undefined or short of a
/// window's data), the TT-2 translation's verdict is the reference
/// evaluator's: it rejects the clause exactly where the evaluator returns
/// `false`, and an undefined or short reading settles as the evaluator
/// settles it. The TT-3 vector `always (holds(p) implies eventually[0 ms,
/// 2 ms] holds(q))` is read by FR-242's timed claim automaton, tested with
/// it in fsl-eval (`timed_trace::the_mitl_vectors_agree_with_the_evaluator`).
#[trace("TC-697")]
#[test]
fn the_window_automaton_agrees_with_the_evaluator_on_random_lassos() {
    let formulas = [
        "eventually[0 ms, 3 ms] holds(c.retried)",
        "eventually[0 ms, 3 ms) holds(c.retried)",
        "holds(c.late) until(1 ms, 2 ms] holds(c.retried)",
        "always[1 ms, 2 ms] holds(c.retried)",
        "holds(c.late) release(1 ms, 2 ms] holds(c.retried)",
        "holds(c.late) and eventually[1 ms, 1 ms] holds(c.retried)",
        "once[0 ms, 1 ms] holds(c.late) or eventually[0 ms, 2 ms) holds(c.retried)",
        "holds(c.late) since[0 ms, 1 ms] holds(c.retried)",
        "historically[0 ms, 1 ms] holds(c.late) implies always(0 ms, 1 ms] holds(c.retried)",
    ];
    let mut stream = Stream(0x5eed_1234_abcd_ef01);
    for formula in formulas {
        let world = windowed(&[], &[("go", &["phase"])], "", formula);
        let node = &world.package.graph().temporal_clauses()[0];
        let clause = node.clause();
        let evaluator_clause = clause.evaluator_view();
        let mut atoms: Vec<(usize, FormulaNodeId)> = clause
            .formula()
            .nodes()
            .iter()
            .enumerate()
            .filter_map(|(index, node)| match node {
                FormulaNode::Holds { span } => {
                    Some((span.start, FormulaNodeId::from_arena_index(index)))
                }
                _ => None,
            })
            .collect();
        atoms.sort_by_key(|(start, _)| *start);
        let p = (atoms.len() == 2).then(|| atoms[0].1);
        let (mut held, mut failed, mut odd) = (0, 0, 0);
        for _ in 0..1_000 {
            let unrolled = lasso(&mut stream, 3);
            let mut letters = Lasso {
                unrolled: &unrolled,
                p,
            };
            let verdict = fsl_eval::automaton::bounded_window_verdict(
                node,
                &unrolled.stamps,
                &mut |atom, at| letters.reading(atom, at),
            )
            .expect("the automaton reads the lasso");
            let trace = TimedTrace::new(unrolled.stamps.clone()).expect("a timed trace");
            let mut meter = Meter::new(world.system().meter_limits());
            let reference = evaluate_timed_at(
                &evaluator_clause,
                &trace,
                TemporalPosition::new(0),
                &mut letters,
                &mut meter,
            )
            .expect("the evaluator reads the lasso");
            match (&verdict, &reference) {
                (TemporalOutcome::Holds, TemporalOutcome::Holds) => {}
                (
                    TemporalOutcome::Violated { at: actual },
                    TemporalOutcome::Violated { at: expected },
                ) => assert_eq!(actual, expected),
                (
                    TemporalOutcome::InsufficientData(actual),
                    TemporalOutcome::InsufficientData(expected),
                ) => assert_eq!(actual, expected),
                (TemporalOutcome::Undefined(actual), TemporalOutcome::Undefined(expected)) => {
                    assert_eq!(actual, expected)
                }
                (actual, expected) => panic!(
                    "{formula} on {:?}, p {:?}, q {:?}, odd {:?}: {actual:?} != {expected:?}",
                    unrolled.stamps, unrolled.p, unrolled.q, unrolled.odd
                ),
            }
            match reference {
                TemporalOutcome::Holds => held += 1,
                TemporalOutcome::Violated { .. } => failed += 1,
                _ => odd += 1,
            }
        }
        // Both answers occur, and odd readings too, so the comparison is
        // not vacuous.
        assert!(
            held > 0 && failed > 0 && odd > 0,
            "{formula}: {held} held, {failed} failed, {odd} odd"
        );
    }
}

/// SR-1631001 FND-001: under a tick source of period 1 ms whose `tick` is
/// always enabled, position `i` is stamped `i` ms, so `eventually[0 ms,
/// 3 ms] holds(c.retried)`, with `retried` never set, is violated at the
/// fourth tick, the first position past the window.
#[trace("TC-697")]
#[test]
fn a_window_over_a_tick_source_is_read_at_each_tick() {
    let ticks = windowed_under(
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M tick M::Call::tick period 1 ms unit ms;\n",
        &[],
        &[("tick", &[])],
        "",
        "eventually[0 ms, 3 ms] holds(c.retried)",
    );
    let counterexample = violated(claim(&ticks, ZoneCheckLimits::default(), &Cancel::new()));
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert_eq!(
        operations(&counterexample),
        ["tick", "tick", "tick", "tick"]
    );
    assert_eq!(counterexample.lasso, None);
}

/// FR-242 at the product level: over the model whose `go` sets `retried`
/// at exactly 2 ms, an open end excludes that instant and a closed end
/// includes it, so `always[0 ms, 2 ms) holds(not c.retried)` is proved and
/// `always[0 ms, 2 ms] holds(not c.retried)` is violated by `go` after
/// 2 ms.
#[trace("TC-697")]
#[test]
fn an_open_and_a_closed_end_are_read_on_their_own_pieces() {
    let open = retried_at_with("2 ms", "always[0 ms, 2 ms) holds(not c.retried)");
    assert_edges_cover(
        &open,
        &proved(claim(&open, ZoneCheckLimits::default(), &Cancel::new())),
    );
    let closed = retried_at_with("2 ms", "always[0 ms, 2 ms] holds(not c.retried)");
    let counterexample = violated(claim(&closed, ZoneCheckLimits::default(), &Cancel::new()));
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert_eq!(operations(&counterexample), ["go"]);
    assert_eq!(delays(&counterexample), [exact(2, 1)]);
}

/// FR-242 with an undefined atom: over `Ticker`, `always[0 ms, 3 ms]
/// holds(6 mod (2 - c.phase) >= 0)` is still open when `phase` reaches 2
/// at 2 ms, where the atom is undefined, and the clause is refuted there
/// with an undefined evaluation of cause `division-by-zero`.
#[trace("TC-697")]
#[test]
fn an_undefined_atom_inside_a_window_refutes_it() {
    let world = ticker_with(false, "always[0 ms, 3 ms] holds(6 mod (2 - c.phase) >= 0)");
    let counterexample = violated(claim(&world, ZoneCheckLimits::default(), &Cancel::new()));
    let CounterexampleKind::UndefinedEvaluation(undefined) = &counterexample.kind else {
        panic!("an undefined evaluation: {:?}", counterexample.kind);
    };
    assert_eq!(undefined.site.position, 2);
    assert_eq!(
        undefined.cause,
        UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
    assert_eq!(operations(&counterexample), ["step", "step"]);
}

/// The model in which no step is ever enabled: every behaviour stays at
/// its initial state, `retried` false throughout.
pub(crate) fn idle(body: &str) -> World {
    windowed(
        &[],
        &[("go", &["phase"])],
        "pre Go using v on M::Call::go { self.phase = 1 }\n",
        body,
    )
}

/// FR-242 with FR-231's idle tail: where no step is ever enabled,
/// `eventually[0 ms, 3 ms] holds(c.retried)` is violated only by staying:
/// a formula counterexample with no step, whose loop is the terminal
/// stutter.
#[trace("TC-697")]
#[test]
fn an_idle_tail_passes_a_window() {
    let counterexample = violated(claim(
        &idle("eventually[0 ms, 3 ms] holds(c.retried)"),
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    assert!(counterexample.prefix.is_empty());
    let lasso = counterexample.lasso.as_ref().expect("a lasso");
    assert!(lasso.terminal_stutter);
    assert_eq!(lasso.entry, 0);
}

/// FR-242 with a lower-bounded window that only the idle tail reaches.
/// The tail's stutter positions come after any positive delays (FR-231),
/// so some idle behaviour has none inside `[2 ms, 3 ms]` and some has one
/// there: `eventually[2 ms, 3 ms] holds(not c.retried)`, true at every
/// position, is violated by a stutter past 3 ms, and `always[2 ms, 3 ms]
/// holds(c.retried)` by one inside the window, each with no step.
#[trace("TC-697")]
#[test]
fn a_lower_bounded_window_is_decided_by_the_idle_tail() {
    for body in [
        "eventually[2 ms, 3 ms] holds(not c.retried)",
        "always[2 ms, 3 ms] holds(c.retried)",
    ] {
        let counterexample = violated(claim(
            &idle(body),
            ZoneCheckLimits::default(),
            &Cancel::new(),
        ));
        assert_eq!(counterexample.kind, CounterexampleKind::Formula, "{body}");
        assert!(counterexample.prefix.is_empty(), "{body}");
        assert!(
            counterexample
                .lasso
                .as_ref()
                .is_some_and(|lasso| lasso.terminal_stutter),
            "{body}"
        );
    }
    // A window that position 0 already decides needs no stutter:
    // `eventually[0 ms, 3 ms] holds(not c.retried)` is proved.
    let decided = idle("eventually[0 ms, 3 ms] holds(not c.retried)");
    assert_edges_cover(
        &decided,
        &proved(claim(&decided, ZoneCheckLimits::default(), &Cancel::new())),
    );
}

/// FR-240's trap search is charged to `max_zone_bytes` (V-7): over `Rpc`
/// with `T = 4 ms` the time-lock-freedom item holds, storing more zone
/// bytes than the deadlock-freedom item's search of the same graph, and a
/// budget one byte short of its count stops it.
#[trace("TC-694")]
#[test]
fn the_trap_search_is_charged_to_the_zone_budget() {
    let four = rpc(4);
    let ZoneCheckOutcome::Holds { stats, .. } = time_lock_item(&four) else {
        panic!("Rpc is time-lock free");
    };
    let ZoneCheckOutcome::Holds {
        stats: searched, ..
    } = deadlock(&four)
    else {
        panic!("Rpc is deadlock free");
    };
    assert!(stats.zone_bytes > searched.zone_bytes);
    let short = ZoneCheckLimits {
        max_zone_bytes: stats.zone_bytes - 1,
        ..ZoneCheckLimits::default()
    };
    match time_lock_item_under(&four, short) {
        ZoneCheckOutcome::Stopped { cause, .. } => assert_eq!(
            cause,
            ZoneStop::LimitReached(ZoneCheckLimit::MaxZoneBytes(stats.zone_bytes - 1))
        ),
        other => panic!("expected a stop, got {other:?}"),
    }
}

/// FR-337-AC-12 (QSL-4251): EN-6 keeps no capture lanes, so a clause whose
/// `holds` condition reads a capture is refused before any state is read.
#[trace("TC-1267", "FR-337-AC-12")]
#[test]
fn a_capture_read_is_refused_by_the_zone_route() {
    let world = rpc_claim(
        5,
        INFINITE,
        "temporal Echo using inf over (c: M::Call) clock \"model-steps\" on origin \
         { capture l: Boolean = c.late; always holds(c.late = l) }\n",
    );
    let system = world.system();
    let timed = TimedSystem::new(&system, "M").expect("a timed subject");
    let node = &world.package.graph().temporal_clauses()[0];
    let letters = system.clause_letters(node).expect("letters");
    let refused = check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: SUBJECT,
                kind: ObligationKind::Authored(claim_occurrence(&world)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &Cancel::new(),
    );
    assert!(
        matches!(refused, Err(ZoneCheckRefusal::UnsupportedForm)),
        "{:?}",
        refused.map(|_| ())
    );
}
