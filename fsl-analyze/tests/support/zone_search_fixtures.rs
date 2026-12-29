// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixtures of the zone_search tests that other binaries use. A binary that does not hold those tests loads this file as `crate::zone_search`.

use crate::route::TestRoot;
use crate::timed_world::document;
use crate::timed_world::world;
use crate::timed_world::World;
use crate::timed_world::DENSE;
use crate::timed_world::PACKAGE;
use filament_exact::Cancel;
use fsl_foundation::evidence::EvidenceMode;
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::zone_check::{check_timed_model, check_timed_model_with_evidence};
use fsl_analyze::zone_check::ZoneCheckItem;
use fsl_analyze::zone_check::ZoneCheckLimits;
use fsl_analyze::zone_check::ZoneCheckOutcome;
use fsl_analyze::zone_check::ZoneCheckRefusal;
use fsl_analyze::zone_check::ZoneCheckRequest;
use fsl_eval::simulation::model::LettersRefusal;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::model::TimedSubjectRefusal;
use fsl_eval::simulation::model::TimedSystem;
use fsl_replay::check_zone_certificate;
use fsl_replay::CertificateCheckLimits;
use fsl_replay::CertifiedItem;
use fsl_replay::StoredZoneCertificate;
use fsl_replay::TemporalCounterexample;
use fsl_replay::ZoneCertificateRefusal;
use fsl_replay::ZoneCertificateRequest;
use fsl_replay::ZoneCertificateVerdict;
use fsl_route::deadlock::ItemObligation;
use fsl_route::deadlock::ObligationKind;
use fsl_route::reductions::Reductions;

pub(crate) const INFINITE: &str = "profile inf = \"filament.temporal.infinite-trace/v1\";\n";

pub(crate) const TIMED: &str = "profile tt = \"filament.temporal.timed/v1\";\n";

/// A fixture setup failure or the typed EN-6 refusal. Setup failures retain
/// their original refusal so a bounded Stop is never flattened into a message.
#[derive(Debug)]
pub(crate) enum ZoneFixtureFailure {
    Subject(TimedSubjectRefusal),
    Letters(LettersRefusal),
    Check(ZoneCheckRefusal),
}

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

pub(crate) fn rpc_model(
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
pub(crate) type Outcome = ZoneCheckOutcome<serde_json::Value>;

/// The `claim` occurrence of `world`'s first clause.
pub(crate) fn claim_occurrence(world: &World) -> OccurrenceKey {
    fsl_replay::node_occurrence(&world.package.checked().temporal_clauses()[0])
}

/// The first clause of `world`, decided by EN-6 under `limits`.
pub(crate) fn claim(world: &World, limits: ZoneCheckLimits, cancel: &Cancel) -> Outcome {
    claim_result(world, limits, cancel).unwrap_or_else(panic_zone_refusal)
}

/// [`claim`] with its typed setup or exploration refusal.
pub(crate) fn claim_result(
    world: &World,
    limits: ZoneCheckLimits,
    cancel: &Cancel,
) -> Result<Outcome, ZoneFixtureFailure> {
    claim_with_result(world, limits, cancel, &Reductions::default())
}

/// [`claim`] selecting `reductions`.
pub(crate) fn claim_with(
    world: &World,
    limits: ZoneCheckLimits,
    cancel: &Cancel,
    reductions: &Reductions,
) -> Outcome {
    claim_with_result(world, limits, cancel, reductions).unwrap_or_else(panic_zone_refusal)
}

/// [`claim_with`] retaining the typed refusal rather than requiring a verdict.
pub(crate) fn claim_with_result(
    world: &World,
    limits: ZoneCheckLimits,
    cancel: &Cancel,
    reductions: &Reductions,
) -> Result<Outcome, ZoneFixtureFailure> {
    claim_with_evidence(world, limits, cancel, reductions, EvidenceMode::Checked)
}

/// [`claim_with`] under an explicit evidence mode.
pub(crate) fn claim_with_evidence(
    world: &World,
    limits: ZoneCheckLimits,
    cancel: &Cancel,
    reductions: &Reductions,
    evidence_mode: EvidenceMode,
) -> Result<Outcome, ZoneFixtureFailure> {
    let system = world.system();
    let setup = TestRoot::new();
    let timed = TimedSystem::new(&system, "M", &setup.exec())
        .map_err(ZoneFixtureFailure::Subject)?;
    let node = &world.package.checked().temporal_clauses()[0];
    let letters = system
        .clause_letters(node, &setup.exec())
        .map_err(ZoneFixtureFailure::Letters)?;
    check_timed_model_with_evidence(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: serde_json::Value::String(SUBJECT.to_owned()),
                kind: ObligationKind::Authored(claim_occurrence(world)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits,
            reductions,
        },
        evidence_mode,
        &mut TestRoot::with_cancel(cancel).exec(),
    )
    .map_err(ZoneFixtureFailure::Check)
}

pub(crate) fn deadlock(world: &World) -> Outcome {
    deadlock_result(world, &Reductions::default()).unwrap_or_else(panic_zone_refusal)
}

/// [`deadlock`] selecting `reductions`.
pub(crate) fn deadlock_with(world: &World, reductions: &Reductions) -> Outcome {
    deadlock_result(world, reductions).unwrap_or_else(panic_zone_refusal)
}

fn panic_zone_refusal(refusal: ZoneFixtureFailure) -> Outcome {
    match refusal {
        ZoneFixtureFailure::Subject(TimedSubjectRefusal::Construction(stop)) => {
            std::panic::panic_any(stop)
        }
        ZoneFixtureFailure::Subject(TimedSubjectRefusal::Cancelled(cause)) => {
            std::panic::panic_any(filament_exact::Stop::Cancelled { cause })
        }
        ZoneFixtureFailure::Subject(refusal) => panic!("timed fixture subject failed: {refusal:?}"),
        ZoneFixtureFailure::Letters(LettersRefusal::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        ZoneFixtureFailure::Letters(refusal) => panic!("zone fixture letters failed: {refusal:?}"),
        ZoneFixtureFailure::Check(ZoneCheckRefusal::Stopped(stop)) => {
            std::panic::panic_any(stop)
        }
        ZoneFixtureFailure::Check(ZoneCheckRefusal::NativeConstruction(stop)) => {
            std::panic::panic_any(stop)
        }
        ZoneFixtureFailure::Check(refusal) => panic!("zone fixture check failed: {refusal:?}"),
    }
}

/// [`deadlock_with`], or EN-6's refusal.
pub(crate) fn deadlock_result(
    world: &World,
    reductions: &Reductions,
) -> Result<Outcome, ZoneFixtureFailure> {
    let system: ModelSystem<'_> = world.system();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&system, "M", &exec).map_err(ZoneFixtureFailure::Subject)?;
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::DeadlockFreedom,
            obligation: ItemObligation {
                subject: serde_json::Value::String(SUBJECT.to_owned()),
                kind: ObligationKind::DeadlockFreedom,
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions,
        },
        &mut exec,
    )
    .map_err(ZoneFixtureFailure::Check)
}

pub(crate) fn violated(outcome: Outcome) -> TemporalCounterexample {
    match outcome {
        ZoneCheckOutcome::Violated { counterexample, .. } => *counterexample,
        other => panic!("expected a violation, got {other:?}"),
    }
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

/// The certificate of a `Holds` outcome.
pub(crate) fn proved(outcome: Outcome) -> Certificate {
    match outcome {
        ZoneCheckOutcome::Holds { certificate, .. } => *certificate,
        other => panic!("expected a proof, got {other:?}"),
    }
}

/// The operation an edge's transition names.
pub(crate) fn operation(certificate: &Certificate, edge: usize) -> &'static str {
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
pub(crate) type Certificate = StoredZoneCertificate<ItemObligation<serde_json::Value>>;

/// A certificate the core's check reads: the engine's stored form or the
/// checker's own.
pub(crate) trait Checkable {
    type Checked<'a>: std::ops::Deref<
        Target = fsl_replay::ZoneCertificate<ItemObligation<serde_json::Value>>,
    >
    where
        Self: 'a;

    /// The certificate as the checker reads it.
    fn checked(&self) -> Self::Checked<'_>;
}

impl Checkable for Certificate {
    type Checked<'a> = Box<fsl_replay::ZoneCertificate<ItemObligation<serde_json::Value>>>;

    fn checked(&self) -> Self::Checked<'_> {
        Box::new(
            fsl_replay::read_stored_certificate(self, &TestRoot::new().exec()).expect("a matrix"),
        )
    }
}

impl Checkable for Box<Certificate> {
    type Checked<'a> = Box<fsl_replay::ZoneCertificate<ItemObligation<serde_json::Value>>>;

    fn checked(&self) -> Self::Checked<'_> {
        (**self).checked()
    }
}

impl Checkable for fsl_replay::ZoneCertificate<ItemObligation<serde_json::Value>> {
    type Checked<'a> = &'a fsl_replay::ZoneCertificate<ItemObligation<serde_json::Value>>;

    fn checked(&self) -> Self::Checked<'_> {
        self
    }
}

impl Checkable for Box<fsl_replay::ZoneCertificate<ItemObligation<serde_json::Value>>> {
    type Checked<'a> = &'a fsl_replay::ZoneCertificate<ItemObligation<serde_json::Value>>;

    fn checked(&self) -> Self::Checked<'_> {
        self.as_ref()
    }
}

/// FR-245's check of `certificate` against `world`'s subject, for the item
/// its obligation names: the first clause, or a derived item.
pub(crate) fn check(
    world: &World,
    certificate: &impl Checkable,
    limits: CertificateCheckLimits,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<ItemObligation<serde_json::Value>>> {
    check_over(world, world.request(), certificate, limits)
}

/// [`check`] of `world`'s item over the subject `simulation` admits.
pub(crate) fn check_over(
    world: &World,
    simulation: fsl_eval::simulation::model::ModelSimulationRequest<'_>,
    certificate: &impl Checkable,
    limits: CertificateCheckLimits,
) -> Result<ZoneCertificateVerdict, ZoneCertificateRefusal<ItemObligation<serde_json::Value>>> {
    let certificate = &certificate.checked();
    let node = &world.package.checked().temporal_clauses()[0];
    let item = match certificate.obligation.kind {
        ObligationKind::DeadlockFreedom => CertifiedItem::DeadlockFreedom,
        ObligationKind::TimeLockFreedom => CertifiedItem::TimeLockFreedom,
        _ => CertifiedItem::Clause {
            claim: fsl_replay::node_occurrence(node),
        },
    };
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    check_zone_certificate(
        ZoneCertificateRequest {
            identity: world.system().identity_limits(),
            subject: fsl_replay::checked_subject(&simulation, Vec::new())
                .expect("the zone subject names its package"),
            package_provision: Ok(Some(&crate::timed_world::package_provision(
                &world.package,
                simulation.limits.emit,
            ))),
            model: "M",
            max_clocks: fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            item,
        },
        &certificate.obligation,
        certificate,
        limits,
        &mut exec,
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

/// The first clause of `world` put to EN-6, refused or decided.
pub(crate) fn request(world: &World) -> Result<Outcome, ZoneFixtureFailure> {
    let system = world.system();
    let node = &world.package.checked().temporal_clauses()[0];
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&system, "M", &exec).map_err(ZoneFixtureFailure::Subject)?;
    let letters = system
        .clause_letters(node, &exec)
        .map_err(ZoneFixtureFailure::Letters)?;
    check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::Clause {
                clause: node.clause(),
                letters: &letters,
            },
            obligation: ItemObligation {
                subject: serde_json::Value::String(SUBJECT.to_owned()),
                kind: ObligationKind::Authored(claim_occurrence(world)),
                reductions: fsl_route::reductions::ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &mut exec,
    )
    .map_err(ZoneFixtureFailure::Check)
}
