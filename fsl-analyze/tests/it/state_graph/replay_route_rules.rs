// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-170 "Timed subject" (TC-595): a state-graph replay reads a timed
//! subject the same way from source and from package bytes. Each evidence
//! here is written by hand over a two-state timed model.

use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{PopulationUniverse, DEFAULT_MAX_CLOCKS};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{
    GraphEvidence, GraphEvidenceEnvelope, GraphReplaySettlement, ModelPath, ModelTraceSubject,
    ReplayLimits, ReplayRefusal, ReplayRequestWire, ReplayResult, ReplaySource, SubjectIdentity,
    TimedReplay, TrapClosure, WitnessPath, WitnessSource,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use ix_trace_rs::trace;

use crate::timed_world;

// The package route reads a state-graph claim over a timed subject only when
// it has no `over` and a Boolean literal predicate.
const CLAIMS: &str = "possible Idle using v { true }\n\
     possible Never using v { false }\n";

/// [`timed_world::DENSE`] over a unit declared directly in its dimension, the
/// one form of time source the package route reads.
const DIRECT_DENSE: &str = "dimension Time;\nunit ms : Time = rational(1, 1);\n\
     time M dense unit ms;\n";

/// `send` takes `phase` from 0 to 2 once `x` passes `guard`.
fn guarded(guard: &str) -> timed_world::World {
    guarded_with(guard, CLAIMS)
}

/// [`guarded`] over the claims `claims`.
fn guarded_with(guard: &str, claims: &str) -> timed_world::World {
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ self.phase = 0 and {guard} }}\n\
         post Sent using v on M::Call::send {{ self.phase = 2 and self.x = 0 ms }}\n\
         {claims}",
        DIRECT_DENSE
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["phase", "x"])]),
        "",
        &body,
    )
}

/// The same steps over a clock no clause reads, the one timed subject the
/// package route reads.
fn unguarded() -> timed_world::World {
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
         post Sent using v on M::Call::send {{ self.phase = 2 }}\n\
         {CLAIMS}",
        DIRECT_DENSE
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("send", &["phase"])]),
        "",
        &body,
    )
}

enum Evidence {
    /// `Idle` holds in every state: the empty path witnesses it.
    IdleWitness,
    /// `Never` has an empty trap stem.
    NeverTrap,
    /// A syntactically valid forged undefined item over `Idle`.
    Undefined,
    /// A syntactically valid forged path-pair item over `Idle`.
    PathPair,
    /// An empty-stem trap over the `over (c: M::Call)` claim `name`.
    TrapOf(&'static str),
}

/// The wire request and subject, read with `timing`.
fn request(
    world: &timed_world::World,
    evidence: &Evidence,
    timing: Option<TimedReplay>,
) -> (ReplayRequestWire, ModelTraceSubject) {
    let universes = world.request().universes;
    request_proved_over(
        world,
        evidence,
        timing,
        universes,
        ObligationKind::StateGraphAuthored,
    )
}

/// [`request`] whose envelope's subject part is over `universes`, of `kind`.
/// The returned subject is the world's.
fn request_proved_over(
    world: &timed_world::World,
    evidence: &Evidence,
    timing: Option<TimedReplay>,
    universes: Vec<PopulationUniverse>,
    kind: fn(OccurrenceKey) -> ObligationKind,
) -> (ReplayRequestWire, ModelTraceSubject) {
    let name = match evidence {
        Evidence::IdleWitness | Evidence::Undefined | Evidence::PathPair => "Idle",
        Evidence::NeverTrap => "Never",
        Evidence::TrapOf(name) => name,
    };
    let claim = world
        .package
        .checked()
        .state_graph_claims()
        .iter()
        .find(|claim| claim.name() == name)
        .expect("the claim checks");
    let simulation = world.request();
    let payload = match evidence {
        Evidence::IdleWitness => GraphEvidence::Witness {
            paths: vec![(
                WitnessPath::Path(ModelPath {
                    initial: 0,
                    steps: Vec::new(),
                }),
                WitnessSource::Explored,
            )],
            over: Vec::new(),
        },
        Evidence::TrapOf(_) => {
            let universe = &universes[0];
            GraphEvidence::Trap {
                stem: ModelPath {
                    initial: 0,
                    steps: Vec::new(),
                },
                closure: TrapClosure::StateGraph,
                over: vec![fsl_eval::model_subject::ModelInstance {
                    population: universe.population.clone(),
                    key: universe.keys[0].clone(),
                }],
            }
        }
        Evidence::NeverTrap => GraphEvidence::Trap {
            stem: ModelPath {
                initial: 0,
                steps: Vec::new(),
            },
            closure: TrapClosure::StateGraph,
            over: Vec::new(),
        },
        Evidence::Undefined => {
            let system = world.system();
            let root = crate::route::TestRoot::new();
            let mut exec = root.exec();
            let initial = system.try_initial(&mut exec).expect("initial expansion");
            let (_, state_key) = system
                .state_key(
                    initial.first().expect("one initial"),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &exec,
                )
                .expect("state key");
            GraphEvidence::Undefined {
                stem: ModelPath {
                    initial: 0,
                    steps: Vec::new(),
                },
                undefined: fsl_replay::GraphUndefined {
                    predicate: Some(filament_checked::model::state_graph::PredicateRole::Target),
                    transition: None,
                    state_key,
                    locus: None,
                    cause: fsl_eval::temporal::UndefinedCause::Kernel(
                        filament_exact::Undefined::DivisionByZero,
                    ),
                },
                over: Vec::new(),
            }
        }
        Evidence::PathPair => GraphEvidence::PathPair {
            stem: ModelPath {
                initial: 0,
                steps: Vec::new(),
            },
            first: Vec::new(),
            second: Vec::new(),
            over: Vec::new(),
        },
    };
    let occurrence: OccurrenceKey = claim.occurrence().expect("an occurrence").clone();
    let obligation = fsl_package::ObligationIdentity::new(occurrence.node().clone(), None, 0);
    let mut proved = world.request();
    proved.universes = universes;
    let subject_obligation = ItemObligation {
        subject: SubjectIdentity::of(
            &ModelSubject {
                simulation: proved,
                proof_bounds: Vec::new(),
            },
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the fixture identity fits"),
        kind: kind(occurrence.clone()),
        reductions: Default::default(),
    };
    let envelope = GraphEvidenceEnvelope::new(
        obligation.clone(),
        subject_obligation,
        occurrence.clone(),
        occurrence.node().clone(),
        Vec::new(),
        crate::route::value_limits(),
        Vec::new(),
        fsl_foundation::BackendId::new("fsl-en-1"),
        crate::fixture_ids::evidence_document(&world.package, simulation.clone(), claim, &payload),
    );
    let mut wire = crate::model_settle_support::model_graph_request(
        &world.package,
        &world.documents.document,
        world.documents.snapshots.iter(),
        &world.extra.unit,
    );
    wire.obligation_identity = obligation;
    wire.backend = "fsl-en-1".to_owned();
    wire.value_limits = crate::route::value_limits();
    wire.source = std::sync::Arc::new(fsl_replay::ReplaySource::ModelGraph(Box::new(envelope)));
    let subject = ModelTraceSubject {
        timed: timing,
        initial: simulation.initial.clone(),
        universes: simulation.universes.clone(),
        expansion: simulation.limits.expansion,
        stutter_closure: false,
    };
    (wire, subject)
}

fn timing(digital: bool) -> Option<TimedReplay> {
    Some(TimedReplay {
        model: "M".to_owned(),
        exploration: Default::default(),
        max_clocks: DEFAULT_MAX_CLOCKS,
        digital,
    })
}

fn from_source(
    world: &timed_world::World,
    evidence: &Evidence,
    timing: Option<TimedReplay>,
) -> Result<ReplayResult, ReplayRefusal> {
    let (wire, subject) = request(world, evidence, timing);
    crate::model_intake_support::replay_model_graph(
        wire,
        &world.package,
        &subject,
        ReplayLimits::default(),
    )
}

/// The bytes of `identities.json` and `equality.json` for the world's package.
pub(crate) fn handoff(world: &timed_world::World) -> (Vec<u8>, Vec<u8>) {
    let emission = fsl_package::original_source_operation(&world.package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(
                fsl_package::EmitLimits::fixture(),
            ))
        })
        .expect("the package emits");
    let simulation = world.request();
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        simulation.packages,
        fsl_package::V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits the bytes");
    let identities =
        fsl_package::identity_rows(&emission, &admitted, fixture_bounds(), fixture_storage())
            .expect("identity rows")
            .to_bytes(&admitted, fixture_bounds(), fixture_storage())
            .expect("identities.json");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, fixture_bounds(), fixture_storage())
            .expect("equality rows")
            .to_bytes(&admitted, fixture_bounds(), fixture_storage())
            .expect("equality.json");
    (identities, equality)
}

fn from_package(
    world: &timed_world::World,
    evidence: &Evidence,
    timing: Option<TimedReplay>,
) -> Result<ReplayResult, ReplayRefusal> {
    let (mut wire, mut subject) = request(world, evidence, timing);
    // This fixture declares M as the test/timed package; package input uses
    // that declaration's identity instead of the source-local alias.
    if let Some(reading) = subject.timed.as_mut() {
        if reading.model == "M" {
            reading.model = timed_world::PACKAGE.to_owned();
        }
    }
    let (identities, equality) = handoff(world);
    wire.byte_provision.clear();
    crate::model_intake_support::replay_model_graph_from_package(
        wire,
        fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &identities,
            equality: Some(&equality),
            definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        },
        &subject,
        ReplayLimits::default(),
    )
}

fn mismatch(result: Result<ReplayResult, ReplayRefusal>) -> &'static str {
    match result {
        Err(ReplayRefusal::ModelGraphMismatch { member }) => member,
        other => panic!("expected a model-graph mismatch, got {other:?}"),
    }
}

/// FR-170-AC-9: evidence over a timed subject replayed without its clocks,
/// or on zones without a certificate, is refused by both routes.
#[trace("TC-595", "FR-170-AC-9")]
#[test]
fn a_timed_graph_replay_needs_its_clocks_and_certificate_on_both_routes() {
    let world = unguarded();
    for (reading, member) in [(None, "timing"), (timing(false), "zone_certificate")] {
        let source = from_source(&world, &Evidence::IdleWitness, reading.clone());
        assert_eq!(mismatch(source), member, "source, {member}");
        let package = from_package(&world, &Evidence::IdleWitness, reading);
        assert_eq!(mismatch(package), member, "package, {member}");
    }
}

/// FR-170-AC-10: both routes admit the closed subject's hand-true witness
/// and hand-false trap, and refuse strict guards before reading any evidence.
#[trace("TC-595", "FR-170-AC-10")]
#[trace("FR-1051-AC-20", "FR-1051-AC-21", "FR-1051-AC-22")]
#[test]
fn a_digital_replay_of_a_strict_subject_is_refused() {
    let closed = guarded("self.x >= 1 ms");
    for evidence in [Evidence::IdleWitness, Evidence::NeverTrap] {
        for result in [
            from_source(&closed, &evidence, timing(true)),
            from_package(&closed, &evidence, timing(true)),
        ] {
            let Ok(ReplayResult::ModelGraph(replayed)) = result else {
                panic!("the closed subject replays on either integer grid: {result:?}");
            };
            assert!(matches!(
                replayed.settlement,
                GraphReplaySettlement::Reproduced
            ));
        }
    }
    for guard in ["self.x > 1 ms", "self.x < 1 ms"] {
        let strict = guarded(guard);
        for evidence in [
            Evidence::IdleWitness,
            Evidence::NeverTrap,
            Evidence::Undefined,
            Evidence::PathPair,
        ] {
            assert_eq!(
                mismatch(from_source(&strict, &evidence, timing(true))),
                "digital_subject",
                "source: {guard}"
            );
            assert_eq!(
                mismatch(from_package(&strict, &evidence, timing(true))),
                "digital_subject",
                "package: {guard}"
            );
        }
    }
}

/// FR-170-AC-10: a `digital-clocks` replay reproduces a hand-true witness and
/// a hand-false trap from the checker's own integer-clock graph (FR-1051 S-11
/// is removed; the producer's exploration is not called). Over
/// `send` guarded by `x >= 1 ms`, from the one state `phase 0, x 0`:
/// `Reached` (`phase = 2`) is true by hand, since one unit of delay makes
/// `x = 1` and `send` then sets `phase 2`; `Back` (`phase = 3`) is false
/// because no step sets `phase 3`. An empty-stem trap is honest for `Back`
/// and a self-consistent forgery for `Reached`: its stem is a real state and
/// its shape is valid, but the checker's own graph reaches the target, so the
/// forgery must not reproduce.
#[trace("TC-595", "FR-170-AC-10")]
#[test]
fn a_digital_trap_is_reproduced_only_for_a_target_the_checkers_graph_cannot_reach() {
    let world = guarded_with(
        "self.x >= 1 ms",
        "possible Reached using v over (c: M::Call) { c.phase = 2 }\n\
         possible Back using v over (c: M::Call) { c.phase = 3 }\n",
    );
    let settlement =
        |name: &'static str| match from_source(&world, &Evidence::TrapOf(name), timing(true)) {
            Ok(ReplayResult::ModelGraph(replayed)) => match replayed.settlement {
                GraphReplaySettlement::Stopped(reached) => {
                    panic!("bounded graph replay stop must remain observable: {reached:?}")
                }
                settlement => Some(settlement),
            },
            Ok(other) => panic!("a model-graph result, got {other:?}"),
            Err(ReplayRefusal::Stopped(stop)) => {
                panic!("bounded replay stop must remain observable: {stop:?}")
            }
            Err(_) => None,
        };
    assert!(matches!(
        settlement("Back"),
        Some(GraphReplaySettlement::Reproduced)
    ));
    let forged = settlement("Reached");
    assert!(
        !matches!(&forged, Some(GraphReplaySettlement::Reproduced)),
        "{forged:?}"
    );
}

#[trace("FR-1051-AC-20", "FR-1051-AC-21", "FR-170-AC-9")]
#[test]
fn an_unknown_timed_model_has_the_same_typed_refusal_on_both_routes() {
    let world = guarded("self.x >= 1 ms");
    let mut reading = timing(true).expect("timed reading");
    reading.model = "unknown".to_owned();
    for result in [
        from_source(&world, &Evidence::IdleWitness, Some(reading.clone())),
        from_package(&world, &Evidence::IdleWitness, Some(reading.clone())),
    ] {
        let Err(ReplayRefusal::ModelTrace(refusal)) = result else {
            panic!("expected the shared typed timed-model refusal: {result:?}");
        };
        assert!(matches!(
            *refusal,
            fsl_replay::ModelTraceRefusal::TimedSubject(
                fsl_eval::simulation::model::TimedSubjectRefusal::NoTimedModel { .. }
            )
        ));
    }
}

/// FR-255-AC-1: a state-graph replay reads its package under the request's
/// `i2.input_bytes`. A bound at the emitted package's size replays; one byte
/// under refuses at the package read before any verdict. (The claim-root
/// read's own limit mapping is unit-tested in `graph_replay`: this request's
/// package admission reads the same bytes first, so it stops there.)
#[trace("TC-3242", "FR-255-AC-1")]
#[test]
fn a_graph_replay_takes_the_requests_i2_input_bytes() {
    use fsl_foundation::Setting;

    let world = guarded("self.x >= 1 ms");
    let size = fsl_package::original_source_operation(&world.package)
        .and_then(|mut operation| {
            operation.emit(&fsl_package::EmitRequest::new(
                fsl_package::EmitLimits::fixture(),
            ))
        })
        .expect("the package emits")
        .package()
        .bytes()
        .len();
    let run = |bound: usize| {
        let (mut wire, subject) = request(&world, &Evidence::NeverTrap, timing(true));
        wire.stage_limits
            .insert(Setting::I2InputBytes.name().to_owned(), bound as u64);
        crate::model_intake_support::replay_model_graph(
            wire,
            &world.package,
            &subject,
            ReplayLimits::default(),
        )
    };
    assert!(run(size).is_ok(), "a bound at the size replays");
    assert!(
        matches!(
            run(size - 1),
            Err(ReplayRefusal::PackageWithIdentity { .. })
        ),
        "one byte under refuses at the package read"
    );
}

/// FSpec FR-393-AC-4: two envelopes whose evidence is equal and whose
/// subjects differ only in a universe's key order have different obligation
/// identities. FR-170-AC-11: replay over another order, or of a part of
/// another kind, is refused by both routes.
#[trace("TC-595", "FR-170-AC-11", "FSpec-FR-393-AC-4")]
#[test]
fn a_graph_envelope_binds_its_subject_in_universe_order() {
    let world = guarded("self.x >= 1 ms");
    let mut forward = world.request().universes;
    forward[0].keys.push("spare".to_owned());
    let mut reversed = forward.clone();
    reversed[0].keys.reverse();
    let proved = |universes: &[PopulationUniverse], kind| {
        request_proved_over(
            &world,
            &Evidence::NeverTrap,
            timing(true),
            universes.to_vec(),
            kind,
        )
    };
    let forward_wire = proved(&forward, ObligationKind::StateGraphAuthored).0;
    let reversed_wire = proved(&reversed, ObligationKind::StateGraphAuthored).0;
    let (ReplaySource::ModelGraph(first), ReplaySource::ModelGraph(second)) =
        (forward_wire.source.as_ref(), reversed_wire.source.as_ref())
    else {
        panic!("two model-graph sources");
    };
    assert_eq!(first.family_payload(), second.family_payload());
    assert_eq!(first.claim_triple(), second.claim_triple());
    assert_ne!(first.subject_obligation(), second.subject_obligation());
    assert_eq!(
        first
            .subject_obligation()
            .subject
            .universe(&forward[0].population),
        Some(forward[0].keys.as_slice())
    );

    let replay = |over: &[PopulationUniverse], kind| {
        let (wire, mut subject) = proved(&forward, kind);
        subject.universes = over.to_vec();
        crate::model_intake_support::replay_model_graph(
            wire,
            &world.package,
            &subject,
            ReplayLimits::default(),
        )
    };
    let Ok(ReplayResult::ModelGraph(replayed)) =
        replay(&forward, ObligationKind::StateGraphAuthored)
    else {
        panic!("the proved subject replays");
    };
    assert!(matches!(
        replayed.settlement,
        GraphReplaySettlement::Reproduced
    ));
    assert_eq!(
        mismatch(replay(&reversed, ObligationKind::StateGraphAuthored)),
        "obligation_identity"
    );
    assert_eq!(
        mismatch(replay(&forward, ObligationKind::Authored)),
        "obligation_identity"
    );
    let (wire, mut subject) = proved(&forward, ObligationKind::StateGraphAuthored);
    subject.universes = forward.clone();
    subject.initial = Vec::new();
    assert_eq!(
        mismatch(crate::model_intake_support::replay_model_graph(
            wire,
            &world.package,
            &subject,
            ReplayLimits::default()
        )),
        "obligation_identity"
    );

    // The package route reads the same part, before it reads the timing.
    let plain = unguarded();
    let (identities, equality) = handoff(&plain);
    let package = |over: &[PopulationUniverse], other_initial: bool| {
        let (mut wire, mut subject) = request_proved_over(
            &plain,
            &Evidence::NeverTrap,
            None,
            forward.clone(),
            ObligationKind::StateGraphAuthored,
        );
        subject.universes = over.to_vec();
        if other_initial {
            subject.initial = Vec::new();
        }
        wire.byte_provision.clear();
        mismatch(
            crate::model_intake_support::replay_model_graph_from_package(
                wire,
                fsl_replay::HandoffSupply {
                    dependencies: &[],
                    identities: &identities,
                    equality: Some(&equality),
                    definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(
                    ),
                },
                &subject,
                ReplayLimits::default(),
            ),
        )
    };
    assert_eq!(package(&forward, false), "timing");
    assert_eq!(package(&reversed, false), "obligation_identity");
    assert_eq!(package(&forward, true), "obligation_identity");
}

#[trace("FR-255-AC-66", "FR-255-AC-58")]
#[test]
fn native_join_limits_bound_graph_replay_from_package() {
    let world = guarded("self.x >= 1 ms");
    let (mut wire, mut subject) = request(&world, &Evidence::IdleWitness, timing(true));
    subject.timed.as_mut().expect("digital clocks").model = timed_world::PACKAGE.to_owned();
    wire.byte_provision.clear();
    let (identities, equality) = handoff(&world);
    let supply = fsl_replay::HandoffSupply {
        dependencies: &[],
        identities: &identities,
        equality: Some(&equality),
        definition_catalog: &Default::default(),
    };
    crate::model_intake_support::assert_native_join_limits(&wire, supply, |request, ctx| {
        let result = crate::model_intake_support::replay_model_graph_from_package_with_context(
            request,
            supply,
            &subject,
            ReplayLimits::default(),
            ctx,
        )?;
        let ReplayResult::ModelGraph(graph) = result else {
            panic!("expected a graph replay, got {result:?}");
        };
        assert!(matches!(
            graph.settlement,
            GraphReplaySettlement::Reproduced
        ));
        Ok(())
    });
}
