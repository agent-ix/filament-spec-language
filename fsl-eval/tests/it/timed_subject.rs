// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-231 (TC-686): the timed subject of ADR-026 §11's `Rpc` model, its
//! delays and discrete steps over exact clock valuations; FR-232 (TC-687):
//! terminal states, time-locks and weak fairness read over time.
//!
//! `Call` holds `phase` (`0` Idle, `1` Waiting, `2` Replied, `3` TimedOut),
//! `inflight`, `late` and the clock `x`, a package field typed
//! `ix://filament/native/Clock`. The guards, resets and time invariants are
//! the unit's own clauses, checked at S3 (FR-230).

use std::sync::Arc;

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_package::CheckedPackage;
use fsl_semantics::check::PackageDeclarations;
use std::collections::BTreeMap;

use crate::temporal_laws::assert_temporal_outcome;
use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, Rational};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    check_model_bounds, BehaviourReading, ClockValuation, ExpansionLimits, ModelSimulationRequest,
    ModelSystem, MoveRefusal, PopulationUniverse, TaskReleaseBinding, TimedBehaviour, TimedState,
    TimedStop, TimedSystem,
};
use fsl_eval::simulation::{NotSimulated, BOUND_POSITIONS};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning};
use fsl_semantics::model::observation::{DocumentRef, ObservationLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

const PACKAGE: &str = "test/rpc";

mod clock_size;
mod clock_wire_resources;
mod nested_layout;
mod nested_shape;
mod paid_initial;
mod paid_local_loops;
mod paid_step_copy;
mod stack_safe_collection_write;
mod stack_safe_post_routes;
mod stack_safe_step_value;
mod task_source_memo;

type ClockReferenceEnumeration = Result<
    (
        Result<(), NotSimulated>,
        Result<
            std::sync::Arc<Vec<filament_exact::ObjectReference>>,
            fsl_eval::simulation::model::ClockDomainRefusal,
        >,
    ),
    fsl_semantics::model::observation::AdmissionFailure,
>;

fn assert_model_key_fields_are_unique(text: &str) {
    let key: Json = serde_json::from_str(text).expect("the model key is JSON");
    let mut records = 0;
    for population in key["semantic"]["entries"]
        .as_array()
        .expect("semantic entries")
    {
        for object in population["value"]["entries"]
            .as_array()
            .expect("population entries")
        {
            let Some(fields) = object["value"]["fields"].as_array() else {
                continue;
            };
            records += 1;
            let mut names = std::collections::BTreeSet::new();
            for field in fields {
                let name = field["name"].as_str().expect("a field name");
                assert!(
                    names.insert(name),
                    "field {name} is emitted more than once: {text}"
                );
            }
        }
    }
    assert!(records > 0, "the control must inspect real model records");
}

fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn wire_type(identity: &str, kind: &str, extra: Json) -> Json {
    let mut node = json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": kind}, "roles": [],
        "origin": origin(identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
    });
    for (name, value) in extra.as_object().expect("extra members") {
        node[name] = value.clone();
    }
    node
}

fn wire_field(name: &str, type_ref: &str) -> Json {
    let identity = ident(&format!("Call/{name}"));
    let unique = type_ref != "ix://filament/native/Clock";
    json!({
        "identity": identity, "name": name, "typeRef": type_ref, "presence": "required",
        "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": unique},
        "origin": origin(&identity),
    })
}

fn phase_type() -> Json {
    let identity = ident("Phase");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0"), constraint("max", "3")]}),
    )
}

fn operation(name: &str, modifies: &[&str]) -> Json {
    let identity = ident(&format!("Call/{name}"));
    json!({
        "identity": identity, "name": name, "params": [], "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {
            "modifies": modifies.iter().map(|field| ident(&format!("Call/{field}"))).collect::<Vec<_>>(),
            "creates": if name == "spawn" { vec![ident("Call")] } else { vec![] },
            "deletes": [],
        },
    })
}

/// `Call`, with the clock `x` when `clocked`.
fn rpc_document(clocked: bool) -> Vec<u8> {
    let extra: &[&str] = &[];
    clocked_document(clocked, extra)
}

/// [`rpc_document`] with the further clock fields `extra`.
fn clocked_document(clocked: bool, extra: &[&str]) -> Vec<u8> {
    let call = ident("Call");
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ]
    .into_iter()
    .map(|(name, meaning)| {
        json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .collect();
    let population = ident("calls");
    let mut fields = vec![
        wire_field("phase", &ident("Phase")),
        wire_field("inflight", "ix://filament/native/Boolean"),
        wire_field("late", "ix://filament/native/Boolean"),
    ];
    if clocked {
        fields.push(wire_field("x", "ix://filament/native/Clock"));
    }
    fields.extend(
        extra
            .iter()
            .map(|name| wire_field(name, "ix://filament/native/Clock")),
    );
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs,
        "types": [
            phase_type(),
            wire_type(&call, "object_type", json!({
                "supertypes": [],
                "fields": fields,
                "operations": [
                    operation("send", if clocked { &["phase", "inflight", "late", "x"] } else { &["phase", "inflight", "late"] }),
                    operation("reply", &["phase", "inflight", "late"]),
                    operation("timeout", &["phase"]),
                    operation("reset", &["phase"]),
                    operation("tick", &[]),
                    operation("work", &[]),
                    operation("spawn", &[]),
                ],
                "relationships": [],
            })),
        ],
        "populations": [{
            "identity": population, "displayName": population,
            "kind": {"module": PACKAGE, "name": "population"},
            "members": [call], "extent": "closed", "origin": origin(&population),
        }],
    })
    .to_string()
    .into_bytes()
}

/// ADR-026 §11's members with the client deadline `t` (in ms) and `extra`
/// declarations.
fn rpc_unit(t: u32, extra: &str) -> String {
    rpc_unit_guarded(t, ">=", extra)
}

/// [`rpc_unit`] with the guards' comparison `guard`: with `>=`, `reply`
/// needs `x >= 1 ms` and `timeout` `x >= T`; with `>`, ADR-026 §11's
/// strict-guard variant, `reply` needs `x > 3 ms` and `timeout` `x > T`.
fn rpc_unit_guarded(t: u32, guard: &str, extra: &str) -> String {
    let reply = if guard == ">" { 3 } else { 1 };
    format!(
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M dense unit ms;\n\
         pre SendIdle using v on M::Call::send {{ self.phase = 0 }}\n\
         post Send using v on M::Call::send {{ \
             self.phase = 1 and self.inflight and not self.late and self.x = 0 ms }}\n\
         pre Reply using v on M::Call::reply {{ self.inflight and self.x {guard} {reply} ms }}\n\
         post Replied using v on M::Call::reply {{ not self.inflight and \
             self.late = (pre(self.phase) = 3) and \
             (pre(self.phase) = 1 implies self.phase = 2) and \
             (pre(self.phase) != 1 implies self.phase = pre(self.phase)) }}\n\
         pre Timeout using v on M::Call::timeout {{ self.phase = 1 and self.x {guard} {t} ms }}\n\
         post TimedOut using v on M::Call::timeout {{ self.phase = 3 }}\n\
         pre Reset using v on M::Call::reset {{ \
             not self.inflight and (self.phase = 2 or self.phase = 3) }}\n\
         post ResetIdle using v on M::Call::reset {{ self.phase = 0 }}\n\
         pre NoTick using v on M::Call::tick {{ false }}\n\
         pre NoWork using v on M::Call::work {{ false }}\n\
         pre NoSpawn using v on M::Call::spawn {{ false }}\n\
         time invariant ServerDeadline when {{ self.inflight }} {{ self.x <= 3 ms }}\n\
         time invariant ClientDeadline when {{ self.phase = 1 }} {{ self.x <= {t} ms }}\n\
         {extra}\n"
    )
}

use crate::support::{UnitSource, World};

fn world(unit_body: &str) -> World {
    world_with("", unit_body)
}

/// [`world`] with the header `profiles` after the model and temporal ones.
fn world_with(profiles: &str, unit_body: &str) -> World {
    world_over(rpc_document(true), profiles, unit_body)
}

/// [`world_with`] over `document`.
fn world_over(document: Vec<u8>, profiles: &str, unit_body: &str) -> World {
    world_holding(document, profiles, unit_body, json!({}))
}

/// [`world_over`] whose initial `Call` also holds the field values
/// `fields`.
fn world_holding(document: Vec<u8>, profiles: &str, unit_body: &str, fields: Json) -> World {
    world_of(
        document,
        profiles,
        unit_body,
        json!([{"key": "c", "type": ident("Call"), "fields": initial_fields(fields)}]),
    )
}

/// [`world_over`] whose initial state holds the `Call` objects `objects`.
fn world_of(document: Vec<u8>, profiles: &str, unit_body: &str, objects: Json) -> World {
    try_world_of(document, profiles, unit_body, objects)
        .unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"))
}

/// [`world_of`], or the refusals S3 gives the unit.
fn try_world_of(
    document: Vec<u8>,
    profiles: &str,
    unit_body: &str,
    objects: Json,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    try_world_of_mode(document, profiles, unit_body, objects, CheckMode::Linked)
}

fn try_world_of_mode(
    document: Vec<u8>,
    profiles: &str,
    unit_body: &str,
    objects: Json,
    mode: CheckMode,
) -> Result<World, Vec<fsl_semantics::check::SemanticCheckRefusal>> {
    let packages = fsl_model_intake::package_input(
        [document.as_slice()],
        crate::shared_bounds(),
        &crate::builder(),
    )
    .unwrap();
    let unit = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.complete/v1\";\n{profiles}\
         model M = \"{PACKAGE}\";\n{unit_body}",
    );
    World::compile(
        &unit,
        &UnitSource {
            authority: "test",
            identity: "fr-231",
            path: "fr-231.native",
        },
        (packages, PACKAGE),
        mode,
        true,
        (&ident("calls"), objects),
    )
}

/// The initial `Call`'s field values: `phase` 0, `inflight` and `late`
/// false, and `extra`.
fn initial_fields(extra: Json) -> Json {
    let mut fields = json!({"phase": {"integer": "0"}, "inflight": {"boolean": false},
        "late": {"boolean": false}});
    for (name, value) in extra.as_object().expect("field values") {
        fields[name] = value.clone();
    }
    fields
}

fn system(world: &World) -> ModelSystem<'_> {
    system_over(world, &["c"])
}

/// [`system`] over the universe `keys`.
fn system_over<'w>(world: &'w World, keys: &[&str]) -> ModelSystem<'w> {
    system_limited(world, keys, 1_000_000)
}

/// [`system_over`] under the expansion bound `max_candidates`.
fn system_limited<'w>(world: &'w World, keys: &[&str], max_candidates: u64) -> ModelSystem<'w> {
    ModelSystem::new(
        model_request(world, keys, max_candidates),
        &mut crate::ctx(),
    )
    .expect("the system admits")
}

fn model_request<'w>(
    world: &'w World,
    keys: &[&str],
    max_candidates: u64,
) -> ModelSimulationRequest<'w> {
    ModelSimulationRequest {
        input: fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        packages: &world.packages,
        snapshots: &world.snapshots,
        initial: vec![world.initial.clone()],
        universes: vec![PopulationUniverse {
            population: DeclarationKey {
                package: PACKAGE.to_owned(),
                node: ident("calls"),
            },
            keys: keys.iter().map(|key| (*key).to_owned()).collect(),
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits { max_candidates },
            emit: fsl_package::EmitLimits::fixture(),
        },
    }
}

fn exact(numerator: i64, denominator: i64) -> Rational {
    crate::support::kernel::rational(Integer::from(numerator), Integer::from(denominator))
        .expect("a rational")
}

/// The transition identity of `operation` on `c`, as the timed subject
/// offers it from the behaviour's last state.
fn transition(
    timed: &TimedSystem<'_, '_>,
    behaviour: &TimedBehaviour,
    name: &str,
) -> ModelTransition {
    let suffix = format!("Call/{name}");
    timed
        .guarded_steps(behaviour.last().state().discrete(), &mut crate::ctx())
        .expect("the state expands")
        .into_iter()
        .find(|step| step.operation().contains(&suffix))
        .unwrap_or_else(|| panic!("`{name}` is enabled by its data precondition"))
        .transition()
        .clone()
}

/// FR-231-AC-1: from `(Idle, x = 0)` a delay of 7 is admissible; after
/// `send`, a delay of 3 is and `3 + 1/1000` is not; `reply` is enabled after
/// a delay of 1 and not after `999/1000`. `send` at 0 then `reply` after
/// `5/2` has time stamps `0, 0, 5/2` and `x = 5/2` at position 2.
#[trace("TC-686", "FR-231-AC-1")]
#[test]
fn rpc_delays_and_steps_read_exact_clock_values() {
    let world = world(&rpc_unit(4, ""));
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    assert_eq!(timed.places().len(), 1);
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    assert!(timed
        .delay(initial, &exact(7, 1), &mut crate::ctx())
        .expect("decided")
        .is_some());

    let mut behaviour = TimedBehaviour::new(initial.clone(), &crate::ctx()).expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send at 0");
    let waiting = behaviour.last().state().clone();
    assert!(timed
        .delay(&waiting, &exact(3, 1), &mut crate::ctx())
        .expect("decided")
        .is_some());
    assert!(timed
        .delay(&waiting, &exact(3001, 1000), &mut crate::ctx())
        .expect("decided")
        .is_none());
    let reply = transition(&timed, &behaviour, "reply");
    let enabled_after = |delay: Rational| {
        let delayed = timed
            .delay(&waiting, &delay, &mut crate::ctx())
            .expect("decided")
            .expect("admissible");
        timed
            .steps(&delayed, &mut crate::ctx())
            .expect("decided")
            .iter()
            .any(|(step, _)| step.transition() == &reply)
    };
    assert!(enabled_after(exact(1, 1)));
    assert!(!enabled_after(exact(999, 1000)));

    behaviour
        .advance(&timed, &exact(5, 2), &reply, &mut crate::ctx())
        .expect("reply after 5/2");
    let stamps: Vec<Rational> = behaviour
        .positions()
        .iter()
        .map(|position| crate::num::copy(position.stamp()))
        .collect();
    assert_eq!(stamps, [exact(0, 1), exact(0, 1), exact(5, 2)]);
    assert_eq!(behaviour.last().state().clocks().values(), [exact(5, 2)]);
    // A delay past the server deadline before `reply` is refused.
    let mut late = TimedBehaviour::new(initial.clone(), &crate::ctx()).expect("admitted");
    late.advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send");
    assert!(matches!(
        late.advance(&timed, &exact(7, 2), &reply, &mut crate::ctx()),
        Err(MoveRefusal::Delay)
    ));
}

/// FR-249-AC-6: a source operation bound by a checked release carries that
/// task activation binding on the corresponding timed successor.
#[trace("TC-704", "FR-249-AC-6")]
#[test]
fn a_timed_source_step_carries_its_checked_task_release_bindings() {
    let world = world(&rpc_unit(
        4,
        "taskset Pair { task a periodic 4 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 1 lo; }\n\
         release Pair.a on M::Call::send;",
    ));
    let [release] = world.package.checked().task_sets().releases() else {
        panic!("one checked release binding");
    };
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx())
        .expect("a timed model")
        .with_task_releases(vec![TaskReleaseBinding::new(
            release.task_set().to_owned(),
            release.task().to_owned(),
            release.operation().key().clone(),
        )]);
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let send = timed
        .guarded_steps(initial.discrete(), &mut crate::ctx())
        .expect("source transitions")
        .into_iter()
        .find(|step| step.operation().contains("Call/send"))
        .expect("the send source transition");
    assert_eq!(send.task_releases().len(), 1);
    assert_eq!(
        (
            send.task_releases()[0].taskset(),
            send.task_releases()[0].task()
        ),
        ("Pair", "a")
    );
}

/// FR-253-AC-1/2 (TC-708): after `send`, the concrete guard windows preserve
/// their exact rational endpoints and the race's tie probabilities match the
/// declared distributions and workload.
#[trace("TC-708", "FR-253-AC-1", "FR-253-AC-2")]
#[test]
fn stochastic_rpc_exposes_checked_delay_windows() {
    let declarations = "delay M::Call::send ~ exponential(rational(1, 1000));\n\
        delay M::Call::reply ~ discrete { 1 ms: 90, 3 ms: 10 };\n\
        delay M::Call::timeout ~ uniform;\n\
        delay M::Call::reset ~ exponential(rational(1, 1000));\n\
        workload Even on M { weight Call::send = 1; weight Call::reply = 1;\n\
          weight Call::timeout = 1; weight Call::reset = 1; weight Call::tick = 1;\n\
          weight Call::work = 1; weight Call::spawn = 1; }";
    let world = world(&rpc_unit(3, declarations));
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let mut behaviour = TimedBehaviour::new(initial, &crate::ctx()).expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send at time zero");

    let windows = timed
        .scheduled_windows(behaviour.last().state(), &mut crate::ctx())
        .expect("exact windows");
    let reply = windows
        .iter()
        .find(|window| window.transition.operation().contains("Call/reply"))
        .expect("reply window");
    assert!(matches!(
        timed.delay_law(reply),
        Some(filament_checked::model::probabilistic::DelayDistribution::Discrete(_))
    ));
    assert_eq!(reply.intervals.len(), 1);
    assert_eq!(reply.intervals[0].lower(), (&exact(1, 1), true));
    assert_eq!(reply.intervals[0].upper(), Some((&exact(3, 1), true)));

    let timeout = windows
        .iter()
        .find(|window| window.transition.operation().contains("Call/timeout"))
        .expect("timeout window");
    assert!(matches!(
        timed.delay_law(timeout),
        Some(filament_checked::model::probabilistic::DelayDistribution::Uniform)
    ));
    assert_eq!(timeout.intervals.len(), 1);
    assert_eq!(timeout.intervals[0].lower(), (&exact(3, 1), true));
    assert_eq!(timeout.intervals[0].upper(), Some((&exact(3, 1), true)));

    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("Even workload");
    let mut seen = BTreeMap::new();
    for seed in 0..512 {
        let race = fsl_eval::simulation::model::sample_timed_race(
            &timed,
            behaviour.last().state(),
            workload,
            fsl_eval::simulation::ChoicePoint {
                seed,
                trace: 0,
                step: 0,
                choice: 0,
            },
            8,
            &mut crate::ctx(),
        )
        .expect("the stochastic race draws");
        let path: Vec<_> = race
            .steps
            .iter()
            .map(|step| {
                let transition = step.transition.operation();
                let operation = if transition.contains("Call/reply") {
                    "reply"
                } else if transition.contains("Call/timeout") {
                    "timeout"
                } else {
                    panic!("unexpected tied operation {transition}")
                };
                (operation.to_owned(), crate::num::text(&step.delay))
            })
            .collect();
        seen.insert(path, race.probability);
    }
    assert_eq!(
        seen.get(&vec![("reply".to_owned(), crate::num::text(&exact(1, 1)))])
            .map(|probability| &**probability),
        Some(&exact(9, 10))
    );
    assert_eq!(
        seen.get(&vec![("reply".to_owned(), crate::num::text(&exact(3, 1)))])
            .map(|probability| &**probability),
        Some(&exact(1, 20))
    );
    assert_eq!(
        seen.get(&vec![
            ("timeout".to_owned(), crate::num::text(&exact(3, 1))),
            ("reply".to_owned(), crate::num::text(&exact(0, 1))),
        ])
        .map(|probability| &**probability),
        Some(&exact(1, 20))
    );

    // FR-254-AC-2 (TC-709): the repeated timed sampler carries exact delays
    // on every sampled transition and stops before crossing its horizon.
    let timed_sample = fsl_eval::simulation::model::sample_timed(
        &timed,
        behaviour.last().state(),
        workload,
        fsl_eval::simulation::ChoicePoint {
            seed: 7,
            trace: 0,
            step: 0,
            choice: 0,
        },
        8,
        (&exact(3, 1), 100),
        &mut crate::ctx(),
    )
    .expect("timed sample within horizon");
    assert!(timed_sample.steps.iter().all(|step| step.delay.is_some()));
    assert!(!timed_sample.steps.is_empty());
    assert!(crate::num::order(timed_sample.run.last().stamp(), &exact(3, 1)).is_le());

    let mut replied = TimedBehaviour::new(
        timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0),
        &crate::ctx(),
    )
    .expect("admitted");
    let send = transition(&timed, &replied, "send");
    replied
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send");
    let reply = transition(&timed, &replied, "reply");
    replied
        .advance(&timed, &exact(1, 1), &reply, &mut crate::ctx())
        .expect("reply");
    let reset = timed
        .scheduled_windows(replied.last().state(), &mut crate::ctx())
        .expect("reset window")
        .into_iter()
        .find(|window| window.transition.operation().contains("Call/reset"))
        .expect("reset is enabled");
    let exponential = filament_checked::model::probabilistic::DelayDistribution::Exponential {
        rate: exact(1, 1000),
    };
    let first = fsl_eval::simulation::draw_timed_delay(
        &exponential,
        &reset.intervals,
        fsl_eval::simulation::ChoicePoint {
            seed: 5,
            trace: 7,
            step: 2,
            choice: 0,
        },
        8,
        &crate::ctx(),
    )
    .expect("a conditioned exponential draw");
    let replayed = fsl_eval::simulation::draw_timed_delay(
        &exponential,
        &reset.intervals,
        fsl_eval::simulation::ChoicePoint {
            seed: 5,
            trace: 7,
            step: 2,
            choice: 0,
        },
        8,
        &crate::ctx(),
    )
    .expect("the same draw recomputes");
    assert_eq!(first, replayed);
}

/// FR-254-AC-3 (TC-709): the per-sample transition budget stops a trace that
/// needs a second operation before its timed horizon.
#[trace("TC-709", "FR-254-AC-3")]
#[test]
fn timed_sample_stops_at_its_transition_budget() {
    let declarations = "delay M::Call::send ~ discrete { 0 ms: 1 };\n\
        delay M::Call::reply ~ discrete { 1 ms: 1 };\n\
        delay M::Call::timeout ~ discrete { 1 ms: 1 };\n\
        delay M::Call::reset ~ discrete { 0 ms: 1 };\n\
        workload Even on M { weight Call::send = 1; weight Call::reply = 1;\n\
          weight Call::timeout = 1; weight Call::reset = 1; weight Call::tick = 1;\n\
          weight Call::work = 1; weight Call::spawn = 1; }";
    let world = world(&rpc_unit(3, declarations));
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("Even workload");
    assert!(matches!(
        fsl_eval::simulation::model::sample_timed(
            &timed,
            &initial,
            workload,
            fsl_eval::simulation::ChoicePoint {
                seed: 7,
                trace: 0,
                step: 0,
                choice: 0,
            },
            8,
            (&exact(100, 1), 1),
            &mut crate::ctx(),
        ),
        Err(fsl_eval::simulation::model::TimedSampleStop::MaxSampleSteps)
    ));
}

/// FR-253-AC-4/FR-254-AC-3 (TC-708, TC-709): the race exposes a free-delay
/// identity as a scheduler choice after sampling the stochastic reply delay;
/// statistical sampling then refuses that MDP state as NotStochastic.
#[trace("TC-708", "FR-253-AC-4", "TC-709", "FR-254-AC-3")]
#[test]
fn timed_sampling_refuses_a_free_delay_race() {
    let declarations = "delay M::Call::send ~ exponential(rational(1, 1000));\n\
        delay M::Call::reply ~ discrete { 1 ms: 90, 3 ms: 10 };\n\
        delay M::Call::reset ~ exponential(rational(1, 1000));\n\
        workload Even on M { weight Call::send = 1; weight Call::reply = 1;\n\
          weight Call::timeout = 1; weight Call::reset = 1; weight Call::tick = 1;\n\
          weight Call::work = 1; weight Call::spawn = 1; }";
    let world = world(&rpc_unit(3, declarations));
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let mut behaviour = TimedBehaviour::new(initial, &crate::ctx()).expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send at time zero");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("Even")
        .expect("Even workload");
    let scheduler_choice = (0..512)
        .find_map(|seed| {
            let race = fsl_eval::simulation::model::sample_timed_race(
                &timed,
                behaviour.last().state(),
                workload,
                fsl_eval::simulation::ChoicePoint {
                    seed,
                    trace: 0,
                    step: 0,
                    choice: 0,
                },
                8,
                &mut crate::ctx(),
            )
            .expect("a free-delay race is represented as a scheduler choice");
            let choice = race.scheduler_choice?;
            choice
                .draws
                .iter()
                .any(|draw| {
                    draw.transition.operation().contains("Call/reply")
                        && draw.delay == crate::boxed(exact(3, 1))
                })
                .then_some(choice)
        })
        .expect("a reply draw at 3 exposes the timeout scheduler choice");
    assert_eq!(scheduler_choice.draws.len(), 1);
    assert_eq!(scheduler_choice.draws[0].delay, crate::boxed(exact(3, 1)));
    assert_eq!(scheduler_choice.free_delays.len(), 1);
    let timeout = &scheduler_choice.free_delays[0];
    assert!(timeout.transition.operation().contains("Call/timeout"));
    assert!(timeout.delay_law.is_none());
    assert_eq!(timeout.intervals.len(), 1);
    assert_eq!(timeout.intervals[0].lower(), (&exact(3, 1), true));
    assert_eq!(timeout.intervals[0].upper(), Some((&exact(3, 1), true)));

    assert!(matches!(
        fsl_eval::simulation::model::sample_timed(
            &timed,
            behaviour.last().state(),
            workload,
            fsl_eval::simulation::ChoicePoint {
                seed: 7,
                trace: 0,
                step: 0,
                choice: 0,
            },
            8,
            (&exact(4, 1), 100),
            &mut crate::ctx(),
        ),
        Err(fsl_eval::simulation::model::TimedSampleStop::Race(
            fsl_eval::simulation::model::TimedRaceStop::NotStochastic { identity, .. }
        )) if identity.operation().contains("Call/timeout")
    ));
}

/// FR-236-AC-1's state key half (TC-691): over `Rpc` with `T = 3 ms`, the steps of
/// `NoLateReply`'s counterexample, `send` after 0, `timeout` after 3 and
/// `reply` after 0, reach post-states whose FR-236 state key changes when only
/// the resulting clock value changes, and is equal for an equal timed state.
/// The counterexample's steps and delays are the zone search's
/// (`fsl-analyze` `zone_search`), which writes this state key as each step's
/// `post_state`; its steps, delays and `trace_position` are asserted there.
#[trace("TC-691", "FR-236-AC-1")]
#[test]
fn a_timed_post_state_key_changes_with_its_clock_value_alone() {
    let world = world(&rpc_unit(3, ""));
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let mut behaviour = TimedBehaviour::new(initial.clone(), &crate::ctx()).expect("admitted");
    for (operation, delay) in [("send", 0), ("timeout", 3), ("reply", 0)] {
        let step = transition(&timed, &behaviour, operation);
        behaviour
            .advance(&timed, &exact(delay, 1), &step, &mut crate::ctx())
            .unwrap_or_else(|refusal| panic!("{operation} after {delay}: {refusal:?}"));
    }
    let posts: Vec<_> = behaviour.positions()[1..]
        .iter()
        .map(|position| position.state().clone())
        .collect();
    assert_eq!(posts.len(), 3);
    for (index, post) in posts.iter().enumerate() {
        let state_key = timed.state_key(post, &crate::ctx()).expect("a state_key");
        assert_eq!(
            timed
                .state_key(&post.clone(), &crate::ctx())
                .expect("a state_key"),
            state_key,
            "step {index}: an equal timed state has an equal state_key"
        );
        let shifted = TimedState::new(
            post.discrete().clone(),
            post.clocks()
                .delayed(&exact(1, 2), crate::shared_bounds(), &crate::builder())
                .expect("admitted"),
        );
        assert_ne!(
            timed
                .state_key(&shifted, &crate::ctx())
                .expect("a state_key"),
            state_key,
            "step {index}: only the clock value changed"
        );
    }
    assert_eq!(posts[0].clocks().values(), [exact(0, 1)]);
    assert_eq!(posts[1].clocks().values(), [exact(3, 1)]);
}

/// The current shared closure cannot store two population occurrences with
/// the same native object identity. Admission names that boundary explicitly;
/// one population and two populations with distinct owner keys still admit.
#[trace("TC-464")]
#[test]
fn same_type_populations_refuse_colliding_owner_keys_before_clock_evaluation() {
    let mut document: Json = serde_json::from_slice(&clocked_document(true, &[])).expect("JSON");
    let mut archive = document["populations"][0].clone();
    archive["identity"] = json!(ident("archive"));
    archive["displayName"] = json!(ident("archive"));
    document["populations"]
        .as_array_mut()
        .expect("populations")
        .push(archive);
    let mut world = world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        "dimension Time; unit ms : Time = rational(1, 1); time M dense unit ms;",
        json!({}),
    );
    let (single, _) = fsl_semantics::model::observation::admit_current_snapshot(
        world.package.model_inputs(),
        world.package.checked().scope().types(),
        &world.packages,
        ModelNormalizationLimits::default(),
        &world.snapshots,
        &world.initial,
        ObservationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("the one-population control admits before the repeated owner is added");
    assert_eq!(
        single
            .population_members(&fsl_semantics::model::key::PopulationKey::decode(ident(
                "calls"
            )))
            .expect("calls")
            .len(),
        1
    );
    let mut snapshot: Json =
        serde_json::from_slice(world.snapshots.get(&world.initial).expect("snapshot"))
            .expect("JSON");
    let mut archive = snapshot["populations"][0].clone();
    archive["population"] = json!(ident("archive"));
    snapshot["populations"]
        .as_array_mut()
        .expect("populations")
        .push(archive);
    world.snapshots.insert(
        world.initial.clone(),
        serde_json::to_vec(&snapshot).expect("JSON"),
    );
    let failure = fsl_semantics::model::observation::admit_current_snapshot(
        world.package.model_inputs(),
        world.package.checked().scope().types(),
        &world.packages,
        ModelNormalizationLimits::default(),
        &world.snapshots,
        &world.initial,
        ObservationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect_err("equal native owner identities need population-qualified storage");
    let fsl_semantics::model::observation::AdmissionFailure::Refused(record) = failure else {
        panic!("the current boundary is a typed refusal: {failure:?}");
    };
    assert_eq!(record.catalog.code(), "unknown_required_feature");
    assert_eq!(record.catalog.cause(), "unsupported-feature");
    assert_eq!(
        record.fields.get("reason").map(String::as_str),
        Some("population-qualified-object-identity")
    );
    assert_eq!(record.fields.get("population"), Some(&ident("archive")));
    assert_eq!(record.fields.get("other_population"), Some(&ident("calls")));
    assert_eq!(record.fields.get("object").map(String::as_str), Some("c"));
    assert_eq!(
        record.path,
        [
            fsl_semantics::model::observation::PathStep::Field("populations".to_owned()),
            fsl_semantics::model::observation::PathStep::Index(1),
        ]
    );

    snapshot["populations"][1]["objects"][0]["key"] = json!("d");
    world.snapshots.insert(
        world.initial.clone(),
        serde_json::to_vec(&snapshot).expect("JSON"),
    );
    let (environment, _) = fsl_semantics::model::observation::admit_current_snapshot(
        world.package.model_inputs(),
        world.package.checked().scope().types(),
        &world.packages,
        ModelNormalizationLimits::default(),
        &world.snapshots,
        &world.initial,
        ObservationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("two explicit populations with distinct native keys admit");
    let calls = environment
        .population_members(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "calls",
        )))
        .expect("calls");
    let archive = environment
        .population_members(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "archive",
        )))
        .expect("archive");
    assert_eq!(calls.len(), 1);
    assert_eq!(archive.len(), 1);
    assert_eq!(calls[0].object().as_str(), "c");
    assert_eq!(archive[0].object().as_str(), "d");
    assert_eq!(calls[0].object_type(), archive[0].object_type());
    assert_eq!(calls[0].universe(), archive[0].universe());
    assert_ne!(calls[0], archive[0]);
    assert_ne!(
        environment.population_node(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "calls"
        ))),
        environment.population_node(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "archive"
        )))
    );
}

/// A reference field's population is the explicit target population, while
/// its lookup address retains the different population that holds the field.
#[trace("TC-464")]
#[test]
fn raw_reference_field_origins_keep_the_target_population_beside_the_holder() {
    use fsl_semantics::model::object_environment::ReferenceOriginLocus;
    use fsl_semantics::model::observation::PathStep;

    let mut document: Json = serde_json::from_slice(&clocked_document(false, &[])).expect("JSON");
    let mut peer = wire_field("peer", &ident("Call"));
    peer["presence"] = json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("fields")
        .push(peer);
    let mut archive = document["populations"][0].clone();
    archive["identity"] = json!(ident("archive"));
    archive["displayName"] = json!(ident("archive"));
    archive["origin"] = origin(&ident("archive"));
    document["populations"]
        .as_array_mut()
        .expect("populations")
        .push(archive);
    // No owner expression or operation-root clause chooses between these
    // populations. Both are admitted through the public snapshot boundary.
    let mut world = world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        "",
        json!({
            "peer": {"present":{"reference":{"population":ident("archive"),"key":"d"}}}
        }),
    );
    let mut snapshot: Json =
        serde_json::from_slice(world.snapshots.get(&world.initial).expect("snapshot"))
            .expect("JSON");
    let mut archive = snapshot["populations"][0].clone();
    archive["population"] = json!(ident("archive"));
    archive["objects"][0]["key"] = json!("d");
    archive["objects"][0]["fields"]["peer"] = json!({"absent":{}});
    snapshot["populations"]
        .as_array_mut()
        .expect("populations")
        .push(archive);
    world.snapshots.insert(
        world.initial.clone(),
        serde_json::to_vec(&snapshot).expect("JSON"),
    );
    let (environment, _) = fsl_semantics::model::observation::admit_current_snapshot(
        world.package.model_inputs(),
        world.package.checked().scope().types(),
        &world.packages,
        ModelNormalizationLimits::default(),
        &world.snapshots,
        &world.initial,
        ObservationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("legally admitted same-type populations with different owner keys");
    let calls = environment
        .population_members(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "calls",
        )))
        .expect("calls");
    let archive = environment
        .population_members(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "archive",
        )))
        .expect("archive");
    assert_eq!(calls.len(), 1);
    assert_eq!(archive.len(), 1);
    assert_eq!(calls[0].object_type(), archive[0].object_type());
    assert_eq!(calls[0].universe(), archive[0].universe());
    let holder = environment
        .population_node(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "calls",
        )))
        .expect("declared holder");
    let target = environment
        .population_node(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "archive",
        )))
        .expect("declared target");
    assert_ne!(holder, target);
    let field = world
        .package
        .checked()
        .scope()
        .types()
        .attribute(calls[0].object_type().clone(), "peer")
        .expect("actual admitted peer field")
        .identity();
    let origins = environment
        .field_reference_origins(holder, "c", &field)
        .expect("retained field origin");
    assert_eq!(origins.occurrence_count(), 1);
    assert_eq!(
        origins.population_at_path(&[PathStep::OptionValue]),
        Some(target)
    );
    assert_eq!(origins.unavailable_count(), 0);
    assert!(
        matches!(origins.locus(), Some(ReferenceOriginLocus::ObjectField { population, owner, field: original }) if population == holder && owner == "c" && original == &field)
    );
    assert!(
        environment
            .field_reference_origins(target, "d", &field)
            .is_none(),
        "absent peer has no invented origin"
    );
    assert!(
        environment
            .field_reference_origins(target, "c", &field)
            .is_none(),
        "a different population is not the field's holder"
    );
}

/// A deep record/Option spine above a wide reference sequence retains the
/// spine once. Public admission and stable selection preserve the explicitly
/// different target population at every sequence position.
#[trace("TC-464")]
#[test]
fn raw_reference_origins_share_deep_prefixes_across_a_wide_sequence() {
    use fsl_semantics::model::observation::PathStep;
    const DEPTH: usize = 8;
    const WIDTH: usize = 16;
    let mut document: Json = serde_json::from_slice(&clocked_document(false, &[])).expect("JSON");
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(json!({
            "kind": {"module": PACKAGE, "name": "value_record"}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning::RECORD_VALUE_TYPE}
        }));
    for level in 0..DEPTH {
        let name = format!("Links{level}");
        let field_name = if level == 0 { "refs" } else { "next" };
        let target = if level == 0 {
            ident("Call")
        } else {
            ident(&format!("Links{}", level - 1))
        };
        let mut field = wire_field(field_name, &target);
        let member = ident(&format!("{name}/{field_name}"));
        field["identity"] = json!(member);
        field["origin"] = origin(&member);
        if level == 0 {
            field["multiplicity"] = json!({"lower":0,"upper":WIDTH,"ordered":true,"unique":false});
        } else {
            field["presence"] = json!("optional");
        }
        document["types"]
            .as_array_mut()
            .expect("types")
            .push(wire_type(
                &ident(&name),
                "value_record",
                json!({"fields":[field]}),
            ));
    }
    let mut links = wire_field("links", &ident(&format!("Links{}", DEPTH - 1)));
    links["presence"] = json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(links);
    let mut archive = document["populations"][0].clone();
    archive["identity"] = json!(ident("archive"));
    archive["displayName"] = json!(ident("archive"));
    archive["origin"] = origin(&ident("archive"));
    document["populations"]
        .as_array_mut()
        .expect("populations")
        .push(archive);
    let reference = json!({"reference":{"population":ident("archive"),"key":"d"}});
    let mut value = json!({"record":{"type":ident("Links0"),"fields":{
        "refs":{"sequence":vec![reference; WIDTH]}
    }}});
    for level in 1..DEPTH {
        value = json!({"record":{"type":ident(&format!("Links{level}")),"fields":{
            "next":{"present":value}
        }}});
    }
    let mut world = world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        "",
        json!({"links":{"present":value}}),
    );
    let mut snapshot: Json =
        serde_json::from_slice(world.snapshots.get(&world.initial).expect("snapshot"))
            .expect("JSON");
    let mut archive = snapshot["populations"][0].clone();
    archive["population"] = json!(ident("archive"));
    archive["objects"][0]["key"] = json!("d");
    archive["objects"][0]["fields"]["links"] = json!({"absent":{}});
    snapshot["populations"]
        .as_array_mut()
        .expect("populations")
        .push(archive);
    world.snapshots.insert(
        world.initial.clone(),
        serde_json::to_vec(&snapshot).expect("JSON"),
    );
    let (environment, _) = fsl_semantics::model::observation::admit_current_snapshot(
        world.package.model_inputs(),
        world.package.checked().scope().types(),
        &world.packages,
        ModelNormalizationLimits::default(),
        &world.snapshots,
        &world.initial,
        ObservationLimits::default(),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("actual nested reference input admits");
    let holder = environment
        .population_node(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "calls",
        )))
        .expect("holder");
    let target = environment
        .population_node(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "archive",
        )))
        .expect("target");
    assert_ne!(holder, target);
    let owner = &environment
        .population_members(&fsl_semantics::model::key::PopulationKey::decode(ident(
            "calls",
        )))
        .expect("calls")[0];
    let field = world
        .package
        .checked()
        .scope()
        .types()
        .attribute(owner.object_type().clone(), "links")
        .expect("links")
        .identity();
    let origins = environment
        .field_reference_origins(holder, "c", &field)
        .expect("retained origins");
    assert_eq!(origins.occurrence_count(), WIDTH);
    assert!(
        origins.prefix_count() <= 2 * DEPTH + WIDTH + 2,
        "shared spine, not WIDTH copies of DEPTH ancestors"
    );
    let mut selected = origins.select(&PathStep::OptionValue);
    for _ in 1..DEPTH {
        selected = selected
            .select(&PathStep::Field("next".to_owned()))
            .select(&PathStep::OptionValue);
    }
    selected = selected.select(&PathStep::Field("refs".to_owned()));
    for index in 0..WIDTH {
        let leaf = selected.select(&PathStep::Index(index));
        assert_eq!(leaf.population(), Some(target));
        assert!(leaf.unavailable_selection().is_none());
        let path = leaf.selected_path();
        assert_eq!(path.first(), Some(&PathStep::OptionValue));
        assert_eq!(path.last(), Some(&PathStep::Index(index)));
        assert_eq!(leaf.locus(), origins.locus());
    }
    assert!(selected
        .select(&PathStep::Index(WIDTH))
        .population()
        .is_none());
}

fn clock_reference_domain_world(document: Json, unit: &str) -> World {
    clock_reference_domain_world_with(document, "", unit)
}

/// [`clock_reference_domain_world`] under the extra unit `profiles`.
fn clock_reference_domain_world_with(mut document: Json, profiles: &str, unit: &str) -> World {
    let mut reference = wire_type(
        &ident("ClockRef"),
        "unused",
        json!({"target": "ix://filament/native/Clock"}),
    );
    reference["kind"] = json!("reference");
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(reference);
    let mut reference_field = wire_field("r", &ident("ClockRef"));
    reference_field["presence"] = json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("fields")
        .push(reference_field);
    document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
        .push(operation("point", &["r"]));
    // Bootstrap without an external place ID. The postcondition restores
    // the required-field post-state domain the fixture originally tested.
    let unit = format!("{unit}\npost PointPresent using v on M::Call::point {{ present(self.r) }}");
    let mut world = world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        profiles,
        &unit,
        json!({}),
    );
    let mut snapshot: Json =
        serde_json::from_slice(world.snapshots.get(&world.initial).expect("snapshot"))
            .expect("JSON");
    snapshot["populations"][0]["objects"][0]["fields"]["r"] = json!({"absent": {}});
    world.snapshots.insert(
        world.initial.clone(),
        serde_json::to_vec(&snapshot).expect("JSON"),
    );
    world
}

fn unbounded_clock_reference_document() -> Json {
    let mut document: Json =
        serde_json::from_slice(&clocked_document(true, &["y", "q"])).expect("JSON");
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("fields");
    let q = fields
        .iter_mut()
        .find(|field| field["name"] == "q")
        .expect("q");
    q["multiplicity"] = json!({"lower": 0, "ordered": true, "unique": false});
    let document: Json = serde_json::from_slice(&ungranted(
        serde_json::to_vec(&document).expect("JSON"),
        &["q"],
    ))
    .expect("JSON");
    document
}

/// Clock-reference data members enumerate on the Source route (FR-106): the
/// domain holds exactly the canonical identities of the declared scalar places
/// `x` and `y` of the admitted owner `c`; an unbounded collection slot `q`
/// refuses the domain and returns `RequiresBound` naming its
/// `ClockReferenceDomain`.
#[trace("FR-106-AC-78", "FR-106-AC-80", "TC-3084")]
#[test]
fn clock_reference_enumeration_on_the_source_route() {
    fn bounds<'a>(
        world: &'a World,
        input: fsl_eval::simulation::model::ModelCheckInput<'a>,
    ) -> ClockReferenceEnumeration {
        let result = ModelSystem::new(
            ModelSimulationRequest {
                input,
                packages: &world.packages,
                snapshots: &world.snapshots,
                initial: vec![world.initial.clone()],
                universes: vec![PopulationUniverse {
                    population: DeclarationKey {
                        package: PACKAGE.to_owned(),
                        node: ident("calls"),
                    },
                    keys: vec!["c".to_owned()],
                }],
                limits: fsl_eval::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 100,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            },
            &mut crate::ctx(),
        );
        result.map(|system| {
            (
                fsl_eval::simulation::model::check_model_bounds(
                    &system,
                    BOUND_POSITIONS,
                    &crate::ctx(),
                ),
                system.clock_reference_identities(&crate::ctx()),
            )
        })
    }
    for (document, bounded) in [
        (
            serde_json::from_slice(&clocked_document(true, &["y"])).expect("JSON"),
            true,
        ),
        (unbounded_clock_reference_document(), false),
    ] {
        let world = clock_reference_domain_world(document, &only(&["point"], ""));
        let result = bounds(
            &world,
            fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        )
        .expect("source Clock-reference data members construct");
        let (result, identities) = result;
        let source_domain = domain_texts(&identities);
        if bounded {
            assert!(result.is_ok(), "{result:?}");
            let mut found: Vec<String> = identities
                .expect("a bounded domain enumerates")
                .iter()
                .map(|reference| reference.object().as_str().to_owned())
                .collect();
            found.sort();
            let mut expected = vec![place_oracle("c", "x"), place_oracle("c", "y")];
            expected.sort();
            assert_eq!(found, expected, "exactly the declared scalar places");
        } else {
            assert!(
                matches!(
                    identities,
                    Err(
                        fsl_eval::simulation::model::ClockDomainRefusal::UnboundedSlot {
                            slot: 0,
                            ..
                        }
                    )
                ),
                "an unbounded slot refuses the domain: {identities:?}"
            );
            let Err(NotSimulated::RequiresBound(required)) = result else {
                panic!("an unbounded clock slot requires a bound: {result:?}");
            };
            assert!(required.domains.is_none() && required.capacities.is_empty());
            let [site] = required.clock_references.as_slice() else {
                panic!("one clock-reference site: {:?}", required.clock_references);
            };
            assert_eq!(site.slot, vec![1]);
            let filament_semantic_value::bound::DomainKey::Node { path, .. } = &site.member else {
                panic!("a node member: {:?}", site.member);
            };
            assert_eq!(path, &vec![0, 4, 0]);
        }
        let read = fsl_package::read_evaluation_package(
            &world.package,
            fsl_semantics::library::LibraryName::new(world.package.checked().package_name())
                .expect("actual package name"),
            &world.packages,
            fsl_package::V2ReadLimits::fixture(),
            fsl_package::EmitLimits::fixture(),
        )
        .expect("the actual emitted package is admitted");
        let emission = fsl_package::emit(
            &world.package,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
        )
        .expect("emits");
        let rows = fsl_package::identity_rows(
            &emission,
            read.admitted(),
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("actual identity rows");
        let equality = fsl_package::equality_witness(
            &emission,
            read.admitted(),
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("actual equality witness");
        let bare = fsl_package::BarePackage::new(read.admitted())
            .with_supply(
                fsl_package::BareSupply {
                    identities: &rows,
                    equality: Some(&equality),
                },
                &crate::support::route::bounds(),
                &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
            )
            .expect("the admitted supply joins")
            .with_call_model(
                &world.packages,
                ModelNormalizationLimits::default(),
                crate::shared_bounds(),
                &crate::builder(),
            )
            .expect("admitted");
        let input = fsl_eval::simulation::model::PackageModelInput::of_timed_trace(
            &bare,
            &world.packages,
            ModelNormalizationLimits::default(),
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("actual bare model input");
        // The Bare route enumerates the same Clock-reference domain as the
        // Source route (QSL-2776).
        let (_, bare_identities) =
            bounds(&world, input.input()).expect("Bare Clock-reference data members construct");
        assert_eq!(domain_texts(&bare_identities), source_domain);
    }
}

/// FR-106 AC-72: the Source route retains clock-place identities in scalar,
/// optional and sequence fields, scoped to each admitted owner.
#[trace("FR-106-AC-72", "TC-3084")]
#[test]
fn source_clock_reference_admission_retains_values_per_owner() {
    let world = transported_clock_world();
    let system = system_over(&world, &["c1", "c2"]);
    let initial = &system
        .initial_states(&crate::ctx())
        .expect("the fixture native initial domain constructs")[0];
    assert_transported_clock_values(initial.state());
}

/// FR-106 AC-72: the Bare model-check route retains the same transported
/// clock-place identities the Source route does (QSL-2776).
#[trace("FR-106-AC-72")]
#[test]
fn bare_clock_reference_admission_retains_values_per_owner() {
    let world = transported_clock_world();
    with_bare_system(&world, true, |system| {
        let system = system.expect("the Bare route admits transported clock data");
        let initial = &system
            .initial_states(&crate::ctx())
            .expect("the Bare native initial domain constructs")[0];
        assert_transported_clock_values(initial.state());
    });
}

/// FR-106 AC-72: simulation reconstructs the selected Call representation
/// from the supplied model package. Direct Bare snapshot admission without
/// that representation still refuses `missing-type-representation`.
#[trace("FR-106-AC-72")]
#[test]
fn bare_clock_reference_simulation_reconstructs_the_selected_call_representation() {
    let world = transported_clock_world();
    with_bare(&world, |bare| {
        let admission = bare
            .admit_protocol_observation(
                &bare.model_selections()[0],
                fsl_package_read::ModelDocuments {
                    packages: &world.packages,
                    limits: ModelNormalizationLimits::default(),
                },
                fsl_package_read::SnapshotProvision {
                    snapshots: &world.snapshots,
                    selected: &world.initial,
                    limits: ObservationLimits::default(),
                },
                crate::shared_bounds(),
                &crate::builder(),
            )
            .expect("the route bounds admit the observation");
        let filament_semantic_value::admission::ObservationAdmission::Refused(record) = admission
        else {
            panic!("direct Bare admission without its Call representation refuses");
        };
        assert_eq!(record.catalog.code(), "unknown_required_feature");
        assert_eq!(record.catalog.cause(), "unsupported-feature");
        assert_eq!(
            record.fields.get("reason").map(String::as_str),
            Some("missing-type-representation")
        );
    });
    with_bare_system(&world, false, |system| {
        let system = system.expect("simulation retains the supplied normalized Call owner");
        let initial = &system
            .initial_states(&crate::ctx())
            .expect("the reconstructed domain constructs")[0];
        assert_transported_clock_values(initial.state());
    });
}

/// `world`'s emitted package read as a Bare package, with or without its
/// `Call` model selected, and the model system its model-check input admits
/// over `c1` and `c2`, handed to `check`.
fn with_bare_system<R>(
    world: &World,
    call_model: bool,
    check: impl FnOnce(
        Result<ModelSystem<'_>, fsl_semantics::model::observation::AdmissionFailure>,
    ) -> R,
) -> R {
    with_bare(world, |mut bare| {
        if call_model {
            bare = bare
                .with_call_model(
                    &world.packages,
                    ModelNormalizationLimits::default(),
                    crate::shared_bounds(),
                    &crate::builder(),
                )
                .expect("admitted");
        }
        let input = fsl_eval::simulation::model::PackageModelInput::of_timed_trace(
            &bare,
            &world.packages,
            ModelNormalizationLimits::default(),
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("actual bare model input");
        let request = ModelSimulationRequest {
            input: input.input(),
            ..model_request(world, &["c1", "c2"], 1_000_000)
        };
        check(ModelSystem::new(request, &mut crate::ctx()))
    })
}

fn with_bare<R>(world: &World, check: impl FnOnce(fsl_package::BarePackage<'_>) -> R) -> R {
    let read = fsl_package::read_evaluation_package(
        &world.package,
        fsl_semantics::library::LibraryName::new(world.package.checked().package_name())
            .expect("actual package name"),
        &world.packages,
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
    )
    .expect("the actual emitted package is admitted");
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("emits");
    let rows = fsl_package::identity_rows(
        &emission,
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("actual identity rows");
    let equality = fsl_package::equality_witness(
        &emission,
        read.admitted(),
        &crate::support::route::bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .expect("actual equality witness");
    let bare = fsl_package::BarePackage::new(read.admitted())
        .with_supply(
            fsl_package::BareSupply {
                identities: &rows,
                equality: Some(&equality),
            },
            &crate::support::route::bounds(),
            &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
        )
        .expect("the admitted supply joins");
    check(bare)
}

mod imported_queries;

/// The `Call` world whose `c1` and `c2` store the actual `place/v2`
/// identities of their own `x` and `y` in scalar, optional and sequence
/// `Reference<Clock>` fields.
fn transported_clock_world() -> World {
    let mut document: Json = serde_json::from_slice(&clocked_document(true, &["y"])).expect("JSON");
    let mut reference = wire_type(
        &ident("ClockRef"),
        "unused",
        json!({"target": "ix://filament/native/Clock"}),
    );
    reference["kind"] = json!("reference");
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(reference);

    let scalar = wire_field("r", &ident("ClockRef"));
    let mut optional = wire_field("maybe", &ident("ClockRef"));
    optional["presence"] = json!("optional");
    let mut sequence = wire_field("refs", &ident("ClockRef"));
    sequence["multiplicity"] = json!({
        "lower": 1,
        "upper": 2,
        "ordered": true,
        "unique": false
    });
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .extend([scalar, optional, sequence]);

    let place = |owner: &str, field: &str| {
        json!({"reference": {
            "population": ident("calls"),
            "key": place_oracle(owner, field)
        }})
    };
    let object = |key: &str| {
        json!({
            "key": key,
            "type": ident("Call"),
            "fields": initial_fields(json!({
                "r": place(key, "x"),
                "maybe": {"present": place(key, "y")},
                "refs": {"sequence": [place(key, "x"), place(key, "y")]}
            }))
        })
    };
    world_of(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        &only(&["point"], ""),
        json!([object("c1"), object("c2")]),
    )
}

fn assert_transported_clock_values(state: &fsl_semantics::model::state::ModelState) {
    let text = |value: &filament_exact::Value| match value {
        filament_exact::Value::ClockReference(reference) => reference.text().to_owned(),
        filament_exact::Value::Reference(reference) => reference.object().as_str().to_owned(),
        other => panic!("a retained clock-place identity, got {other:?}"),
    };
    let population = ident("calls");
    let objects = &state.populations[&DeclarationKey {
        package: PACKAGE.to_owned(),
        node: population,
    }];
    for owner in ["c1", "c2"] {
        let fields = &objects[owner].fields;
        let scalar = fields
            .iter()
            .find(|(key, _)| key.node == ident("Call/r"))
            .map(|(_, value)| text(value))
            .expect("required scalar clock reference");
        assert_eq!(scalar, place_oracle(owner, "x"));

        let optional = fields
            .iter()
            .find(|(key, _)| key.node == ident("Call/maybe"))
            .map(|(_, value)| text(value))
            .expect("present optional clock reference");
        assert_eq!(optional, place_oracle(owner, "y"));

        let sequence = fields
            .iter()
            .find(|(key, _)| key.node == ident("Call/refs"))
            .map(|(_, value)| match &**value {
                filament_exact::Value::Collection(collection) => {
                    collection.elements().iter().map(text).collect::<Vec<_>>()
                }
                other => panic!("a sequence of clock references, got {other:?}"),
            })
            .expect("clock-reference sequence");
        assert_eq!(
            sequence,
            vec![place_oracle(owner, "x"), place_oracle(owner, "y")]
        );
    }
    assert_ne!(
        place_oracle("c1", "x"),
        place_oracle("c2", "x"),
        "identical place templates remain distinct for different owners"
    );
}

/// Ordinary protocol preflight retains every binder domain and the
/// classifier's resource precedence beside native clock-place simulation.
#[trace("FR-215-AC-4")]
#[test]
fn protocol_preflight_retains_generic_domains_beside_native_clock_places() {
    use filament_semantic_value::bound::DomainKey;
    use fsl_eval::simulation::protocol::{check_protocol_bounds, Capacities};
    use fsl_foundation::bound::DomainKind;
    let world = world_with(
        "profile p = \"filament.protocol.finite-global/v1\";\n",
        &only(
            &[],
            r#"
record Count { a: Integer; b: Integer; }
protocol Gate using p over (input: M::Call) on origin {
  role R on M::Call;
  run sequence Main { event Read by R as (tally: Count) { true }; }
  finish End as (outcome: Boolean) { true };
}
"#,
        ),
    );
    let model = system(&world);
    let graph = world.package.checked();
    let protocol = graph.protocol("Gate").expect("checked protocol");
    let capacities = Capacities::admit(protocol, &[]).expect("no capacity names");
    let Err(NotSimulated::RequiresBound(required)) = check_protocol_bounds(
        &model,
        protocol,
        &capacities,
        &world.package,
        BOUND_POSITIONS,
        &crate::ctx(),
    ) else {
        panic!("both ordinary binder positions require bounds");
    };
    let binder = graph
        .protocol_node_keys("Gate")
        .and_then(|keys| {
            keys.binders()
                .iter()
                .find(|binder| binder.name() == "tally")
        })
        .expect("actual checked binder");
    let actual: Vec<_> = required
        .domains
        .as_ref()
        .expect("ordinary domains")
        .iter()
        .map(|(key, kind)| (key.clone(), kind))
        .collect();
    assert_eq!(
        actual,
        [
            (
                DomainKey::Node {
                    node: binder.node().clone(),
                    path: vec![0]
                },
                DomainKind::Integer
            ),
            (
                DomainKey::Node {
                    node: binder.node().clone(),
                    path: vec![1]
                },
                DomainKind::Integer
            ),
        ]
    );
    check_model_bounds(&model, BOUND_POSITIONS, &crate::ctx())
        .expect("native clocks need no Clock-reference data domain");
    assert!(required.clock_references.is_empty());
    assert!(required.capacities.is_empty());
    assert!(
        matches!(
            check_protocol_bounds(
                &model,
                protocol,
                &capacities,
                &world.package,
                0,
                &crate::ctx()
            ),
            Err(NotSimulated::Extent(
                fsl_semantics::family::ClassifyFailure::Limit(_)
            )),
        ),
        "the generic classifier's resource failure stays immediate"
    );
}

/// Part of FR-231-AC-2 (TC-686): with `urgent when { self.phase = 1 }`, no
/// positive delay is admissible after `send`; the `Replied` state is
/// quiescent and the waiting one is not. The idle-tail reading is the next
/// test's.
#[trace("TC-686", "FR-231-AC-2")]
#[test]
fn an_urgent_state_admits_no_positive_delay() {
    let urgent = world(&rpc_unit(4, "urgent Eager when { self.phase = 1 };"));
    let urgent_system = system(&urgent);
    let timed = TimedSystem::new(&urgent_system, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let mut behaviour = TimedBehaviour::new(initial, &crate::ctx()).expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send at 0");
    let waiting = behaviour.last().state().clone();
    assert!(timed
        .is_urgent(waiting.discrete(), &mut crate::ctx())
        .expect("decided"));
    assert!(timed
        .delay(&waiting, &exact(1, 1000), &mut crate::ctx())
        .expect("decided")
        .is_none());
    assert!(timed
        .delay(&waiting, &exact(0, 1), &mut crate::ctx())
        .expect("decided")
        .is_some());

    // Without urgency `reply` comes after a delay of 1 and reaches the
    // quiescent `Replied` state.
    let plain = world(&rpc_unit(4, ""));
    let plain_system = system(&plain);
    let timed = TimedSystem::new(&plain_system, "M", &crate::ctx()).expect("a timed subject");
    let mut behaviour = TimedBehaviour::new(
        timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0),
        &crate::ctx(),
    )
    .expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send");
    assert!(!timed
        .is_quiescent(behaviour.last().state().discrete(), &mut crate::ctx())
        .expect("decided"));
    let reply = transition(&timed, &behaviour, "reply");
    behaviour
        .advance(&timed, &exact(1, 1), &reply, &mut crate::ctx())
        .expect("reply");
    let replied = behaviour.last().state();
    assert!(timed
        .is_quiescent(replied.discrete(), &mut crate::ctx())
        .expect("decided"));
    assert!(timed
        .delay(replied, &exact(100, 1), &mut crate::ctx())
        .expect("decided")
        .is_some());
}

/// FR-231-AC-2, ADR-018 V-6: a refused operation guard leaves urgency
/// undecided instead of making the operation look disabled.
#[trace("FR-231-AC-2", "FR-1012-AC-19")]
#[test]
fn a_refused_guard_does_not_make_an_urgent_operation_look_disabled() {
    let body = rpc_unit(
        4,
        "function narrow using v(n: Integer): Int[0, 2] pure { n }\n\
         pre RefusedSend using v on M::Call::send { narrow(self.phase + 3) >= 0 }\n\
         urgent Prompt M::Call::send;",
    );
    let world = try_world_of_mode(
        rpc_document(true),
        "",
        &body,
        json!([{
            "key": "c",
            "type": ident("Call"),
            "fields": initial_fields(json!({})),
        }]),
        CheckMode::Kernel,
    )
    .unwrap_or_else(|refusals| panic!("the timed unit checks: {refusals:?}"));
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed model");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the original timed initial states complete")
        .remove(0);
    let expansion = timed
        .guarded_expansion(initial.discrete(), &mut crate::ctx())
        .expect("the state expands");
    assert!(expansion.undefined.is_none(), "not an undefined guard");
    assert!(
        expansion
            .refused
            .as_ref()
            .is_some_and(fsl_eval::simulation::model::ModelFinding::is_refused_contract),
        "the setup reaches a refused contract: {:?}",
        expansion.refused
    );
    assert!(
        timed
            .is_urgent(initial.discrete(), &mut crate::ctx())
            .is_err(),
        "a refused urgent guard is undecided, not a disabled operation"
    );
    assert!(
        matches!(
            timed.guarded_steps(initial.discrete(), &mut crate::ctx()),
            Err(fsl_eval::simulation::model::TimedStop::Undecided(_))
        ),
        "ordinary timed step expansion preserves the refusal"
    );
    assert!(
        matches!(
            timed.steps_reading_undefined_as_disabled(&initial, &mut crate::ctx()),
            Err(fsl_eval::simulation::model::TimedStop::Undecided(_))
        ),
        "the undefined-as-disabled route still preserves a refusal"
    );
    let timed = timed.retaining_plan_predicate_stops();
    let retained = timed.is_urgent(initial.discrete(), &mut crate::ctx());
    let Err(fsl_eval::simulation::model::TimedStop::PredicateReadingRefused(original)) = retained
    else {
        panic!("the final plan urgency check retains the native refusal: {retained:?}");
    };
    assert!(matches!(
        original.as_ref(),
        fsl_eval::simulation::model::ClauseOutcome::KernelRefused(_)
            | fsl_eval::simulation::model::ClauseOutcome::FamilyRefused(_)
    ));
}

/// Part of FR-231-AC-2 (TC-686): a behaviour of `Rpc` that ends at the
/// quiescent `Replied` state reads under the timed profile as its stutter
/// step repeated after positive delays, so `always holds(c.phase != 1)` is
/// true from position 2 and false from position 1; the closed reading ends
/// at position 2. The event-position reading is
/// `under_event_position_the_execution_closes_at_its_last_position`.
#[trace("TC-686", "FR-231-AC-2")]
#[test]
fn a_quiescent_end_reads_as_an_idle_tail() {
    use fsl_eval::model_subject::ModelInstance;
    use fsl_eval::simulation::model::BehaviourLetters;
    use fsl_eval::temporal::{evaluate_timed_at, TemporalOutcome, TemporalPosition};

    let world = world_with(
        "profile tt = \"filament.temporal.timed/v1\";\n",
        &rpc_unit(
            4,
            "temporal NoWait using tt over (c: M::Call) clock \"model-time\" on origin \
             { always holds(c.phase != 1) }",
        ),
    );
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let mut behaviour = TimedBehaviour::new(
        timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0),
        &crate::ctx(),
    )
    .expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send");
    let reply = transition(&timed, &behaviour, "reply");
    behaviour
        .advance(&timed, &exact(1, 1), &reply, &mut crate::ctx())
        .expect("reply");

    // The clause's own profile chooses the idle tail.
    let node = &world.package.checked().temporal_clauses()[0];
    let clause = node.clause();
    let BehaviourReading::Timed(trace) = behaviour
        .clause_reading(&timed, node.clause().profile(), &mut crate::ctx())
        .expect("a timed lasso")
    else {
        panic!("the timed profile reads time stamps");
    };
    assert!(trace.is_lasso());
    let closed = behaviour
        .timed_trace(&timed, false, &mut crate::ctx())
        .expect("a timed prefix");
    assert!(!closed.is_lasso());
    assert_eq!(closed.stamps().len(), 3);

    let letters = system
        .clause_letters(node, &crate::ctx())
        .expect("the clause has letters");
    let instance = ModelInstance {
        population: DeclarationKey {
            package: PACKAGE.to_owned(),
            node: ident("calls"),
        },
        key: "c".to_owned(),
    };
    let at = |position: u64| {
        let mut letters = BehaviourLetters::new(&letters, &instance, &behaviour);
        evaluate_timed_at(
            clause,
            &trace,
            TemporalPosition::new(position),
            &mut letters,
            &mut crate::ctx(),
        )
        .expect("evaluated")
    };
    assert!(matches!(at(2), TemporalOutcome::Holds));
    assert!(matches!(at(1), TemporalOutcome::Violated { .. }));
}

/// Part of FR-231-AC-2 (TC-686): in a unit selecting
/// `filament.temporal.event-position.false-extension/v1`, the behaviour `send`
/// then `reply` of `Rpc` closes at position 2: the clause's profile reads it
/// as the closed trace of its three positions, with no loop (under
/// infinite-trace the same behaviour is the lasso looping on position 2),
/// and over it `always[0,1] holds(c.phase = 2)` is violated at position 2,
/// not pending: false extension reads no position 3, where the idle tail
/// would repeat `Replied`, while `always[0,0] holds(c.phase = 2)` holds
/// there.
#[trace("TC-686", "FR-231-AC-2")]
#[test]
fn under_event_position_the_execution_closes_at_its_last_position() {
    use fsl_eval::model_subject::ModelInstance;
    use fsl_eval::simulation::model::BehaviourLetters;
    use fsl_eval::temporal::{evaluate_at, TemporalOutcome, TemporalPosition, TemporalTrace};

    let world = world_with(
        "profile ep = \"filament.temporal.event-position.false-extension/v1\";\n",
        &rpc_unit(
            4,
            "temporal Stays using ep over (c: M::Call) clock \"model-steps\" on origin \
             { always[0,1] holds(c.phase = 2) }\n\
             temporal Here using ep over (c: M::Call) clock \"model-steps\" on origin \
             { always[0,0] holds(c.phase = 2) }",
        ),
    );
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let mut behaviour = TimedBehaviour::new(
        timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0),
        &crate::ctx(),
    )
    .expect("admitted");
    for (operation, delay) in [("send", 0), ("reply", 1)] {
        let step = transition(&timed, &behaviour, operation);
        behaviour
            .advance(&timed, &exact(delay, 1), &step, &mut crate::ctx())
            .expect("the step is admitted");
    }
    let closed = behaviour
        .timed_trace(&timed, false, &mut crate::ctx())
        .expect("a closed timed trace");
    assert!(!closed.is_lasso());
    assert_eq!(closed.stamps(), [exact(0, 1), exact(0, 1), exact(1, 1)]);

    let instance = ModelInstance {
        population: DeclarationKey {
            package: PACKAGE.to_owned(),
            node: ident("calls"),
        },
        key: "c".to_owned(),
    };
    let reading = |clause: usize| {
        let node = &world.package.checked().temporal_clauses()[clause];
        behaviour
            .clause_reading(&timed, node.clause().profile(), &mut crate::ctx())
            .expect("a closed reading")
    };
    assert_eq!(
        reading(0),
        BehaviourReading::Untimed(TemporalTrace::Finite { len: 3 })
    );
    assert_eq!(
        behaviour
            .clause_reading(
                &timed,
                filament_checked::model::temporal::TemporalProfile::InfiniteTrace,
                &mut crate::ctx(),
            )
            .expect("an idle tail"),
        BehaviourReading::Untimed(TemporalTrace::Lasso {
            prefix: 2,
            loop_len: 1
        })
    );
    let at = |clause: usize, position: u64| {
        let node = &world.package.checked().temporal_clauses()[clause];
        let evaluator_clause = node.clause();
        let letters = system
            .clause_letters(node, &crate::ctx())
            .expect("the clause has letters");
        let mut letters = BehaviourLetters::new(&letters, &instance, &behaviour);
        let BehaviourReading::Untimed(trace) = reading(clause) else {
            panic!("an untimed reading");
        };
        evaluate_at(
            evaluator_clause,
            trace,
            TemporalPosition::new(position),
            &mut letters,
            &mut crate::ctx(),
        )
        .expect("evaluated")
    };
    assert!(
        matches!(at(0, 2), TemporalOutcome::Violated { .. }),
        "{:?}",
        at(0, 2)
    );
    // Position 2 itself reads `Replied`.
    assert!(matches!(at(1, 2), TemporalOutcome::Holds));
}

/// FR-231-AC-3: under `time M tick M::Call::tick period 5 ms unit ms`,
/// `work, tick, work, tick` has the time stamps `0, 0, 5, 5, 10`, every
/// positive delay is refused, and a behaviour that ends idle diverges
/// through its stutter step counted as a tick.
#[trace("TC-686", "FR-231-AC-3")]
#[test]
fn a_tick_source_stamps_positions_by_tick_count() {
    let world = world_over(
        rpc_document(false),
        "",
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         time M tick M::Call::tick period 5 ms unit ms;\n",
    );
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let mut behaviour = TimedBehaviour::new(
        timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0),
        &crate::ctx(),
    )
    .expect("admitted");
    assert!(timed
        .delay(behaviour.last().state(), &exact(1, 1), &mut crate::ctx())
        .expect("decided")
        .is_none());
    for name in ["work", "tick", "work", "tick"] {
        let step = transition(&timed, &behaviour, name);
        behaviour
            .advance(&timed, &exact(0, 1), &step, &mut crate::ctx())
            .unwrap_or_else(|refusal| panic!("{name}: {refusal:?}"));
    }
    let stamps: Vec<Rational> = behaviour
        .positions()
        .iter()
        .map(|position| crate::num::copy(position.stamp()))
        .collect();
    assert_eq!(
        stamps,
        [
            exact(0, 1),
            exact(0, 1),
            exact(5, 1),
            exact(5, 1),
            exact(10, 1)
        ]
    );
    let trace = behaviour
        .timed_trace(&timed, true, &mut crate::ctx())
        .expect("a timed lasso");
    assert!(trace.is_lasso());
    assert_eq!(timed.tick_period(), Some(&exact(5, 1)));
}

/// FR-230-AC-4's subject half (TC-685 step 4): a model with 64 package
/// clock fields over a universe of 100 objects has 6,400 clock places, each
/// 0 initially, and its guard `x <= 10^40 ms` checks with no refusal and
/// reads the exact constant. The S2 forms are `fsl-forms`' and the convex
/// parts `fsl-semantics`' `timed_model` tests.
#[trace("TC-685", "FR-230-AC-4")]
#[test]
fn every_object_holds_its_own_clock_of_every_clock_field() {
    let names: Vec<String> = (0..63).map(|index| format!("c{index:02}")).collect();
    let extra: Vec<&str> = names.iter().map(String::as_str).collect();
    let huge = format!("1{}", "0".repeat(40));
    let world = world_over(
        clocked_document(true, &extra),
        "",
        &format!(
            "dimension Time;\nunit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\ntime M dense unit ms;\n\
             pre Big using v on M::Call::work {{ self.x <= {huge} ms }}\n"
        ),
    );
    let keys: Vec<String> = std::iter::once("c".to_owned())
        .chain((1..100).map(|index| format!("k{index:03}")))
        .collect();
    let keys: Vec<&str> = keys.iter().map(String::as_str).collect();
    let system = system_over(&world, &keys);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    assert_eq!(timed.model().clocks().len(), 64);
    assert_eq!(timed.places().len(), 6_400);
    let [guard] = timed.model().guards() else {
        panic!("one guard: {:?}", timed.model().guards());
    };
    assert_eq!(
        crate::support::kernel::integer_text(guard.parts()[0].clocks()[0].bound().numerator()),
        huge
    );
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    assert_eq!(
        timed
            .live_clocks(initial.discrete(), &crate::ctx())
            .expect("admitted"),
        64
    );
    assert!(initial
        .clocks()
        .values()
        .iter()
        .all(|value| value == &exact(0, 1)));
}

/// Part of FR-231-AC-4 (TC-686): `always holds(not c.late)` reads the same
/// at every position of a behaviour of `Rpc` on its timed lasso under the
/// timed profile and, in a unit selecting infinite-trace instead, on the
/// untimed lasso of the same positions. Not covered: a claim atom
/// `c.x <= 3 ms` reading the clock valuation, which S3 does not admit in a
/// temporal `holds` yet.
#[trace("TC-686")]
#[test]
fn a_claim_reads_alike_with_and_without_time_stamps() {
    use fsl_eval::model_subject::ModelInstance;
    use fsl_eval::simulation::model::BehaviourLetters;
    use fsl_eval::temporal::{
        evaluate_at, evaluate_timed_at, TemporalOutcome, TemporalPosition, TemporalTrace,
    };

    let instance = ModelInstance {
        population: DeclarationKey {
            package: PACKAGE.to_owned(),
            node: ident("calls"),
        },
        key: "c".to_owned(),
    };
    // Each position's reading of the claim, in a unit selecting `profile`.
    let readings = |profile: &str, clock: &str| -> Vec<TemporalOutcome> {
        let world = world_with(
            &format!("profile tt = \"{profile}\";\n"),
            &rpc_unit(
                4,
                &format!(
                    "temporal NotLate using tt over (c: M::Call){clock} on origin \
                     {{ always holds(not c.late) }}"
                ),
            ),
        );
        let system = system(&world);
        let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
        let mut behaviour = TimedBehaviour::new(
            timed
                .initial(&crate::ctx())
                .expect("the fixture native initial domain constructs")
                .remove(0),
            &crate::ctx(),
        )
        .expect("admitted");
        let send = transition(&timed, &behaviour, "send");
        behaviour
            .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
            .expect("send");
        let reply = transition(&timed, &behaviour, "reply");
        behaviour
            .advance(&timed, &exact(5, 2), &reply, &mut crate::ctx())
            .expect("reply");
        let node = &world.package.checked().temporal_clauses()[0];
        let evaluator_clause = node.clause();
        let letters = system.clause_letters(node, &crate::ctx()).expect("letters");
        let stamped = behaviour
            .timed_trace(&timed, true, &mut crate::ctx())
            .expect("a timed lasso");
        (0..3)
            .map(|position| {
                let position = TemporalPosition::new(position);
                let mut letters = BehaviourLetters::new(&letters, &instance, &behaviour);
                let mut meter = crate::ctx();
                if clock.contains("model-steps") {
                    let untimed = TemporalTrace::Lasso {
                        prefix: 2,
                        loop_len: 1,
                    };
                    evaluate_at(
                        evaluator_clause,
                        untimed,
                        position,
                        &mut letters,
                        &mut meter,
                    )
                } else {
                    evaluate_timed_at(
                        evaluator_clause,
                        &stamped,
                        position,
                        &mut letters,
                        &mut meter,
                    )
                }
                .expect("evaluated")
            })
            .collect()
    };
    let with_time = readings("filament.temporal.timed/v1", " clock \"model-time\"");
    let without_time = readings(
        "filament.temporal.infinite-trace/v1",
        " clock \"model-steps\"",
    );
    assert_eq!(with_time.len(), without_time.len());
    for (with_time, without_time) in with_time.iter().zip(&without_time) {
        assert_temporal_outcome(with_time, without_time);
        assert!(matches!(with_time, TemporalOutcome::Holds));
    }
}

/// FSpec FR-181 "Timed subjects" (TC-686): a clock of an object a step makes
/// present takes the constant of its write, 0 when the step writes none,
/// not the value its place held while the object was absent. Over the
/// universe `{c, d}` with `d` absent, `spawn` after a delay of 2 creates `d`
/// with `x = 0` while `c`'s clock reads 2.
#[trace("TC-686", "FSpec-FR-181")]
#[test]
fn a_created_objects_clock_starts_at_its_write() {
    let world = world(&only(&["spawn"], "urgent Eager when { self.phase = 1 };"));
    let system = system_over(&world, &["c", "d"]);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    assert_eq!(timed.places().len(), 2);
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    assert_eq!(
        timed
            .live_clocks(initial.discrete(), &crate::ctx())
            .expect("admitted"),
        1
    );
    let delayed = timed
        .delay(&initial, &exact(2, 1), &mut crate::ctx())
        .expect("decided")
        .expect("Idle is quiescent");
    let fresh = |state: &fsl_eval::simulation::model::TimedState| {
        timed
            .places()
            .iter()
            .position(|place| place.present(state.discrete()) && !place.present(delayed.discrete()))
    };
    let (step, created) = timed
        .steps(&delayed, &mut crate::ctx())
        .expect("decided")
        .into_iter()
        .find(|(step, reached)| step.operation().contains("Call/spawn") && fresh(reached).is_some())
        .expect("spawn creates d");
    let d = fresh(&created).expect("d is new");
    assert_eq!(timed.places()[d].object().object().as_str(), "d");
    assert_eq!(
        timed
            .live_clocks(created.discrete(), &crate::ctx())
            .expect("admitted"),
        2
    );
    assert!(step.resets().contains(&(d, exact(0, 1))));
    let c = 1 - d;
    assert_eq!(created.clocks().get(d), Some(&exact(0, 1)));
    assert_eq!(created.clocks().get(c), Some(&exact(2, 1)));
}

/// The unit over [`rpc_document`] with a dense source and `body`, every
/// operation `body` leaves unguarded except `work` disabled.
fn only(enabled: &[&str], body: &str) -> String {
    let disabled: String = ["send", "reply", "timeout", "reset", "tick", "work", "spawn"]
        .iter()
        .filter(|name| !enabled.contains(name))
        .map(|name| format!("pre No{name} using v on M::Call::{name} {{ false }}\n"))
        .collect();
    format!(
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\ntime M dense unit ms;\n{disabled}{body}"
    )
}

/// FR-232-AC-2: in the strict-guard variant `(Waiting, inflight, x = 3)` is
/// a local time-lock and not deadlocked; in the unmodified model
/// `(Replied, x = 2)` is quiescent and not terminal.
#[trace("TC-687", "FR-232-AC-2")]
#[test]
fn a_strict_guard_time_locks_where_a_closed_one_does_not() {
    use fsl_eval::simulation::model::{TimeLock, TimedTerminalClass};

    let strict = world(&rpc_unit_guarded(3, ">", ""));
    let strict_system = system(&strict);
    let timed = TimedSystem::new(&strict_system, "M", &crate::ctx()).expect("a timed subject");
    let mut behaviour = TimedBehaviour::new(
        timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0),
        &crate::ctx(),
    )
    .expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send");
    let locked = timed
        .delay(behaviour.last().state(), &exact(3, 1), &mut crate::ctx())
        .expect("decided")
        .expect("admissible");
    assert_eq!(
        timed
            .time_lock(&locked, 64, &mut crate::ctx())
            .expect("decided"),
        Some(TimeLock::Local)
    );
    assert_eq!(
        timed
            .terminal_class(&locked, &mut crate::ctx())
            .expect("decided"),
        TimedTerminalClass::TimeLock
    );
    assert!(!timed
        .deadlocked(&locked, &mut crate::ctx())
        .expect("decided"));
    // The invariant bound is closed, so the lock is attained.
    assert_eq!(
        timed
            .time_lock_attained(&locked, &mut crate::ctx())
            .expect("decided"),
        Some(true)
    );

    let plain = world(&rpc_unit(3, ""));
    let plain_system = system(&plain);
    let timed = TimedSystem::new(&plain_system, "M", &crate::ctx()).expect("a timed subject");
    let mut behaviour = TimedBehaviour::new(
        timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0),
        &crate::ctx(),
    )
    .expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send");
    let waiting = timed
        .delay(behaviour.last().state(), &exact(3, 1), &mut crate::ctx())
        .expect("decided")
        .expect("admissible");
    assert_eq!(
        timed
            .time_lock(&waiting, 64, &mut crate::ctx())
            .expect("decided"),
        None
    );
    assert_eq!(
        timed
            .time_lock_attained(&waiting, &mut crate::ctx())
            .expect("decided"),
        None
    );
    let reply = transition(&timed, &behaviour, "reply");
    behaviour
        .advance(&timed, &exact(2, 1), &reply, &mut crate::ctx())
        .expect("reply");
    let replied = behaviour.last().state();
    assert_eq!(replied.clocks().values(), [exact(2, 1)]);
    assert!(timed
        .is_quiescent(replied.discrete(), &mut crate::ctx())
        .expect("decided"));
    assert_eq!(
        timed
            .terminal_class(replied, &mut crate::ctx())
            .expect("decided"),
        TimedTerminalClass::NotTerminal
    );
    assert!(!timed
        .deadlocked(replied, &mut crate::ctx())
        .expect("decided"));
}

/// Part of FR-232-AC-3 (TC-687): in `Stall` the timed state
/// `(s0, x = 1)` is a non-local time-lock, since `ping` is enabled there and
/// no state it reaches admits a positive delay. Not covered: `always
/// holds(true)` settling `inconclusive`, `NoAdmittedBehaviour`, which needs
/// the zone search and FR-235's settlement (QSL-581).
#[trace("TC-687")]
#[test]
fn a_stall_that_only_pings_is_a_non_local_time_lock() {
    use fsl_eval::simulation::model::TimeLock;

    let stall = world(&only(
        &["work"],
        "time invariant Stall when { true } { self.x <= 1 ms }\n",
    ));
    let stall_system = system(&stall);
    let timed = TimedSystem::new(&stall_system, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    assert_eq!(
        timed
            .time_lock(&initial, 64, &mut crate::ctx())
            .expect("decided"),
        None
    );
    let stuck = timed
        .delay(&initial, &exact(1, 1), &mut crate::ctx())
        .expect("decided")
        .expect("admissible");
    assert!(timed
        .delay(&stuck, &exact(1, 1000), &mut crate::ctx())
        .expect("decided")
        .is_none());
    assert_eq!(
        timed
            .steps(&stuck, &mut crate::ctx())
            .expect("decided")
            .len(),
        1
    );
    assert_eq!(
        timed
            .time_lock(&stuck, 64, &mut crate::ctx())
            .expect("decided"),
        Some(TimeLock::NonLocal)
    );
}

/// FR-232-AC-4: in `Serve` the lasso of `idle` steps with `x > 1` and loop
/// delay 1 is unfair under `fair weak serve` when `serve` needs
/// `x >= 1 ms`, enabled at every instant of the loop, and fair when it needs
/// `x <= 1 ms`, disabled at every instant.
#[trace("TC-687", "FR-232-AC-4")]
#[test]
fn weak_fairness_reads_enabledness_at_every_instant_of_the_loop() {
    let fair = |guard: &str| {
        let serve = world(&only(
            &["work", "timeout"],
            &format!(
                "pre Serve using v on M::Call::timeout {{ self.x {guard} 1 ms }}\n\
                 post Served using v on M::Call::timeout {{ self.phase = 3 }}\n"
            ),
        ));
        let serve_system = system(&serve);
        let timed = TimedSystem::new(&serve_system, "M", &crate::ctx()).expect("a timed subject");
        let mut behaviour = TimedBehaviour::new(
            timed
                .initial(&crate::ctx())
                .expect("the fixture native initial domain constructs")
                .remove(0),
            &crate::ctx(),
        )
        .expect("admitted");
        let idle = transition(&timed, &behaviour, "work");
        behaviour
            .advance(&timed, &exact(2, 1), &idle, &mut crate::ctx())
            .expect("idle");
        behaviour
            .advance(&timed, &exact(1, 1), &idle, &mut crate::ctx())
            .expect("idle");
        timed
            .weakly_fair(
                &behaviour,
                1,
                &exact(0, 1),
                |step| step.operation().contains("Call/timeout"),
                &mut crate::ctx(),
            )
            .expect("decided")
    };
    assert!(!fair(">="));
    assert!(fair("<="));
}

/// FR-232 "Fairness over time" over the idle tail (SR-1598001 FND-001): a
/// behaviour of `Serve` that stays at its initial state, `x = 0`, and
/// repeats its stutter step after a delay of 2 holds `serve`'s guard
/// `x >= 1 ms` from time 1 on at every instant, so it is unfair under
/// `fair weak serve`; with the guard `x <= 1 ms`, disabled from time 1 on,
/// it is fair.
#[trace("TC-687")]
#[test]
fn an_idle_tail_is_unfair_to_a_constraint_its_delay_enables() {
    let fair = |guard: &str| {
        let serve = world(&only(
            &["timeout"],
            &format!(
                "pre Serve using v on M::Call::timeout {{ self.x {guard} 1 ms }}\n\
                 post Served using v on M::Call::timeout {{ self.phase = 3 }}\n"
            ),
        ));
        let serve_system = system(&serve);
        let timed = TimedSystem::new(&serve_system, "M", &crate::ctx()).expect("a timed subject");
        let behaviour = TimedBehaviour::new(
            timed
                .initial(&crate::ctx())
                .expect("the fixture native initial domain constructs")
                .remove(0),
            &crate::ctx(),
        )
        .expect("admitted");
        timed
            .weakly_fair(
                &behaviour,
                0,
                &exact(2, 1),
                |step| step.operation().contains("Call/timeout"),
                &mut crate::ctx(),
            )
            .expect("decided")
    };
    assert!(!fair(">="));
    assert!(fair("<="));
}

/// FR-232 "Fairness over time" with a guard constant of `10^40 ms`, which
/// FR-230-AC-4 admits (SR-1598001 FND-005): the idle tail's clock is moved
/// past the constant in one step, so the verdict is the one a small
/// constant gives, unfair under `x >= c` and fair under `x <= c`, and it
/// returns at once.
#[trace("TC-687")]
#[test]
fn a_huge_guard_constant_decides_fairness_as_a_small_one_does() {
    let fair = |guard: &str, constant: &str| {
        let serve = world(&only(
            &["timeout"],
            &format!(
                "pre Serve using v on M::Call::timeout {{ self.x {guard} {constant} ms }}\n\
                 post Served using v on M::Call::timeout {{ self.phase = 3 }}\n"
            ),
        ));
        let serve_system = system(&serve);
        let timed = TimedSystem::new(&serve_system, "M", &crate::ctx()).expect("a timed subject");
        let behaviour = TimedBehaviour::new(
            timed
                .initial(&crate::ctx())
                .expect("the fixture native initial domain constructs")
                .remove(0),
            &crate::ctx(),
        )
        .expect("admitted");
        timed
            .weakly_fair(
                &behaviour,
                0,
                &exact(2, 1),
                |step| step.operation().contains("Call/timeout"),
                &mut crate::ctx(),
            )
            .expect("decided")
    };
    let huge = format!("1{}", "0".repeat(40));
    let started = std::time::Instant::now();
    for guard in [">=", "<="] {
        assert_eq!(fair(guard, &huge), fair(guard, "1"), "{guard}");
    }
    assert!(!fair(">=", &huge));
    assert!(fair("<=", &huge));
    assert!(started.elapsed() < std::time::Duration::from_secs(30));
}

/// [`rpc_document`] with the package record `Timer { x: Clock; y: Clock;
/// n: Phase }` held by the `Call` field `t`.
fn timer_document() -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&rpc_document(true)).expect("JSON");
    let timer = ident("Timer");
    let member = |name: &str, type_ref: &str| {
        let mut member = wire_field(name, type_ref);
        let identity = format!("{timer}/{name}");
        member["identity"] = json!(identity);
        member["origin"] = origin(&identity);
        member
    };
    let types = document["types"].as_array_mut().expect("types");
    types.push(wire_type(
        &timer,
        "value_record",
        json!({"fields": [
            member("x", "ix://filament/native/Clock"),
            member("y", "ix://filament/native/Clock"),
            member("n", &ident("Phase")),
        ]}),
    ));
    types[1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(wire_field("t", &timer));
    // `send` also writes `t`.
    for operation in types[1]["operations"].as_array_mut().expect("operations") {
        if operation["name"] == "send" {
            operation["frame"]["modifies"]
                .as_array_mut()
                .expect("a frame")
                .push(json!(ident("Call/t")));
        }
    }
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(json!({
        "kind": {"module": PACKAGE, "name": "value_record"}, "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "record", "members": {},
            "meaning": meaning::RECORD_VALUE_TYPE}}));
    serde_json::to_vec(&document).expect("JSON")
}

/// Part of FR-230-AC-11 (TC-685): with the record `Timer { x: Clock; y:
/// Clock; n }` held by `Call.t` over a universe of three objects, every
/// object holds its own clock of each place, `t.x`, `t.y` and `x`: nine
/// clocks. The state key of a state holding the record value is defined: an
/// equal state has an equal state key, and it changes with a clock value and
/// with the record's data field (FR-181's `record` form).
#[trace("TC-685", "FR-230-AC-11", "FSpec-FR-415-AC-6")]
#[test]
fn every_object_holds_its_own_clock_of_every_record_place() {
    let holding = |n: &str| {
        world_holding(
            timer_document(),
            "",
            "dimension Time;\nunit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\ntime M dense unit ms;\n\
             pre Near using v on M::Call::work { self.t.x <= 3 ms }\n",
            json!({"t": {"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}}}),
        )
    };
    let world = holding("0");
    let system = system_over(&world, &["c", "d", "e"]);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let names: Vec<&str> = timed
        .model()
        .clocks()
        .iter()
        .map(|clock| clock.name())
        .collect();
    assert_eq!(names, ["t.x", "t.y", "x"]);
    assert_eq!(timed.places().len(), 9);
    let place_groups = timed.places().as_chunks::<3>().0;
    for ((clock, _), places) in timed.model().clock_fields().zip(place_groups) {
        assert!(places.iter().all(|place| place.clock() == clock));
        let owners: Vec<_> = places
            .iter()
            .map(|place| place.object().object().as_str())
            .collect();
        assert_eq!(owners, ["c", "d", "e"]);
    }
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    // The initial state holds `c` alone, with its three clocks at 0.
    let held = timed
        .places()
        .iter()
        .filter(|place| place.present(initial.discrete()))
        .count();
    assert_eq!(held, 3);
    let state_key = timed
        .state_key(initial, &crate::ctx())
        .expect("a record state has a state_key");
    assert_eq!(
        timed
            .state_key(&initial.clone(), &crate::ctx())
            .expect("a state_key"),
        state_key
    );
    let shifted = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&exact(1, 2), crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    assert_ne!(
        timed
            .state_key(&shifted, &crate::ctx())
            .expect("a state_key"),
        state_key
    );
    // One value at `t.x` and the other at `t.y` are two states.
    let at = |name: &str| {
        timed
            .places()
            .iter()
            .position(|place| {
                place.object().object().as_str() == "c"
                    && timed.model().clock(place.clock()).map(|clock| clock.name()) == Some(name)
            })
            .expect("a place of c")
    };
    let one_at = |place: usize| {
        let mut values = (0..timed.places().len())
            .map(|_| exact(0, 1))
            .collect::<Vec<_>>();
        values[place] = exact(1, 1);
        timed
            .state_key(
                &TimedState::new(
                    initial.discrete().clone(),
                    ClockValuation::new(values, crate::shared_bounds(), &crate::builder())
                        .expect("admitted"),
                ),
                &crate::ctx(),
            )
            .expect("a state_key")
    };
    assert_ne!(one_at(at("t.x")), one_at(at("t.y")));
    let other = holding("1");
    let other_system = system_over(&other, &["c", "d", "e"]);
    let other_timed = TimedSystem::new(&other_system, "M", &crate::ctx()).expect("a timed subject");
    let [other_initial] = &other_timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    assert_ne!(
        other_timed
            .state_key(other_initial, &crate::ctx())
            .expect("a state_key"),
        state_key,
        "the record's data field is in the state key"
    );
}

/// Part of FR-230-AC-11 (TC-685): a state holding a record value steps.
/// From `Call.t = Timer { n: 0 }`, after a delay of 2, `send` (whose
/// postcondition writes `phase` and keeps `t.n`) has its four successors,
/// each keeping `t` and every clock at 2, and each post state has a state key.
/// `t`'s frame grants it, so its data part ranges over its finite domain
/// where the postcondition leaves it free
/// ([`a_granted_field_ranges_over_its_finite_domain_or_stops`]).
#[trace("TC-685")]
#[test]
fn a_record_holding_state_steps() {
    let world = world_holding(
        timer_document(),
        "",
        &only(
            &["send"],
            "post Send using v on M::Call::send { self.phase = 1 and self.t.n = pre(self.t.n) }\n",
        ),
        json!({"t": {"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}}}),
    );
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let later = timed
        .delay(initial, &exact(2, 1), &mut crate::ctx())
        .expect("decided")
        .expect("no invariant bounds the delay");
    let steps = timed
        .steps(&later, &mut crate::ctx())
        .expect("a record-holding state steps");
    assert_eq!(
        steps.len(),
        4,
        "one successor per value of `inflight` and `late`"
    );
    let t_key = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident("Call/t"),
    };
    let t_of = |state: &TimedState| {
        state
            .discrete()
            .state()
            .populations
            .values()
            .find_map(|objects| objects.get("c"))
            .and_then(|object| object.fields.get(&t_key))
            .cloned()
            .expect("c holds t")
    };
    for (step, post) in &steps {
        assert!(step.operation().contains("Call/send\""));
        assert!(post
            .clocks()
            .values()
            .iter()
            .all(|value| value == &exact(2, 1)));
        let (t_before, t_after) = (t_of(&later), t_of(post));
        assert!(
            matches!(&*t_before, filament_exact::Value::Composite(_)),
            "t is a record"
        );
        assert_eq!(deep_text(&t_before), deep_text(&t_after), "send keeps t");
        timed
            .state_key(post, &crate::ctx())
            .expect("the post state has a state_key");
    }
}

/// Part of FR-230-AC-11 (TC-685), SR-1646005: a record holding an enum
/// data field compares by case, so an operation whose frame does not grant
/// the record keeps it unchanged and steps. With `Timer { x; y: Clock; n:
/// Phase; m: Mode }` and `Call.t = Timer { n: 0, m: A }`, `reply`, whose
/// frame does not name `t`, is offered alongside `send`, whose frame does.
#[trace("TC-685")]
#[test]
fn a_record_holding_an_enum_steps_where_its_frame_does_not_grant_it() {
    let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
    let mode = ident("Mode");
    let case = |name: &str, line: u64| {
        json!({"identity": ident(&format!("variant/Mode-{name}")), "name": name,
            "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
                "startLine": line, "startColumn": 3}}})
    };
    let types = document["types"].as_array_mut().expect("types");
    types.push(wire_type(
        &mode,
        "mode",
        json!({"variants": [case("A", 10), case("B", 11)]}),
    ));
    let timer = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Timer"))
        .expect("Timer");
    let identity = format!("{}/m", ident("Timer"));
    let mut member = wire_field("m", &mode);
    member["identity"] = json!(identity);
    member["origin"] = origin(&identity);
    timer["fields"].as_array_mut().expect("fields").push(member);
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(json!({
            "kind": {"module": PACKAGE, "name": "mode"}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "enumeration",
                "members": {"variants": "required"}, "meaning": meaning::VARIANT_TYPE}}));
    let world = world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\ntime M dense unit ms;\n",
        json!({"t": {"record": {"type": ident("Timer"), "fields": {
            "n": {"integer": "0"},
            "m": {"variant": {"type": mode, "case": "A"}},
        }}}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let offered: Vec<String> = timed
        .guarded_steps(initial.discrete(), &mut crate::ctx())
        .expect("the state expands")
        .iter()
        .map(|step| step.operation().to_owned())
        .collect();
    for name in ["reply", "send"] {
        let suffix = format!("Call/{name}\"");
        assert!(
            offered.iter().any(|operation| operation.contains(&suffix)),
            "`{name}` is offered: {offered:?}"
        );
    }
}

/// FR-230-AC-10 (TC-685), over a universe: `Call` with `peer:
/// Reference<Call>` and `function peer_clock(o: Call): Clock { o.peer.x }`.
/// `peer_clock(self) <= 2 ms` constrains the clock of the object each
/// state's `self.peer` refers to: with `c1.peer = c2` and `c2.peer = c1`,
/// `c1`'s `work` is guarded by `c2.x <= 2` and `c2`'s by `c1.x <= 2`, and
/// after a delay of 3 and `c2`'s `send` resets `c2.x`, `c1`'s guard holds
/// and `c2`'s does not. `own_clock(self.peer) <= 2 ms` of `function
/// own_clock(o: Call): Clock { o.x }` reads the same places, and `not
/// (peer_clock(self) <= 2 ms)` their negation (SR-1651 GA FND-002).
#[trace("TC-685")]
#[test]
fn a_peer_clock_is_the_clock_of_the_referenced_object() {
    // `peer_clock(self)`, `own_clock(self.peer)` and the negation of the
    // first: each receiver's `work` is guarded by its peer's clock.
    let peer_clock = "function peer_clock using v(o: M::Call): Clock pure { o.peer.x }\n";
    let own_clock = "function own_clock using v(o: M::Call): Clock pure { o.x }\n";
    for (declaration, guard, holds) in [
        (peer_clock, "peer_clock(self) <= 2 ms", true),
        (own_clock, "own_clock(self.peer) <= 2 ms", true),
        (peer_clock, "not (peer_clock(self) <= 2 ms)", false),
    ] {
        peer_guarded_work(declaration, guard, holds);
    }
}

/// [`a_peer_clock_is_the_clock_of_the_referenced_object`] over the guard
/// `guard` of `work`, which reads the peer's clock `x <= 2` when `holds`
/// and its negation otherwise.
fn peer_guarded_work(declaration: &str, guard: &str, holds: bool) {
    let mut document: Json = serde_json::from_slice(&rpc_document(true)).expect("JSON");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(wire_field("peer", &ident("Call")));
    let document = serde_json::to_vec(&document).expect("JSON");
    let peer = |key: &str| json!({"reference": {"population": ident("calls"), "key": key}});
    let object = |key: &str, other: &str| {
        json!({"key": key, "type": ident("Call"),
            "fields": initial_fields(json!({"peer": peer(other)}))})
    };
    let world = world_of(
        document,
        "",
        &only(
            &["send", "work"],
            &format!(
                "{declaration}pre Near using v on M::Call::work {{ {guard} }}\n\
                 post Send using v on M::Call::send {{ self.x = 0 ms }}\n"
            ),
        ),
        json!([object("c1", "c2"), object("c2", "c1")]),
    );
    let system = system_over(&world, &["c1", "c2"]);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let key =
        |place: usize| -> String { timed.places()[place].object().object().as_str().to_owned() };
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    // Each receiver's `work` names its peer's clock.
    let guarded = |state: &TimedState| -> Vec<(String, String, bool)> {
        timed
            .guarded_steps(state.discrete(), &mut crate::ctx())
            .expect("the state expands")
            .iter()
            .filter(|step| step.operation().contains("Call/work\""))
            .flat_map(|step| {
                let receiver = step.receiver().object().as_str().to_owned();
                step.parts()
                    .iter()
                    .flatten()
                    .map(|constraint| {
                        (
                            receiver.clone(),
                            key(constraint.place()),
                            constraint
                                .holds(state.clocks(), crate::shared_bounds(), &crate::builder())
                                .expect("admitted"),
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect()
    };
    let mut named = guarded(initial);
    named.sort();
    assert_eq!(
        named,
        [
            ("c1".to_owned(), "c2".to_owned(), holds),
            ("c2".to_owned(), "c1".to_owned(), holds)
        ],
        "{guard}"
    );
    let late = timed
        .delay(initial, &exact(3, 1), &mut crate::ctx())
        .expect("decided")
        .expect("no invariant bounds the delay");
    let send = timed
        .steps(&late, &mut crate::ctx())
        .expect("the state expands")
        .into_iter()
        .find(|(step, _)| {
            step.operation().contains("Call/send\"") && step.receiver().object().as_str() == "c2"
        })
        .expect("c2 sends");
    let mut named = guarded(&send.1);
    named.sort();
    assert_eq!(
        named,
        [
            ("c1".to_owned(), "c2".to_owned(), holds),
            ("c2".to_owned(), "c1".to_owned(), !holds)
        ],
        "{guard}"
    );
}

/// [`timer_document`] whose `Call` also holds `ts: Timer` of multiplicity
/// `[0, upper]` (`None`: unbounded), ordered and not unique: the package
/// form of `Sequence<Timer>`.
fn timer_sequence_document(upper: Option<u64>) -> Vec<u8> {
    timer_collection_document(upper, true, false)
}

/// [`timer_sequence_document`] whose `ts` is `ordered` and `unique` as
/// given: the package form of `Set<Timer>` or `Bag<Timer>` as well.
fn timer_collection_document(upper: Option<u64>, ordered: bool, unique: bool) -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
    let mut held = wire_field("ts", &ident("Timer"));
    held["multiplicity"] = json!({"lower": 0, "ordered": ordered, "unique": unique});
    if let Some(upper) = upper {
        held["multiplicity"]["upper"] = json!(upper);
    }
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(held);
    // `send` also writes `ts`.
    for operation in document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        if operation["name"] == "send" {
            operation["frame"]["modifies"]
                .as_array_mut()
                .expect("a frame")
                .push(json!(ident("Call/ts")));
        }
    }
    serde_json::to_vec(&document).expect("JSON")
}

/// `document` with no operation granting `fields` and `spawn` creating no
/// `Call`: a collection with no declared maximum that no step writes, so
/// FR-120's bound check admits the model and only `max_clocks` bounds its
/// live clocks.
fn ungranted(document: Vec<u8>, fields: &[&str]) -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&document).expect("JSON");
    let named: Vec<String> = fields
        .iter()
        .map(|field| ident(&format!("Call/{field}")))
        .collect();
    for operation in document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        operation["frame"]["creates"] = json!([]);
        operation["frame"]["modifies"]
            .as_array_mut()
            .expect("a frame")
            .retain(|granted| !named.iter().any(|name| granted == name));
    }
    serde_json::to_vec(&document).expect("JSON")
}

/// Part of FR-230-AC-19 and FR-230-AC-23 (TC-685), the record parts: with
/// `ts: Sequence<Timer>` of at most 2 elements, an object holds one clock of
/// `ts.[slot].x` and of `ts.[slot].y` for each slot up to the maximum, 7
/// places in all. A slot is live exactly while the sequence holds it: from
/// `ts = [Timer { n: 0 }]` slot 0 is live and slot 1 is not, so a value of
/// slot 1 is no part of the state key while those of slot 0 are, each
/// by its slot. The state steps, every live clock advancing with the delay.
/// A sequence with no declared maximum is bounded by `max_clocks`
/// ([`an_unbounded_collection_is_bounded_by_max_clocks`]).
#[trace("TC-685")]
#[test]
fn every_slot_of_a_record_sequence_holds_its_own_clocks() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        timer_sequence_document(Some(2)),
        "",
        &only(
            &["send"],
            "post Send using v on M::Call::send { self.phase = 1 and self.ts = pre(self.ts) }\n",
        ),
        json!({"t": timer("0"), "ts": {"sequence": [timer("0")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let names: Vec<&str> = timed
        .model()
        .clocks()
        .iter()
        .map(|clock| clock.name())
        .collect();
    assert_eq!(names, ["t.x", "t.y", "ts.[slot].x", "ts.[slot].y", "x"]);
    let slots: Vec<(&str, &[usize])> = timed
        .places()
        .iter()
        .map(|place| {
            (
                timed.model().clock(place.clock()).expect("a clock").name(),
                place.slots(),
            )
        })
        .collect();
    assert_eq!(
        slots,
        [
            ("t.x", &[][..]),
            ("t.y", &[][..]),
            ("ts.[slot].x", &[0][..]),
            ("ts.[slot].x", &[1][..]),
            ("ts.[slot].y", &[0][..]),
            ("ts.[slot].y", &[1][..]),
            ("x", &[][..]),
        ]
    );
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let live: Vec<bool> = timed
        .places()
        .iter()
        .map(|place| {
            timed
                .live(place, initial.discrete(), &crate::ctx())
                .expect("admitted")
        })
        .collect();
    assert_eq!(live, [true, true, true, false, true, false, true]);
    let one_at = |place: usize| {
        let mut values = (0..timed.places().len())
            .map(|_| exact(0, 1))
            .collect::<Vec<_>>();
        values[place] = exact(1, 1);
        timed
            .state_key(
                &TimedState::new(
                    initial.discrete().clone(),
                    ClockValuation::new(values, crate::shared_bounds(), &crate::builder())
                        .expect("admitted"),
                ),
                &crate::ctx(),
            )
            .expect("a state_key")
    };
    let base = timed
        .state_key(initial, &crate::ctx())
        .expect("a state_key");
    assert_eq!(one_at(3), base, "slot 1 is not live");
    assert_ne!(one_at(2), base);
    assert_ne!(one_at(2), one_at(4), "ts[0].x and ts[0].y are two places");
    assert_ne!(one_at(2), one_at(0), "ts[0].x and t.x are two places");

    let later = timed
        .delay(initial, &exact(2, 1), &mut crate::ctx())
        .expect("decided")
        .expect("no invariant bounds the delay");
    let steps = timed
        .steps(&later, &mut crate::ctx())
        .expect("a collection-holding state steps");
    assert!(!steps.is_empty());
    for (_, post) in &steps {
        assert!(post
            .clocks()
            .values()
            .iter()
            .all(|value| value == &exact(2, 1)));
        timed.state_key(post, &crate::ctx()).expect("a state_key");
    }
}

/// Part of FR-230-AC-19 (TC-685), SR-1655002 FND-002 and SR-1676001
/// FND-001: a sequence with no declared maximum records `max: None` and is
/// bounded in analysis by `max_clocks` on the live clocks of a state (FSpec
/// FR-415 "Cardinality bound"). The live clocks of a state are `t.x`, `t.y`
/// and `x` and two for each element of `ts`. With `max_clocks` 7, a state
/// holding two elements (7 live clocks) steps, and one holding three (9)
/// stops `MaxClocks { max_clocks: 7 }` when it is expanded, as it does not
/// under the default bound. With `max_clocks` 3, 4 and 5 a state holding two
/// elements stops, whatever room the bound leaves for listing a slot, and
/// does not step with its element clocks missing.
#[trace("TC-685")]
#[test]
fn an_unbounded_collection_is_bounded_by_max_clocks() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let holding = |held: usize| {
        world_holding(
            ungranted(timer_sequence_document(None), &["ts"]),
            "",
            &only(
                &["send"],
                "post Send using v on M::Call::send { self.phase = 1 }\n",
            ),
            json!({"t": timer("0"), "ts": {"sequence": vec![timer("1"); held]}}),
        )
    };
    for (held, max_clocks, stops) in [
        (2, 7, false),
        (3, 7, true),
        (2, 3, true),
        (2, 4, true),
        (2, 5, true),
    ] {
        let world = holding(held);
        let held_system = system(&world);
        let bound = std::num::NonZeroU64::new(max_clocks).expect("a positive bound");
        let timed = TimedSystem::with_max_clocks(&held_system, "M", bound, &crate::ctx())
            .expect("a timed subject");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")[..]
        else {
            panic!("one initial state");
        };
        assert_eq!(
            timed
                .live_clocks(initial.discrete(), &crate::ctx())
                .expect("admitted"),
            3 + 2 * held as u64
        );
        let steps = timed.steps(initial, &mut crate::ctx());
        if stops {
            assert!(matches!(
                steps,
                Err(TimedStop::MaxClocks { max_clocks: actual }) if actual == max_clocks
            ));
            let roomy =
                TimedSystem::new(&held_system, "M", &crate::ctx()).expect("a timed subject");
            let [initial] = &roomy
                .initial(&crate::ctx())
                .expect("the fixture native initial domain constructs")[..]
            else {
                panic!("one initial state");
            };
            assert!(!roomy
                .steps(initial, &mut crate::ctx())
                .expect("the state steps")
                .is_empty());
        } else {
            assert!(!steps.expect("the state steps").is_empty());
        }
    }
}

/// One guard part's constraints: each constrained place's slots and
/// whether the constraint holds.
type GuardParts = Vec<(Vec<usize>, bool)>;

/// Part of FR-230-AC-21 (TC-685), "Quantified reads" over a universe: with
/// `ts: Sequence<Timer>[0, 2]` holding one `Timer { n: 2 }`, `work`'s guard
/// `exists(e in self.ts: e.n = 2 and e.x >= 1 ms)` is the one part of slot
/// 0 (slot 1 is not held), `ts[0].x >= 1`, false at 0 and true after a
/// delay of 2; `forall(e in self.ts: e.x <= 1 ms)` is the entry of size 1,
/// `ts[0].x <= 1`, true at 0 and false after the delay. With `n: 3` the
/// `exists` part's data predicate is false and `work` has no part.
#[trace("TC-685")]
#[test]
fn a_quantified_guard_reads_the_clocks_of_the_held_slots() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let guarded = |guard: &str, n: &str| -> (Vec<GuardParts>, Vec<GuardParts>) {
        let world = world_holding(
            timer_sequence_document(Some(2)),
            "",
            &only(
                &["work"],
                &format!("pre Near using v on M::Call::work {{ {guard} }}\n"),
            ),
            json!({"t": timer("0"), "ts": {"sequence": [timer(n)]}}),
        );
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")[..]
        else {
            panic!("one initial state");
        };
        let read = |state: &TimedState| {
            timed
                .guarded_steps(state.discrete(), &mut crate::ctx())
                .expect("the state expands")
                .iter()
                .filter(|step| step.operation().contains("Call/work\""))
                .flat_map(|step| step.parts().iter())
                .map(|part| {
                    part.iter()
                        .map(|constraint| {
                            (
                                timed.places()[constraint.place()].slots().to_vec(),
                                constraint
                                    .holds(
                                        state.clocks(),
                                        crate::shared_bounds(),
                                        &crate::builder(),
                                    )
                                    .expect("admitted"),
                            )
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        };
        let later = timed
            .delay(initial, &exact(2, 1), &mut crate::ctx())
            .expect("decided")
            .expect("no invariant bounds the delay");
        (read(initial), read(&later))
    };
    assert_eq!(
        guarded("exists(e in self.ts: e.n = 2 and e.x >= 1 ms)", "2"),
        (vec![vec![(vec![0], false)]], vec![vec![(vec![0], true)]])
    );
    assert_eq!(
        guarded("forall(e in self.ts: e.x <= 1 ms)", "2"),
        (vec![vec![(vec![0], true)]], vec![vec![(vec![0], false)]])
    );
    assert_eq!(
        guarded("exists(e in self.ts: e.n = 2 and e.x >= 1 ms)", "3"),
        (vec![], vec![])
    );
}

/// Part of FR-230-AC-21 (TC-685), SR-1659002 FND-001: over `ts:
/// Sequence<Timer>` with no declared maximum holding `[Timer { n: 2 },
/// Timer { n: 1 }]`, the family of a quantified guard is read at each held
/// slot. `forall(e in self.ts: e.x <= 1 ms)` is one part constraining slots
/// 0 and 1, true at 0 and false after a delay of 2; `exists(e in self.ts:
/// e.n = 2 and e.x >= 1 ms)` is the part of slot 0 alone, whose element has
/// `n = 2`; `forall(e in self.ts: e.n = 2 implies e.x >= 1 ms)` constrains
/// slot 0, and slot 1 either not at all (its `n` is not 2) or by `x >= 1`.
#[trace("TC-685")]
#[test]
fn an_unbounded_quantified_guard_reads_each_held_slot() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let guarded = |guard: &str| -> (Vec<GuardParts>, Vec<GuardParts>) {
        let world = world_holding(
            ungranted(timer_sequence_document(None), &["ts"]),
            "",
            &only(
                &["work"],
                &format!("pre Near using v on M::Call::work {{ {guard} }}\n"),
            ),
            json!({"t": timer("0"), "ts": {"sequence": [timer("2"), timer("1")]}}),
        );
        let held = system(&world);
        let timed = TimedSystem::with_max_clocks(
            &held,
            "M",
            std::num::NonZeroU64::new(16).expect("positive"),
            &crate::ctx(),
        )
        .expect("a timed subject");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")[..]
        else {
            panic!("one initial state");
        };
        let read = |state: &TimedState| {
            timed
                .guarded_steps(state.discrete(), &mut crate::ctx())
                .expect("the state expands")
                .iter()
                .filter(|step| step.operation().contains("Call/work\""))
                .flat_map(|step| step.parts().iter())
                .map(|part| {
                    part.iter()
                        .map(|constraint| {
                            (
                                timed.places()[constraint.place()].slots().to_vec(),
                                constraint
                                    .holds(
                                        state.clocks(),
                                        crate::shared_bounds(),
                                        &crate::builder(),
                                    )
                                    .expect("admitted"),
                            )
                        })
                        .collect::<Vec<_>>()
                })
                .collect::<Vec<_>>()
        };
        let later = timed
            .delay(initial, &exact(2, 1), &mut crate::ctx())
            .expect("decided")
            .expect("no invariant bounds the delay");
        (read(initial), read(&later))
    };
    assert_eq!(
        guarded("forall(e in self.ts: e.x <= 1 ms)"),
        (
            vec![vec![(vec![0], true), (vec![1], true)]],
            vec![vec![(vec![0], false), (vec![1], false)]]
        )
    );
    assert_eq!(
        guarded("exists(e in self.ts: e.n = 2 and e.x >= 1 ms)"),
        (vec![vec![(vec![0], false)]], vec![vec![(vec![0], true)]])
    );
    assert_eq!(
        guarded("forall(e in self.ts: e.n = 2 implies e.x >= 1 ms)"),
        (
            vec![
                vec![(vec![0], false)],
                vec![(vec![0], false), (vec![1], false)]
            ],
            vec![
                vec![(vec![0], true)],
                vec![(vec![0], true), (vec![1], true)]
            ]
        )
    );
}

/// Part of FR-230-AC-21 (TC-685), "Resets by selection" over a universe:
/// from `ts = [Timer { n: 2 }, Timer { n: 1 }]` after a delay of 3, `send`
/// with `forall(e in self.ts: e.n > 1 implies e.x = 0 ms)` resets the clock
/// `x` of each post-state slot whose element has `n > 1`, and keeps every
/// other clock at 3: in the successor keeping `ts`, slot 0 alone.
#[trace("TC-685")]
#[test]
fn a_forall_reset_writes_the_selected_slots() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        timer_sequence_document(Some(2)),
        "",
        &only(
            &["send"],
            "post Send using v on M::Call::send { forall(e in self.ts: e.n > 1 implies e.x = 0 ms) }\n",
        ),
        json!({"t": timer("0"), "ts": {"sequence": [timer("2"), timer("1")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    assert!(!timed.carries_clocks());
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let later = timed
        .delay(initial, &exact(3, 1), &mut crate::ctx())
        .expect("decided")
        .expect("no invariant bounds the delay");
    let steps = timed
        .steps(&later, &mut crate::ctx())
        .expect("the state steps");
    let key = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident("Call/ts"),
    };
    // `send` grants `ts`, so its successors range over every value of it;
    // the one keeping `[n 2, n 1]` resets slot 0 alone.
    let mut kept = 0;
    for (step, post) in &steps {
        assert!(step.operation().contains("Call/send\""));
        let held = post
            .discrete()
            .state()
            .populations
            .values()
            .find_map(|objects| objects.get("c"))
            .and_then(|object| object.fields.get(&key))
            .map(|value| deep_text(value))
            .unwrap_or_default();
        let ns: Vec<&str> = held
            .split("Integer(Integer(")
            .skip(1)
            .filter_map(|rest| rest.split(')').next())
            .collect();
        // Each live slot: reset where its post-state element has `n > 1`,
        // at 3 otherwise (a sequence slot keeps its position's clock).
        let values: Vec<(Vec<usize>, Rational)> = timed
            .places()
            .iter()
            .zip(post.clocks().values())
            .filter(|(place, _)| {
                timed
                    .live(place, post.discrete(), &crate::ctx())
                    .expect("admitted")
                    && timed.model().clock(place.clock()).expect("a clock").name() == "ts.[slot].x"
            })
            .map(|(place, value)| (place.slots().to_vec(), crate::num::copy(value)))
            .collect();
        let expected: Vec<(Vec<usize>, Rational)> = ns
            .iter()
            .enumerate()
            .map(|(slot, n)| {
                let reset = n.parse::<u64>().expect("an n") > 1;
                (vec![slot], if reset { exact(0, 1) } else { exact(3, 1) })
            })
            .collect();
        assert_eq!(values, expected, "{held}");
        if ns == ["2", "1"] {
            kept += 1;
            assert_eq!(
                post.clocks()
                    .values()
                    .iter()
                    .filter(|value| **value == exact(3, 1))
                    .count(),
                timed.places().len() - 1
            );
        }
    }
    assert!(kept > 0);
}

/// Part of FR-230-AC-19 (TC-685), SR-1655002 FND-004: a `Set<Timer>[0, 3]`
/// and a `Bag<Timer>[0, 3]` holding two elements list three slots of
/// `ts.[slot].x` per object, of which slots 0 and 1 are live.
#[trace("TC-685")]
#[test]
fn a_set_or_bag_of_records_holds_a_clock_per_held_slot() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    for (unique, kind) in [(true, "set"), (false, "bag")] {
        let world = world_holding(
            timer_collection_document(Some(3), false, unique),
            "",
            "dimension Time;\nunit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\ntime M dense unit ms;\n",
            json!({"t": timer("0"), "ts": {kind: [timer("1"), timer("2")]}}),
        );
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")[..]
        else {
            panic!("one initial state");
        };
        let live: Vec<(Vec<usize>, bool)> = timed
            .places()
            .iter()
            .filter(|place| {
                timed.model().clock(place.clock()).map(|clock| clock.name()) == Some("ts.[slot].x")
            })
            .map(|place| {
                (
                    place.slots().to_vec(),
                    timed
                        .live(place, initial.discrete(), &crate::ctx())
                        .expect("admitted"),
                )
            })
            .collect();
        assert_eq!(
            live,
            [(vec![0], true), (vec![1], true), (vec![2], false)],
            "{kind}"
        );
    }
}

/// [`timer_sequence_document`] of at most 3 elements whose `reply` writes
/// `ts` as well as `send`.
fn timer_sequence_written_by_reply() -> Vec<u8> {
    let mut document: Json =
        serde_json::from_slice(&timer_sequence_document(Some(3))).expect("JSON");
    for operation in document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        if operation["name"] == "reply" {
            operation["frame"]["modifies"]
                .as_array_mut()
                .expect("a frame")
                .push(json!(ident("Call/ts")));
        }
    }
    serde_json::to_vec(&document).expect("JSON")
}

/// The value of each live place of `ts.[slot].x` and `ts.[slot].y` at
/// `state`, by clock name and slot.
fn slot_clocks(timed: &TimedSystem<'_, '_>, state: &TimedState) -> Vec<(String, usize, Rational)> {
    timed
        .places()
        .iter()
        .zip(state.clocks().values())
        .filter(|(place, _)| {
            timed
                .live(place, state.discrete(), &crate::ctx())
                .expect("admitted")
        })
        .filter_map(|(place, value)| {
            let name = timed.model().clock(place.clock())?.name();
            name.starts_with("ts.")
                .then(|| (name.to_owned(), place.slots()[0], crate::num::copy(value)))
        })
        .collect()
}

/// A state `operation` steps to from `state`, after checking that every
/// step of `operation` gives `ts` the same clocks: the frame leaves the
/// operation's other fields free, so it has a step for each of their values.
/// Where the operation's frame grants `ts` and its postcondition leaves
/// `ts`'s data free, the steps that keep `ts`'s data.
fn only_step(timed: &TimedSystem<'_, '_>, state: &TimedState, operation: &str) -> TimedState {
    let steps = timed
        .steps(state, &mut crate::ctx())
        .expect("the state steps");
    let ts_key = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident("Call/ts"),
    };
    let ts_of = |state: &TimedState| {
        state
            .discrete()
            .state()
            .populations
            .values()
            .find_map(|objects| objects.get("c"))
            .and_then(|object| object.fields.get(&ts_key))
            .map(|value| deep_text(value))
    };
    let steps: Vec<_> = steps
        .into_iter()
        .filter(|(step, _)| step.operation().contains(&format!("Call/{operation}\"")))
        .collect();
    let kept: Vec<_> = steps
        .iter()
        .filter(|(_, post)| ts_of(post) == ts_of(state))
        .cloned()
        .collect();
    let mut posts = if kept.is_empty() { steps } else { kept }
        .into_iter()
        .map(|(_, post)| post);
    let first = posts.next().expect("the operation steps");
    for post in posts {
        assert_eq!(slot_clocks(timed, &post), slot_clocks(timed, &first));
    }
    first
}

/// Part of FSpec FR-181-AC-25 and FR-230-AC-20 (TC-685), the record part
/// of collection-valued writes, executed: from `ts = [Timer { n: 1 },
/// Timer { n: 2 }]`, a delay of 3 and a `send` resetting slot 1's `x` give
/// slot 0 `x = 3` and slot 1 `x = 0`; after a delay of 1 `reply` writes
/// `self.ts = filter(e in pre(self.ts): e.n > 1)`, which filters out slot 0
/// and moves slot 1's clocks to slot 0 with their values (`x = 1`, `y =
/// 4`), slot 1 no longer live. A `send` writing the literal
/// `sequence[Timer { x: 2 ms, y: 5 ms, n: 3 }]` gives the fresh slot 0 its
/// literal's constants. The model reports its whole-collection write;
/// consumers apply its emitted carry mapping. A model with only resets by
/// selection has no carries. Not covered: a fresh
/// insert at the front, which
/// AC-20 spells with `flatten` over a nested literal that does not type
/// (STD-493 item 29).
#[trace("TC-685")]
#[test]
fn a_collection_write_moves_each_clock_with_its_element() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        timer_sequence_written_by_reply(),
        "",
        &only(
            &["send", "reply"],
            "post Send using v on M::Call::send { forall(e in self.ts: e.n = 2 implies e.x = 0 ms) }\n\
             post Reply using v on M::Call::reply { self.ts = filter(e in pre(self.ts): e.n > 1) }\n",
        ),
        json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let delayed = |state: &TimedState, by: i64| {
        timed
            .delay(state, &exact(by, 1), &mut crate::ctx())
            .expect("decided")
            .expect("no invariant bounds the delay")
    };
    // The timed subject exposes carries for zone consumers to map.
    assert!(timed.carries_clocks());
    let sent = only_step(&timed, &delayed(initial, 3), "send");
    let at = |name: &str, slot: usize, value: i64| (name.to_owned(), slot, exact(value, 1));
    assert_eq!(
        slot_clocks(&timed, &sent),
        [
            at("ts.[slot].x", 0, 3),
            at("ts.[slot].x", 1, 0),
            at("ts.[slot].y", 0, 3),
            at("ts.[slot].y", 1, 3),
        ]
    );
    let replied = only_step(&timed, &delayed(&sent, 1), "reply");
    assert_eq!(
        slot_clocks(&timed, &replied),
        [at("ts.[slot].x", 0, 1), at("ts.[slot].y", 0, 4)]
    );

    let world = world_holding(
        timer_sequence_document(Some(3)),
        "",
        &only(
            &["send"],
            "post Send using v on M::Call::send { self.ts = sequence[M::Timer { x: 2 ms, y: 5 ms, n: 3 }] }\n",
        ),
        json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let sent = only_step(&timed, &delayed(initial, 3), "send");
    assert_eq!(
        slot_clocks(&timed, &sent),
        [at("ts.[slot].x", 0, 2), at("ts.[slot].y", 0, 5)]
    );
}

/// Part of FR-230-AC-20 (TC-685), SR-1662001 FND-003: occurrences of a set
/// literal equal as values are one element, however they are spelled.
/// `set[Timer { x: 0 ms, y: 0 ms, n: 0 }, Timer { x: 5 ms, y: 5 ms, n:
/// pre(self.t.n) }]`, with `t.n = 0`, writes one element whose clocks take
/// the first occurrence's constants.
#[trace("TC-685")]
#[test]
fn equal_occurrences_of_a_set_literal_are_one_element() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        timer_collection_document(Some(3), false, true),
        "",
        &only(
            &["send"],
            "post Send using v on M::Call::send { self.ts = set[M::Timer { x: 0 ms, y: 0 ms, n: 0 }, \
             M::Timer { x: 5 ms, y: 5 ms, n: pre(self.t.n) }] }\n",
        ),
        json!({"t": timer("0"), "ts": {"set": [timer("1"), timer("2")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let later = timed
        .delay(initial, &exact(3, 1), &mut crate::ctx())
        .expect("decided")
        .expect("no invariant bounds the delay");
    let sent = only_step(&timed, &later, "send");
    let at = |name: &str, slot: usize, value: i64| (name.to_owned(), slot, exact(value, 1));
    assert_eq!(
        slot_clocks(&timed, &sent),
        [at("ts.[slot].x", 0, 0), at("ts.[slot].y", 0, 0)]
    );
}

/// SR-1662001 FND-001: a collection write the engine cannot compute from
/// the pre-state refuses the step by name and never drops it.
/// `self.ts = filter(e in self.ts: e.n > 1)` reads `ts` in the post-state
/// (FR-104, STD-493 item 28), so expanding the state stops
/// `unsupported_construct`/`collection-write-not-computed`.
#[trace("TC-685")]
#[test]
fn a_collection_write_read_in_the_post_state_refuses_its_step() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        timer_sequence_document(Some(3)),
        "",
        &only(
            &["send"],
            "post Send using v on M::Call::send { self.ts = filter(e in self.ts: e.n > 1) }\n",
        ),
        json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let Err(TimedStop::Expansion(stop)) = timed.steps(initial, &mut crate::ctx()) else {
        panic!("the step is refused");
    };
    assert_eq!(
        stop.catalog_code(),
        CatalogCode::new("unsupported_construct", "collection-write-not-computed")
    );
}

/// [`timer_document`] with a record `Holder { ts: Timer [0, 2] }` held by
/// `Call.h`.
fn timer_holder_document() -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
    let holder = ident("Holder");
    let mut ts = wire_field("ts", &ident("Timer"));
    let identity = format!("{holder}/ts");
    ts["identity"] = json!(identity);
    ts["origin"] = origin(&identity);
    ts["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    let types = document["types"].as_array_mut().expect("types");
    types.push(wire_type(&holder, "value_record", json!({"fields": [ts]})));
    types[1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(wire_field("h", &holder));
    serde_json::to_vec(&document).expect("JSON")
}

/// Part of FR-230-AC-21 (TC-685), "Quantified reads" over a collection
/// below a record field (SR-1659002 FND-003): with `h = Holder { ts:
/// [Timer { n: 1 }, Timer { n: 2 }] }`, `work`'s guard `exists(e in
/// self.h.ts: e.n = 2 and e.x >= 1 ms)` is the one part of slot 1, whose
/// element has `n = 2`: false at 0 and true after a delay of 2.
#[trace("TC-685")]
#[test]
fn a_quantified_guard_reads_a_collection_below_a_record_field() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        timer_holder_document(),
        "",
        &only(
            &["work"],
            "pre Near using v on M::Call::work { exists(e in self.h.ts: e.n = 2 and e.x >= 1 ms) }\n",
        ),
        json!({
            "t": timer("0"),
            "h": {"record": {"type": ident("Holder"), "fields": {
                "ts": {"sequence": [timer("1"), timer("2")]}
            }}}
        }),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let read = |state: &TimedState| {
        timed
            .guarded_steps(state.discrete(), &mut crate::ctx())
            .expect("the state expands")
            .iter()
            .filter(|step| step.operation().contains("Call/work\""))
            .flat_map(|step| step.parts().iter())
            .map(|part| {
                part.iter()
                    .map(|constraint| {
                        (
                            timed.places()[constraint.place()].slots().to_vec(),
                            constraint
                                .holds(state.clocks(), crate::shared_bounds(), &crate::builder())
                                .expect("admitted"),
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>()
    };
    let later = timed
        .delay(initial, &exact(2, 1), &mut crate::ctx())
        .expect("decided")
        .expect("no invariant bounds the delay");
    assert_eq!(read(initial), vec![vec![(vec![1], false)]]);
    assert_eq!(read(&later), vec![vec![(vec![1], true)]]);
}

/// Part of FR-230-AC-25 (TC-685): with `Timer.x` typed by the alias
/// `Timeout` of `Clock`, whose constraint `max` `"3"` bounds the clocks it
/// types, and `ts = [Timer { n: 1 }]` of at most 2 elements, the time
/// invariant bounds `t.x` and the live slot 0 of `ts.[slot].x` by 3, and not
/// the slot 1 the sequence does not hold: a delay of 3 is admissible and one
/// of 4 is not, with the constraint's identity named as the broken bound.
#[trace("TC-685")]
#[test]
fn a_max_constraint_on_a_clock_alias_bounds_the_live_places() {
    let mut document: Json =
        serde_json::from_slice(&timer_sequence_document(Some(2))).expect("JSON");
    let timeout = ident("Timeout");
    let types = document["types"].as_array_mut().expect("types");
    for definition in types.iter_mut() {
        if definition["identity"] == ident("Timer") {
            for member in definition["fields"].as_array_mut().expect("Timer fields") {
                if member["name"] == "x" {
                    member["typeRef"] = json!(timeout);
                }
            }
        }
    }
    let mut alias = wire_type(
        &timeout,
        "unused",
        json!({"target": "ix://filament/native/Clock", "constraints": [{
            "identity": format!("{timeout}/max"), "keyword": "max",
            "operands": {"value": "3"}, "appliesTo": timeout,
            "diagnosticCode": "bound.max", "origin": origin(&timeout),
        }]}),
    );
    alias["kind"] = json!("alias");
    types.push(alias);
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        &only(
            &["send"],
            "post Send using v on M::Call::send { self.phase = 1 }\n",
        ),
        json!({"t": timer("0"), "ts": {"sequence": [timer("1")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let bounded: Vec<(String, Vec<usize>)> = timed
        .invariants(initial.discrete(), &mut crate::ctx())
        .expect("the invariants read")
        .iter()
        .map(|bound| {
            let place = &timed.places()[bound.place()];
            (
                timed
                    .model()
                    .clock(place.clock())
                    .expect("a clock")
                    .name()
                    .to_owned(),
                place.slots().to_vec(),
            )
        })
        .collect();
    assert_eq!(
        bounded,
        [
            ("t.x".to_owned(), vec![]),
            ("ts.[slot].x".to_owned(), vec![0]),
        ]
    );
    assert!(timed
        .delay(initial, &exact(3, 1), &mut crate::ctx())
        .expect("decided")
        .is_some());
    assert!(timed
        .delay(initial, &exact(4, 1), &mut crate::ctx())
        .expect("decided")
        .is_none());
    let past = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&exact(4, 1), crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    assert_eq!(
        timed
            .broken_invariant(&past, &mut crate::ctx())
            .expect("decided"),
        Some(format!("{timeout}/max"))
    );
}

/// Part of FR-230-AC-21 (TC-685), SR-1676001 FND-002: the alternatives of
/// a `forall` family whose body has two parts at each held slot are a
/// product over the held slots, charged against the expansion's
/// `max_candidates`. Under `max_candidates` 12, `forall(e in self.ts: e.n
/// = 2 implies e.x >= 1 ms)` over two `Timer { n: 1 }` elements (2 + 4
/// alternatives charged) expands, and over four (2 + 4 + 8 + 16) stops
/// `resource_exhausted` naming `max_candidates` instead of listing them.
#[trace("TC-685")]
#[test]
fn a_family_product_is_charged_against_max_candidates() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let expanded = |held: usize| {
        let world = world_holding(
            ungranted(timer_sequence_document(None), &["ts"]),
            "",
            &only(
                &["work"],
                "pre Near using v on M::Call::work { forall(e in self.ts: e.n = 2 implies e.x >= 1 ms) }\n",
            ),
            json!({"t": timer("0"), "ts": {"sequence": vec![timer("1"); held]}}),
        );
        let limited = system_limited(&world, &["c"], 12);
        let timed = TimedSystem::new(&limited, "M", &crate::ctx()).expect("a timed subject");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")[..]
        else {
            panic!("one initial state");
        };
        timed
            .guarded_steps(initial.discrete(), &mut crate::ctx())
            .map(|steps| steps.len())
    };
    assert!(expanded(2).is_ok(), "{:?}", expanded(2));
    let Err(TimedStop::Expansion(stop)) = expanded(4) else {
        panic!("the product stops: {:?}", expanded(4));
    };
    assert_eq!(
        stop.limit(),
        Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates)
    );
}

/// `timer_document` with a record `Holder { ts: Timer [0, 2] }` and a field
/// `hs: Sequence<Holder>` with no declared maximum.
fn holders_document() -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
    let holder = ident("Holder");
    let mut ts = wire_field("ts", &ident("Timer"));
    let identity = format!("{holder}/ts");
    ts["identity"] = json!(identity);
    ts["origin"] = origin(&identity);
    ts["multiplicity"] = json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    let types = document["types"].as_array_mut().expect("types");
    types.push(wire_type(&holder, "value_record", json!({"fields": [ts]})));
    let mut hs = wire_field("hs", &holder);
    hs["multiplicity"] = json!({"lower": 0, "ordered": true, "unique": false});
    types[1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(hs);
    serde_json::to_vec(&document).expect("JSON")
}

/// Part of FR-230-AC-19 (TC-685), SR-1676001 round 2 CR FND-001: over `hs:
/// Sequence<Holder>` with no declared maximum, `Holder { ts: Timer [0, 2]
/// }`, an element holds as few as no clocks, so `hs` lists `max_clocks`
/// slots and every state within the bound has a place for each live clock.
/// With `max_clocks` 11, three holders of one `Timer` each (9 live clocks:
/// `t.x`, `t.y`, `x` and two for each `Timer`) and four (11) step with every
/// live clock placed, and five (13) stop `MaxClocks`; with `max_clocks` 15
/// six holders (15) step.
#[trace("TC-685")]
#[test]
fn an_unbounded_collection_of_records_places_every_live_clock() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let holder =
        json!({"record": {"type": ident("Holder"), "fields": {"ts": {"sequence": [timer("1")]}}}});
    for (holders, max_clocks, steps) in
        [(3, 11, true), (4, 11, true), (5, 11, false), (6, 15, true)]
    {
        let world = world_holding(
            ungranted(holders_document(), &[]),
            "",
            &only(
                &["send"],
                "post Send using v on M::Call::send { self.phase = 1 }\n",
            ),
            json!({"t": timer("0"), "hs": {"sequence": vec![holder.clone(); holders]}}),
        );
        let held = system(&world);
        let timed = TimedSystem::with_max_clocks(
            &held,
            "M",
            std::num::NonZeroU64::new(max_clocks).expect("positive"),
            &crate::ctx(),
        )
        .expect("a timed subject");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")[..]
        else {
            panic!("one initial state");
        };
        let live = timed
            .live_clocks(initial.discrete(), &crate::ctx())
            .expect("admitted");
        assert_eq!(live, 3 + 2 * holders as u64);
        let placed = timed
            .places()
            .iter()
            .filter(|place| {
                timed
                    .live(place, initial.discrete(), &crate::ctx())
                    .expect("admitted")
            })
            .count() as u64;
        let stepped = timed.steps(initial, &mut crate::ctx());
        if steps {
            assert_eq!(placed, live, "{holders} holders at {max_clocks}");
            assert!(
                !stepped.expect("the state steps").is_empty(),
                "{holders} holders at {max_clocks}"
            );
        } else {
            assert!(matches!(
                stepped,
                Err(TimedStop::MaxClocks { max_clocks: actual }) if actual == max_clocks
            ));
        }
    }
}

/// FR-120 "Successors" (TC-472), STD-493 item 21's ruling: a field a frame
/// grants takes every value of its domain, a record or tuple of finite data
/// components included. From `t = Timer { n: 0 }`, `send` (frame `phase`,
/// `inflight`, `late`, `x`, `t`) with the postcondition `self.phase = 1`
/// has 16 successors, one for each `inflight`, `late` and `t.n` (`Phase`
/// holds 4 values), and with `self.t.n = pre(self.t.n)` too has 4. A granted
/// field with no finite domain (`h: Holder { k: Integer }`, `ds:
/// Sequence<Quantity<ms>>` with no declared maximum, `count: Integer`) is an
/// unbounded root, so the bound check refuses the model with
/// `NotSimulated::RequiresBound` and so does building a timed subject over
/// it: no expansion meets such a field.
#[trace("TC-472")]
#[test]
fn a_granted_field_ranges_over_its_finite_domain_or_stops() {
    use fsl_eval::simulation::TransitionSystem;

    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let steps = |post: &str| {
        let world = world_holding(
            timer_document(),
            "",
            &only(
                &["send"],
                &format!("post Send using v on M::Call::send {{ {post} }}\n"),
            ),
            json!({"t": timer.clone()}),
        );
        let held = system(&world);
        let initial = held
            .try_initial(&mut crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0);
        held.successors(&initial, &mut crate::ctx())
            .map(|expansion| expansion.successors.len())
    };
    assert_eq!(steps("self.phase = 1"), Ok(16));
    assert_eq!(steps("self.phase = 1 and self.t.n = pre(self.t.n)"), Ok(4));

    // A record with an unbounded component, and a quantity sequence.
    let document = {
        let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
        let holder = ident("Holder");
        let mut k = wire_field("k", "ix://filament/native/Integer");
        let identity = format!("{holder}/k");
        k["identity"] = json!(identity);
        k["origin"] = origin(&identity);
        let types = document["types"].as_array_mut().expect("types");
        types.push(wire_type(&holder, "value_record", json!({"fields": [k]})));
        let mut ds = wire_field("ds", "ix://filament/unit/ms");
        ds["multiplicity"] = json!({"lower": 0, "ordered": true, "unique": false});
        let fields = types[1]["fields"].as_array_mut().expect("Call fields");
        fields.push(wire_field("h", &holder));
        fields.push(ds);
        fields.push(wire_field("count", "ix://filament/native/Integer"));
        for operation in types[1]["operations"].as_array_mut().expect("operations") {
            if operation["name"] == "send" {
                let modifies = operation["frame"]["modifies"]
                    .as_array_mut()
                    .expect("a frame");
                modifies.push(json!(ident("Call/h")));
                modifies.push(json!(ident("Call/ds")));
                modifies.push(json!(ident("Call/count")));
            }
        }
        serde_json::to_vec(&document).expect("JSON")
    };
    let holder = json!({"record": {"type": ident("Holder"), "fields": {"k": {"integer": "0"}}}});
    // FR-120-AC-25: each of these fields is an unbounded root, so an
    // analysis settles `NotSimulated::RequiresBound` before expanding.
    {
        let world = world_holding(
            document.clone(),
            "",
            &only(&["send"], ""),
            json!({"t": timer.clone(), "h": holder, "ds": {"sequence": []},
                "count": {"integer": "3"}}),
        );
        let held = system(&world);
        let Err(NotSimulated::RequiresBound(bound)) =
            check_model_bounds(&held, BOUND_POSITIONS, &crate::ctx())
        else {
            panic!("h, ds and count require a bound");
        };
        use filament_semantic_value::bound::DomainKey;
        use fsl_foundation::bound::DomainKind;
        let node = fsl_semantics::model::key::object_type_node_key(
            &clock_fixture_key("Call"),
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the actual model owner");
        let domains = bound
            .domains
            .expect("the granted data has unbounded domains");
        assert_eq!(
            domains
                .iter()
                .map(|(key, kind)| (key.clone(), kind))
                .collect::<Vec<_>>(),
            vec![
                (
                    DomainKey::Node {
                        node: node.clone(),
                        path: vec![0, 0],
                    },
                    DomainKind::Integer,
                ),
                (
                    DomainKey::Node {
                        node: node.clone(),
                        path: vec![0, 1],
                    },
                    DomainKind::Collection,
                ),
                (
                    DomainKey::Node {
                        node: node.clone(),
                        path: vec![0, 1, 0],
                    },
                    DomainKind::Quantity,
                ),
                (
                    DomainKey::Node {
                        node,
                        path: vec![0, 2, 0],
                    },
                    DomainKind::Integer,
                ),
            ]
        );
        // A timed subject is built only to be expanded, so it refuses too.
        assert!(matches!(
            TimedSystem::new(&held, "M", &crate::ctx()),
            Err(
                fsl_eval::simulation::model::TimedSubjectRefusal::NotSimulated(
                    NotSimulated::RequiresBound(_)
                )
            )
        ));
    }
}

/// TC-1270: a scalar type `Int[0, max]` named `name`.
fn int_type(name: &str, max: u64) -> Json {
    let identity = ident(name);
    let constraint = |keyword: &str, value: String| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    wire_type(
        &identity,
        "value_type",
        json!({"scalar": "integer",
            "constraints": [constraint("min", "0".to_owned()), constraint("max", max.to_string())]}),
    )
}

/// TC-1270: a record type `name` with `fields` (name, type, optional).
fn record_type(name: &str, fields: &[(&str, &str, bool)]) -> Json {
    let identity = ident(name);
    let fields: Vec<Json> = fields
        .iter()
        .map(|(field, type_ref, optional)| {
            let mut member = wire_field(field, type_ref);
            let member_identity = format!("{identity}/{field}");
            member["identity"] = json!(member_identity);
            member["origin"] = origin(&member_identity);
            if *optional {
                member["presence"] = json!("optional");
            }
            member
        })
        .collect();
    wire_type(&identity, "value_record", json!({"fields": fields}))
}

/// TC-1270's fixture over `timer_document`: the types `types`, the fields
/// `fields` on `Call` (name, type, optional, multiplicity), `work` granting
/// `work` and `tick` granting `tick`, an enum `Color` and an `Int[0, 2]`
/// and `Int[0, 1]` when `colors`.
fn cells_document(
    types: Vec<Json>,
    fields: Vec<(&str, String, Option<Json>)>,
    work: &[&str],
    tick: &[&str],
) -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
    let color = ident("Color");
    let case = |name: &str, line: u64| {
        json!({"identity": ident(&format!("variant/Color-{name}")), "name": name,
            "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
                "startLine": line, "startColumn": 3}}})
    };
    let all = document["types"].as_array_mut().expect("types");
    all.push(int_type("Int2", 2));
    all.push(int_type("Int1", 1));
    all.push(wire_type(
        &color,
        "mode",
        json!({"variants": [case("red", 10), case("blue", 11), case("green", 12)]}),
    ));
    all.extend(types);
    for (name, type_ref, multiplicity) in fields {
        let mut member = wire_field(name, &type_ref);
        match multiplicity {
            Some(Json::String(presence)) => member["presence"] = json!(presence),
            Some(multiplicity) => member["multiplicity"] = multiplicity,
            None => {}
        }
        all[1]["fields"]
            .as_array_mut()
            .expect("Call fields")
            .push(member);
    }
    for operation in all[1]["operations"].as_array_mut().expect("operations") {
        // No operation creates a `Call`, so only the fields a frame names
        // are granted.
        operation["frame"]["creates"] = json!([]);
        let granted: &[&str] = match operation["name"].as_str() {
            Some("work") => work,
            Some("tick") => tick,
            _ => continue,
        };
        operation["frame"]["modifies"] = json!(granted
            .iter()
            .map(|field| ident(&format!("Call/{field}")))
            .collect::<Vec<_>>());
    }
    let constructs = document["constructs"].as_array_mut().expect("constructs");
    constructs.push(json!({
        "kind": {"module": PACKAGE, "name": "mode"}, "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "enumeration",
            "members": {"variants": "required"}, "meaning": meaning::VARIANT_TYPE}}));
    serde_json::to_vec(&document).expect("JSON")
}

/// The successors `operation` has from the initial state of `world`, each
/// as the debug text of `field`'s value.
fn granted_values(world: &World, operation: &str, field: &str) -> Vec<String> {
    use fsl_eval::simulation::TransitionSystem;
    let held = system(world);
    let initial = held
        .try_initial(&mut crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let key = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(&format!("Call/{field}")),
    };
    held.successors(&initial, &mut crate::ctx())
        .expect("the state expands")
        .successors
        .into_iter()
        .filter(|(transition, _)| format!("{transition:?}").contains(&format!("Call/{operation}")))
        .map(|(_, post)| {
            post.state()
                .populations
                .values()
                .find_map(|objects| objects.get("c"))
                .and_then(|object| object.fields.get(&key))
                .map(|value| deep_text(value))
                .unwrap_or_else(|| "absent".to_owned())
        })
        .collect()
}

/// FR-120-AC-22, FR-120-AC-23 and FR-120-AC-24 (TC-1270): over `Call`, a
/// granted `cfg: Cfg { on: Boolean, n: Int[0, 2] }` has 6 values, `on`
/// most significant; `w: Wrap { c: Cfg, o?: Boolean }` 18; `r1: R1 { c:
/// Cfg, a: Boolean }` 12; a granted `col: Color` 3 in declaration order;
/// `pick: Pick { col: Color, on: Boolean }` 6 and `note: Note { note?:
/// Boolean, n: Int[0, 1] }` 6, `note` absent first; `t: Timer { x, y:
/// Clock; n: Phase }` 4, its clocks no factor; `sw: Stopwatch { x, y:
/// Clock }` one value; `mx: Mix { t: Timer, b: Boolean }` 8; `oc?: Cfg`
/// and `sq: Cfg [0, 1]` 7 each. No such field
/// is an unbounded root, so the model passes FR-120's requires-bound check.
/// Not covered: the
/// tuple `Pr`, which a domain package cannot declare.
#[trace("TC-1270", "FR-120-AC-22", "FR-120-AC-23")]
#[test]
fn a_record_of_finite_components_is_a_finite_domain() {
    let int2 = ident("Int2");
    let int1 = ident("Int1");
    let color = ident("Color");
    let types = vec![
        record_type(
            "Cfg",
            &[
                ("on", "ix://filament/native/Boolean", false),
                ("n", &int2, false),
            ],
        ),
        record_type(
            "Wrap",
            &[
                ("c", &ident("Cfg"), false),
                ("o", "ix://filament/native/Boolean", true),
            ],
        ),
        record_type(
            "R1",
            &[
                ("c", &ident("Cfg"), false),
                ("a", "ix://filament/native/Boolean", false),
            ],
        ),
        record_type(
            "Pick",
            &[
                ("col", &color, false),
                ("on", "ix://filament/native/Boolean", false),
            ],
        ),
        record_type(
            "Note",
            &[
                ("note", "ix://filament/native/Boolean", true),
                ("n", &int1, false),
            ],
        ),
        record_type(
            "Stopwatch",
            &[
                ("x", "ix://filament/native/Clock", false),
                ("y", "ix://filament/native/Clock", false),
            ],
        ),
        record_type(
            "Mix",
            &[
                ("t", &ident("Timer"), false),
                ("b", "ix://filament/native/Boolean", false),
            ],
        ),
    ];
    let cfg = |on: bool, n: u8| {
        json!({"record": {"type": ident("Cfg"), "fields": {
        "on": {"boolean": on}, "n": {"integer": n.to_string()}}}})
    };
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let initial = json!({
        "t": timer.clone(),
        "cfg": cfg(false, 0),
        "w": {"record": {"type": ident("Wrap"), "fields": {"c": cfg(false, 0), "o": {"absent": {}}}}},
        "r1": {"record": {"type": ident("R1"), "fields": {"c": cfg(false, 0), "a": {"boolean": false}}}},
        "col": {"variant": {"type": color, "case": "red"}},
        "pick": {"record": {"type": ident("Pick"), "fields": {
            "col": {"variant": {"type": color, "case": "red"}}, "on": {"boolean": false}}}},
        "note": {"record": {"type": ident("Note"), "fields": {"note": {"absent": {}}, "n": {"integer": "0"}}}},
        "sw": {"record": {"type": ident("Stopwatch"), "fields": {}}},
        "mx": {"record": {"type": ident("Mix"), "fields": {"t": timer, "b": {"boolean": false}}}},
        "sq": {"sequence": []},
        "oc": {"absent": {}},
    });
    let fields = vec![
        ("cfg", ident("Cfg"), None),
        ("w", ident("Wrap"), None),
        ("r1", ident("R1"), None),
        ("col", color.clone(), None),
        ("pick", ident("Pick"), None),
        ("note", ident("Note"), None),
        ("sw", ident("Stopwatch"), None),
        ("mx", ident("Mix"), None),
        ("oc", ident("Cfg"), Some(json!("optional"))),
        (
            "sq",
            ident("Cfg"),
            Some(json!({"lower": 0, "upper": 1, "ordered": true, "unique": false})),
        ),
    ];
    let counts = |granted: &str| {
        let world = world_holding(
            cells_document(types.clone(), fields.clone(), &[granted], &[]),
            "",
            &only(&["work"], ""),
            initial.clone(),
        );
        let held = system(&world);
        check_model_bounds(&held, BOUND_POSITIONS, &crate::ctx())
            .unwrap_or_else(|refusal| panic!("{granted} is bounded: {refusal:?}"));
        granted_values(&world, "work", granted)
    };
    let values = counts("cfg");
    assert_eq!(values.len(), 6, "{values:#?}");
    // `on` most significant: false for the first three, `n` ascending.
    assert!(
        values[..3]
            .iter()
            .all(|value| value.contains("Boolean(false)")),
        "{values:#?}"
    );
    assert!(values[3..]
        .iter()
        .all(|value| value.contains("Boolean(true)")));
    assert_eq!(counts("w").len(), 18);
    assert_eq!(counts("r1").len(), 12);
    let colors = counts("col");
    assert_eq!(colors.len(), 3);
    assert!(
        colors[0].contains("rank: 0") && colors[2].contains("rank: 2"),
        "{colors:?}"
    );
    assert_eq!(counts("pick").len(), 6);
    let notes = counts("note");
    assert_eq!(notes.len(), 6);
    assert!(notes[0].contains("Absent"), "{notes:?}");
    assert_eq!(counts("t").len(), 4);
    assert_eq!(counts("sw").len(), 1);
    assert_eq!(counts("mx").len(), 8);
    assert_eq!(counts("oc").len(), 7);
    assert_eq!(counts("sq").len(), 7);
}

/// FR-120-AC-25 (TC-1270): a granted record with an unbounded non-clock
/// component, `op: Open { n: Integer, b: Boolean }`, `tm: Tm { x: Clock, k:
/// Integer }` (its clock does not bound it) and `wr: Wrap2 { o: Open }`, is
/// an unbounded root: `explore_model` and `sample_model` return
/// `NotSimulated::RequiresBound` naming one domain, before any state is
/// expanded. Not covered: the union
/// `U { a, b(Boolean) }`, whose payload case FSL's package intake refuses
/// (`Variant.payloadType`).
#[trace("TC-1270", "FR-120-AC-25")]
#[test]
fn a_record_with_an_unbounded_component_requires_a_bound() {
    let types = vec![
        record_type(
            "Open",
            &[
                ("n", "ix://filament/native/Integer", false),
                ("b", "ix://filament/native/Boolean", false),
            ],
        ),
        record_type(
            "Tm",
            &[
                ("x", "ix://filament/native/Clock", false),
                ("k", "ix://filament/native/Integer", false),
            ],
        ),
        record_type("Wrap2", &[("o", &ident("Open"), false)]),
    ];
    let open = json!({"record": {"type": ident("Open"), "fields": {
        "n": {"integer": "0"}, "b": {"boolean": false}}}});
    let initial = json!({
        "t": {"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}},
        "op": open.clone(),
        "tm": {"record": {"type": ident("Tm"), "fields": {"k": {"integer": "0"}}}},
        "wr": {"record": {"type": ident("Wrap2"), "fields": {"o": open}}},
    });
    for granted in ["op", "tm", "wr"] {
        let world = world_holding(
            cells_document(
                types.clone(),
                vec![
                    ("op", ident("Open"), None),
                    ("tm", ident("Tm"), None),
                    ("wr", ident("Wrap2"), None),
                ],
                &[granted],
                &[],
            ),
            "",
            &only(&["work"], ""),
            initial.clone(),
        );
        let held = system(&world);
        let explored = fsl_eval::simulation::model::explore_model(
            &held,
            BOUND_POSITIONS,
            fsl_eval::simulation::ExplorationLimits::default(),
            || false,
            &mut crate::ctx(),
        );
        let Err(NotSimulated::RequiresBound(bound)) = explored else {
            panic!("{granted} requires a bound: {explored:?}");
        };
        assert_eq!(
            format!("{:?}", bound.domains).matches("Node {").count(),
            1,
            "{granted}: {:?}",
            bound.domains
        );
        let sampler = filament_semantic_value::selection::DefinitionRef::new(
            "agent-ix",
            "filament.simulation.sampler/v1",
        )
        .expect("a valid DefinitionRef");
        let sampled = fsl_eval::simulation::model::sample_model(
            &held,
            BOUND_POSITIONS,
            &sampler,
            424_242,
            0,
            4,
            &mut crate::ctx(),
        );
        assert!(
            matches!(
                sampled,
                Err(fsl_eval::simulation::model::ModelSampleError::NotSimulated(
                    NotSimulated::RequiresBound(_)
                ))
            ),
            "{granted}: {sampled:?}"
        );
    }
}

/// Part of FR-120-AC-23 (TC-1270): an operation parameter `c: Color` and a
/// result of type `Color` (`red`, `blue`, `green`) are finite domains, so
/// the model passes FR-120's requires-bound check, and `work` (no clause,
/// granting nothing) has one successor for each parameter value, its result
/// the first of its domain in canonical order.
#[trace("TC-1270", "FR-120-AC-23")]
#[test]
fn an_enum_parameter_and_result_are_finite() {
    use fsl_eval::simulation::TransitionSystem;

    let mut document: Json =
        serde_json::from_slice(&cells_document(vec![], vec![], &[], &[])).expect("JSON");
    let color = ident("Color");
    for operation in document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        if operation["name"] == "work" {
            let identity = ident("Call/work/c");
            operation["params"] = json!([{
                "identity": identity, "origin": origin(&identity), "name": "c",
                "typeRef": color, "presence": "required", "nullable": false,
                "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            }]);
            operation["returns"] = json!({"typeRef": color, "nullable": false,
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}});
        }
    }
    let world = world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        &only(&["work"], ""),
        json!({"t": {"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}}}),
    );
    let held = system(&world);
    check_model_bounds(&held, BOUND_POSITIONS, &crate::ctx())
        .unwrap_or_else(|refusal| panic!("an enum is bounded: {refusal:?}"));
    let initial = held
        .try_initial(&mut crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let work = held
        .successors(&initial, &mut crate::ctx())
        .expect("the state expands")
        .successors
        .iter()
        .filter(|(transition, _)| format!("{transition:?}").contains("Call/work"))
        .count();
    assert_eq!(work, 3);
}

/// [`timer_document`] with `ds: Sequence<Quantity<ms>>` on `Call`, granted
/// by `send`, and a `max` `"3"` on `ms` on `Call` (FSpec FR-154 "Unit
/// bounds").
fn bounded_quantity_document() -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&timer_document()).expect("JSON");
    let call = ident("Call");
    let mut ds = wire_field("ds", "ix://filament/unit/ms");
    ds["multiplicity"] = json!({"lower": 0, "ordered": true, "unique": false});
    let types = document["types"].as_array_mut().expect("types");
    types[1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(ds);
    let identity = format!("{call}/constraints/max");
    types[1]["constraints"] = json!([{
        "identity": identity, "keyword": "max", "operands": {"value": "3"},
        "appliesTo": "ix://filament/unit/ms", "diagnosticCode": "bound.max",
        "origin": origin(&identity),
    }]);
    for operation in types[1]["operations"].as_array_mut().expect("operations") {
        if operation["name"] == "send" {
            operation["frame"]["modifies"]
                .as_array_mut()
                .expect("a frame")
                .push(json!(ident("Call/ds")));
        }
    }
    serde_json::to_vec(&document).expect("JSON")
}

/// A Quantity object of `ms` with `magnitude`.
fn ms(magnitude: Json) -> Json {
    json!({"kind": "quantity", "unit": "ms", "magnitude": magnitude})
}

/// A Rational magnitude `numerator`/`denominator`.
fn ratio(numerator: &str, denominator: &str) -> Json {
    json!({"kind": "rational", "numerator": numerator, "denominator": denominator})
}

/// The refusal admitting `world`'s initial snapshot gives, as its debug text.
fn initial_refusal(world: &World) -> String {
    let refused = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = system(world);
    }));
    let Err(panicked) = refused else {
        panic!("the initial snapshot refuses");
    };
    panicked
        .downcast_ref::<String>()
        .cloned()
        .unwrap_or_default()
}

/// FR-106 "A Quantity value" (part of FR-106-AC-59, TC-1171) and part of
/// FR-230-AC-26 (TC-685) with FSpec FR-154-AC-29: over `ds:
/// Sequence<Quantity<ms>>` and a `max` `"3"` on `ms`, an initial `ds` of
/// `[3/6 ms, 1.5 ms (Decimal)]` admits as `1/2` and `3/2` ms; `unit` `"s"`
/// refuses `wrong-value-kind` naming `unit`, a `denominator` `"0"`
/// `invalid-value` naming `denominator` at the path `0`, `magnitude`, and a
/// Decimal `scale` `"-1"` `invalid-value` naming `scale`; an initial `4 ms`
/// refuses `invalid-value` naming the constraint, `max` and `3` at element
/// 0. Not covered: a stepped quantity, which needs a granted quantity field
/// with a finite domain; a quantity's magnitude has none, so FR-120's bound
/// check refuses every model whose step could write one.
#[trace("TC-685")]
#[test]
fn a_unit_bound_is_checked_on_supplied_quantities() {
    use fsl_eval::simulation::TransitionSystem;
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let world_with = |ds: Json, post: &str| {
        world_holding(
            bounded_quantity_document(),
            "",
            &only(
                &["send"],
                &format!(
                    "post Send using v on M::Call::send {{ self.phase = 1 and self.inflight \
                     and self.late and self.t.n = pre(self.t.n) and {post} }}\n"
                ),
            ),
            json!({"t": timer.clone(), "ds": {"sequence": ds}}),
        )
    };
    let decimal = json!({"kind": "decimal", "coefficient": "15", "scale": "1"});
    let world = world_with(
        json!([ms(ratio("3", "6")), ms(decimal)]),
        "self.ds = pre(self.ds)",
    );
    let held = system(&world);
    let initial = held
        .try_initial(&mut crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let ds = populations_text(&initial);
    assert!(
        ds.contains("numerator: Integer(1), denominator: Integer(2)")
            && ds.contains("numerator: Integer(3), denominator: Integer(2)"),
        "{ds}"
    );

    for (ds, expected) in [
        (
            json!([{"kind": "quantity", "unit": "s", "magnitude": ratio("1", "2")}]),
            ["wrong-value-kind", "\"member\": \"unit\""],
        ),
        (
            json!([ms(ratio("1", "0"))]),
            ["invalid-value", "\"member\": \"denominator\""],
        ),
        (
            json!([ms(
                json!({"kind": "decimal", "coefficient": "15", "scale": "-1"})
            )]),
            ["invalid-value", "\"member\": \"scale\""],
        ),
        (
            json!([ms(ratio("4", "1"))]),
            ["invalid-value", "\"keyword\": \"max\""],
        ),
    ] {
        let refusal = initial_refusal(&world_with(ds.clone(), "self.ds = pre(self.ds)"));
        for part in expected {
            assert!(refusal.contains(part), "{ds}: {refusal}");
        }
    }
    let refusal = initial_refusal(&world_with(
        json!([ms(ratio("1", "0"))]),
        "self.ds = pre(self.ds)",
    ));
    assert!(
        refusal.contains("Index(0), Field(\"magnitude\")"),
        "{refusal}"
    );
}

/// A multiplicity `{lower, upper, ordered, unique}`; no `upper` when `max`
/// is `None`.
fn shape(max: Option<u64>, ordered: bool, unique: bool) -> Json {
    match max {
        Some(max) => json!({"lower": 0, "upper": max, "ordered": ordered, "unique": unique}),
        None => json!({"lower": 0, "ordered": ordered, "unique": unique}),
    }
}

/// The empty value of a collection of `shape`.
fn empty(ordered: bool, unique: bool) -> Json {
    match (ordered, unique) {
        (true, false) => json!({"sequence": []}),
        (false, true) => json!({"set": []}),
        _ => json!({"bag": []}),
    }
}

/// FR-120-AC-26 (TC-1270): a granted sequence, set or bag with a declared
/// maximum over a finite element is a finite domain, clock components
/// adding no factor: `Sequence<Cfg>[0, 2]` 43 (`[]`, then `[c0]` to `[c5]`,
/// then `[c0, c0]`, `[c0, c1]`, ...), `Sequence<Timer>[0, 2]` 21 and `[0,
/// 3]` 85 (`Timer`'s `n` is `Int[0, 3]`), `Sequence<Tick>[0, 3]` 4,
/// `Set<Cfg>[0, 1]` 7 and `[0, 2]` 22, ordered by count and then ascending
/// `Cfg`, `Bag<Cfg>[0, 2]` 28, `Set<Timer>[0, 2]` 11 and `Bag<Timer>[0, 2]`
/// 15. `Sequence<Open>[0, 1]` and `Sequence<Cfg>`, `Set<Cfg>` with no
/// declared maximum are unbounded roots. Not covered: `Sequence<Clock>`,
/// `Sequence<Option<Clock>>` and `Set<Clock>`, whose fields hold no data in
/// the checked package, a `Reference<Clock>` field and a `Map`, which a
/// domain package here cannot declare.
#[trace("TC-1270")]
#[test]
fn a_bounded_collection_of_finite_elements_is_a_finite_domain() {
    let int2 = ident("Int2");
    let types = vec![
        record_type(
            "Cfg",
            &[
                ("on", "ix://filament/native/Boolean", false),
                ("n", &int2, false),
            ],
        ),
        record_type("Tick", &[("x", "ix://filament/native/Clock", false)]),
        record_type(
            "Open",
            &[
                ("n", "ix://filament/native/Integer", false),
                ("b", "ix://filament/native/Boolean", false),
            ],
        ),
    ];
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let granted = |element: &str, max: Option<u64>, ordered: bool, unique: bool| {
        let world = world_holding(
            cells_document(
                types.clone(),
                vec![("g", ident(element), Some(shape(max, ordered, unique)))],
                &["g"],
                &[],
            ),
            "",
            &only(&["work"], ""),
            json!({"t": timer.clone(), "g": empty(ordered, unique)}),
        );
        let held = system(&world);
        let bounded = check_model_bounds(&held, BOUND_POSITIONS, &crate::ctx()).is_ok();
        bounded.then(|| granted_values(&world, "work", "g"))
    };
    let sequence = |element, max| granted(element, Some(max), true, false);
    let set = |element, max| granted(element, Some(max), false, true);
    let bag = |element, max| granted(element, Some(max), false, false);
    let count = |values: Option<Vec<String>>| values.map(|values| values.len());

    let cfg = sequence("Cfg", 2).expect("bounded");
    assert_eq!(cfg.len(), 43);
    let elements = |value: &str| value.matches("CompositeValue").count();
    let n = |value: &str, k: u8| value.matches(&format!("Integer(Integer({k}))")).count();
    let falses = |value: &str| value.matches("Boolean(false)").count();
    // `[]`, then `[c0]` = (false, 0) and `[c1]` = (false, 1), then `[c0,
    // c0]` and `[c0, c1]`.
    assert_eq!(elements(&cfg[0]), 0);
    assert_eq!(
        (elements(&cfg[1]), n(&cfg[1], 0), falses(&cfg[1])),
        (1, 1, 1)
    );
    assert_eq!(
        (elements(&cfg[2]), n(&cfg[2], 1), falses(&cfg[2])),
        (1, 1, 1)
    );
    assert_eq!(
        (elements(&cfg[7]), n(&cfg[7], 0), falses(&cfg[7])),
        (2, 2, 2)
    );
    assert_eq!((elements(&cfg[8]), n(&cfg[8], 0), n(&cfg[8], 1)), (2, 1, 1));
    assert_eq!(count(sequence("Timer", 2)), Some(21));
    assert_eq!(count(sequence("Timer", 3)), Some(85));
    assert_eq!(count(sequence("Tick", 3)), Some(4));
    assert_eq!(count(set("Cfg", 1)), Some(7));
    let sets = set("Cfg", 2).expect("bounded");
    assert_eq!(sets.len(), 22);
    assert_eq!(elements(&sets[0]), 0);
    assert_eq!(elements(&sets[6]), 1);
    assert_eq!(elements(&sets[7]), 2);
    assert_eq!(count(bag("Cfg", 2)), Some(28));
    assert_eq!(count(set("Timer", 2)), Some(11));
    assert_eq!(count(bag("Timer", 2)), Some(15));
    assert_eq!(sequence("Open", 1), None);
    assert_eq!(granted("Cfg", None, true, false), None);
    assert_eq!(granted("Cfg", None, false, true), None);
}

/// FR-120-AC-28 (TC-1270 step 7): a granted `OrderedSet` is a finite domain
/// of distinct-element sequences, `OrderedSet<Boolean>[0, 2]` 5 values,
/// `OrderedSet<Int[0, 2]>[0, 3]` and `[0, 5]` 16 each, `OrderedSet<Timer>[0,
/// 2]` 1 + 4 + 12 = 17 (the clock adding no factor), and an
/// `OrderedSet<Clock>`, with or without a declared maximum, 2. Not covered:
/// the `Map` rules, whose key type `filament_exact::MapType` cannot hold
/// (its keys are `Text`) and a domain package cannot declare.
#[trace("TC-1270", "FR-120-AC-28")]
#[test]
fn a_granted_ordered_set_is_a_finite_domain_of_arrangements() {
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let granted = |element: String, max: Option<u64>| {
        // A bare-clock collection holds no data, so no document lists it.
        let mut initial = json!({"t": timer.clone()});
        if !element.ends_with("Clock") {
            initial["g"] = json!({"ordered-set": []});
        }
        let world = world_holding(
            cells_document(
                vec![],
                vec![("g", element, Some(shape(max, true, true)))],
                &["g"],
                &[],
            ),
            "",
            &only(&["work"], ""),
            initial,
        );
        let held = system(&world);
        check_model_bounds(&held, BOUND_POSITIONS, &crate::ctx()).expect("a bounded root");
        granted_values(&world, "work", "g")
    };
    let boolean = "ix://filament/native/Boolean".to_owned();
    let flags = |value: &str| -> Vec<bool> {
        value
            .match_indices("Boolean(")
            .map(|(at, _)| value[at + 8..].starts_with("true"))
            .collect()
    };
    let values = granted(boolean, Some(2));
    assert_eq!(
        values.iter().map(|value| flags(value)).collect::<Vec<_>>(),
        [
            vec![],
            vec![false],
            vec![true],
            vec![false, true],
            vec![true, false]
        ]
    );
    assert_eq!(granted(ident("Int2"), Some(3)).len(), 16);
    assert_eq!(granted(ident("Int2"), Some(5)).len(), 16);
    assert_eq!(granted(ident("Timer"), Some(2)).len(), 17);
    let clock = "ix://filament/native/Clock".to_owned();
    assert_eq!(granted(clock.clone(), Some(2)).len(), 2);
    assert_eq!(granted(clock, None).len(), 2);
}

/// FR-120-AC-26 (TC-1270): no candidate ranges over a clock slot. From a
/// pre-state `ts = [Timer { n: 1 }]` whose `x` is 5 ms, a granted
/// `Sequence<Timer>[0, 2]`'s candidate `[n 1, n 2]` holds `x` 5 ms in slot
/// 0 and a fresh 0 ms in slot 1; a granted `Set<Timer>[0, 2]` from `{ n 1 }`
/// at 5 ms gives the candidate `{n 1, n 2}` `x` 5 ms for `n 1` (matched by
/// equal `n`) and 0 ms for `n 2`, and `{n 2}` 0 ms, and `{n 0, n 1}` 0 ms
/// for `n 0` and 5 ms for `n 1`, carried from slot 0 to slot 1; a granted
/// `OrderedSet<Timer>[0, 2]` matches the same way (FR-120-AC-28), and
/// `carries_clocks` holds for the set and ordered set, not the sequence.
#[trace("TC-1270", "FR-120-AC-28")]
#[test]
fn a_candidate_slot_keeps_its_matched_clock_or_is_fresh() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let rational = |value: i64| {
        crate::support::kernel::rational(Integer::from(value), Integer::from(1_i64))
            .expect("a rational")
    };
    // Each `work` successor from `g` holding `Timer { n: 1 }` with `x` at 5
    // ms: the element `n` and the `x` of each slot of `g`, in slot order.
    let successors = |kind: &str| {
        let (ordered, unique) = (kind != "set", kind != "sequence");
        let held = json!({ kind: [timer("1")] });
        let world = world_holding(
            cells_document(
                vec![],
                vec![("g", ident("Timer"), Some(shape(Some(2), ordered, unique)))],
                &["g"],
                &[],
            ),
            "",
            &only(&["work"], ""),
            json!({"t": timer("0"), "g": held}),
        );
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        // Elements matched by data wherever they land carry clocks between
        // slots; a sequence matches by position.
        assert_eq!(timed.carries_clocks(), unique, "{kind}");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")[..]
        else {
            panic!("one initial state");
        };
        let later = TimedState::new(
            initial.discrete().clone(),
            initial
                .clocks()
                .delayed(&rational(5), crate::shared_bounds(), &crate::builder())
                .expect("admitted"),
        );
        let key = DeclarationKey {
            package: PACKAGE.to_owned(),
            node: ident("Call/g"),
        };
        let mut found: Vec<Vec<(String, Rational)>> = Vec::new();
        for (step, next) in timed
            .steps(&later, &mut crate::ctx())
            .expect("the state expands")
        {
            if !step.operation().contains("Call/work\"") {
                continue;
            }
            let Some(filament_exact::Value::Collection(collection)) = next
                .discrete()
                .state()
                .populations
                .values()
                .find_map(|objects| objects.get("c"))
                .and_then(|object| object.fields.get(&key))
                .map(|value| &**value)
            else {
                panic!("g holds a collection");
            };
            let mut slots: Vec<(usize, Rational)> = timed
                .places()
                .iter()
                .zip(next.clocks().values())
                .filter(|(place, _)| {
                    timed
                        .live(place, next.discrete(), &crate::ctx())
                        .expect("admitted")
                })
                .filter(|(place, _)| {
                    timed.model().clock(place.clock()).is_some_and(|clock| {
                        clock.name().starts_with("g.") && clock.name().ends_with(".x")
                    })
                })
                .map(|(place, value)| (place.slots()[0], crate::num::copy(value)))
                .collect();
            slots.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| crate::num::order(&a.1, &b.1)));
            found.push(
                slots
                    .into_iter()
                    .map(|(slot, value)| {
                        let element = deep_text(&collection.elements()[slot]);
                        let n = element
                            .split("Integer(Integer(")
                            .nth(1)
                            .and_then(|rest| rest.split(')').next())
                            .unwrap_or_default()
                            .to_owned();
                        (n, value)
                    })
                    .collect(),
            );
        }
        found
    };
    let pair = |n: &str, x: i64| (n.to_owned(), rational(x));
    let sequences = successors("sequence");
    assert!(
        sequences.contains(&vec![pair("1", 5), pair("2", 0)]),
        "{sequences:?}"
    );
    assert!(
        sequences.contains(&vec![pair("2", 5), pair("1", 0)]),
        "{sequences:?}"
    );
    assert!(sequences.contains(&vec![]), "{sequences:?}");
    let sets = successors("set");
    assert!(sets.contains(&vec![pair("1", 5), pair("2", 0)]), "{sets:?}");
    assert!(sets.contains(&vec![pair("2", 0)]), "{sets:?}");
    assert!(sets.contains(&vec![pair("0", 0), pair("1", 5)]), "{sets:?}");
    assert!(sets.contains(&vec![pair("1", 5)]), "{sets:?}");
    // An ordered set matches one to one by equal `n` like a set, wherever
    // the element lands: the reordered `[n 2, n 1]` keeps `x` 5 ms with `n
    // 1` in slot 1 and is fresh for `n 2`; the partly matched `[n 0, n 1]`
    // carries slot 0's clock to slot 1.
    let ordered_sets = successors("ordered-set");
    assert!(
        ordered_sets.contains(&vec![pair("2", 0), pair("1", 5)]),
        "{ordered_sets:?}"
    );
    assert!(
        ordered_sets.contains(&vec![pair("0", 0), pair("1", 5)]),
        "{ordered_sets:?}"
    );
    assert!(
        ordered_sets.contains(&vec![pair("1", 5), pair("2", 0)]),
        "{ordered_sets:?}"
    );
    assert!(
        ordered_sets.contains(&vec![pair("2", 0)]),
        "{ordered_sets:?}"
    );
    assert!(
        !ordered_sets.contains(&vec![pair("2", 5), pair("1", 0)]),
        "{ordered_sets:?}"
    );
}

/// FR-120-AC-26 (TC-1270) end to end through EN-1: a model whose `work`
/// grants `ts: Sequence<Timer>[0, 3]` and constrains nothing explores
/// exhaustively, with no requires-bound refusal, to the 85 values of `ts`.
#[trace("TC-1270")]
#[test]
fn exploration_reaches_every_value_of_a_bounded_clock_collection() {
    use fsl_eval::simulation::model::explore_model;
    use fsl_eval::simulation::ExplorationLimits;
    use fsl_eval::simulation::Outcome;

    let world = world_holding(
        cells_document(
            vec![],
            vec![("ts", ident("Timer"), Some(shape(Some(3), true, false)))],
            &["ts"],
            &[],
        ),
        "",
        &only(&["work"], ""),
        json!({"t": {"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}},
            "ts": {"sequence": []}}),
    );
    let held = system(&world);
    let exploration = explore_model(
        &held,
        BOUND_POSITIONS,
        ExplorationLimits::default(),
        || false,
        &mut crate::ctx(),
    )
    .expect("explores");
    let Outcome::Exhaustive(stats) = &exploration.outcome else {
        panic!("an exhaustive run: {:?}", exploration.outcome);
    };
    assert_eq!(stats.states, 85);
}

/// The live clocks of `object`'s places whose clock name starts `prefix`
/// and ends `.x` at `state`, each with its slots and value, in place order.
fn clocks_under(
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    object: &str,
    prefix: &str,
) -> Vec<(Vec<usize>, Rational)> {
    timed
        .places()
        .iter()
        .zip(state.clocks().values())
        .filter(|(place, _)| {
            place.object().object().as_str() == object
                && timed
                    .live(place, state.discrete(), &crate::ctx())
                    .expect("admitted")
                && timed.model().clock(place.clock()).is_some_and(|clock| {
                    clock.name().starts_with(prefix) && clock.name().ends_with(".x")
                })
        })
        .map(|(place, value)| (place.slots().to_vec(), crate::num::copy(value)))
        .collect()
}

/// `value` spelled with what it holds: its `Debug` names only its kind.
/// Integers are `Integer(Integer(n))` and every record is `CompositeValue[..]`.
fn deep_text(value: &filament_exact::Value) -> String {
    use crate::support::kernel::integer_text;
    use filament_exact::{FieldValue, Value};
    let joined = |values: &[Value]| values.iter().map(deep_text).collect::<Vec<_>>().join(", ");
    match value {
        Value::Boolean(value) => format!("Boolean({value})"),
        Value::Integer(value) => format!("Integer(Integer({}))", integer_text(value)),
        Value::Rational(value) => format!(
            "Rational {{ numerator: Integer({}), denominator: Integer({}) }}",
            integer_text(value.numerator()),
            integer_text(value.denominator())
        ),
        Value::Composite(composite) => format!(
            "CompositeValue[{}]",
            composite
                .slots()
                .iter()
                .map(|slot| match slot {
                    FieldValue::Present(value) => deep_text(value),
                    other => format!("{other:?}"),
                })
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Value::Union(union) => {
            format!("{}({})", union.variant().case(), joined(union.payload()))
        }
        Value::Collection(collection) => format!("[{}]", joined(collection.elements())),
        Value::Option(option) => match option.payload() {
            Some(payload) => format!("Some({})", deep_text(payload)),
            None => "None".to_owned(),
        },
        other => crate::support::kernel::value_text(other),
    }
}

/// Every object field of `state` by [`deep_text`]: the values a `Debug` of a
/// state or a step leaves out.
fn populations_text(state: &fsl_eval::simulation::model::ModelSimState) -> String {
    let mut text = String::new();
    for objects in state.state().populations.values() {
        for (id, object) in objects.iter() {
            for (field, value) in &object.fields {
                text.push_str(&format!("{id}.{field:?}={};", deep_text(value)));
            }
        }
    }
    text
}

/// The steps of a state as text, with each post-state's object fields.
fn stepped_text(
    stepped: Result<Vec<(fsl_eval::simulation::model::GuardedStep, TimedState)>, TimedStop>,
) -> String {
    let posts = stepped.as_ref().ok().map(|steps| {
        steps
            .iter()
            .map(|(_, post)| populations_text(post.discrete()))
            .collect::<Vec<_>>()
    });
    format!("{stepped:?} {posts:?}")
}

/// The `n` of each `Timer` in `value`, in order.
fn timer_ns(value: &filament_exact::Value) -> Vec<String> {
    deep_text(value)
        .split("Integer(Integer(")
        .skip(1)
        .filter_map(|rest| rest.split(')').next())
        .map(str::to_owned)
        .collect()
}

/// The value of `object`'s field `field` at `state`.
fn field_of<'s>(state: &'s TimedState, object: &str, field: &str) -> &'s filament_exact::Value {
    let key = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(&format!("Call/{field}")),
    };
    state
        .discrete()
        .state()
        .populations
        .values()
        .find_map(|objects| objects.get(object))
        .and_then(|stored| stored.fields.get(&key))
        .expect("the field is held")
}

/// FR-120-AC-26 (TC-1270), SR-1688001 FND-001: set and bag elements keep
/// their clocks by equal data on every object of the state, not only on
/// the receiver. With `c` and `d` each holding `g = {n 1}` at 5 ms, a `work`
/// step of `c` whose candidate leaves `c` unchanged and gives `d` `{n 0, n
/// 1}` holds `d`'s `n 1` at 5 ms and its fresh `n 0` at 0. A `Bag` matches
/// equal elements one to one in ascending slot order: from `{n 1}` at 5 ms
/// the candidate `{n 1, n 1}` holds 5 ms in slot 0 and 0 in slot 1.
#[trace("TC-1270")]
#[test]
fn set_and_bag_elements_keep_their_clocks_on_every_object() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let fields = |key: &str| {
        json!({"key": key, "type": ident("Call"),
            "fields": initial_fields(json!({"t": timer("0"), "g": {"set": [timer("1")]}}))})
    };
    let world = world_of(
        cells_document(
            vec![],
            vec![("g", ident("Timer"), Some(shape(Some(2), false, true)))],
            &["g"],
            &[],
        ),
        "",
        &only(&["work"], ""),
        json!([fields("c"), fields("d")]),
    );
    let held = system_over(&world, &["c", "d"]);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let later = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&exact(5, 1), crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    let mut seen = 0;
    for (step, next) in timed
        .steps(&later, &mut crate::ctx())
        .expect("the state expands")
    {
        if !step.operation().contains("Call/work\"") || step.receiver().object().as_str() != "c" {
            continue;
        }
        if timer_ns(field_of(&next, "c", "g")) != ["1"]
            || timer_ns(field_of(&next, "d", "g")) != ["0", "1"]
        {
            continue;
        }
        seen += 1;
        assert_eq!(
            clocks_under(&timed, &next, "c", "g."),
            [(vec![0], exact(5, 1))]
        );
        assert_eq!(
            clocks_under(&timed, &next, "d", "g."),
            [(vec![0], exact(0, 1)), (vec![1], exact(5, 1))]
        );
    }
    assert!(seen > 0, "a step gives d {{n 0, n 1}}");

    let world = world_holding(
        cells_document(
            vec![],
            vec![("g", ident("Timer"), Some(shape(Some(2), false, false)))],
            &["g"],
            &[],
        ),
        "",
        &only(&["work"], ""),
        json!({"t": timer("0"), "g": {"bag": [timer("1")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let later = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&exact(5, 1), crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    let (_, twice) = timed
        .steps(&later, &mut crate::ctx())
        .expect("the state expands")
        .into_iter()
        .find(|(_, next)| timer_ns(field_of(next, "c", "g")) == ["1", "1"])
        .expect("a step to {n 1, n 1}");
    assert_eq!(
        clocks_under(&timed, &twice, "c", "g."),
        [(vec![0], exact(5, 1)), (vec![1], exact(0, 1))]
    );
}

/// FR-120-AC-26 (TC-1270), SR-1688001 FND-001: matching reads every
/// collection on a clock's path. A set below a record field, `r: Rack { s:
/// Set<Timer>[0, 2] }`, from `r.s = {n 1}` at 5 ms to the candidate `{n 0,
/// n 1}` holds `n 1` at 5 and `n 0` at 0. A clock below a nested collection
/// of a moved element moves with it: `g: Set<Holder>[0, 2]` with `Holder {
/// ts: Sequence<Timer>[0, 1] }`, from `{Holder [n 1]}` at 5 ms to the
/// candidate `{Holder [], Holder [n 1]}` holds the `ts[0].x` of the element
/// holding `[n 1]` at 5.
#[trace("TC-1270")]
#[test]
fn matching_reads_every_collection_on_the_clock_path() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let member = |owner: &str, name: &str, multiplicity: Json| {
        let mut member = wire_field(name, &ident("Timer"));
        let identity = format!("{}/{name}", ident(owner));
        member["identity"] = json!(identity);
        member["origin"] = origin(&identity);
        member["multiplicity"] = multiplicity;
        member
    };
    let rack = wire_type(
        &ident("Rack"),
        "value_record",
        json!({"fields": [member("Rack", "s", shape(Some(2), false, true))]}),
    );
    let holder = wire_type(
        &ident("Holder"),
        "value_record",
        json!({"fields": [member("Holder", "ts", shape(Some(1), true, false))]}),
    );

    let world = world_holding(
        cells_document(vec![rack], vec![("r", ident("Rack"), None)], &["r"], &[]),
        "",
        &only(&["work"], ""),
        json!({"t": timer("0"),
            "r": {"record": {"type": ident("Rack"), "fields": {"s": {"set": [timer("1")]}}}}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let later = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&exact(5, 1), crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    let (_, grown) = timed
        .steps(&later, &mut crate::ctx())
        .expect("the state expands")
        .into_iter()
        .find(|(_, next)| timer_ns(field_of(next, "c", "r")) == ["0", "1"])
        .expect("a step to r.s = {n 0, n 1}");
    assert_eq!(
        clocks_under(&timed, &grown, "c", "r.s."),
        [(vec![0], exact(0, 1)), (vec![1], exact(5, 1))]
    );

    let world = world_holding(
        cells_document(
            vec![holder],
            vec![("g", ident("Holder"), Some(shape(Some(2), false, true)))],
            &["g"],
            &[],
        ),
        "",
        &only(&["work"], ""),
        json!({"t": timer("0"), "g": {"set": [
            {"record": {"type": ident("Holder"), "fields": {"ts": {"sequence": [timer("1")]}}}}
        ]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let later = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&exact(5, 1), crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    let (_, moved) = timed
        .steps(&later, &mut crate::ctx())
        .expect("the state expands")
        .into_iter()
        .find(|(_, next)| {
            let filament_exact::Value::Collection(holders) = field_of(next, "c", "g") else {
                return false;
            };
            holders.elements().len() == 2 && timer_ns(field_of(next, "c", "g")) == ["1"]
        })
        .expect("a step to {Holder [], Holder [n 1]}");
    let filament_exact::Value::Collection(holders) = field_of(&moved, "c", "g") else {
        panic!("g holds a set");
    };
    let at = holders
        .elements()
        .iter()
        .position(|element| timer_ns(element) == ["1"])
        .expect("the element holding [n 1]");
    assert_eq!(
        clocks_under(&timed, &moved, "c", "g."),
        [(vec![at, 0], exact(5, 1))]
    );
}

/// FR-230-AC-21 (TC-685), SR-1688001 FND-002: a reset by selection writes
/// the post-state element its predicate selects, after the step's matching
/// carries. From `g = {n 1, n 2}` at 3 ms, `work` with `forall(e in self.g:
/// e.n > 1 implies e.x = 0 ms)` gives the candidate `{n 2}` `n 2` at 0,
/// `{n 2, n 3}` both at 0 (`n 3` fresh and selected), and `{n 1, n 2}` `n
/// 1` at 3 and `n 2` at 0.
#[trace("TC-685")]
#[test]
fn a_selection_reset_writes_the_post_state_element() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        cells_document(
            vec![],
            vec![("g", ident("Timer"), Some(shape(Some(2), false, true)))],
            &["g"],
            &[],
        ),
        "",
        &only(
            &["work"],
            "post Work using v on M::Call::work { forall(e in self.g: e.n > 1 implies e.x = 0 ms) }\n",
        ),
        json!({"t": timer("0"), "g": {"set": [timer("1"), timer("2")]}}),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let [initial] = &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")[..]
    else {
        panic!("one initial state");
    };
    let later = timed
        .delay(initial, &exact(3, 1), &mut crate::ctx())
        .expect("decided")
        .expect("no invariant bounds the delay");
    let steps = timed
        .steps(&later, &mut crate::ctx())
        .expect("the state steps");
    let after = |ns: &[&str]| {
        let (_, next) = steps
            .iter()
            .find(|(step, next)| {
                step.operation().contains("Call/work\"") && timer_ns(field_of(next, "c", "g")) == ns
            })
            .unwrap_or_else(|| panic!("a step to {ns:?}"));
        clocks_under(&timed, next, "c", "g.")
            .into_iter()
            .map(|(_, value)| value)
            .collect::<Vec<_>>()
    };
    assert_eq!(after(&["2"]), [exact(0, 1)]);
    assert_eq!(after(&["2", "3"]), [exact(0, 1), exact(0, 1)]);
    assert_eq!(after(&["1", "2"]), [exact(3, 1), exact(0, 1)]);
}

/// The FR-120-AC-22/AC-24 fixture: `Cfg`, `Wrap`, `Stopwatch` and `Mix` on
/// `Call` as fields `cfg`, `w`, `sw` and `mx`, beside `t: Timer`, with `work`
/// granting `granted` and the further unit text `body`.
fn retime_world(granted: &[&str], body: &str) -> World {
    let int2 = ident("Int2");
    let types = vec![
        record_type(
            "Cfg",
            &[
                ("on", "ix://filament/native/Boolean", false),
                ("n", &int2, false),
            ],
        ),
        record_type(
            "Wrap",
            &[
                ("c", &ident("Cfg"), false),
                ("o", "ix://filament/native/Boolean", true),
            ],
        ),
        record_type(
            "Stopwatch",
            &[
                ("x", "ix://filament/native/Clock", false),
                ("y", "ix://filament/native/Clock", false),
            ],
        ),
        record_type(
            "Mix",
            &[
                ("t", &ident("Timer"), false),
                ("b", "ix://filament/native/Boolean", false),
            ],
        ),
    ];
    let cfg = json!({"record": {"type": ident("Cfg"), "fields": {
        "on": {"boolean": false}, "n": {"integer": "0"}}}});
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    world_holding(
        cells_document(
            types,
            vec![
                ("cfg", ident("Cfg"), None),
                ("w", ident("Wrap"), None),
                ("sw", ident("Stopwatch"), None),
                ("mx", ident("Mix"), None),
            ],
            granted,
            &[],
        ),
        "",
        &only(&["work"], body),
        json!({
            "t": timer.clone(),
            "cfg": cfg.clone(),
            "w": {"record": {"type": ident("Wrap"), "fields": {"c": cfg, "o": {"absent": {}}}}},
            "sw": {"record": {"type": ident("Stopwatch"), "fields": {}}},
            "mx": {"record": {"type": ident("Mix"), "fields": {"t": timer, "b": {"boolean": false}}}},
        }),
    )
}

/// FR-120-AC-22 (TC-1270): `work` granting `cfg` (6 values), `t` (4) and
/// `w` (18) has 6 × 4 × 18 = 432 candidates, each counted against
/// `max_candidates`: under the default bound it has 432 successors, and
/// under `max_candidates` 431 it stops `resource_exhausted` naming
/// `max_candidates`. The tuple `Pr` of AC-22 cannot be declared in a domain
/// package, so `t` stands in for its 4 values.
#[trace("TC-1270", "FR-120-AC-22")]
#[test]
fn every_candidate_of_a_record_product_is_charged() {
    use fsl_eval::simulation::TransitionSystem;

    let world = retime_world(&["cfg", "t", "w"], "");
    let held = system(&world);
    check_model_bounds(&held, BOUND_POSITIONS, &crate::ctx()).expect("cfg, t and w are bounded");
    let initial = held
        .try_initial(&mut crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let work = held
        .successors(&initial, &mut crate::ctx())
        .expect("the state expands")
        .successors
        .into_iter()
        .filter(|(transition, _)| format!("{transition:?}").contains("Call/work"))
        .count();
    assert_eq!(work, 432);
    let limited = system_limited(&world, &["c"], 431);
    let initial = limited
        .try_initial(&mut crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let stopped = limited
        .successors(&initial, &mut crate::ctx())
        .map(|expansion| expansion.successors.len());
    let Err(stop) = stopped else {
        panic!("431 candidates stop: {stopped:?}");
    };
    assert_eq!(
        stop.limit(),
        Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates)
    );
}

/// FR-120-AC-24 (TC-1270), the successor half: `work` granting `t`, `sw`
/// and `mx` with the postcondition `self.t = M::Timer { x: 0 ms, y: 0 ms,
/// n: 3 }` (this fixture's `Timer` has two clocks), from a state 5 ms in,
/// has successors that each hold `t.n` 3 with `t.x` and `t.y` reset to 0,
/// while `sw.x`, `sw.y`, `mx.t.x` and every other clock keep 5
/// ms; with no postcondition every successor keeps every clock at 5 ms,
/// and no successor ranges over a clock value.
#[trace("TC-1270")]
#[test]
fn a_granted_record_keeps_its_clocks_unless_reset() {
    let clocks_after = |body: &str| {
        let world = retime_world(&["t", "sw", "mx"], body);
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        let [initial] = &timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")[..]
        else {
            panic!("one initial state");
        };
        let later = TimedState::new(
            initial.discrete().clone(),
            initial
                .clocks()
                .delayed(&exact(5, 1), crate::shared_bounds(), &crate::builder())
                .expect("admitted"),
        );
        timed
            .steps(&later, &mut crate::ctx())
            .expect("the state expands")
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/work\""))
            .map(|(_, next)| {
                let clocks: Vec<(String, Rational)> = timed
                    .places()
                    .iter()
                    .zip(next.clocks().values())
                    .filter(|(place, _)| {
                        timed
                            .live(place, next.discrete(), &crate::ctx())
                            .expect("admitted")
                    })
                    .map(|(place, value)| {
                        (
                            timed
                                .model()
                                .clock(place.clock())
                                .expect("a clock")
                                .name()
                                .to_owned(),
                            crate::num::copy(value),
                        )
                    })
                    .collect();
                (timer_ns(field_of(&next, "c", "t")), clocks)
            })
            .collect::<Vec<_>>()
    };
    let reset = clocks_after(
        "post Retime using v on M::Call::work { self.t = M::Timer { x: 0 ms, y: 0 ms, n: 3 } }\n",
    );
    assert!(!reset.is_empty());
    for (n, clocks) in &reset {
        assert_eq!(n, &["3"], "{clocks:?}");
        for (name, value) in clocks {
            let expected = if name == "t.x" || name == "t.y" {
                exact(0, 1)
            } else {
                exact(5, 1)
            };
            assert_eq!(value, &expected, "{name}");
        }
    }
    let kept = clocks_after("");
    // 4 values of `t`, 1 of `sw`, 8 of `mx`: one successor each.
    assert_eq!(kept.len(), 32);
    assert!(kept
        .iter()
        .all(|(_, clocks)| clocks.iter().all(|(_, value)| *value == exact(5, 1))));
}

/// FR-120-AC-25 (TC-1270), the model-variant union: a granted `choice:
/// Choice`, whose variant type has the nullary case `Empty` and `Enabled`
/// with payload type `Boolean`, is finite with three values in order,
/// `Empty`, `Enabled(false)`, `Enabled(true)`, and adds no unbounded root; a
/// case with payload type `Integer` makes its union an unbounded root. The
/// field is presence-optional and absent initially, as a snapshot has no
/// union value form, so its domain is absent then those three.
#[trace("TC-1270", "FR-120-AC-25")]
#[test]
fn a_model_variant_union_is_finite_by_its_payloads() {
    let mode = |name: &str, payload: &str| {
        let identity = ident(name);
        let case = |case: &str, line: u64, payload: Option<&str>| {
            let mut variant = json!({"identity": ident(&format!("variant/{name}-{case}")),
                "name": case,
                "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
                    "startLine": line, "startColumn": 3}}});
            if let Some(payload) = payload {
                variant["payloadType"] = json!(payload);
            }
            variant
        };
        wire_type(
            &identity,
            "mode",
            json!({"variants": [case("Empty", 20, None), case("Enabled", 21, Some(payload))]}),
        )
    };
    let world = |name: &str, payload: &str| {
        world_holding(
            cells_document(
                vec![mode(name, payload)],
                vec![("choice", ident(name), Some(json!("optional")))],
                &["choice"],
                &[],
            ),
            "",
            &only(&["work"], ""),
            json!({"t": {"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}},
                "choice": {"absent": {}}}),
        )
    };
    let finite = world("Choice", "ix://filament/native/Boolean");
    check_model_bounds(&system(&finite), BOUND_POSITIONS, &crate::ctx())
        .expect("choice is bounded");
    // Absent first, then the union's three values.
    let values = granted_values(&finite, "work", "choice");
    assert_eq!(values.len(), 4, "{values:#?}");
    assert!(values[0].contains("absent"), "{values:#?}");
    assert!(
        values[1].contains("Empty") && !values[1].contains("Boolean"),
        "{values:#?}"
    );
    assert!(
        values[2].contains("Enabled") && values[2].contains("Boolean(false)"),
        "{values:#?}"
    );
    assert!(
        values[3].contains("Enabled") && values[3].contains("Boolean(true)"),
        "{values:#?}"
    );

    let unbounded = world("Big", "ix://filament/native/Integer");
    let Err(NotSimulated::RequiresBound(bound)) =
        check_model_bounds(&system(&unbounded), BOUND_POSITIONS, &crate::ctx())
    else {
        panic!("an Integer payload is unbounded");
    };
    assert_eq!(format!("{:?}", bound.domains).matches("Node {").count(), 1);
}

fn clock_fixture_key(name: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(name),
    }
}

fn clock_composite(world: &World, name: &str) -> filament_exact::NodeKey {
    world
        .package
        .checked()
        .scope()
        .types()
        .composites()
        .find(|declaration| declaration.name() == format!("M::{name}"))
        .expect("the selected composite")
        .key()
}

fn clock_case(world: &World, case: &str) -> filament_exact::Value {
    use filament_semantic_value::declaration::CompositeShape;
    let types = world.package.checked().scope().types();
    let declaration = types
        .composite(
            &clock_composite(world, "ClockChoice"),
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("admitted")
        .expect("union");
    let CompositeShape::Union(members) = declaration.shape() else {
        panic!("union shape");
    };
    let member = members
        .iter()
        .find(|member| member.identifier() == case)
        .expect("case");
    filament_exact::evaluate_union(
        member.positions(),
        member.member().expect("sealed case").clone(),
        Vec::new(),
        crate::shared_bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .completed()
    .expect("the case has no data payload")
}

fn clock_base_fields(world: &World) -> BTreeMap<DeclarationKey, filament_exact::Value> {
    use filament_exact::{FieldValue, Value};
    let types = world.package.checked().scope().types();
    let timer = types
        .record(
            clock_composite(world, "Timer"),
            vec![(
                "n",
                FieldValue::Present(Value::Integer(Integer::from(0_i64))),
            )],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("admitted timer data");
    BTreeMap::from([
        (
            clock_fixture_key("Call/phase"),
            Value::Integer(Integer::from(0_i64)),
        ),
        (clock_fixture_key("Call/inflight"), Value::Boolean(false)),
        (clock_fixture_key("Call/late"), Value::Boolean(false)),
        (clock_fixture_key("Call/t"), timer),
    ])
}

fn clock_fixture_state(
    world: &World,
    held: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    extra: Vec<(&str, filament_exact::Value)>,
) -> TimedState {
    use filament_exact::FieldValue;
    let types = world.package.checked().scope().types();
    let idle = clock_case(world, "Idle");
    let choice = crate::value_copy(&idle);
    let wrap = types
        .record(
            clock_composite(world, "Wrapper"),
            vec![("choice", FieldValue::Present(crate::value_copy(&idle)))],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("required Wrapper field");
    let nested = types
        .tuple(
            clock_composite(world, "NestedSlot"),
            vec![idle],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("required NestedSlot field");
    let mut fields = clock_base_fields(world);
    fields.extend([
        (clock_fixture_key("Call/choice"), choice),
        (clock_fixture_key("Call/wrap"), wrap),
        (clock_fixture_key("Call/nested"), nested),
    ]);
    for (name, value) in extra {
        fields.insert(clock_fixture_key(&format!("Call/{name}")), value);
    }
    clock_state(held, timed, fields)
}

fn clock_state(
    held: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    fields: BTreeMap<DeclarationKey, filament_exact::Value>,
) -> TimedState {
    use fsl_semantics::model::state::{ModelState, StateObject};
    let state = ModelState {
        populations: BTreeMap::from([(
            clock_fixture_key("calls"),
            Arc::new(BTreeMap::from([(
                Arc::<str>::from("c"),
                Arc::new(StateObject {
                    type_identity: clock_fixture_key("Call"),
                    fields: fields
                        .into_iter()
                        .map(|(key, value)| (key, crate::boxed(value)))
                        .collect(),
                }),
            )])),
        )]),
        extents: Vec::new(),
    };
    TimedState::new(
        held.pre_state(state, held.declared_anchor()),
        ClockValuation::new(
            (0..timed.places().len())
                .map(|_| exact(0, 1))
                .collect::<Vec<_>>(),
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("admitted"),
    )
}

fn clock_members_document(alias: bool) -> Vec<u8> {
    let choice = ident("ClockChoice");
    let case_origin = json!({"source": {"sourceIdentity": ident("spec"),
        "path": "clock-members.fspec", "startLine": 1, "startColumn": 1}});
    let clock = CLOCK.to_owned();
    let mut types = vec![
        wire_type(
            &choice,
            "mode",
            json!({"variants": [
                {"identity": ident("variant/ClockChoice-Armed"), "name": "Armed", "payloadType": clock, "origin": case_origin},
                {"identity": ident("variant/ClockChoice-Idle"), "name": "Idle", "origin": case_origin}
            ]}),
        ),
        record_type("Wrapper", &[("choice", &choice, false)]),
        wire_type(
            &ident("Slot"),
            "tuple",
            json!({"positions": [
                {"identity": ident("Slot/p0"), "typeRef": clock, "origin": origin(&ident("Slot/p0"))},
                {"identity": ident("Slot/p1"), "typeRef": choice, "origin": origin(&ident("Slot/p1"))}
            ]}),
        ),
        wire_type(
            &ident("NestedSlot"),
            "tuple",
            json!({"positions": [
                {"identity": ident("NestedSlot/p0"), "typeRef": choice, "origin": origin(&ident("NestedSlot/p0"))}
            ]}),
        ),
    ];
    if alias {
        let mut clock_alias = wire_type(&ident("ClockAlias"), "unused", json!({"target": CLOCK}));
        clock_alias["kind"] = json!("alias");
        types.push(clock_alias);
    }
    let mut fields = vec![
        ("choice", choice, None),
        ("wrap", ident("Wrapper"), None),
        ("slot", ident("Slot"), None),
        ("nested", ident("NestedSlot"), None),
    ];
    if alias {
        fields.push(("aliased", ident("ClockAlias"), None));
    }
    let mut document: Json = serde_json::from_slice(&cells_document(
        types,
        fields,
        &["choice", "wrap", "slot", "nested"],
        &["choice", "wrap", "slot", "nested"],
    ))
    .expect("JSON");
    document["constructs"].as_array_mut().expect("constructs").push(json!({
        "kind": {"module": PACKAGE, "name": "tuple"}, "moduleVersion": "1.0.0",
        "construct": {"identity": "value", "shape": "tuple", "members": {"positions": "required"}, "meaning": meaning::TUPLE_VALUE_TYPE}
    }));
    for operation in document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        if operation["name"] != "work" && operation["name"] != "tick" {
            operation["frame"]["modifies"] = json!([]);
        } else {
            operation["frame"]["modifies"] =
                json!([ident("Call/choice"), ident("Call/wrap"), ident("Call/slot")]);
        }
    }
    serde_json::to_vec(&document).expect("JSON")
}

/// Direct, aliased and nested union clock places guard, reset and drop together.
#[trace("TC-1860", "FR-230-AC-63", "FSpec-FR-415-AC-28", "FSpec-FR-322-AC-475")]
#[test]
fn a_model_union_clock_is_live_only_in_its_active_case() {
    use filament_exact::FieldValue;
    for alias in [false, true] {
        let body = "pre Ready using v on M::Call::reply { present(self.choice.Armed) and value(self.choice.Armed) >= 1 ms and present(self.wrap.choice.Armed) and value(self.wrap.choice.Armed) >= 1 ms and present(self.slot[1].Armed) and value(self.slot[1].Armed) >= 1 ms and present(self.nested[0].Armed) and value(self.nested[0].Armed) >= 1 ms }\n\
            post Arm using v on M::Call::work { self.choice = M::ClockChoice::Armed(0 ms) and self.wrap.choice = M::ClockChoice::Armed(0 ms) and self.slot[1] = M::ClockChoice::Armed(0 ms) }\n\
            post Drop using v on M::Call::tick { self.choice = M::ClockChoice::Idle and self.wrap.choice = M::ClockChoice::Idle and self.slot[1] = M::ClockChoice::Idle }\n";
        let world = world_of(
            clock_members_document(alias),
            "",
            &only(&["work", "tick", "reply"], body),
            json!([]),
        );
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("nested clock places check");
        let types = world.package.checked().scope().types();
        let idle_case = clock_case(&world, "Idle");
        let wrap = types
            .record(
                clock_composite(&world, "Wrapper"),
                vec![("choice", FieldValue::Present(crate::value_copy(&idle_case)))],
                crate::shared_bounds(),
                &crate::builder(),
            )
            .expect("wrapper data");
        let slot = types
            .tuple(
                clock_composite(&world, "Slot"),
                vec![crate::value_copy(&idle_case)],
                crate::shared_bounds(),
                &crate::builder(),
            )
            .expect("tuple data excludes Clock");
        let nested = types
            .tuple(
                clock_composite(&world, "NestedSlot"),
                vec![clock_case(&world, "Armed")],
                crate::shared_bounds(),
                &crate::builder(),
            )
            .expect("nested tuple data");
        let idle = clock_fixture_state(
            &world,
            &held,
            &timed,
            vec![
                ("choice", idle_case),
                ("wrap", wrap),
                ("slot", slot),
                ("nested", nested),
            ],
        );
        let idle = TimedState::new(
            idle.discrete().clone(),
            idle.clocks()
                .delayed(&exact(5, 1), crate::shared_bounds(), &crate::builder())
                .expect("admitted"),
        );
        let offered = |state: &TimedState| {
            timed
                .steps(state, &mut crate::ctx())
                .expect("the state steps")
        };
        assert!(
            offered(&idle)
                .iter()
                .all(|(step, _)| !step.operation().contains("Call/reply\"")),
            "inactive cases cannot enable the guarded operation"
        );
        assert_eq!(
            timed
                .live_clocks(idle.discrete(), &crate::ctx())
                .expect("admitted"),
            if alias { 6 } else { 5 }
        );
        if alias {
            let alias_place = timed
                .places()
                .iter()
                .find(|place| {
                    timed
                        .model()
                        .clock(place.clock())
                        .is_some_and(|clock| clock.name() == "aliased")
                })
                .expect("the aliased clock place");
            assert!(timed
                .live(alias_place, idle.discrete(), &crate::ctx())
                .expect("admitted"));
        }
        let armed_steps: Vec<_> = offered(&idle)
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/work\""))
            .collect();
        let [(arm, armed)] = armed_steps.as_slice() else {
            panic!("one activation successor");
        };
        assert_eq!(arm.resets().len(), 3);
        assert_eq!(
            timed
                .live_clocks(armed.discrete(), &crate::ctx())
                .expect("admitted"),
            if alias { 9 } else { 8 }
        );
        for (index, place) in timed.places().iter().enumerate() {
            if timed
                .model()
                .clock(place.clock())
                .is_some_and(|clock| clock.name().ends_with("Armed"))
            {
                assert!(timed
                    .live(place, armed.discrete(), &crate::ctx())
                    .expect("admitted"));
                let clock = timed.model().clock(place.clock()).expect("clock");
                let expected = if clock.name().starts_with("nested") {
                    exact(5, 1)
                } else {
                    exact(0, 1)
                };
                assert_eq!(armed.clocks().get(index), Some(&expected));
            }
        }
        assert!(
            offered(armed)
                .iter()
                .all(|(step, _)| !step.operation().contains("Call/reply\"")),
            "activation resets the deadline"
        );
        let due = TimedState::new(
            armed.discrete().clone(),
            armed
                .clocks()
                .delayed(&exact(1, 1), crate::shared_bounds(), &crate::builder())
                .expect("admitted"),
        );
        assert!(offered(&due)
            .iter()
            .any(|(step, _)| step.operation().contains("Call/reply\"")));
        let drops: Vec<_> = offered(&due)
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/tick\""))
            .collect();
        let [(drop, dropped)] = drops.as_slice() else {
            panic!("one drop successor");
        };
        assert!(drop.resets().is_empty());
        assert_eq!(
            timed
                .live_clocks(dropped.discrete(), &crate::ctx())
                .expect("admitted"),
            if alias { 6 } else { 5 }
        );
        assert!(offered(dropped)
            .iter()
            .all(|(step, _)| !step.operation().contains("Call/reply\"")));
    }
}

/// The data index after a Clock tuple position projects its data slot at run time.
#[trace("TC-1860", "FR-230-AC-63", "FSpec-FR-415-AC-28")]
#[test]
fn a_model_tuple_clock_keeps_the_authored_data_position_at_run_time() {
    use filament_semantic_value::declaration::CompositeShape;
    let slot = ident("Slot");
    let tuple = wire_type(
        &slot,
        "tuple",
        json!({"positions": [
            {"identity": format!("{slot}/p0"), "typeRef": "ix://filament/native/Clock", "origin": origin(&slot)},
            {"identity": format!("{slot}/p1"), "typeRef": ident("Int1"), "origin": origin(&slot)}
        ]}),
    );
    let mut document: Json = serde_json::from_slice(&cells_document(
        vec![tuple],
        vec![("slot", slot, None)],
        &[],
        &[],
    ))
    .expect("JSON");
    document["constructs"].as_array_mut().expect("constructs").push(json!({
        "kind": {"module": PACKAGE, "name": "tuple"}, "moduleVersion": "1.0.0",
        "construct": {"identity": "value", "shape": "tuple", "members": {"positions": "required"},
            "meaning": meaning::TUPLE_VALUE_TYPE}
    }));
    let world = world_of(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        &only(
            &["work"],
            "pre Data using v on M::Call::work { self.slot[1] = 1 }\n",
        ),
        json!([]),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed model");
    let tuple = world
        .package
        .checked()
        .scope()
        .types()
        .composites()
        .find(|ty| ty.name() == "M::Slot")
        .expect("the model tuple");
    let CompositeShape::Tuple(shape) = tuple.shape() else {
        panic!("tuple shape");
    };
    assert_eq!(shape.len(), 1, "the Clock position holds no data");
    let value = world
        .package
        .checked()
        .scope()
        .types()
        .tuple(
            tuple.key(),
            vec![filament_exact::Value::Integer(Integer::from(1_i64))],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the typed data part");
    let state_with_slot = |slot| {
        let mut fields = clock_base_fields(&world);
        fields.insert(clock_fixture_key("Call/slot"), slot);
        clock_state(&held, &timed, fields)
    };
    let state = state_with_slot(value);
    assert_eq!(
        timed
            .steps(&state, &mut crate::ctx())
            .expect("the authored data projection runs")
            .len(),
        1
    );
    assert!(timed.places().iter().any(|place| {
        timed
            .model()
            .clock(place.clock())
            .is_some_and(|clock| clock.name() == "slot.0")
            && timed
                .live(place, state.discrete(), &crate::ctx())
                .expect("admitted")
    }));
    let zero = world
        .package
        .checked()
        .scope()
        .types()
        .tuple(
            tuple.key(),
            vec![filament_exact::Value::Integer(Integer::from(0_i64))],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("zero data");
    let zero = state_with_slot(zero);
    assert!(timed
        .steps(&zero, &mut crate::ctx())
        .expect("the data guard is checked")
        .is_empty());
}

/// A nonterminal tuple position reaches every collection clock after a removed Clock slot.
#[trace("TC-1860", "FR-230-AC-63", "FSpec-FR-322-AC-399")]
#[test]
fn a_model_tuple_clock_traverses_a_nonterminal_collection_and_counts_its_budget() {
    use filament_exact::{FieldValue, Value, ValueType};
    let mut document: Json = serde_json::from_slice(&clock_members_document(false)).expect("JSON");
    let mut holder = record_type("Holder", &[("timers", &ident("Timer"), false)]);
    holder["fields"][0]["multiplicity"] =
        json!({"lower": 0, "upper": 2, "ordered": true, "unique": false});
    let types = document["types"].as_array_mut().expect("types");
    types.push(holder);
    let slot = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Slot"))
        .expect("Slot");
    slot["positions"][1]["typeRef"] = json!(ident("Holder"));
    slot["positions"].as_array_mut().expect("positions").push(json!({"identity": ident("Slot/p2"), "typeRef": ident("Int1"), "origin": origin(&ident("Slot/p2"))}));
    for operation in types[1]["operations"].as_array_mut().expect("operations") {
        operation["frame"]["modifies"] = json!([]);
    }
    let world = world_of(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        &only(
            &["work"],
            "pre Data using v on M::Call::work { self.slot[2] = 1 }\n",
        ),
        json!([]),
    );
    let held = system(&world);
    let types = world.package.checked().scope().types();
    let timer = types
        .record(
            clock_composite(&world, "Timer"),
            vec![(
                "n",
                FieldValue::Present(Value::Integer(Integer::from(0_i64))),
            )],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("Timer");
    let holder_type = types
        .composite(
            &clock_composite(&world, "Holder"),
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("admitted")
        .expect("Holder");
    let filament_semantic_value::declaration::CompositeShape::Record(fields) = holder_type.shape()
    else {
        panic!("record");
    };
    let ValueType::Collection(collection) = fields[0].value_type() else {
        panic!("Timer collection");
    };
    let timers = filament_exact::form_collection(
        collection.as_ref(),
        vec![crate::value_copy(&timer), timer],
        crate::shared_bounds(),
        &crate::support::route::builder(crate::support::route::STORAGE_BYTES),
    )
    .completed()
    .expect("two admitted timers");
    let holder = types
        .record(
            holder_type.key(),
            vec![("timers", FieldValue::Present(timers))],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("typed Holder");
    let slot = types
        .tuple(
            clock_composite(&world, "Slot"),
            vec![holder, Value::Integer(Integer::from(1_i64))],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("Clock is absent from the data tuple");
    let idle = clock_case(&world, "Idle");
    let wrapper = types
        .record(
            clock_composite(&world, "Wrapper"),
            vec![("choice", FieldValue::Present(crate::value_copy(&idle)))],
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("Wrapper");
    for max_clocks in [7, 8] {
        let timed = TimedSystem::with_max_clocks(
            &held,
            "M",
            std::num::NonZeroU64::new(max_clocks).expect("positive"),
            &crate::ctx(),
        )
        .expect("a bounded collection path");
        let state = clock_fixture_state(
            &world,
            &held,
            &timed,
            vec![
                ("choice", crate::value_copy(&idle)),
                ("wrap", crate::value_copy(&wrapper)),
                ("slot", crate::value_copy(&slot)),
            ],
        );
        assert_eq!(
            timed
                .live_clocks(state.discrete(), &crate::ctx())
                .expect("admitted"),
            8
        );
        assert_eq!(
            timed
                .places()
                .iter()
                .filter(|place| timed
                    .live(place, state.discrete(), &crate::ctx())
                    .expect("admitted"))
                .count(),
            8
        );
        if max_clocks == 7 {
            assert!(matches!(
                timed.steps(&state, &mut crate::ctx()),
                Err(TimedStop::MaxClocks { max_clocks: actual }) if actual == max_clocks
            ));
        } else {
            assert_eq!(
                timed
                    .steps(&state, &mut crate::ctx())
                    .expect("all tuple collection clocks fit")
                    .len(),
                1
            );
        }
    }
}

/// FR-120-AC-26 (TC-1270) with the STD-508 ruling on collections of bare
/// clocks: `sk: Sequence<Clock>[0, 3]` has 4 values and `st: Set<Clock>`
/// with no declared maximum 2, one for each element count, each a root no
/// requires-bound check refuses; an initial state ranges over every count
/// (4 and 2 initial states). From `sk` holding one clock at 5 ms, the
/// candidate count 2 keeps 5 ms in slot 0 and holds a fresh 0 ms in slot 1.
/// A frame-granted `Sequence<Clock>` with no declared maximum is an
/// unbounded frame-granted value, so it requires a bound (FR-120; FR-230's
/// `[min, ∞)` initial range is for an ungranted one).
#[trace("TC-1270")]
#[test]
fn a_collection_of_bare_clocks_ranges_over_its_counts() {
    use fsl_eval::simulation::TransitionSystem;

    let clock = "ix://filament/native/Clock".to_owned();
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let world_of = |name: &str, max: Option<u64>, ordered: bool, unique: bool| {
        world_holding(
            cells_document(
                vec![],
                vec![(name, clock.clone(), Some(shape(max, ordered, unique)))],
                &[name],
                &[],
            ),
            "",
            &only(&["work"], ""),
            json!({"t": timer.clone()}),
        )
    };
    let counts = |world: &World, name: &str| {
        let held = system(world);
        check_model_bounds(&held, BOUND_POSITIONS, &crate::ctx())
            .unwrap_or_else(|refusal| panic!("{name} is bounded: {refusal:?}"));
        (
            held.try_initial(&mut crate::ctx())
                .expect("the fixture native initial domain constructs")
                .len(),
            granted_values(world, "work", name),
        )
    };
    let (initial, values) = counts(&world_of("sk", Some(3), true, false), "sk");
    assert_eq!((initial, values.len()), (4, 4), "{values:?}");
    assert!(values[3].contains("Integer(3)"), "{values:?}");
    let (initial, values) = counts(&world_of("st", None, false, true), "st");
    assert_eq!((initial, values.len()), (2, 2), "{values:?}");
    let unbounded = world_of("sk", None, true, false);
    assert!(matches!(
        check_model_bounds(&system(&unbounded), BOUND_POSITIONS, &crate::ctx()),
        Err(NotSimulated::RequiresBound(_))
    ));

    // Positions keep their clocks; a new slot is fresh.
    let world = world_of("sk", Some(3), true, false);
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let key = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident("Call/sk"),
    };
    let count = |state: &TimedState| {
        state
            .discrete()
            .state()
            .populations
            .values()
            .find_map(|objects| objects.get("c"))
            .and_then(|object| object.fields.get(&key))
            .map(|value| deep_text(value))
            .unwrap_or_default()
    };
    let one = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .find(|state| count(state).contains("Integer(1)"))
        .expect("an initial state holding one clock");
    let five =
        crate::support::kernel::rational(Integer::from(5_i64), Integer::from(1_i64)).expect("5");
    let later = TimedState::new(
        one.discrete().clone(),
        one.clocks()
            .delayed(&five, crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    let (_, two) = timed
        .steps(&later, &mut crate::ctx())
        .expect("the state expands")
        .into_iter()
        .find(|(step, next)| {
            step.operation().contains("Call/work\"") && count(next).contains("Integer(2)")
        })
        .expect("a step to two clocks");
    let mut slots: Vec<(usize, Rational)> = timed
        .places()
        .iter()
        .zip(two.clocks().values())
        .filter(|(place, _)| {
            timed
                .live(place, two.discrete(), &crate::ctx())
                .expect("admitted")
                && !place.slots().is_empty()
        })
        .map(|(place, value)| (place.slots()[0], crate::num::copy(value)))
        .collect();
    slots.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| crate::num::order(&a.1, &b.1)));
    let zero =
        crate::support::kernel::rational(Integer::from(0_i64), Integer::from(1_i64)).expect("0");
    assert_eq!(slots, [(0, five), (1, zero)]);
}

/// [`rpc_document`] whose `work` takes `c: Clock` (FR-230 "Operation
/// parameters") and whose frame names `frame`.
fn clock_parameter_document(frame: &[&str]) -> Vec<u8> {
    clock_operation_document(&[("c", CLOCK)], frame, &[], None)
}

const CLOCK: &str = "ix://filament/native/Clock";

/// [`rpc_document`] whose `work` declares the parameters `params` (name,
/// type), writes `frame` on every object and `receiver` on its receiver
/// only (`modifies self.f`), and returns `returns` when given.
fn clock_operation_document(
    params: &[(&str, &str)],
    frame: &[&str],
    receiver: &[&str],
    returns: Option<&str>,
) -> Vec<u8> {
    with_work_operation(rpc_document(true), params, frame, receiver, returns)
}

fn with_work_operation(
    document: Vec<u8>,
    params: &[(&str, &str)],
    frame: &[&str],
    receiver: &[&str],
    returns: Option<&str>,
) -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&document).expect("JSON");
    let fields = |names: &[&str]| {
        json!(names
            .iter()
            .map(|field| ident(&format!("Call/{field}")))
            .collect::<Vec<_>>())
    };
    for operation in document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        if operation["name"] == "work" {
            operation["params"] = json!(params
                .iter()
                .map(|(name, type_ref)| {
                    let identity = ident(&format!("Call/work/{name}"));
                    json!({
                        "identity": identity, "origin": origin(&identity), "name": name,
                        "typeRef": type_ref, "presence": "required", "nullable": false,
                        "defaultKind": "none",
                        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
                    })
                })
                .collect::<Vec<_>>());
            operation["frame"]["modifies"] = fields(frame);
            if !receiver.is_empty() {
                operation["frame"]["modifies_receiver"] = fields(receiver);
            }
            if let Some(returns) = returns {
                operation["returns"] = json!({"typeRef": returns, "nullable": false,
                    "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false}});
            }
        }
    }
    serde_json::to_vec(&document).expect("JSON")
}

/// FR-230-AC-13 (TC-685), with FR-230-AC-16's domain-package `Clock`
/// parameter: over two calls `c1` and `c2`, `work(c: Clock)` with the
/// postcondition `c = 0 ms` and a frame naming `Call.x` has one instance
/// for each object's place of `Call.x`, each transition naming its place as
/// an opaque `clock_place` argument, and resets that place alone; with the
/// precondition `c >= 1 ms` and no reset it has one instance for each live
/// clock place of the model, each enabled only once its place reads 1 ms.
/// The data clauses never read `c`: the argument is no data value.
#[trace("TC-685")]
#[test]
fn a_clock_parameter_has_one_instance_per_place() {
    let objects = json!([
        {"key": "c1", "type": ident("Call"), "fields": initial_fields(json!({}))},
        {"key": "c2", "type": ident("Call"), "fields": initial_fields(json!({}))},
    ]);
    let reset = world_of(
        clock_parameter_document(&["x"]),
        "",
        &only(
            &["work"],
            "post Work using v on M::Call::work { c = 0 ms }\n",
        ),
        objects.clone(),
    );
    let held = system_over(&reset, &["c1", "c2"]);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let two =
        crate::support::kernel::rational(Integer::from(2_i64), Integer::from(1_i64)).expect("2");
    let later = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&two, crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    let steps = timed
        .steps(&later, &mut crate::ctx())
        .expect("the state expands");
    // Two receivers, each with one instance per object's `x`.
    assert_eq!(steps.len(), 4);
    for (step, next) in &steps {
        let arguments = step.transition().arguments();
        let [place] = arguments else {
            panic!("one argument: {arguments:?}");
        };
        assert!(
            place.contains("clock_place") && place.contains("Call/x"),
            "{place}"
        );
        // The named place is reset; every other place kept its 2 ms.
        let zeros: Vec<usize> = timed
            .places()
            .iter()
            .zip(next.clocks().values())
            .enumerate()
            .filter(|(_, (_, value))| value.numerator().is_zero())
            .map(|(index, _)| index)
            .collect();
        assert_eq!(zeros.len(), 1, "{place}");
        let object = timed.places()[zeros[0]].object();
        let named = format!("\"identity\":\"{}\"", object.object().as_str());
        assert!(place.contains(&named), "{place} names {object:?}");
    }

    let check = world_of(
        clock_parameter_document(&[]),
        "",
        &only(
            &["work"],
            "pre Work using v on M::Call::work { c >= 1 ms }\n",
        ),
        objects,
    );
    let held = system_over(&check, &["c1", "c2"]);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let live = timed
        .places()
        .iter()
        .filter(|place| {
            timed
                .live(place, initial.discrete(), &crate::ctx())
                .expect("admitted")
        })
        .count();
    let steps = timed
        .steps(&initial, &mut crate::ctx())
        .expect("the state expands");
    // Each receiver, each live place: the guard `place >= 1` is no part at
    // 0 ms, and every one is at 1 ms.
    assert_eq!(steps.len(), 0);
    let one =
        crate::support::kernel::rational(Integer::from(1_i64), Integer::from(1_i64)).expect("1");
    let later = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&one, crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    assert_eq!(
        timed
            .steps(&later, &mut crate::ctx())
            .expect("expands")
            .len(),
        2 * live
    );
}

/// The places `next` holds at 0 ms, by index.
fn zero_places(timed: &TimedSystem<'_, '_>, next: &TimedState) -> Vec<usize> {
    timed
        .places()
        .iter()
        .zip(next.clocks().values())
        .enumerate()
        .filter(|(_, (_, value))| value.numerator().is_zero())
        .map(|(index, _)| index)
        .collect()
}

/// Two calls `c1` and `c2` at 2 ms, each with `x`.
fn two_calls_at_two(
    document: Vec<u8>,
    body: &str,
    check: impl FnOnce(&TimedSystem<'_, '_>, &[(fsl_eval::simulation::model::GuardedStep, TimedState)]),
) {
    let objects = json!([
        {"key": "c1", "type": ident("Call"), "fields": initial_fields(json!({}))},
        {"key": "c2", "type": ident("Call"), "fields": initial_fields(json!({}))},
    ]);
    let world = world_of(document, "", &only(&["work"], body), objects);
    let held = system_over(&world, &["c1", "c2"]);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let two =
        crate::support::kernel::rational(Integer::from(2_i64), Integer::from(1_i64)).expect("2");
    let later = TimedState::new(
        initial.discrete().clone(),
        initial
            .clocks()
            .delayed(&two, crate::shared_bounds(), &crate::builder())
            .expect("admitted"),
    );
    let steps = timed
        .steps(&later, &mut crate::ctx())
        .expect("the state expands");
    check(&timed, &steps);
}

/// SR-1709001 FND-001 (TC-685, part of FR-230-AC-13): a `Clock`
/// parameter reset under the receiver-scoped frame `modifies self.x`
/// (FR-103) ranges over the receiver's `x` alone: over two calls, one
/// instance for each receiver, each resetting its own `x` and no other
/// object's.
#[trace("TC-685")]
#[test]
fn a_receiver_scoped_clock_parameter_binds_the_receivers_place() {
    two_calls_at_two(
        clock_operation_document(&[("c", CLOCK)], &[], &["x"], None),
        "post Work using v on M::Call::work { c = 0 ms }\n",
        |timed, steps| {
            assert_eq!(steps.len(), 2);
            for (step, next) in steps {
                let [zero] = zero_places(timed, next)[..] else {
                    panic!("one reset place");
                };
                assert_eq!(timed.places()[zero].object(), step.receiver());
            }
        },
    );
}

/// SR-1709001 FND-002 (TC-685, part of FR-230-AC-13): over `work(c: Clock,
/// a: Boolean, b: Boolean)` with the precondition `b`, a timed transition
/// writes its data arguments first, `b` at its index among the data
/// parameters, and the place argument after them, so a reader of `b`
/// decodes `b`'s argument and the footprint of the timed transition is
/// that of its data transition.
#[trace("TC-685")]
#[test]
fn a_data_argument_after_a_clock_parameter_keeps_its_index() {
    let boolean = "ix://filament/native/Boolean";
    let document = clock_operation_document(
        &[("c", CLOCK), ("a", boolean), ("b", boolean)],
        &["x"],
        &[],
        None,
    );
    let world = world_over(
        document,
        "",
        &only(
            &["work"],
            "pre B using v on M::Call::work { b }\npost Work using v on M::Call::work { c = 0 ms }\n",
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let steps = timed
        .steps(&initial, &mut crate::ctx())
        .expect("the state expands");
    // `a` takes both values, `b` only `true`, and `c` the one place.
    assert_eq!(steps.len(), 2);
    for (step, _) in &steps {
        let transition = step.transition();
        let [_, b, place] = transition.arguments() else {
            panic!("three arguments: {:?}", transition.arguments());
        };
        assert_eq!(b, r#"{"type":"boolean","value":true}"#);
        assert!(place.contains("clock_place"), "{place}");
        assert!(
            held.footprint(transition, &crate::ctx()).is_ok(),
            "{transition:?}"
        );
    }
}

const BOOLEAN: &str = "ix://filament/native/Boolean";
const TRUE_ARGUMENT: &str = r#"{"type":"boolean","value":true}"#;
const FALSE_ARGUMENT: &str = r#"{"type":"boolean","value":false}"#;

/// Collect the enabled instances at the guard boundary. Each must reset
/// the single clock, and none may fire before the delay.
fn timed_work_arguments(params: &[(&str, &str)], guard: &str, clock: &str) -> Vec<Vec<String>> {
    let world = world_over(
        clock_operation_document(params, &["x"], &[], None),
        "",
        &only(
            &["work"],
            &format!(
                "pre Ready using v on M::Call::work {{ {guard} }}\n\
                 post Work using v on M::Call::work {{ {clock} = 0 ms }}\n"
            ),
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("initial state")
        .remove(0);
    assert!(timed
        .steps(&initial, &mut crate::ctx())
        .expect("decided")
        .is_empty());
    let later = timed
        .delay(&initial, &exact(1, 1), &mut crate::ctx())
        .expect("decided")
        .expect("delay");
    assert_eq!(later.clocks().values(), [exact(1, 1)]);
    let mut arguments = Vec::new();
    for (step, next) in timed.steps(&later, &mut crate::ctx()).expect("decided") {
        assert!(step.operation().contains("Call/work\""));
        assert_eq!(next.clocks().values(), [exact(0, 1)]);
        arguments.push(step.transition().arguments().to_vec());
    }
    arguments.sort();
    arguments
}

#[trace("FR-231-AC-5")]
#[test]
fn a_timed_guard_selects_the_enabled_boolean_argument() {
    let arguments = timed_work_arguments(&[("flag", BOOLEAN)], "flag and self.x >= 1 ms", "self.x");
    assert_eq!(arguments, vec![vec![TRUE_ARGUMENT]]);
}

#[trace("FR-231-AC-5")]
#[test]
fn a_timed_guard_preserves_both_instances_of_an_unused_parameter() {
    let arguments = timed_work_arguments(&[("flag", BOOLEAN)], "self.x >= 1 ms", "self.x");
    assert_eq!(arguments, vec![vec![FALSE_ARGUMENT], vec![TRUE_ARGUMENT]]);
}

#[trace("FR-231-AC-5", "FR-230-AC-13")]
#[test]
fn a_timed_guard_reads_the_second_data_argument_after_a_clock_parameter() {
    let arguments = timed_work_arguments(
        &[("c", CLOCK), ("a", BOOLEAN), ("b", BOOLEAN)],
        "b and c >= 1 ms",
        "c",
    );
    assert_eq!(arguments.len(), 2);
    for (args, expected) in arguments.iter().zip([FALSE_ARGUMENT, TRUE_ARGUMENT]) {
        let [a, b, place] = args.as_slice() else {
            panic!("expected two data arguments and one clock place: {args:?}");
        };
        assert_eq!(a, expected);
        assert_eq!(b, TRUE_ARGUMENT);
        assert!(
            place.contains("clock_place") && place.contains("Call/x"),
            "{place}"
        );
    }
}

/// Both branches admit their data tuple before the clock test. Swapping the
/// native arguments in candidate replay exchanges the two deadlines.
#[trace("FR-231-AC-5")]
#[test]
fn a_timed_guard_replays_native_candidates_in_declaration_order() {
    use filament_exact::Value;
    use fsl_eval::simulation::TransitionSystem;

    let document = clock_operation_document(
        &[("c", CLOCK), ("a", BOOLEAN), ("b", BOOLEAN)],
        &["x"],
        &[],
        None,
    );
    let world = world_over(
        document,
        "",
        &only(
            &["work"],
            "pre Ready using v on M::Call::work { (b and c >= 1 ms) or (not b and c >= 2 ms) }\n\
             post Work using v on M::Call::work { c = 0 ms }\n",
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("initial state")
        .remove(0);
    let native = held
        .successors(initial.discrete(), &mut crate::ctx())
        .expect("discrete expansion");
    for (a, b, encoded) in [
        (false, true, [FALSE_ARGUMENT, TRUE_ARGUMENT]),
        (true, false, [TRUE_ARGUMENT, FALSE_ARGUMENT]),
    ] {
        let (invocation, post) = native
            .successors
            .iter()
            .find(|(step, _)| {
                step.operation().contains("Call/work\"") && step.arguments() == encoded
            })
            .expect("both tuples pass the discrete precondition");
        let receiver =
            ModelSystem::transition_receiver(invocation, crate::shared_bounds(), &crate::builder())
                .expect("admitted")
                .expect("Call receiver");
        let arguments = [Value::Boolean(a), Value::Boolean(b)];
        for ms in [1, 2] {
            let state = timed
                .delay(&initial, &exact(ms, 1), &mut crate::ctx())
                .expect("decided")
                .expect("delay");
            let replay = timed
                .steps_for_candidate(
                    &state,
                    invocation,
                    &receiver,
                    &arguments,
                    post,
                    &mut crate::ctx(),
                )
                .expect("candidate replay");
            let expanded = timed
                .steps(&state, &mut crate::ctx())
                .expect("full expansion");
            let matching: Vec<_> = expanded
                .iter()
                .filter(|(step, _)| {
                    step.transition()
                        .arguments()
                        .starts_with(invocation.arguments())
                })
                .collect();
            let enabled = usize::from(b || ms == 2);
            assert_eq!(matching.len(), enabled, "full ({a}, {b}) at {ms} ms");
            assert_eq!(replay.len(), enabled, "replay ({a}, {b}) at {ms} ms");
            if let Some((candidate, next)) = replay.first() {
                let (full, expected) = matching[0];
                assert_eq!(candidate.transition(), full.transition());
                let [_, _, place] = candidate.transition().arguments() else {
                    panic!("two Boolean arguments and one clock place");
                };
                assert!(place.contains("clock_place") && place.contains("Call/x"));
                assert_eq!(candidate.resets(), full.resets());
                assert_eq!(candidate.resets(), &[(0, exact(0, 1))]);
                assert_eq!(next.clocks(), expected.clocks());
                assert_eq!(next.clocks().values(), [exact(0, 1)]);
            }
        }
    }
}

#[trace("FR-231-AC-5", "FR-230-AC-21")]
#[test]
fn a_timed_guard_binds_the_family_element_after_the_ordinary_argument() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    for upper in [Some(2), None] {
        let document = with_work_operation(
            ungranted(timer_sequence_document(upper), &["ts"]),
            &[("flag", BOOLEAN)],
            &[],
            &[],
            None,
        );
        let world = world_holding(
            document,
            "",
            &only(
                &["work"],
                "pre Near using v on M::Call::work { exists(e in self.ts: flag and e.n = 2 and e.x >= 1 ms) }\n",
            ),
            json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}}),
        );
        let held = system(&world);
        let timed = TimedSystem::with_max_clocks(
            &held,
            "M",
            std::num::NonZeroU64::new(16).expect("positive"),
            &crate::ctx(),
        )
        .expect("a timed subject");
        let initial = timed
            .initial(&crate::ctx())
            .expect("initial state")
            .remove(0);
        assert!(timed
            .steps(&initial, &mut crate::ctx())
            .expect("decided")
            .is_empty());
        let later = timed
            .delay(&initial, &exact(1, 1), &mut crate::ctx())
            .expect("decided")
            .expect("delay");
        let steps = timed.steps(&later, &mut crate::ctx()).expect("decided");
        let [(step, next)] = steps.as_slice() else {
            panic!("only flag=true enables work for upper={upper:?}");
        };
        assert_eq!(step.transition().arguments(), [TRUE_ARGUMENT]);
        let [part] = step.parts() else {
            panic!("one matching element")
        };
        let [constraint] = part.as_slice() else {
            panic!("one clock guard")
        };
        assert_eq!(timed.places()[constraint.place()].slots(), &[1]);
        assert_eq!(next.clocks(), later.clocks());
    }
}

/// GA SR-1709002 FND-001 (TC-685, part of FR-230-AC-13): two `Clock`
/// parameters bind independently: over two calls, `work(c: Clock, d:
/// Clock)` resetting `c` under a frame naming `x` binds `c` to either
/// object's `x` and `d`, which no clause resets, to every live place, so
/// each receiver has `2 × 2` instances, each with two place arguments, and
/// each resets `c`'s place alone.
#[trace("TC-685")]
#[test]
fn two_clock_parameters_bind_every_pair_of_places() {
    two_calls_at_two(
        clock_operation_document(&[("c", CLOCK), ("d", CLOCK)], &["x"], &[], None),
        "post Work using v on M::Call::work { c = 0 ms }\n",
        |timed, steps| {
            assert_eq!(steps.len(), 8);
            let mut pairs = std::collections::BTreeSet::new();
            for (step, next) in steps {
                let [c, d] = step.transition().arguments() else {
                    panic!("two place arguments");
                };
                pairs.insert((step.receiver().clone(), c.clone(), d.clone()));
                let [zero] = zero_places(timed, next)[..] else {
                    panic!("one reset place");
                };
                let named = format!(
                    "\"identity\":\"{}\"",
                    timed.places()[zero].object().object().as_str()
                );
                assert!(c.contains(&named), "{c} names the reset place");
            }
            assert_eq!(pairs.len(), 8);
        },
    );
}

/// GA SR-1709002 FND-001 (TC-685, part of FR-230-AC-16): a domain-package
/// operation `work(): Clock` steps like any other: its `Clock` result is
/// no data result, so no transition carries a result value and the timed
/// subject expands it.
#[trace("TC-685")]
#[test]
fn an_operation_with_a_clock_result_steps() {
    let world = world_over(
        clock_operation_document(&[], &["x"], &[], Some(CLOCK)),
        "",
        &only(
            &["work"],
            "post Work using v on M::Call::work { self.x = 0 ms }\n",
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let steps = timed
        .steps(&initial, &mut crate::ctx())
        .expect("the state expands");
    assert_eq!(steps.len(), 1);
    assert!(steps[0].0.transition().arguments().is_empty());
}

/// SR-1709001 FND-004 (TC-685, part of FR-230-AC-13; FR-152): under the
/// permutation swapping `c1` and `c2`, a `work(c: Clock)` transition's
/// `clock_place` argument names the image of its object: the image of each
/// transition is the transition of the swapped receiver at the swapped
/// place, never one naming the old object.
#[trace("TC-685")]
#[test]
fn a_permutation_renames_a_clock_place_argument() {
    two_calls_at_two(
        clock_parameter_document(&["x"]),
        "post Work using v on M::Call::work { c = 0 ms }\n",
        |timed, steps| {
            let calls = DeclarationKey {
                package: PACKAGE.to_owned(),
                node: ident("calls"),
            };
            let swap = fsl_eval::simulation::Permutation::of(
                &calls,
                [
                    ("c1".to_owned(), "c2".to_owned()),
                    ("c2".to_owned(), "c1".to_owned()),
                ],
            );
            let transitions: Vec<&ModelTransition> =
                steps.iter().map(|(step, _)| step.transition()).collect();
            assert_eq!(transitions.len(), 4);
            for transition in &transitions {
                let image = timed
                    .system()
                    .permute_transition(
                        transition,
                        &swap,
                        crate::shared_bounds(),
                        &crate::builder(),
                    )
                    .expect("the transition renames");
                assert!(transitions.contains(&&image), "{image:?}");
                let named = |transition: &ModelTransition, key: &str| {
                    let [place] = transition.arguments() else {
                        panic!("one place argument");
                    };
                    place.contains(&format!("\"identity\":\"{}\"", key))
                };
                for (from, to) in [("c1", "c2"), ("c2", "c1")] {
                    if named(transition, from) {
                        assert!(named(&image, to), "{image:?} names the image of {from}");
                    }
                }
            }
        },
    );
}

/// A Call's `ts` sequence holds Timers with their own clock sequence.
fn nested_clock_sequence_document() -> Vec<u8> {
    let mut document: Json =
        serde_json::from_slice(&timer_sequence_document(Some(3))).expect("JSON");
    let timer_type = document["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| node["identity"] == ident("Timer"))
        .expect("Timer type");
    let mut ys = timer_type["fields"][0].clone();
    ys["identity"] = json!(ident("Timer/ys"));
    ys["origin"] = origin(&ident("Timer/ys"));
    ys["name"] = json!("ys");
    ys["multiplicity"] = shape(Some(2), true, false);
    timer_type["fields"].as_array_mut().unwrap().push(ys);
    ungranted(serde_json::to_vec(&document).unwrap(), &["ts"])
}

/// A guarded operation reads the size of a clock collection in the record
/// selected by the first presence proof.
#[test]
#[trace("FR-230-AC-67", "FSpec-FR-772-AC-4")]
fn a_precondition_reads_the_size_of_nested_clock_slots() {
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let clock = json!({"tuple": {"type": "ix://filament/native/Clock", "components": []}});
    let mut selected = timer.clone();
    selected["record"]["fields"]["ys"] = json!({"sequence": [clock.clone(), clock]});
    let world = world_holding(
        nested_clock_sequence_document(),
        "",
        &only(
            &["work"],
            "pre Size using v on M::Call::work { size(self.ts) >= 1 and size(self.ts[0].ys) >= 2 }",
        ),
        json!({"t": timer, "ts": {"sequence": [selected]}}),
    );
    let system = system(&world);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("the timed subject admits");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the initial states admit");
    assert!(!initial.is_empty());
    for state in &initial {
        let steps = timed
            .guarded_steps(state.discrete(), &mut crate::ctx())
            .expect("the nested clock size precondition evaluates");
        assert_eq!(steps.len(), 1, "the two supplied clock slots enable work");
    }
}

#[test]
#[trace("FSpec-FR-181-AC-25", "FSpec-FR-772-AC-4")]
fn supplied_nested_clock_lengths_without_size_stop_at_snapshot_admission() {
    use fsl_semantics::model::observation::{AdmissionFailure, PathStep};

    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let mut world = world_holding(
        nested_clock_sequence_document(),
        "",
        &only(&["work"], ""),
        json!({"t": timer, "ts": {"sequence": [timer]}}),
    );
    {
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx())
            .expect("the model with omitted clock shapes admits");
        assert!(!timed
            .initial(&crate::ctx())
            .expect("the control begins exploration")
            .is_empty());
    }

    let supplied: Json =
        serde_json::from_slice(&world.snapshots[&world.initial]).expect("snapshot JSON");
    let clock = json!({"tuple": {"type": "ix://filament/native/Clock", "components": []}});
    let mut admitted = Vec::new();
    for clocks in [vec![], vec![clock]] {
        let count = clocks.len();
        let mut snapshot = supplied.clone();
        snapshot["populations"][0]["objects"][0]["fields"]["ts"]["sequence"][0]["record"]
            ["fields"]["ys"] = json!({"sequence": clocks});
        world.snapshots.insert(
            world.initial.clone(),
            serde_json::to_vec(&snapshot).unwrap(),
        );
        match ModelSystem::new(model_request(&world, &["c"], 1_000_000), &mut crate::ctx()) {
            Err(AdmissionFailure::Refused(record)) => {
                assert_eq!(
                    record.catalog,
                    CatalogCode::new("invalid_runtime_input", "unknown-member")
                );
                assert_eq!(record.path.last(), Some(&PathStep::Field("ys".to_owned())));
            }
            Err(other) => panic!("unexpected input failure for size {count}: {other:?}"),
            Ok(model) => {
                let timed = TimedSystem::new(&model, "M", &crate::ctx())
                    .expect("the admitted state is explorable");
                let initial = timed
                    .initial(&crate::ctx())
                    .expect("the supplied state starts exploration");
                let [state] = initial.as_slice() else {
                    panic!("one supplied initial state for size {count}");
                };
                admitted.push(
                    timed
                        .state_key(state, &crate::ctx())
                        .expect("an admitted state key"),
                );
            }
        }
    }
    if let [empty, one] = admitted.as_slice() {
        assert_ne!(
            empty, one,
            "different actual clock lengths need different keys"
        );
    }
    assert!(
        admitted.is_empty(),
        "these clock shapes currently refuse at the input boundary"
    );
}

/// `Call` with `q: Sequence<Option<Clock>>[0, 2]` (a presence-optional
/// `Clock` field of multiplicity `[0, 2]`), `work` writing the fields
/// `granted`.
fn option_sequence_world(granted: &[&str], body: &str) -> World {
    let mut document: Json = serde_json::from_slice(&cells_document(
        vec![],
        vec![(
            "q",
            "ix://filament/native/Clock".to_owned(),
            Some(json!({"lower": 0, "upper": 2, "ordered": true, "unique": false})),
        )],
        granted,
        &[],
    ))
    .expect("JSON");
    for field in document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
    {
        if field["name"] == "q" {
            field["presence"] = json!("optional");
        }
    }
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        &only(&["work"], body),
        json!({"t": timer}),
    )
}

/// FR-953-AC-2: a presence-only quantifier reads its selector domain: over
/// an empty sequence `forall` is true and `exists` false; with slot 0 present
/// and slot 1 absent, `forall` is false and `exists` true.
#[trace("TC-2663", "FR-953-AC-2")]
#[test]
fn a_timed_presence_quantifier_evaluates_over_empty_and_absent_slots() {
    let enabled = |quantifier: &str, bits: &[bool]| {
        let body = format!(
            "pre HasElement using v on M::Call::work {{ \
             {quantifier}(e in self.q: present(e)) }}\n"
        );
        let world = option_sequence_world(&[], &body);
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        let initial = timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .into_iter()
            .find(|state| option_bits(state) == bits)
            .unwrap_or_else(|| panic!("an initial q with presence bits {bits:?}"));
        timed
            .steps(&initial, &mut crate::ctx())
            .expect("the state steps")
            .iter()
            .any(|(step, _)| step.operation().contains("Call/work\""))
    };

    for (quantifier, empty, one_absent) in [("forall", true, false), ("exists", false, true)] {
        assert_eq!(enabled(quantifier, &[]), empty, "{quantifier} over empty q");
        assert_eq!(
            enabled(quantifier, &[true, false]),
            one_absent,
            "{quantifier} over q with slot 1 absent"
        );
    }
}

/// The presence bits of `c`'s `q` at `state`, one for each element.
fn option_bits(state: &TimedState) -> Vec<bool> {
    let filament_exact::Value::Collection(bits) = field_of(state, "c", "q") else {
        panic!("q holds its bits");
    };
    bits.elements()
        .iter()
        .map(|bit| matches!(bit, filament_exact::Value::Boolean(true)))
        .collect()
}

/// FR-230-AC-41, AC-42 and AC-46 (TC-685), the timed subject's part, over
/// `q: Sequence<Option<Clock>>[0, 2]`: each element holds a presence bit,
/// so the initial states are every count from 0 to 2 with every bit of
/// each element, `1 + 2 + 4 = 7` of them in ascending count. An element is
/// live exactly while its bit is set, and every present initial clock is 0.
/// Each state has its own key, which writes each element's option shell,
/// `null` when absent and a `Clock` shell when present, so two states that
/// differ only in one bit have different keys.
#[trace("TC-685")]
#[test]
fn a_sequence_of_option_clocks_holds_one_bit_per_element() {
    let world = option_sequence_world(&[], "");
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs");
    let bits: Vec<Vec<bool>> = initial.iter().map(option_bits).collect();
    assert_eq!(
        bits,
        [
            vec![],
            vec![false],
            vec![true],
            vec![false, false],
            vec![false, true],
            vec![true, false],
            vec![true, true],
        ]
    );
    let slot_of = |place: &fsl_eval::simulation::model::ClockPlace| {
        timed
            .model()
            .clock(place.clock())
            .is_some_and(|clock| clock.name() == "q.[slot]")
    };
    for state in &initial {
        let live: Vec<bool> = timed
            .places()
            .iter()
            .filter(|place| slot_of(place))
            .map(|place| {
                timed
                    .live(place, state.discrete(), &crate::ctx())
                    .expect("admitted")
            })
            .collect();
        let mut expected = option_bits(state);
        expected.resize(live.len(), false);
        assert_eq!(live, expected, "{:?}", option_bits(state));
        for (at, place) in timed.places().iter().enumerate() {
            if slot_of(place)
                && timed
                    .live(place, state.discrete(), &crate::ctx())
                    .expect("admitted")
            {
                assert_eq!(state.clocks().get(at), Some(&exact(0, 1)));
            }
        }
    }
    let keys: std::collections::BTreeSet<Vec<u8>> = initial
        .iter()
        .map(|state| super::model_simulation::admitted_raw_key(&held, state.discrete()))
        .collect();
    assert_eq!(keys.len(), 7);
    let (mixed, _) = held
        .state_key(
            initial[5].discrete(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &crate::ctx(),
        )
        .expect("a key");
    let text = String::from_utf8(mixed).expect("UTF-8");
    assert_eq!(
        (
            text.matches(r#"{"type":"option","value":null}"#).count(),
            text.matches(
                r#"{"type":"option","value":{"components":[],"name":"Clock","type":"tuple"}}"#
            )
            .count()
        ),
        (1, 1),
        "{text}"
    );
}

/// FR-230 "Presence bit" and FSpec FR-415-AC-21 (TC-685, SR-1763001
/// FND-001, SR-1763002 FND-002), no implicit reset or drop of an element of
/// `q: Sequence<Option<Clock>>[0, 2]`: `work`, whose frame writes `q` and
/// which resets no clock, keeps the bit of every element the collection
/// still holds, and every element it adds is absent: `[] -> [true]` and
/// `[false] -> [false, true]` are no successors.
#[trace("TC-685")]
#[test]
fn an_option_element_keeps_its_bit_without_a_write() {
    let world = option_sequence_world(&["q"], "");
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs");
    for state in &initial {
        let before = option_bits(state);
        let after: Vec<Vec<bool>> = timed
            .steps(state, &mut crate::ctx())
            .expect("decided")
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/work"))
            .map(|(_, next)| option_bits(&next))
            .collect();
        assert!(!after.is_empty(), "{before:?}");
        for bits in &after {
            let kept = bits.len().min(before.len());
            assert_eq!(bits[..kept], before[..kept], "{before:?} -> {bits:?}");
            assert!(
                bits[kept..].iter().all(|bit| !bit),
                "{before:?} -> {bits:?}: an added element is absent"
            );
        }
        if before.len() < 2 {
            assert!(
                after.iter().any(|bits| bits.len() == before.len() + 1),
                "{before:?}: q grows"
            );
        }
    }
}

/// FR-230 "Presence bit" and FSpec FR-415 "Reset by selection" (TC-685,
/// SR-1763001 FND-002, SR-1763002 FND-001): `forall(e in self.q : e = 0
/// ms)` writes every element the post-state holds, so each is present at 0
/// ms after `work`, from every initial state, `[false]` and `[false,
/// false]` included.
#[trace("TC-685")]
#[test]
fn a_reset_over_option_elements_makes_each_present() {
    let world = option_sequence_world(
        &["q"],
        "post Reset using v on M::Call::work { forall(e in self.q : e = 0 ms) }\n",
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    for state in &timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
    {
        let before = option_bits(state);
        let steps: Vec<_> = timed
            .steps(state, &mut crate::ctx())
            .expect("decided")
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/work"))
            .collect();
        assert!(!steps.is_empty(), "{before:?}");
        for (_, next) in &steps {
            let bits = option_bits(next);
            assert!(bits.iter().all(|bit| *bit), "{before:?} -> {bits:?}");
            for (place, value) in timed.places().iter().zip(next.clocks().values()) {
                if !place.slots().is_empty()
                    && timed
                        .live(place, next.discrete(), &crate::ctx())
                        .expect("admitted")
                {
                    assert!(value.numerator().is_zero(), "{before:?} -> {bits:?}");
                }
            }
        }
    }
}

/// FR-230 "Presence bit" (TC-685, SR-1763002 FND-003): a present element
/// that a shrink drops and a later step regrows is absent unless written:
/// from `[true]`, `work` reaches `[]`, and from there every `[_]` successor
/// is `[false]`.
#[trace("TC-685")]
#[test]
fn a_dropped_element_regrows_absent() {
    let world = option_sequence_world(&["q"], "");
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let work = |state: &TimedState| -> Vec<TimedState> {
        timed
            .steps(state, &mut crate::ctx())
            .expect("decided")
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/work"))
            .map(|(_, next)| next)
            .collect()
    };
    let present = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .find(|state| option_bits(state) == [true])
        .expect("an initial [true]");
    let empty = work(&present)
        .into_iter()
        .find(|next| option_bits(next).is_empty())
        .expect("[true] -> []");
    let regrown: Vec<Vec<bool>> = work(&empty)
        .iter()
        .map(option_bits)
        .filter(|bits| bits.len() == 1)
        .collect();
    assert_eq!(regrown, [[false]]);
}

/// FSpec FR-322 `SD-02` (FR-230-AC-54, TC-685): over `q:
/// Sequence<Option<Clock>>[0, 2]`, `forall(e in self.q: present(e) implies
/// e = 0 ms)` resets each element present in the post-state and writes no
/// absent one. From `[false, true]` after 3 ms, `work` keeps `[false,
/// true]` with the absent element absent and the present one reset to 0;
/// from `[false, false]` it keeps both absent. Every present element of
/// every successor is at 0 ms.
#[trace("TC-685", "FR-230-AC-54")]
#[test]
fn a_presence_selection_reset_leaves_an_absent_element_absent() {
    let world = option_sequence_world(
        &["q"],
        "post R using v on M::Call::work { forall(e in self.q: present(e) implies e = 0 ms) }\n",
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs");
    let from = |bits: &[bool]| {
        let state = initial
            .iter()
            .find(|state| option_bits(state) == bits)
            .unwrap_or_else(|| panic!("an initial state {bits:?}"));
        timed
            .delay(state, &exact(3, 1), &mut crate::ctx())
            .expect("decided")
            .expect("no invariant bounds the delay")
    };
    let successors = |state: &TimedState| {
        timed
            .steps(state, &mut crate::ctx())
            .expect("the state steps")
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/work"))
            .map(|(_, post)| post)
            .collect::<Vec<_>>()
    };
    let q_clocks = |state: &TimedState| -> Vec<(usize, Rational)> {
        timed
            .places()
            .iter()
            .zip(state.clocks().values())
            .filter(|(place, _)| {
                timed
                    .live(place, state.discrete(), &crate::ctx())
                    .expect("admitted")
                    && timed
                        .model()
                        .clock(place.clock())
                        .is_some_and(|clock| clock.name().starts_with("q"))
            })
            .map(|(place, value)| (place.slots()[0], crate::num::copy(value)))
            .collect()
    };
    for start in [&[false, true][..], &[false, false][..]] {
        let posts = successors(&from(start));
        assert!(!posts.is_empty(), "{start:?} steps");
        assert!(
            posts.iter().any(|post| option_bits(post) == start),
            "an absent element can stay absent from {start:?}"
        );
        for post in &posts {
            for (slot, value) in q_clocks(post) {
                assert_eq!(value, exact(0, 1), "{start:?} -> slot {slot} is reset");
            }
        }
    }
    let kept = successors(&from(&[false, true]))
        .into_iter()
        .find(|post| option_bits(post) == [false, true])
        .expect("[false, true] is kept");
    assert_eq!(q_clocks(&kept), [(1, exact(0, 1))]);
}

/// FSpec FR-415-AC-20 and STD-526 PR-03 (TC-685 step 34), the timed
/// subject's part: over `q: Sequence<Option<Clock>>[0, 2]`, `forall(e in
/// self.q : present(e))` holds exactly where every element `q` holds is
/// present, an empty `q` included, and `exists(e in self.q : present(e))`
/// where some is. A time invariant `when` the first bounds `x` there, and
/// `urgent Due when` the second is urgent there, in each of the seven
/// initial states.
#[trace("TC-685")]
#[test]
fn quantified_presence_reads_the_element_bits() {
    let world = option_sequence_world(
        &[],
        "time invariant All when { forall(e in self.q : present(e)) } { self.x <= 5 ms }\n\
         urgent Due when { exists(e in self.q : present(e)) };\n",
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs");
    assert_eq!(initial.len(), 7);
    for state in &initial {
        let bits = option_bits(state);
        let bounded = timed
            .invariants(state.discrete(), &mut crate::ctx())
            .expect("decided")
            .iter()
            .any(|bound| bound.bound() == &exact(5, 1));
        assert_eq!(bounded, bits.iter().all(|bit| *bit), "{bits:?}");
        assert_eq!(
            timed
                .is_urgent(state.discrete(), &mut crate::ctx())
                .expect("decided"),
            bits.iter().any(|bit| *bit),
            "{bits:?}"
        );
    }
}

/// FR-230-AC-46, AC-47 and AC-48 (TC-685), the bare-clock collections: a
/// pure-clock collection's initial element count ranges over `[min, max]`,
/// one initial state each. `s: Sequence<Clock>[1, 3]` gives 3, `b:
/// Bag<Clock>[0, 2]` 3; a set holds at most one bare clock, so `t:
/// Set<Clock>[0, 5]` and `o: OrderedSet<Clock>[0, 5]` give 2, and
/// `Set<Clock>[2, 5]` none. With no declared maximum and no frame granting
/// it, `u: Sequence<Clock>`'s initial states run in ascending count from 0
/// while the live clocks (`t.x`, `t.y`, `x` and one per element) stay
/// within `max_clocks` 5, then one past it: counts 0, 1, 2 and 3, the last
/// stopping `MaxClocks` when expanded; the bound check admits the model.
/// Each count is its own state key: the record writes one `Clock` shell
/// per element.
/// Not covered: AC-46's `Sequence<Stopwatch>` and `Sequence<Option<Clock>>`
/// (580q) and AC-47's `Map`, which a domain package cannot declare.
#[trace("TC-685", "FR-120-AC-4")]
#[test]
fn a_bare_clock_collection_ranges_its_initial_count() {
    let clock = "ix://filament/native/Clock".to_owned();
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let world_of = |min: u64, max: Option<u64>, ordered: bool, unique: bool, granted: &[&str]| {
        let mut multiplicity = json!({"lower": min, "ordered": ordered, "unique": unique});
        if let Some(max) = max {
            multiplicity["upper"] = json!(max);
        }
        world_holding(
            cells_document(
                vec![],
                vec![("u", clock.clone(), Some(multiplicity))],
                granted,
                &[],
            ),
            "",
            &only(&["work"], ""),
            json!({"t": timer.clone()}),
        )
    };
    let counts = |world: &World, max_clocks: u64| {
        let held = system(world);
        check_model_bounds(&held, BOUND_POSITIONS, &crate::ctx()).expect("the model is bounded");
        let timed = TimedSystem::with_max_clocks(
            &held,
            "M",
            std::num::NonZeroU64::new(max_clocks).expect("positive"),
            &crate::ctx(),
        )
        .expect("a timed subject");
        timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .iter()
            .map(|state| deep_text(field_of(state, "c", "u")))
            .collect::<Vec<_>>()
    };
    let integer = |count: u64| deep_text(&filament_exact::Value::Integer(Integer::from(count)));
    for (min, max, ordered, unique, expected) in [
        (1, Some(3), true, false, vec![1, 2, 3]),
        (0, Some(2), false, false, vec![0, 1, 2]),
        (0, Some(5), false, true, vec![0, 1]),
        (0, Some(5), true, true, vec![0, 1]),
        (2, Some(5), false, true, vec![]),
    ] {
        let world = world_of(min, max, ordered, unique, &["u"]);
        assert_eq!(
            counts(&world, 1024),
            expected.into_iter().map(integer).collect::<Vec<_>>(),
            "[{min}, {max:?}] ordered {ordered} unique {unique}"
        );
    }

    let world = world_of(0, None, true, false, &[]);
    assert_eq!(counts(&world, 5), (0..=3).map(integer).collect::<Vec<_>>());
    let held = system(&world);
    let timed = TimedSystem::with_max_clocks(
        &held,
        "M",
        std::num::NonZeroU64::new(5).expect("5"),
        &crate::ctx(),
    )
    .expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs");
    assert!(timed.steps(&initial[2], &mut crate::ctx()).is_ok());
    assert!(matches!(
        timed.steps(&initial[3], &mut crate::ctx()),
        Err(TimedStop::MaxClocks { max_clocks: 5 })
    ));
    // Each count is a distinct state key: the record writes one `Clock`
    // shell per element.
    let keys: std::collections::BTreeSet<Vec<u8>> = initial
        .iter()
        .map(|state| {
            held.state_key(
                state.discrete(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::ctx(),
            )
            .expect("a key")
            .0
        })
        .collect();
    assert_eq!(keys.len(), 4);
    let (two, _) = held
        .state_key(
            initial[2].discrete(),
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &crate::ctx(),
        )
        .expect("a key");
    let text = String::from_utf8(two).expect("UTF-8");
    let shell = r#"{"components":[],"name":"Clock","type":"tuple"}"#;
    assert_eq!(text.matches(shell).count(), 2, "{text}");
    assert_model_key_fields_are_unique(&text);
}

/// FSpec FR-430 "Reductions over a dense-time subject" over clock
/// collections: swapping `c1` and `c2`, each holding `ts: Sequence<Timer>`
/// of at most 2 elements, maps every clock place of one object to the
/// place of the same clock at the same slots on the other, a permutation
/// of the places.
#[trace("TC-1170", "FR-430-AC-3")]
#[test]
fn a_permutation_maps_each_slot_clock_to_the_same_slot() {
    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let fields = initial_fields(json!({"t": timer("0"), "ts": {"sequence": [timer("0")]}}));
    let world = world_of(
        timer_sequence_document(Some(2)),
        "",
        &only(
            &["send"],
            "post Send using v on M::Call::send { self.phase = 1 }\n",
        ),
        json!([
            {"key": "c1", "type": ident("Call"), "fields": fields},
            {"key": "c2", "type": ident("Call"), "fields": fields},
        ]),
    );
    let held = system_over(&world, &["c1", "c2"]);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let calls = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident("calls"),
    };
    let swap = fsl_eval::simulation::Permutation::of(
        &calls,
        [
            ("c1".to_owned(), "c2".to_owned()),
            ("c2".to_owned(), "c1".to_owned()),
        ],
    );
    let images = timed.place_images(&swap).expect("every place has an image");
    let places = timed.places();
    assert_eq!(places.len(), 14);
    let mut seen = images.clone();
    seen.sort_unstable();
    assert_eq!(seen, (0..places.len()).collect::<Vec<_>>());
    for (from, &to) in images.iter().enumerate() {
        let (from, to) = (&places[from], &places[to]);
        assert_eq!(from.clock(), to.clock());
        assert_eq!(from.slots(), to.slots());
        assert_ne!(from.object(), to.object());
    }
}

/// [`rpc_document`] with the optional clock field `v` (`Option<Clock>`),
/// which `work` writes.
fn option_clock_document() -> Vec<u8> {
    let mut document: Json = serde_json::from_slice(&rpc_document(true)).expect("JSON");
    let mut v = wire_field("v", CLOCK);
    v["presence"] = json!("optional");
    let call = &mut document["types"][1];
    call["fields"].as_array_mut().expect("Call fields").push(v);
    for operation in call["operations"].as_array_mut().expect("operations") {
        if operation["name"] == "work" {
            operation["frame"]["modifies"] = json!([ident("Call/v")]);
        }
    }
    serde_json::to_vec(&document).expect("JSON")
}

/// FR-230-AC-12, AC-41 and AC-42 (TC-685), the timed subject's part: over
/// `v: Option<Clock>` the place `v` holds a presence bit whose initial
/// value takes both values, two initial states with different state keys,
/// each writing `v`'s option shell (`null` absent, a `Clock` shell
/// present). An absent `v` is no live clock and no invariant bounds it.
/// `work`, guarded `present(self.v) and value(self.v) >= 1 ms`, is enabled
/// only from the present state once `v` reads 1 ms, and its `self.v = 0
/// ms` resets `v` to 0, still present.
#[trace("TC-685", "FR-120-AC-4")]
#[test]
fn an_option_clock_has_a_presence_bit() {
    let world = world_over(
        option_clock_document(),
        "",
        &only(
            &["work"],
            "pre Armed using v on M::Call::work { present(self.v) and value(self.v) >= 1 ms }\n\
             post Arm using v on M::Call::work { self.v = 0 ms }\n\
             time invariant Bound when { present(self.v) } { value(self.v) <= 3 ms }\n",
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs");
    let [absent, present] = &initial[..] else {
        panic!("two initial states: {initial:?}");
    };
    let key = |state: &TimedState| {
        String::from_utf8(super::model_simulation::admitted_raw_key(
            &held,
            state.discrete(),
        ))
        .expect("UTF-8")
    };
    let shell = r#"{"type":"option","value":{"components":[],"name":"Clock","type":"tuple"}}"#;
    assert!(key(absent).contains(r#"{"name":"v","value":{"type":"option","value":null}}"#));
    assert!(key(present).contains(&format!(r#"{{"name":"v","value":{shell}}}"#)));
    assert_model_key_fields_are_unique(&key(absent));
    assert_model_key_fields_are_unique(&key(present));
    assert_eq!(
        timed
            .live_clocks(absent.discrete(), &crate::ctx())
            .expect("admitted"),
        1
    );
    assert_eq!(
        timed
            .live_clocks(present.discrete(), &crate::ctx())
            .expect("admitted"),
        2
    );
    assert!(timed
        .invariants(absent.discrete(), &mut crate::ctx())
        .expect("decided")
        .is_empty());
    assert_eq!(
        timed
            .invariants(present.discrete(), &mut crate::ctx())
            .expect("decided")
            .len(),
        1
    );

    let one = exact(1, 1);
    let at_one = |state: &TimedState| {
        TimedState::new(
            state.discrete().clone(),
            state
                .clocks()
                .delayed(&one, crate::shared_bounds(), &crate::builder())
                .expect("admitted"),
        )
    };
    // From the absent state `work` is not enabled at any delay.
    assert!(timed
        .steps(&at_one(absent), &mut crate::ctx())
        .expect("decided")
        .is_empty());
    assert!(timed
        .steps(present, &mut crate::ctx())
        .expect("decided")
        .is_empty());
    let steps = timed
        .steps(&at_one(present), &mut crate::ctx())
        .expect("decided");
    let [(step, next)] = &steps[..] else {
        panic!("one step: {steps:?}");
    };
    assert!(step.operation().contains("Call/work"));
    let v = timed
        .places()
        .iter()
        .position(|place| {
            timed
                .model()
                .clock(place.clock())
                .is_some_and(|clock| clock.name() == "v")
        })
        .expect("v's place");
    assert!(timed
        .live(&timed.places()[v], next.discrete(), &crate::ctx())
        .expect("admitted"));
    assert_eq!(next.clocks().get(v), Some(&exact(0, 1)));
}

/// FR-230-AC-25 and AC-39 (TC-685), the timed subject's part, over `v:
/// Option<Clock>`. A `max` `"3"` constraint on `Call` applying to every
/// clock bounds `x` in both initial states and `v` only where present. The
/// time invariant `when { not present(self.v) or self.late } { self.x <= 5
/// ms }` applies where `v` is absent, and `urgent Due when {
/// present(self.v) }` makes only the present state urgent.
#[trace("TC-685")]
#[test]
fn present_reads_the_bit_in_invariants_bounds_and_urgency() {
    let mut document: Json = serde_json::from_slice(&option_clock_document()).expect("JSON");
    let identity = ident("Call");
    document["types"][1]["constraints"] = json!([{
        "identity": format!("{identity}/constraints/max"), "keyword": "max",
        "operands": {"value": "3"}, "appliesTo": CLOCK,
        "diagnosticCode": "bound.max", "origin": origin(&identity),
    }]);
    let world = world_over(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        &only(
            &["work"],
            "time invariant Idle when { not present(self.v) or self.late } { self.x <= 5 ms }\n\
             urgent Due when { present(self.v) };\n",
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs");
    let [absent, present] = &initial[..] else {
        panic!("two initial states: {initial:?}");
    };
    let name = |place: usize| {
        timed
            .model()
            .clock(timed.places()[place].clock())
            .expect("a clock")
            .name()
            .to_owned()
    };
    let bounded = |state: &TimedState| {
        let mut bounds: Vec<(String, Rational)> = timed
            .invariants(state.discrete(), &mut crate::ctx())
            .expect("decided")
            .iter()
            .map(|bound| (name(bound.place()), crate::num::copy(bound.bound())))
            .collect();
        bounds.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| crate::num::order(&a.1, &b.1)));
        bounds
    };
    assert_eq!(
        bounded(absent),
        [("x".to_owned(), exact(3, 1)), ("x".to_owned(), exact(5, 1))]
    );
    assert_eq!(
        bounded(present),
        [("v".to_owned(), exact(3, 1)), ("x".to_owned(), exact(3, 1))]
    );
    assert!(!timed
        .is_urgent(absent.discrete(), &mut crate::ctx())
        .expect("decided"));
    assert!(timed
        .is_urgent(present.discrete(), &mut crate::ctx())
        .expect("decided"));
}

/// FSpec FR-322-AC-155 and FSL FR-230 "Presence is derived" (TC-685 step
/// 34), the timed subject's part: with `c1` and `c2` each the other's
/// `peer`, `present(self.peer.v)` reads the presence bit of the referenced
/// object's `v` as data. `time invariant P when { present(self.peer.v) } {
/// self.x <= 5 ms }` bounds an object's `x` exactly where its peer's `v` is
/// present, in each of the four initial states; `urgent Due when {
/// present(self.peer.v) }` makes a state urgent exactly where some peer's
/// `v` is present (SR-1754002 FND-003), and the guard `pre G {
/// present(self.peer.v) }` enables an object's `work` exactly where its
/// peer's `v` is present (SR-1754001 FND-002).
#[trace("TC-685")]
#[test]
fn another_objects_presence_reads_its_bit() {
    let mut document: Json = serde_json::from_slice(&option_clock_document()).expect("JSON");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(wire_field("peer", &ident("Call")));
    let document = serde_json::to_vec(&document).expect("JSON");
    let peer = |key: &str| json!({"reference": {"population": ident("calls"), "key": key}});
    let object = |key: &str, other: &str| {
        json!({"key": key, "type": ident("Call"),
            "fields": initial_fields(json!({"peer": peer(other)}))})
    };
    let world = world_of(
        document,
        "",
        &only(
            &["work"],
            "time invariant P when { present(self.peer.v) } { self.x <= 5 ms }\n\
             urgent Due when { present(self.peer.v) };\n\
             pre G using v on M::Call::work { present(self.peer.v) }\n",
        ),
        json!([object("c1", "c2"), object("c2", "c1")]),
    );
    let system = system_over(&world, &["c1", "c2"]);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let key = |place: usize| timed.places()[place].object().object().as_str().to_owned();
    let name = |place: usize| {
        timed
            .model()
            .clock(timed.places()[place].clock())
            .expect("a clock")
            .name()
            .to_owned()
    };
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs");
    assert_eq!(initial.len(), 4, "{initial:?}");
    let mut seen = Vec::new();
    for state in &initial {
        let mut bounded: Vec<String> = timed
            .invariants(state.discrete(), &mut crate::ctx())
            .expect("decided")
            .iter()
            .map(|bound| key(bound.place()))
            .collect();
        bounded.sort();
        let mut expected: Vec<String> = (0..timed.places().len())
            .filter(|place| {
                name(*place) == "v"
                    && timed
                        .live(&timed.places()[*place], state.discrete(), &crate::ctx())
                        .expect("admitted")
            })
            .map(|place| if key(place) == "c1" { "c2" } else { "c1" }.to_owned())
            .collect();
        expected.sort();
        assert_eq!(bounded, expected);
        assert_eq!(
            timed
                .is_urgent(state.discrete(), &mut crate::ctx())
                .expect("decided"),
            !expected.is_empty()
        );
        let mut working: Vec<String> = timed
            .steps(state, &mut crate::ctx())
            .expect("decided")
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/work"))
            .map(|(step, _)| step.receiver().object().as_str().to_owned())
            .collect();
        working.sort();
        working.dedup();
        assert_eq!(working, expected);
        seen.push(bounded);
    }
    seen.sort();
    assert_eq!(
        seen,
        [
            vec![],
            vec!["c1".to_owned()],
            vec!["c1".to_owned(), "c2".to_owned()],
            vec!["c2".to_owned()]
        ]
    );
}

/// FR-230 "Presence bit" (TC-685), the timed subject's part of a
/// postcondition presence requirement: `work`, whose postcondition is
/// `present(self.v)` and which writes no clock, steps only from the state
/// with `v` present, keeping it; with `not present(self.v)` only from the
/// absent state.
#[trace("TC-685")]
#[test]
fn a_postcondition_presence_filters_the_successors() {
    for (post, from_present) in [("present(self.v)", true), ("not present(self.v)", false)] {
        let world = world_over(
            option_clock_document(),
            "",
            &only(
                &["work"],
                &format!("post Kept using v on M::Call::work {{ {post} }}\n"),
            ),
        );
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        let initial = timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs");
        let [absent, present] = &initial[..] else {
            panic!("two initial states: {initial:?}");
        };
        let v = timed
            .places()
            .iter()
            .position(|place| {
                timed
                    .model()
                    .clock(place.clock())
                    .is_some_and(|clock| clock.name() == "v")
            })
            .expect("v's place");
        let work = |state: &TimedState| {
            timed
                .steps(state, &mut crate::ctx())
                .expect("decided")
                .into_iter()
                .filter(|(step, _)| step.operation().contains("Call/work"))
                .map(|(_, next)| {
                    timed
                        .live(&timed.places()[v], next.discrete(), &crate::ctx())
                        .expect("admitted")
                })
                .collect::<Vec<_>>()
        };
        let (from, other) = if from_present {
            (present, absent)
        } else {
            (absent, present)
        };
        assert!(work(other).is_empty(), "{post}");
        let kept = work(from);
        assert!(!kept.is_empty(), "{post}");
        assert!(kept.iter().all(|live| *live == from_present), "{post}");
    }
}

/// FR-230 "Presence bit" (TC-685), SR-1743001 FND-001 and SR-1743002
/// FND-001: the successors of `work`, which writes `v`'s frame, from the
/// absent and the present initial state, as `v`'s presence in each. A
/// requirement contradicting a write leaves no successor, in either
/// conjunct order; `not (self.v = absent)` requires `v` present as `self.v
/// != absent` does; with no postcondition the frame keeps each bit, since
/// nothing resets or drops `v` implicitly.
#[trace("TC-685")]
#[test]
fn a_presence_requirement_contradicting_a_write_leaves_no_successor() {
    let none: &[bool] = &[];
    for (post, from_absent, from_present) in [
        ("self.v = absent and present(self.v)", none, none),
        ("present(self.v) and self.v = absent", none, none),
        ("self.v = 0 ms and not present(self.v)", none, none),
        ("not present(self.v) and self.v = 0 ms", none, none),
        ("present(self.v) and not present(self.v)", none, none),
        (
            "self.v = 0 ms and present(self.v)",
            &[true][..],
            &[true][..],
        ),
        (
            "self.v = absent and not present(self.v)",
            &[false][..],
            &[false][..],
        ),
        ("not (self.v = absent)", none, &[true][..]),
        ("not (self.v != absent)", &[false][..], none),
        ("true", &[false][..], &[true][..]),
    ] {
        let world = world_over(
            option_clock_document(),
            "",
            &only(
                &["work"],
                &format!("post P using v on M::Call::work {{ {post} }}\n"),
            ),
        );
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        let initial = timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs");
        let [absent, present] = &initial[..] else {
            panic!("two initial states: {initial:?}");
        };
        let v = timed
            .places()
            .iter()
            .position(|place| {
                timed
                    .model()
                    .clock(place.clock())
                    .is_some_and(|clock| clock.name() == "v")
            })
            .expect("v's place");
        let work = |state: &TimedState| {
            let mut live: Vec<bool> = timed
                .steps(state, &mut crate::ctx())
                .expect("decided")
                .into_iter()
                .filter(|(step, _)| step.operation().contains("Call/work"))
                .map(|(_, next)| {
                    timed
                        .live(&timed.places()[v], next.discrete(), &crate::ctx())
                        .expect("admitted")
                })
                .collect();
            live.dedup();
            live
        };
        assert_eq!(work(absent), from_absent, "{post}: from absent");
        assert_eq!(work(present), from_present, "{post}: from present");
    }
}

/// FR-230-AC-12 (TC-685): `self.v = 0 ms` makes an absent `v` present at
/// 0: from the absent initial state, `work`'s write gives the one state
/// with `v` present, never one keeping it absent.
#[trace("TC-685")]
#[test]
fn a_write_makes_an_option_clock_present() {
    let world = world_over(
        option_clock_document(),
        "",
        &only(
            &["work"],
            "post Arm using v on M::Call::work { self.v = 0 ms }\n",
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let absent = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let v = timed
        .places()
        .iter()
        .position(|place| {
            timed
                .model()
                .clock(place.clock())
                .is_some_and(|clock| clock.name() == "v")
        })
        .expect("v's place");
    assert!(!timed
        .live(&timed.places()[v], absent.discrete(), &crate::ctx())
        .expect("admitted"));
    let steps = timed.steps(&absent, &mut crate::ctx()).expect("decided");
    let [(_, next)] = &steps[..] else {
        panic!("one step: {steps:?}");
    };
    assert!(timed
        .live(&timed.places()[v], next.discrete(), &crate::ctx())
        .expect("admitted"));
    assert_eq!(next.clocks().get(v), Some(&exact(0, 1)));
}

/// FR-230-AC-12 (TC-685), the drop: `self.v = absent` makes `v` absent and
/// resets no clock. From the present initial state `work` reaches the one
/// state with `v` absent, no longer a live clock, with its state key
/// writing `v`'s `null` option shell; from the absent state it keeps `v`
/// absent.
#[trace("TC-685")]
#[test]
fn absent_drops_an_option_clock() {
    let world = world_over(
        option_clock_document(),
        "",
        &only(
            &["work"],
            "post Disarm using v on M::Call::work { self.v = absent }\n",
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let v = timed
        .places()
        .iter()
        .position(|place| {
            timed
                .model()
                .clock(place.clock())
                .is_some_and(|clock| clock.name() == "v")
        })
        .expect("v's place");
    for initial in timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
    {
        let steps = timed.steps(&initial, &mut crate::ctx()).expect("decided");
        let [(step, next)] = &steps[..] else {
            panic!("one step: {steps:?}");
        };
        assert!(step.resets().is_empty());
        assert!(!timed
            .live(&timed.places()[v], next.discrete(), &crate::ctx())
            .expect("admitted"));
        assert_eq!(
            timed
                .live_clocks(next.discrete(), &crate::ctx())
                .expect("admitted"),
            1
        );
        let key = String::from_utf8(
            held.state_key(
                next.discrete(),
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &crate::ctx(),
            )
            .expect("a key")
            .0,
        )
        .expect("UTF-8");
        assert!(key.contains(r#"{"name":"v","value":{"type":"option","value":null}}"#));
    }
}

/// FSpec FR-415-AC-21 (TC-685): exercise every published Option<Clock>
/// frame vector through the timed subject and compare successors or refusal.
#[trace("TC-685", "FR-230-AC-52")]
#[test]
fn the_clock_presence_frame_vectors_step_as_published() {
    let vectors: Json = crate::published_fspec::json(
        "proposals/checked-package-v2/clock-presence-frame-vectors.json",
    );
    let millis = |text: &Json| -> Option<String> {
        let text = text.as_str()?;
        let amount: i64 = text.strip_suffix(" ms")?.parse().ok()?;
        Some(crate::num::text(&exact(amount, 1)))
    };
    let mut ran = 0;
    for vector in vectors["cases"].as_array().expect("cases") {
        let id = vector["id"].as_str().expect("an id");
        let requires = vector["requires"].as_str();
        let write = match &vector["write"] {
            Json::Null => None,
            write if write["absent"] == true => Some("self.v = absent".to_owned()),
            write => Some(format!(
                "self.v = {}",
                write["clock"].as_str().expect("clock")
            )),
        };
        if let Some(refused) = vector["expected"].get("refused") {
            let body = format!(
                "pre Absent using v on M::Call::work {{ not present(self.v) }}\n\
                 post P using v on M::Call::work {{ {} }}\n",
                requires.expect("a requirement")
            );
            let refusals = match try_world_of(
                option_clock_document(),
                "",
                &only(&["work"], &body),
                json!([{"key": "c", "type": ident("Call"), "fields": initial_fields(json!({}))}]),
            ) {
                Ok(_) => panic!("{id}: expected the published refusal"),
                Err(refusals) => refusals,
            };
            let [refusal] = refusals.as_slice() else {
                panic!("{id}: one refusal: {refusals:?}");
            };
            assert_eq!(
                (refusal.cause.code().as_str(), refusal.cause.cause()),
                (
                    refused["code"].as_str().expect("a code"),
                    refused["cause"].as_str()
                ),
                "{id}"
            );
            ran += 1;
            continue;
        }
        let conjuncts: Vec<String> = requires
            .map(str::to_owned)
            .into_iter()
            .chain(write)
            .collect();
        let post = if conjuncts.is_empty() {
            String::new()
        } else {
            format!(
                "post P using v on M::Call::work {{ {} }}\n",
                conjuncts.join(" and ")
            )
        };
        let world = world_over(option_clock_document(), "", &only(&["work"], &post));
        let held = system(&world);
        let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
        let at = timed
            .places()
            .iter()
            .position(|place| {
                timed
                    .model()
                    .clock(place.clock())
                    .is_some_and(|clock| clock.name() == "v")
            })
            .expect("the option clock place");
        let initial = timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs");
        let start = initial
            .iter()
            .find(|state| {
                timed
                    .live(&timed.places()[at], state.discrete(), &crate::ctx())
                    .expect("admitted")
                    == (vector["pre"]["present"] == true)
            })
            .unwrap_or_else(|| panic!("{id}: the pre-state"));
        let start = TimedState::new(
            start.discrete().clone(),
            start
                .clocks()
                .delayed(&exact(3, 1), crate::shared_bounds(), &crate::builder())
                .expect("admitted"),
        );
        let mut observed: Vec<(bool, Option<String>)> = timed
            .steps(&start, &mut crate::ctx())
            .expect("decided")
            .into_iter()
            .filter(|(step, _)| step.operation().contains("Call/work"))
            .map(|(_, next)| {
                let live = timed
                    .live(&timed.places()[at], next.discrete(), &crate::ctx())
                    .expect("admitted");
                (
                    live,
                    live.then(|| next.clocks().get(at).map(crate::num::text))
                        .flatten(),
                )
            })
            .collect();
        let mut expected: Vec<(bool, Option<String>)> = vector["expected"]
            .as_array()
            .expect("successors")
            .iter()
            .map(|successor| (successor["present"] == true, millis(&successor["clock"])))
            .collect();
        for successors in [&mut observed, &mut expected] {
            successors.sort();
            successors.dedup();
        }
        assert_eq!(observed, expected, "{id}: {post}");
        ran += 1;
    }
    // Every published case ran (stepped or refused), and each id is its own:
    // the count is the published file's, never a copy of it.
    let cases = vectors["cases"].as_array().expect("cases");
    let mut ids: Vec<&str> = cases
        .iter()
        .map(|case| case["id"].as_str().expect("an id"))
        .collect();
    ids.sort_unstable();
    ids.dedup();
    assert!(!cases.is_empty(), "the file publishes cases");
    assert_eq!(ids.len(), cases.len(), "each published id is distinct");
    assert_eq!(ran, cases.len());
}

/// SR-1743001 CR FND-002 (TC-685, FSpec FR-415-AC-21), the timed subject's
/// part: over `work(c: Clock)` with a frame naming `v: Option<Clock>` and
/// `x`, the postcondition `c = 0 ms and present(self.v)` is decided per
/// instance. From the state where `v` is absent the instance binding `c` to
/// `v` writes `v`, present at 0 ms, and the instance binding `c` to `x`
/// leaves `v` unwritten and absent, contradicting the requirement, so it
/// has no successor.
#[trace("TC-685")]
#[test]
fn a_clock_parameter_reset_writes_the_place_its_instance_binds() {
    let mut document: Json = serde_json::from_slice(&clock_operation_document(
        &[("c", CLOCK)],
        &["v", "x"],
        &[],
        None,
    ))
    .expect("JSON");
    let mut v = wire_field("v", CLOCK);
    v["presence"] = json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(v);
    let world = world_over(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        &only(
            &["work"],
            "post P using v on M::Call::work { c = 0 ms and present(self.v) }\n",
        ),
    );
    let held = system(&world);
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("a timed subject");
    let v = timed
        .places()
        .iter()
        .position(|place| {
            timed
                .model()
                .clock(place.clock())
                .is_some_and(|clock| clock.name() == "v")
        })
        .expect("v's place");
    let absent = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .find(|state| {
            !timed
                .live(&timed.places()[v], state.discrete(), &crate::ctx())
                .expect("admitted")
        })
        .expect("an initial state with v absent");
    let steps: Vec<_> = timed
        .steps(&absent, &mut crate::ctx())
        .expect("decided")
        .into_iter()
        .filter(|(step, _)| step.operation().contains("Call/work"))
        .collect();
    assert!(!steps.is_empty(), "the instance binding c to v steps");
    for (step, next) in &steps {
        let arguments = step.transition().arguments();
        let [place] = arguments else {
            panic!("one argument: {arguments:?}");
        };
        assert!(place.contains("Call/v"), "only c bound to v steps: {place}");
        assert!(timed
            .live(&timed.places()[v], next.discrete(), &crate::ctx())
            .expect("admitted"));
        assert!(next.clocks().values()[v].numerator().is_zero());
    }
}

/// FSpec FR-331 "Model member domain keys": a clock-count field is one of
/// the declaring type's own fields, so the one name-ordered sequence of own
/// fields interleaves it with the data fields. `Call` declares the data
/// fields `inflight`, `late`, `phase` and `t` and the clock `x`; the
/// pure-clock collection `m` sorts between `late` and `phase`, so the root a
/// frame granting `m` gives it is `[0, 2]`, not past the data fields.
#[trace("TC-685")]
#[test]
fn a_clock_count_field_is_keyed_by_its_place_among_the_own_fields() {
    let clock = "ix://filament/native/Clock".to_owned();
    let multiplicity = json!({"lower": 0, "ordered": true, "unique": false});
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let world = world_holding(
        cells_document(vec![], vec![("m", clock, Some(multiplicity))], &["m"], &[]),
        "",
        &only(&["work"], ""),
        json!({"t": timer}),
    );
    let held = system(&world);
    let roots: Vec<(Vec<u32>, String, bool)> = held
        .rooted_domains(&crate::ctx())
        .expect("admitted")
        .into_iter()
        .filter(|(_, path, _)| path.first() == Some(&0))
        .map(|(_, path, value_type)| {
            let integer = matches!(value_type, filament_exact::ValueType::Integer);
            (path, format!("{value_type:?}"), integer)
        })
        .collect();
    // Own fields in UTF-8 name order: inflight, late, m, phase, t, x.
    // `m`'s unbounded count is the one `Integer` root.
    let counts: Vec<&Vec<u32>> = roots
        .iter()
        .filter(|(_, _, integer)| *integer)
        .map(|(path, _, _)| path)
        .collect();
    assert_eq!(counts, vec![&vec![0, 2]], "{roots:?}");
}

/// A world whose `calls` holds `c1` (`inflight`, not `late`) and `c2` (not
/// `inflight`, `late` as `c2_late`), under the one timed declaration
/// `declaration`; `objects` is false for a state whose `calls` is empty.
fn population_world(declaration: &str, c2_late: bool, objects: bool) -> World {
    let held = |key: &str, inflight: bool, late: bool| {
        json!({"key": key, "type": ident("Call"), "fields": initial_fields(
            json!({"inflight": {"boolean": inflight}, "late": {"boolean": late}}))})
    };
    let objects = if objects {
        json!([held("c1", true, false), held("c2", false, c2_late)])
    } else {
        json!([])
    };
    world_of(
        rpc_document(true),
        "",
        &format!(
            "dimension Time;\nunit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             time M dense unit ms;\n{declaration}\n"
        ),
        objects,
    )
}

/// The delays 5 and `1 + 1/1000` admitted at the initial discrete state of
/// `world` over `keys`, and whether the state is urgent and quiescent.
fn population_reading(world: &World, keys: &[&str]) -> (bool, bool, bool, bool) {
    let system = system_over(world, keys);
    let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
    let state = timed
        .initial(&crate::ctx())
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let admits = |delay: Rational| {
        timed
            .delay(&state, &delay, &mut crate::ctx())
            .expect("decided")
            .is_some()
    };
    (
        admits(exact(5, 1)),
        admits(exact(1001, 1000)),
        timed
            .is_urgent(state.discrete(), &mut crate::ctx())
            .expect("decided"),
        timed
            .is_quiescent(state.discrete(), &mut crate::ctx())
            .expect("decided"),
    )
}

/// FR-230-AC-59 (TC-1334): a time invariant or `urgent when` predicate that
/// reads no `self` is read once at the state and applies to every object;
/// one that reads `self` is read for each object; at a state whose `calls`
/// holds no object a predicate reading no `self` still holds once.
#[trace("TC-1334", "FR-230-AC-59")]
#[test]
fn a_predicate_naming_the_population_reads_the_state_once() {
    let two = ["c1", "c2"];
    // `HasCalls` holds of neither object: it applies to none and bounds no
    // clock, so a delay of 5 is admissible.
    let reading = |declaration: &str, c2_late: bool| {
        population_reading(&population_world(declaration, c2_late, true), &two)
    };
    let (five, _, urgent, quiescent) = reading(
        "time invariant HasCalls when { forall(c in M::calls : c.inflight) } { self.x <= 1 ms }",
        true,
    );
    assert!(five && !urgent && quiescent, "HasCalls bounds no clock");

    // `AnyInflight` reads no `self`: it applies to both objects.
    for predicate in [
        "exists(c in M::calls : c.inflight)",
        "exists(c in allInstances<M::Call>(M::calls) : c.inflight)",
    ] {
        let (five, just_over_one, urgent, quiescent) = reading(
            &format!("time invariant AnyInflight when {{ {predicate} }} {{ self.x <= 1 ms }}"),
            true,
        );
        assert!(
            !five && !just_over_one && !urgent && !quiescent,
            "{predicate}: a delay of 1 is admissible and 1 + 1/1000 is not"
        );
        let world = population_world(
            &format!("time invariant AnyInflight when {{ {predicate} }} {{ self.x <= 1 ms }}"),
            true,
            true,
        );
        let system = system_over(&world, &two);
        let timed = TimedSystem::new(&system, "M", &crate::ctx()).expect("a timed subject");
        let state = timed
            .initial(&crate::ctx())
            .expect("the fixture native initial domain constructs")
            .remove(0);
        assert!(timed
            .delay(&state, &exact(1, 1), &mut crate::ctx())
            .expect("decided")
            .is_some());
    }

    // `CallsExist` makes the state urgent; with `c2.late` false it does not.
    let urgent_when = "urgent CallsExist when { exists(c in M::calls : c.late) };";
    let (five, tick, urgent, _) = reading(urgent_when, true);
    assert!(urgent && !five && !tick, "no positive delay is admissible");
    let (five, _, urgent, _) = reading(urgent_when, false);
    assert!(!urgent && five, "a delay of 5 is admissible");

    // `Known` reads `self`: it is read for each object and holds of both.
    let (_, _, urgent, _) = reading(
        "urgent Known when { present(lookup<M::Call>(M::calls, self) absent empty) };",
        true,
    );
    assert!(urgent);

    // No object: `Idle` holds once at the state and makes it urgent;
    // `AnyInflight` and `AllInflight` bound no clock.
    let empty =
        |declaration: &str| population_reading(&population_world(declaration, true, false), &[]);
    let (_, _, urgent, _) = empty("urgent Idle when { count(c in M::calls where c.late) = 0 };");
    assert!(
        urgent,
        "a predicate reading no self holds once at the state"
    );
    for declaration in [
        "time invariant AnyInflight when { exists(c in M::calls : c.inflight) } { self.x <= 1 ms }",
        "time invariant AllInflight when { forall(c in M::calls : c.inflight) } { self.x <= 1 ms }",
    ] {
        let (_, _, urgent, quiescent) = empty(declaration);
        assert!(!urgent && quiescent, "{declaration} bounds no clock");
    }
}

/// An independent FR-230 grammar oracle for the scalar clock place `field` of
/// the owner `owner` of `test/rpc`'s `calls` population: five components of
/// arrays and strings, so serde's compact JSON is already RFC 8785 canonical.
fn place_oracle(owner: &str, field: &str) -> String {
    let scope = json!(["model", PACKAGE, ident("Call")]);
    let components = [
        json!(["model", PACKAGE, ident("calls")]),
        json!(owner),
        scope.clone(),
        json!([["field", scope, ident(&format!("Call/{field}")), ["clock"]]]),
        json!([]),
    ];
    let mut text = "place/v2".to_owned();
    for component in components {
        text.push('/');
        for byte in serde_json::to_vec(&component).expect("canonical component") {
            use std::fmt::Write;
            write!(&mut text, "{byte:02x}").expect("write to string");
        }
    }
    text
}

fn bounded_clock_world() -> World {
    clock_reference_domain_world(
        serde_json::from_slice(&clocked_document(true, &["y"])).expect("JSON"),
        &only(&["point"], ""),
    )
}

fn clock_reference_type(system: &ModelSystem<'_>, world: &World) -> filament_exact::ValueType {
    let _ = system;
    filament_exact::ValueType::Reference(
        world
            .package
            .checked()
            .scope()
            .types()
            .object_types()
            .find(|declaration| {
                fsl_semantics::model::clock_reference::is_clock_type(&declaration.key())
            })
            .expect("the native clock reference target")
            .key(),
    )
}

fn identity_texts(references: &[filament_exact::ObjectReference]) -> Vec<String> {
    references
        .iter()
        .map(|reference| reference.object().as_str().to_owned())
        .collect()
}

/// The routes that range a Clock-reference field or parameter over its domain
/// get the declared identities, never an empty domain: `domain_values` returns
/// both scalar places in order, and `complete_open_fields` ranges the hidden
/// optional `r` over absent, `x` and `y` (three states). An unbounded slot
/// refuses with a typed stop instead.
#[trace("TC-3084", "TC-900", "FR-106-AC-80", "FR-315-AC-69")]
#[test]
fn clock_reference_routes_range_over_the_declared_identities() {
    let world = bounded_clock_world();
    let system = system(&world);
    let value_type = clock_reference_type(&system, &world);
    let values = system
        .domain_values(&value_type, &[], &crate::ctx())
        .expect("a bounded Clock-reference domain enumerates");
    let found: Vec<String> = values
        .iter()
        .map(|value| match value {
            filament_exact::Value::Reference(reference) => reference.object().as_str().to_owned(),
            other => panic!("a reference value, got {other:?}"),
        })
        .collect();
    let mut sorted = found.clone();
    sorted.sort();
    let mut expected = vec![place_oracle("c", "x"), place_oracle("c", "y")];
    expected.sort();
    assert_eq!(sorted, expected);

    let initial = &system
        .initial_states(&crate::ctx())
        .expect("the fixture native initial domain constructs")[0];
    let visible = initial.state();
    let (population, objects) = visible.populations.iter().next().expect("calls");
    let object = &objects["c"];
    let field = system
        .fields_of(&object.type_identity)
        .expect("fields")
        .iter()
        .find(|field| field.name == "r")
        .expect("r")
        .key
        .clone();
    let anchor = initial.anchor().expect("anchored initial state").clone();
    let mut budget = 1_000_u128;
    let completed = system
        .complete_open_fields(
            visible,
            &anchor,
            &[(population.clone(), "c".to_owned(), field.clone())],
            &mut budget,
            &mut crate::ctx(),
        )
        .expect("the hidden Clock-reference field completes");
    let mut rendered: Vec<Option<String>> = completed
        .iter()
        .map(|state| {
            match state.populations[population]["c"]
                .fields
                .get(&field)
                .map(|value| &**value)
            {
                None => None,
                Some(filament_exact::Value::Reference(reference)) => {
                    Some(reference.object().as_str().to_owned())
                }
                Some(other) => panic!("a reference or absence, got {other:?}"),
            }
        })
        .collect();
    rendered.sort();
    let mut expected = vec![
        None,
        Some(place_oracle("c", "x")),
        Some(place_oracle("c", "y")),
    ];
    expected.sort();
    assert_eq!(rendered, expected, "absent, x and y");

    let unbounded =
        clock_reference_domain_world(unbounded_clock_reference_document(), &only(&["point"], ""));
    let system = self::system(&unbounded);
    assert!(
        system
            .domain_values(&value_type, &[], &crate::ctx())
            .is_err(),
        "an unbounded slot refuses; it is never an empty domain"
    );
}

/// FR-106 "Clock-reference domains" under selector maxima: a collection slot
/// ranges below the exploration-derived maximum, each distinct maxima set gets
/// its own candidates, and an admitted seed beyond the range is kept after the
/// declared identities without being counted against the maximum.
#[trace("TC-3084", "FR-1040-AC-8", "FR-106-AC-80")]
#[test]
fn clock_reference_candidates_follow_the_selector_maxima_and_keep_seeds() {
    use fsl_semantics::model::clock_reference::identity::{Decimal, PlaceIdentity, SlotIndex};
    let world =
        clock_reference_domain_world(unbounded_clock_reference_document(), &only(&["point"], ""));
    let system = system(&world);
    let Err(fsl_eval::simulation::model::ClockDomainRefusal::UnboundedSlot { clock, slot: 0 }) =
        system.clock_reference_identities(&crate::ctx())
    else {
        panic!("the unbounded q slot refuses the generic domain");
    };
    let with_maximum = |maximum: u64| {
        let maxima = std::collections::BTreeMap::from([(clock.clone(), vec![maximum])]);
        system
            .clock_reference_identities_under(&maxima, &crate::ctx())
            .expect("a derived maximum bounds the slot")
    };
    let two = with_maximum(2);
    let three = with_maximum(3);
    assert_eq!(two.len(), 4, "x, y, q[0], q[1]: {:?}", identity_texts(&two));
    assert_eq!(three.len(), 5, "x, y, q[0], q[1], q[2]");
    let decode = |text: &str| {
        PlaceIdentity::decode(text, filament_canonical::Limits::new(1 << 16))
            .expect("a canonical identity")
    };
    let mut selectors: Vec<String> = three
        .iter()
        .map(|reference| decode(reference.object().as_str()))
        .filter(|identity| !identity.indices.is_empty())
        .map(|identity| {
            assert_eq!(identity.owner, "c");
            let [index] = identity.indices.as_slice() else {
                panic!("one selector");
            };
            index.index.as_str().to_owned()
        })
        .collect();
    selectors.sort();
    assert_eq!(selectors, ["0", "1", "2"]);
    assert_eq!(
        identity_texts(&two)
            .iter()
            .filter(|text| text.as_str() == place_oracle("c", "x")
                || text.as_str() == place_oracle("c", "y"))
            .count(),
        2,
        "the scalar places are the declared identities"
    );

    // A seed beyond the maximum: the initial snapshot holds `q[7]` in `r`.
    let q = three
        .iter()
        .map(|reference| decode(reference.object().as_str()))
        .find(|identity| !identity.indices.is_empty())
        .expect("a q identity");
    let seed = PlaceIdentity {
        indices: vec![SlotIndex {
            path_position: q.indices[0].path_position.clone(),
            index: Decimal::new("7").expect("decimal"),
        }],
        ..q
    }
    .encode(filament_canonical::Limits::new(1 << 16))
    .expect("canonical seed");
    let mut snapshot: Json =
        serde_json::from_slice(world.snapshots.get(&world.initial).expect("snapshot"))
            .expect("JSON");
    snapshot["populations"][0]["objects"][0]["fields"]["r"] =
        json!({"present": {"reference": {"population": ident("calls"), "key": seed}}});
    let mut seeded = world;
    seeded.snapshots.insert(
        seeded.initial.clone(),
        serde_json::to_vec(&snapshot).expect("JSON"),
    );
    let system = self::system(&seeded);
    let maxima = std::collections::BTreeMap::from([(clock, vec![2_u64])]);
    let found = system
        .clock_reference_identities_under(&maxima, &crate::ctx())
        .expect("a derived maximum bounds the slot");
    let texts = identity_texts(&found);
    assert_eq!(texts.len(), 5, "four declared identities, then the seed");
    assert_eq!(
        texts.last(),
        Some(&seed),
        "the seed follows the declared set"
    );
    assert_eq!(
        texts.iter().filter(|text| **text == seed).count(),
        1,
        "the seed is not repeated"
    );
}

/// The candidates are bounded before they are built, and a route with no
/// declaration table refuses typed instead of enumerating seeds alone.
#[trace("TC-3084", "FR-106-AC-80")]
#[test]
fn clock_reference_candidates_are_bounded_and_need_declaration_authority() {
    let world = bounded_clock_world();
    let limited = system_limited(&world, &["c"], 1);
    assert_eq!(
        limited.clock_reference_identities(&crate::ctx()).err(),
        Some(fsl_eval::simulation::model::ClockDomainRefusal::TooMany { limit: 1 }),
        "two declared places exceed a bound of one"
    );
    let roomy = system_limited(&world, &["c"], 2);
    assert_eq!(
        roomy
            .clock_reference_identities(&crate::ctx())
            .expect("two candidates fit a bound of two")
            .len(),
        2
    );

    let mut input = fsl_eval::simulation::model::ModelCheckInput::source(&world.package);
    input.clock_declarations = None;
    let system = ModelSystem::new(
        ModelSimulationRequest {
            input,
            packages: &world.packages,
            snapshots: &world.snapshots,
            initial: vec![world.initial.clone()],
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: PACKAGE.to_owned(),
                    node: ident("calls"),
                },
                keys: vec!["c".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 100,
                },
                emit: fsl_package::EmitLimits::fixture(),
            },
        },
        &mut crate::ctx(),
    )
    .expect("a route without a table still constructs");
    assert_eq!(
        system.clock_reference_identities(&crate::ctx()).err(),
        Some(fsl_eval::simulation::model::ClockDomainRefusal::MissingAuthority)
    );
    let Err(NotSimulated::RequiresBound(required)) =
        fsl_eval::simulation::model::check_model_bounds(&system, BOUND_POSITIONS, &crate::ctx())
    else {
        panic!("a missing declaration table is the typed unbounded-domain refusal");
    };
    assert!(
        !required.clock_references.is_empty()
            && required
                .clock_references
                .iter()
                .all(|site| site.slot.is_empty()),
        "{:?}",
        required.clock_references
    );
}

/// The protocol the Clock-reference record tests run: one event whose record
/// holds a `Reference<Clock>`.
const CLOCK_RECORD_PROTOCOL: &str = r#"
record Pick { c: Reference<Clock>; }
protocol Gate using p over (input: M::Call) on origin {
  role R on M::Call;
  run sequence Main { event Read by R as (pick: Pick) { true }; }
  finish End as (outcome: Boolean) { true };
}
"#;

fn clock_record_world(document: Json) -> World {
    clock_reference_domain_world_with(
        document,
        "profile p = \"filament.protocol.finite-global/v1\";\n",
        &only(&["point"], CLOCK_RECORD_PROTOCOL),
    )
}

fn clock_record_protocol<'w>(
    world: &'w World,
    authority: bool,
) -> Result<
    fsl_eval::simulation::protocol::ProtocolSystem<'w, fsl_eval::simulation::protocol::Sc>,
    fsl_eval::simulation::protocol::ProtocolRefusal,
> {
    use fsl_eval::model_subject::{ModelInstance, ModelSubject, ProtocolSubject, RoleBinding};
    use fsl_eval::simulation::protocol::{ProtocolSystem, ResolvedMemory, Sc};
    let population = DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident("calls"),
    };
    let mut input = fsl_eval::simulation::model::ModelCheckInput::source(&world.package);
    if !authority {
        input.clock_declarations = None;
    }
    let request = ModelSimulationRequest {
        input,
        packages: &world.packages,
        snapshots: &world.snapshots,
        initial: vec![world.initial.clone()],
        universes: vec![PopulationUniverse {
            population: population.clone(),
            keys: vec!["c".to_owned()],
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let model = ModelSystem::new(request.clone(), &mut crate::ctx()).expect("the model admits");
    let protocol = world.package.checked().protocol("Gate").expect("protocol");
    let subject = ProtocolSubject {
        model: ModelSubject {
            simulation: request,
            proof_bounds: Vec::new(),
        },
        protocol: "Gate".to_owned(),
        over: ModelInstance {
            population,
            key: "c".to_owned(),
        },
        roles: vec![RoleBinding {
            role: "R".to_owned(),
            model: PACKAGE.to_owned(),
        }],
        capacities: Vec::new(),
        memory: ResolvedMemory::resolve(protocol, &[]).expect("SC memory selected"),
    };
    ProtocolSystem::new(model, &subject, Sc, &mut crate::ctx())
}

/// A protocol event whose record holds a `Reference<Clock>` ranges that leaf
/// over the declared places: the bounded universe's `Read` has one event per
/// place (x and y), where an empty candidate set would drop the event; an
/// unbounded `q` slot refuses at the bound check instead of enumerating a
/// partial record domain.
#[trace("TC-3084", "FR-106-AC-80")]
#[test]
fn a_protocol_event_record_ranges_a_clock_reference_over_the_declared_places() {
    use fsl_eval::simulation::protocol::{check_protocol_bounds, Capacities, StepKind};
    let world =
        clock_record_world(serde_json::from_slice(&clocked_document(true, &["y"])).expect("JSON"));
    let model = system(&world);
    let protocol = world.package.checked().protocol("Gate").expect("protocol");
    let capacities = Capacities::admit(protocol, &[]).expect("no capacity names");
    check_protocol_bounds(
        &model,
        protocol,
        &capacities,
        &world.package,
        BOUND_POSITIONS,
        &crate::ctx(),
    )
    .expect("a bounded universe's Clock-reference record has a finite domain");

    let system = clock_record_protocol(&world, true).expect("the protocol subject builds");
    let reachable = system
        .reachable(
            std::num::NonZeroUsize::new(1).expect("one worker"),
            fsl_eval::simulation::ExplorationLimits::default().max_states,
            &crate::ctx,
        )
        .expect("the bounded protocol explores");
    let reads = reachable.states[0]
        .steps
        .iter()
        .filter(|(transition, _)| matches!(transition.kind(), StepKind::Event))
        .count();
    assert_eq!(reads, 2, "one Read per declared place, x and y");

    // Without a declaration table the record's Clock leaf has no candidates,
    // so the step binder is an unenumerable record, not an empty one.
    assert!(
        matches!(
            clock_record_protocol(&world, false),
            Err(
                fsl_eval::simulation::protocol::ProtocolRefusal::Unsupported(
                    fsl_eval::simulation::protocol::Unsupported::UnenumerableRecord
                )
            )
        ),
        "no declaration authority refuses the record"
    );

    let unbounded = clock_record_world(unbounded_clock_reference_document());
    let model = self::system(&unbounded);
    let protocol = unbounded
        .package
        .checked()
        .protocol("Gate")
        .expect("protocol");
    let capacities = Capacities::admit(protocol, &[]).expect("no capacity names");
    assert!(
        check_protocol_bounds(
            &model,
            protocol,
            &capacities,
            &unbounded.package,
            BOUND_POSITIONS,
            &crate::ctx(),
        )
        .is_err(),
        "an unbounded Clock slot is refused, never an empty or partial record domain"
    );
}

/// A model-based value function whose parameter holds a `Reference<Clock>` has
/// no population or declaration table to range it over, so the run refuses the
/// binding; an `Option<Reference<Clock>>` is never ranged over absence alone.
#[trace("TC-3084", "FR-106-AC-80")]
#[test]
fn a_model_based_parameter_holding_a_clock_reference_is_refused() {
    use fsl_eval::simulation::model::{
        run_model_based_test, ModelBasedTestRequest, NativeAdmission,
    };
    let world = clock_reference_domain_world(
        serde_json::from_slice(&clocked_document(true, &["y"])).expect("JSON"),
        &only(
            &["point"],
            "function Pick using v(r: Option<Reference<Clock>>): Boolean pure { true }\n",
        ),
    );
    let identity = world
        .package
        .checker_record()
        .function_identity("Pick")
        .expect("value clause");
    let request = ModelBasedTestRequest {
        clause: Some(identity),
        profile: filament_semantic_value::selection::DefinitionRef::new(
            "agent-ix",
            "filament.simulation.sampler/v1",
        )
        .expect("a valid DefinitionRef"),
        seed: 7,
        max_cases: 10,
        max_trace_length: None,
        max_steps: u64::MAX,
        max_value_bits: None,
        subject: None,
        expansion: ExpansionLimits {
            max_candidates: 1_000_000,
        },
        normalization: ModelNormalizationLimits::default(),
        observation: ObservationLimits::default(),
        emit: fsl_package::EmitLimits::fixture(),
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        position_limit: 10_000,
    };
    let refused = run_model_based_test(
        fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
            fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
        )),
        &request,
        &NativeAdmission,
        &mut crate::ctx(),
    )
    .expect_err("a Clock-reference parameter has no domain to generate from");
    let fsl_eval::simulation::model::ModelBasedTestError::RequestRefused(refused) = refused else {
        panic!("an ineligible Clock-reference request keeps its request-refusal payload");
    };
    assert_eq!(
        (refused.member, refused.code, refused.cause),
        ("clause", "invalid_model_binding", "malformed-declaration")
    );
    assert!(refused.details.is_none());
}

/// `document` with an enabled operation `pick`, whose parameter `p` is a
/// Clock reference when `parameter` and which returns one when `result`.
fn with_pick_operation(mut document: Json, parameter: bool, result: bool) -> Json {
    let reference = ident("ClockRef");
    let mut pick = operation("pick", &[]);
    if parameter {
        let identity = ident("Call/pick/p");
        pick["params"] = json!([{
            "identity": identity, "name": "p", "typeRef": reference, "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": origin(&identity),
        }]);
    }
    if result {
        pick["returns"] = json!({"typeRef": reference, "nullable": false,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}});
    }
    document["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
        .push(pick);
    document
}

/// The refusal `encode_smt_query` gives the deadlock-freedom unrolling of
/// the model `world` holds.
fn clock_smt_refusal(world: &World) -> fsl_eval::smt::SmtEncodingRefusal {
    use fsl_eval::model_subject::ModelSubject;
    use fsl_eval::smt::{encode_smt_query, SmtEncodingLimits, SmtItem, SmtQueryKind};
    let subject = ModelSubject {
        simulation: ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(&world.package),
            packages: &world.packages,
            snapshots: &world.snapshots,
            initial: vec![world.initial.clone()],
            universes: vec![PopulationUniverse {
                population: DeclarationKey {
                    package: PACKAGE.to_owned(),
                    node: ident("calls"),
                },
                keys: vec!["c".to_owned()],
            }],
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: ModelNormalizationLimits::default(),
                observation: ObservationLimits::default(),
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                emit: fsl_package::EmitLimits::fixture(),
            },
        },
        proof_bounds: Vec::new(),
    };
    encode_smt_query(
        &subject,
        SmtItem::DeadlockFreedom,
        SmtQueryKind::Unrolling { depth: 1 },
        &SmtEncodingLimits::default(),
        &mut crate::ctx(),
    )
    .expect_err("an unbounded Clock slot leaves the domain without a finite encoding")
}

/// [`clock_reference_domain_world`] without the Clock-reference field `r`
/// and its operation, so a symbolic subject's layout accepts every field.
fn clock_reference_parameter_world(mut document: Json, unit: &str) -> World {
    let mut reference = wire_type(
        &ident("ClockRef"),
        "unused",
        json!({"target": "ix://filament/native/Clock"}),
    );
    reference["kind"] = json!("reference");
    document["types"]
        .as_array_mut()
        .expect("types")
        .push(reference);
    world_holding(
        serde_json::to_vec(&document).expect("JSON"),
        "",
        unit,
        json!({}),
    )
}

/// The symbolic subject's operation parameter and declared result hold the
/// declared Clock identities and refuse, typed and named, when the slot is
/// unbounded; a Clock-reference parameter or result is never encoded as an
/// empty domain. (The field route, `symbolic()`'s hidden-field domains, is
/// reached only through callers that run `StateLayout::of` before reading
/// them, and the layout refuses every Reference, Option, collection and record
/// field with `field-sort` first, so no entry observes it.)
#[trace("TC-3084", "FR-106-AC-80")]
#[test]
fn symbolic_subjects_refuse_an_unbounded_clock_reference_domain_by_name() {
    use fsl_eval::smt::{Refusal, SmtEncodingRefusal};
    let unit = only(&[], "");
    let parameter = clock_reference_parameter_world(
        with_pick_operation(unbounded_clock_reference_document(), true, false),
        &unit,
    );
    assert_eq!(
        clock_smt_refusal(&parameter),
        SmtEncodingRefusal::Refused(Refusal::ParameterDomain {
            operation: "pick".to_owned(),
            parameter: "p".to_owned(),
        }),
    );
    let result = clock_reference_parameter_world(
        with_pick_operation(unbounded_clock_reference_document(), false, true),
        &unit,
    );
    assert_eq!(
        clock_smt_refusal(&result),
        SmtEncodingRefusal::Refused(Refusal::ParameterDomain {
            operation: "pick".to_owned(),
            parameter: "result".to_owned(),
        }),
    );
}

/// A Clock-reference domain as sorted identity texts, or its refusal.
fn domain_texts(
    domain: &Result<
        std::sync::Arc<Vec<filament_exact::ObjectReference>>,
        fsl_eval::simulation::model::ClockDomainRefusal,
    >,
) -> Result<Vec<String>, String> {
    domain
        .as_ref()
        .map(|references| {
            let mut texts: Vec<String> = references
                .iter()
                .map(|reference| reference.object().as_str().to_owned())
                .collect();
            texts.sort();
            texts
        })
        .map_err(|refusal| match refusal {
            fsl_eval::simulation::model::ClockDomainRefusal::UnboundedSlot { slot, .. } => {
                format!("unbounded slot {slot}")
            }
            other => format!("{other:?}"),
        })
}

/// The clock-count carrier stores each initial size independently of its
/// declared upper bound. Only states selecting size 1 take the operation.
#[test]
#[trace("FR-230-AC-67", "FSpec-FR-772-AC-4")]
fn a_clock_collection_size_guards_both_checked_routes() {
    let timer = json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": "0"}}}});
    let world = world_holding(
        cells_document(
            vec![],
            vec![(
                "m",
                "ix://filament/native/Clock".into(),
                Some(shape(Some(2), true, false)),
            )],
            &[],
            &[],
        ),
        "",
        &only(
            &["work"],
            "pre SizeOne using v on M::Call::work { size(self.m) = 1 }",
        ),
        json!({"t": timer}),
    );
    let check = |system: &ModelSystem<'_>| {
        let [model] = system.input().timed_models else {
            panic!("one original timed model")
        };
        let timed = TimedSystem::new(system, model.model(), &crate::ctx())
            .expect("the timed subject admits");
        let mut decisions: Vec<_> = timed
            .initial(&crate::ctx())
            .unwrap()
            .iter()
            .map(|state| {
                let filament_exact::Value::Integer(count) = field_of(state, "c", "m") else {
                    panic!("the initial state holds the clock-count carrier");
                };
                let enabled = timed
                    .guarded_steps(state.discrete(), &mut crate::ctx())
                    .unwrap()
                    .into_iter()
                    .any(|step| step.operation().contains("Call/work"));
                (count.to_u64().unwrap(), enabled)
            })
            .collect();
        decisions.sort_unstable();
        assert_eq!(decisions, [(0, false), (1, true), (2, false)]);
    };
    check(&system(&world));
    imported_queries::with_timed_system(&world, |_, system| check(system));
}
