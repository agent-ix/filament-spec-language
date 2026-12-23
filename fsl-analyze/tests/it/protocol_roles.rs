// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-208 (TC-653), FR-209-AC-3/5/6/7 (TC-654), FR-205-AC-4,
//! FR-211-AC-4/5 and FR-216-AC-5: replicated roles and `activation on each`
//! on `ProtocolSystem<Sc>` (ADR-027 ST-13 to ST-15, AE-1 to AE-4, RR-1 to
//! RR-4).
//!
//! Over the `test/fill` fixture: a replicated role `r each M::Cell from
//! cells` has the cells of the universe as its population, and `activation
//! on each (x: M::Level)` triggers on the four values of `Level`.

use crate::fill::CellStarts as _;
use crate::route::TestRoot;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Cancel, Value};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::location::ExpressionOwner;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::model_check::{
    check_protocol, FingerprintBits, FingerprintOptions, FingerprintSeed, ProtocolCheckRequest,
    SubjectContext, SubjectIdentity,
};
use fsl_eval::model_subject::{
    AtomStop, ModelInstance, ModelLetters, ProtocolSubject, RoleBinding,
};
use fsl_eval::simulation::model::{
    ExpansionLimits, ModelFinding, ModelSimState, ModelSystem, TerminalClass,
};
use fsl_eval::simulation::protocol::{
    visible, AnchorName, BlockedThread, ClaimReads, ProtocolLocation, ProtocolRefusal,
    ProtocolSystem, ProtocolTransition, RestKind, RestPoint, Sc, StepKind, ThreadPath, Tso,
    Unsupported, WaitCause,
};
use fsl_eval::simulation::{InitialStream, Location, SubjectSystem, TransitionSystem};
use fsl_eval::temporal::AtomReading;
use fsl_foundation::diagnostic::Code;
use fsl_replay::{
    node_occurrence, settle_protocol_check, CounterexampleKind, Execution, IncompleteCause,
    InconclusiveCause, InstanceBound, ModelCheckItem, ModelCheckLimit, ModelCheckLimits,
    ModelCheckOutcome, ModelCheckRecord, ModelTraceReplayResult, ModelTraceSubject,
    ProtocolTraceSubject, ReplayLimits, ReplayRefusal, ResultLabel, StatedInstanceBound,
    TemporalCounterexample, TerminalValue, Truth, UndecidedCause, UndefinedLocus,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use fsl_route::deadlock::{ItemObligation, ObligationKind};
use fsl_route::model_request::ModelRequest;
use fsl_semantics::check::CheckCause;
use ix_trace_rs::trace;
use serde_json::Value as Json;

use crate::fill::{
    attempt, check_refusals, class_of, contracts, document, instance, json_of, model_subject,
    package_with, reachable, sc_system, source_memory, universe, v, Reached, PACKAGE,
};
use crate::model_settle_support::{envelope_at, protocol_anchor, request};
use crate::protocol_compensation::{pay_run, refund, REFUND};
pub(crate) use crate::protocol_role_support::{unit, EACH};
use crate::protocol_system::touch;

/// The checked protocol `name` of `graph` with the facts the checker keeps
/// beside it.
fn protocol_of<'g>(
    graph: &'g fsl_semantics::check::SourceCheckedGraph,
    name: &str,
) -> (
    &'g filament_checked::model::protocol::CheckedProtocol,
    &'g fsl_semantics::source::ProtocolFacts,
) {
    graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
        .find(|(protocol, _)| protocol.name() == name)
        .unwrap_or_else(|| panic!("the graph has a protocol named {name}"))
}

/// `activation on origin`.
pub(crate) const ORIGIN: &str = "on origin";

/// A role `r` with `max` live instances and `lifetime`.
pub(crate) fn role(max: u64, lifetime: &str) -> String {
    format!("role r each M::Cell from cells max {max} lifetime {lifetime};")
}

/// An `event Work` taken `by r`.
const WORK: &str = "event Work by r as (worked: Boolean) { worked };";

/// What this file holds next to the shared world.
pub(crate) struct RoleExtra {
    body: String,
    keys: Vec<&'static str>,
}

/// The unit's world: cells `keys`, each starting at `v = start` for every
/// `start`, one initial snapshot per start.
pub(crate) type World = crate::shared_world::World<RoleExtra>;

impl World {
    pub(crate) fn new(body: &str, keys: &[&'static str], starts: &[i64]) -> Self {
        Self::with_profiles("", body, keys, starts)
    }

    /// [`Self::new`] with the further header `profiles` lines.
    fn with_profiles(profiles: &str, body: &str, keys: &[&'static str], starts: &[i64]) -> Self {
        Self::with_profiles_mode(profiles, body, keys, starts, CheckMode::Linked)
    }

    fn with_profiles_mode(
        profiles: &str,
        body: &str,
        keys: &[&'static str],
        starts: &[i64],
        mode: CheckMode,
    ) -> Self {
        let mut documents = crate::fill::documents();
        let initial = starts
            .iter()
            .enumerate()
            .map(|(index, start)| {
                let objects: Vec<(&str, i64)> = keys.iter().map(|key| (*key, *start)).collect();
                documents.start(&format!("s{index}"), &objects)
            })
            .collect();
        Self {
            package: Arc::new(crate::fill::package_with_mode(profiles, body, mode)),
            documents,
            initial,
            extra: RoleExtra {
                body: body.to_owned(),
                keys: keys.to_vec(),
            },
        }
    }

    fn with_kernel_functions(body: &str, keys: &[&'static str], starts: &[i64]) -> Self {
        Self::with_profiles_mode("", body, keys, starts, CheckMode::Kernel)
    }

    /// The subject of protocol `R` with `k` bound to `c`.
    pub(crate) fn subject(&self) -> ProtocolSubject<'_> {
        ProtocolSubject {
            model: model_subject(
                &self.package,
                &self.documents,
                self.initial.clone(),
                &self.extra.keys,
            ),
            protocol: "R".to_owned(),
            over: crate::fill::instance("c"),
            roles: vec![RoleBinding {
                role: "w".to_owned(),
                model: PACKAGE.to_owned(),
            }],
            capacities: Vec::new(),
            memory: source_memory(&self.package, "R"),
        }
    }
}

impl World {
    /// The unit's one claim as an item, its atom read by `letters`.
    fn claim<'a>(&'a self, letters: &'a dyn ModelLetters) -> ModelCheckItem<'a> {
        ModelCheckItem::Clause {
            clause: self.package.checked().temporal_clauses()[0].clause(),
            letters,
        }
    }

    /// EN-1 over `item` with the search horizon `max_depth` and the
    /// instance bound `max_live_instances`.
    fn check(
        &self,
        item: ModelCheckItem<'_>,
        max_depth: Option<usize>,
        max_live_instances: Option<u64>,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        self.check_with_workers(item, max_depth, max_live_instances, 1)
    }

    /// [`Self::check`] with the requested bounded expansion worker count.
    fn check_with_workers(
        &self,
        item: ModelCheckItem<'_>,
        max_depth: Option<usize>,
        max_live_instances: Option<u64>,
        workers: usize,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        let subject = self.subject();
        let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(
            subject
                .model
                .simulation
                .source_package()
                .expect("a source-route subject"),
        );
        check_protocol(
            ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers,
                temporal_clock_selections: &temporal_clock_selections,
                subject,
                item,
                constraint: None,
                max_depth,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the protocol subject checks")
    }

    /// FR-127's record of `outcome` over `item`, its counterexample
    /// replayed by FR-217 under the same instance bound.
    fn settle(
        &self,
        item: ModelCheckItem<'_>,
        outcome: ModelCheckOutcome<ProtocolTransition>,
        max_live_instances: Option<u64>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ModelCheckRecord<ProtocolTransition> {
        let selections = crate::fill::tcb_01_event_position_selection(&self.package);
        let node = &self.package.checked().temporal_clauses()[0];
        let occurrence = OccurrenceKey::new(node.identity().clone(), node.claim().clone());
        let replay = crate::model_settle_support::source_trace_data(
            &self.package,
            crate::fill::unit_text_with(crate::fill::PROTOCOL_PROFILE_P, &self.extra.body)
                .as_bytes(),
            node.identity().clone(),
            occurrence,
            &[],
        );
        let root = TestRoot::new();
        let mut exec = root.exec();
        settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &fsl_analyze::model_check::protocol_certificate_request(
                    self.subject(),
                    &exec,
                    &selections,
                    item,
                    None,
                    None,
                    max_live_instances,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package"),
                clocks: fsl_replay::SettlementClockSelection::Configured(selections.clone()),
                replay: Ok(replay),
            },
            output_owner,
            &mut exec,
        )
        .expect("the fixture native construction succeeds")
    }

    /// EN-1's deadlock-freedom outcome over protocol `R`.
    fn deadlock(&self) -> ModelCheckOutcome<ProtocolTransition> {
        self.deadlock_with_fingerprint(None)
    }

    fn deadlock_with_fingerprint(
        &self,
        fingerprint: Option<FingerprintOptions>,
    ) -> ModelCheckOutcome<ProtocolTransition> {
        check_protocol(
            ProtocolCheckRequest {
                fingerprint,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: self.subject(),
                item: ModelCheckItem::DeadlockFreedom,
                constraint: None,
                max_depth: None,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the deadlock-freedom item checks")
    }

    /// FR-217 replay and FR-127 settlement for the deadlock-freedom item.
    fn settle_deadlock(
        &self,
        outcome: ModelCheckOutcome<ProtocolTransition>,
        output_owner: &mut fsl_foundation::budget::OutputAdmission,
    ) -> ModelCheckRecord<ProtocolTransition> {
        let subject = self.subject();
        let (node, occurrence) = protocol_anchor(&self.package, "R");
        let unit = crate::fill::unit_text_with(crate::fill::PROTOCOL_PROFILE, &self.extra.body);
        let replay = crate::model_settle_support::source_trace_data(
            &self.package,
            unit.as_bytes(),
            node,
            occurrence,
            &[],
        );
        let root = TestRoot::new();
        let mut exec = root.exec();
        settle_protocol_check(
            outcome,
            fsl_replay::ProtocolSettlementRequest {
                limits: &ModelCheckLimits::default(),
                certificate: &fsl_analyze::model_check::protocol_certificate_request(
                    subject,
                    &exec,
                    &[],
                    ModelCheckItem::DeadlockFreedom,
                    None,
                    None,
                    None,
                    None,
                )
                .expect("the protocol certificate route remains bounded")
                .expect("the protocol item names its package"),
                clocks: fsl_replay::SettlementClockSelection::RetainedNative,
                replay: Ok(replay),
            },
            output_owner,
            &mut exec,
        )
        .expect("the fixture native construction succeeds")
    }

    /// FR-217's replay of `payload`, a counterexample to the claim.
    fn replay(
        &self,
        payload: TemporalCounterexample<ProtocolTransition>,
        max_live_instances: Option<u64>,
    ) -> Result<ModelTraceReplayResult, ReplayRefusal> {
        let unit = crate::fill::unit_text_with(crate::fill::PROTOCOL_PROFILE_P, &self.extra.body)
            .into_bytes();
        let node = &self.package.checked().temporal_clauses()[0];
        let clause_node = node.identity().clone();
        let occurrence = OccurrenceKey::new(clause_node.clone(), node.claim().clone());
        let subject = self.subject();
        crate::model_intake_support::replay_protocol_trace(
            request(
                &self.package,
                &[],
                &document(),
                self.documents.snapshots.iter(),
                &unit,
            ),
            &ProtocolTraceSubject {
                model: ModelTraceSubject {
                    timed: None,
                    initial: self.initial.clone(),
                    universes: universe(&self.extra.keys),
                    expansion: ExpansionLimits {
                        max_candidates: 1_000_000,
                    },
                    stutter_closure: false,
                },
                protocol: "R".to_owned(),
                over: instance("c"),
                roles: subject.roles,
                capacities: Vec::new(),
                memory: subject.memory,
                max_store_buffer: None,
                max_messages: None,
                max_live_instances,
            },
            &envelope_at(payload, clause_node, occurrence),
            None,
            ReplayLimits::default(),
        )
    }
}

type System<'a> = ProtocolSystem<'a, Sc>;

fn kinds(reached: &[Reached], at: usize) -> Vec<StepKind> {
    reached[at]
        .steps
        .iter()
        .map(|(step, _)| step.kind())
        .collect()
}

fn identity(system: &System<'_>, step: &ProtocolTransition) -> Json {
    json_of(&system.transition_key(step).expect("an identity"))
}

/// The cell a reference names, by its key.
fn named(reference: &Json) -> String {
    reference["identity"]
        .as_str()
        .expect("an identity")
        .to_owned()
}

/// The cells the `kind` steps of `reached[at]` name as their `object`.
fn objects(
    system: &System<'_>,
    reached: &[Reached],
    at: usize,
    kind: StepKind,
) -> BTreeSet<String> {
    reached[at]
        .steps
        .iter()
        .filter(|(step, _)| step.kind() == kind)
        .map(|(step, _)| named(&identity(system, step)["object"]))
        .collect()
}

/// The instance (an object reference) each step of `reached[at]` is taken
/// by, with repeats.
fn actors(system: &System<'_>, reached: &[Reached], at: usize) -> Vec<String> {
    reached[at]
        .steps
        .iter()
        .filter_map(|(step, _)| {
            let identity = identity(system, step);
            identity.get("actor").map(named)
        })
        .collect()
}

/// The state the `kind` step naming `object` reaches from `reached[at]`.
fn after(
    system: &System<'_>,
    reached: &[Reached],
    at: usize,
    kind: StepKind,
    object: &str,
) -> usize {
    let found: Vec<usize> = reached[at]
        .steps
        .iter()
        .filter(|(step, _)| {
            step.kind() == kind && named(&identity(system, step)["object"]) == object
        })
        .map(|(_, next)| *next)
        .collect();
    assert_eq!(found.len(), 1, "one {kind:?} of {object} from {at}");
    found[0]
}

/// The status of each instance of role `r` in the key of `state`, by the
/// cell's key.
pub(crate) fn statuses(system: &System<'_>, state: &Reached) -> BTreeMap<String, String> {
    let root_context = TestRoot::new();
    let exec = root_context.exec();
    let (bytes, _) = SubjectSystem::state_key(system, &state.state, &exec).expect("a key");
    let key = json_of(&bytes);
    key["roles"]["entries"]
        .as_array()
        .expect("a map")
        .iter()
        .filter(|entry| entry["key"]["role"] == "r")
        .flat_map(|entry| entry["value"]["entries"].as_array().expect("a map").clone())
        .map(|entry| {
            (
                named(&entry["key"]),
                entry["value"]["value"]
                    .as_str()
                    .expect("a status")
                    .to_owned(),
            )
        })
        .collect()
}

/// FR-208-AC-1 (TC-653): a role `r each M::Cell max 1 lifetime until(p)`
/// over the cells `{c, d}`, with `p` true once the instance's cell has
/// worked (`inc`): both spawns are enabled initially; after one, no spawn is
/// enabled until `retire`; `retire` is enabled exactly where `p` holds; after
/// it the other cell's spawn is enabled and the retired cell's never is
/// again, and the retired cell stays in `roles`.
#[trace("TC-653", "FR-208-AC-1")]
#[test]
fn a_retired_role_instance_is_never_spawned_again() {
    let run = "sequence Main { attempt Work by r on M::Cell::inc contracts [IncPre, IncPost] \
               as (worked: Boolean) { true }; }";
    let world = World::new(
        &unit(ORIGIN, &role(1, "until(r.v >= 1)"), "", run),
        &["c", "d"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);

    assert_eq!(kinds(&reached, 0), [StepKind::Spawn, StepKind::Spawn]);
    assert_eq!(
        objects(&system, &reached, 0, StepKind::Spawn),
        BTreeSet::from(["c".to_owned(), "d".to_owned()])
    );
    let spawned = after(&system, &reached, 0, StepKind::Spawn, "c");
    assert!(!kinds(&reached, spawned).contains(&StepKind::Spawn));
    assert!(!kinds(&reached, spawned).contains(&StepKind::Retire));
    assert_eq!(
        statuses(&system, &reached[spawned]),
        BTreeMap::from([("c".to_owned(), "live".to_owned())])
    );

    let mut respawned = false;
    let mut followed = false;
    for (at, state) in reached.iter().enumerate() {
        // `retire` is enabled exactly where `p` holds, and the state it
        // reaches holds that instance retired with a `spawn` enabled for
        // exactly the cells not spawned yet.
        for object in objects(&system, &reached, at, StepKind::Retire) {
            assert!(v(state.state.model(), &object) >= 1, "state {at}");
            let next = after(&system, &reached, at, StepKind::Retire, &object);
            let known = statuses(&system, &reached[next]);
            assert_eq!(known.get(&object).map(String::as_str), Some("retired"));
            let unspawned: BTreeSet<String> = ["c", "d"]
                .into_iter()
                .filter(|cell| !known.contains_key(*cell))
                .map(str::to_owned)
                .collect();
            assert_eq!(
                objects(&system, &reached, next, StepKind::Spawn),
                unspawned,
                "state {next} after retiring {object}"
            );
            followed |= !unspawned.is_empty();
        }
        for (object, status) in statuses(&system, state) {
            let live = status == "live";
            let held = v(state.state.model(), &object) >= 1;
            if live && held {
                assert!(
                    objects(&system, &reached, at, StepKind::Retire).contains(&object),
                    "state {at}: {object} has worked"
                );
            }
            if status == "retired" {
                assert!(
                    !objects(&system, &reached, at, StepKind::Spawn).contains(&object),
                    "state {at}: {object} is spawned again"
                );
                respawned |= !objects(&system, &reached, at, StepKind::Spawn).is_empty();
            }
        }
    }
    assert!(
        respawned && followed,
        "the other cell is spawned after the first retires"
    );
}

/// FR-208-AC-2 (TC-653): with `max 2`, spawning `c` then `d` and `d` then
/// `c` reach one state, and with both live the `Work` event gives two steps
/// whose identities name `c` and `d`.
#[trace("TC-653", "FR-208-AC-2")]
#[test]
fn spawn_order_is_no_part_of_the_key_and_each_live_instance_acts() {
    let world = World::new(
        &unit(
            ORIGIN,
            &role(2, "workflow"),
            "",
            &format!("sequence Main {{ {WORK} }}"),
        ),
        &["c", "d"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);

    let c_then_d = {
        let c = after(&system, &reached, 0, StepKind::Spawn, "c");
        after(&system, &reached, c, StepKind::Spawn, "d")
    };
    let d_then_c = {
        let d = after(&system, &reached, 0, StepKind::Spawn, "d");
        after(&system, &reached, d, StepKind::Spawn, "c")
    };
    assert_eq!(c_then_d, d_then_c);
    assert_eq!(
        kinds(&reached, c_then_d),
        [StepKind::Event, StepKind::Event]
    );
    let mut acting = actors(&system, &reached, c_then_d);
    acting.sort();
    assert_eq!(acting, ["c", "d"]);
}

/// FR-208-AC-3 (TC-653): with lifetime `workflow`, every live instance
/// retires in the `finish` step, which removes the protocol instance with its
/// role instances; with lifetime `scope` an instance retires in the step
/// after which no running thread can reach a node `by r`, and no `retire`
/// step exists.
#[trace("TC-653", "FR-208-AC-3")]
#[test]
fn workflow_and_scope_lifetimes_retire_in_the_step_that_ends_them() {
    let run = format!("sequence Main {{ {WORK} }}");
    let workflow = World::new(&unit(ORIGIN, &role(1, "workflow"), "", &run), &["c"], &[0]);
    let subject = workflow.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let worked = (0..reached.len())
        .find(|at| kinds(&reached, *at).contains(&StepKind::Finish))
        .expect("a state that can finish");
    assert_eq!(
        statuses(&system, &reached[worked]),
        BTreeMap::from([("c".to_owned(), "live".to_owned())])
    );
    let finished = reached[worked]
        .steps
        .iter()
        .find(|(step, _)| step.kind() == StepKind::Finish)
        .map(|(_, next)| *next)
        .expect("a finish step");
    assert!(!reached[finished].state.has_live_instance());
    assert!(statuses(&system, &reached[finished]).is_empty());
    assert!(reached.iter().all(|state| {
        state
            .steps
            .iter()
            .all(|(step, _)| step.kind() != StepKind::Retire)
    }));

    let scoped = World::new(&unit(ORIGIN, &role(1, "scope"), "", &run), &["c"], &[0]);
    let subject = scoped.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert!(reached.iter().all(|state| {
        state
            .steps
            .iter()
            .all(|(step, _)| step.kind() != StepKind::Retire)
    }));
    let spawned = after(&system, &reached, 0, StepKind::Spawn, "c");
    assert_eq!(
        statuses(&system, &reached[spawned]),
        BTreeMap::from([("c".to_owned(), "live".to_owned())])
    );
    let event = reached[spawned]
        .steps
        .iter()
        .find(|(step, _)| step.kind() == StepKind::Event)
        .map(|(_, next)| *next)
        .expect("the Work event");
    assert_eq!(
        statuses(&system, &reached[event]),
        BTreeMap::from([("c".to_owned(), "retired".to_owned())])
    );
}

/// The root thread of instance 0.
fn root() -> ThreadPath {
    ThreadPath::root(0)
}

/// Part of FR-211-AC-5 (TC-656), the role part at an `event`: a node owned
/// by a replicated role whose every object is retired, so that it has no
/// live instance and no `spawn` is enabled, deadlocks with the thread
/// `NoRoleInstance{r}`; where a `spawn` is enabled the thread has no such
/// cause and the state is not terminal.
#[test]
fn a_node_owned_by_a_role_with_no_instance_waits_with_no_role_instance() {
    let world = World::new(
        &unit(
            ORIGIN,
            &role(1, "until(r.v >= 0)"),
            "",
            &format!("sequence Main {{ {WORK} }}"),
        ),
        &["c"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);

    let terminal: Vec<usize> = (0..reached.len())
        .filter(|at| reached[*at].steps.is_empty() && reached[*at].state.has_live_instance())
        .collect();
    assert_eq!(terminal.len(), 1);
    let blocked = SubjectSystem::blocked(
        &system,
        &reached[terminal[0]].state,
        &[],
        &mut TestRoot::new().exec(),
    )
    .expect("the blocked threads");
    assert_eq!(
        blocked,
        [BlockedThread {
            path: root(),
            rest_point: RestPoint {
                kind: RestKind::Node,
                node: Some("Main/Work".to_owned()),
            },
            cause: WaitCause::NoRoleInstance {
                role: "r".to_owned()
            },
        }]
    );
    assert_eq!(
        class_of(&system, &reached[terminal[0]].state),
        TerminalClass::Deadlocked
    );

    // At the initial state `spawn` is enabled: no `NoRoleInstance`.
    let initial =
        SubjectSystem::blocked(&system, &reached[0].state, &[], &mut TestRoot::new().exec())
            .expect("blocked");
    assert!(initial
        .iter()
        .all(|thread| !matches!(thread.cause, WaitCause::NoRoleInstance { .. })));
    assert_eq!(
        class_of(&system, &reached[0].state),
        TerminalClass::NotTerminal
    );
}

/// Part of FR-211-AC-5 (TC-656), the role part for a `receive`: a `receive`
/// owned by a replicated role (its channel's `to` role) whose every object
/// is retired gives `NoRoleInstance{r}` and not `Constraint`, `HeadBlocked`
/// or `EmptyQueue`, although its send's entry is queued.
#[test]
fn a_receive_owned_by_a_role_with_no_instance_gives_no_role_instance() {
    let channel = "channel ch from w to r carries Boolean ordering unordered \
                   delivery exactly-once-premise capacity 1 overflow block;";
    let run = "parallel Both { branch s send Tx via ch as (tx: Boolean) { tx }; \
               branch q receive Rx via ch of s::Tx as (rx: Boolean) { true }; } join all [s, q];";
    let world = World::new(
        &unit(ORIGIN, &role(1, "until(r.v >= 0)"), channel, run),
        &["c"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(
        deadlocked_at(&system, &reached, "Both/q/Rx"),
        [no_role_instance()]
    );
}

/// `NoRoleInstance{r}`.
fn no_role_instance() -> WaitCause {
    WaitCause::NoRoleInstance {
        role: "r".to_owned(),
    }
}

/// The causes of the threads resting at the node `node` in the deadlocked
/// states of `reached`, those with a live instance and no step.
fn deadlocked_at(system: &System<'_>, reached: &[Reached], node: &str) -> Vec<WaitCause> {
    reached
        .iter()
        .filter(|state| state.steps.is_empty() && state.state.has_live_instance())
        .flat_map(|state| {
            SubjectSystem::blocked(system, &state.state, &[], &mut TestRoot::new().exec())
                .expect("the blocked threads")
        })
        .filter(|thread| thread.rest_point.node.as_deref() == Some(node))
        .map(|thread| thread.cause)
        .collect()
}

/// A world whose role `r` retires its only instance at once, so that `run`
/// finds `r` with no live instance and no `spawn` enabled.
fn retired_role_world(members: &str, run: &str) -> World {
    World::new(
        &unit(ORIGIN, &role(1, "until(r.v >= 0)"), members, run),
        &["c"],
        &[0],
    )
}

/// Part of FR-211-AC-5 (TC-656), the role part at an `attempt` and at a
/// `send`: a node owned by a replicated role with every object retired
/// deadlocks with `NoRoleInstance{r}`, a `send` owned by its channel's
/// `from` role too. This is not FR-208-AC-5's empty-universe case: the
/// world has one object, spawned and retired at once, because `over` needs a
/// cell and the role's universe is the cells.
#[trace("TC-653")]
#[test]
fn an_attempt_and_a_send_owned_by_a_role_with_no_instance_give_no_role_instance() {
    let attempt = retired_role_world(
        "",
        "sequence Main { attempt Work by r on M::Cell::inc contracts [IncPre, IncPost] \
         as (worked: Boolean) { true }; }",
    );
    let subject = attempt.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(
        deadlocked_at(&system, &reached, "Main/Work"),
        [no_role_instance()]
    );

    let channel = "channel ch from r to w carries Boolean ordering unordered \
                   delivery exactly-once-premise capacity 1 overflow block;";
    let send = retired_role_world(
        channel,
        "sequence Main { send Tx via ch as (tx: Boolean) { tx }; }",
    );
    let subject = send.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert_eq!(
        deadlocked_at(&system, &reached, "Main/Tx"),
        [no_role_instance()]
    );
}

/// Part of FR-211-AC-5 (TC-656), the role part for a `receive` of a send
/// node with nothing queued: the send never happens (its branch is stuck at
/// a `bump` whose precondition is false), and the `receive` owned by a role
/// with every object retired gives `NoRoleInstance{r}` and not
/// `EmptyQueue`.
#[test]
fn a_receive_with_nothing_queued_owned_by_a_role_with_no_instance_gives_no_role_instance() {
    let channel = "channel ch from w to r carries Boolean ordering unordered \
                   delivery exactly-once-premise capacity 1 overflow block;";
    let run = "parallel Both { branch s sequence S { attempt Stuck by w on M::Cell::bump \
               contracts [StuckPre] as (st: Boolean) { true }; \
               send Tx via ch as (tx: Boolean) { tx }; } \
               branch q receive Rx via ch of s::S::Tx as (rx: Boolean) { true }; } \
               join all [s, q];";
    let world = retired_role_world(channel, run);
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert!(reached.iter().all(|state| {
        state
            .steps
            .iter()
            .all(|(step, _)| step.kind() != StepKind::Send)
    }));
    assert_eq!(
        deadlocked_at(&system, &reached, "Both/q/Rx"),
        [no_role_instance()]
    );
}

/// ADR-027 §7.1's `Pay` with its template `Refund` taken `by r` and the
/// replicated role `r` of `lifetime`.
fn pay_by_role(lifetime: &str) -> String {
    let body = contracts("self.v = 0")
        + REFUND
        + &format!(
            "protocol R using p over (k: M::Cell) on origin {{\n\
             role w on M::Cell;\n\
             {}\n\
             {}\n\
             run {}\n\
             finish Done as (d: Boolean) {{ d }};\n\
             }}\n",
            role(1, lifetime),
            refund("Main::Paid", "dec", 1, "false", "never", "true")
                .replace("by w on", "by r on")
                .replace(" using v clock", " using t0 clock"),
            pay_run("")
        );
    body
}

/// The compensation thread of `R::Refund` with ordinal 0.
fn refund_thread() -> ThreadPath {
    ThreadPath::compensation(0, "R::Refund", 0)
}

/// FR-211-AC-5 (TC-656): retiring the last instance prevents a refund
/// attempt from dispatching, while the compensation thread can expire.
#[trace("TC-656", "FR-211-AC-5")]
#[test]
fn a_compensation_attempt_owned_by_a_role_with_no_instance_can_expire() {
    let world = World::new(&pay_by_role("until(r.v >= 0)"), &["c"], &[0]);
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let retired = reached
        .iter()
        .find(|state| {
            statuses(&system, state)
                .get("c")
                .is_some_and(|status| status == "retired")
                && system
                    .threads(&state.state)
                    .expect("threads")
                    .iter()
                    .any(|thread| thread.path == refund_thread())
        })
        .expect("the refund is active after the only role instance retires");
    let [(expiration, next)] = retired.steps.as_slice() else {
        panic!("one expiration, got {:?}", retired.steps);
    };
    assert_eq!(expiration.thread(), Some(&refund_thread()));
    assert_eq!(expiration.kind(), StepKind::CExpire);
    assert!(expiration.actor().is_none());
    assert_eq!(kinds(&reached, *next), [StepKind::Finish]);
}

/// ADR-027 RR-4: a `scope` role owning only the template's compensation
/// attempt stays live while the template can still compensate, so the
/// compensation thread finds an instance and attempts, and no state waits
/// with `NoRoleInstance`.
#[test]
fn a_scope_role_stays_live_for_the_compensation_attempt_it_owns() {
    let world = World::new(&pay_by_role("scope"), &["c"], &[0]);
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    for kind in [StepKind::CAttempt, StepKind::CFail, StepKind::CTimeout] {
        let dispatch = reached
            .iter()
            .flat_map(|state| &state.steps)
            .map(|(step, _)| step)
            .find(|step| step.kind() == kind)
            .unwrap_or_else(|| panic!("{kind:?} dispatches while the scope role is live"));
        assert_eq!(
            dispatch.actor().expect("the dispatch has an actor").role,
            "r"
        );
    }
    for state in reached
        .iter()
        .filter(|state| state.steps.is_empty() && state.state.has_live_instance())
    {
        let blocked =
            SubjectSystem::blocked(&system, &state.state, &[], &mut TestRoot::new().exec())
                .expect("blocked");
        assert!(blocked
            .iter()
            .all(|thread| thread.cause != no_role_instance()));
    }
}

/// An `on each` unit whose body is one attempt of `bump`, never enabled.
fn stuck() -> String {
    unit(
        EACH,
        "",
        "",
        "sequence Main { attempt Stuck by w on M::Cell::bump contracts [StuckPre] \
         as (stuck: Boolean) { true }; }",
    )
}

/// FR-205-AC-4 (TC-650), the `on each` half: an `on each` protocol's initial
/// protocol state, one per initial snapshot, holds no instance, and
/// `activate` is its only step.
#[trace("TC-650", "FR-205-AC-4")]
#[test]
fn an_on_each_protocol_starts_with_no_instance() {
    let world = World::new(&stuck(), &["c"], &[0, 1]);
    let subject = world.subject();
    let system = sc_system(&subject);
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle");
    assert_eq!(initial.len(), 2);
    let root_context = TestRoot::new();
    let exec = root_context.exec();
    for state in &initial {
        assert!(!state.has_live_instance());
        let (bytes, _) = SubjectSystem::state_key(&system, state, &exec).expect("a key");
        let key = json_of(&bytes);
        assert!(key["control"]["entries"]
            .as_array()
            .expect("a map")
            .is_empty());
    }
    let reached = reachable(&system);
    assert!(kinds(&reached, 0)
        .iter()
        .all(|kind| *kind == StepKind::Activate));
    let started = reached[0].steps[0].1;
    assert!(reached[started].state.has_live_instance());
    assert_eq!(
        system
            .threads(&reached[started].state)
            .expect("threads")
            .iter()
            .map(|view| view.path.clone())
            .collect::<Vec<_>>(),
        [root()]
    );
}

/// FR-211-AC-4 (TC-656): an `on each` protocol whose one attempt has a
/// precondition false in every state, with no `terminal` member and
/// `max_live_instances` 2: the state with one live instance, where only
/// `activate` is enabled, is a deadlock with blocked thread `(0)` at the
/// attempt, cause `Precondition`; the state with two live instances is
/// instance-limited and no deadlock; the initial state is no deadlock. The
/// protocol-route deadlock refutation also preserves its exact post-state key
/// when the retained index uses fingerprints (FR-126-AC-33).
#[trace("TC-656", "FR-211-AC-4", "FR-126-AC-33")]
#[test]
fn an_on_each_state_that_can_only_activate_is_a_deadlock() {
    let world = World::new(&stuck(), &["c"], &[0]);
    let subject = world.subject();
    let system = sc_system(&subject).with_max_live_instances(2);
    let reached = reachable(&system);
    assert_eq!(reached.len(), 3);
    let class = |at: usize| class_of(&system, &reached[at].state);

    assert_eq!(class(0), TerminalClass::NotTerminal);
    let one = reached[0].steps[0].1;
    assert!(kinds(&reached, one)
        .iter()
        .all(|kind| *kind == StepKind::Activate));
    assert_eq!(class(one), TerminalClass::Deadlocked);
    assert_eq!(
        SubjectSystem::blocked(
            &system,
            &reached[one].state,
            &[],
            &mut TestRoot::new().exec()
        )
        .expect("blocked"),
        [BlockedThread {
            path: root(),
            rest_point: RestPoint {
                kind: RestKind::Node,
                node: Some("Main/Stuck".to_owned()),
            },
            cause: WaitCause::Precondition {
                clause: "StuckPre".to_owned()
            },
        }]
    );

    let two = reached[one].steps[0].1;
    assert!(reached[two].steps.is_empty());
    assert!(system
        .instance_limited(&reached[two].state, &mut TestRoot::new().exec())
        .expect("limited"));
    assert!(!system
        .instance_limited(&reached[one].state, &mut TestRoot::new().exec())
        .expect("limited"));
    assert_eq!(class(two), TerminalClass::NotTerminal);

    let fingerprint = FingerprintOptions {
        bits: FingerprintBits::Bits64,
        seed: FingerprintSeed::from_hex(&"ef".repeat(32)).expect("valid seed"),
    };
    let exact = world.deadlock();
    let fingerprinted = world.deadlock_with_fingerprint(Some(fingerprint));
    let post_state_keys = |outcome: &ModelCheckOutcome<ProtocolTransition>| {
        let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the stuck protocol must refute deadlock freedom: {outcome:?}");
        };
        counterexample
            .prefix
            .iter()
            .map(|step| step.post_state.as_bytes().to_vec())
            .collect::<Vec<_>>()
    };
    let exact_keys = post_state_keys(&exact);
    let fingerprinted_keys = post_state_keys(&fingerprinted);
    assert_eq!(fingerprinted_keys, exact_keys);
    assert!(!fingerprinted_keys.is_empty());
}

/// FR-209-AC-3 (TC-654): with `max_live_instances` 2, after two `activate`
/// steps the instances hold ordinals 0 and 1; once instance 0 finishes and
/// is removed, the next `activate` creates ordinal 0. An instance-limited
/// state is not reported as a deadlock. The activation guard and the
/// activation binder are read: only the trigger `0` activates, and
/// the attempt's constraint reads the binder.
#[trace("TC-654", "FR-209-AC-3")]
#[test]
fn an_instance_takes_the_smallest_free_ordinal_and_the_bound_is_no_deadlock() {
    let run = "sequence Main { attempt T by w on M::Cell::touch contracts [TouchPre] \
               as (t: Boolean) { x = 0 }; }";
    let world = World::new(
        &unit("on each (x: M::Level) when (x = 0)", "", "", run),
        &["c"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject).with_max_live_instances(2);
    let reached = reachable(&system);
    let live = |at: usize| -> Vec<u64> {
        system
            .threads(&reached[at].state)
            .expect("threads")
            .iter()
            .map(|view| view.path.instance)
            .collect()
    };
    let activate = |at: usize| -> usize {
        let found: Vec<usize> = reached[at]
            .steps
            .iter()
            .filter(|(step, _)| step.kind() == StepKind::Activate)
            .map(|(_, next)| *next)
            .collect();
        assert_eq!(found.len(), 1, "one activate from {at}");
        found[0]
    };

    assert_eq!(kinds(&reached, 0), [StepKind::Activate]);
    let first = activate(0);
    assert_eq!(live(first), [0]);
    let second = activate(first);
    assert_eq!(live(second), [0, 1]);
    assert!(!kinds(&reached, second).contains(&StepKind::Activate));
    assert!(system
        .instance_limited(&reached[second].state, &mut TestRoot::new().exec())
        .expect("limited"));

    // Instance 0 touches and finishes; the next activation takes ordinal 0.
    let mut at = second;
    for kind in [StepKind::Attempt, StepKind::Finish] {
        at = reached[at]
            .steps
            .iter()
            .find(|(step, _)| {
                step.kind() == kind && step.thread().is_some_and(|thread| thread.instance == 0)
            })
            .map(|(_, next)| *next)
            .unwrap_or_else(|| panic!("{kind:?} of instance 0 from {at}"));
    }
    assert_eq!(live(at), [1]);
    let refilled = activate(at);
    assert_eq!(live(refilled), [0, 1]);
    assert!(reached.iter().all(|state| {
        !system
            .instance_limited(&state.state, &mut TestRoot::new().exec())
            .expect("limited")
            || class_of(&system, &state.state) == TerminalClass::NotTerminal
    }));
}

/// FR-216-AC-5 (TC-661), the role and `pinst` parts: a step `by` a
/// replicated role reads `role(r)`, `spawn` reads and writes it, `activate`
/// reads and writes `pinst`; a step `by` the role is visible to an atom that
/// reads its position's anchor and names the role, and invisible to one
/// naming another role.
#[trace("TC-661", "FR-216-AC-5")]
#[test]
fn role_and_activation_steps_have_role_and_instance_footprints() {
    let world = World::new(
        &unit(
            ORIGIN,
            &role(2, "workflow"),
            "",
            &format!("sequence Main {{ {WORK} }}"),
        ),
        &["c", "d"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let role_location = Location::Protocol(ProtocolLocation::Role {
        instance: 0,
        role: "r".to_owned(),
    });

    let (spawn, _) = &reached[0].steps[0];
    let spawning = system
        .footprint(&reached[0].state, spawn, &mut TestRoot::new().exec())
        .expect("a footprint");
    assert!(spawning.reads.contains(&role_location));
    assert!(spawning.writes.contains(&role_location));

    let both = {
        let c = after(&system, &reached, 0, StepKind::Spawn, "c");
        after(&system, &reached, c, StepKind::Spawn, "d")
    };
    let (event, _) = reached[both]
        .steps
        .iter()
        .find(|(step, _)| step.kind() == StepKind::Event)
        .expect("an event by r");
    let acting = system
        .footprint(&reached[both].state, event, &mut TestRoot::new().exec())
        .expect("a footprint");
    assert!(acting.enabling.contains(&role_location));
    assert!(!acting.writes.contains(&role_location));
    let naming = |role: &str| ClaimReads {
        locations: BTreeSet::new(),
        anchors: BTreeSet::from([AnchorName::Role(role.to_owned())]),
    };
    assert!(visible(event, &acting, &naming("r")));
    assert!(!visible(event, &acting, &naming("q")));
    assert!(visible(spawn, &spawning, &naming("r")));

    let each = World::new(&stuck(), &["c"], &[0]);
    let subject = each.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let (activate, _) = &reached[0].steps[0];
    let activating = system
        .footprint(&reached[0].state, activate, &mut TestRoot::new().exec())
        .expect("a footprint");
    let live = Location::Protocol(ProtocolLocation::LiveInstances);
    assert!(activating.reads.contains(&live) && activating.writes.contains(&live));
    assert!(activating
        .writes
        .contains(&Location::Protocol(ProtocolLocation::Control(root()))));
}

/// The claim `always holds(condition)` over `k: M::Cell`.
fn claim(condition: &str) -> String {
    format!(
        "temporal Bound using t0 over (k: M::Cell) clock \"model-steps\" on origin \
         {{ always holds({condition}) }}\n"
    )
}

/// The one atom of a claim, as the predicate `holds` of the bound cell's `v`.
struct CellV {
    holds: fn(i64) -> bool,
}

impl ModelLetters for CellV {
    crate::units::unguarded!();

    fn reads(
        &self,
        _atom: FormulaNodeId,
        _ctx: &fsl_eval::context::EvalContext<'_>,
    ) -> crate::units::Reads {
        crate::units::unread()
    }

    fn atom(
        &self,
        _atom: FormulaNodeId,
        instance: &ModelInstance,
        state: &ModelSimState,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, AtomStop> {
        Ok(if (self.holds)(v(state, &instance.key)) {
            AtomReading::True
        } else {
            AtomReading::False
        })
    }
}

/// FR-126-AC-20: protocol temporal checks return the same literal result as
/// the coordinator's worker count changes, including the liveness path.
#[trace("TC-1417", "FR-126-AC-20")]
#[test]
fn protocol_liveness_worker_modes_preserve_the_result() {
    let run = format!(
        "sequence Main {{ {} }}",
        crate::protocol_system::touch("Work")
    );
    let body = unit(ORIGIN, "", "", &run)
        + "temporal WorkerClaim using t0 over (k: M::Cell) clock \"model-steps\" on origin { always true }\n";
    let world = World::new(&body, &["c"], &[0]);
    let letters = CellV { holds: |_| true };
    let item = world.claim(&letters);
    let mut expected = None;
    for workers in [1, 2, 4, 64] {
        let outcome = world.check_with_workers(item, None, None, workers);
        assert!(
            matches!(outcome, ModelCheckOutcome::Holds { .. }),
            "workers={workers}: {outcome:?}"
        );
        if let Some(expected) = &expected {
            crate::protocol_counted_steps::assert_protocol_holds_fields(&outcome, expected);
        } else {
            expected = Some(outcome);
        }
    }
}

/// TC-3303 exercises the protocol liveness SCC path with a source-backed
/// checked package, which supplies the temporal source forms required by
/// liveness classification.
#[trace("TC-3303")]
#[test]
fn source_backed_protocol_liveness_reaches_the_scc_decision() {
    let run = format!(
        "sequence Main {{ {} }}",
        attempt("T", "setTwo", "TwoPre, TwoPost", "t", "true")
    );
    let claim = "temporal Live using t0 over (k: M::Cell) clock \"model-steps\" \
                 on origin { always eventually holds(k.v = 2) }\n";
    let world = World::new(&(unit(ORIGIN, "", "", &run) + claim), &["c"], &[0]);
    let letters = CellV {
        holds: |value| value == 2,
    };
    let item = world.claim(&letters);

    assert!(world.subject().model.simulation.source_package().is_some());
    assert!(matches!(
        world.check(item, None, None),
        ModelCheckOutcome::Holds { .. }
    ));
}

/// FR-255-AC-42: retained protocol successors include their memory component
/// and the owned protocol instance map, beyond the canonical state key.
#[trace("FR-255-AC-42")]
#[test]
fn protocol_successor_retained_bytes_include_component_and_instances() {
    use fsl_eval::simulation::protocol::{ProtocolState, Tso, TsoComponent};

    let run = format!(
        "sequence Main {{ {} }}",
        crate::protocol_system::touch("Work")
    );
    let body = unit(ORIGIN, "", "", &run)
        + "temporal WorkerClaim using t0 over (k: M::Cell) clock \"model-steps\" on origin { always true }\n";
    let world = World::new(&body, &["c"], &[0]);
    let subject = world.subject();
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the model admits");
    let system = ProtocolSystem::new(model, &subject, Tso::default(), &mut TestRoot::new().exec())
        .expect("the protocol builds");
    let state = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the protocol's initial state builds")
        .into_iter()
        .next()
        .expect("the protocol has an initial state");

    assert!(state.has_live_instance());
    let inline = std::mem::size_of::<ProtocolState<Tso>>()
        .saturating_add(std::mem::size_of::<TsoComponent>());
    assert!(
        state
            .retained_bytes(system.memory(), fixture_bounds(), fixture_storage())
            .expect("retained protocol state fits")
            > inline
    );
}

/// `activation on each` over the four trigger values of `M::Level`, with the
/// guard `when`.
fn each_when(when: &str) -> String {
    format!("on each (x: M::Level) when ({when})")
}

/// FR-209-AC-1 (TC-654): an `on each` protocol whose body is one
/// always-enabled attempt, with the claim `always holds(k.v <= 3)`: with
/// `max_live_instances` 1 the run settles V-6 `InstanceBoundReached` with
/// the bound 1 and at least one instance-limited state, with 2 it settles
/// V-6 with the bound 2, and with the field unset the record states the
/// default 3, reached. Every record states the bound used and that it was
/// reached. The default is 3: no state of an unset run holds a fourth
/// instance, and a state of three is instance-limited.
#[trace("TC-654", "FR-209-AC-1")]
#[test]
fn the_instance_bound_settles_v6_naming_max_live_instances_and_defaults_to_three() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!("sequence Main {{ {} }}", touch("T"));
    let world = World::new(
        &(unit(EACH, "", "", &run) + &claim("k.v <= 3")),
        &["c"],
        &[0],
    );
    let letters = CellV { holds: |v| v <= 3 };
    let item = world.claim(&letters);
    assert_eq!(InstanceBound::MEMBER, "max_live_instances");
    for (requested, bound) in [(Some(1), 1), (Some(2), 2), (None, 3)] {
        let outcome = world.check(item, None, requested);
        let ModelCheckOutcome::Undecided {
            cause:
                UndecidedCause::InstanceBoundReached {
                    bound: used,
                    states,
                },
            stats,
        } = &outcome
        else {
            panic!("{requested:?}: {outcome:?}");
        };
        assert_eq!(used.value, bound);
        assert!(*states >= 1);
        assert_eq!(stats.instance_limited, *states);
        let used = *used;
        let states = *states;
        let record = world.settle(item, outcome, requested, &mut output_owner);
        assert!(matches!(record.value().native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::InstanceBoundReached {
                bound: actual_bound, states: actual_states,
            }) if *actual_bound == used && *actual_states == states
        ));
        assert_eq!(record.label(), ResultLabel::Inconclusive);
        assert_eq!(
            record.instance_bound(),
            Some(StatedInstanceBound {
                bound: used,
                reached: true,
            })
        );
        assert_eq!(record.memory_bound(), None);
    }

    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let live = |at: usize| -> usize {
        system
            .threads(&reached[at].state)
            .expect("threads")
            .iter()
            .map(|view| view.path.instance)
            .collect::<BTreeSet<_>>()
            .len()
    };
    assert_eq!((0..reached.len()).map(live).max(), Some(3));
    assert!((0..reached.len()).any(|at| {
        live(at) == 3
            && system
                .instance_limited(&reached[at].state, &mut TestRoot::new().exec())
                .expect("limited")
    }));
}

/// FR-209-AC-2 (TC-654): the same protocol with the guard `false` has no
/// `activate` step, settles V-1 `proved`, and its record states
/// `max_live_instances` 3, not reached. With the guard back at `true`, the
/// claim `always holds(k.v = 0)` and `max_live_instances` 1 the run settles
/// V-4 `refuted`, with the counterexample `activate`, `attempt`.
#[trace("TC-654", "FR-209-AC-2")]
#[test]
fn a_run_with_no_activation_proves_and_a_counterexample_is_real_under_any_bound() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!("sequence Main {{ {} }}", touch("T"));
    let never = World::new(
        &(unit(&each_when("false"), "", "", &run) + &claim("k.v <= 3")),
        &["c"],
        &[0],
    );
    let letters = CellV { holds: |v| v <= 3 };
    let item = never.claim(&letters);
    let subject = never.subject();
    let system = sc_system(&subject);
    assert!(reachable(&system).iter().all(|state| {
        state
            .steps
            .iter()
            .all(|(step, _)| step.kind() != StepKind::Activate)
    }));
    let outcome = never.check(item, None, None);
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let record = never.settle(item, outcome, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
    assert_eq!(
        record.instance_bound(),
        Some(StatedInstanceBound {
            bound: InstanceBound { value: 3 },
            reached: false,
        })
    );

    let bump = "sequence Main { attempt A by w on M::Cell::inc contracts [IncPre, IncPost] \
                as (a: Boolean) { true }; }";
    let always = World::new(
        &(unit(&each_when("true"), "", "", bump) + &claim("k.v = 0")),
        &["c"],
        &[0],
    );
    let letters = CellV { holds: |v| v == 0 };
    let item = always.claim(&letters);
    let outcome = always.check(item, None, Some(1));
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    let kinds: Vec<StepKind> = counterexample
        .prefix
        .iter()
        .map(|step| step.transition.kind())
        .collect();
    assert_eq!(kinds, [StepKind::Activate, StepKind::Attempt]);
    let record = always.settle(item, outcome, Some(1), &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted);
    assert_eq!(
        record.instance_bound(),
        Some(StatedInstanceBound {
            bound: InstanceBound { value: 1 },
            reached: true,
        })
    );
}

/// Part of FR-209-AC-4 (TC-654): a run where the instance bound limited a
/// state and the `max_depth` horizon also applies settles
/// `InstanceBoundReached` and not `BoundReached`, and a horizon that cuts
/// before any state is instance-limited still settles `BoundReached`. The
/// memory bound settles before the instance bound in `weak_memory.rs`.
#[test]
fn the_instance_bound_settles_before_the_horizon() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!("sequence Main {{ {} }}", touch("T"));
    let world = World::new(
        &(unit(EACH, "", "", &run) + &claim("k.v <= 3")),
        &["c"],
        &[0],
    );
    let letters = CellV { holds: |v| v <= 3 };
    let item = world.claim(&letters);
    let horizon = world.check(item, Some(2), Some(1));
    assert!(
        matches!(
            horizon,
            ModelCheckOutcome::Undecided {
                cause: UndecidedCause::InstanceBoundReached { .. },
                ..
            }
        ),
        "{horizon:?}"
    );
    let record = world.settle(item, horizon, Some(1), &mut output_owner);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Inconclusive(InconclusiveCause::InstanceBoundReached { .. })
    ));
    let shallow = world.check(item, Some(1), None);
    assert!(
        matches!(shallow, ModelCheckOutcome::BoundReached { .. }),
        "{shallow:?}"
    );
}

/// ADR-027 AE-4 (TC-654): an instance-limited state with no expanded
/// successor is no terminal state. FR-211-AC-4's stuck unit keeps `v` at 0,
/// so the bounded claim `always[0, 5] holds(k.v = 0)` holds on every real
/// behaviour; the default bound 3 leaves the state of three instances
/// unexpanded, and the run settles V-6 `InstanceBoundReached` rather than
/// closing that state with every atom false and refuting the claim.
#[test]
fn an_instance_limited_state_with_no_successor_is_not_closed_as_terminal() {
    let bounded = "temporal Bound using tb over (k: M::Cell) clock \"model-steps\" on origin \
                   { always[0, 5] holds(k.v = 0) }\n";
    let world = World::new(&(stuck() + bounded), &["c"], &[0]);
    let letters = CellV { holds: |v| v == 0 };
    let item = world.claim(&letters);
    let outcome = world.check(item, None, None);
    let ModelCheckOutcome::Undecided {
        cause: UndecidedCause::InstanceBoundReached { bound, states },
        ..
    } = &outcome
    else {
        panic!("{outcome:?}");
    };
    assert_eq!(bound.value, 3);
    assert!(*states >= 1);
}

/// FR-209-AC-5 (TC-654): liveness over an `on each` protocol explores the
/// bounded graph and returns the instance-bound cause when no fair lasso is
/// found.
#[trace("TC-654", "FR-209-AC-5")]
#[test]
fn liveness_over_on_each_settles_instance_bound_after_no_fair_lasso() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!(
        "sequence Main {{ {} }}",
        attempt("T", "setTwo", "TwoPre, TwoPost", "t", "true")
    );
    let claim = "temporal Live using t0 over (k: M::Cell) clock \"model-steps\" \
                 on origin { always eventually holds(k.v = 2) }\n";
    let world = World::new(&(unit(EACH, "", "", &run) + claim), &["c"], &[0]);
    let letters = CellV { holds: |v| v == 2 };
    let item = world.claim(&letters);

    for bound in [1, 2] {
        let outcome = world.check(item, None, Some(bound));
        let ModelCheckOutcome::Undecided {
            cause:
                UndecidedCause::InstanceBoundReached {
                    bound: used,
                    states,
                },
            stats,
        } = &outcome
        else {
            panic!("bound {bound}: {outcome:?}");
        };
        assert_eq!(used.value, bound);
        assert!(*states > 0);
        assert_eq!(stats.instance_limited, *states);
        let used = *used;
        let states = *states;
        let record = world.settle(item, outcome, Some(bound), &mut output_owner);
        assert!(matches!(record.value().native_value(),
            TerminalValue::Inconclusive(InconclusiveCause::InstanceBoundReached {
                bound: actual_bound, states: actual_states,
            }) if *actual_bound == used && *actual_states == states
        ));
        assert_eq!(
            record.instance_bound(),
            Some(StatedInstanceBound {
                bound: used,
                reached: true,
            })
        );
    }
}

/// FR-209-AC-6 (TC-654): a fair lasso through an instance-limited state is a
/// real counterexample even though the enabled activation is not expanded.
#[trace("TC-654", "FR-209-AC-6")]
#[test]
fn a_fair_liveness_lasso_may_pass_through_an_instance_limited_state() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!(
        "sequence Main {{ {} }}",
        attempt("T", "set", "SetPost", "t", "true")
    );
    let claim = "temporal Live using t0 over (k: M::Cell) clock \"model-steps\" \
                 on origin { always eventually holds(k.v = 0) }\n";
    let world = World::new(&(unit(EACH, "", "", &run) + claim), &["c"], &[0]);
    let letters = CellV { holds: |v| v == 0 };
    let item = world.claim(&letters);
    let outcome = world.check(item, None, Some(1));
    let ModelCheckOutcome::Violated {
        counterexample,
        stats,
    } = &outcome
    else {
        panic!("{outcome:?}");
    };
    let lasso = counterexample
        .lasso
        .as_ref()
        .expect("liveness counterexample");
    let loop_kinds: Vec<_> = counterexample.prefix[lasso.entry..]
        .iter()
        .map(|step| step.transition.kind())
        .collect();
    assert!(loop_kinds.contains(&StepKind::Activate), "{loop_kinds:?}");
    assert!(loop_kinds.contains(&StepKind::Attempt), "{loop_kinds:?}");
    assert!(loop_kinds.contains(&StepKind::Finish), "{loop_kinds:?}");
    assert!(stats.instance_limited > 0);
    let record = world.settle(item, outcome, Some(1), &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted);
    assert_eq!(
        record.instance_bound(),
        Some(StatedInstanceBound {
            bound: InstanceBound { value: 1 },
            reached: true,
        })
    );
}

/// FR-209-AC-7 (TC-654): an infinite repeat of an enabled self-loop remains
/// fair at an instance-limited state even though `activate` is unexpanded.
/// FR-126-AC-26: liveness refuses before settling the crossing protocol root.
#[trace("TC-521", "FR-126-AC-26")]
#[test]
fn liveness_refuses_before_settling_the_crossing_protocol_root() {
    // Keep this fixture free of equality expressions: the state limit is
    // about lazy initial protocol roots, while equality metadata is unrelated
    // to the path and can make the checked package depend on emitter details.
    let body = "protocol R using p over (k: M::Cell) on origin {\n\
                role w on M::Cell;\n\
                run sequence Main { }\n\
                finish Done as (d: Boolean) { true };\n\
                }\n\
                temporal Live using t0 over (k: M::Cell) clock \"model-steps\" on origin { always eventually holds(k.v < 1) }\n";
    let world = World::new(body, &["c"], &[0, 1, 2, 3]);
    let letters = CellV { holds: |v| v == 0 };
    let item = world.claim(&letters);
    let subject = world.subject();
    let temporal_clock_selections = Vec::new();
    let mut limits = ModelCheckLimits::default();
    limits.limits.max_states = 1;
    let outcome = check_protocol(
        ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            temporal_clock_selections: &temporal_clock_selections,
            subject,
            item,
            constraint: None,
            max_depth: None,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: None,
            limits,
            ignore_memory_constraints: false,
            workers: 1,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the liveness item checks");

    assert!(
        matches!(
            outcome,
            ModelCheckOutcome::Stopped {
                cause: IncompleteCause::ResourceExhausted,
                limit: Some(fsl_replay::ReachedLimit {
                    limit: ModelCheckLimit::MaxStates,
                    value: 1,
                }),
                ..
            }
        ),
        "{outcome:?}"
    );
    assert_eq!(outcome.stats().constructed_protocol_initial_states, 1);
}

/// FR-209-AC-7 (TC-654): an infinite repeat of an enabled self-loop remains
/// fair at an instance-limited state even though `activate` is unexpanded.
#[trace("TC-654", "FR-209-AC-7")]
#[test]
fn an_on_each_repeat_self_loop_is_fair_at_the_instance_bound() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let run = format!(
        "repeat Loop by w visible () while {{ true }} {}",
        attempt("T", "set", "SetPost", "t", "true")
    );
    let claim = "temporal Live using t0 over (k: M::Cell) clock \"model-steps\" \
                 on origin { always eventually holds(k.v = 0) }\n";
    let world = World::new(&(unit(EACH, "", "", &run) + claim), &["c"], &[0]);
    let letters = CellV { holds: |v| v == 0 };
    let item = world.claim(&letters);
    let outcome = world.check(item, None, Some(1));
    let ModelCheckOutcome::Violated {
        counterexample,
        stats,
    } = &outcome
    else {
        panic!("{outcome:?}");
    };
    let lasso = counterexample
        .lasso
        .as_ref()
        .expect("liveness counterexample");
    assert_eq!(lasso.entry, counterexample.prefix.len() - 1);
    assert_eq!(
        counterexample.prefix[lasso.entry].transition.kind(),
        StepKind::Attempt
    );
    assert!(stats.instance_limited > 0);
    let record = world.settle(item, outcome, Some(1), &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted);
}

/// FR-212 (TC-657): an authored `each` fairness member over a node a
/// replicated role owns resolves to its attempt node and emits the typed
/// target through S4.
#[test]
fn an_each_fairness_member_over_a_role_owned_node_emits_as_over_any_node() {
    let run = "sequence Main { attempt Work by r on M::Cell::inc contracts [IncPre, IncPost] \
               as (worked: Boolean) { true }; }";
    let claim = "temporal Live using t0 over (k: M::Cell) clock \"model-steps\" \
                 on origin { fair weak each R::Work; eventually holds(k.v = 1) }\n";
    let body = unit(ORIGIN, &role(1, "workflow"), "", run) + claim;
    let checked = package_with(crate::fill::PROTOCOL_PROFILE_P, &body);
    let clause = checked.checked().temporal_clauses()[0].clause();
    assert!(matches!(
        clause
            .protocol_fairness()
            .first()
            .map(|constraint| constraint.target()),
        Some(filament_checked::model::protocol::CheckedProtocolTarget::AttemptNode { .. })
    ));
}

/// The state the `kind` step of protocol instance `instance` naming `object`
/// reaches from `reached[at]`.
fn after_in(
    system: &System<'_>,
    reached: &[Reached],
    at: usize,
    kind: StepKind,
    object: &str,
    instance: &str,
) -> usize {
    let found: Vec<usize> = reached[at]
        .steps
        .iter()
        .filter(|(step, _)| {
            let identity = identity(system, step);
            step.kind() == kind
                && named(&identity["object"]) == object
                && identity["instance"] == instance
        })
        .map(|(_, next)| *next)
        .collect();
    assert_eq!(found.len(), 1, "one {kind:?} of {object} in {instance}");
    found[0]
}

/// FR-208-AC-4 (TC-653): under `activation on each` with protocol instances
/// 0 and 1 live and `spawn` enabled for `c` in each, the two `spawn(r, c)`
/// steps have different identities that differ in the instance ordinal and
/// hold no `thread` member; so do the two `retire(r, c)` steps.
#[trace("TC-653", "FR-208-AC-4")]
#[test]
fn spawn_and_retire_identities_carry_the_protocol_instance() {
    let run = "sequence Main { attempt T by w on M::Cell::touch contracts [TouchPre] \
               as (t: Boolean) { x = 0 }; }";
    let world = World::new(
        &unit(
            "on each (x: M::Level) when (x = 0)",
            &role(1, "until(r.v >= 0)"),
            "",
            run,
        ),
        &["c"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject).with_max_live_instances(2);
    let reached = reachable(&system);
    let activate = |at: usize| -> usize {
        reached[at]
            .steps
            .iter()
            .find(|(step, _)| step.kind() == StepKind::Activate)
            .map(|(_, next)| *next)
            .expect("an activate")
    };
    let both = activate(activate(0));

    let identities = |at: usize, kind: StepKind| -> Vec<Json> {
        reached[at]
            .steps
            .iter()
            .filter(|(step, _)| step.kind() == kind)
            .map(|(step, _)| identity(&system, step))
            .collect()
    };
    let spawns = identities(both, StepKind::Spawn);
    assert_eq!(spawns.len(), 2);
    assert_ne!(spawns[0], spawns[1]);
    let mut ordinals: Vec<&Json> = spawns.iter().map(|spawn| &spawn["instance"]).collect();
    ordinals.sort_by_key(|ordinal| ordinal.as_str().map(str::to_owned));
    assert_eq!(ordinals, ["0", "1"]);
    assert!(spawns.iter().all(|spawn| spawn.get("thread").is_none()));
    assert!(spawns.iter().all(|spawn| spawn.get("node").is_none()));

    let spawned = after_in(&system, &reached, both, StepKind::Spawn, "c", "0");
    let spawned = after_in(&system, &reached, spawned, StepKind::Spawn, "c", "1");
    let retires = identities(spawned, StepKind::Retire);
    assert_eq!(retires.len(), 2);
    assert_ne!(retires[0], retires[1]);
    let mut ordinals: Vec<&Json> = retires.iter().map(|retire| &retire["instance"]).collect();
    ordinals.sort_by_key(|ordinal| ordinal.as_str().map(str::to_owned));
    assert_eq!(ordinals, ["0", "1"]);
    assert!(retires.iter().all(|retire| retire.get("thread").is_none()));
}

/// FR-208-AC-5 (TC-653): a channel `from r to w` with `r` replicated, `max 2`
/// and two live instances gives two `send` steps naming `c` and `d`; a
/// channel `from w to r` gives two `receive` steps likewise.
#[trace("TC-653", "FR-208-AC-5")]
#[test]
fn a_send_and_a_receive_owned_by_a_replicated_role_are_taken_by_each_instance() {
    let world_of = |channel: &str| {
        let run = "parallel Both { branch s send Tx via ch as (tx: Boolean) { tx }; \
                   branch q receive Rx via ch of s::Tx as (rx: Boolean) { true }; } \
                   join all [s, q];";
        World::new(
            &unit(ORIGIN, &role(2, "workflow"), channel, run),
            &["c", "d"],
            &[0],
        )
    };
    let first = |reached: &[Reached], at: usize, kind: StepKind| {
        reached[at]
            .steps
            .iter()
            .find(|(step, _)| step.kind() == kind)
            .map(|(_, next)| *next)
            .unwrap_or_else(|| panic!("a {kind:?} from {at}"))
    };
    // Both cells spawned, then the `parallel` forked.
    let forked = |system: &System<'_>, reached: &[Reached]| {
        let c = after(system, reached, 0, StepKind::Spawn, "c");
        let both = after(system, reached, c, StepKind::Spawn, "d");
        first(reached, both, StepKind::Fork)
    };
    let actors_of = |system: &System<'_>, reached: &[Reached], at: usize, kind: StepKind| {
        let mut named: Vec<String> = reached[at]
            .steps
            .iter()
            .filter(|(step, _)| step.kind() == kind)
            .filter_map(|(step, _)| identity(system, step).get("actor").map(named))
            .collect();
        named.sort();
        named
    };

    let sends = world_of(
        "channel ch from r to w carries Boolean ordering unordered \
         delivery exactly-once-premise capacity 1 overflow block;",
    );
    let subject = sends.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let at = forked(&system, &reached);
    assert_eq!(actors_of(&system, &reached, at, StepKind::Send), ["c", "d"]);

    let receives = world_of(
        "channel ch from w to r carries Boolean ordering unordered \
         delivery exactly-once-premise capacity 1 overflow block;",
    );
    let subject = receives.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    let at = forked(&system, &reached);
    let sent = first(&reached, at, StepKind::Send);
    assert_eq!(
        actors_of(&system, &reached, sent, StepKind::Receive),
        ["c", "d"]
    );
}

/// FR-209 "The bound" (TC-654, ADR-013 O-09, FSpec FR-428-AC-3): this test
/// cannot fail today. The request writer and `ItemObligation` take no
/// `max_live_instances`, so equality holds by their signatures; it pins the
/// spec for the day a protocol bound is passed to the writer. Two
/// protocol check requests that differ only in `max_live_instances` write
/// one item with one obligation identity through the request writer, because
/// the bound is a method bound outside the subject.
#[trace("TC-654")]
#[test]
fn requests_differing_only_in_max_live_instances_share_one_obligation_identity() {
    let run = format!("sequence Main {{ {} }}", touch("T"));
    let world = World::new(
        &(unit(EACH, "", "", &run) + &claim("k.v <= 3")),
        &["c"],
        &[0],
    );
    let letters = CellV { holds: |v| v <= 3 };
    let temporal_clock_selections = crate::fill::tcb_01_event_position_selection(&world.package);
    let request = |max_live_instances| ProtocolCheckRequest {
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        workers: 1,
        temporal_clock_selections: &temporal_clock_selections,
        subject: world.subject(),
        item: world.claim(&letters),
        constraint: None,
        max_depth: None,
        max_store_buffer: None,
        max_messages: None,
        max_live_instances,
        limits: ModelCheckLimits::default(),
        ignore_memory_constraints: false,
    };
    let [clause] = world.package.checked().temporal_clauses() else {
        panic!("one declared clause");
    };
    let obligation = |request: &ProtocolCheckRequest<'_>| ItemObligation {
        subject: SubjectIdentity::of(&request.subject.model, fixture_bounds(), fixture_storage())
            .expect("the subject identity fits"),
        kind: ObligationKind::Authored(node_occurrence(clause)),
        reductions: fsl_route::reductions::ObligationReductions::default(),
    };
    let requests = [request(Some(1)), request(Some(5)), request(None)];
    let root = TestRoot::new();
    let exec = root.exec();
    let contexts: Vec<_> = requests
        .iter()
        .map(|each| SubjectContext::new(&each.subject.model, &exec).expect("the package emits"))
        .collect();
    let mut written = ModelRequest::new();
    let mut indices = Vec::new();
    for context in &contexts {
        indices.push(
            context
                .author_clause(&mut written, clause)
                .expect("the clause has a record"),
        );
    }
    assert_eq!(indices[0], indices[1]);
    assert_eq!(indices[1], indices[2]);
    assert_eq!(written.items().len(), 1);
    assert_eq!(obligation(&requests[0]), obligation(&requests[1]));
    assert_eq!(obligation(&requests[1]), obligation(&requests[2]));
}

/// FR-208-AC-5 (TC-653), the empty-universe clause: a `send` from a
/// replicated role over the `Idle` objects, whose closed population `idles`
/// has an empty universe, has no `spawn` ever, and a thread at the `send`
/// waits with `NoRoleInstance{r}`. (`over` still binds the cell `c`.)
#[trace("TC-653", "FR-208-AC-5")]
#[test]
fn a_send_from_a_role_over_an_empty_universe_waits_with_no_role_instance() {
    let channel = "channel ch from r to w carries Boolean ordering unordered \
                   delivery exactly-once-premise capacity 1 overflow block;";
    let world = World::new(
        &unit(
            ORIGIN,
            "role r each M::Idle from idles max 1 lifetime workflow;",
            channel,
            "sequence Main { send Tx via ch as (tx: Boolean) { tx }; }",
        ),
        &["c"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject);
    let reached = reachable(&system);
    assert!(reached.iter().all(|state| {
        state
            .steps
            .iter()
            .all(|(step, _)| step.kind() != StepKind::Spawn)
    }));
    assert_eq!(
        deadlocked_at(&system, &reached, "Main/Tx"),
        [no_role_instance()]
    );
}

/// SR-1826002 FND-001 (FSpec FR-368-AC-20, FR-428): over an `on each`
/// protocol the caller's `max_live_instances` reaches both EN-1's run and
/// the certificate check through `derived_protocol_item`: the run is limited
/// at the caller's bound, which it reports, and the record states the
/// certificate check's bound, the same value; unset, both are EN-1's
/// default 3.
#[trace("FSpec-TC-431", "FSpec-FR-368-AC-20")]
#[test]
fn a_protocol_derived_items_max_live_instances_reaches_the_run_and_the_check() {
    use crate::derived_request_support::{items_of_kind, protocol_request_under, settled};
    use fsl_analyze::analyze::{analyze_items, derived_protocol_item, Engines, ProtocolItem};
    use fsl_route::deadlock::ProtocolTemporalItem;
    use fsl_route::request::{DerivedLimits, ItemKind};

    let body =
        unit(EACH, "", "", &format!("sequence Main {{ {} }}", touch("T"))) + &claim("k.v <= 3");
    // The protocol profile anchors the clause's derived items.
    let world = World::with_profiles(crate::litmus::PROTOCOL_PROFILE, &body, &["c"], &[0]);
    let subject = world.subject();
    let models: Vec<_> = subject
        .memory
        .parallels()
        .iter()
        .map(|resolved| (resolved.parallel.clone(), resolved.model))
        .collect();
    let graph = world.package.checker_record();
    let clause = node_occurrence(&graph.checked().temporal_clauses()[0]);
    let settle = |limits: &DerivedLimits| {
        let written = protocol_request_under(
            &[ProtocolTemporalItem {
                occurrence: &clause,
                subject: &subject.protocol,
                protocol: protocol_of(graph, "R").0,
                facts: protocol_of(graph, "R").1,
                models: &models,
                non_atomic_access: false,
            }],
            limits,
        );
        let [(derived, obligation)] = &items_of_kind(&written, ItemKind::DeadlockFreedom)[..]
        else {
            panic!("one deadlock-freedom item");
        };
        let temporal_clock_selections =
            crate::fill::tcb_01_event_position_selection(&world.package);
        let root = TestRoot::new();
        let exec = root.exec();
        let item = ProtocolItem {
            clocks: fsl_replay::SettlementClockSelection::Configured(
                temporal_clock_selections.clone(),
            ),
            request: ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &temporal_clock_selections,
                subject: world.subject(),
                item: ModelCheckItem::DeadlockFreedom,
                constraint: None,
                max_depth: Some(1),
                max_store_buffer: None,
                max_messages: None,
                max_live_instances: None,
                limits: ModelCheckLimits::default(),
                ignore_memory_constraints: false,
            },
            certificate: fsl_analyze::model_check::protocol_certificate_request(
                world.subject(),
                &exec,
                &temporal_clock_selections,
                ModelCheckItem::DeadlockFreedom,
                None,
                None,
                None,
                None,
            )
            .expect("the protocol certificate route remains bounded")
            .expect("the protocol item names its package"),
            engines: Default::default(),
            value: fsl_foundation::default_value_limits(),
            replay: Err(ReplayRefusal::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "test",
                    "stopped-replay-not-demanded",
                ),
            )),
        };
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().expect("the layer-A manifests register"),
            vec![derived_protocol_item(derived, obligation, item).expect("the run")],
            root.bounds().cancel(),
            &exec,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0)
    };
    for (limits, bound) in [
        (
            DerivedLimits::from_settings([("max_live_instances", 1)]).expect("a member"),
            1,
        ),
        (
            DerivedLimits::from_settings([("max_live_instances", 2)]).expect("a member"),
            2,
        ),
        (DerivedLimits::default(), 3),
    ] {
        let record = settle(&limits);
        let check = record.protocol_check.as_ref().expect("a protocol record");
        assert_eq!(
            check.instance_bound(),
            Some(StatedInstanceBound {
                bound: InstanceBound { value: bound },
                reached: true,
            }),
            "the certificate check's bound {bound}"
        );
        let (_, value) = settled(&record);
        let TerminalValue::Inconclusive(InconclusiveCause::InstanceBoundReached {
            bound: used,
            ..
        }) = value
        else {
            panic!("{bound}: {value:?}");
        };
        assert_eq!(used.value, bound, "the run's bound");
    }
}

/// The state the first step of `kind` from `reached[at]` reaches.
fn first_after(reached: &[Reached], at: usize, kind: StepKind) -> usize {
    reached[at]
        .steps
        .iter()
        .find(|(step, _)| step.kind() == kind)
        .map(|(_, next)| *next)
        .unwrap_or_else(|| panic!("a {kind:?} step from {at}"))
}

/// The state each `activate` step of `reached[0]` reaches, by the trigger
/// value its identity names.
fn activations(system: &System<'_>, reached: &[Reached]) -> BTreeMap<String, usize> {
    reached[0]
        .steps
        .iter()
        .filter(|(step, _)| step.kind() == StepKind::Activate)
        .map(|(step, next)| {
            let record = identity(system, step)["record"]["value"]
                .as_str()
                .expect("an integer trigger")
                .to_owned();
            (record, *next)
        })
        .collect()
}

/// `body` with the protocol `captures` written ahead of its roles, where the
/// grammar puts them.
pub(crate) fn with_captures(body: &str, captures: &str) -> String {
    body.replacen(
        "role w on M::Cell;",
        &format!("{captures}\nrole w on M::Cell;"),
        1,
    )
}

/// FR-209-AC-9 (TC-654): under `on each (x: M::Level)` the protocol's
/// captures `lower = x < 2`, `big = not lower` and `fresh = k.v = 0` are
/// evaluated in source order when the instance starts and then frozen: after
/// the attempt `inc` makes `k.v = 1`, `event E`, whose constraint is `big and
/// not lower and fresh`, is enabled for the triggers 2 and 3 and never for 0
/// and 1.
#[trace("TC-654", "FR-209-AC-9")]
#[test]
fn protocol_captures_are_evaluated_in_source_order_when_an_instance_starts_and_frozen() {
    let captures = "capture lower: Boolean = x < 2;\n\
                    capture big: Boolean = not lower;\n\
                    capture fresh: Boolean = k.v = 0;";
    let run = "sequence Main { \
               attempt T by w on M::Cell::inc contracts [IncPre, IncPost] \
               as (t: Boolean) { true }; \
               event E by w as (e: Boolean) { big and not lower and fresh }; }";
    let world = World::new(
        &with_captures(&unit(EACH, "", "", run), captures),
        &["c"],
        &[0],
    );
    let subject = world.subject();
    let system = sc_system(&subject).with_max_live_instances(1);
    let reached = reachable(&system);
    let started = activations(&system, &reached);
    assert_eq!(started.len(), 4);
    for (trigger, instance) in started {
        let attempted = first_after(&reached, instance, StepKind::Attempt);
        let enabled = kinds(&reached, attempted).contains(&StepKind::Event);
        assert_eq!(
            enabled,
            trigger == "2" || trigger == "3",
            "trigger {trigger}"
        );
    }
}

/// FR-207-AC-7 (TC-652): a template reads the protocol captures and, in its
/// registration captures, the activation binder: under `on each (x:
/// M::Level)` with the protocol capture `big = x > 1`, the registration
/// capture `seen = x > 2 and big`, the activation guard `f and big`, the
/// activation capture `armed = big` and the recovery predicate `seen and
/// armed`, the trigger 3 ends `recovered` with `seen` true, the trigger 2
/// ends `unrecovered` with `seen` false, and the trigger 1 never activates the
/// compensation.
#[trace("TC-652", "FR-207-AC-7")]
#[test]
fn a_template_reads_the_protocol_captures_and_the_activation_binder() {
    let template = "compensate Refund for Main::Paid as (fwd: M::Cell)\n\
         by w on M::Cell::dec using t0 clock \"c\" {\n\
         capture seen: Boolean = x > 2 and big;\n\
         activate first (f: Boolean) when { f and big } { capture armed: Boolean = big; }\n\
         within [0, 10];\n\
         attempts 1 of M::Attempt;\n\
         retry (e: M::Attempt, l: M::Attempt) { false };\n\
         commit never;\n\
         recover (r: M::Attempt) { seen and armed };\n\
         }";
    let run = format!(
        "sequence Main {{ {} {} event Fail by w as (failed: Boolean) {{ failed }}; }}",
        crate::protocol_compensation::CHARGE,
        crate::protocol_compensation::paid("Main::C"),
    );
    let body = contracts("self.v = 0")
        + REFUND
        + &format!(
            "protocol R using p over (k: M::Cell) {EACH} {{\n\
             capture big: Boolean = x > 1;\n\
             role w on M::Cell;\n\
             {template}\n\
             run {run}\n\
             finish Done as (d: Boolean) {{ true }};\n\
             }}\n"
        );
    let world = World::new(&body, &["c"], &[0]);
    let subject = world.subject();
    let system = sc_system(&subject).with_max_live_instances(1);
    let reached = reachable(&system);
    let registration = |at: usize| -> Option<(String, Json)> {
        let root = TestRoot::new();
        let exec = root.exec();
        let (bytes, _) =
            SubjectSystem::state_key(&system, &reached[at].state, &exec).expect("a key");
        let key = json_of(&bytes);
        key["control"]["entries"]
            .as_array()
            .expect("a map")
            .iter()
            .find(|entry| entry["key"]["type"] == "registration")
            .map(|entry| {
                (
                    entry["value"]["status"]
                        .as_str()
                        .expect("a status")
                        .to_owned(),
                    entry["value"]["captures"].clone(),
                )
            })
    };
    let seen = |captures: &Json| -> Json {
        captures["entries"]
            .as_array()
            .expect("a map")
            .iter()
            .find(|entry| entry["key"]["value"] == "seen")
            .map(|entry| entry["value"].clone())
            .expect("the registration capture seen")
    };
    let started = activations(&system, &reached);
    let run_to_fail = |trigger: &str| -> usize {
        let mut at = started[trigger];
        for kind in [StepKind::Attempt, StepKind::Event, StepKind::Event] {
            at = first_after(&reached, at, kind);
        }
        at
    };
    let finished = |trigger: &str| -> (String, Json) {
        let mut at = run_to_fail(trigger);
        at = first_after(&reached, at, StepKind::CAttempt);
        at = first_after(&reached, at, StepKind::CEnd);
        registration(at).expect("a registration")
    };

    let flag = |value: bool| serde_json::json!({"type": "boolean", "value": value});
    let (status, captures) = finished("3");
    assert_eq!(status, "recovered");
    assert_eq!(seen(&captures), flag(true));
    let (status, captures) = finished("2");
    assert_eq!(status, "unrecovered");
    assert_eq!(seen(&captures), flag(false));

    // Triggers 0 and 1 make `big` false, so the guard `f and big` is false:
    // along the whole run the registration stays `registered`, its `seen`
    // false, and no `cattempt` is ever enabled.
    for trigger in ["0", "1"] {
        let mut at = started[trigger];
        let mut states = vec![at];
        for kind in [
            StepKind::Attempt,
            StepKind::Event,
            StepKind::Event,
            StepKind::Finish,
        ] {
            at = first_after(&reached, at, kind);
            states.push(at);
        }
        let mut registered = 0;
        for state in states {
            assert!(
                !kinds(&reached, state).contains(&StepKind::CAttempt),
                "trigger {trigger}: no compensation thread"
            );
            if let Some((status, captures)) = registration(state) {
                assert_eq!(status, "registered", "trigger {trigger}");
                assert_eq!(seen(&captures), flag(false), "trigger {trigger}");
                registered += 1;
            }
        }
        assert!(
            registered >= 2,
            "trigger {trigger}: registered until finish"
        );
    }
}

/// A role whose `until` predicate reads the protocol capture `j` of type
/// `Reference<M::Cell>` checks, and `retire(r, o)` is enabled exactly where
/// the predicate holds. With `j = k` (the cell `c`) and the cells `{c, d}`
/// both at `v = 1`, only `c` retires; with the further clause `r.v >= 2`
/// nothing retires until the protocol's `inc` raises `c` to 2.
#[test]
fn a_retire_predicate_reads_a_protocol_capture() {
    let capture = "capture j: Reference<M::Cell> = k;";
    let retire_at = |threshold: u64, run: &str| -> Vec<(usize, BTreeSet<String>)> {
        let until = format!("until(r.v >= {threshold} and r = j)");
        let world = World::new(
            &with_captures(&unit(ORIGIN, &role(2, &until), "", run), capture),
            &["c", "d"],
            &[1],
        );
        let subject = world.subject();
        let system = sc_system(&subject);
        let reached = reachable(&system);
        let both = {
            let c = after(&system, &reached, 0, StepKind::Spawn, "c");
            after(&system, &reached, c, StepKind::Spawn, "d")
        };
        let mut found = vec![(both, objects(&system, &reached, both, StepKind::Retire))];
        if let Some(next) = reached[both]
            .steps
            .iter()
            .find(|(step, _)| step.kind() == StepKind::Attempt)
            .map(|(_, next)| *next)
        {
            found.push((next, objects(&system, &reached, next, StepKind::Retire)));
        }
        found
    };
    let work = "sequence Main { attempt Bump by w on M::Cell::inc contracts [IncPre, IncPost] \
                as (b: Boolean) { true }; }";
    assert_eq!(
        retire_at(1, work)[0].1,
        BTreeSet::from(["c".to_owned()]),
        "only the cell the capture names retires"
    );
    let gated = retire_at(2, work);
    assert!(gated[0].1.is_empty(), "r.v is 1 before the attempt");
    assert_eq!(
        gated[1].1,
        BTreeSet::from(["c".to_owned()]),
        "retires once r.v reaches 2"
    );
}

/// FR-208-AC-6 (TC-653 step 6) over the `test/fill` fixture, `Cell` and
/// `cells` in place of `Job` and `jobs`, and `r.v >= 2` in place of
/// `w.done`: the role predicate `r.v >= 2 and present(lookup<M::Cell>(M::cells,
/// j) absent empty)`, with `j` the protocol capture `k` of type
/// `Reference<M::Cell>`, checks. With both instances live, no `retire` is
/// enabled while `c.v` is 1, and after the attempt raises `c.v` to 2, with
/// `j` a member of `cells`, only `retire(r, c)` is; with the membership
/// negated no `retire` is enabled at either of those two states. Every state
/// here has `j` in `cells`: the fixture has no state without it. With
/// `M::absent` in place of `M::cells` the
/// unit refuses `missing_declaration`/`missing-name` at `absent`, naming the
/// role `r`.
#[trace("TC-653", "FR-208-AC-6")]
#[test]
fn a_retire_predicate_reads_a_named_population() {
    let capture = "capture j: Reference<M::Cell> = k;";
    let work = "sequence Main { attempt Bump by w on M::Cell::inc contracts [IncPre, IncPost] \
                as (b: Boolean) { true }; }";
    let unit_with = |membership: &str| {
        let until = format!("until(r.v >= 2 and {membership})");
        with_captures(&unit(ORIGIN, &role(2, &until), "", work), capture)
    };
    let member = "present(lookup<M::Cell>(M::cells, j) absent empty)";
    // The retiring objects at the state where both instances are live, and
    // after the attempt that raises `c` to 2.
    let retire_at = |membership: &str| -> (BTreeSet<String>, BTreeSet<String>) {
        let world = World::new(&unit_with(membership), &["c", "d"], &[1]);
        let subject = world.subject();
        let system = sc_system(&subject);
        let reached = reachable(&system);
        let both = {
            let c = after(&system, &reached, 0, StepKind::Spawn, "c");
            after(&system, &reached, c, StepKind::Spawn, "d")
        };
        let bumped = reached[both]
            .steps
            .iter()
            .find(|(step, _)| step.kind() == StepKind::Attempt)
            .map(|(_, next)| *next)
            .expect("the attempt is enabled");
        (
            objects(&system, &reached, both, StepKind::Retire),
            objects(&system, &reached, bumped, StepKind::Retire),
        )
    };
    let (before, raised) = retire_at(member);
    assert!(before.is_empty(), "c.v is 1 before the attempt");
    assert_eq!(
        raised,
        BTreeSet::from(["c".to_owned()]),
        "c retires once c.v is 2 and j is a member of cells"
    );
    let (before, raised) = retire_at(&format!("not {member}"));
    assert!(
        before.is_empty() && raised.is_empty(),
        "j is a member of cells, so its negation does not hold at either state"
    );

    let refusals = check_refusals(&unit_with(
        "present(lookup<M::Cell>(M::absent, j) absent empty)",
    ));
    let [(refusal, at)] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (Code::MissingDeclaration, Some("missing-name")),
        "{refusal:?}"
    );
    assert_eq!(at.as_deref(), Some("absent"), "located at `absent`");
    let CheckCause::MissingSegment { name, .. } = &*refusal.cause else {
        panic!("a missing population segment: {refusal:?}");
    };
    assert_eq!(name, "M::absent", "the refusal retains the name");
    let ExpressionOwner::TypeDeclaration { name: owner } = &refusal.location.origin else {
        panic!("located in the role's `until`: {refusal:?}");
    };
    assert_eq!(
        owner, "protocol R role r until",
        "the refusal retains the role"
    );
}

/// A protocol capture calls a Kernel-checked function whose `mod` divisor is
/// zero. Under `on each`, the requirement requires an undefined-evaluation violation
/// whose counterexample prefix contains the activation step.
#[trace("TC-654", "FR-209-AC-9")]
#[test]
fn an_undecided_protocol_capture_is_a_finding_on_each() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let kernel_function = "function q using v(x: Integer): Integer pure { 6 mod x }\n";
    let capture = "capture z: Boolean = q(0) >= 0;";
    let run = "sequence Main { attempt T by w on M::Cell::inc contracts [IncPre, IncPost] \
               as (t: Boolean) { true }; }";
    let body = with_captures(&unit(EACH, "", "", run), capture).replacen(
        "protocol R using p",
        &format!("{kernel_function}protocol R using p"),
        1,
    );
    let each = World::with_kernel_functions(&body, &["c"], &[0]);
    let subject = each.subject();
    let system = sc_system(&subject).with_max_live_instances(1);
    let reached = reachable(&system);
    let findings = reached
        .iter()
        .flat_map(|state| {
            system
                .successors(&state.state, &mut TestRoot::new().exec())
                .expect("expands")
                .findings
        })
        .collect::<Vec<_>>();
    assert!(
        findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::ProtocolExpressionUndetermined { node, .. } if node.ends_with("::z")
        )),
        "{findings:?}"
    );

    let outcome = each.deadlock();
    let record = each.settle_deadlock(outcome, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.execution(), Execution::Completed);
    assert_eq!(record.truth(), Truth::Violated);
    assert_ne!(record.label(), ResultLabel::Unsupported);
    let counterexample = record
        .into_counterexample()
        .expect("a replayed counterexample");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(|step| step.transition.kind())
            .collect::<Vec<_>>(),
        [StepKind::Activate],
        "{counterexample:?}"
    );
    let CounterexampleKind::UndefinedEvaluation(undefined) = counterexample.kind else {
        panic!("{counterexample:?}");
    };
    assert!(matches!(
        undefined.site.locus,
        UndefinedLocus::Protocol(ref node) if node.ends_with("::z")
    ));
}

/// FR-882-AC-2 (TC-2505): a choice guard that calls a Kernel-checked
/// function whose `mod` divisor is zero settles deadlock freedom as refuted:
/// `on origin` has an empty prefix and `on each` has only its activation.
#[trace("TC-2505", "FR-882-AC-2")]
#[test]
fn an_undecided_initial_choice_guard_is_a_finding_on_origin_and_each() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let kernel_function = "function q using v(x: Integer): Integer pure { 6 mod x }\n";
    let run = "sequence Main { choice Pick by w visible (q(c) = 0) { \
               case yes when { q(c) = 0 } sequence Zero { } \
               case no when { not (q(c) = 0) } sequence Other { } } }";
    let protocol = |activation: &str| {
        format!(
            "{}{kernel_function}protocol R using p over (k: M::Cell) {activation} {{ \
             capture c: Integer = 0; role w on M::Cell;\nrun {run}\n\
             finish Done as (d: Boolean) {{ true }}; }}",
            contracts("true"),
        )
    };
    let origin = World::with_kernel_functions(&protocol(ORIGIN), &["c"], &[0]);
    let subject = origin.subject();
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let system = ProtocolSystem::new(model, &subject, Sc, &mut TestRoot::new().exec())
        .unwrap_or_else(|refusal| panic!("the system is built: {refusal:?}"));
    let reached = reachable(&system);
    let findings = system
        .successors(&reached[0].state, &mut TestRoot::new().exec())
        .expect("expands")
        .findings;
    assert!(
        findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::ProtocolExpressionUndetermined { node, .. } if node.contains("Pick")
        )),
        "{findings:?}"
    );
    let outcome = origin.deadlock();
    let record = origin.settle_deadlock(outcome, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.execution(), Execution::Completed);
    assert_eq!(record.truth(), Truth::Violated);
    assert_ne!(record.label(), ResultLabel::Unsupported);
    let counterexample = record
        .into_counterexample()
        .expect("a replayed counterexample");
    assert!(counterexample.prefix.is_empty(), "{counterexample:?}");
    let CounterexampleKind::UndefinedEvaluation(undefined) = counterexample.kind else {
        panic!("{counterexample:?}");
    };
    assert!(matches!(
        undefined.site.locus,
        UndefinedLocus::Protocol(ref node) if node.contains("Pick")
    ));

    let each = World::with_kernel_functions(&protocol(EACH), &["c"], &[0]);
    let subject = each.subject();
    let system = sc_system(&subject).with_max_live_instances(1);
    let reached = reachable(&system);
    let findings = reached
        .iter()
        .flat_map(|state| {
            system
                .successors(&state.state, &mut TestRoot::new().exec())
                .expect("expands")
                .findings
        })
        .collect::<Vec<_>>();
    assert!(
        findings.iter().any(|finding| matches!(
            finding,
            ModelFinding::ProtocolExpressionUndetermined { node, .. } if node.contains("Pick")
        )),
        "{findings:?}"
    );
    let outcome = each.deadlock();
    let record = each.settle_deadlock(outcome, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted);
    assert!(matches!(
        record.value().native_value(),
        TerminalValue::Refuted
    ));
    assert_eq!(record.execution(), Execution::Completed);
    assert_eq!(record.truth(), Truth::Violated);
    assert_ne!(record.label(), ResultLabel::Unsupported);
    let counterexample = record
        .into_counterexample()
        .expect("a replayed counterexample");
    assert_eq!(
        counterexample
            .prefix
            .iter()
            .map(|step| step.transition.kind())
            .collect::<Vec<_>>(),
        [StepKind::Activate],
        "{counterexample:?}"
    );
    let CounterexampleKind::UndefinedEvaluation(undefined) = counterexample.kind else {
        panic!("{counterexample:?}");
    };
    assert!(matches!(
        undefined.site.locus,
        UndefinedLocus::Protocol(ref node) if node.contains("Pick")
    ));
}

/// TC-651 / FR-206-AC-3: protocol-expression findings stay undefined through
/// both temporal model-only routes: at the origin in the first phase, and
/// after activation in the dead-state walk behind an always-true monitor.
#[trace("TC-651", "FR-206-AC-3")]
#[test]
fn protocol_expression_undefined_keeps_its_locus_in_liveness_routes() {
    let kernel_function = "function q using v(x: Integer): Integer pure { 6 mod x }\n";
    let run = "sequence Main { choice Pick by w visible (q(c) = 0) { \
               case yes when { q(c) = 0 } sequence Zero { } \
               case no when { not (q(c) = 0) } sequence Other { } } }";
    let protocol = |activation: &str| {
        format!(
            "{}{}protocol R using p over (k: M::Cell) {activation} {{ \
             capture c: Integer = 0; role w on M::Cell;\nrun {run}\n\
             finish Done as (d: Boolean) {{ true }}; }}\n\
             temporal RouteClaim using t0 over (k: M::Cell) clock \"model-steps\" \
             on origin {{ always true }}\n",
            contracts("true"),
            kernel_function,
        )
    };
    let letters = CellV { holds: |_| true };

    let origin = World::with_kernel_functions(&protocol(ORIGIN), &["c"], &[0]);
    let origin_item = origin.claim(&letters);
    let origin_outcome = origin.check(origin_item, None, None);
    let origin_counterexample = match origin_outcome {
        ModelCheckOutcome::Violated { counterexample, .. } => counterexample,
        other => panic!("expected the first phase to refute: {other:?}"),
    };
    let CounterexampleKind::UndefinedEvaluation(undefined) = origin_counterexample.kind else {
        panic!("expected an undefined protocol finding: {origin_counterexample:?}");
    };
    assert!(matches!(
        undefined.site.locus,
        UndefinedLocus::Protocol(ref node) if node.contains("Pick")
    ));
    assert!(origin_counterexample.prefix.is_empty());

    let each = World::with_kernel_functions(&protocol(EACH), &["c"], &[0]);
    let each_item = each.claim(&letters);
    let each_outcome = each.check(each_item, None, None);
    let each_counterexample = match each_outcome {
        ModelCheckOutcome::Violated { counterexample, .. } => counterexample,
        other => panic!("expected the model-only dead-state walk to refute: {other:?}"),
    };
    let CounterexampleKind::UndefinedEvaluation(undefined) = each_counterexample.kind else {
        panic!("expected an undefined protocol finding: {each_counterexample:?}");
    };
    assert!(matches!(
        undefined.site.locus,
        UndefinedLocus::Protocol(ref node) if node.contains("Pick")
    ));
    assert_eq!(
        each_counterexample
            .prefix
            .iter()
            .map(|step| step.transition.kind())
            .collect::<Vec<_>>(),
        [StepKind::Activate]
    );
}

/// FR-882-AC-3 (TC-2506): an `over` input that is not an object reference
/// ranges over its type's finite domain, one `origin` instance per value.
#[trace("TC-2506", "FR-882-AC-3")]
#[test]
fn a_non_object_over_ranges_over_each_finite_value() {
    let run = "sequence Main { check Gate using v { k > 1 }; }";
    let text = unit(ORIGIN, "", "", run).replace("over (k: M::Cell)", "over (k: Int[0, 3])");
    let world = World::new(&text, &["c"], &[0]);
    let subject = world.subject();
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let system = ProtocolSystem::new(model, &subject, Sc, &mut TestRoot::new().exec())
        .unwrap_or_else(|refusal| panic!("the system is built: {refusal:?}"));
    assert_eq!(
        system
            .try_initial(&mut TestRoot::new().exec())
            .expect("initial states settle")
            .len(),
        4
    );
    let outcomes = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .iter()
        .map(|state| {
            let Value::Integer(value) = state.over() else {
                panic!("integer over value: {:?}", state.over());
            };
            let value = value
                .fixture_to_string()
                .parse::<i64>()
                .expect("the small bounded value fits i64");
            let blocked = system
                .successors(state, &mut TestRoot::new().exec())
                .expect("expands")
                .successors
                .is_empty();
            (value, blocked)
        })
        .collect::<Vec<_>>();
    assert_eq!(outcomes, [(0, true), (1, true), (2, false), (3, false)]);
    let first_blocked = outcomes
        .iter()
        .find(|(_, blocked)| *blocked)
        .expect("the guard blocks at least one over value");
    assert_eq!(first_blocked.0, 0, "the first counterexample is n = 0");

    let run = "sequence Main { check Gate using v { true }; }";
    let text = unit(ORIGIN, "", "", run).replace("over (k: M::Cell)", "over (k: Boolean)");
    let world = World::new(&text, &["c"], &[0]);
    let subject = world.subject();
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let system = ProtocolSystem::new(model, &subject, Sc, &mut TestRoot::new().exec())
        .unwrap_or_else(|refusal| panic!("the system is built: {refusal:?}"));
    assert_eq!(
        system
            .try_initial(&mut TestRoot::new().exec())
            .expect("initial states settle")
            .len(),
        2
    );
    let mut booleans = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .iter()
        .map(|state| {
            let Value::Boolean(value) = state.over() else {
                panic!("Boolean over value: {:?}", state.over());
            };
            *value
        })
        .collect::<Vec<_>>();
    booleans.sort_unstable();
    assert_eq!(booleans, [false, true]);
    assert!(system
        .try_initial(&mut TestRoot::new().exec())
        .expect("initial states settle")
        .iter()
        .all(|state| {
            !system
                .successors(state, &mut TestRoot::new().exec())
                .expect("expands")
                .successors
                .is_empty()
        }));
}

/// FR-882-AC-4 (TC-2506): a checked Boolean attempt binder is present while
/// a following check reads it.
#[trace("TC-2506", "FR-882-AC-4")]
#[test]
fn an_attempt_binder_is_bound() {
    let run = "sequence Main { attempt T by w on M::Cell::flag contracts [FlagPre, FlagPost] \
               as (t: Boolean) { true }; check Gate using v { t }; }";
    let text = unit(ORIGIN, "", "", run).replace(
        "post FlagPost using v on M::Cell::flag { self.v - pre(self.v) = 1 }",
        "post FlagPost using v on M::Cell::flag { self.v - pre(self.v) = 1 and result = true }",
    );
    let world = World::new(&text, &["c"], &[0]);
    let subject = world.subject();
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the subject admits");
    let system = ProtocolSystem::new(model, &subject, Sc, &mut TestRoot::new().exec())
        .unwrap_or_else(|refusal| panic!("the system is built: {refusal:?}"));
    let reached = reachable(&system);
    // Placement advances through the check immediately, so the binder has
    // already been consumed by the time a reached state is exposed.
    assert!(reached.iter().any(|state| {
        state.steps.iter().any(|(transition, _)| {
            transition.kind() == StepKind::Finish && transition.node() == Some("Done")
        })
    }));
    assert!(reached.iter().all(|state| {
        system
            .successors(&state.state, &mut TestRoot::new().exec())
            .expect("expands")
            .findings
            .iter()
            .all(|finding| {
                !matches!(
                    finding,
                    ModelFinding::ProtocolExpressionUndetermined { node, .. }
                        if node.rsplit('/').next() == Some("t")
                )
            })
    }));
}

/// FR-882-AC-4 (TC-2506): an attempt binder is bound to the attempt's
/// application record whatever its declared type, so the effect of an
/// attempt over a void operation, and of one whose binder type differs from
/// the operation's result type, enables and the run finishes (ADR-027 ST-1,
/// ST-2).
#[trace("TC-2506", "FR-882-AC-4")]
#[test]
fn an_effect_enables_whatever_the_binder_type() {
    for run in [
        // A void operation under a Boolean binder.
        "sequence Main { attempt T by w on M::Cell::bump contracts [BumpPost] \
         as (t: Boolean) { true }; effect Fx of T as (e: Boolean) { true }; }",
        // A Boolean-returning operation under an Integer binder.
        "sequence Main { attempt T by w on M::Cell::flag contracts [FlagPre, FlagPost] \
         as (t: Integer) { true }; effect Fx of T as (e: Boolean) { true }; }",
    ] {
        let world = World::new(&unit(ORIGIN, "", "", run), &["c"], &[0]);
        let subject = world.subject();
        let model = ModelSystem::new(
            subject.model.simulation.clone(),
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("the subject admits");
        let system = ProtocolSystem::new(model, &subject, Sc, &mut TestRoot::new().exec())
            .unwrap_or_else(|refusal| panic!("the system is built: {refusal:?}"));
        assert!(
            reachable(&system).iter().any(|state| {
                state.steps.iter().any(|(transition, _)| {
                    transition.kind() == StepKind::Finish && transition.node() == Some("Done")
                })
            }),
            "{run}: the effect enables and the run finishes"
        );
    }
}

/// FR-882-AC-7 (TC-2505): every remaining `Unsupported` variant has an
/// exercised, non-refusing counterpart for the supported path in its area.
#[trace("TC-2505", "FR-882-AC-7")]
#[test]
fn no_required_construct_settles_unsupported() {
    fn has_non_refusing_case(variant: Unsupported) -> bool {
        match variant {
            Unsupported::WeakMemory => {
                let run = "parallel Both { branch left sequence L { \
                            event Left by w as (left: Boolean) { true }; } \
                            branch right sequence R { \
                            event Right by w as (right: Boolean) { true }; } } \
                            join all [left, right];";
                let text = crate::litmus::contracts()
                    + &crate::litmus::protocol("SB", run)
                    + crate::litmus::NO_BOTH_ZERO;
                let case = crate::weak_memory_support::Case::new(&text);
                let selection = [crate::weak_memory_support::select(
                    "SB::Both",
                    MemoryModelName::Tso,
                )];
                let refused = case.system(&selection, Sc).err();
                assert!(matches!(
                    refused,
                    Some(ProtocolRefusal::Unsupported(Unsupported::WeakMemory))
                ));
                case.system(&selection, Tso::default()).is_ok()
            }
            Unsupported::UnenumerableRecord => {
                let run = "sequence Main { attempt T by w on M::Cell::flag contracts \
                            [FlagPre, FlagPost] as (t: Boolean) { true }; }";
                let world = World::new(&unit(ORIGIN, "", "", run), &["c"], &[0]);
                let subject = world.subject();
                let model = ModelSystem::new(
                    subject.model.simulation.clone(),
                    &mut crate::route::TestRoot::new().exec(),
                )
                .expect("the subject admits");
                ProtocolSystem::new(model, &subject, Sc, &mut TestRoot::new().exec()).is_ok()
            }
            Unsupported::PackageControl(_)
            | Unsupported::PackageCorrelation
            | Unsupported::PackageCorrelationProvenance(_)
            | Unsupported::PackageRepeatProof
            | Unsupported::PackageReplicatedRole
            | Unsupported::PackageRoleLifetime => false,
        }
    }

    let variants = [Unsupported::WeakMemory, Unsupported::UnenumerableRecord];
    assert!(variants.into_iter().all(has_non_refusing_case));
}

/// FR-218-AC-44 (TC-2972): an attempt binder of any declared type checks;
/// a read gets the result when the binder type is the operation's result
/// type, and otherwise each read is refused `ill_typed`/`type-mismatch` at
/// the read, never at the binder declaration.
#[trace("TC-2972", "FR-218-AC-44")]
#[test]
fn an_attempt_binder_read_is_checked_against_the_record() {
    let flag = |binder: &str, gate: &str| {
        format!(
            "sequence Main {{ attempt T by w on M::Cell::flag contracts [FlagPre, FlagPost] \
             as (t: {binder}) {{ true }};{gate} }}"
        )
    };
    let touch = |gate: &str| {
        format!(
            "sequence Main {{ attempt T by w on M::Cell::touch contracts [TouchPre] \
             as (t: Boolean) {{ true }};{gate} }}"
        )
    };
    for run in [
        flag("Boolean", " check Gate using v { t };"),
        flag("Integer", ""),
        touch(""),
    ] {
        let _ = World::new(&unit(ORIGIN, "", "", &run), &["c"], &[0]);
    }
    for (run, reads) in [
        (flag("Integer", " check Gate using v { t = 1 };"), 1),
        (touch(" check Gate using v { t };"), 1),
        (
            flag("Integer", " check Gate using v { t = 1 and t = 2 };"),
            2,
        ),
    ] {
        let refusals = check_refusals(&unit(ORIGIN, "", "", &run));
        assert_eq!(refusals.len(), reads, "{run}: {refusals:?}");
        for (refusal, at) in &refusals {
            assert_eq!(
                (refusal.cause.code(), refusal.cause.cause()),
                (Code::IllTyped, Some("type-mismatch")),
                "{run}"
            );
            assert_eq!(at.as_deref(), Some("t"), "{run}: at the read");
        }
    }
}

/// FR-255-AC-49 (TC-721): a conformance counterexample found under a caller's
/// `max_live_instances` replays under it: four live instances deadlock below
/// the caller's budget of 5, while the same payload exceeds the published 3.
#[trace("TC-721", "FR-255-AC-49", "FR-255-AC-4")]
#[test]
fn a_conformance_counterexample_replays_under_the_runs_instance_budget() {
    use fsl_analyze::protocol_analysis::conformance::{
        replay_counterexample, ConformanceCounterexample, ConformanceReplay,
    };

    let world = World::new(&stuck(), &["c"], &[0]);
    let subject = world.subject();
    let system = sc_system(&subject).with_max_live_instances(5);
    let mut state = system
        .initial_iter()
        .next_with(&mut TestRoot::new().exec())
        .expect("an initial state")
        .expect("it is built");
    let mut prefix = Vec::new();
    for _ in 0..4 {
        let (expansion, _) = system
            .successors_bounded(&state, &mut TestRoot::new().exec())
            .expect("successors");
        let (transition, next) = expansion
            .successors
            .into_iter()
            .find(|(transition, _)| transition.kind() == StepKind::Activate)
            .expect("an activation");
        let (_, post_state) = system
            .state_key(&next, &TestRoot::new().exec())
            .expect("a key");
        prefix.push(fsl_replay::ModelStep {
            transition,
            post_state,
            delay: None,
        });
        state = next;
    }
    let found = TemporalCounterexample::<ProtocolTransition> {
        initial_state: 0,
        prefix,
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Deadlock,
        lasso: None,
        blocked: SubjectSystem::blocked(&system, &state, &[], &mut TestRoot::new().exec())
            .expect("blocked"),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    };
    let payload = ConformanceCounterexample::Protocol(Box::new(found));
    let root = TestRoot::new();
    let exec = root.exec();
    let certificate = fsl_analyze::model_check::protocol_certificate_request(
        crate::package_protocol_forms::copied_subject(&subject),
        &exec,
        &[],
        ModelCheckItem::DeadlockFreedom,
        None,
        None,
        Some(5),
        None,
    )
    .expect("the protocol certificate route remains bounded")
    .expect("original checked protocol owner");
    let (_, claim) = protocol_anchor(&world.package, "R");
    let limits = ModelCheckLimits::default();
    let cancel = Cancel::new();
    let replay = |bound, replay_limits| {
        let request = fsl_replay::GlobalConformanceRequest {
            subject: &certificate.subject,
            claim: &claim,
            kind: filament_checked::model::capability::Capability::GlobalConformance,
            item_kind: fsl_route::request::ItemKind::Formula,
            limits: &limits,
            replay_limits,
            max_store_buffer: None,
            max_messages: None,
            max_live_instances: bound,
        };
        replay_counterexample(
            fsl_analyze::protocol_analysis::conformance::ConformanceReplaySelection::Protocol(
                &request,
            ),
            &payload,
            &mut TestRoot::with_cancel(&cancel).exec(),
        )
    };
    assert_eq!(
        replay(Some(5), ReplayLimits::default()).expect("replays"),
        ConformanceReplay::Reproduced
    );
    let refused = replay(None, ReplayLimits::default())
        .expect_err("the fourth activation exceeds the published instance bound of 3");
    assert_eq!(
        refused.code().to_string(),
        "invalid_runtime_input/invalid-value"
    );
    assert_eq!(refused.cause(), "invalid-value");
    assert_eq!(refused.position(), Some(3));
    let refused = replay(Some(5), ReplayLimits::default().with_input_bytes(1))
        .expect_err("the real protocol payload exceeds one byte");
    assert_eq!(
        refused.code().to_string(),
        "stage_limit_exceeded/input-bytes-exceeded"
    );
    assert_eq!(refused.cause(), "input-bytes-exceeded");
}

/// A valid recording's replay transport limit is distinct from an admission defect.
#[trace("FR-255-AC-4", "FR-991-AC-4")]
#[test]
fn recording_replay_keeps_its_real_byte_bound_and_admission_refusal() {
    use fsl_analyze::protocol_analysis::conformance::{
        replay_counterexample, ConformanceCounterexample, ConformanceReplay,
    };
    let world = World::new(
        &unit(
            ORIGIN,
            "",
            "",
            "sequence Main { event Work by w as (worked: Boolean) { worked }; }",
        ),
        &["c"],
        &[0],
    );
    let subject = world.subject();
    assert!(subject.model.simulation.input.source_package().is_some());
    assert!(
        subject.model.simulation.input.reference_budget().is_none(),
        "raw source replay preserves its explicit legacy admission mode"
    );
    let selected_instance =
        fsl_foundation::WorkflowInstanceKey::try_new("test-runtime".to_owned(), vec![0, 255, 128])
            .expect("original explicitly selected workflow");
    let recording = serde_json::json!({
        "format": "filament.protocol-recording/1",
        "protocol": "R",
        "execution_instance": selected_instance,
        "observations": [{"kind": "event", "node": "R::Main::Work", "role": "w", "record": false}],
        "local_order": {"w": [0]},
        "correlations": [],
        "closure": {"state": "open", "premises": []}
    });
    let bytes = serde_json::to_vec(&recording).expect("the valid recording bytes");
    let actual = u64::try_from(bytes.len()).expect("the fixture fits u64");
    let checked = world
        .package
        .checked()
        .protocol("R")
        .expect("original checked protocol");
    let work = checked
        .controls()
        .controls()
        .iter()
        .find(|node| node.name() == "Work")
        .expect("authored checked Work")
        .node();
    let deciding_node = world
        .package
        .checked()
        .protocol_node_keys("R")
        .expect("original checked identities")
        .nodes()[&work]
        .clone();
    let payload = ConformanceCounterexample::Recording {
        recording: bytes,
        trace_position: Some(0),
        deciding_node: deciding_node.clone(),
    };
    let replay = |payload: &ConformanceCounterexample, bound| {
        replay_counterexample(
            fsl_analyze::protocol_analysis::conformance::ConformanceReplaySelection::Recording {
                subject: &subject,
                limits: ReplayLimits::default().with_input_bytes(bound),
                exec: &mut TestRoot::new().exec(),
                selected_execution_instance: Some(&selected_instance),
                selected_workflow_bindings: None,
            },
            payload,
            &mut TestRoot::new().exec(),
        )
    };
    assert_eq!(
        replay(&payload, actual).expect("the recording fits its exact byte length"),
        ConformanceReplay::Reproduced
    );
    let wrong_target = ConformanceCounterexample::Recording {
        recording: serde_json::to_vec(&recording).expect("valid original recording"),
        trace_position: Some(0),
        deciding_node: world
            .package
            .checked()
            .protocol_node_keys("R")
            .expect("original checked keys")
            .nodes()[&checked.finish().as_ref().expect("declared Finish").0]
            .clone(),
    };
    assert!(matches!(
        replay(&wrong_target, actual).expect("different admitted target is parity"),
        ConformanceReplay::ReplayParity { .. }
    ));
    let refused = replay(&payload, actual - 1)
        .expect_err("the real recording exceeds the supplied positive bound");
    assert_eq!(
        refused.code().to_string(),
        "stage_limit_exceeded/input-bytes-exceeded"
    );
    assert_eq!(refused.cause(), "input-bytes-exceeded");
    assert_eq!(refused.position(), None);
    assert!(refused.to_string().contains("replay.input_bytes"));
    let mut undeclared_role = recording;
    undeclared_role["observations"][0]["role"] = serde_json::json!("Courier");
    undeclared_role["local_order"] = serde_json::json!({"Courier": [0]});
    let malformed = ConformanceCounterexample::Recording {
        recording: serde_json::to_vec(&undeclared_role).expect("recording JSON"),
        trace_position: Some(0),
        deciding_node: deciding_node.clone(),
    };
    let refusal = replay(&malformed, fsl_replay::DEFAULT_REPLAY_INPUT_BYTES)
        .expect_err("an unknown role remains an admission defect");
    assert_eq!(
        refusal.code().to_string(),
        "invalid_runtime_input/missing-name"
    );
    assert_eq!(refusal.position(), Some(0));
}

/// Raw source replay preserves legacy admission and checks the actual missing
/// target, independently of its refuted label and absent observation position.
#[trace("FR-991-AC-4", "FR-895-AC-60")]
#[test]
fn recording_replay_closed_absence_compares_its_actual_checked_target_without_native_budget() {
    use fsl_analyze::protocol_analysis::conformance::{
        replay_counterexample, ConformanceCounterexample, ConformanceReplay,
    };
    let world = World::new(
        &unit(
            ORIGIN,
            "",
            "",
            "sequence Main { event Work by w as (worked: Boolean) { worked }; }",
        ),
        &["c"],
        &[0],
    );
    let subject = world.subject();
    assert!(subject.model.simulation.input.reference_budget().is_none());
    let checked = world
        .package
        .checked()
        .protocol("R")
        .expect("original checked protocol");
    let keys = world
        .package
        .checked()
        .protocol_node_keys("R")
        .expect("original checked identities");
    let finish = keys.nodes()[&checked.finish().as_ref().expect("declared Finish").0].clone();
    let work = checked
        .controls()
        .controls()
        .iter()
        .find(|control| control.name() == "Work")
        .expect("original Work")
        .node();
    let selected_instance =
        fsl_foundation::WorkflowInstanceKey::try_new("test-runtime".to_owned(), vec![0, 255, 128])
            .expect("original selected workflow");
    let recording = serde_json::json!({
        "format":"filament.protocol-recording/1", "protocol":"R", "execution_instance":selected_instance,
        "observations":[{"kind":"event","node":"R::Main::Work","role":"w","record":true}],
        "local_order":{"w":[0]}, "correlations":[],
        "closure":{"state":"closed","premises":[{"kind":"execution","node":"R::Done"}]}
    });
    let replay = |recording: &Json, deciding_node| {
        replay_counterexample(
            fsl_analyze::protocol_analysis::conformance::ConformanceReplaySelection::Recording {
                subject: &subject,
                limits: ReplayLimits::default(),
                exec: &mut TestRoot::new().exec(),
                selected_execution_instance: Some(&selected_instance),
                selected_workflow_bindings: None,
            },
            &ConformanceCounterexample::Recording {
                recording: serde_json::to_vec(recording).expect("original recording"),
                trace_position: None,
                deciding_node,
            },
            &mut TestRoot::new().exec(),
        )
    };
    assert_eq!(
        replay(&recording, finish.clone()).expect("eligible closed absence"),
        ConformanceReplay::Reproduced
    );
    assert!(matches!(
        replay(&recording, keys.nodes()[&work].clone()).expect("different checked target"),
        ConformanceReplay::ReplayParity { .. }
    ));
    let mut open = recording;
    open["closure"] = serde_json::json!({"state":"open","premises":[]});
    assert!(matches!(
        replay(&open, finish).expect("open absence remains pending"),
        ConformanceReplay::ReplayParity { .. }
    ));
}

/// FR-217-AC-11: the FR-433 document of a native protocol deadlock refutation
/// (roles `w`, no capacities), read as a wire and replayed over the checked
/// item's own protocol subject, settles as the typed replay does; a step's
/// post-state replaced and a step's transition replaced are each refused at
/// their pointers.
#[trace("FR-217-AC-11")]
#[test]
fn a_protocol_deadlock_wire_replays_over_the_native_subject() {
    let world = World::new(&stuck(), &["c"], &[0]);
    let ModelCheckOutcome::Violated { counterexample, .. } = world.deadlock() else {
        panic!("the stuck protocol must refute deadlock freedom");
    };
    let subject = world.subject();
    let over = fsl_eval::simulation::protocol::over_reference(
        subject.model.simulation.clone(),
        "R",
        &crate::fill::instance("c"),
        &mut TestRoot::new().exec(),
    )
    .expect("the bounded reference resolves")
    .expect("the over reference resolves");
    let (_, item) = protocol_anchor(&world.package, "R");
    let written = fsl_replay::protocol_temporal_wire(
        &counterexample,
        &fsl_replay::outcome::ProtocolWire {
            protocol: "R".to_owned(),
            over,
            roles: subject
                .roles
                .iter()
                .map(|binding| (binding.role.clone(), binding.model.clone()))
                .collect(),
            capacities: Vec::new(),
            max_live_instances: None,
        },
        Some(&item),
    )
    .expect("the refutation is spelled");
    let trace_subject = ProtocolTraceSubject {
        model: ModelTraceSubject {
            timed: None,
            initial: world.initial.clone(),
            universes: universe(&world.extra.keys),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            stutter_closure: false,
        },
        protocol: "R".to_owned(),
        over: instance("c"),
        roles: subject.roles.clone(),
        capacities: Vec::new(),
        memory: subject.memory.clone(),
        max_store_buffer: None,
        max_messages: None,
        max_live_instances: None,
    };
    let limits = fsl_replay::CallerLimits::default();
    let source = fsl_replay::CheckedItemSource {
        package: &world.package,
        packages: &world.documents.packages,
        snapshots: &world.documents.snapshots,
        limits: &limits,
    };
    let replay_wire = |document: &Json| {
        let read = fsl_replay::read_protocol_counterexample(document)
            .expect("a well-shaped document reads");
        fsl_replay::replay_protocol_wire(
            &source,
            &trace_subject,
            &read,
            &item,
            &mut TestRoot::new().exec(),
        )
    };
    let native = replay_wire(&written).expect("the native subject replays the wire");
    assert!(
        matches!(
            native.settlement(),
            fsl_replay::ModelTraceObservation::Reproduced { .. }
        ),
        "{:?}",
        native.settlement()
    );

    let refused = |document: Json, pointer: &str| match replay_wire(&document) {
        Err(ReplayRefusal::ModelTrace(refusal)) => assert_eq!(
            *refusal,
            fsl_replay::ModelTraceRefusal::NativeWire {
                pointer: pointer.to_owned()
            }
        ),
        other => panic!("expected the native-wire refusal at {pointer}, got {other:?}"),
    };
    // Append to the first string leaf of a member that is not a `type` tag.
    fn bump(value: &mut Json) -> bool {
        match value {
            Json::Array(items) => items.iter_mut().any(bump),
            Json::Object(members) => members
                .iter_mut()
                .filter(|(name, _)| name.as_str() != "type")
                .any(|(_, member)| bump(member)),
            Json::String(text) => {
                text.push('x');
                true
            }
            Json::Null | Json::Number(_) | Json::Bool(_) => false,
        }
    }
    let last = written["prefix"].as_array().expect("a prefix").len() - 1;
    let mut post = written.clone();
    {
        use base64::Engine as _;
        let engine = base64::engine::general_purpose::URL_SAFE_NO_PAD;
        let key = post["prefix"][last]["post_state"]["key"]
            .as_str()
            .expect("a key")
            .to_owned();
        let mut state: Json = serde_json::from_slice(&engine.decode(key).expect("base64url"))
            .expect("a canonical key");
        state["queues"]["entries"] = Json::from(vec![Json::from(0)]);
        post["prefix"][last]["post_state"]["key"] =
            Json::from(engine.encode(serde_json::to_vec(&state).expect("the key writes")));
    }
    refused(post, &format!("/prefix/{last}/post_state"));
    let mut step = written.clone();
    assert!(bump(&mut step["prefix"][last]["transition"]));
    refused(step, &format!("/prefix/{last}/transition"));
}

#[cfg(feature = "test-support")]
mod native_prefix;
