// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-222, FR-223, FR-227 and FR-229 (TC-667, TC-668, TC-672, TC-674):
//! `ProtocolSystem<Ra>` over ADR-025 §10's store buffering and §3.3's
//! litmus tests (`crate::litmus`).
//!
//! State counts follow `crate::weak_memory`'s convention: states inside the
//! `parallel` (some branch thread live) and joined states (the root at
//! `finish`).

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::Value;
use filament_semantic_value::memory::MemoryModelName;
use fsl_eval::model_subject::ModelLetters;
use fsl_eval::simulation::model::Cell;
use fsl_eval::simulation::protocol::{
    visible, CarriedComponent, ClaimReads, MemoryChoice, MemorySelection, ProtocolState,
    ProtocolSystem, ProtocolTransition, Ra, RestKind, StepKind,
};
use fsl_eval::simulation::{independent, TransitionSystem};
use fsl_replay::{
    MemoryBound, MemoryBoundMember, ModelCheckItem, ModelCheckOutcome, ModelTraceObservation,
    ModelTraceRefusal, ReplayRefusal, ResultLabel, StatedMemoryBound, TemporalCounterexample,
};
use fsl_replay_base::test_support::prelude::{FixtureCheckedCopy, FixtureNumberExt};
use ix_trace_rs::trace;
use serde_json::Value as Json;

use crate::fill::reachable;
use crate::litmus::{
    attempt, contracts, field, protocol, protocol_with, sb_run, sb_unit, NO_BOTH_ZERO,
};
use crate::weak_memory::{
    claim_never, fenced_sb, memory_member, register, weak_outcome, Forbid, CORR, IRIW, LB, MP,
    TWO_PLUS_TWO_W,
};
use crate::weak_memory_support::{branch, counts, load_ordered, select, steps, Case};

type RaState = ProtocolState<Ra>;

/// `SB::Both` resolved to `ra`.
fn ra_both() -> [MemorySelection; 1] {
    [select("SB::Both", MemoryModelName::Ra)]
}

/// A litmus test's `parallel` inside `sequence Main`, resolved to `ra`.
fn ra_main() -> [MemorySelection; 1] {
    [select("SB::Main::Both", MemoryModelName::Ra)]
}

/// The cell of the shared location the object `key` holds.
fn cell_of(case: &Case, selection: &[MemorySelection], key: &str) -> Cell {
    let accesses = case.accesses(selection);
    accesses
        .shared()
        .iter()
        .filter_map(|location| accesses.cell(location))
        .find(|cell| cell.key == key)
        .cloned()
        .expect("a shared cell")
}

fn integer(value: Option<&Value>) -> i64 {
    match value {
        Some(Value::Integer(value)) => value.fixture_to_string().parse().expect("small"),
        other => panic!("{other:?}"),
    }
}

/// The values of `cell`'s messages in mo at `state`.
fn values(state: &RaState, cell: &Cell) -> Vec<i64> {
    state
        .memory()
        .values(cell)
        .into_iter()
        .map(integer)
        .collect()
}

/// The successor of `state` by the step at `node`, naming `read` as the
/// depth it reads.
fn step(
    system: &ProtocolSystem<'_, Ra>,
    state: &RaState,
    node: &str,
    read: Option<u64>,
) -> (ProtocolTransition, RaState) {
    system
        .successors(state, &mut crate::route::TestRoot::new().exec())
        .expect("expands")
        .successors
        .into_iter()
        .find(|(transition, _)| {
            transition.node() == Some(node)
                && transition
                    .memory_choice()
                    .and_then(|choice| choice.read_depth)
                    == read
        })
        .unwrap_or_else(|| panic!("{node} reading {read:?} is enabled"))
}

/// `state` after the fork.
fn forked(system: &ProtocolSystem<'_, Ra>) -> RaState {
    let initial = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    system
        .successors(&initial, &mut crate::route::TestRoot::new().exec())
        .expect("expands")
        .successors
        .into_iter()
        .find(|(transition, _)| transition.kind() == StepKind::Fork)
        .map(|(_, next)| next)
        .expect("a fork")
}

/// Whether `state`'s root rests at `Done`: the `parallel` is joined.
fn joined(system: &ProtocolSystem<'_, Ra>, state: &RaState) -> bool {
    system
        .threads(state)
        .expect("threads")
        .iter()
        .any(|thread| {
            thread.rest_point.kind == RestKind::Node
                && thread.rest_point.node.as_deref() == Some("Done")
        })
}

/// The store `node` of 1 to `cell` with `ordering`.
fn put(node: &str, cell: &str, ordering: &str) -> String {
    let select = if cell == "x" { "IsX" } else { "IsY" };
    attempt(
        node,
        "w",
        "Cell::set",
        ordering,
        &format!("{select}, StoreOne"),
    )
}

/// The store `node` of `value` (`StoreOne` to `StoreThree`) to `cell` with
/// `ordering`.
fn put_value(node: &str, cell: &str, value: &str, ordering: &str) -> String {
    put(node, cell, ordering).replace("StoreOne", value)
}

/// A `parallel Both` inside `sequence Main` over the branches `branches`
/// (label, attempts).
fn run(branches: &[(&str, Vec<String>)], after: &str) -> String {
    let bodies: Vec<(&str, String)> = branches
        .iter()
        .map(|(label, attempts)| (*label, steps(&label.to_uppercase(), attempts)))
        .collect();
    crate::weak_memory::litmus_run(&bodies, after)
}

/// [`unit`] whose authored claim never breaks on `weak`, so the checker's own
/// reading of the package agrees with `letters`.
fn unit_claiming(run: &str, letters: &'static dyn ModelLetters, weak: &str) -> Case {
    Case::with_letters(
        &(contracts() + &protocol("SB", run) + &claim_never(weak)),
        letters,
    )
}

/// A unit over `run` with the claim `NoBothZero`, whose atom is read by
/// `letters`.
fn unit(run: &str, letters: &'static dyn ModelLetters) -> Case {
    Case::with_letters(
        &(contracts() + &protocol("SB", run) + NO_BOTH_ZERO),
        letters,
    )
}

/// MP: `a` stores the data `x` then the flag `y`; `b` loads the flag then
/// the data. The weak outcome is flag 1 with data 0.
fn message_passing(data: &str, flag_store: &str, flag_load: &str) -> String {
    run(
        &[
            ("a", vec![put("Sx", "x", data), put("Sy", "y", flag_store)]),
            (
                "b",
                vec![
                    load_ordered("Ly", "y", 1, flag_load),
                    load_ordered("Lx", "x", 2, data),
                ],
            ),
        ],
        "",
    )
}

/// IRIW: two writers and two readers that read the two cells in opposite
/// orders.
fn iriw(store: &str, load: &str) -> String {
    run(
        &[
            ("a", vec![put("Sx", "x", store)]),
            ("b", vec![put("Sy", "y", store)]),
            (
                "c",
                vec![
                    load_ordered("L1", "x", 1, load),
                    load_ordered("L2", "y", 2, load),
                ],
            ),
            (
                "d",
                vec![
                    load_ordered("L3", "y", 3, load),
                    load_ordered("L4", "x", 4, load),
                ],
            ),
        ],
        "",
    )
}

/// The claim over `case` under `selection` holds: the weak outcome is
/// unreachable.
fn forbids(case: &Case, selection: &[MemorySelection]) -> bool {
    match case.claim(selection, None) {
        ModelCheckOutcome::Holds { .. } => true,
        ModelCheckOutcome::Violated { .. } => false,
        other => panic!("{other:?}"),
    }
}

/// ADR-025 §10's `SB` under `ra` with `release` stores and `acquire` loads:
/// 14 states in the `parallel` and 4 joined, 18 in all; the claim settles
/// `refuted`. The reported counterexample is FR-181's first violation in
/// canonical order, `Sx`, `Sy`, `Lx` and `Ly` each at depth 1 (stores at slot
/// depth 0); it is not §10's `Sx`, `Ly` at depth 0, `Sy`, `Lx` at depth 1,
/// which FR-222-AC-1 names (STD-248). §10's order is checked here as a path of
/// the system with the messages and views its table gives at each position.
#[trace("TC-667", "FR-222-AC-1")]
#[trace("TC-674", "FR-229-AC-1")]
#[test]
fn store_buffering_under_ra_reaches_18_states_and_is_refuted() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let ra = ra_both();
    let system = case.system(&ra, Ra::default()).expect("builds");
    let reached = reachable(&system);
    assert_eq!(counts(&system, &reached), (14, 4));

    let outcome = case.claim(&ra, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    let choices: Vec<(&str, MemoryChoice)> = counterexample
        .prefix
        .iter()
        .filter_map(|step| Some((step.transition.node()?, *step.transition.memory_choice()?)))
        .collect();
    let named = |node: &str| {
        choices
            .iter()
            .find(|(candidate, _)| candidate.ends_with(node))
            .map(|(_, choice)| *choice)
            .unwrap_or_else(|| panic!("{node} is a step"))
    };
    for load in ["Both/left/L/Ly", "Both/right/R/Lx"] {
        assert_eq!(named(load).read_depth, Some(1), "{load}");
    }
    for store in ["Both/left/L/Sx", "Both/right/R/Sy"] {
        assert_eq!(named(store).slot_depth, Some(0), "{store}");
    }

    // §10's counterexample table, position by position.
    let (x, y) = (cell_of(&case, &ra, "x"), cell_of(&case, &ra, "y"));
    let (left, right) = (branch("left"), branch("right"));
    let at_fork = forked(&system);
    assert_eq!(values(&at_fork, &x), [0]);
    assert_eq!(values(&at_fork, &y), [0]);
    let (_, stored_x) = step(&system, &at_fork, "Both/left/L/Sx", None);
    assert_eq!(values(&stored_x, &x), [0, 1]);
    assert_eq!(values(&stored_x, &y), [0]);
    let memory = stored_x.memory();
    assert_eq!(memory.message_view(&x, 1, &x), Some(1));
    assert_eq!(memory.message_view(&x, 1, &y), Some(0));
    assert_eq!(memory.current(&left, &x), Some(1));
    assert_eq!(memory.current(&right, &x), Some(0));
    let (_, loaded_y) = step(&system, &stored_x, "Both/left/L/Ly", Some(0));
    assert_eq!(register(loaded_y.model(), "core", "r1"), 0);
    assert_eq!(values(&loaded_y, &y), [0]);
    let (_, stored_y) = step(&system, &loaded_y, "Both/right/R/Sy", None);
    assert_eq!(values(&stored_y, &y), [0, 1]);
    let memory = stored_y.memory();
    assert_eq!(memory.message_view(&y, 1, &x), Some(0));
    assert_eq!(memory.message_view(&y, 1, &y), Some(1));
    assert_eq!(memory.current(&right, &y), Some(1));
    assert_eq!(memory.current(&right, &x), Some(0));
    assert_eq!(memory.current(&left, &y), Some(0));
    // At position 4 the load could also read `x1`, depth 0; depth 1 is the
    // old message and violates the claim.
    let (_, new) = step(&system, &stored_y, "Both/right/R/Lx", Some(0));
    assert_eq!(register(new.model(), "core", "r2"), 1);
    let (_, old) = step(&system, &stored_y, "Both/right/R/Lx", Some(1));
    assert_eq!(register(old.model(), "core", "r2"), 0);
    assert_eq!(register(old.model(), "core", "r1"), 0);
    assert_eq!(values(&old, &x), [0, 1]);
    assert_eq!(values(&old, &y), [0, 1]);
}

/// FR-229-AC-1 (TC-674): the memory member under `sc` is empty at every
/// state, and under `ra` empty at every joined state; while the `parallel`
/// is active it holds a `messages` entry per location, a `views` entry per
/// live thread, `S` and the SC event graph.
#[trace("TC-674", "FR-229-AC-1")]
#[test]
fn the_memory_member_is_empty_outside_a_weak_parallel() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let sc = case
        .system(&[], fsl_eval::simulation::protocol::Sc)
        .expect("builds");
    let empty = serde_json::json!({"entries": [], "type": "map"});
    for state in reachable(&sc) {
        assert_eq!(memory_member(&sc, &state.state), empty);
    }
    let system = case.system(&ra_both(), Ra::default()).expect("builds");
    let (mut inside, mut outside) = (0, 0);
    for state in reachable(&system) {
        let member = memory_member(&system, &state.state);
        if state.state.memory().is_empty() {
            assert_eq!(member, empty);
            outside += 1;
            continue;
        }
        inside += 1;
        let kinds: BTreeMap<&str, usize> = member["entries"]
            .as_array()
            .expect("entries")
            .iter()
            .fold(BTreeMap::new(), |mut kinds, entry| {
                let kind = entry["key"]["type"].as_str().expect("a typed key");
                *kinds.entry(kind).or_default() += 1;
                kinds
            });
        // Two locations, the root and two branch threads, `S` and `P`.
        assert_eq!(
            kinds,
            BTreeMap::from([
                ("messages", 2),
                ("views", 3),
                ("sc-view", 1),
                ("sc-graph", 1)
            ])
        );
    }
    assert!(inside > 0 && outside > 0);
    // Every joined state has an empty component.
    for state in reachable(&system) {
        if joined(&system, &state.state) {
            assert!(state.state.memory().is_empty());
        }
    }
}

/// FR-229-AC-1 (TC-674): the SC event graph member of the state key, which
/// names each SC event by thread, kind, location and message depths and each
/// edge by the pair of events, is exactly this JSON at the `seq_cst` `SB`'s
/// state with the most events.
#[trace("TC-674", "FR-229-AC-1")]
#[test]
fn the_sc_graph_member_names_events_and_edges_by_depth() {
    let case = Case::new(&sb_unit(&sb_run("", "seq_cst", "seq_cst")));
    let system = case.system(&ra_both(), Ra::default()).expect("builds");
    let mut widest = None;
    for state in reachable(&system) {
        let member = memory_member(&system, &state.state);
        let graph = member["entries"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|entry| entry["key"]["type"] == "sc-graph")
            .map(|entry| entry["value"].clone());
        if let Some(graph) = graph {
            let events = graph["events"].as_array().map_or(0, Vec::len);
            if widest.as_ref().is_none_or(|(most, _, _)| events > *most) {
                widest = Some((events, graph, member));
            }
        }
    }
    let (events, graph, member) = widest.expect("a state with an SC graph");
    assert_eq!(events, 4);
    // A view is a map from a location (or thread) to a depth (or count).
    let pairs = |map: &serde_json::Value| -> Vec<(String, String)> {
        map["entries"]
            .as_array()
            .expect("a map")
            .iter()
            .map(|entry| {
                let key = &entry["key"];
                let name = key["object"]["identity"]
                    .as_str()
                    .or_else(|| key["steps"][0]["branch"].as_str())
                    .expect("a location or a thread");
                (
                    name.to_owned(),
                    entry["value"].as_str().expect("text").to_owned(),
                )
            })
            .collect()
    };
    let entries = member["entries"].as_array().expect("entries");
    let left = entries
        .iter()
        .find(|entry| entry["key"]["thread"]["steps"][0]["branch"] == "left")
        .expect("the left thread's views");
    let owned = |pairs: &[(&str, &str)]| -> Vec<(String, String)> {
        pairs
            .iter()
            .map(|(name, value)| ((*name).to_owned(), (*value).to_owned()))
            .collect()
    };
    assert_eq!(
        pairs(&left["value"]["cur"]["at"]),
        owned(&[("x", "0"), ("y", "0")])
    );
    assert_eq!(
        pairs(&left["value"]["cur"]["frontier"]),
        owned(&[("left", "2"), ("right", "1")])
    );
    // A view that points at a removed message is encoded as pointing at its
    // location's earliest live message (FR-222), so `x` is named too.
    assert_eq!(
        pairs(&left["value"]["acq"]["at"]),
        owned(&[("x", "0"), ("y", "0")])
    );
    assert_eq!(
        pairs(&left["value"]["acq"]["frontier"]),
        owned(&[("right", "1")])
    );
    let messages_x = entries
        .iter()
        .find(|entry| {
            entry["key"]["type"] == "messages"
                && entry["key"]["location"]["object"]["identity"] == "x"
        })
        .expect("x's messages");
    let first = &messages_x["value"]["elements"][0];
    assert_eq!(first["value"]["value"], "1");
    // The view points at `y`'s first message, which was removed later; it is
    // encoded at `y`'s earliest live message (FR-222).
    assert_eq!(
        pairs(&first["view"]["at"]),
        owned(&[("x", "0"), ("y", "0")])
    );
    assert_eq!(pairs(&first["view"]["frontier"]), owned(&[("left", "1")]));
    let location = |object: &str| {
        serde_json::json!({
            "field": "v",
            "object": {
                "identity": object,
                "object_type": {
                    "original": {"node": "ix://test/litmus/Cell", "package": "test/litmus"},
                    "owner_effective_type": null
                },
                "type": "reference",
                "universe": {
                    "ordinal": 0,
                    "package": "test/litmus",
                    "path": ["model", "object_type", "ix://test/litmus/Cell"]
                }
            },
            "type": "location"
        })
    };
    let thread = |branch: &str| {
        serde_json::json!({
            "instance": "0",
            "steps": [{"branch": branch, "node": "Both", "ordinal": "0"}],
            "type": "thread-path"
        })
    };
    let read = |object: &str, branch: &str| {
        serde_json::json!({
            "kind": "read", "location": location(object), "read": "0", "thread": thread(branch)
        })
    };
    let write = |object: &str, branch: &str| {
        serde_json::json!({
            "kind": "write", "location": location(object), "thread": thread(branch), "write": "0"
        })
    };
    let (read_x, read_y) = (read("x", "right"), read("y", "left"));
    let (write_x, write_y) = (write("x", "left"), write("y", "right"));
    assert_eq!(
        graph,
        serde_json::json!({
            "edges": [
                [write_x, read_x],
                [write_x, read_y],
                [write_y, read_x],
                [write_y, read_y]
            ],
            "events": [read_x, read_y, write_x, write_y],
            "owed": {"entries": [], "type": "map"},
            "summaries": {"entries": [], "type": "map"}
        })
    );
}

/// FR-222-AC-2 (TC-667): each litmus test of ADR-025 §3.3's table, run
/// under `ra`, reaches its weak outcome exactly when its `ra` column says
/// allowed: SB allowed; SB with `seq_cst` fences forbidden; MP with
/// `release`/`acquire` flag forbidden; MP with `relaxed` flag allowed; LB
/// forbidden; IRIW with `release`/`acquire` allowed; 2+2W with `release`
/// stores allowed; CoRR forbidden.
#[trace("TC-667", "FR-222-AC-2")]
#[test]
fn the_ra_column_of_the_litmus_table_decides_each_weak_outcome() {
    let sb = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    assert!(!forbids(&sb, &ra_both()), "SB is allowed");
    let fenced = Case::new(&sb_unit(&fenced_sb("seq_cst", "seq_cst")));
    assert!(forbids(&fenced, &ra_both()), "SB with seq_cst fences");

    let mp = |data: &str, store: &str, load: &str| unit(&message_passing(data, store, load), &MP);
    assert!(
        forbids(&mp("relaxed", "release", "acquire"), &ra_main()),
        "MP with a release/acquire flag"
    );
    assert!(
        !forbids(&mp("relaxed", "relaxed", "relaxed"), &ra_main()),
        "MP with a relaxed flag"
    );

    // LB: each load is followed by the store the other thread's load reads.
    let lb = unit(
        &run(
            &[
                (
                    "a",
                    vec![
                        load_ordered("Lx", "x", 1, "relaxed"),
                        put("Sy", "y", "relaxed"),
                    ],
                ),
                (
                    "b",
                    vec![
                        load_ordered("Ly", "y", 2, "relaxed"),
                        put("Sx", "x", "relaxed"),
                    ],
                ),
            ],
            "",
        ),
        &LB,
    );
    assert!(forbids(&lb, &ra_main()), "LB");

    assert!(
        !forbids(&unit(&iriw("release", "acquire"), &IRIW), &ra_main()),
        "IRIW with release/acquire"
    );

    // 2+2W: after the join each location holds its first-written value.
    let two_plus_two = unit(
        &run(
            &[
                (
                    "a",
                    vec![put("Sx1", "x", "release"), {
                        let mut second = put("Sy2", "y", "release");
                        second = second.replace("StoreOne", "StoreTwo");
                        second
                    }],
                ),
                (
                    "b",
                    vec![
                        put("Sy1", "y", "release"),
                        put("Sx2", "x", "release").replace("StoreOne", "StoreTwo"),
                    ],
                ),
            ],
            &(load_ordered("Fx", "x", 1, "") + &load_ordered("Fy", "y", 2, "")),
        ),
        &TWO_PLUS_TWO_W,
    );
    assert!(!forbids(&two_plus_two, &ra_main()), "2+2W");

    // CoRR: the second read of `x` never returns an mo-earlier value.
    let corr = unit(
        &run(
            &[
                ("a", vec![put("Sx", "x", "relaxed")]),
                (
                    "b",
                    vec![
                        load_ordered("L1", "x", 1, "relaxed"),
                        load_ordered("L2", "x", 2, "relaxed"),
                    ],
                ),
            ],
            "",
        ),
        &CORR,
    );
    assert!(forbids(&corr, &ra_main()), "CoRR");
}

/// The weak outcome the SB-shaped tests settle: both loads read 0.
fn no_both_zero_unit(run: &str) -> Case {
    Case::new(&(contracts() + &protocol("SB", run) + NO_BOTH_ZERO))
}

/// FR-222-AC-3 (TC-667): two threads each `fetch_add(1)` with `ordering
/// relaxed` on a location at 0: every joined state holds 2, and no state
/// has two RMWs reading one message, so the messages of `x` always count up
/// by 1. After `SB`'s `join all` the component is empty, the model state
/// holding each location's value. In every state of every program below,
/// the oldest message of a location is the one some thread's current view
/// points at: nothing earlier is kept.
#[trace("TC-667", "FR-222-AC-3")]
#[test]
fn read_modify_writes_chain_and_unreachable_messages_are_removed() {
    let add = |node: &str| attempt(node, "w", "Cell::add", "relaxed", "AddX, AddOne");
    let both = run(&[("a", vec![add("A1")]), ("b", vec![add("A2")])], "");
    let case = no_both_zero_unit(&both);
    let system = case.system(&ra_main(), Ra::default()).expect("builds");
    let x = cell_of(&case, &ra_main(), "x");
    let reached = reachable(&system);
    let mut chained = 0;
    for state in &reached {
        let held = values(&state.state, &x);
        assert!(
            held.windows(2).all(|pair| pair[1] == pair[0] + 1),
            "two RMWs read one message: {held:?}"
        );
        chained += usize::from(held.len() == 2 && held == [1, 2]);
        if joined(&system, &state.state) {
            assert_eq!(field(state.state.model(), "cells", "x", "v"), 2);
            assert!(state.state.memory().is_empty());
        }
        // RA-7: the first message is the one a current view points at.
        if let Some(first) = state.state.memory().currents(&x).into_iter().min() {
            assert_eq!(first, 0);
        }
    }
    // Once both threads have added, the message they started from is gone.
    assert!(chained > 0);
    assert!(reached.iter().any(|state| joined(&system, &state.state)));

    // A message every thread has moved past is removed in the same step.
    let sb = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let write_read = no_both_zero_unit(&run(
        &[
            ("a", vec![put("Sx", "x", "release")]),
            ("b", vec![load_ordered("Lx", "x", 2, "acquire")]),
        ],
        "",
    ));
    let system = write_read
        .system(&ra_main(), Ra::default())
        .expect("builds");
    let x = cell_of(&write_read, &ra_main(), "x");
    let mut collected = false;
    for state in reachable(&system) {
        if let Some(first) = state.state.memory().currents(&x).into_iter().min() {
            assert_eq!(first, 0);
        }
        collected |= values(&state.state, &x) == [1];
    }
    assert!(collected, "`x0` leaves once `b` has read `x1`");
    // After `SB`'s join all, the model state holds each location's value.
    let system = sb.system(&ra_both(), Ra::default()).expect("builds");
    for state in reachable(&system) {
        if joined(&system, &state.state) {
            assert!(state.state.memory().is_empty());
            let model = state.state.model();
            assert_eq!(field(model, "cells", "x", "v"), 1);
            assert_eq!(field(model, "cells", "y", "v"), 1);
        }
    }
}

/// FR-222-AC-4 (TC-667): MP with `relaxed` flag accesses, a `release` fence
/// before the flag store and an `acquire` fence after the flag load, settles
/// `proved` under `ra`; so does MP whose flag is a channel `send` and
/// `receive`. Without the fences the same MP is refuted.
#[trace("TC-667", "FR-222-AC-4")]
#[test]
fn fences_and_channels_pass_a_message_under_ra() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let fenced = run(
        &[
            (
                "a",
                vec![
                    put("Sx", "x", "relaxed"),
                    "fence Fr ordering release;".to_owned(),
                    put("Sy", "y", "relaxed"),
                ],
            ),
            (
                "b",
                vec![
                    load_ordered("Ly", "y", 1, "relaxed"),
                    "fence Fa ordering acquire;".to_owned(),
                    load_ordered("Lx", "x", 2, "relaxed"),
                ],
            ),
        ],
        "",
    );
    let case = unit_claiming(&fenced, &MP, weak_outcome("MP"));
    assert!(forbids(&case, &ra_main()));
    let outcome = case.claim(&ra_main(), None);
    let record = case.settle(&ra_main(), outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
    assert!(!forbids(
        &unit(&message_passing("relaxed", "relaxed", "relaxed"), &MP),
        &ra_main()
    ));

    // The flag is a channel: the data load after the `receive` must see the
    // data stored before the `send`.
    let channel = "channel ch from w to w carries Boolean \
                   ordering unordered delivery unknown capacity 2 overflow block;";
    let sent = format!(
        "parallel Both {{ branch s sequence Sender {{ {} send Tx via ch as (tx: Boolean) {{ tx }}; }} \
         branch r sequence Recv {{ receive Rx via ch of s::Sender::Tx as (rx: Boolean) {{ true }}; {} }} }} \
         join all [s, r];",
        put("Sx", "x", "relaxed"),
        load_ordered("Lx", "x", 2, "relaxed"),
    );
    static DATA_SEEN: Forbid = Forbid(|state, key| register(state, key, "r2") == 0);
    let over_channel = Case::with_letters(
        &(contracts() + &protocol_with("SB", channel, &sent) + &claim_never("k.r2 = 0")),
        &DATA_SEEN,
    );
    assert!(forbids(&over_channel, &ra_both()));
    let outcome = over_channel.claim(&ra_both(), None);
    let record = over_channel.settle(&ra_both(), outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
    assert_eq!(
        record.memory_bound(),
        Some(StatedMemoryBound {
            bound: MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value: 4,
            },
            reached: false,
        })
    );
    // Without the `send`'s release the data may be missed: the load of
    // `x` after a `receive` of a send by a thread that stored nothing
    // before it reads either message.
    let unsynchronised = format!(
        "parallel Both {{ branch s sequence Sender {{ send Tx via ch as (tx: Boolean) {{ tx }}; {} }} \
         branch r sequence Recv {{ receive Rx via ch of s::Sender::Tx as (rx: Boolean) {{ true }}; {} }} }} \
         join all [s, r];",
        put("Sx", "x", "relaxed"),
        load_ordered("Lx", "x", 2, "relaxed"),
    );
    let racy = Case::with_letters(
        &(contracts() + &protocol_with("SB", channel, &unsynchronised) + &claim_never("k.r2 = 0")),
        &DATA_SEEN,
    );
    assert!(!forbids(&racy, &ra_both()));
}

/// FR-223-AC-1 (TC-668): `SB` with every store and load `seq_cst` and no
/// fence settles `proved` under `ra`. At the state after `Sx`, `Ly`
/// (reading `y0`) and `Sy`, the load `Lx` is enabled reading `x1` and not
/// reading `x0`, because the edges `Sx → Ly → Sy → Lx → Sx` would close a
/// cycle. With `release` and `acquire` the same state enables both.
#[trace("TC-668", "FR-223-AC-1")]
#[test]
fn seq_cst_store_buffering_prunes_the_old_message_choice() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = Case::new(&sb_unit(&sb_run("", "seq_cst", "seq_cst")));
    let system = case.system(&ra_both(), Ra::default()).expect("builds");
    let outcome = case.claim(&ra_both(), None);
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let record = case.settle(&ra_both(), outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");

    let reads_at = |system: &ProtocolSystem<'_, Ra>| {
        let at_fork = forked(system);
        let (_, stored_x) = step(system, &at_fork, "Both/left/L/Sx", None);
        let (_, loaded_y) = step(system, &stored_x, "Both/left/L/Ly", Some(0));
        let (_, stored_y) = step(system, &loaded_y, "Both/right/R/Sy", None);
        system
            .successors(&stored_y, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .filter(|(transition, _)| transition.node() == Some("Both/right/R/Lx"))
            .filter_map(|(transition, _)| transition.memory_choice()?.read_depth)
            .collect::<BTreeSet<u64>>()
    };
    assert_eq!(reads_at(&system), BTreeSet::from([0]));
    let weak = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let weak_system = weak.system(&ra_both(), Ra::default()).expect("builds");
    assert_eq!(reads_at(&weak_system), BTreeSet::from([0, 1]));
}

/// FR-223-AC-2 (TC-668): IRIW with every access `seq_cst` settles with its
/// weak outcome unreachable under `ra`, and IRIW with `release` stores and
/// `acquire` loads with it reachable. `SB` with `seq_cst` fences and
/// `relaxed` accesses settles `proved` under `ra`.
#[trace("TC-668", "FR-223-AC-2")]
#[test]
fn seq_cst_iriw_is_forbidden_and_release_acquire_iriw_is_not() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let sc = unit_claiming(&iriw("seq_cst", "seq_cst"), &IRIW, weak_outcome("IRIW"));
    assert!(forbids(&sc, &ra_main()));
    let outcome = sc.claim(&ra_main(), None);
    let record = sc.settle(&ra_main(), outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
    let weak = unit(&iriw("release", "acquire"), &IRIW);
    assert!(!forbids(&weak, &ra_main()));

    let relaxed_fenced = format!(
        "parallel Both {{ branch left sequence L {{ {} fence Fl ordering seq_cst; {} }} \
         branch right sequence R {{ {} fence Fr ordering seq_cst; {} }} }} join all [left, right];",
        put("Sx", "x", "relaxed"),
        load_ordered("Ly", "y", 1, "relaxed"),
        put("Sy", "y", "relaxed"),
        load_ordered("Lx", "x", 2, "relaxed"),
    );
    let fenced = Case::new(&sb_unit(&relaxed_fenced));
    let outcome = fenced.claim(&ra_both(), None);
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let record = fenced.settle(&ra_both(), outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
}

/// The looping protocol of FR-223-AC-3: two threads each repeat a
/// `seq_cst` store to `x` and a `seq_cst` load of `y` up to three times.
/// One initial `seq_cst` store to `y` makes the loads shared under EN-1.
fn sc_loops() -> String {
    let body = |label: &str, store: &str, load: &str, register: u8, seed_y: bool| {
        let seed_y = if seed_y {
            put("SySeed", "y", "seq_cst")
        } else {
            String::new()
        };
        format!(
            "branch {label} sequence P{label} {{ {seed_y} \
             repeat L{label} by w visible () max 3 while {{ true }} \
             sequence B{label} {{ {} {} }} exhausted sequence O{label} {{ }} }}",
            put(store, "x", "seq_cst"),
            load_ordered(load, "y", register, "seq_cst"),
        )
    };
    format!(
        "sequence Main {{ parallel Both {{ {} {} }} join all [a, b]; }}",
        body("a", "Sxa", "Lya", 1, true),
        body("b", "Sxb", "Lyb", 2, false),
    )
}

/// FR-223-AC-3 (TC-668): at every reachable state of the looping
/// protocol, the live SC events in `P` number at most the live messages
/// times the live threads, and every event is on a live message.
#[trace("TC-668", "FR-223-AC-3")]
#[test]
fn the_sc_event_graph_stays_within_the_live_messages() {
    let case = no_both_zero_unit(&sc_loops());
    let system = case.system(&ra_main(), Ra::default()).expect("builds");
    let reached = reachable(&system);
    let mut most = 0;
    for state in &reached {
        let memory = state.state.memory();
        assert!(
            memory.live_events() <= memory.live_messages() * memory.live_threads(),
            "{} events over {} messages and {} threads",
            memory.live_events(),
            memory.live_messages(),
            memory.live_threads()
        );
        assert!(memory.events_are_live());
        most = most.max(memory.live_events());
    }
    assert!(most > 0, "the loop executes SC events");
}

/// The state keys of `system`, in exploration order.
fn keys(system: &ProtocolSystem<'_, Ra>) -> Vec<Vec<u8>> {
    reachable(system)
        .into_iter()
        .map(|state| state.key.as_bytes().to_vec())
        .collect()
}

/// FR-223-AC-4 (TC-668): running AC-1 and AC-3 twice gives equal state
/// counts and byte-equal keys; two behaviours that differ only in an SC
/// event since removed reach one state.
#[trace("TC-668", "FR-223-AC-4")]
#[test]
fn the_sc_event_graph_is_deterministic_and_coalesces_removed_events() {
    for body in [
        sb_unit(&sb_run("", "seq_cst", "seq_cst")),
        contracts() + &protocol("SB", &sc_loops()) + NO_BOTH_ZERO,
    ] {
        let case = Case::new(&body);
        let selection = if body.contains("Main") {
            ra_main()
        } else {
            ra_both()
        };
        let first = keys(&case.system(&selection, Ra::default()).expect("builds"));
        let second = keys(&case.system(&selection, Ra::default()).expect("builds"));
        assert!(!first.is_empty());
        assert_eq!(first, second);
    }

    // `b` loads `x` with `seq_cst` or with `acquire`, by the `choice` on an
    // event's record, then loads it again. When it has read `x0` and then
    // `x1`, the first load's SC event leaves with `x0`: both behaviours
    // reach the same states.
    let picked = format!(
        "event F by w as (f: Boolean) {{ true }}; \
         choice Pick by w visible (f) {{ case yes when {{ f }} {} case no when {{ not f }} {} }} {}",
        load_ordered("Lsc", "x", 1, "seq_cst"),
        load_ordered("Lacq", "x", 1, "acquire"),
        load_ordered("Lagain", "x", 2, "relaxed"),
    );
    let body = format!(
        "sequence Main {{ parallel Both {{ branch a {} branch b sequence B {{ {picked} }} }} \
         join all [a, b]; }}",
        put("Sx", "x", "release"),
    );
    let case = no_both_zero_unit(&body);
    let system = case.system(&ra_main(), Ra::default()).expect("builds");
    let reached = reachable(&system);
    let descendants = |from: usize| {
        let mut seen = BTreeSet::from([from]);
        let mut queue = VecDeque::from([from]);
        while let Some(at) = queue.pop_front() {
            for (_, next) in &reached[at].steps {
                if seen.insert(*next) {
                    queue.push_back(*next);
                }
            }
        }
        seen
    };
    let entered = |case_node: &str| -> BTreeSet<usize> {
        reached
            .iter()
            .flat_map(|state| state.steps.iter())
            .filter(|(transition, _)| {
                transition
                    .node()
                    .is_some_and(|node| node.ends_with(case_node))
            })
            .flat_map(|(_, next)| descendants(*next))
            .collect()
    };
    let (via_sc, via_acquire) = (entered("Lsc"), entered("Lacq"));
    let shared: BTreeSet<usize> = via_sc.intersection(&via_acquire).copied().collect();
    assert!(
        shared.iter().any(|at| {
            !reached[*at].state.memory().is_empty() && !joined(&system, &reached[*at].state)
        }),
        "the two behaviours meet inside the parallel"
    );
}

/// FR-229-AC-3 (TC-674): a `compare_exchange` on `x` at 0 that leaves it
/// unchanged applies as a load under `ra`: it adds no message and moves
/// only the acting thread's view. The other branch reads `x` so its enabled
/// footprint makes the location shared; its unrelated `y` store is local and
/// therefore has no ordering.
#[trace("TC-674", "FR-229-AC-3")]
#[test]
fn a_read_modify_write_that_changes_nothing_applies_as_a_load() {
    let cas = attempt("Cas", "w", "Cell::add", "acq_rel", "CasX, CasKeep");
    let body = format!(
        "{}pre CasX using v on M::Cell::add {{ self.id = 0 }}\n\
         post CasKeep using v on M::Cell::add {{ self.v = pre(self.v) }}\n{}{NO_BOTH_ZERO}",
        contracts(),
        protocol(
            "SB",
            &format!(
                "parallel Both {{ branch left sequence L {{ {cas} }} \
                 branch right sequence R {{ {} {} }} }} join all [left, right];",
                attempt("Lx", "c", "Core::read2", "", "ReadsX2, Read2"),
                put("Sy", "y", ""),
            ),
        ),
    );
    let case = Case::new(&body);
    let system = case.system(&ra_both(), Ra::default()).expect("builds");
    let x = cell_of(&case, &ra_both(), "x");
    let at_fork = forked(&system);
    let (cas_step, after) = step(&system, &at_fork, "Both/left/L/Cas", Some(0));
    let choice = cas_step.memory_choice().expect("a chosen message");
    assert_eq!((choice.read_depth, choice.slot_depth), (Some(0), None));
    assert_eq!(values(&after, &x), [0]);
    assert_eq!(after.memory().current(&branch("left"), &x), Some(0));
}

/// FR-229-AC-4 (TC-674), `ra` half: `Sx` is visible to a claim that reads
/// `x`; a load is not. A load of `y` by `left` and a store to `x` by
/// `right` are independent (distinct locations, distinct views), a load and
/// a store of one location are dependent through `msgs`, and two
/// `seq_cst` accesses are dependent through the SC event graph.
#[trace("TC-674", "FR-229-AC-4")]
#[test]
fn ra_steps_carry_message_and_view_footprints() {
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let system = case.system(&ra_both(), Ra::default()).expect("builds");
    let accesses = system.weak_accesses();
    let shared = |key: &str| {
        accesses
            .shared()
            .iter()
            .find(|location| accesses.cell(location).is_some_and(|cell| cell.key == key))
            .cloned()
            .expect("a shared location")
    };
    let x = shared("x");
    let at_fork = forked(&system);
    let footprint = |state: &RaState, node: &str, read: Option<u64>| {
        let (transition, _) = step(&system, state, node, read);
        (
            system
                .footprint(
                    state,
                    &transition,
                    &mut crate::route::TestRoot::new().exec(),
                )
                .expect("a footprint"),
            transition,
        )
    };
    let (store, sx) = footprint(&at_fork, "Both/left/L/Sx", None);
    let claim = ClaimReads {
        locations: BTreeSet::from([x.clone()]),
        anchors: BTreeSet::new(),
    };
    assert!(visible(&sx, &store, &claim), "a store to x is visible");
    // `Sx` by left and `Lx` by right meet at `msgs(x)`; the loads `Ly` and
    // `Lx` of two locations by two threads do not.
    let (_, stored_y) = step(&system, &at_fork, "Both/right/R/Sy", None);
    let (stored_x_first, _) = footprint(&stored_y, "Both/left/L/Sx", None);
    let (loaded_x_first, lx) = footprint(&stored_y, "Both/right/R/Lx", Some(0));
    assert!(
        !visible(&lx, &loaded_x_first, &claim),
        "a load of x is invisible"
    );
    assert!(
        !independent(&stored_x_first, &loaded_x_first),
        "Sx and Lx meet at x"
    );
    let (_, both) = step(&system, &stored_y, "Both/left/L/Sx", None);
    let (loaded_y, _) = footprint(&both, "Both/left/L/Ly", Some(0));
    let (loaded_x, _) = footprint(&both, "Both/right/R/Lx", Some(0));
    assert!(
        independent(&loaded_y, &loaded_x),
        "two loads of two locations by two threads"
    );

    // `seq_cst` accesses meet at the SC event graph.
    let sc = Case::new(&sb_unit(&sb_run("", "seq_cst", "seq_cst")));
    let system = sc.system(&ra_both(), Ra::default()).expect("builds");
    let at_fork = forked(&system);
    let (_, stored_x) = step(&system, &at_fork, "Both/left/L/Sx", None);
    let (_, both) = step(&system, &stored_x, "Both/right/R/Sy", None);
    let graph = |node: &str, read: Option<u64>| {
        let (transition, _) = step(&system, &both, node, read);
        system
            .footprint(
                &both,
                &transition,
                &mut crate::route::TestRoot::new().exec(),
            )
            .expect("a footprint")
    };
    assert!(!independent(
        &graph("Both/left/L/Ly", Some(0)),
        &graph("Both/right/R/Lx", Some(0))
    ));
}

/// ADR-027 FT-4 over `ProtocolSystem<Ra>` (ADR-025 MR-1): over `SB`, MP,
/// the fenced `SB`, the `seq_cst` `SB`, the `send` fixture, the RMW pair and
/// the two programs of SR-12255 FND-001 and FND-002 under `ra`, every pair of steps the footprints report independent
/// commutes.
#[trace("TC-661", "TC-674")]
#[test]
fn every_independent_pair_of_ra_steps_commutes() {
    let channel = "channel ch from w to w carries Boolean \
                   ordering unordered delivery unknown capacity 2 overflow block;";
    let sent = format!(
        "parallel Both {{ branch s sequence Sender {{ {} send Tx via ch as (tx: Boolean) {{ tx }}; }} \
         branch r sequence Recv {{ receive Rx via ch of s::Sender::Tx as (rx: Boolean) {{ true }}; {} }} }} \
         join all [s, r];",
        put("Sx", "x", "relaxed"),
        load_ordered("Lx", "x", 2, "relaxed"),
    );
    let add = |node: &str| attempt(node, "w", "Cell::add", "relaxed", "AddX, AddOne");
    let units = [
        (sb_unit(&sb_run("", "release", "acquire")), "SB::Both"),
        (
            contracts()
                + &protocol("SB", &message_passing("relaxed", "release", "acquire"))
                + NO_BOTH_ZERO,
            "SB::Main::Both",
        ),
        (sb_unit(&fenced_sb("seq_cst", "acquire")), "SB::Both"),
        (sb_unit(&sb_run("", "seq_cst", "seq_cst")), "SB::Both"),
        (
            contracts() + &protocol_with("SB", channel, &sent) + NO_BOTH_ZERO,
            "SB::Both",
        ),
        (
            contracts()
                + &protocol(
                    "SB",
                    &run(&[("a", vec![add("A1")]), ("b", vec![add("A2")])], ""),
                )
                + NO_BOTH_ZERO,
            "SB::Main::Both",
        ),
        // SR-12255 FND-001 and FND-002: a non-SC load whose collection
        // removes SC events, and a thread that fences twice.
        (
            contracts() + &protocol("SB", &removed_event_fixture()) + NO_BOTH_ZERO,
            "SB::Main::Both",
        ),
        (
            contracts() + &protocol("SB", &superseded_fence_fixture()) + NO_BOTH_ZERO,
            "SB::Main::Both",
        ),
    ];
    let expected_states = [23, 20, 32, 20, 16, 8, 105, 190];
    assert_eq!(units.len(), expected_states.len());
    let mut independent_pairs = 0;
    for ((body, parallel), expected) in units.iter().zip(expected_states) {
        let case = Case::new(body);
        let system = case
            .system(&[select(parallel, MemoryModelName::Ra)], Ra::default())
            .expect("builds");
        let reached = reachable(&system);
        assert_eq!(reached.len(), expected, "{body}");
        independent_pairs +=
            crate::protocol_footprint_support::assert_independent_steps_commute(&system, &reached);
    }
    assert!(independent_pairs > 0);
}

/// SR-12255 FND-001: thread `u` stores `X := 1`, stores `L := 1`, then loads
/// `L` twice; thread `t` stores `L := 2` and `L := 3` then `X := 2`, the
/// first and last `seq_cst`. Reading `a = 2`, `b = 3` and ending at `X = 1`
/// closes the psc cycle `y -po-> r -mo-> e -po-> x -mo-> y`, which RC11
/// forbids. When the loads move every running `cur(L)` past `r` and `e`,
/// their messages and so the events leave `P`; the predecessors of `y` must
/// still precede `x`. Locations: `X` is `x.v`, `L` is `y.v`.
fn removed_event_fixture() -> String {
    run(
        &[
            (
                "u",
                vec![
                    put_value("Y", "x", "StoreOne", "seq_cst"),
                    put_value("R", "y", "StoreOne", "seq_cst"),
                    load_ordered("A", "y", 1, "relaxed"),
                    load_ordered("B", "y", 2, "relaxed"),
                ],
            ),
            (
                "t",
                vec![
                    put_value("E", "y", "StoreTwo", "seq_cst"),
                    put_value("L3", "y", "StoreThree", "relaxed"),
                    put_value("X2", "x", "StoreTwo", "seq_cst"),
                ],
            ),
        ],
        &load_ordered("Fx", "x", 3, ""),
    )
}

/// The weak outcome of [`removed_event_fixture`]: `a = 2`, `b = 3`, `X = 1`.
static REMOVED_EVENT: Forbid = Forbid(|state, key| {
    register(state, key, "r1") == 2
        && register(state, key, "r2") == 3
        && register(state, key, "r3") == 1
});

/// SR-12255 FND-002: thread `b` stores `X := 1`, fences, releases `flag`,
/// fences again; `c` acquires `flag` (reads 1), fences, stores `Y := 1`; `d`
/// stores `Y := 2` then loads `X`. Reading `flag = 1` and `X = 0` and ending
/// at `Y = 2` closes `a -po-> f1 -hb-> x -po-> z -mo-> w -po-> v -rb-> a`.
/// `b`'s second fence must not make `c`'s fence forget the first one.
/// Locations: `X` is `x.v`, `Y` is `y.v`, `flag` is `x.w`.
fn superseded_fence_fixture() -> String {
    let flag_store = attempt("Flag", "w", "Cell::setw", "release", "IsXw, FlagOne");
    let flag_load = attempt("Acq", "c", "Core::read1", "acquire", "ReadsX1, ReadFlag1");
    run(
        &[
            (
                "b",
                vec![
                    put_value("A", "x", "StoreOne", "seq_cst"),
                    "fence F1 ordering seq_cst;".to_owned(),
                    flag_store,
                    "fence F2 ordering seq_cst;".to_owned(),
                ],
            ),
            (
                "c",
                vec![
                    flag_load,
                    "fence Fx ordering seq_cst;".to_owned(),
                    put_value("Z", "y", "StoreOne", "seq_cst"),
                ],
            ),
            (
                "d",
                vec![
                    put_value("W", "y", "StoreTwo", "seq_cst"),
                    load_ordered("V", "x", 2, "seq_cst"),
                ],
            ),
        ],
        &load_ordered("Fy", "y", 3, ""),
    )
}

/// The weak outcome of [`superseded_fence_fixture`]: `flag = 1`, `X = 0`,
/// `Y = 2`.
static SUPERSEDED_FENCE: Forbid = Forbid(|state, key| {
    register(state, key, "r1") == 1
        && register(state, key, "r2") == 0
        && register(state, key, "r3") == 2
});

/// SR-12255 FND-001 (PSC-4): an SC event that leaves `P` with its message
/// keeps its predecessors for its thread's later events on other locations.
#[trace("TC-668", "FR-223-AC-7")]
#[test]
fn a_removed_sc_event_still_precedes_its_threads_later_events() {
    let case = unit(&removed_event_fixture(), &REMOVED_EVENT);
    assert!(forbids(&case, &ra_main()));
}

/// SR-12255 FND-002 (PSC-4, PSC-6): `c`'s frontier names `b`'s first fence
/// when `b` fences again. The weak outcome stays forbidden: `c`'s fence
/// joins `S`, which holds `b`'s second fence, so the second fence precedes it
/// and the first one's edges follow through `po` (STD-247). This test passes
/// without a retention rule for the first fence; it pins that the outcome
/// is not admitted.
#[trace("TC-668")]
#[test]
fn a_thread_that_fences_twice_still_orders_another_threads_fence() {
    let case = unit(&superseded_fence_fixture(), &SUPERSEDED_FENCE);
    assert!(forbids(&case, &ra_main()));
}

/// The first sentence of FR-223-AC-10: a thread running two
/// `seq_cst` fences with no store between them, beside a thread that
/// fences nowhere, has the first fence absent from `P` after its second
/// fence.
#[trace("TC-668")]
#[test]
fn a_second_fence_with_no_store_between_removes_the_first_from_the_sc_event_graph() {
    let fences = vec![
        "fence F1 ordering seq_cst;".to_owned(),
        "fence F2 ordering seq_cst;".to_owned(),
    ];
    let reader = attempt("Acq", "c", "Core::read1", "", "ReadsX1, ReadFlag1");
    let case = no_both_zero_unit(&run(&[("a", fences), ("b", vec![reader])], ""));
    let system = case.system(&ra_main(), Ra::default()).expect("builds");
    let mut state = forked(&system);
    for (node, live) in [("F1", 1), ("F2", 1)] {
        state = step(&system, &state, &format!("Main/Both/a/A/{node}"), None).1;
        assert_eq!(state.memory().live_events(), live, "after {node}");
    }
}

/// FR-223-AC-10's release-message case: the release store between the fences
/// retains the first fence in its message view after the second fence runs.
#[trace("TC-668", "FR-223-AC-10")]
#[test]
fn a_release_message_keeps_the_first_sc_fence_live() {
    let program = run(
        &[
            (
                "a",
                vec![
                    "fence F1 ordering seq_cst;".to_owned(),
                    put_value("Flag", "x", "StoreOne", "release"),
                    "fence F2 ordering seq_cst;".to_owned(),
                ],
            ),
            ("b", vec![load_ordered("Read", "x", 1, "acquire")]),
        ],
        "",
    );
    let case = no_both_zero_unit(&program);
    let system = case.system(&ra_main(), Ra::default()).expect("builds");
    let mut state = forked(&system);
    state = step(&system, &state, "Main/Both/a/A/F1", None).1;
    state = step(&system, &state, "Main/Both/a/A/Flag", None).1;
    state = step(&system, &state, "Main/Both/a/A/F2", None).1;
    assert_eq!(state.memory().live_events(), 2);
}

/// SR-12255 FND-003 (MB-2): `max_messages` bounds the live messages after
/// garbage collection. `c` leaves four live messages of `x` while `a`'s
/// view is at the first; `a`'s store moves its view and collects, so no
/// choice of it exceeds the bound and nothing is cut.
#[trace("TC-670")]
#[test]
fn a_store_that_collection_brings_under_the_bound_is_not_cut() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = no_both_zero_unit(&run(
        &[
            ("a", vec![put_value("Sa", "x", "StoreOne", "relaxed")]),
            (
                "c",
                vec![
                    put_value("S1", "x", "StoreOne", "relaxed"),
                    put_value("S2", "x", "StoreTwo", "relaxed"),
                    put_value("S3", "x", "StoreThree", "relaxed"),
                ],
            ),
        ],
        "",
    ));
    let outcome = case.claim(&ra_main(), None);
    let ModelCheckOutcome::Holds { stats, .. } = &outcome else {
        panic!("{outcome:?}");
    };
    assert_eq!(stats.bound_limited, 0, "{stats:?}");
    let record = case.settle(&ra_main(), outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
}

/// FR-227-AC-2 (TC-672): `SB`'s `ra` counterexample names `Lx`'s message by
/// depth 1 and replays to `reproduced-with-evaluated-witness`. Changing
/// that depth to 2 refuses `invalid_runtime_input`/`invalid-value`;
/// changing a carried message view refuses `stale_dependency`/
/// `content-mismatch`.
#[trace("TC-672", "FR-227-AC-2")]
#[test]
fn an_ra_counterexample_replays_by_its_message_depths() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let ra = ra_both();
    assert_eq!(
        case.trace_subject(&ra).memory.model_of("SB::Both"),
        Some(MemoryModelName::Ra)
    );
    let outcome = case.claim(&ra, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("{outcome:?}");
    };
    // Each carried component is the memory member of the state its step
    // reaches.
    let system = case.system(&ra, Ra::default()).expect("builds");
    let mut state = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .expect("initial states settle")
        .remove(0);
    for step in &counterexample.prefix {
        state = system
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| *transition == step.transition)
            .map(|(_, next)| next)
            .expect("the step is enabled");
        let component = step
            .transition
            .memory_component()
            .expect("a step over a weak parallel carries its memory component");
        let text: Json = serde_json::from_str(component.as_str()).expect("JSON");
        assert_eq!(text, memory_member(&system, &state));
    }
    let record = case.settle(
        &ra,
        outcome_of(&counterexample),
        false,
        None,
        &mut output_owner,
    );
    assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");
    let replayed = case
        .replay(&ra, counterexample.as_ref().fixture_copy())
        .expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );

    // A depth the pre-state has no message at is refused.
    let last_load = counterexample
        .prefix
        .iter()
        .rposition(|step| {
            step.transition
                .memory_choice()
                .is_some_and(|choice| choice.read_depth == Some(1))
        })
        .expect("a load of the old message");
    let mut deeper = counterexample.as_ref().fixture_copy();
    deeper.prefix[last_load].transition =
        deeper.prefix[last_load]
            .transition
            .clone()
            .naming(Some(MemoryChoice {
                read_depth: Some(2),
                slot_depth: None,
            }));
    let Err(ReplayRefusal::ModelTrace(refusal)) = case.replay(&ra, deeper) else {
        panic!("a depth without a message refuses");
    };
    assert_eq!(
        (refusal.code().as_str(), refusal.cause()),
        ("invalid_runtime_input", "invalid-value"),
        "{refusal:?}"
    );

    // A carried component whose one message view differs from the
    // recomputed one is refused.
    let mut forged = counterexample.as_ref().fixture_copy();
    let carried = forged.prefix[2]
        .transition
        .memory_component()
        .expect("a carried component");
    let mut text: Json = serde_json::from_str(carried.as_str()).expect("JSON");
    let view = text["entries"]
        .as_array_mut()
        .expect("entries")
        .iter_mut()
        .find(|entry| entry["key"]["type"] == "messages")
        .expect("a messages entry")["value"]["elements"][1]["view"]["at"]["entries"][0]["value"]
        .take();
    let flipped = if view == "0" { "1" } else { "0" };
    text["entries"]
        .as_array_mut()
        .expect("entries")
        .iter_mut()
        .find(|entry| entry["key"]["type"] == "messages")
        .expect("a messages entry")["value"]["elements"][1]["view"]["at"]["entries"][0]["value"] =
        Json::String(flipped.to_owned());
    forged.prefix[2].transition = forged.prefix[2]
        .transition
        .clone()
        .carrying_memory(Some(CarriedComponent::from_text(text.to_string())));
    let Err(ReplayRefusal::ModelTrace(refusal)) = case.replay(&ra, forged) else {
        panic!("a forged memory component refuses");
    };
    assert!(
        matches!(*refusal, ModelTraceRefusal::MemoryComponent { step: 2, .. }),
        "{refusal:?}"
    );
    assert_eq!(
        (refusal.code().as_str(), refusal.cause()),
        ("stale_dependency", "content-mismatch")
    );
}

/// The outcome that carries `counterexample`.
fn outcome_of(
    counterexample: &TemporalCounterexample<ProtocolTransition>,
) -> ModelCheckOutcome<ProtocolTransition> {
    ModelCheckOutcome::Violated {
        counterexample: Box::new(counterexample.fixture_copy()),
        stats: Default::default(),
    }
}

/// A subject that resolves a `parallel` to `ra` is stepped by `Ra` alone,
/// and its record states `max_messages` 4, not reached.
#[trace("TC-667", "FR-222-AC-1")]
#[test]
fn a_proved_ra_run_states_its_message_bound() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = Case::new(&sb_unit(&fenced_sb("seq_cst", "seq_cst")));
    let outcome = case.claim(&ra_both(), None);
    let record = case.settle(&ra_both(), outcome, false, None, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
    assert_eq!(
        record.memory_bound(),
        Some(StatedMemoryBound {
            bound: MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value: 4,
            },
            reached: false,
        })
    );
}

/// FR-222-AC-5 (TC-667): a relaxed store/load loop remains proved with one
/// live message when `max_messages` is one. FR-229-AC-6 (TC-674): a guarded
/// store and load are enabled from the messages their views permit.
#[trace("TC-667", "FR-222-AC-5", "TC-674", "FR-229-AC-6")]
#[test]
fn a_looping_ra_store_and_load_reuses_collected_message_keys() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let loop_body = format!(
        "sequence Main {{ parallel Both {{ branch left sequence L {{ \
         repeat Loop by w visible () while {{ true }} sequence Body {{ {} {} }} }} \
         branch right sequence R {{ }} }} join all [left, right]; }}",
        put("Sx", "x", "relaxed"),
        load_ordered("Lx", "x", 2, "relaxed"),
    );
    let unit = String::from("pre IsX using v on M::Cell::set { self.id = 0 }\n\
         post StoreOne using v on M::Cell::set { self.v = 1 }\n\
         pre ReadsX2 using v on M::Core::read2 { c.id = 0 }\n\
         post Read2 using v on M::Core::read2 { self.r2 = pre(c.v) }\n")
        + &protocol("SB", &loop_body)
        + "temporal Safe using t0 over (k: M::Core) clock \"model-steps\" on origin { always holds(true) }\n";
    let case = Case::new(&unit);
    let selection = ra_main();
    let clause = case.checked.checked().temporal_clauses()[0].clause();
    let outcome = case.check_bounded(
        &selection,
        ModelCheckItem::Clause {
            clause,
            letters: case.letters,
        },
        None,
        Some(1),
        None,
    );
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let record =
        case.settle_with_messages(&selection, outcome, false, None, Some(1), &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
    assert_eq!(
        record.memory_bound(),
        Some(StatedMemoryBound {
            bound: MemoryBound {
                member: MemoryBoundMember::MaxMessages,
                value: 1,
            },
            reached: false,
        })
    );

    let guarded_body = format!(
        "parallel Both {{ branch left sequence L {{ \
         repeat Loop by w visible () while {{ true }} sequence Body {{ {} {} }} }} \
         branch right sequence R {{ {} }} }} \
         join all [left, right];",
        attempt("S0", "w", "Cell::set", "relaxed", "IsX, IsZero, SetZero",),
        load_ordered("L1", "x", 2, "relaxed"),
        put("S1", "x", "relaxed"),
    );
    let guarded_unit = String::from(
        "pre IsX using v on M::Cell::set { self.id = 0 }\n\
         pre IsZero using v on M::Cell::set { self.v = 0 }\n\
         post SetZero using v on M::Cell::set { self.v = 0 }\n\
         post StoreOne using v on M::Cell::set { self.v = 1 }\n\
         pre ReadsX2 using v on M::Core::read2 { c.id = 0 and c.v = 1 }\n\
         post Read2 using v on M::Core::read2 { self.r2 = pre(c.v) }\n",
    ) + &protocol("SB", &guarded_body);
    let guarded_case = Case::new(&guarded_unit);
    let guarded_system = guarded_case
        .system(&ra_both(), Ra::default())
        .expect("guarded RA system builds");
    let x = cell_of(&guarded_case, &ra_both(), "x");
    let at_fork = forked(&guarded_system);
    let (_, after_second_branch_store) = step(&guarded_system, &at_fork, "Both/right/R/S1", None);
    assert_eq!(values(&after_second_branch_store, &x), [0, 1]);
    let successors = guarded_system
        .successors(
            &after_second_branch_store,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("guarded successors expand")
        .successors;
    let (guarded_store, after_guarded_store) = successors
        .iter()
        .find(|(transition, _)| {
            transition.node().is_some_and(|node| node.ends_with("/S0"))
                && transition
                    .memory_choice()
                    .is_some_and(|choice| choice.read_depth == Some(1))
        })
        .cloned()
        .expect("the guarded x = 0 store reads the current x = 0 message");
    assert_eq!(
        guarded_store
            .memory_choice()
            .and_then(|choice| choice.read_depth),
        Some(1)
    );
    let (guarded_load, after_guarded_load) = guarded_system
        .successors(
            &after_guarded_store,
            &mut crate::route::TestRoot::new().exec(),
        )
        .expect("guarded load choices expand")
        .successors
        .into_iter()
        .find(|(transition, _)| {
            transition.node().is_some_and(|node| node.ends_with("/L1"))
                && transition
                    .memory_choice()
                    .is_some_and(|choice| choice.read_depth == Some(0))
        })
        .expect("the guarded load of x = 1 is enabled from the same checkpoint");
    assert_eq!(
        guarded_load
            .memory_choice()
            .and_then(|choice| choice.read_depth),
        Some(0)
    );
    assert_eq!(register(after_guarded_load.model(), "core", "r2"), 1);
    assert!(!guarded_system
        .successors(
            &after_guarded_load,
            &mut crate::route::TestRoot::new().exec()
        )
        .expect("next guarded iteration expands")
        .successors
        .iter()
        .any(|(transition, _)| transition.node().is_some_and(|node| node.ends_with("/S0"))));
}

/// Both native constructors keep the original admitted model even when the
/// first candidate charge stops construction; a sufficient bound owns it in
/// the successfully constructed system instead. Both routes retain the SAME
/// generated first precheck state and reuse it for repeated classification.
#[trace("FR-226-AC-13", "FR-940-AC-6", "FR-220-AC-11")]
#[test]
fn native_protocol_construction_retains_its_model_on_both_routes() {
    use fsl_eval::simulation::model::{ModelSystem, PackageModelInput};
    use fsl_eval::simulation::protocol::{ProtocolRefusal, ResolvedMemory};
    use fsl_eval::simulation::{InitialStream, SubjectSystem};
    use fsl_package::{AnalysisView, BarePackage, BareSupply, EmitLimits, V2ReadLimits};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let case = Case::new(&sb_unit(&sb_run("", "release", "acquire")));
    let selected = ra_both();
    let source = case.subject(&selected);
    let emission = fsl_package::emit(
        case.checked(),
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the actual checked package emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &case.documents.packages,
        V2ReadLimits::fixture(),
    )
    .expect("strict byte admission");
    let admission_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, admission_storage) =
        V2ReadLimits::fixture().execution_resources(admission_bounds.cancel());
    let identities =
        fsl_package::identity_rows(&emission, &admitted, admission_bounds, &admission_storage)
            .expect("native identity rows");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, admission_bounds, &admission_storage)
            .expect("native equality witness");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            admission_bounds,
            &admission_storage,
        )
        .expect("the same admitted package owns the supply");
    let input = PackageModelInput::of_bounded(
        &bare,
        &case.documents.packages,
        ModelNormalizationLimits::default(),
        admission_bounds,
        &admission_storage,
    )
    .expect("the native package input");
    let mut package = case.subject(&selected);
    package.model.simulation.input = input.input();
    assert!(package.model.simulation.source_package().is_none());
    package.memory = ResolvedMemory::resolve_package(
        &bare
            .protocol_execution_named("SB")
            .expect("admitted selection")
            .expect("SB"),
        &selected,
    )
    .expect("the actual selected package memory");

    for (subject, package_route) in [(&source, false), (&package, true)] {
        assert_eq!(
            subject.memory.model_of("SB::Both"),
            Some(MemoryModelName::Ra)
        );
        for cap in [0, 1_000_000] {
            let route = crate::route::TestRoot::new();
            let mut simulation = subject.model.simulation.clone();
            simulation.limits.expansion.max_candidates = cap;
            let model = ModelSystem::new(simulation, &mut route.exec())
                .expect("the original model admits before protocol classification");
            let root = model
                .generated_initial()
                .next_with(&mut route.exec())
                .expect("the actual supplied native observation")
                .expect("the original native observation constructs a state");
            let (_, before) = SubjectSystem::state_key(&model, &root, &route.exec())
                .expect("the original native key");
            let types = model.input().types;
            let inspect = |retained: &ModelSystem<'_>| {
                if package_route {
                    assert!(retained.source_package().is_none());
                } else {
                    assert!(std::ptr::eq(
                        retained
                            .source_package()
                            .expect("the original source owner"),
                        case.checked(),
                    ));
                }
                assert!(std::ptr::eq(retained.input().types, types));
                assert_eq!(retained.generated_initial_count(), 2,
                    "one explicit fixture root and the one original precheck root; source/package consumers do not regenerate it");
                assert_eq!(
                    SubjectSystem::state_key(retained, &root, &route.exec())
                        .expect("the retained model reads its own original state")
                        .1,
                    before
                );
            };
            let finish = |result: Result<ProtocolSystem<'_, Ra>, ProtocolRefusal>,
                          recovered: Option<ModelSystem<'_>>| {
                match result {
                    Ok(system) => {
                        assert_ne!(
                            cap, 0,
                            "a zero candidate bound cannot classify the first attempt"
                        );
                        assert!(
                            recovered.is_none(),
                            "the successful system owns the one model"
                        );
                        inspect(system.model());
                        let retained = system.model();
                        let generated = retained.generated_initial_count();
                        let repeated = if package_route {
                            let package_input = input.input();
                            let program =
                                fsl_eval::simulation::protocol::PackageProtocolProgram::new(
                                    &package_input,
                                    "SB",
                                    &selected,
                                    &route.exec(),
                                )
                                .expect("the same admitted package protocol");
                            let capacities =
                                fsl_eval::simulation::protocol::Capacities::admit_input(
                                    &package_input,
                                    "SB",
                                    &subject.capacities,
                                )
                                .expect("the original package capacities");
                            fsl_eval::simulation::protocol::classify_package_accesses(
                                retained,
                                &program,
                                &subject.over,
                                fsl_eval::simulation::protocol::ClassificationMode::Contracted,
                                &capacities,
                                &mut route.exec(),
                            )
                            .expect("repeat the same native package classification")
                        } else {
                            fsl_eval::simulation::protocol::classify_accesses(
                                retained,
                                case.checked().checked().protocol("SB").expect("SB"),
                                &subject.memory,
                                &subject.over,
                                &subject.capacities,
                                fsl_eval::simulation::protocol::ClassificationMode::Contracted,
                                &mut route.exec(),
                            )
                            .expect("repeat the same native source classification")
                        };
                        assert_eq!(repeated.shared(), system.weak_accesses().shared());
                        assert_eq!(retained.generated_initial_count(), generated,
                                "classification borrows the retained first state rather than running its generator again");
                    }
                    Err(ProtocolRefusal::Stopped(stop)) => {
                        assert_eq!(cap, 0);
                        assert_eq!(
                            stop.setting,
                            Some(fsl_replay::ModelCheckLimit::MaxCandidates.setting())
                        );
                        inspect(
                            &recovered.expect(
                                "the original admitted model survives its construction stop",
                            ),
                        );
                    }
                    Err(other) => {
                        panic!("expected the actual first candidate denial, got {other:?}")
                    }
                }
            };
            if package_route {
                ProtocolSystem::new_package_with_model_recovery(
                    model,
                    subject,
                    Ra::default(),
                    None,
                    &mut route.exec(),
                    finish,
                );
            } else {
                ProtocolSystem::new_with_model_recovery(
                    model,
                    subject,
                    Ra::default(),
                    None,
                    &mut route.exec(),
                    finish,
                );
            }
        }
    }
}
