// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-101: finite exploration and seeded sampling through the public
//! entries, `explore_request` and `sample_request`. Traces to TC-439,
//! TC-453, TC-454, TC-455, TC-474 and TC-536.
//!
//! `EdgeGraph` is a toy `TransitionSystem` over `String`-labelled states: its
//! key is the label itself, and its transitions are an explicit, authored
//! edge list the graph filters by source label. The engine orders both
//! initial states and each parent's successors itself (FR-101-AC-1,
//! FR-101-AC-9); nothing here is pre-sorted.

use crate::support::route;
use std::cell::Cell;

use filament_canonical::{Document, FixedShape};
use filament_exact::NodeKey;
use filament_exact::{Integer, IntegerInterval, ValueType};
use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, InternalFault};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::simulation::{
    explore_request, replay, sample_request, sample_request_until, Expansion, ExpansionFailure,
    ExplorationLimits, Limit, NotSimulated, Outcome, ReplayError, SampleRequest, StopReason, Trace,
    TransitionSystem,
};
use fsl_foundation::bound::DomainKind;
use fsl_foundation::diagnostic::{LimitExceeded, LimitKind};
use fsl_foundation::NonEmptyVec;
use fsl_semantics::family::ClassifyFailure;
use ix_trace_rs::trace;
use serde::Serialize;

/// A `{"type":"transition","operation":"<qualified-name>",
/// "arguments":[<encoded>, ...]}` transition identity (FSpec FR-181's typed
/// canonical form).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, FixedShape)]
struct Transition {
    #[serde(rename = "type")]
    kind: &'static str,
    operation: String,
    arguments: Vec<Argument>,
}

/// One typed argument value; only the `integer` form this file's fixtures
/// need.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, FixedShape)]
#[serde(tag = "type")]
enum Argument {
    #[serde(rename = "integer")]
    Integer { value: String },
}

/// A transition named `name` with no arguments.
fn op(name: &str) -> Transition {
    Transition {
        kind: "transition",
        operation: name.to_owned(),
        arguments: vec![],
    }
}

/// A transition named `name` applied to one decimal integer argument.
fn op_int(name: &str, value: i64) -> Transition {
    Transition {
        kind: "transition",
        operation: name.to_owned(),
        arguments: vec![Argument::Integer {
            value: value.to_string(),
        }],
    }
}

/// The full RFC 8785 state key of a `String`-keyed `EdgeGraph` state.
fn key(label: &str) -> fsl_eval::simulation::StateKey {
    let bytes = filament_canonical::to_vec(label, filament_canonical::Limits::new(u64::MAX))
        .expect("a string encodes");
    fsl_eval::simulation::StateKey::from_canonical_bytes(bytes)
}

/// An authored, unsorted edge list over `String`-labelled states: the
/// engine's own job is to order both `initial()` and each state's
/// `successors()` (FR-101), so this fixture preserves no order of its own.
struct EdgeGraph {
    initial: Vec<String>,
    edges: Vec<(String, Transition, String)>,
    /// Findings each listed state's expansion returns, in order.
    findings: Vec<(String, String)>,
    /// States whose expansion returns `ExpansionFailure` with this cause.
    stops: Vec<(String, CatalogCode)>,
    /// Findings each listed state reports when evaluated for findings alone.
    stopped_findings: Vec<(String, String)>,
    /// The state whose expansion raises `reached`.
    cancel_at: Option<String>,
    /// Set once that expansion happened; the caller's poll reads it.
    reached: std::cell::Cell<bool>,
}

impl EdgeGraph {
    /// Build from short-lived label references, owning a copy of each.
    fn new(initial: Vec<&str>, edges: Vec<(&str, Transition, &str)>) -> Self {
        Self::from_owned(
            initial.into_iter().map(str::to_owned).collect(),
            edges
                .into_iter()
                .map(|(from, transition, to)| (from.to_owned(), transition, to.to_owned()))
                .collect(),
        )
    }

    /// Build from already-owned labels, for a fixture that formats them.
    fn from_owned(initial: Vec<String>, edges: Vec<(String, Transition, String)>) -> Self {
        Self {
            initial,
            edges,
            findings: vec![],
            stops: vec![],
            stopped_findings: vec![],
            cancel_at: None,
            reached: std::cell::Cell::new(false),
        }
    }

    /// The same graph, whose expansion of `state` raises the flag the
    /// caller's poll cancels on.
    fn cancelling_at(mut self, state: &str) -> Self {
        self.cancel_at = Some(state.to_owned());
        self
    }

    /// The same graph, whose expansion of `state` also returns `finding`.
    fn with_finding(mut self, state: &str, finding: &str) -> Self {
        self.findings.push((state.to_owned(), finding.to_owned()));
        self
    }

    /// The same graph, whose `state` reports `finding` when evaluated for
    /// findings alone.
    fn with_stopped_finding(mut self, state: &str, finding: &str) -> Self {
        self.stopped_findings
            .push((state.to_owned(), finding.to_owned()));
        self
    }

    /// The same graph, whose expansion of `state` stops with `cause`.
    fn with_stop(mut self, state: &str, cause: CatalogCode) -> Self {
        self.stops.push((state.to_owned(), cause));
        self
    }
}

impl TransitionSystem for EdgeGraph {
    type State = String;
    type TransitionId = Transition;
    type Key = String;
    type Finding = String;

    type InitialError = std::convert::Infallible;

    fn initial_iter(
        &self,
    ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_ {
        fsl_eval::simulation::Plain(self.initial.iter().cloned().map(Ok))
    }

    fn key(&self, state: &String) -> String {
        state.clone()
    }

    fn successors(
        &self,
        state: &String,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Expansion<Transition, String, String>, ExpansionFailure> {
        if self.cancel_at.as_ref() == Some(state) {
            self.reached.set(true);
        }
        if let Some((_, cause)) = self.stops.iter().find(|(at, _)| at == state) {
            return Err(ExpansionFailure::fault(*cause));
        }
        Ok(Expansion {
            successors: self
                .edges
                .iter()
                .filter(|(from, _, _)| from == state)
                .map(|(_, transition, to)| (transition.clone(), to.clone()))
                .collect(),
            findings: self
                .findings
                .iter()
                .filter(|(at, _)| at == state)
                .map(|(_, finding)| finding.clone())
                .collect(),
        })
    }

    fn state_findings(
        &self,
        state: &String,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Option<Result<Vec<String>, ExpansionFailure>> {
        let found: Vec<String> = self
            .stopped_findings
            .iter()
            .filter(|(at, _)| at == state)
            .map(|(_, finding)| finding.clone())
            .collect();
        (!found.is_empty()).then_some(Ok(found))
    }
}

/// An FR-181 `simulation-state` envelope whose `semantic` member is a bare
/// `float64` and whose other five members are empty maps (FR-101-AC-2).
fn float64_envelope(bits: &str) -> Document {
    let envelope = serde_json::json!({
        "type": "simulation-state",
        "semantic": {"type": "float64", "bits": bits},
        "control": {"type": "map", "entries": []},
        "queues": {"type": "map", "entries": []},
        "roles": {"type": "map", "entries": []},
        "observations": {"type": "map", "entries": []},
        "bounds": {"type": "map", "entries": []},
    });
    let text = serde_json::to_vec(&envelope).expect("an envelope serializes");
    filament_canonical::read(&text, u64::MAX).expect("an envelope reads")
}

/// A `TransitionSystem` over pre-built envelope states, addressed by index.
struct EnvelopeGraph {
    states: Vec<Document>,
    edges: Vec<(usize, usize)>,
}

impl TransitionSystem for EnvelopeGraph {
    type State = usize;
    type TransitionId = Transition;
    type Key = Document;
    type Finding = ();

    type InitialError = std::convert::Infallible;

    fn initial_iter(
        &self,
    ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_ {
        fsl_eval::simulation::Plain(std::iter::once(Ok(0)))
    }

    fn key(&self, state: &usize) -> Document {
        self.states[*state].clone()
    }

    fn successors(
        &self,
        state: &usize,
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Expansion<Transition, usize, ()>, ExpansionFailure> {
        Ok(Expansion {
            successors: self
                .edges
                .iter()
                .filter(|(from, _)| from == state)
                .map(|&(_, to)| (op("next"), to))
                .collect(),
            findings: vec![],
        })
    }
}

/// A `TransitionSystem` whose one initial state has no successors, and
/// which counts every `TransitionSystem` method call it receives
/// (TC-454-step-8, TC-455-step-4).
struct RecordingSystem {
    calls: Cell<u32>,
}

impl RecordingSystem {
    fn new() -> Self {
        Self {
            calls: Cell::new(0),
        }
    }

    fn calls(&self) -> u32 {
        self.calls.get()
    }
}

impl TransitionSystem for RecordingSystem {
    type State = ();
    type TransitionId = Transition;
    type Key = ();
    type Finding = ();

    type InitialError = std::convert::Infallible;

    fn initial_iter(
        &self,
    ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_ {
        self.calls.set(self.calls.get() + 1);
        fsl_eval::simulation::Plain(std::iter::once(Ok(())))
    }

    fn key(&self, _state: &()) {
        self.calls.set(self.calls.get() + 1);
    }

    fn successors(
        &self,
        _state: &(),
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Expansion<Transition, (), ()>, ExpansionFailure> {
        self.calls.set(self.calls.get() + 1);
        Ok(no_successors())
    }
}

/// A `TransitionSystem` whose state key is a bare integer (FR-101-AC-11): a
/// `u64` above `2^53` has no exact `f64` representation, so `quire-
/// canonical` refuses to encode it as an RFC 8785 JCS number.
struct BigIntKeyGraph {
    key: u64,
}

impl TransitionSystem for BigIntKeyGraph {
    type State = ();
    type TransitionId = Transition;
    type Key = u64;
    type Finding = ();

    type InitialError = std::convert::Infallible;

    fn initial_iter(
        &self,
    ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_ {
        fsl_eval::simulation::Plain(std::iter::once(Ok(())))
    }

    fn key(&self, _state: &()) -> u64 {
        self.key
    }

    fn successors(
        &self,
        _state: &(),
        _ctx: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<Expansion<Transition, (), ()>, ExpansionFailure> {
        Ok(no_successors())
    }
}

/// An expansion with no successors and no findings.
fn no_successors<S>() -> Expansion<Transition, S, ()> {
    Expansion {
        successors: vec![],
        findings: vec![],
    }
}

fn empty_types() -> TypeEnvironment {
    crate::kernel::type_environment([], []).expect("an empty type environment admits")
}

fn generous_limits() -> ExplorationLimits {
    ExplorationLimits {
        max_states: usize::MAX,
        max_transitions: usize::MAX,
    }
}

/// `explore_request` with no horizon, keeping only the outcome.
fn explore_outcome<S: TransitionSystem>(
    system: &S,
    domains: &[(NodeKey, &ValueType)],
    types: &TypeEnvironment,
    position_limit: u64,
    limits: ExplorationLimits,
    poll: impl FnMut() -> bool,
) -> Result<Outcome, NotSimulated> {
    explore_request(
        system,
        domains,
        types,
        position_limit,
        limits,
        IdentityLimits::default(),
        None,
        poll,
        &mut route::root(&route::bounds()),
    )
    .map(|exploration| exploration.outcome)
}

/// `explore_request` over no domains with horizon `max_depth`, keeping only
/// the outcome.
fn explore_to_horizon<S: TransitionSystem>(
    system: &S,
    limits: ExplorationLimits,
    max_depth: usize,
) -> Outcome {
    explore_request(
        system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        limits,
        IdentityLimits::default(),
        Some(max_depth),
        never_cancels,
        &mut route::root(&route::bounds()),
    )
    .expect("bounded domains explore")
    .outcome
}

fn never_cancels() -> bool {
    false
}

const NO_DOMAINS: &[(NodeKey, &ValueType)] = &[];

/// The `filament.simulation.sampler/v1` `DefinitionRef` TC-454's vectors run
/// under.
fn sampler_ref() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("a valid DefinitionRef")
}

// ---------------------------------------------------------------------------
// TC-453: canonical successor order, initial-state order and the state key.
// ---------------------------------------------------------------------------

/// TC-453 step 1, FR-101-AC-1: successors are visited in ascending
/// transition-identity byte order, not the system's own authored order: `z`
/// is authored before `a`, but `a` sorts first.
#[trace("TC-453", "FR-101-AC-1")]
#[test]
fn canonical_order_sorts_successors_by_transition_identity_bytes() {
    // `a`'s post-state key ("9") sorts greater than `z`'s ("3"): a frontier
    // of [key("9"), key("3")] can only come from ordering by transition
    // identity (a before z), never from sorting by post-state key (which
    // would put z's smaller key first).
    let system = EdgeGraph::new(vec!["0"], vec![("0", op("z"), "3"), ("0", op("a"), "9")]);
    let outcome = explore_to_horizon(&system, generous_limits(), 1);
    assert_eq!(
        outcome,
        Outcome::BoundReached {
            stats: fsl_eval::simulation::Stats {
                states: 3,
                transitions: 2,
                depth: 1,
            },
            depth: 1,
            frontier: vec![key("9"), key("3")],
        }
    );
}

/// TC-453 step 2, FR-101-AC-1: an integer argument's decimal-string bytes
/// decide the order, not its numeric value: `step(10)`'s argument
/// `"value":"10"` sorts before `step(9)`'s `"value":"9"`.
#[trace("TC-453", "FR-101-AC-1")]
#[test]
fn canonical_order_sorts_integer_arguments_by_decimal_string_bytes() {
    let system = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op_int("step", 9), "nine"),
            ("0", op_int("step", 10), "ten"),
        ],
    );
    let outcome = explore_to_horizon(&system, generous_limits(), 1);
    let Outcome::BoundReached { frontier, .. } = outcome else {
        panic!("expected BoundReached, got {outcome:?}");
    };
    assert_eq!(frontier, vec![key("ten"), key("nine")]);
}

/// TC-453 step 3, FR-101-AC-1: two successors with the same transition
/// identity are ordered by ascending post-state key bytes, even when the
/// system lists the larger key first.
#[trace("TC-453", "FR-101-AC-1")]
#[test]
fn canonical_order_breaks_ties_by_ascending_state_key_bytes() {
    let system = EdgeGraph::new(vec!["0"], vec![("0", op("x"), "b"), ("0", op("x"), "a")]);
    let outcome = explore_to_horizon(&system, generous_limits(), 1);
    let Outcome::BoundReached { frontier, .. } = outcome else {
        panic!("expected BoundReached, got {outcome:?}");
    };
    assert_eq!(frontier, vec![key("a"), key("b")]);
}

/// TC-453 step 4, FR-101-AC-9: several distinct initial states are all
/// admitted when the cap allows, and a duplicate coalesces into one state.
#[trace("TC-453", "FR-101-AC-9")]
#[test]
fn several_initial_states_are_all_admitted_when_the_cap_allows() {
    let system = EdgeGraph::new(vec!["0", "1", "2"], vec![]);
    let outcome = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        outcome,
        Outcome::Exhaustive(fsl_eval::simulation::Stats {
            states: 3,
            transitions: 0,
            depth: 0,
        })
    );
}

/// TC-453 step 4, FR-101-AC-9: a duplicate initial state coalesces with its
/// first occurrence.
#[trace("TC-453", "FR-101-AC-9")]
#[test]
fn duplicate_initial_states_coalesce_to_one_state() {
    let system = EdgeGraph::new(vec!["0", "0", "1"], vec![]);
    let outcome = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        outcome,
        Outcome::Exhaustive(fsl_eval::simulation::Stats {
            states: 2,
            transitions: 0,
            depth: 0,
        })
    );
}

/// TC-453 step 4, FR-101-AC-9, as written: three distinct initial states
/// listed in descending state-key order, with one repeated. `max_states` 3
/// admits all three distinct states; the `max_depth` 0 horizon then stops
/// the run before any of them expands, `BoundReached{depth: 0}` (not
/// `Bounded` at `Limit::States`, which `max_states` 3 never reaches), with
/// the frontier in ascending key order regardless of the system's
/// descending listing.
#[trace("TC-453", "FR-101-AC-9")]
#[test]
fn several_initial_states_in_descending_order_reach_the_horizon_at_depth_zero() {
    let system = EdgeGraph::new(vec!["c", "b", "a", "a"], vec![]);
    let outcome = explore_to_horizon(
        &system,
        ExplorationLimits {
            max_states: 3,
            ..generous_limits()
        },
        0,
    );
    assert_eq!(
        outcome,
        Outcome::BoundReached {
            stats: fsl_eval::simulation::Stats {
                states: 3,
                transitions: 0,
                depth: 0,
            },
            depth: 0,
            frontier: vec![key("a"), key("b"), key("c")],
        }
    );
}

/// TC-453 step 5: level-2 parents keep their FIFO discovery order, not a
/// re-sort by key -- even though `key(1) > key(2)` and `key(3) > key(4)`,
/// a cancellation raised while `c` expands still stops after state 1's own
/// child (discovered through transition `a`, which sorts before `b`).
#[trace("TC-453", "FR-101-AC-1")]
#[test]
fn cancellation_frontier_keeps_fifo_order_not_key_order() {
    // 0 -a-> "d" -> "b"   (key("d") > key("c"), key("b") > key("a"))
    // 0 -b-> "c" -> "a"
    let system = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("a"), "d"),
            ("0", op("b"), "c"),
            ("d", op("x"), "b"),
            ("c", op("x"), "a"),
        ],
    )
    .cancelling_at("c");
    let outcome = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        || system.reached.get(),
    )
    .expect("bounded domains explore");
    let Outcome::Cancelled {
        frontier, cause, ..
    } = outcome
    else {
        panic!("expected Cancelled, got {outcome:?}");
    };
    assert_eq!(frontier, vec![key("b"), key("a")]);
    assert_eq!(cause, CatalogCode::new("cancelled", "caller-cancelled"));
}

/// TC-453 step 6, FR-101-AC-2: the signed-zero and distinct-NaN-payload
/// float64 states remain distinct.
#[trace("TC-453", "FR-101-AC-2")]
#[test]
fn float64_state_keys_stay_distinct() {
    for (a, b) in [
        ("0000000000000000", "8000000000000000"),
        ("7ff8000000000000", "7ff8000000000001"),
    ] {
        let system = EnvelopeGraph {
            states: vec![float64_envelope(a), float64_envelope(b)],
            edges: vec![(0, 1)],
        };
        let outcome = explore_outcome(
            &system,
            NO_DOMAINS,
            &empty_types(),
            1000,
            generous_limits(),
            never_cancels,
        )
        .expect("bounded domains explore");
        let Outcome::Exhaustive(stats) = outcome else {
            panic!("expected Exhaustive, got {outcome:?}");
        };
        assert_eq!(stats.states, 2, "{a} and {b} must remain two states");
    }
}

/// TC-453 step 9, FR-101-AC-11: a `TransitionSystem::Key` with no RFC 8785
/// encoding -- a `u64` above the exact-double range, `2^53` -- refuses
/// `NotSimulated::KeyEncoding` from `explore_request` and `sample_request`,
/// and `ReplayError::KeyEncoding` from `replay`, instead of aborting the
/// process. `TransitionSystem` is a public trait; an implementer can hand
/// the engine a value it cannot canonically encode.
#[trace("TC-453", "FR-101-AC-11")]
#[test]
fn a_key_with_no_rfc_8785_encoding_refuses_instead_of_panicking() {
    let system = BigIntKeyGraph {
        key: (1u64 << 53) + 1,
    };
    let explore_error = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect_err("an unencodable key refuses");
    assert!(matches!(explore_error, NotSimulated::KeyEncoding(_)));

    let sample_error = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        0,
        0,
        1,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect_err("an unencodable key refuses");
    assert!(matches!(sample_error, NotSimulated::KeyEncoding(_)));

    let trace: Trace<Transition, ()> = Trace {
        initial: key("anything"),
        steps: vec![],
        findings: vec![],
        provenance: None,
    };
    let replay_error = replay(
        &system,
        &trace,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect_err("an unencodable key refuses");
    assert!(matches!(replay_error, ReplayError::KeyEncoding(_)));
}

/// TC-453 step 7, FR-101-AC-2: two distinct paths that reach an equal state
/// key coalesce into one state.
#[trace("TC-453", "FR-101-AC-2")]
#[test]
fn key_equal_coalescing_merges_two_paths_to_the_same_state() {
    let system = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("left"), "1"),
            ("0", op("right"), "2"),
            ("1", op("merge"), "3"),
            ("2", op("merge"), "3"),
        ],
    );
    let outcome = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        outcome,
        Outcome::Exhaustive(fsl_eval::simulation::Stats {
            states: 4,
            transitions: 4,
            depth: 2,
        })
    );
}

/// TC-453 step 8, FR-101-AC-9: initial states are admitted in ascending
/// state-key order, whatever order the system lists them in; a `max_states`
/// cap during admission puts every initial state's key in the frontier,
/// in canonical order.
#[trace("TC-453", "FR-101-AC-9")]
#[test]
fn state_limit_on_initial_states_admits_in_canonical_order() {
    let system = EdgeGraph::new(vec!["d", "b", "a", "c"], vec![]);
    let outcome = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits {
            max_states: 2,
            ..generous_limits()
        },
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        outcome,
        Outcome::Bounded {
            stats: fsl_eval::simulation::Stats {
                states: 2,
                transitions: 0,
                depth: 0,
            },
            frontier: vec![key("a"), key("b"), key("c"), key("d")],
            limit: Limit::States(2),
        }
    );

    let zero_cap = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits {
            max_states: 0,
            ..generous_limits()
        },
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        zero_cap,
        Outcome::Bounded {
            stats: fsl_eval::simulation::Stats {
                states: 0,
                transitions: 0,
                depth: 0,
            },
            frontier: vec![key("a"), key("b"), key("c"), key("d")],
            limit: Limit::States(0),
        }
    );

    let no_initial = EdgeGraph::new(vec![], vec![]);
    let empty = explore_outcome(
        &no_initial,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        empty,
        Outcome::Exhaustive(fsl_eval::simulation::Stats {
            states: 0,
            transitions: 0,
            depth: 0,
        })
    );
}

// ---------------------------------------------------------------------------
// TC-455: stopped explorations stay incomplete; requires-bound.
// ---------------------------------------------------------------------------

/// TC-455 step 1, FR-101-AC-6: a run the poll cancels returns `Cancelled`
/// with the caller-cancelled cause and the unexplored frontier, never
/// `Exhaustive` or `Bounded`.
#[trace("TC-455", "FR-101-AC-6")]
#[test]
fn cancellation_stops_the_run_and_returns_the_frontier() {
    let system = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("a"), "1"),
            ("0", op("b"), "2"),
            ("1", op("c"), "3"),
        ],
    )
    .cancelling_at("0");
    let outcome = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        || system.reached.get(),
    )
    .expect("bounded domains explore");
    assert_eq!(
        outcome,
        Outcome::Cancelled {
            stats: fsl_eval::simulation::Stats {
                states: 3,
                transitions: 2,
                depth: 1,
            },
            frontier: vec![key("1"), key("2")],
            cause: CatalogCode::new("cancelled", "caller-cancelled"),
        }
    );
    assert_eq!(
        outcome.category(),
        filament_semantic_value::catalog::Category::Incomplete
    );
}

/// TC-455 step 2, FR-101-AC-7: on the chain 0 -> 1 -> 2, the `max_depth` 2
/// horizon returns `BoundReached{depth: 2}` with frontier `[<2>]`, category
/// inconclusive; horizon 3 completes it `Exhaustive` with the same counts.
#[trace("TC-455", "FR-101-AC-7")]
#[test]
fn horizon_n_reaches_its_bound_and_n_plus_one_is_exhaustive() {
    let system = EdgeGraph::new(vec!["0"], vec![("0", op("t1"), "1"), ("1", op("t2"), "2")]);

    let stopped = explore_to_horizon(&system, generous_limits(), 2);
    assert_eq!(
        stopped,
        Outcome::BoundReached {
            stats: fsl_eval::simulation::Stats {
                states: 3,
                transitions: 2,
                depth: 2,
            },
            depth: 2,
            frontier: vec![key("2")],
        }
    );
    assert_eq!(
        stopped.category(),
        filament_semantic_value::catalog::Category::Inconclusive
    );

    let completed = explore_to_horizon(&system, generous_limits(), 3);
    assert_eq!(
        completed,
        Outcome::Exhaustive(fsl_eval::simulation::Stats {
            states: 3,
            transitions: 2,
            depth: 2,
        })
    );
}

/// TC-455 step 2, FR-101-AC-7: the same chain, bounded on distinct states.
#[trace("TC-455", "FR-101-AC-7")]
#[test]
fn state_limit_n_stops_bounded_and_n_plus_one_is_exhaustive() {
    let system = EdgeGraph::new(vec!["0"], vec![("0", op("t1"), "1"), ("1", op("t2"), "2")]);

    let stopped = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits {
            max_states: 2,
            ..generous_limits()
        },
        never_cancels,
    )
    .expect("bounded domains explore");
    let Outcome::Bounded { limit, .. } = &stopped else {
        panic!("expected Bounded, got {stopped:?}");
    };
    assert_eq!(limit.setting().name(), "explore.states");
    assert_eq!(
        stopped,
        Outcome::Bounded {
            stats: fsl_eval::simulation::Stats {
                states: 2,
                transitions: 2,
                depth: 1,
            },
            frontier: vec![key("1"), key("2")],
            limit: Limit::States(2),
        }
    );

    let completed = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits {
            max_states: 3,
            ..generous_limits()
        },
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        completed,
        Outcome::Exhaustive(fsl_eval::simulation::Stats {
            states: 3,
            transitions: 2,
            depth: 2,
        })
    );
}

/// TC-455 step 2, FR-101-AC-7: the same chain, bounded on explored
/// transitions.
#[trace("TC-455", "FR-101-AC-7")]
#[trace("TC-720", "FR-255-AC-1")]
#[test]
fn transition_limit_n_stops_bounded_and_n_plus_one_is_exhaustive() {
    let system = EdgeGraph::new(vec!["0"], vec![("0", op("t1"), "1"), ("1", op("t2"), "2")]);

    let stopped = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits {
            max_transitions: 1,
            ..generous_limits()
        },
        never_cancels,
    )
    .expect("bounded domains explore");
    let Outcome::Bounded { limit, .. } = &stopped else {
        panic!("expected Bounded, got {stopped:?}");
    };
    assert_eq!(limit.setting().name(), "explore.transitions");
    assert_eq!(
        stopped,
        Outcome::Bounded {
            stats: fsl_eval::simulation::Stats {
                states: 2,
                transitions: 1,
                depth: 1,
            },
            frontier: vec![key("1")],
            limit: Limit::Transitions(1),
        }
    );

    let completed = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits {
            max_transitions: 2,
            ..generous_limits()
        },
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        completed,
        Outcome::Exhaustive(fsl_eval::simulation::Stats {
            states: 3,
            transitions: 2,
            depth: 2,
        })
    );
}

#[trace("FR-101-AC-7", "FSpec-FR-181-AC-16")]
#[test]
fn duplicate_successor_does_not_spend_a_transition() {
    let limits = ExplorationLimits {
        max_transitions: 1,
        ..generous_limits()
    };
    let explore = |edges| {
        explore_outcome(
            &EdgeGraph::new(vec!["R"], edges),
            NO_DOMAINS,
            &empty_types(),
            1000,
            limits,
            never_cancels,
        )
        .expect("bounded domains explore")
    };
    let stats = fsl_eval::simulation::Stats {
        states: 2,
        transitions: 1,
        depth: 1,
    };
    assert_eq!(
        explore(vec![("R", op("t"), "K"), ("R", op("t"), "K")]),
        Outcome::Exhaustive(stats)
    );
    assert_eq!(
        explore(vec![
            ("R", op("u"), "K"),
            ("R", op("t"), "K"),
            ("R", op("t"), "K"),
        ]),
        Outcome::Bounded {
            stats,
            frontier: vec![key("R"), key("K")],
            limit: Limit::Transitions(1),
        }
    );
}

/// TC-455 step 3, FR-101-AC-7: when the state cap trips on a successor
/// while the queue is non-empty, the blocked key follows the queue.
#[trace("TC-455", "FR-101-AC-7")]
#[test]
fn state_limit_mid_successors_places_the_blocked_key_after_the_queue() {
    let system = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("a"), "1"),
            ("0", op("b"), "2"),
            ("1", op("c"), "3"),
        ],
    );
    let outcome = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits {
            max_states: 3,
            ..generous_limits()
        },
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        outcome,
        Outcome::Bounded {
            stats: fsl_eval::simulation::Stats {
                states: 3,
                transitions: 3,
                depth: 1,
            },
            frontier: vec![key("1"), key("2"), key("3")],
            limit: Limit::States(3),
        }
    );
}

/// TC-455 step 4, FR-101-AC-8: a request over an unbounded `Integer` domain
/// refuses `RequiresBound`, calling no `TransitionSystem` method, under
/// either a tight or a generous `ExplorationLimits`; a `position_limit` of 0 refuses
/// `Extent` with a node-count stage limit instead.
#[trace("TC-455", "FR-101-AC-8")]
#[test]
fn requires_bound_refuses_before_any_transition_system_call() {
    let node = crate::support::ids::node_key([7]);
    let unbounded = ValueType::Integer;
    let domains = [(node.clone(), &unbounded)];
    let types = empty_types();

    // A tight `ExplorationLimits` first, then a generous one: AC-8's "raising
    // exploration `ExplorationLimits` does not change a `RequiresBound` result" is
    // only exercised if the two values actually differ.
    for limits in [
        ExplorationLimits {
            max_states: 1,
            max_transitions: 1,
        },
        generous_limits(),
    ] {
        let system = RecordingSystem::new();
        let error = explore_outcome(&system, &domains, &types, 1000, limits, never_cancels)
            .expect_err("an unbounded Integer domain requires a bound");
        let NotSimulated::RequiresBound(requires_bound) = error else {
            panic!("expected RequiresBound, got {error:?}");
        };
        assert_eq!(
            requires_bound
                .domains
                .as_ref()
                .expect("generic unbounded domains")
                .len(),
            1
        );
        let (domain_key, domain_kind) = requires_bound
            .domains
            .as_ref()
            .expect("generic unbounded domains")
            .iter()
            .next()
            .expect("one unbounded domain");
        assert_eq!(
            domain_key,
            &filament_semantic_value::bound::DomainKey::Node {
                node: node.clone(),
                path: Vec::new()
            }
        );
        assert_eq!(domain_kind, DomainKind::Integer);
        assert_eq!(system.calls(), 0, "no TransitionSystem method ran");

        let sample_system = RecordingSystem::new();
        let sample_error = sample_request(
            &sample_system,
            &domains,
            &types,
            1000,
            &sampler_ref(),
            0,
            0,
            10,
            IdentityLimits::default(),
            &mut route::root(&route::bounds()),
        )
        .expect_err("an unbounded Integer domain requires a bound");
        assert!(matches!(sample_error, NotSimulated::RequiresBound(_)));
        assert_eq!(sample_system.calls(), 0, "no TransitionSystem method ran");
    }

    let bounded = ValueType::Int(
        IntegerInterval::construct(
            Integer::from(0_i64),
            Integer::from(9_i64),
            &route::bounds(),
        )
        .expect("0..=9 is a valid interval"),
    );
    let bounded_domains = [(node, &bounded)];
    let system = RecordingSystem::new();
    let extent_error = explore_outcome(
        &system,
        &bounded_domains,
        &types,
        0,
        generous_limits(),
        never_cancels,
    )
    .expect_err("position_limit 0 stops at the first position");
    let NotSimulated::Extent(ClassifyFailure::Limit(exceeded)) = extent_error else {
        panic!("expected Extent(ClassifyFailure::Limit(_)), got {extent_error:?}");
    };
    assert_eq!(exceeded.kind(), LimitKind::NodeCount);
    assert_eq!(system.calls(), 0, "no TransitionSystem method ran");
}

/// TC-455 step 5, FR-101-AC-7: an exhaustive run over a small branching
/// graph reports the exact state and transition counts.
#[trace("TC-455", "FR-101-AC-7")]
#[test]
fn exhaustive_small_graph_reports_exact_state_and_transition_counts() {
    let system = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("a"), "1"),
            ("0", op("b"), "2"),
            ("1", op("c"), "3"),
            ("2", op("d"), "4"),
        ],
    );
    let outcome = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect("bounded domains explore");
    assert_eq!(
        outcome,
        Outcome::Exhaustive(fsl_eval::simulation::Stats {
            states: 5,
            transitions: 4,
            depth: 2,
        })
    );
}

/// TC-455 step 6, FR-101-AC-8: a request over a bounded domain (`Int[0,9]`)
/// explores instead of refusing.
#[trace("TC-455", "FR-101-AC-8")]
#[test]
fn bounded_domain_request_explores() {
    let node = crate::support::ids::node_key([9]);
    let bounded = ValueType::Int(
        IntegerInterval::construct(
            Integer::from(0_i64),
            Integer::from(9_i64),
            &route::bounds(),
        )
        .expect("0..=9 is a valid interval"),
    );
    let domains = [(node, &bounded)];
    let system = EdgeGraph::new(vec!["0"], vec![]);
    let outcome = explore_outcome(
        &system,
        &domains,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect("a bounded domain explores");
    assert!(matches!(outcome, Outcome::Exhaustive(_)));
}

// ---------------------------------------------------------------------------
// TC-439 (unchanged): `Outcome::category()` is FR-097-AC-5's O-16 map.
// ---------------------------------------------------------------------------

/// TC-439 (ADR-014 §7, §10 scenario 4): an exhaustive run is O-16 success; a
/// run that reaches its horizon is inconclusive and keeps its frontier; a
/// run the caller cancels is incomplete and keeps its frontier.
#[trace("TC-439", "FR-097-AC-5")]
#[test]
fn tc_439_explore_outcomes_map_to_their_o16_category() {
    use filament_semantic_value::catalog::Category;
    let system = EdgeGraph::new(vec!["0"], vec![("0", op("a"), "1"), ("1", op("b"), "2")]);
    let exhaustive = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect("bounded domains explore");
    assert!(matches!(exhaustive, Outcome::Exhaustive(_)));
    assert_eq!(exhaustive.category(), Category::Success);

    let bounded = explore_to_horizon(&system, generous_limits(), 1);
    let Outcome::BoundReached {
        ref frontier,
        depth,
        ..
    } = bounded
    else {
        panic!("expected BoundReached, got {bounded:?}");
    };
    assert_eq!(depth, 1);
    assert_eq!(frontier, &vec![key("1")]);
    assert_eq!(bounded.category(), Category::Inconclusive);

    let cancelled = explore_outcome(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        || true,
    )
    .expect("bounded domains explore");
    let Outcome::Cancelled { ref frontier, .. } = cancelled else {
        panic!("expected Cancelled, got {cancelled:?}");
    };
    assert_eq!(frontier, &vec![key("0")]);
    assert_eq!(cancelled.category(), Category::Incomplete);
}

// ---------------------------------------------------------------------------
// TC-454: the pinned sampler, sampled-trace reproducibility, and replay.
// ---------------------------------------------------------------------------

/// A system where every state has five distinct-identity successors, used
/// by TC-454 step 1's vector.
fn five_way_chain() -> EdgeGraph {
    branching_chain(5)
}

/// A system where every state has three distinct-identity successors, used
/// by TC-454 step 2's third vector.
fn three_way_chain() -> EdgeGraph {
    branching_chain(3)
}

/// A chain of six levels, each state offering `branches` distinct-identity
/// successors `t0..t<branches>`, labelled by depth and branch so every state
/// is distinct.
fn branching_chain(branches: usize) -> EdgeGraph {
    let mut edges = Vec::new();
    let mut frontier = vec!["0".to_owned()];
    // Five levels: enough for every trace this file samples (`max_steps`
    // never exceeds 5), covering every path the sampler could choose.
    for _ in 0..5 {
        let mut next_frontier = Vec::new();
        for parent in &frontier {
            for branch in 0..branches {
                let child = format!("{parent}-{branch}");
                edges.push((parent.clone(), op(&format!("t{branch}")), child.clone()));
                next_frontier.push(child);
            }
        }
        frontier = next_frontier;
    }
    EdgeGraph::from_owned(vec!["0".to_owned()], edges)
}

/// The 0-based branch index a step's transition selected: `t3` at step 2
/// selects index 3.
fn selected_index(transition: &Transition) -> usize {
    transition
        .operation
        .trim_start_matches('t')
        .parse()
        .expect("fixture transitions are named t<index>")
}

/// TC-454 step 1, FR-101-AC-3: the sampler reproduces FSpec TC-210's
/// vector under FR-181's `choice` preimage member, seed 424242 trace 0 over
/// five-way branches: indices 1, 3, 3, 4, 4.
#[trace("TC-454", "FR-101-AC-3")]
#[test]
fn pinned_sampler_reproduces_tc_210_five_way_vector() {
    let system = five_way_chain();
    let trace = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        424_242,
        0,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    let indices: Vec<usize> = trace
        .steps
        .iter()
        .map(|step| selected_index(&step.transition))
        .collect();
    assert_eq!(indices, vec![1, 3, 3, 4, 4]);
}

/// TC-454 step 2, FR-101-AC-3: seed 424242 trace 1 over five-way branches
/// draws 4, 4, 1, 3, 4; seed 424242 trace 0 over three-way branches draws
/// 1, 2, 0, 0, 1.
#[trace("TC-454", "FR-101-AC-3")]
#[test]
fn pinned_sampler_reproduces_tc_210_further_vectors() {
    let five_way = five_way_chain();
    let trace_one = sample_request(
        &five_way,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        424_242,
        1,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    let indices: Vec<usize> = trace_one
        .steps
        .iter()
        .map(|step| selected_index(&step.transition))
        .collect();
    assert_eq!(indices, vec![4, 4, 1, 3, 4]);

    let three_way = three_way_chain();
    let trace_three = sample_request(
        &three_way,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        424_242,
        0,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    let indices: Vec<usize> = trace_three
        .steps
        .iter()
        .map(|step| selected_index(&step.transition))
        .collect();
    assert_eq!(indices, vec![1, 2, 0, 0, 1]);
}

/// TC-454 step 3, FR-101-AC-3, FR-101-AC-10: a one-successor chain always
/// selects index 0 with no digest computed; a system with `n = 1` at steps
/// 0 and 1 and `n = 5` at step 2 selects index 3 at step 2, the step
/// counter having advanced over the no-digest steps (a counter that skipped
/// them would select 1).
#[trace("TC-454", "FR-101-AC-3")]
#[test]
fn pinned_sampler_advances_the_step_counter_across_no_digest_steps() {
    let chain = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("t0"), "1"),
            ("1", op("t0"), "2"),
            ("2", op("t0"), "3"),
        ],
    );
    let trace = sample_request(
        &chain,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        424_242,
        0,
        3,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    for step in &trace.steps {
        assert_eq!(selected_index(&step.transition), 0);
    }

    let mut edges = vec![
        ("0".to_owned(), op("t0"), "1".to_owned()),
        ("1".to_owned(), op("t0"), "2".to_owned()),
    ];
    for branch in 0..5 {
        edges.push((
            "2".to_owned(),
            op(&format!("t{branch}")),
            format!("2-{branch}"),
        ));
    }
    let mixed = EdgeGraph::from_owned(vec!["0".to_owned()], edges);
    let mixed_trace = sample_request(
        &mixed,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        424_242,
        0,
        3,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_eq!(selected_index(&mixed_trace.steps[2].transition), 3);
}

/// TC-454 step 4, FR-101-AC-3: a state with no successors ends the trace on
/// its very first step, with `StopReason::NoSuccessors` and no steps.
#[trace("TC-454", "FR-101-AC-3")]
#[test]
fn sample_on_a_state_with_no_successors_ends_immediately() {
    let system = EdgeGraph::new(vec!["0"], vec![]);
    let trace = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        1,
        0,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert!(trace.steps.is_empty());
    assert_eq!(
        trace.provenance.expect("sampled trace").stopped,
        StopReason::NoSuccessors
    );
}

/// TC-454 step 5, FR-101-AC-4: two runs with equal seed and trace index
/// give equal traces and provenance; a different seed or trace index gives
/// different provenance.
#[trace("TC-454", "FR-101-AC-4")]
#[test]
fn seeded_sampling_reproduces_the_same_trace() {
    let system = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("a"), "1"),
            ("0", op("b"), "2"),
            ("1", op("c"), "3"),
            ("2", op("d"), "4"),
        ],
    );
    let first = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        42,
        0,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    let second = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        42,
        0,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_eq!(first.initial, second.initial);
    assert_eq!(first.steps, second.steps);
    assert_eq!(first.provenance, second.provenance);
    assert_findings_same(&first.findings, &second.findings);
    let first_provenance = first.provenance.as_ref().expect("sampled trace");
    assert_eq!(first_provenance.seed, 42);
    assert_eq!(first_provenance.trace, 0);
    assert_eq!(first_provenance.sampler, sampler_ref());
    assert_eq!(
        replay(
            &system,
            &first,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Ok(())
    );

    let different_seed = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        43,
        0,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_ne!(first.provenance, different_seed.provenance);

    let different_trace = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        42,
        1,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_ne!(first.provenance, different_trace.provenance);
}

/// TC-454 step 6, FR-101-AC-4: with `m = 3` distinct initial states, trace
/// `t` starts at canonical initial state `t mod m`, with no draw selecting
/// the start.
#[trace("TC-454", "FR-101-AC-4")]
#[test]
fn multi_initial_sample_starts_at_trace_index_mod_m() {
    let system = EdgeGraph::new(vec!["b", "a", "c", "a"], vec![]);
    let canonical = ["a", "b", "c"];
    for trace_index in 0u64..4 {
        let trace = sample_request(
            &system,
            NO_DOMAINS,
            &empty_types(),
            1000,
            &sampler_ref(),
            0,
            trace_index,
            5,
            IdentityLimits::default(),
            &mut route::root(&route::bounds()),
        )
        .expect("a bounded, generator-matched sample");
        let expected = canonical[(trace_index % 3) as usize];
        assert_eq!(trace.initial, key(expected), "trace {trace_index}");
    }
}

/// TC-454 step 7, FR-101-AC-5: an unaltered trace replays; a shared-identity
/// step replays by transition identity and then the recorded ordinal; a
/// non-first initial state is found by its recomputed key; and each of a
/// tampered initial key and tampered transition refuses at that exact step.
#[trace("TC-454", "FR-101-AC-5")]
#[test]
fn sample_then_replay_round_trips_and_refuses_tampered_traces() {
    let duplicate_ids = EdgeGraph::new(
        vec!["0"],
        vec![("0", op("recv"), "1"), ("0", op("recv"), "2")],
    );
    // Seed 2 draws index 1 (recomputed independently), the second-listed
    // `recv` edge to "2", recorded as ordinal 1: this is what makes the
    // test discriminate a replay that only takes the first
    // matching-identity successor from a replay that selects by ordinal,
    // per FR-101-AC-5.
    let sampled = sample_request(
        &duplicate_ids,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        2,
        0,
        1,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_eq!(sampled.steps[0].ordinal, 1);
    assert_eq!(
        replay(
            &duplicate_ids,
            &sampled,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Ok(())
    );

    let multi_initial = EdgeGraph::new(vec!["a", "b"], vec![("b", op("from_b"), "z")]);
    let trace: Trace<Transition, String> = Trace {
        initial: key("b"),
        steps: vec![fsl_eval::simulation::SimulationTraceStep {
            transition: op("from_b"),
            ordinal: 0,
            key: key("z"),
        }],
        findings: vec![],
        provenance: None,
    };
    assert_eq!(
        replay(
            &multi_initial,
            &trace,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Ok(())
    );

    let chain = EdgeGraph::new(vec!["0"], vec![("0", op("t1"), "1"), ("1", op("t2"), "2")]);
    let good: Trace<Transition, String> = Trace {
        initial: key("0"),
        steps: vec![
            fsl_eval::simulation::SimulationTraceStep {
                transition: op("t1"),
                ordinal: 0,
                key: key("1"),
            },
            fsl_eval::simulation::SimulationTraceStep {
                transition: op("t2"),
                ordinal: 0,
                key: key("2"),
            },
        ],
        findings: vec![],
        provenance: None,
    };
    assert_eq!(
        replay(
            &chain,
            &good,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Ok(())
    );

    let mut wrong_initial = good.clone();
    wrong_initial.initial = key("999");
    assert_eq!(
        replay(
            &chain,
            &wrong_initial,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::UnknownInitial {
            expected: key("999")
        })
    );

    let mut wrong_transition = good.clone();
    wrong_transition.steps[0].transition = op("bogus");
    assert_eq!(
        replay(
            &chain,
            &wrong_transition,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::MissingTransition {
            step: 0,
            transition: op("bogus"),
        })
    );
}

/// TC-454 step 7, FR-101-AC-5: of two successors sharing a transition
/// identity but reaching different states, a step records the ordinal of the
/// one it took and replay follows that one; an ordinal past the last
/// successor refuses `MissingTransition`.
#[trace("TC-454", "FR-101-AC-5")]
#[test]
fn replay_follows_the_recorded_ordinal_among_same_identity_successors() {
    let system = EdgeGraph::new(
        vec!["a"],
        vec![
            ("a", op("t"), "p"),
            ("a", op("t"), "q"),
            ("q", op("u"), "r"),
        ],
    );
    let step = |transition: Transition, ordinal: usize, to: &str| {
        fsl_eval::simulation::SimulationTraceStep {
            transition,
            ordinal,
            key: key(to),
        }
    };
    let second: Trace<Transition, String> = Trace {
        initial: key("a"),
        steps: vec![step(op("t"), 1, "q"), step(op("u"), 0, "r")],
        findings: vec![],
        provenance: None,
    };
    // Only `q` offers `u`: replay reaches it by following ordinal 1.
    assert_eq!(
        replay(
            &system,
            &second,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Ok(())
    );

    let mut first = second.clone();
    first.steps[0].ordinal = 0;
    assert_eq!(
        replay(
            &system,
            &first,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::MissingTransition {
            step: 1,
            transition: op("u"),
        })
    );

    let mut forged = second.clone();
    forged.steps[0].ordinal = 2;
    assert_eq!(
        replay(
            &system,
            &forged,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::MissingTransition {
            step: 0,
            transition: op("t"),
        })
    );
}

#[trace("FR-101-AC-5", "FR-1097-AC-13")]
#[test]
fn untagged_equal_edges_do_not_shift_seeded_choice_ordinals() {
    let system = EdgeGraph::new(
        vec!["a"],
        vec![("a", op("t"), "a"), ("a", op("t"), "a"), ("a", op("t"), "b")],
    );
    let mut sampled = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        2,
        0,
        1,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_eq!(sampled.steps.len(), 1);
    assert_eq!(sampled.steps[0].ordinal, 1);
    assert_eq!(sampled.steps[0].key, key("b"));
    let check = |trace: &Trace<Transition, String>| {
        replay(
            &system,
            trace,
            IdentityLimits::default(),
            &mut route::root(&route::bounds()),
        )
    };
    assert_eq!(check(&sampled), Ok(()));
    sampled.steps[0].ordinal = 2;
    assert_eq!(
        check(&sampled),
        Err(ReplayError::MissingTransition {
            step: 0,
            transition: op("t"),
        })
    );
}

/// TC-454 step 8, FR-101-AC-10: `sample_request` refuses a `DefinitionRef`
/// naming a different identity, before any
/// `TransitionSystem` method and any draw, and the refusal's catalog code
/// is `invalid_runtime_input`/`invalid-value` (FR-101 Behavior).
#[trace("TC-454", "FR-101-AC-10")]
#[test]
fn sample_request_refuses_a_generator_mismatch_before_any_call() {
    let wrong_identity = DefinitionRef::new("agent-ix", "filament.simulation.sampler/v2")
        .expect("a valid DefinitionRef");
    let system = RecordingSystem::new();
    let error = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &wrong_identity,
        0,
        0,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect_err("a different identity refuses");
    assert_eq!(
        error,
        NotSimulated::GeneratorMismatch {
            supplied: wrong_identity
        }
    );
    assert_eq!(
        error.catalog_code(),
        Some(CatalogCode::new("invalid_runtime_input", "invalid-value"))
    );
    assert_eq!(system.calls(), 0);
}

/// R1-FND-003 (PR #467 review): `NotSimulated::catalog_code` and
/// `catalog_fields` are total, and this asserts every variant literally,
/// including `Extent(ClassifyFailure::Limit(_))`'s delegation to
/// `LimitExceeded`'s own fields. `RequiresBound` has no catalog code: it is
/// a negotiation disposition, not a refusal (FR-101 Behavior).
#[test]
fn not_simulated_catalog_code_and_fields_cover_every_variant() {
    let node = crate::support::ids::node_key([9]);
    let unbounded = ValueType::Integer;
    let requires_bound_domains = [(node, &unbounded)];
    let system = RecordingSystem::new();
    let requires_bound = explore_outcome(
        &system,
        &requires_bound_domains,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect_err("an unbounded Integer domain requires a bound");
    assert!(matches!(requires_bound, NotSimulated::RequiresBound(_)));
    assert_eq!(requires_bound.catalog_code(), None);
    assert_eq!(requires_bound.catalog_fields(), None);

    let exceeded = LimitExceeded::new(fsl_foundation::Setting::ExploreStates, 0, 1);
    let extent_limit = NotSimulated::Extent(ClassifyFailure::Limit(exceeded.clone()));
    assert_eq!(extent_limit.catalog_code(), Some(exceeded.catalog_code()));
    assert_eq!(extent_limit.catalog_fields(), exceeded.catalog_fields());
    assert_eq!(
        extent_limit.catalog_fields(),
        Some(std::collections::BTreeMap::from([
            ("kind", "node-count-exceeded".to_owned()),
            ("bound", "0".to_owned()),
            ("actual", "1".to_owned()),
            ("setting", "explore.states".to_owned()),
        ]))
    );

    let fault = InternalFault::new("S3", "test-fixture-invariant");
    let extent_fault = NotSimulated::Extent(ClassifyFailure::Fault(fault.clone()));
    assert_eq!(extent_fault.catalog_code(), Some(fault.catalog_code()));
    assert_eq!(extent_fault.catalog_fields(), None);

    let generator_mismatch = NotSimulated::GeneratorMismatch {
        supplied: sampler_ref(),
    };
    assert_eq!(
        generator_mismatch.catalog_code(),
        Some(CatalogCode::new("invalid_runtime_input", "invalid-value"))
    );
    assert_eq!(generator_mismatch.catalog_fields(), None);

    assert_eq!(
        NotSimulated::EmptyInitial.catalog_code(),
        Some(CatalogCode::new("invalid_runtime_input", "invalid-value"))
    );
    assert_eq!(NotSimulated::EmptyInitial.catalog_fields(), None);

    let unencodable = BigIntKeyGraph {
        key: (1u64 << 53) + 1,
    };
    let key_encoding = explore_outcome(
        &unencodable,
        NO_DOMAINS,
        &empty_types(),
        1000,
        generous_limits(),
        never_cancels,
    )
    .expect_err("an unencodable key refuses");
    assert!(matches!(key_encoding, NotSimulated::KeyEncoding(_)));
    assert_eq!(
        key_encoding.catalog_code(),
        Some(CatalogCode::new("invalid_runtime_input", "invalid-value"))
    );
    assert_eq!(key_encoding.catalog_fields(), None);
}

/// TC-454 step 9, FR-101-AC-10: `sample_request` refuses `EmptyInitial` when
/// the system has no initial state; `max_steps` shorter than the available
/// path stops on the step limit, whether or not the current state has
/// further successors.
#[trace("TC-454", "FR-101-AC-10")]
#[test]
fn sample_request_reports_empty_initial_and_the_step_limit() {
    let empty = EdgeGraph::new(vec![], vec![]);
    let error = sample_request(
        &empty,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        0,
        0,
        3,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect_err("no initial state to sample from");
    assert_eq!(error, NotSimulated::EmptyInitial);

    let chain = EdgeGraph::new(vec!["0"], vec![("0", op("t1"), "1"), ("1", op("t2"), "2")]);
    let trace = sample_request(
        &chain,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        0,
        0,
        1,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_eq!(trace.steps.len(), 1);
    assert_eq!(
        trace.provenance.expect("sampled trace").stopped,
        StopReason::StepLimit
    );
}

// ---------------------------------------------------------------------------
// TC-474: findings, expansion stops, and replay of a stopped trace.
// ---------------------------------------------------------------------------

/// `resource_exhausted`/`insufficient-next-charge`, an exhausted budget.
const EXHAUSTED: CatalogCode = CatalogCode::new("resource_exhausted", "insufficient-next-charge");

/// `runtime_invariant`/`established-invariant-broken`, a broken invariant.
const BROKEN: CatalogCode = CatalogCode::new("runtime_invariant", "established-invariant-broken");

/// TC-474's `ExplorationLimits`: 100 each.
fn hundred_limits() -> ExplorationLimits {
    ExplorationLimits {
        max_states: 100,
        max_transitions: 100,
    }
}

/// TC-474's graph `0 -> {1, 2}`, `1 -> 3`; transition `a` (to 1) sorts
/// before `b` (to 2).
fn branch_graph() -> EdgeGraph {
    EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("a"), "1"),
            ("0", op("b"), "2"),
            ("1", op("c"), "3"),
        ],
    )
}

/// TC-474's chain `0 -> 1`.
fn short_chain() -> EdgeGraph {
    EdgeGraph::new(vec!["0"], vec![("0", op("a"), "1")])
}

/// `explore_request` over no domains with TC-474's limits.
fn explore_474(
    system: &EdgeGraph,
    limits: ExplorationLimits,
    max_depth: Option<usize>,
) -> fsl_eval::simulation::Exploration<String> {
    explore_request(
        system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        limits,
        IdentityLimits::default(),
        max_depth,
        never_cancels,
        &mut route::root(&route::bounds()),
    )
    .expect("bounded domains explore")
}

/// `sample_request` over no domains with the v1 sampler.
fn sample_474(system: &EdgeGraph, seed: u64, max_steps: usize) -> Trace<Transition, String> {
    sample_request(
        system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        seed,
        0,
        max_steps,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample")
}

/// TC-474 step 1, FR-101-AC-12, FR-097-AC-5: an expansion stop ends the run
/// `Stopped` with its cause and the stopped state, then the queue, as the
/// frontier; the category follows the cause's code.
#[trace("TC-474", "FR-101-AC-12", "FR-097-AC-5")]
#[test]
fn tc_474_an_expansion_stop_ends_exploration_stopped() {
    use filament_semantic_value::catalog::Category;
    for (cause, category) in [
        (EXHAUSTED, Category::Incomplete),
        (BROKEN, Category::InternalFailure),
        // Any other catalogued code takes the catalog's category.
        (
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
            Category::Refusal,
        ),
        (
            CatalogCode::new("cancelled", "caller-cancelled"),
            Category::Incomplete,
        ),
        // A code the catalog does not define is an internal failure.
        (
            CatalogCode::new("not_a_catalog_code", "anything"),
            Category::InternalFailure,
        ),
    ] {
        let system = branch_graph().with_stop("1", cause);
        let exploration = explore_474(&system, hundred_limits(), None);
        assert_eq!(
            exploration.outcome,
            Outcome::Stopped {
                stats: fsl_eval::simulation::Stats {
                    states: 3,
                    transitions: 2,
                    depth: 1,
                },
                frontier: vec![key("1"), key("2")],
                cause,
            }
        );
        assert_eq!(exploration.outcome.category(), category, "{cause}");
    }
}

/// TC-474 step 2, FR-101-AC-13: each expanded state with a finding gets one
/// entry with its state key and depth; horizon states, states a limit put back
/// in the frontier and a stopped state get none.
#[trace("TC-474", "FR-101-AC-13")]
#[test]
fn tc_474_findings_cover_exactly_the_expanded_states() {
    let system = branch_graph().with_finding("2", "f");
    let exploration = explore_474(&system, hundred_limits(), None);
    assert!(matches!(exploration.outcome, Outcome::Exhaustive(_)));
    assert_findings_same(
        &exploration.findings,
        &[fsl_eval::simulation::StateFindings {
            state: key("2"),
            depth: 1,
            findings: NonEmptyVec::new("f".to_owned(), []),
        }],
    );

    // Entries come in expansion order: breadth-first, then canonical order
    // within a level (1 before 2, then 3).
    let several = branch_graph()
        .with_finding("3", "h")
        .with_finding("2", "f")
        .with_finding("1", "g")
        .with_finding("1", "g2");
    let ordered = explore_474(&several, hundred_limits(), None);
    assert_findings_same(
        &ordered.findings,
        &[
            fsl_eval::simulation::StateFindings {
                state: key("1"),
                depth: 1,
                findings: NonEmptyVec::new("g".to_owned(), ["g2".to_owned()]),
            },
            fsl_eval::simulation::StateFindings {
                state: key("2"),
                depth: 1,
                findings: NonEmptyVec::new("f".to_owned(), []),
            },
            fsl_eval::simulation::StateFindings {
                state: key("3"),
                depth: 2,
                findings: NonEmptyVec::new("h".to_owned(), []),
            },
        ],
    );

    let horizon = explore_474(&system, hundred_limits(), Some(1));
    assert_eq!(
        horizon.outcome,
        Outcome::BoundReached {
            stats: fsl_eval::simulation::Stats {
                states: 3,
                transitions: 2,
                depth: 1,
            },
            depth: 1,
            frontier: vec![key("1"), key("2")],
        }
    );
    assert!(horizon.findings.is_empty());

    // `max_states` 2 stops while 0 is mid-expansion: 0 goes back into the
    // frontier, unexpanded, so neither 0 nor 2 has an entry.
    let bounded_system = branch_graph().with_finding("0", "e").with_finding("2", "f");
    let bounded = explore_474(
        &bounded_system,
        ExplorationLimits {
            max_states: 2,
            ..hundred_limits()
        },
        None,
    );
    let Outcome::Bounded { ref frontier, .. } = bounded.outcome else {
        panic!("expected Bounded, got {:?}", bounded.outcome);
    };
    assert_eq!(frontier, &vec![key("0"), key("1"), key("2")]);
    assert!(bounded.findings.is_empty());

    let stopping = branch_graph()
        .with_stop("1", EXHAUSTED)
        .with_finding("1", "g");
    let stopped = explore_474(&stopping, hundred_limits(), None);
    assert!(matches!(stopped.outcome, Outcome::Stopped { .. }));
    assert!(stopped.findings.is_empty());
}

/// TC-474 steps 3 to 5, FR-101-AC-14: a stop at the trace's last state ends
/// it `Stopped` and replays against the same system; replay refuses
/// `ReplayError::Stopped` when the recomputed stop differs.
#[trace("TC-474", "FR-101-AC-14")]
#[test]
fn tc_474_a_stopped_trace_replays_and_a_differing_stop_refuses() {
    let stopping = short_chain().with_stop("1", EXHAUSTED);
    let trace = sample_474(&stopping, 1, 4);
    assert_eq!(trace.steps.len(), 1);
    assert_eq!(trace.steps[0].ordinal, 0);
    assert_eq!(
        trace.provenance.as_ref().expect("sampled trace").stopped,
        StopReason::Stopped(EXHAUSTED)
    );
    assert_eq!(
        replay(
            &stopping,
            &trace,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Ok(())
    );

    assert_eq!(
        replay(
            &short_chain(),
            &trace,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::Stopped {
            step: 1,
            recorded: Some(EXHAUSTED),
            replayed: None,
        })
    );
    assert_eq!(
        replay(
            &short_chain().with_stop("1", BROKEN),
            &trace,
            IdentityLimits::default(),
            &mut route::root(&route::bounds()),
        ),
        Err(ReplayError::Stopped {
            step: 1,
            recorded: Some(EXHAUSTED),
            replayed: Some(BROKEN),
        })
    );

    let unstopped = sample_474(&short_chain(), 1, 1);
    assert_eq!(unstopped.steps.len(), 1);
    assert_eq!(
        unstopped
            .provenance
            .as_ref()
            .expect("sampled trace")
            .stopped,
        StopReason::StepLimit
    );
    assert_eq!(
        replay(
            &stopping,
            &unstopped,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::Stopped {
            step: 1,
            recorded: None,
            replayed: Some(EXHAUSTED),
        })
    );
}

/// A sampled trace that ends at a stopped state keeps the findings evaluated
/// for that state alone, at its step depth, and replays against them.
#[test]
fn a_stopped_sample_keeps_the_stopped_states_own_findings() {
    let stopping = short_chain()
        .with_stop("1", EXHAUSTED)
        .with_stopped_finding("1", "own");
    let trace = sample_474(&stopping, 1, 4);
    assert_eq!(trace.findings.len(), 1);
    assert_eq!(trace.findings[0].depth, 1);
    assert_eq!(trace.findings[0].findings.as_slice(), &["own".to_owned()]);
    assert_eq!(
        replay(
            &stopping,
            &trace,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Ok(())
    );

    let tampered_system = short_chain()
        .with_stop("1", EXHAUSTED)
        .with_stopped_finding("1", "other");
    assert!(replay(
        &tampered_system,
        &trace,
        IdentityLimits::default(),
        &mut route::root(&route::bounds())
    )
    .is_err());
}

/// TC-474 step 6, FR-101-AC-14: a sampled trace records the findings of the
/// states it expands, and a trace whose recorded findings differ from the
/// recomputed ones refuses `FindingMismatch` at that state. Seed 424246's
/// step-0 draw selects index 1 of `n = 2`, successor 2.
#[trace("TC-474", "FR-101-AC-14")]
#[test]
fn tc_474_replay_refuses_a_trace_whose_findings_differ() {
    let system = branch_graph().with_finding("2", "f");
    let trace = sample_474(&system, 424_246, 2);
    assert_eq!(trace.initial, key("0"));
    assert_eq!(trace.steps.len(), 1);
    assert_eq!(trace.steps[0].ordinal, 0);
    assert_eq!(
        trace.provenance.as_ref().expect("sampled trace").stopped,
        StopReason::NoSuccessors
    );
    assert_findings_same(
        &trace.findings,
        &[fsl_eval::simulation::StateFindings {
            state: key("2"),
            depth: 1,
            findings: NonEmptyVec::new("f".to_owned(), []),
        }],
    );
    assert_eq!(
        replay(
            &system,
            &trace,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Ok(())
    );

    let mut edited = trace.clone();
    edited.findings[0].findings = NonEmptyVec::new("different".to_owned(), []);
    assert_eq!(
        replay(
            &system,
            &edited,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::FindingMismatch { step: 1 })
    );

    // An entry past the trace's last state.
    let mut past_the_end = trace.clone();
    past_the_end
        .findings
        .push(fsl_eval::simulation::StateFindings {
            state: key("2"),
            depth: 2,
            findings: NonEmptyVec::new("f".to_owned(), []),
        });
    assert_eq!(
        replay(
            &system,
            &past_the_end,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::FindingMismatch { step: 2 })
    );

    // A duplicate of the one real entry.
    let mut duplicate = trace.clone();
    duplicate.findings.push(trace.findings[0].clone());
    assert_eq!(
        replay(
            &system,
            &duplicate,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::FindingMismatch { step: 1 })
    );

    // An entry for a state that has no findings, before the real one.
    let mut extra = trace.clone();
    extra.findings.insert(
        0,
        fsl_eval::simulation::StateFindings {
            state: key("0"),
            depth: 0,
            findings: NonEmptyVec::new("x".to_owned(), []),
        },
    );
    assert_eq!(
        replay(
            &system,
            &extra,
            IdentityLimits::default(),
            &mut route::root(&route::bounds())
        ),
        Err(ReplayError::FindingMismatch { step: 0 })
    );
}

// ---------------------------------------------------------------------------
// TC-536: exploration limits publish their defaults.
// ---------------------------------------------------------------------------

/// TC-536 steps 1 and 2, FR-101-AC-15: `ExplorationLimits::default()` publishes
/// FR-255's defaults; a 3-state chain completes under them, and with
/// `max_states` 2 it stops `Bounded` at `Limit::States` naming the value
/// and the `explore.states` setting that raises it.
#[trace("TC-536", "FR-101-AC-15")]
#[test]
fn tc_536_exploration_limits_publish_their_defaults() {
    assert_eq!(
        ExplorationLimits::default(),
        ExplorationLimits {
            max_states: 10_000_000,
            max_transitions: 100_000_000,
        }
    );

    let chain = EdgeGraph::new(vec!["0"], vec![("0", op("t1"), "1"), ("1", op("t2"), "2")]);
    let completed = explore_outcome(
        &chain,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits::default(),
        never_cancels,
    )
    .expect("bounded domains explore");
    assert!(matches!(completed, Outcome::Exhaustive(_)));

    let bounded = explore_outcome(
        &chain,
        NO_DOMAINS,
        &empty_types(),
        1000,
        ExplorationLimits {
            max_states: 2,
            ..ExplorationLimits::default()
        },
        never_cancels,
    )
    .expect("bounded domains explore");
    let Outcome::Bounded { limit, .. } = bounded else {
        panic!("expected Bounded, got {bounded:?}");
    };
    assert_eq!(limit, Limit::States(2));
    assert_eq!(limit.value(), 2);
    assert_eq!(limit.setting().name(), "explore.states");
    assert_eq!(
        Limit::Transitions(5).setting().name(),
        "explore.transitions"
    );
}

// ---------------------------------------------------------------------------
// FR-166: a sampled trace that ends at its caller's end condition.
// ---------------------------------------------------------------------------

/// `sample_request_until`'s request, seed 424242, trace 0, at most
/// `max_steps` steps.
fn until_request<'r>(
    types: &'r TypeEnvironment,
    sampler: &'r DefinitionRef,
    max_steps: usize,
) -> SampleRequest<'r> {
    SampleRequest {
        domains: NO_DOMAINS,
        types,
        position_limit: 1000,
        sampler,
        seed: 424_242,
        trace: 0,
        max_steps,
        identity: IdentityLimits::default(),
    }
}

/// An end condition is read before each state is expanded: ending at the
/// state after step 3 of TC-454's five-way vector (indices 1, 3, 3) gives
/// the first three steps of `sample_request`'s trace for the same seed and
/// trace index, `StopReason::Reached`, and no findings of that state, which
/// is never expanded; an end condition that holds at once gives no step.
#[test]
fn an_end_condition_ends_the_trace_at_a_prefix_of_the_sampled_trace() {
    let system = five_way_chain().with_finding("0-1-3-3", "never-recorded");
    let full = sample_request(
        &system,
        NO_DOMAINS,
        &empty_types(),
        1000,
        &sampler_ref(),
        424_242,
        0,
        5,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_eq!(
        full.provenance.as_ref().map(|p| p.stopped),
        Some(StopReason::StepLimit)
    );
    assert_eq!(full.findings.len(), 1, "the full trace expands the state");

    let (types, sampler) = (empty_types(), sampler_ref());
    let until = sample_request_until(
        &system,
        until_request(&types, &sampler, 5),
        |state: &String| state == "0-1-3-3",
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_eq!(until.initial, full.initial);
    assert_eq!(until.steps, full.steps[..3]);
    assert!(until.findings.is_empty(), "{:?}", until.findings);
    let provenance = until.provenance.expect("a sampled trace has provenance");
    assert_eq!(provenance.stopped, StopReason::Reached);
    assert_eq!((provenance.seed, provenance.trace), (424_242, 0));

    let at_once = sample_request_until(
        &system,
        until_request(&types, &sampler, 5),
        |_: &String| true,
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert!(at_once.steps.is_empty());
    assert_eq!(
        at_once.provenance.map(|p| p.stopped),
        Some(StopReason::Reached)
    );
}

/// `replay` does not expand the last state of a `Reached` trace: a chain
/// whose state `2` stops on expansion replays a trace that reached `2`; the
/// same trace recorded as `StepLimit` expands `2` and fails there.
#[test]
fn replay_skips_the_unexpanded_last_state_of_a_reached_trace() {
    let cause = CatalogCode::new("invalid_runtime_input", "invalid-value");
    let system = EdgeGraph::new(
        vec!["0"],
        vec![
            ("0", op("t0"), "1"),
            ("1", op("t0"), "2"),
            ("2", op("t0"), "3"),
        ],
    )
    .with_stop("2", cause);
    let (types, sampler) = (empty_types(), sampler_ref());
    let trace = sample_request_until(
        &system,
        until_request(&types, &sampler, 5),
        |state: &String| state == "2",
        &mut route::root(&route::bounds()),
    )
    .expect("a bounded, generator-matched sample");
    assert_eq!(trace.steps.len(), 2);
    assert_eq!(
        trace.provenance.as_ref().map(|p| p.stopped),
        Some(StopReason::Reached)
    );
    replay(
        &system,
        &trace,
        IdentityLimits::default(),
        &mut route::root(&route::bounds()),
    )
    .expect("a reached trace replays");

    let mut unmarked = trace.clone();
    if let Some(provenance) = unmarked.provenance.as_mut() {
        provenance.stopped = StopReason::StepLimit;
    }
    assert!(matches!(
        replay(&system, &unmarked, IdentityLimits::default(), &mut route::root(&route::bounds())),
        Err(ReplayError::Stopped {
            step: 2,
            recorded: None,
            replayed: Some(replayed),
        }) if replayed == cause
    ));
}

fn assert_findings_same(
    actual: &[fsl_eval::simulation::StateFindings<String>],
    expected: &[fsl_eval::simulation::StateFindings<String>],
) {
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(expected) {
        assert_eq!(actual.state, expected.state);
        assert_eq!(actual.depth, expected.depth);
        assert_eq!(actual.findings, expected.findings);
    }
}
