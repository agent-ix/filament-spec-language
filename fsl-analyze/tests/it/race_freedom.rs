// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-224 and FR-227 (TC-669, TC-672): the `ra` race summary, the derived
//! race-freedom item it decides and the replay of its counterexample, over
//! ADR-025 §10's message-passing shape: the writer stores the plain field
//! `data` then the `flag`, and the reader loads `flag` and loads `data` only
//! in the case of a `choice` where the flag load read 1.

use crate::counter::CounterStarts as _;
use crate::shared_world::ModelDocuments;
use std::collections::{BTreeSet, VecDeque};

use fsl_analyze::analyze::{
    analyze_items_with_diagnostics, derived_protocol_item, AnalyzeRecord, DerivedItemMismatch,
    Engines, ProtocolItem,
};
use fsl_analyze::model_check::manifest as en1;
use fsl_analyze::model_check::{ModelCheckRefusal, ProtocolCheckRequest};
use fsl_analyze::zone_check::manifest as en6;
use ix_trace_rs::trace;

use filament_checked::model::capability::Capability;
use filament_semantic_value::catalog::{CatalogCode, Category};
use filament_semantic_value::fairness::PropertyForm;
use filament_semantic_value::memory::MemoryModelName;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::model_subject::ModelLetters;
use fsl_eval::model_subject::ProtocolSubject;
use fsl_eval::simulation::protocol::{
    MemoryModel, MemorySelection, ProtocolTransition, Ra, StepKind, Tso,
};
use fsl_eval::simulation::{Location, SubjectSystem, TransitionSystem};
use fsl_replay::node_occurrence;
use fsl_replay::{
    check_protocol_closure, CertificateRule, CounterexampleKind, DisagreementCause,
    IncompleteCause, MemoryBound, MemoryBoundMember, ModelCheckItem, ModelCheckLimit,
    ModelCheckLimits, ModelCheckOutcome, ModelStep, ModelTraceObservation, ProofCertificate, Race,
    ResultLabel, TemporalCertificateCheck, TemporalCounterexample, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, FixtureCheckedCopy};
use fsl_route::deadlock::{
    ItemObligation, ModelTemporalItem, NoAnchor, ObligationKind, ProtocolTemporalItem,
};
use fsl_route::model_request::{ModelRequest, WrittenRequest};
use fsl_route::request::{DerivedLimits, ItemKind, RequestItem};
use fsl_semantics::family::{ClaimExtent, Requirements};
use serde_json::{json, Value as Json};

use crate::dense_route_support::{ids, registry};
use crate::derived_request_support::{
    derived_subjects, items_of_kind, protocol_request, protocol_request_under, settled,
};
use crate::fill::tcb_01_event_position_selection;
use crate::litmus::{attempt, contracts, protocol, protocol_with, NO_BOTH_ZERO};
use crate::weak_memory::{litmus_run, MP};
use crate::weak_memory_support::{load_ordered, select, steps, Case};

mod document_selection;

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

/// `SB::Main::Both` resolved to `tso`.
fn tso() -> [MemorySelection; 1] {
    [select("SB::Main::Both", MemoryModelName::Tso)]
}

/// `SB::Main::Both` resolved to `ra`.
fn ra() -> [MemorySelection; 1] {
    [select("SB::Main::Both", MemoryModelName::Ra)]
}

/// The store `node` of 1 to the cell `cell` with `ordering` (empty for a
/// non-atomic store).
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

/// FR-224's shape: `x` is the field `data` accessed with `data`'s ordering,
/// `y` the `flag` stored with `flag_store` and loaded with `flag_load`; the
/// reader loads `data` only after a flag load that read 1.
fn message_passing(data: &str, flag_store: &str, flag_load: &str) -> String {
    let reader = format!(
        "{} choice Pick by c visible (bLy) {{ case yes when {{ bLy and true }} {} \
         case no when {{ not (bLy and true) }} sequence Skip {{ }} }}",
        attempt("Ly", "c", "Core::look", flag_load, "LooksY, Looked"),
        load_ordered("Lx", "x", 2, data),
    );
    litmus_run(
        &[
            (
                "a",
                steps("A", &[put("Sx", "x", data), put("Sy", "y", flag_store)]),
            ),
            ("b", format!("sequence B {{ {reader} }}")),
        ],
        "",
    )
}

/// The unit over `run` with the claim `MP`'s letters.
fn unit(run: &str, letters: &'static dyn ModelLetters) -> Case {
    Case::protocol_profiled(
        &(contracts() + &protocol("SB", run) + NO_BOTH_ZERO),
        letters,
    )
}

/// The location of the cell the object `key` holds.
fn location_of(case: &Case, key: &str) -> Location {
    location_of_under(case, key, &ra())
}

/// [`location_of`] under the resolved models `selection`.
fn location_of_under(case: &Case, key: &str, selection: &[MemorySelection]) -> Location {
    let accesses = case.accesses(selection);
    accesses
        .shared()
        .iter()
        .find(|location| accesses.cell(location).is_some_and(|cell| cell.key == key))
        .cloned()
        .expect("a shared location")
}

/// The resolved model of each outermost `parallel` of `subject`, by scoped
/// path.
fn models_of(subject: &ProtocolSubject<'_>) -> Vec<(String, MemoryModelName)> {
    subject
        .memory
        .parallels()
        .iter()
        .map(|resolved| (resolved.parallel.clone(), resolved.model))
        .collect()
}

/// A second caller item's claim over `SB`, beside the unit's clause.
fn other_claim() -> OccurrenceKey {
    OccurrenceKey::generated(
        crate::fixture_ids::node_key([9]),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded claim occurrence")
}

/// The request over `case`'s two temporal items over `SB` under
/// `selection`, its unit's clause and [`other_claim`], when the caller has
/// found a non-atomic shared access or not.
fn race_freedom_request<'s>(
    case: &Case,
    subject: &'s ProtocolSubject<'_>,
    non_atomic_access: bool,
) -> WrittenRequest<'s, String> {
    let models = models_of(subject);
    let graph = case.checked().checker_record();
    let (protocol, protocol_facts) = protocol_of(graph, "SB");
    let clause = node_occurrence(&graph.checked().temporal_clauses()[0]);
    let other = other_claim();
    let item = |occurrence| ProtocolTemporalItem {
        occurrence,
        subject: &subject.protocol,
        protocol,
        facts: protocol_facts,
        models: &models,
        non_atomic_access,
    };
    protocol_request(&[item(&clause), item(&other)])
}

/// The obligation identity of the race-freedom item `case`'s request gives
/// under `selection`.
fn race_freedom_obligation(case: &Case, selection: &[MemorySelection]) -> String {
    let accesses = case.accesses(selection);
    let subject = case.subject(selection);
    let written = race_freedom_request(case, &subject, !accesses.non_atomic().is_empty());
    let [(_, obligation)] = &items_of_kind(&written, ItemKind::RaceFreedom)[..] else {
        panic!("one race-freedom item");
    };
    format!("{obligation:?}")
}

/// FR-224's request writer over `case`'s `ra` request: the number of
/// race-freedom items its two items over `SB` give.
fn race_freedom_item_count(case: &Case, selection: &[MemorySelection]) -> usize {
    let accesses = case.accesses(selection);
    let subject = case.subject(selection);
    let written = race_freedom_request(case, &subject, !accesses.non_atomic().is_empty());
    derived_subjects(&written, ItemKind::RaceFreedom).len()
}

/// Two threads of `SB` that each store to `x` with no `ordering`, in a unit
/// selecting the protocol profile, so `SB`'s clause has its node.
fn two_plain_stores() -> Case {
    let run = litmus_run(
        &[
            ("a", steps("A", &[put("Sa", "x", "")])),
            ("b", steps("B", &[put("Sb", "x", "")])),
        ],
        "",
    );
    Case::protocol_profiled(&(contracts() + &protocol("SB", &run) + NO_BOTH_ZERO), &MP)
}

/// Whether EN-1 finds a non-atomic shared access in a reachable state.
fn has_reachable_non_atomic_access<M: MemoryModel>(
    case: &Case,
    selection: &[MemorySelection],
    memory: M,
) -> bool {
    let system = case
        .concrete_system(selection, memory)
        .expect("protocol system");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let mut queue: VecDeque<_> = system
        .try_initial(&mut exec)
        .expect("initial states settle")
        .into();
    let mut seen = BTreeSet::new();
    while let Some(state) = queue.pop_front() {
        let (key, _) = system.state_key(&state, &exec).expect("state key");
        if !seen.insert(key) {
            continue;
        }
        let has_access = system
            .has_non_atomic_access_at(&state, &mut exec)
            .expect("state access classification");
        if has_access {
            return true;
        }
        let expansion = system
            .successors(&state, &mut exec)
            .expect("state successors");
        for (_, successor) in expansion.successors {
            let (key, _) = system.state_key(&successor, &exec).expect("successor key");
            if !seen.contains(&key) {
                queue.push_back(successor);
            }
        }
    }
    false
}

/// Whether `transition` is the step at the node named `node`, the last
/// segment of its static declaration path.
fn is_at(transition: &ProtocolTransition, node: &str) -> bool {
    transition
        .node()
        .is_some_and(|path| path.rsplit('/').next() == Some(node))
}

/// The counterexample `outcome` carries.
fn violated(
    outcome: ModelCheckOutcome<ProtocolTransition>,
) -> TemporalCounterexample<ProtocolTransition> {
    let ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
        panic!("{outcome:?}");
    };
    *counterexample
}

/// The position the trace reaches by the step at `node`.
fn position_of(counterexample: &TemporalCounterexample<ProtocolTransition>, node: &str) -> u64 {
    let at = counterexample
        .prefix
        .iter()
        .position(|step| is_at(&step.transition, node))
        .unwrap_or_else(|| panic!("a step at {node}"));
    u64::try_from(at + 1).expect("small")
}

/// FR-224-AC-1 (TC-669), the `ra` half: ADR-025 §10's message-passing shape
/// with `data` non-atomic and a `release` flag store and `acquire` flag load
/// carries one `RaceFreedom` item, which settles `proved`.
#[trace("TC-669", "FR-224-AC-1")]
#[test]
fn a_release_acquire_flag_proves_race_freedom_under_ra() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = unit(&message_passing("", "release", "acquire"), &MP);
    assert_eq!(race_freedom_item_count(&case, &ra()), 1);
    let outcome = case.check(&ra(), ModelCheckItem::RaceFreedom, None);
    assert!(
        matches!(outcome, ModelCheckOutcome::Holds { .. }),
        "{outcome:?}"
    );
    let record = case.settle_race(&ra(), outcome, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Proved, "{record:?}");
}

#[trace("TC-3245", "FR-126-AC-33", "FR-126-AC-34", "FR-224-AC-1")]
#[test]
fn spill_search_parity_for_race_freedom() {
    let case = unit(&message_passing("", "release", "acquire"), &MP);
    let selection = ra();
    crate::model_settle_support::search::assert_protocol(
        || case.subject(&selection),
        case.temporal_clock_selections(),
        ModelCheckItem::RaceFreedom,
    );
}

/// FR-224-AC-2 (TC-669), the `ra` half, and FR-227-AC-3 (TC-672), its first
/// sentence: with a `relaxed` flag the item settles `refuted` under `ra`
/// with kind `Race{location: data, earlier, later}`, `earlier` the position
/// of `data := 1` and `later` that of `r2 := data`, and the counterexample
/// replays to `reproduced-with-evaluated-witness`.
#[trace("TC-669", "FR-224-AC-2")]
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_relaxed_flag_refutes_race_freedom_under_ra_and_the_race_replays() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = unit(&message_passing("", "relaxed", "relaxed"), &MP);
    assert_eq!(race_freedom_item_count(&case, &ra()), 1);
    let outcome = case.check(&ra(), ModelCheckItem::RaceFreedom, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("the original outcome must retain its counterexample: {outcome:?}");
    };
    let counterexample = counterexample.as_ref();
    assert_eq!(
        counterexample.kind,
        CounterexampleKind::Race(Race {
            location: location_of(&case, "x"),
            earlier: position_of(counterexample, "Sx"),
            later: position_of(counterexample, "Lx"),
        })
    );
    assert_eq!(
        counterexample
            .prefix
            .last()
            .map(|step| is_at(&step.transition, "Lx")),
        Some(true),
        "the prefix ends at the step that completes the race"
    );
    let record = case.settle_race(&ra(), outcome, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");
    let counterexample = record
        .into_counterexample()
        .expect("the original race witness is retained");
    let replayed = case
        .replay_race(&ra(), *counterexample)
        .expect("the race replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// The settlement of `payload`'s replay, which must be the `ReplayParity`
/// verdict disagreement: the replay completed, and found no race where the
/// payload claimed one. A prefix that failed to replay would settle with the
/// `NoValue` cause instead.
fn disagreement(case: &Case, payload: TemporalCounterexample<ProtocolTransition>) {
    disagreement_under(case, &ra(), payload);
}

/// [`disagreement`] under the resolved models `selection`.
fn disagreement_under(
    case: &Case,
    selection: &[MemorySelection],
    payload: TemporalCounterexample<ProtocolTransition>,
) {
    let replayed = case.replay_race(selection, payload).expect("replays");
    let ModelTraceObservation::Inconclusive(cause) = replayed.settlement() else {
        panic!("{replayed:?}");
    };
    let DisagreementCause::Verdicts { proved, replayed } = cause else {
        panic!("{cause:?}");
    };
    assert_eq!(proved.category(), Category::Violation);
    assert_eq!(replayed.category(), Category::Success);
}

/// FR-227-AC-3 (TC-672), the forged races: an envelope whose `earlier` names
/// the flag store, which is not an access to `data`, settles `inconclusive`,
/// `ReplayParity`; so does the `release`/`acquire` shape, whose `data` load
/// runs only after its flag load read 1, with a forged race on `data`.
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_forged_race_settles_inconclusive_under_ra() {
    let relaxed = unit(&message_passing("", "relaxed", "relaxed"), &MP);
    let counterexample = violated(relaxed.check(&ra(), ModelCheckItem::RaceFreedom, None));
    let CounterexampleKind::Race(race) = counterexample
        .kind
        .copy_within(fixture_bounds(), fixture_storage())
        .expect("bounded race kind")
    else {
        panic!("a race counterexample");
    };
    let mut forged = counterexample.fixture_copy();
    forged.kind = CounterexampleKind::Race(Race {
        earlier: position_of(&counterexample, "Sy"),
        ..race.clone()
    });
    disagreement(&relaxed, forged);

    // The release/acquire shape has no race: the path to its data load, after
    // a flag load that read 1, with a race claimed on `data`.
    let ordered = unit(&message_passing("", "release", "acquire"), &MP);
    let path = [
        Hop::Fork,
        Hop::At("Sx", None),
        Hop::At("Sy", None),
        Hop::At("Ly", Some(0)),
        Hop::At("Lx", Some(0)),
    ];
    let forged = forged_race(&ordered, &path, race.location, 2, 5);
    disagreement(&ordered, forged);
}

/// A step of a hand-walked path: the `fork`, or the step at a node with the
/// read depth it chose.
#[derive(Clone, Copy)]
enum Hop {
    Fork,
    Kind(StepKind),
    /// The step at the node, whatever its read depth.
    Node(&'static str),
    At(&'static str, Option<u64>),
}

/// A counterexample of kind `Race{location, earlier, later}` over the prefix
/// `path` walks through `case`'s `ra` system from its initial state.
fn forged_race(
    case: &Case,
    path: &[Hop],
    location: Location,
    earlier: u64,
    later: u64,
) -> TemporalCounterexample<ProtocolTransition> {
    forged_race_under(case, &ra(), Ra::default(), path, location, earlier, later)
}

/// [`forged_race`] over `memory`, the model `selection` resolves to.
fn forged_race_under<M: MemoryModel>(
    case: &Case,
    selection: &[MemorySelection],
    memory: M,
    path: &[Hop],
    location: Location,
    earlier: u64,
    later: u64,
) -> TemporalCounterexample<ProtocolTransition> {
    let system = case.concrete_system(selection, memory).expect("builds");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let mut state = system
        .try_initial(&mut exec)
        .expect("initial states settle")
        .remove(0);
    let mut prefix = Vec::new();
    for hop in path {
        let (transition, next) = system
            .successors(&state, &mut exec)
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| match hop {
                Hop::Fork => transition.kind() == StepKind::Fork,
                Hop::Kind(kind) => transition.kind() == *kind,
                Hop::Node(node) => is_at(transition, node),
                Hop::At(node, read) => {
                    is_at(transition, node)
                        && transition
                            .memory_choice()
                            .and_then(|choice| choice.read_depth)
                            == *read
                }
            })
            .unwrap_or_else(|| panic!("a step for the hop of the path is enabled"));
        let (_, state_key) = SubjectSystem::state_key(&system, &next, &exec).expect("a key");
        prefix.push(ModelStep {
            transition: system.reported(transition, &next).expect("reports"),
            post_state: state_key,
            delay: None,
        });
        state = next;
    }
    TemporalCounterexample {
        initial_state: 0,
        prefix,
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Race(Race {
            location,
            earlier,
            later,
        }),
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

/// FR-224-AC-4 (TC-669), the `ra` half: in the `relaxed`-flag shape the
/// authored claim `always holds(not (r1 = 1 and r2 = 0))` settles `refuted`
/// with a counterexample of kind `Formula`, the same verdict as with `data`
/// atomic and `relaxed`.
#[trace("TC-669", "FR-224-AC-4")]
#[test]
fn a_race_changes_no_authored_claims_verdict_under_ra() {
    let verdict = |data: &str| {
        let case = unit(&message_passing(data, "relaxed", "relaxed"), &MP);
        let counterexample = violated(case.claim(&ra(), None));
        counterexample.kind
    };
    assert_eq!(verdict(""), CounterexampleKind::Formula);
    assert_eq!(verdict("relaxed"), CounterexampleKind::Formula);
}

/// `message_passing`'s branches `a` and `b` over the extra contracts `extra`
/// and the channel members `members`.
fn unit_with(members: &str, extra: &str, a: &str, b: &str) -> Case {
    let run = litmus_run(&[("a", a.to_owned()), ("b", b.to_owned())], "");
    Case::protocol_profiled(
        &(contracts() + extra + &protocol_with("SB", members, &run) + NO_BOTH_ZERO),
        &MP,
    )
}

/// The reader of `message_passing`: it loads `data` after a flag load with
/// `flag_load` that read 1, then `after`.
fn reader(flag_load: &str, before_data: &str) -> String {
    format!(
        "sequence B {{ {} choice Pick by c visible (bLy) {{ case yes when {{ bLy and true }} \
         sequence Yes {{ {before_data} {} }} \
         case no when {{ not (bLy and true) }} sequence Skip {{ }} }} }}",
        attempt("Ly", "c", "Core::look", flag_load, "LooksY, Looked"),
        load_ordered("Lx", "x", 2, ""),
    )
}

/// Whether `outcome` proved the item over its subject.
fn holds(outcome: &ModelCheckOutcome<ProtocolTransition>) -> bool {
    matches!(outcome, ModelCheckOutcome::Holds { .. })
}

/// FR-227-AC-3 (TC-672), the fence branches of replay: in fence-based message
/// passing (`data := 1; fence release; flag := 1 relaxed` against `r1 := flag
/// relaxed; fence acquire; r2 := data`) the fences order the accesses, so the
/// item proves, and a race forged on `data` is refused. The release fence
/// sets `rel` for the `flag` store although the location was first touched
/// after the fence (RC11, ADR-025 RA-5).
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_forged_race_through_release_and_acquire_fences_is_refused() {
    let writer = steps(
        "A",
        &[
            put("Sx", "x", ""),
            "fence F1 ordering release;".to_owned(),
            put("Sy", "y", "relaxed"),
        ],
    );
    let case = unit_with(
        "",
        "",
        &writer,
        &reader("relaxed", "fence F2 ordering acquire;"),
    );
    let outcome = case.check(&ra(), ModelCheckItem::RaceFreedom, None);
    assert!(holds(&outcome), "{outcome:?}");
    let path = [
        Hop::Fork,
        Hop::At("Sx", None),
        Hop::Node("F1"),
        Hop::At("Sy", None),
        Hop::At("Ly", Some(0)),
        Hop::Node("F2"),
        Hop::At("Lx", Some(0)),
    ];
    let forged = forged_race(&case, &path, location_of(&case, "x"), 2, 7);
    disagreement(&case, forged);

    // Without the acquire fence the same shape races, and the race replays.
    let racy = unit_with("", "", &writer, &reader("relaxed", ""));
    let counterexample = violated(racy.check(&ra(), ModelCheckItem::RaceFreedom, None));
    assert!(matches!(counterexample.kind, CounterexampleKind::Race(_)));
    let replayed = racy.replay_race(&ra(), counterexample).expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// FR-227-AC-3 (TC-672), the read-modify-write branch of replay: a `release`
/// `add` on the flag publishes `data` to the `acquire` flag load, so the item
/// proves and a forged race is refused.
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_forged_race_through_a_release_read_modify_write_is_refused() {
    let extra = "pre AddY using v on M::Cell::add { self.id = 1 and self.v < 3 }\n";
    let writer = format!(
        "sequence A {{ {}{} }}",
        put("Sx", "x", ""),
        attempt("Ay", "w", "Cell::add", "release", "AddY, AddOne"),
    );
    let case = unit_with("", extra, &writer, &reader("acquire", ""));
    let outcome = case.check(&ra(), ModelCheckItem::RaceFreedom, None);
    assert!(holds(&outcome), "{outcome:?}");
    let path = [
        Hop::Fork,
        Hop::At("Sx", None),
        Hop::Node("Ay"),
        Hop::At("Ly", Some(0)),
        Hop::At("Lx", Some(0)),
    ];
    let forged = forged_race(&case, &path, location_of(&case, "x"), 2, 5);
    disagreement(&case, forged);
}

/// FR-227-AC-3 (TC-672), the nested `fork` and `join` branches of replay: a
/// branch stores `data` in an inner `parallel` and joins it, beside a branch
/// that loads `data` unsynchronised. The item refutes, and the race replays
/// over a prefix that forks and joins the inner `parallel`.
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_race_replays_through_a_nested_fork_and_join() {
    let writer = format!(
        "sequence A {{ parallel Inner {{ branch i sequence I {{ {} }} branch j sequence J {{ }} }} \
         join all [i, j]; }}",
        put("Sx", "x", ""),
    );
    let reader = steps("B", &[load_ordered("Lx", "x", 2, "")]);
    let case = unit_with("", "", &writer, &reader);
    let counterexample = violated(case.check(&ra(), ModelCheckItem::RaceFreedom, None));
    let kinds: Vec<StepKind> = counterexample
        .prefix
        .iter()
        .map(|step| step.transition.kind())
        .collect();
    assert!(kinds.iter().filter(|kind| **kind == StepKind::Fork).count() >= 2);
    let replayed = case
        .replay_race(&ra(), counterexample)
        .expect("the race replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// The channel `ch` whose delivery is unknown, so `duplicate` and `lose`
/// steps exist.
const LOSSY: &str = "channel ch from w to w carries Boolean ordering unordered \
                     delivery unknown capacity 2 overflow block;";

/// `data := 1` before or after the `send`, beside a branch that receives
/// and loads `data`.
fn channel_case(store_before_send: bool) -> Case {
    let send = "send Tx via ch as (tx: Boolean) { tx };";
    let store = put("Sx", "x", "");
    let sender = if store_before_send {
        format!("sequence Sender {{ {store} {send} }}")
    } else {
        format!("sequence Sender {{ {send} {store} }}")
    };
    let receiver = format!(
        "sequence Recv {{ receive Rx via ch of s::Sender::Tx as (rx: Boolean) {{ true }}; {} }}",
        load_ordered("Lx", "x", 2, ""),
    );
    let run = format!(
        "sequence Main {{ parallel Both {{ branch s {sender} branch r {receiver} }} \
         join all [s, r]; }}"
    );
    Case::protocol_profiled(
        &(contracts() + &protocol_with("SB", LOSSY, &run) + NO_BOTH_ZERO),
        &MP,
    )
}

/// FR-227-AC-3 (TC-672), the `send` and `receive` branches of replay, and the
/// receive-side join of the race summary: `data` stored before the `send`
/// happens before the load after the `receive`, so the item proves; a race
/// forged on `data` is refused, also over a path through a `duplicate` of the
/// queued entry on the lossy channel.
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_forged_race_through_a_lossy_channel_is_refused() {
    let case = channel_case(true);
    let outcome = case.check(&ra(), ModelCheckItem::RaceFreedom, None);
    assert!(holds(&outcome), "{outcome:?}");
    let location = location_of(&case, "x");
    let direct = [
        Hop::Fork,
        Hop::At("Sx", None),
        Hop::Node("Tx"),
        Hop::Node("Rx"),
        Hop::At("Lx", Some(0)),
    ];
    disagreement(&case, forged_race(&case, &direct, location.clone(), 2, 5));
    let duplicated = [
        Hop::Fork,
        Hop::At("Sx", None),
        Hop::Node("Tx"),
        Hop::Kind(StepKind::Duplicate),
        Hop::Node("Rx"),
        Hop::At("Lx", Some(0)),
    ];
    disagreement(&case, forged_race(&case, &duplicated, location, 2, 6));
}

/// The queued-send carrier (`carry_after`, `carried_after`): `data` stored
/// after the `send` is not ordered before the load after the `receive`, so
/// the item refutes with a race that replays. The queued entry's view must
/// not learn of the later store. It asserts no acceptance criterion: FR-224-AC-5's
/// channel variant, which would back it, is deferred to QSL-995.
#[test]
fn a_store_after_the_send_races_with_the_receivers_load() {
    let case = channel_case(false);
    let counterexample = violated(case.check(&ra(), ModelCheckItem::RaceFreedom, None));
    assert_eq!(
        counterexample.kind,
        CounterexampleKind::Race(Race {
            location: location_of(&case, "x"),
            earlier: position_of(&counterexample, "Sx"),
            later: position_of(&counterexample, "Lx"),
        })
    );
    let replayed = case.replay_race(&ra(), counterexample).expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// The race-freedom item names a protocol subject: EN-1 refuses it over a
/// model subject, and so do the SMT facade and the replay of a race
/// counterexample, all with `invalid-value`. It asserts no acceptance
/// criterion; it backs a refusal no AC names.
#[test]
fn the_race_freedom_item_over_a_model_subject_is_refused() {
    use crate::counter::{package_with_clauses, subject as model_subject, CONTRACT};
    let documents = ModelDocuments::new(crate::counter::document(false));
    let (package, _) = package_with_clauses(&documents.document, CONTRACT, &[]);
    let mut documents = documents;
    let start = documents.start("s0", &[("c", 0)]);
    let second = start.clone();
    let subject = model_subject(&package, &documents, vec![start], &["c"]);
    let refusal = fsl_analyze::model_check::check_model(
        fsl_analyze::model_check::ModelCheckRequest {
            native_execution_limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: &[],
            subject: model_subject(&package, &documents, vec![second], &["c"]),
            item: ModelCheckItem::RaceFreedom,
            max_depth: None,
            limits: ModelCheckLimits::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
            reductions: Default::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("refused");
    assert!(
        matches!(refusal, ModelCheckRefusal::RaceOverModel),
        "{refusal:?}"
    );

    let refused = fsl_replay::encode_smt_query(
        &subject,
        ModelCheckItem::RaceFreedom,
        fsl_replay::SmtQueryKind::InductionBase { depth: 1 },
        &fsl_replay::SmtEncodingLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect_err("refused");
    assert_eq!(refused.code(), Some("invalid-value"));
}

/// FR-224 with the closure checker: a certificate that holds every reachable
/// state of the relaxed-flag subject under the race-freedom key is rejected
/// `BadState` at the post-state of the step that completes the race. The
/// certificate is the deadlock-freedom run's states with the key an honest
/// race-freedom proof carries. It asserts no acceptance criterion; FR-224's
/// ACs name no closure-certificate rule.
#[test]
fn a_closure_certificate_over_a_racy_edge_is_rejected_bad_state() {
    let relaxed = unit(&message_passing("", "relaxed", "relaxed"), &MP);
    let ordered = unit(&message_passing("", "release", "acquire"), &MP);
    let certificate = |outcome: ModelCheckOutcome<ProtocolTransition>| match outcome {
        ModelCheckOutcome::Holds {
            certificate: ProofCertificate::Closure(certificate),
            ..
        } => certificate,
        other => panic!("{other:?}"),
    };
    let honest = certificate(ordered.check(&ra(), ModelCheckItem::RaceFreedom, None));
    let mut forged = certificate(relaxed.check(&ra(), ModelCheckItem::DeadlockFreedom, None));
    let key = honest.states[0].automaton_state.clone();
    for state in &mut forged.states {
        state.automaton_state = key.clone();
    }
    let checked = check_protocol_closure(
        &fsl_analyze::model_check::protocol_certificate_request(
            relaxed.subject(&ra()),
            &crate::route::TestRoot::new().exec(),
            &[],
            ModelCheckItem::RaceFreedom,
            None,
            None,
            None,
            None,
        )
        .expect("the protocol certificate route remains bounded")
        .expect("the protocol item names its package"),
        &forged,
        &ModelCheckLimits::default(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .expect("the request is checked");
    let TemporalCertificateCheck::Rejected(rejection) = checked else {
        panic!("{checked:?}");
    };
    assert_eq!(rejection.rule, CertificateRule::BadState);
}

/// A sender that stores `data` then sends the same payload, twice in a
/// `repeat`, beside a receiver that receives once and loads `data`, over a
/// channel of capacity `capacity` with `overflow`. The second
/// send is after the second store; the first is not.
fn repeat_case(ordering: &str, capacity: u32, overflow: &str, store_first: bool) -> Case {
    let store = put("Sx", "x", "");
    let send = "send Tx via ch as (tx: Boolean) { tx };";
    let body = if store_first {
        format!("{store} {send}")
    } else {
        format!("{send} {store}")
    };
    let sender = format!(
        "sequence Sender {{ repeat Loop by w visible () max 2 while {{ true }} \
         sequence Body {{ {body} }} exhausted sequence Out {{ }} }}"
    );
    let receiver = format!(
        "sequence Recv {{ receive Rx via ch of s::Sender::Loop::Body::Tx as (rx: Boolean) \
         {{ true }}; {} }}",
        load_ordered("Lx", "x", 2, ""),
    );
    let run = format!(
        "sequence Main {{ parallel Both {{ branch s {sender} branch r {receiver} }} \
         join all [s, r]; }}"
    );
    let channel = format!(
        "channel ch from w to w carries Boolean ordering {ordering} delivery unknown \
         capacity {capacity} overflow {overflow};"
    );
    Case::protocol_profiled(
        &(contracts() + &protocol_with("SB", &channel, &run) + NO_BOTH_ZERO),
        &MP,
    )
}

/// QSL-932 gap analysis FND-005: a `repeat` sends one payload twice, the
/// second entry displacing the first (`overflow loss head`, capacity 1), and
/// the receiver takes the second, which carries both stores. A race forged
/// on the second store is refused; replay used to match the receive to the
/// displaced first entry and accept it.
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_forged_race_after_a_displaced_send_is_refused() {
    let case = repeat_case("fifo by (m: Boolean) { true }", 1, "loss head", true);
    let path = [
        Hop::Fork,
        Hop::Node("Sx"),
        Hop::Node("Tx"),
        Hop::Node("Sx"),
        Hop::Node("Tx"),
        Hop::Node("Rx"),
        Hop::At("Lx", Some(0)),
    ];
    let forged = forged_race(&case, &path, location_of(&case, "x"), 4, 7);
    disagreement(&case, forged);
}

/// The displaced-send race over an `unordered` channel whose `loss head`
/// keeps its queue in send order (ADR-027 PS-7): replay follows the engine's
/// append, so the receive matches the second entry and the forged race on
/// the second store is refused.
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_forged_race_after_a_displaced_send_on_a_send_ordered_queue_is_refused() {
    let case = repeat_case("unordered", 1, "loss head", true);
    let path = [
        Hop::Fork,
        Hop::Node("Sx"),
        Hop::Node("Tx"),
        Hop::Node("Sx"),
        Hop::Node("Tx"),
        Hop::Node("Rx"),
        Hop::At("Lx", Some(0)),
    ];
    let forged = forged_race(&case, &path, location_of(&case, "x"), 4, 7);
    disagreement(&case, forged);
}

/// A `duplicate` keeps the original queued and adds one copy after the equal
/// entries of an `unordered` queue. Taking the first of the equal entries
/// after it is the older send, which carries only the first store, so the
/// second store races with the load and replay reproduces the race.
#[trace("TC-672", "FR-227-AC-3")]
#[test]
fn a_duplicate_leaves_the_original_in_place_and_adds_one_copy_after_it() {
    let case = repeat_case("unordered", 3, "block", true);
    let path = [
        Hop::Fork,
        Hop::Node("Sx"),
        Hop::Node("Tx"),
        Hop::Node("Sx"),
        Hop::Node("Tx"),
        Hop::Kind(StepKind::Duplicate),
        Hop::Node("Rx"),
        Hop::At("Lx", Some(0)),
    ];
    let race = forged_race(&case, &path, location_of(&case, "x"), 4, 8);
    let replayed = case.replay_race(&ra(), race).expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// Entries of equal bytes (same send, thread and payload) are one choice of
/// the engine, which takes the first. A `repeat` sends one payload before and
/// after `data := 1` over a lossy channel; the earlier entry does not carry
/// the store, so the item refutes with a race, and the race replays. It asserts
/// no acceptance criterion; it guards the single-receiver case of FND-012.
#[test]
fn equal_queue_entries_with_different_views_still_expose_the_race() {
    let case = repeat_case("unordered", 2, "block", false);
    let counterexample = violated(case.check(&ra(), ModelCheckItem::RaceFreedom, None));
    assert!(matches!(counterexample.kind, CounterexampleKind::Race(_)));
    let replayed = case.replay_race(&ra(), counterexample).expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// FND-012 of QSL-932: queued entries of equal bytes but different carried
/// views are different choices. `s` sends one payload twice from a `repeat`
/// and, after each send, receives an ack that `w` sends after storing `data`,
/// so its first entry does not carry the store and its second does. `r1`
/// receives, then sets a `relaxed` flag; `r2` receives only after reading
/// that flag as 1, which orders nothing, and is the only reader of `data`.
/// The engine must also give `r1` the later entry and `r2` the earlier one,
/// where `r2` races with the store; the item refutes with a race that
/// replays. It asserts no acceptance criterion.
#[test]
fn a_second_receiver_of_an_older_equal_entry_races_with_the_store() {
    let sender = "sequence S { repeat Loop by w visible () max 2 while { true } \
         sequence Body { send Tx via ch as (tx: Boolean) { tx }; \
         receive Ak via ch2 of w::W::Acks::Ack as (ak: Boolean) { true }; } \
         exhausted sequence Out { } }";
    let writer = format!(
        "sequence W {{ {} repeat Acks by w visible () max 2 while {{ true }} \
         send Ack via ch2 as (ack: Boolean) {{ ack }}; exhausted sequence OutW {{ }} }}",
        put("Sx", "x", ""),
    );
    let first = format!(
        "sequence R1 {{ receive Ra via ch of s::S::Loop::Body::Tx as (ra: Boolean) \
         {{ true }}; {} }}",
        put("Sy", "y", "relaxed"),
    );
    let second = format!(
        "sequence R2 {{ {} choice Pick2 by c visible (bLy) {{ case yes when {{ bLy and true }} \
         sequence Y {{ receive Rb via ch of s::S::Loop::Body::Tx as (rb: Boolean) \
         {{ true }}; {} }} case no when {{ not (bLy and true) }} sequence Skip2 {{ }} }} }}",
        attempt("Ly", "c", "Core::look", "relaxed", "LooksY, Looked"),
        load_ordered("Lx", "x", 2, ""),
    );
    let run = format!(
        "sequence Main {{ parallel Both {{ branch w {writer} branch s {sender} \
         branch r1 {first} branch r2 {second} }} join all [w, s, r1, r2]; }}"
    );
    let channels = "channel ch from w to w carries Boolean ordering unordered \
                    delivery exactly-once-premise capacity 2 overflow block; \
                    channel ch2 from w to w carries Boolean ordering unordered \
                    delivery exactly-once-premise capacity 2 overflow block;";
    let case = Case::protocol_profiled(
        &(contracts() + &protocol_with("SB", channels, &run) + NO_BOTH_ZERO),
        &MP,
    );
    let counterexample = violated(case.check(&ra(), ModelCheckItem::RaceFreedom, None));
    assert!(matches!(counterexample.kind, CounterexampleKind::Race(_)));
    let replayed = case.replay_race(&ra(), counterexample).expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// FND-012 of QSL-932, under `tso`: queued entries of equal bytes but different carried
/// views are different choices. `s` sends one payload twice from a `repeat`
/// and, after each send, receives an ack that `w` sends after storing `data`,
/// so its first entry does not carry the store and its second does. `r1`
/// receives, then sets a `relaxed` flag; `r2` receives only after reading
/// that flag as 1, which orders nothing, and is the only reader of `data`.
/// The engine must also give `r1` the later entry and `r2` the earlier one,
/// where `r2` races with the store; the item refutes with a race that
/// replays. It asserts no acceptance criterion.
#[test]
fn a_second_receiver_of_an_older_equal_entry_races_with_the_store_under_tso() {
    let sender = "sequence S { repeat Loop by w visible () max 2 while { true } \
         sequence Body { send Tx via ch as (tx: Boolean) { tx }; \
         receive Ak via ch2 of w::W::Acks::Ack as (ak: Boolean) { true }; } \
         exhausted sequence Out { } }";
    let writer = format!(
        "sequence W {{ {} repeat Acks by w visible () max 2 while {{ true }} \
         send Ack via ch2 as (ack: Boolean) {{ ack }}; exhausted sequence OutW {{ }} }}",
        put("Sx", "x", ""),
    );
    let first = format!(
        "sequence R1 {{ receive Ra via ch of s::S::Loop::Body::Tx as (ra: Boolean) \
         {{ true }}; {} }}",
        put("Sy", "y", "relaxed"),
    );
    let second = format!(
        "sequence R2 {{ {} choice Pick2 by c visible (bLy) {{ case yes when {{ bLy and true }} \
         sequence Y {{ receive Rb via ch of s::S::Loop::Body::Tx as (rb: Boolean) \
         {{ true }}; {} }} case no when {{ not (bLy and true) }} sequence Skip2 {{ }} }} }}",
        attempt("Ly", "c", "Core::look", "relaxed", "LooksY, Looked"),
        load_ordered("Lx", "x", 2, ""),
    );
    let run = format!(
        "sequence Main {{ parallel Both {{ branch w {writer} branch s {sender} \
         branch r1 {first} branch r2 {second} }} join all [w, s, r1, r2]; }}"
    );
    let channels = "channel ch from w to w carries Boolean ordering unordered \
                    delivery exactly-once-premise capacity 2 overflow block; \
                    channel ch2 from w to w carries Boolean ordering unordered \
                    delivery exactly-once-premise capacity 2 overflow block;";
    let case = Case::protocol_profiled(
        &(contracts() + &protocol_with("SB", channels, &run) + NO_BOTH_ZERO),
        &MP,
    );
    let counterexample = violated(case.check(&tso(), ModelCheckItem::RaceFreedom, None));
    assert!(matches!(counterexample.kind, CounterexampleKind::Race(_)));
    let replayed = case.replay_race(&tso(), counterexample).expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// FR-224-AC-2 (TC-669), the `tso` half: with a `relaxed` flag the item
/// settles `refuted` under `tso` with kind `Race{location: data, earlier,
/// later}`, `earlier` the position of `data := 1` and `later` that of
/// `r2 := data`, and the counterexample replays to `reproduced`.
#[trace("TC-669", "FR-224-AC-2")]
#[test]
fn a_relaxed_flag_refutes_race_freedom_under_tso_and_the_race_replays() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let case = unit(&message_passing("", "relaxed", "relaxed"), &MP);
    assert_eq!(race_freedom_item_count(&case, &tso()), 1);
    let outcome = case.check(&tso(), ModelCheckItem::RaceFreedom, None);
    let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
        panic!("the original outcome must retain its counterexample: {outcome:?}");
    };
    let counterexample = counterexample.as_ref();
    assert_eq!(
        counterexample.kind,
        CounterexampleKind::Race(Race {
            location: location_of_under(&case, "x", &tso()),
            earlier: position_of(counterexample, "Sx"),
            later: position_of(counterexample, "Lx"),
        })
    );
    let record = case.settle_race(&tso(), outcome, &mut output_owner);
    assert_eq!(record.label(), ResultLabel::Refuted, "{record:?}");
    let counterexample = record
        .into_counterexample()
        .expect("the original race witness is retained");
    let replayed = case
        .replay_race(&tso(), *counterexample)
        .expect("the race replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// FR-227 "For `kind: Race`" under `tso` (no acceptance criterion states it
/// for `tso`): a race forged on the `release`/`acquire` shape, whose `data` load runs after a flag load that read the flushed
/// `release` store, settles `inconclusive`, `ReplayParity`: the store buffer
/// and `flush` give the load a happens-before the forged race contradicts.
#[test]
fn a_forged_race_settles_inconclusive_under_tso() {
    let case = unit(&message_passing("", "release", "acquire"), &MP);
    let path = [
        Hop::Fork,
        Hop::At("Sx", None),
        Hop::At("Sy", None),
        Hop::Kind(StepKind::Memory),
        Hop::Kind(StepKind::Memory),
        Hop::At("Ly", None),
        Hop::At("Lx", None),
    ];
    let location = location_of_under(&case, "x", &tso());
    let forged = forged_race_under(&case, &tso(), Tso::default(), &path, location, 2, 7);
    disagreement_under(&case, &tso(), forged);
}

/// Walk `case`'s `tso` system along `path` and return the JSON of the state
/// key after each hop.
fn tso_keys_after(case: &Case, path: &[Hop]) -> Vec<Json> {
    let system = case
        .concrete_system(&tso(), Tso::default())
        .expect("builds");
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let mut state = system
        .try_initial(&mut exec)
        .expect("initial states settle")
        .remove(0);
    let mut keys = Vec::new();
    for hop in path {
        let (_, next) = system
            .successors(&state, &mut exec)
            .expect("expands")
            .successors
            .into_iter()
            .find(|(transition, _)| match hop {
                Hop::Fork => transition.kind() == StepKind::Fork,
                Hop::Kind(kind) => transition.kind() == *kind,
                Hop::Node(node) | Hop::At(node, _) => is_at(transition, node),
            })
            .unwrap_or_else(|| panic!("a step for the hop of the path is enabled"));
        let (key, _) = system.state_key(&next, &exec).expect("a key");
        keys.push(serde_json::from_slice::<Json>(&key).expect("JSON"));
        state = next;
    }
    keys
}

/// The identity of the object a location of the unit names: its key.
fn identity(name: &str) -> String {
    name.to_owned()
}

/// The value of the entry of the map member `member` whose key has `kind`
/// and which `pick` accepts.
fn entry_of(member: &Json, kind: &str, pick: impl Fn(&Json) -> bool) -> Json {
    member["entries"]
        .as_array()
        .expect("a map")
        .iter()
        .find(|entry| entry["key"]["type"] == json!(kind) && pick(&entry["key"]))
        .unwrap_or_else(|| panic!("an entry of {kind}"))["value"]
        .clone()
}

/// The race entry of `kind` for the location `name`.
fn race_entry(member: &Json, kind: &str, name: &str) -> Json {
    entry_of(member, kind, |key| {
        key["location"]["object"]["identity"] == json!(identity(name))
    })
}

/// The thread entry of `kind` of the branch `branch`.
fn thread_entry(member: &Json, kind: &str, branch: &str) -> Json {
    entry_of(member, kind, |key| {
        key["thread"]["steps"][0]["branch"] == json!(branch)
    })
}

/// The write Boolean a race map holds for the location `name`.
fn write_of(map: &Json, name: &str) -> bool {
    map["entries"]
        .as_array()
        .expect("a map")
        .iter()
        .find(|entry| entry["key"]["object"]["identity"] == json!(identity(name)))
        .unwrap_or_else(|| panic!("a map entry for {name}"))["value"]["write"]
        .as_bool()
        .expect("a Boolean")
}

/// Every queue entry in `key` that carries a view, with the member naming it.
fn carried(key: &Json, found: &mut Vec<(String, Json)>) {
    match key {
        Json::Object(members) => {
            if members.contains_key("entry") {
                for member in ["race", "view"] {
                    if let Some(value) = members.get(member) {
                        found.push((member.to_owned(), value.clone()));
                    }
                }
            }
            members.values().for_each(|value| carried(value, found));
        }
        Json::Array(values) => values.iter().for_each(|value| carried(value, found)),
        _ => {}
    }
}

/// FR-224-AC-6 (TC-669): in the message-passing shape under `tso`, the state
/// after the writer's `data := 1` holds `data`'s race-summary entry, the
/// writer's `race-summaries` entry mapping `data` to `"write":true` in `cur`
/// and `acq` and `"write":false` in `rel` for `flag`, and the buffered `data`
/// element's `race` member mapping it to `"write":false`. The buffered `flag`
/// element, and after `flush` the `race-memory` entry for `flag`, map `data` to
/// `"write":true` with a `release` store and `"write":false` with a `relaxed`
/// one. The item settles `proved` with the `release` store and `acquire` load
/// and with the flag passed by a `send` and `receive`, whose queue entry holds
/// the writer's `cur` map under the member `race`, and `refuted` with the
/// `relaxed` flag.
#[trace("TC-669", "FR-224-AC-6")]
#[test]
fn the_tso_race_summary_holds_the_typed_values_of_the_message_passing_shape() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let path = [
        Hop::Fork,
        Hop::Node("Sx"),
        Hop::Node("Sy"),
        Hop::Kind(StepKind::Memory),
        Hop::Kind(StepKind::Memory),
    ];
    for (flag, carries) in [("release", true), ("relaxed", false)] {
        let case = unit(&message_passing("", flag, "acquire"), &MP);
        let keys = tso_keys_after(&case, &path);
        let stored = &keys[1]["memory"];
        let summary = race_entry(stored, "race-summary", "x");
        assert_eq!(summary["last_write"]["atomic"], json!(false));
        assert_eq!(
            summary["last_write"]["thread"]["steps"][0]["branch"],
            json!("a")
        );
        assert_eq!(summary["last_reads"]["entries"], json!([]));
        let writer = thread_entry(stored, "race-summaries", "a");
        assert!(write_of(&writer["cur"], "x"), "{flag}");
        assert!(write_of(&writer["acq"], "x"), "{flag}");
        let rel = &writer["rel"]["entries"]
            .as_array()
            .expect("a map")
            .iter()
            .find(|entry| entry["key"]["object"]["identity"] == json!(identity("y")))
            .expect("the release summary for flag")["value"];
        assert!(!write_of(rel, "x"), "{flag}");
        let buffer = thread_entry(stored, "store-buffer", "a");
        assert!(!write_of(&buffer["elements"][0]["race"], "x"), "{flag}");
        let flagged = thread_entry(&keys[2]["memory"], "store-buffer", "a");
        assert_eq!(
            write_of(&flagged["elements"][1]["race"], "x"),
            carries,
            "{flag}"
        );
        let memory = race_entry(&keys[4]["memory"], "race-memory", "y");
        assert_eq!(write_of(&memory, "x"), carries, "{flag}");
    }

    let case = unit(&message_passing("", "release", "acquire"), &MP);
    let outcome = case.check(&tso(), ModelCheckItem::RaceFreedom, None);
    assert!(holds(&outcome), "{outcome:?}");
    assert_eq!(
        case.settle_race(&tso(), outcome, &mut output_owner).label(),
        ResultLabel::Proved
    );

    let sent = channel_case(true);
    let outcome = sent.check(&tso(), ModelCheckItem::RaceFreedom, None);
    assert!(holds(&outcome), "{outcome:?}");
    assert_eq!(
        sent.settle_race(&tso(), outcome, &mut output_owner).label(),
        ResultLabel::Proved
    );
    let keys = tso_keys_after(
        &sent,
        &[
            Hop::Fork,
            Hop::Node("Sx"),
            Hop::Kind(StepKind::Memory),
            Hop::Node("Tx"),
        ],
    );
    let mut entries = Vec::new();
    carried(&keys[3], &mut entries);
    assert_eq!(entries.len(), 1, "{entries:?}");
    assert_eq!(entries[0].0, "race");
    assert!(write_of(&entries[0].1, "x"));

    let relaxed = unit(&message_passing("", "relaxed", "relaxed"), &MP);
    let outcome = relaxed.check(&tso(), ModelCheckItem::RaceFreedom, None);
    assert_eq!(
        relaxed
            .settle_race(&tso(), outcome, &mut output_owner)
            .label(),
        ResultLabel::Refuted
    );
}

/// FR-224-AC-7: the RMW is not enabled initially; it becomes enabled only
/// after the other branch stores `x := 1`.
fn delayed_rmw_case(ordering: &str) -> Case {
    let extra = "pre RmwAfterStore using v on M::Cell::add { self.id = 0 and self.v = 1 }\n";
    let writer = format!(
        "sequence A {{ {}{} }}",
        load_ordered("Lx", "x", 2, ""),
        put("Sx", "x", "release"),
    );
    let rmw = attempt("Rmw", "w", "Cell::add", ordering, "RmwAfterStore, AddOne");
    let reader = format!("sequence B {{ {rmw} }}");
    unit_with("", extra, &writer, &reader)
}

/// FR-224-AC-7 (TC-669): the RMW and its shared location count when enabled
/// in a reachable state, even though the initial state disables it.
#[trace("TC-669", "FR-224-AC-7")]
#[test]
fn a_later_enabled_rmw_creates_the_race_freedom_item_under_ra_and_tso() {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    for selection in [&ra()[..], &tso()[..]] {
        let acquire = delayed_rmw_case("acquire");
        let reachable = if selection[0].model == MemoryModelName::Ra {
            has_reachable_non_atomic_access(&acquire, selection, Ra::default())
        } else {
            has_reachable_non_atomic_access(&acquire, selection, Tso::default())
        };
        assert!(reachable, "{selection:?}");
        let outcome = acquire.check(selection, ModelCheckItem::RaceFreedom, None);
        assert!(holds(&outcome), "{selection:?}: {outcome:?}");

        let relaxed = delayed_rmw_case("relaxed");
        let reachable = if selection[0].model == MemoryModelName::Ra {
            has_reachable_non_atomic_access(&relaxed, selection, Ra::default())
        } else {
            has_reachable_non_atomic_access(&relaxed, selection, Tso::default())
        };
        assert!(reachable, "{selection:?}");
        let outcome = relaxed.check(selection, ModelCheckItem::RaceFreedom, None);
        let ModelCheckOutcome::Violated { counterexample, .. } = &outcome else {
            panic!("the original outcome must retain its counterexample: {outcome:?}");
        };
        let counterexample = counterexample.as_ref();
        let CounterexampleKind::Race(race) = &counterexample.kind else {
            panic!("the delayed RMW counterexample is a race: {counterexample:?}");
        };
        assert!(
            matches!(
                &race.location,
                Location::Field { object, field }
                    if object.object().as_str() == "x" && field.node.ends_with("/Cell/v")
            ),
            "{selection:?}: {:?}",
            race.location
        );
        assert_eq!(
            race.earlier,
            position_of(counterexample, "Lx"),
            "{selection:?}"
        );
        assert_eq!(
            race.later,
            position_of(counterexample, "Rmw"),
            "{selection:?}"
        );
        assert_eq!(
            relaxed
                .settle_race(selection, outcome, &mut output_owner)
                .label(),
            ResultLabel::Refuted,
            "{selection:?}"
        );
    }
}

/// FR-224-AC-3 (TC-669), the `tso` half: a subject whose shared accesses are
/// all atomic carries no `RaceFreedom` item under `tso`, nor does the AC-1
/// shape under `sc`; two items over one subject give one item, whose identity
/// differs between the `tso` and `ra` requests. The AC-1 shape's unit
/// selects no protocol profile, so its item is settled `unsupported` with no
/// request item (FSpec FR-368-AC-24) and is counted there; the identities are
/// compared over two plain stores in a unit that selects the profile.
#[trace("TC-669", "FR-224-AC-3")]
#[test]
fn the_race_freedom_item_is_derived_only_for_a_weak_subject_with_a_non_atomic_access() {
    let atomic = unit(&message_passing("relaxed", "release", "acquire"), &MP);
    assert_eq!(race_freedom_item_count(&atomic, &tso()), 0);
    let plain = unit(&message_passing("", "release", "acquire"), &MP);
    let sc = [select("SB::Main::Both", MemoryModelName::Sc)];
    assert_eq!(race_freedom_item_count(&plain, &sc), 0);
    assert_eq!(race_freedom_item_count(&plain, &tso()), 1);
    let emitted = two_plain_stores();
    assert_ne!(
        race_freedom_obligation(&emitted, &tso()),
        race_freedom_obligation(&emitted, &ra())
    );
}

/// FR-227 "For `kind: Race`" under `tso`, over the fence and the locked
/// paths of replay (no acceptance criterion states them for `tso`): in
/// fence-based message passing the fences order the accesses, and in a
/// `release` read-modify-write on the flag the locked access does, so the item
/// proves and a race forged on `data` is refused.
#[test]
fn a_forged_race_through_tso_fences_and_a_locked_access_is_refused() {
    let writer = steps(
        "A",
        &[
            put("Sx", "x", ""),
            "fence F1 ordering release;".to_owned(),
            put("Sy", "y", "relaxed"),
        ],
    );
    let case = unit_with(
        "",
        "",
        &writer,
        &reader("relaxed", "fence F2 ordering acquire;"),
    );
    let outcome = case.check(&tso(), ModelCheckItem::RaceFreedom, None);
    assert!(holds(&outcome), "{outcome:?}");
    let path = [
        Hop::Fork,
        Hop::Node("Sx"),
        Hop::Node("F1"),
        Hop::Node("Sy"),
        Hop::Kind(StepKind::Memory),
        Hop::Kind(StepKind::Memory),
        Hop::Node("Ly"),
        Hop::Node("F2"),
        Hop::Node("Lx"),
    ];
    let location = location_of_under(&case, "x", &tso());
    let forged = forged_race_under(&case, &tso(), Tso::default(), &path, location, 2, 9);
    disagreement_under(&case, &tso(), forged);

    let extra = "pre AddY using v on M::Cell::add { self.id = 1 and self.v < 3 }\n";
    let writer = format!(
        "sequence A {{ {}{} }}",
        put("Sx", "x", ""),
        attempt("Ay", "w", "Cell::add", "release", "AddY, AddOne"),
    );
    let locked = unit_with("", extra, &writer, &reader("acquire", ""));
    let outcome = locked.check(&tso(), ModelCheckItem::RaceFreedom, None);
    assert!(holds(&outcome), "{outcome:?}");
    let path = [
        Hop::Fork,
        Hop::Node("Sx"),
        Hop::Kind(StepKind::Memory),
        Hop::Node("Ay"),
        Hop::Node("Ly"),
        Hop::Node("Lx"),
    ];
    let location = location_of_under(&locked, "x", &tso());
    let forged = forged_race_under(&locked, &tso(), Tso::default(), &path, location, 2, 6);
    disagreement_under(&locked, &tso(), forged);
}

/// FR-227 "For `kind: Race`" under `tso`, over replay's `send` and `receive`
/// (no acceptance criterion states it for `tso`): `data` stored and flushed
/// before the `send` happens before the load after the `receive`, so a race
/// forged on it is refused; stored after the `send` it races, and the race
/// replays.
#[test]
fn a_forged_race_through_a_tso_channel_is_refused_and_a_real_one_replays() {
    let case = channel_case(true);
    let path = [
        Hop::Fork,
        Hop::Node("Sx"),
        Hop::Kind(StepKind::Memory),
        Hop::Node("Tx"),
        Hop::Node("Rx"),
        Hop::Node("Lx"),
    ];
    let location = location_of_under(&case, "x", &tso());
    let forged = forged_race_under(&case, &tso(), Tso::default(), &path, location, 2, 6);
    disagreement_under(&case, &tso(), forged);

    let racy = channel_case(false);
    let counterexample = violated(racy.check(&tso(), ModelCheckItem::RaceFreedom, None));
    assert!(matches!(counterexample.kind, CounterexampleKind::Race(_)));
    let replayed = racy.replay_race(&tso(), counterexample).expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// QSL-995 review FND-001, under `tso` (no acceptance criterion states it):
/// `tso` has no counterpart of the global fence view `S` (ADR-025 DR-3), so
/// `seq_cst` fences order nothing between threads. In `a: x := 1; fence
/// seq_cst; y := 1` against `b: fence seq_cst; r1 := y; r2 := x` the item
/// refutes and the race replays.
#[test]
fn seq_cst_fences_do_not_order_threads_under_tso() {
    let writer = steps(
        "A",
        &[
            put("Sx", "x", ""),
            "fence F1 ordering seq_cst;".to_owned(),
            put("Sy", "y", "relaxed"),
        ],
    );
    let reader = format!(
        "sequence B {{ fence F2 ordering seq_cst; {} choice Pick by c visible (bLy) {{ \
         case yes when {{ bLy and true }} {} case no when {{ not (bLy and true) }} sequence Skip {{ }} }} }}",
        attempt("Ly", "c", "Core::look", "relaxed", "LooksY, Looked"),
        load_ordered("Lx", "x", 2, ""),
    );
    let case = unit_with("", "", &writer, &reader);
    let counterexample = violated(case.check(&tso(), ModelCheckItem::RaceFreedom, None));
    assert!(matches!(counterexample.kind, CounterexampleKind::Race(_)));
    let replayed = case.replay_race(&tso(), counterexample).expect("replays");
    assert!(
        matches!(
            replayed.settlement(),
            ModelTraceObservation::Reproduced { .. }
        ),
        "{replayed:?}"
    );
}

/// FSpec FR-368-AC-14 and AC-17 with FR-429 and FR-438, the producer half:
/// over two threads that each store `x` with no `ordering` under `ra`, in a
/// unit selecting the protocol profile, a request whose
/// caller items are a temporal item over the protocol subject `SB`, one over
/// the model subject of `SB`'s own model, and a second over `SB`, holds those
/// three first in that order. The derived items follow, grouped by the
/// subject's first occurrence: `SB`'s `deadlock-freedom` and then its
/// `race-freedom` item, and then the model subject's `deadlock-freedom`
/// item, since a protocol subject and a model subject over one model are two
/// subjects. `SB`'s two derived items name its protocol clause node's
/// `declaration` occurrence at ordinal 0, which the emitted package's source
/// map holds, not the `model_root` the model subject's item names. Both are
/// unbounded `temporal-satisfaction` items routed as `ReachableInvariant`
/// with the untimed candidates EN-1 and EN-6, and the race-freedom item's
/// identity holds `SB`'s resolved models.
#[trace("FSpec-TC-431", "FSpec-FR-368-AC-14")]
#[trace("FSpec-TC-302", "FSpec-FR-368-AC-17")]
#[trace("FSpec-TC-392", "FSpec-FR-438-AC-2")]
#[trace("TC-650", "FR-205-AC-1")]
#[test]
fn a_protocol_subjects_derived_items_follow_the_callers_at_its_clause_node() {
    let case = two_plain_stores();
    assert!(!case.accesses(&ra()).non_atomic().is_empty());
    let subject = case.subject(&ra());
    let models = models_of(&subject);
    let graph = case.checked().checker_record();
    let (protocol, protocol_facts) = protocol_of(graph, "SB");
    let clause = node_occurrence(&graph.checked().temporal_clauses()[0]);
    let other = other_claim();
    let protocol_item = |occurrence| ProtocolTemporalItem {
        occurrence,
        subject: &subject.protocol,
        protocol,
        facts: protocol_facts,
        models: &models,
        non_atomic_access: true,
    };
    let model_subject = "SB's model".to_owned();
    let selections: BTreeSet<&str> = graph
        .model_roots()
        .map(|(selection, _)| selection.identity.as_str())
        .collect();
    let record = Requirements::new(Capability::TemporalSatisfaction, ClaimExtent::Bounded);
    let mut request = ModelRequest::new();
    request.protocol(&protocol_item(&clause), &record);
    request.authored(
        &ModelTemporalItem {
            occurrence: &clause,
            subject: &model_subject,
            package: graph,
        },
        &record,
        &selections,
    );
    request.protocol(&protocol_item(&other), &record);
    let written = request
        .derived(
            &registry(),
            None,
            &DerivedLimits::default(),
            (fixture_bounds(), fixture_storage()),
        )
        .expect("bounded derived request");

    let kinds: Vec<_> = written.items().iter().map(RequestItem::item_kind).collect();
    assert_eq!(
        kinds,
        [
            Some(ItemKind::Formula),
            Some(ItemKind::Formula),
            Some(ItemKind::Formula),
            Some(ItemKind::DeadlockFreedom),
            Some(ItemKind::RaceFreedom),
            Some(ItemKind::DeadlockFreedom),
        ]
    );
    let subjects: Vec<_> = written
        .items()
        .iter()
        .map(|item| {
            (*written
                .obligation(item.index())
                .expect("its obligation")
                .subject)
                .clone()
        })
        .collect();
    let sb = subject.protocol.clone();
    assert_eq!(
        subjects,
        [
            sb.clone(),
            model_subject.clone(),
            sb.clone(),
            sb.clone(),
            sb,
            model_subject.clone()
        ]
    );
    for (position, item) in written.items().iter().enumerate() {
        assert_eq!(item.index().get(), position);
    }

    let node = protocol.node().expect("SB's clause has a node");
    let anchor = OccurrenceKey::declaration(node.clone(), fixture_bounds(), fixture_storage())
        .expect("bounded declaration anchor");
    let package = case.checked();
    let selections = tcb_01_event_position_selection(package);
    let emission = fsl_package::emit(
        package,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
        }
        .through_original_operation(),
    )
    .expect("the package emits with its selected TCB-01 clock");
    assert!(emission.source_map().regions(&anchor).is_some());
    for item in &written.items()[3..5] {
        assert_eq!(item.occurrence(), &anchor);
        assert_eq!(item.kind(), Capability::TemporalSatisfaction);
        assert_eq!(item.property_form(), Some(PropertyForm::ReachableInvariant));
        assert_eq!(
            ids(item.candidates().expect("a derived item's candidates")),
            [en1::BACKEND_ID, en6::BACKEND_ID]
        );
    }
    assert_ne!(written.items()[5].occurrence(), &anchor);
    assert_eq!(
        written
            .obligation(written.items()[4].index())
            .map(|obligation| &obligation.kind),
        Some(&ObligationKind::RaceFreedom {
            protocol: protocol.node().cloned(),
            terminal: protocol_facts.terminal_node(),
            models: models.clone(),
        })
    );
    let clause_key = crate::fixture_ids::node_key([41]);
    let terminal_a = crate::fixture_ids::node_key([42]);
    let terminal_b = crate::fixture_ids::node_key([43]);
    assert_ne!(
        ObligationKind::ProtocolAuthored {
            occurrence: clause.clone(),
            protocol: Some(clause_key.clone()),
            terminal: Some(terminal_a),
            models: models.clone(),
        },
        ObligationKind::ProtocolAuthored {
            occurrence: clause.clone(),
            protocol: Some(clause_key),
            terminal: Some(terminal_b),
            models: models.clone(),
        },
        "a reused clause key does not collapse distinct terminal members"
    );
    assert!(written.unanchored().is_empty());
}

/// FSpec FR-425 with FR-429, FR-438 and FR-368's order: the resolved models
/// are part of the protocol subject, so caller items over `SB` under `ra`
/// and under `tso` are over two protocol subjects, each with its own
/// deadlock-freedom item and race-freedom item over its models. The
/// subjects follow in the order each first occurs, so the subject of an item
/// between the two stands between their derived items.
#[trace("FSpec-TC-392", "FSpec-FR-438-AC-2")]
#[trace("FSpec-TC-302", "FSpec-FR-368-AC-17")]
#[trace("TC-650", "FR-205-AC-1")]
#[test]
fn each_set_of_resolved_models_of_one_subject_gets_its_derived_items() {
    let case = two_plain_stores();
    let under_ra = case.subject(&ra());
    let under_tso = case.subject(&tso());
    let (ra_models, tso_models) = (models_of(&under_ra), models_of(&under_tso));
    assert_ne!(ra_models, tso_models);
    let graph = case.checked().checker_record();
    let (protocol, protocol_facts) = protocol_of(graph, "SB");
    let clause = node_occurrence(&graph.checked().temporal_clauses()[0]);
    let between = OccurrenceKey::generated(
        crate::fixture_ids::node_key([8]),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded claim occurrence");
    let other = other_claim();
    let sb = under_ra.protocol.clone();
    let elsewhere = "Elsewhere".to_owned();
    let item = |occurrence, subject, models| ProtocolTemporalItem {
        occurrence,
        subject,
        protocol,
        facts: protocol_facts,
        models,
        non_atomic_access: true,
    };
    let written = protocol_request(&[
        item(&clause, &sb, &ra_models),
        item(&between, &elsewhere, &ra_models),
        item(&other, &sb, &tso_models),
    ]);
    let derived: Vec<_> = written.items()[3..]
        .iter()
        .map(|item| {
            let obligation = written.obligation(item.index()).expect("its obligation");
            (
                item.item_kind(),
                (*obligation.subject).clone(),
                obligation.kind.clone(),
            )
        })
        .collect();
    let deadlock = |subject: &String, models: &[(String, MemoryModelName)]| {
        (
            Some(ItemKind::DeadlockFreedom),
            subject.clone(),
            ObligationKind::ProtocolDeadlockFreedom {
                protocol: protocol.node().cloned(),
                terminal: protocol_facts.terminal_node(),
                models: models.to_vec(),
            },
        )
    };
    let race = |subject: &String, models: &[(String, MemoryModelName)]| {
        (
            Some(ItemKind::RaceFreedom),
            subject.clone(),
            ObligationKind::RaceFreedom {
                protocol: protocol.node().cloned(),
                terminal: protocol_facts.terminal_node(),
                models: models.to_vec(),
            },
        )
    };
    assert_eq!(
        derived,
        [
            deadlock(&sb, &ra_models),
            race(&sb, &ra_models),
            deadlock(&elsewhere, &ra_models),
            race(&elsewhere, &ra_models),
            deadlock(&sb, &tso_models),
            race(&sb, &tso_models),
        ]
    );
    assert!(written.unanchored().is_empty());
}

/// FSpec FR-425 for authored items: the resolved models are part of the
/// protocol subject and so of the authored obligation identity, so one
/// clause over `SB` under `ra` and under `tso` is two request items, each
/// subject's derived items following in the order each first occurs; the
/// same clause under `ra` again is the first item.
#[trace("FSpec-TC-302", "FSpec-FR-368-AC-17")]
#[test]
fn one_clause_under_two_sets_of_resolved_models_is_two_items() {
    let case = two_plain_stores();
    let under_ra = case.subject(&ra());
    let under_tso = case.subject(&tso());
    let (ra_models, tso_models) = (models_of(&under_ra), models_of(&under_tso));
    let graph = case.checked().checker_record();
    let (protocol, protocol_facts) = protocol_of(graph, "SB");
    let clause = node_occurrence(&graph.checked().temporal_clauses()[0]);
    let sb = under_ra.protocol.clone();
    let item = |models| ProtocolTemporalItem {
        occurrence: &clause,
        subject: &sb,
        protocol,
        facts: protocol_facts,
        models,
        non_atomic_access: true,
    };
    let record = Requirements::new(Capability::TemporalSatisfaction, ClaimExtent::Bounded);
    let mut request = ModelRequest::new();
    let first = request.protocol(&item(&ra_models), &record);
    let second = request.protocol(&item(&tso_models), &record);
    assert_eq!(request.protocol(&item(&ra_models), &record), first);
    assert_ne!(first, second);
    let written = request
        .derived(
            &registry(),
            None,
            &DerivedLimits::default(),
            (fixture_bounds(), fixture_storage()),
        )
        .expect("bounded derived request");
    let items: Vec<_> = written
        .items()
        .iter()
        .map(|item| {
            let obligation = written.obligation(item.index()).expect("its obligation");
            (item.item_kind(), obligation.kind.clone())
        })
        .collect();
    let authored = |models: &[(String, MemoryModelName)]| {
        (
            Some(ItemKind::Formula),
            ObligationKind::ProtocolAuthored {
                occurrence: clause.clone(),
                protocol: protocol.node().cloned(),
                terminal: protocol_facts.terminal_node(),
                models: models.to_vec(),
            },
        )
    };
    let deadlock = |models: &[(String, MemoryModelName)]| {
        (
            Some(ItemKind::DeadlockFreedom),
            ObligationKind::ProtocolDeadlockFreedom {
                protocol: protocol.node().cloned(),
                terminal: protocol_facts.terminal_node(),
                models: models.to_vec(),
            },
        )
    };
    let race = |models: &[(String, MemoryModelName)]| {
        (
            Some(ItemKind::RaceFreedom),
            ObligationKind::RaceFreedom {
                protocol: protocol.node().cloned(),
                terminal: protocol_facts.terminal_node(),
                models: models.to_vec(),
            },
        )
    };
    assert_eq!(
        items,
        [
            authored(&ra_models),
            authored(&tso_models),
            deadlock(&ra_models),
            race(&ra_models),
            deadlock(&tso_models),
            race(&tso_models),
        ]
    );
}

/// FSpec FR-368-AC-24 and AC-25: a protocol subject of a unit that selects
/// no protocol profile, whose checked clause has no node (FR-322
/// "Properties"), has no anchor. Its deadlock-freedom item, and its
/// race-freedom item exactly where FR-438 derives it (a weak resolved model
/// with a non-atomic access), are written as no request item and settled
/// `unsupported` with `unsupported_projection`/
/// `unsupported-requested-capability`, each detail naming the item kind and
/// that the unit selects no protocol profile. Under `sc`, or with every
/// access atomic, there is no race-freedom item at all, and in no case is
/// there a time-lock-freedom item, written or settled.
#[trace("FSpec-TC-431", "FSpec-FR-368-AC-24")]
#[trace("FSpec-TC-431", "FSpec-FR-368-AC-25")]
#[test]
fn a_protocol_subject_of_a_unit_with_no_protocol_profile_is_settled_unsupported() {
    let case = Case::without_protocol_profile(
        &(contracts() + &protocol("SB", &message_passing("", "release", "acquire")) + NO_BOTH_ZERO),
        &MP,
    );
    let graph = case.checked().checker_record();
    let (protocol, protocol_facts) = protocol_of(graph, "SB");
    assert_eq!(protocol.node(), None);
    let clause = node_occurrence(&graph.checked().temporal_clauses()[0]);
    let code = CatalogCode::new("unsupported_projection", "unsupported-requested-capability");
    let sc = [select("SB::Main::Both", MemoryModelName::Sc)];
    let cases: [(&[MemorySelection], bool, &[ItemKind]); 3] = [
        (
            &ra(),
            true,
            &[ItemKind::DeadlockFreedom, ItemKind::RaceFreedom],
        ),
        (&sc, true, &[ItemKind::DeadlockFreedom]),
        (&ra(), false, &[ItemKind::DeadlockFreedom]),
    ];
    for (selection, non_atomic_access, expected) in cases {
        let subject = case.subject(selection);
        let models = models_of(&subject);
        let written = protocol_request(&[ProtocolTemporalItem {
            occurrence: &clause,
            subject: &subject.protocol,
            protocol,
            facts: protocol_facts,
            models: &models,
            non_atomic_access,
        }]);
        let kinds: Vec<_> = written.items().iter().map(RequestItem::item_kind).collect();
        assert_eq!(kinds, [Some(ItemKind::Formula)], "{selection:?}");
        let unanchored: Vec<_> = written
            .unanchored()
            .iter()
            .map(|item| {
                assert_eq!(item.subject, "SB");
                assert_eq!(item.cause, NoAnchor::NoProtocolProfile);
                assert_eq!(item.catalog_code(), code);
                let detail = match item.kind {
                    ItemKind::DeadlockFreedom => {
                        "the deadlock-freedom item's protocol subject has no anchor: \
                         the unit selects no protocol profile"
                    }
                    ItemKind::RaceFreedom => {
                        "the race-freedom item's protocol subject has no anchor: \
                         the unit selects no protocol profile"
                    }
                    other => panic!("no {other:?} item is derived here"),
                };
                assert_eq!(item.detail(), detail);
                item.kind
            })
            .collect();
        assert_eq!(unanchored, expected, "{selection:?} {non_atomic_access}");
    }
}

/// The EN-1 run over `case`'s `SB` under `selection` deciding `item`, its
/// certificate check deciding `certified`, with no bounds of its own; its
/// counterexample replays by FR-217 for the race-freedom item or the
/// deadlock-freedom item.
fn protocol_run<'c>(
    case: &'c Case,
    selection: &'c [MemorySelection],
    item: ModelCheckItem<'c>,
    certified: ModelCheckItem<'c>,
) -> ProtocolItem<'c> {
    let race = matches!(item, ModelCheckItem::RaceFreedom);
    ProtocolItem {
        clocks: fsl_replay::SettlementClockSelection::Configured(
            case.temporal_clock_selections().to_vec(),
        ),
        request: ProtocolCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            workers: 1,
            temporal_clock_selections: case.temporal_clock_selections(),
            subject: case.subject(selection),
            item,
            constraint: None,
            max_depth: Some(1),
            max_store_buffer: None,
            max_messages: None,
            ignore_memory_constraints: false,
            max_live_instances: None,
            limits: ModelCheckLimits::default(),
        },
        evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
        certificate: Some(fsl_analyze::model_check::protocol_certificate_request(
            case.subject(selection),
            &crate::route::TestRoot::new().exec(),
            case.temporal_clock_selections(),
            certified,
            None,
            None,
            None,
            None,
        )
        .expect("the protocol certificate route remains bounded")
        .expect("the protocol item names its package")),
        engines: Default::default(),
        value: crate::route::value_limits(),
        replay: Some(Ok(case.replay_data(race))),
    }
}

/// Thread `a` of `SB` stores to `x` and thread `b` to `b_cell`, each with
/// no `ordering`, in a unit selecting the protocol profile, so `SB`'s
/// derived items are anchored and written: the two stores race when
/// `b_cell` is `x`.
fn profiled_stores(b_cell: &str) -> Case {
    let run = litmus_run(
        &[
            ("a", steps("A", &[put("Sa", "x", "")])),
            ("b", steps("B", &[put("Sb", b_cell, "")])),
        ],
        "",
    );
    Case::protocol_profiled(&(contracts() + &protocol("SB", &run) + NO_BOTH_ZERO), &MP)
}

/// The written request over `case`'s clause on the resolved subject, with the
/// caller's derived-item settings `limits`.
fn derived_request<'s>(
    case: &Case,
    subject: &'s ProtocolSubject<'_>,
    limits: &DerivedLimits,
) -> WrittenRequest<'s, String> {
    let models = models_of(subject);
    let graph = case.checked().checker_record();
    let clause = node_occurrence(&graph.checked().temporal_clauses()[0]);
    protocol_request_under(
        &[ProtocolTemporalItem {
            occurrence: &clause,
            subject: &subject.protocol,
            protocol: protocol_of(graph, "SB").0,
            facts: protocol_of(graph, "SB").1,
            models: &models,
            non_atomic_access: true,
        }],
        limits,
    )
}

/// The one written item of `kind` in `written`, with its obligation.
fn written_item(
    written: &WrittenRequest<'_, String>,
    kind: ItemKind,
) -> (RequestItem, ItemObligation<String>) {
    let mut items = items_of_kind(written, kind);
    assert_eq!(items.len(), 1, "one {kind:?} item");
    items.remove(0)
}

/// `analyze` over EN-1 alone of `items`.
fn analyzed(
    items: Vec<fsl_analyze::analyze::AnalyzeItem<'_>>,
    diagnostics: Option<fsl_foundation::budget::DiagnosticGrant>,
) -> (Vec<AnalyzeRecord>, fsl_foundation::budget::OutputAdmission) {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let records = analyze_items_with_diagnostics(
        &Engines::fsl().expect("the layer-A manifests register"),
        items,
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        diagnostics,
        &mut output_admission,
    )
    .expect("the native request states its applicable diagnostic policy");
    (records, output_admission)
}

/// FR-281-AC-2 over a protocol subject's derived items (FSpec FR-429,
/// FR-438): the written deadlock-freedom and race-freedom items run on EN-1
/// by `derived_protocol_item` and settle through `settle_protocol_check` at
/// their request indices. With the two threads storing to different cells
/// both settle `proved` under `ra`; with both storing to `x` the
/// race-freedom item settles `refuted`, its record carrying the replayed
/// race on `x`, and the deadlock-freedom item stays `proved`. The run's own
/// `max_depth` of 1 is dropped: a derived item is an exhaustive search.
#[trace("TC-762", "FR-281-AC-2")]
#[test]
fn a_protocol_subjects_derived_items_settle_through_analyze_on_en1() {
    let selection = ra();
    #[derive(Debug, Eq, PartialEq)]
    enum TerminalKind {
        Proved,
        Refuted,
    }
    let terminal_kind = |value: &TerminalValue| match value.native_value() {
        TerminalValue::Proved { .. } => TerminalKind::Proved,
        TerminalValue::Refuted => TerminalKind::Refuted,
        other => panic!("unexpected derived item terminal: {other:?}"),
    };
    #[allow(clippy::type_complexity)]
    let run = |case: &Case| -> (
        Vec<(usize, String, TerminalKind, Option<CounterexampleKind>)>,
        Vec<fsl_analyze::analyze::ItemCounterexample>,
    ) {
        let subject = case.subject(&selection);
        let written = derived_request(case, &subject, &DerivedLimits::default());
        let kinds: Vec<_> = written.items().iter().map(RequestItem::item_kind).collect();
        assert_eq!(
            kinds,
            [
                Some(ItemKind::Formula),
                Some(ItemKind::DeadlockFreedom),
                Some(ItemKind::RaceFreedom)
            ]
        );
        let items = [
            (ItemKind::DeadlockFreedom, ModelCheckItem::DeadlockFreedom),
            (ItemKind::RaceFreedom, ModelCheckItem::RaceFreedom),
        ]
        .into_iter()
        .map(|(kind, item)| {
            let (derived, obligation) = written_item(&written, kind);
            derived_protocol_item(
                &derived,
                &obligation,
                protocol_run(case, &selection, item, item),
            )
            .expect("the derived run")
        })
        .collect();
        let (records, _output_admission) = analyzed(
            items,
            Some(crate::analyze_cli_support::zero_diagnostic_grant()),
        );
        let summary = records
            .iter()
            .map(|record| {
                let (backend, value) = settled(record);
                (
                    record.request_index.get(),
                    backend,
                    terminal_kind(value),
                    record.protocol_counterexample().map(|counterexample| {
                        counterexample
                            .kind
                            .copy_within(fixture_bounds(), fixture_storage())
                            .expect("bounded counterexample kind")
                    }),
                )
            })
            .collect();
        (
            summary,
            fsl_analyze::analyze::split_records(
                records,
                case.checked(),
                &crate::route::TestRoot::new().exec(),
            )
            .1,
        )
    };

    let (ordered, none) = run(&profiled_stores("y"));
    assert!(none.is_empty());
    let [(1, deadlock_backend, deadlock, None), (2, race_backend, race, None)] = &ordered[..]
    else {
        panic!("{ordered:?}");
    };
    assert_eq!(deadlock_backend, en1::BACKEND_ID);
    assert_eq!(race_backend, en1::BACKEND_ID);
    assert_eq!(deadlock, &TerminalKind::Proved);
    assert_eq!(race, &TerminalKind::Proved);

    let racing = profiled_stores("x");
    let (racy, wires) = run(&racing);
    let [(1, _, deadlock, None), (2, race_backend, TerminalKind::Refuted, Some(kind))] = &racy[..]
    else {
        panic!("{racy:?}");
    };
    assert_eq!(race_backend, en1::BACKEND_ID);
    assert_eq!(deadlock, &TerminalKind::Proved);
    let CounterexampleKind::Race(race) = kind else {
        panic!("{kind:?}");
    };
    assert_eq!(race.location, location_of(&racing, "x"));
    // FR-438 "Race counterexample": `kind: race` and the `race` member naming
    // the location and the two positions, over FR-433's protocol subject.
    let [found] = wires.as_slice() else {
        panic!("one counterexample: {wires:?}");
    };
    let wire = found.wire.as_ref().expect("a race is spelled");
    assert_eq!(wire["kind"], "race");
    assert_eq!(wire["race"]["earlier"], race.earlier.to_string());
    assert_eq!(wire["race"]["later"], race.later.to_string());
    assert!(wire["race"]["location"].is_object());
    assert_eq!(wire["subject"]["type"], "protocol-subject");
    assert_eq!(wire["subject"]["protocol"], "SB");
    assert_eq!(wire["subject"]["over"]["type"], "reference");
    // `SB` activates `on origin`: no instance budget applies (FR-433).
    assert!(wire.get("max_live_instances").is_none());
    assert!(wire.get("blocked").is_none());
    for step in wire["prefix"].as_array().expect("steps") {
        assert_eq!(step["transition"]["type"], "protocol-transition");
        assert!(step["post_state"]["key"].is_string());
    }
}

/// FR-281-AC-2: a refuted protocol item whose subject is unavailable cannot
/// be spelled. It settles `failed` and the document survives, rather than
/// staying `refuted` with no counterexample.
#[trace("TC-762", "FR-281-AC-2")]
#[test]
fn a_refuted_protocol_item_without_a_subject_settles_failed() {
    let case = profiled_stores("x");
    let selection = ra();
    let subject = case.subject(&selection);
    let written = derived_request(&case, &subject, &DerivedLimits::default());
    let (derived, obligation) = written_item(&written, ItemKind::RaceFreedom);
    let item = derived_protocol_item(
        &derived,
        &obligation,
        protocol_run(
            &case,
            &selection,
            ModelCheckItem::RaceFreedom,
            ModelCheckItem::RaceFreedom,
        ),
    )
    .expect("the derived run");
    let (mut records, mut output_admission) = analyzed(
        vec![item],
        Some(crate::analyze_cli_support::zero_diagnostic_grant()),
    );
    assert!(records[0].protocol_counterexample().is_some());
    records[0].protocol_subject = None;
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    let (mut terminals, found) =
        fsl_analyze::analyze::split_records(records, case.checked(), &exec);
    assert!(found.is_empty());
    assert!(matches!(
        terminals[0].value().native_value(),
        TerminalValue::Failed
    ));
    fsl_analyze::analyze::analyze_document(&mut terminals, &found, &exec, &mut output_admission)
        .expect("the document survives");
}

/// FR-411-AC-6 for a protocol subject: the public `protocol_item` refuses a
/// derived item's run, deadlock or race freedom, with `DerivedRun`, so it
/// settles only through `derived_protocol_item`.
#[trace("TC-1142", "FR-411-AC-6")]
#[test]
fn protocol_item_refuses_a_derived_run() {
    let case = profiled_stores("y");
    let selection = ra();
    let index = fsl_foundation::RequestIndex::new(1);
    for (label, item) in [
        ("deadlock freedom", ModelCheckItem::DeadlockFreedom),
        ("race freedom", ModelCheckItem::RaceFreedom),
    ] {
        assert_eq!(
            fsl_analyze::analyze::protocol_item(index, protocol_run(&case, &selection, item, item))
                .err(),
            Some(DerivedItemMismatch::DerivedRun { index }),
            "{label}"
        );
    }
}

/// FSpec FR-368-AC-20 for a protocol subject's derived item through
/// `derived_protocol_item`: the caller's `max_states` reaches EN-1's run,
/// and its `max_messages` reaches both the run and the certificate check, so
/// the settled record states that bound; an unset limit keeps EN-1's
/// default.
#[trace("FSpec-TC-431", "FSpec-FR-368-AC-20")]
#[test]
fn a_protocol_derived_items_caller_limits_reach_en1() {
    let case = profiled_stores("y");
    let selection = ra();
    let settle = |limits: &DerivedLimits| {
        let subject = case.subject(&selection);
        let written = derived_request(&case, &subject, limits);
        let (derived, obligation) = written_item(&written, ItemKind::RaceFreedom);
        let item = protocol_run(
            &case,
            &selection,
            ModelCheckItem::RaceFreedom,
            ModelCheckItem::RaceFreedom,
        );
        analyzed(
            vec![derived_protocol_item(&derived, &obligation, item).expect("the race-freedom run")],
            Some(crate::analyze_cli_support::zero_diagnostic_grant()),
        )
        .0
        .remove(0)
    };

    let one_state = DerivedLimits::from_settings([("max_states", 1)]).expect("a member");
    assert!(matches!(
        settled(&settle(&one_state)).1.native_value(),
        TerminalValue::Incomplete(IncompleteCause::Stopped { stop })
            if stop.setting == Some(ModelCheckLimit::MaxStates.setting())
                && stop.bound == Some(1)
    ));

    let bound = |record: &AnalyzeRecord| {
        record
            .protocol_check
            .as_ref()
            .and_then(|check| check.memory_bound())
            .map(|stated| stated.bound)
    };
    let messages = |value| MemoryBound {
        member: MemoryBoundMember::MaxMessages,
        value,
    };
    let default = settle(&DerivedLimits::default());
    assert_eq!(bound(&default), Some(messages(4)));
    let two = DerivedLimits::from_settings([("max_messages", 2)]).expect("a member");
    let bounded = settle(&two);
    assert_eq!(bound(&bounded), Some(messages(2)));
    assert!(
        matches!(
            settled(&bounded).1.native_value(),
            TerminalValue::Proved { .. }
        ),
        "{bounded:?}"
    );
}

/// `derived_protocol_item` builds no item for a request item that is not a
/// protocol derived item, or for a run or certificate check that decides
/// another item than the request item's kind.
#[test]
fn a_protocol_derived_item_refuses_another_items_run() {
    let case = profiled_stores("y");
    let selection = ra();
    let subject = case.subject(&selection);
    let written = derived_request(&case, &subject, &DerivedLimits::default());
    let formula = &written.items()[0];
    let (deadlock, deadlock_obligation) = written_item(&written, ItemKind::DeadlockFreedom);
    let (race, race_obligation) = written_item(&written, ItemKind::RaceFreedom);
    let run = |item, certified| protocol_run(&case, &selection, item, certified);
    let obligation_of = |derived: &RequestItem| {
        if derived.index() == race.index() {
            race_obligation.clone()
        } else {
            deadlock_obligation.clone()
        }
    };
    let refusal = |derived: &RequestItem, item| {
        derived_protocol_item(derived, &obligation_of(derived), item).err()
    };
    assert_eq!(
        refusal(
            formula,
            run(
                ModelCheckItem::DeadlockFreedom,
                ModelCheckItem::DeadlockFreedom
            )
        ),
        Some(DerivedItemMismatch::NotDerived {
            index: formula.index()
        })
    );
    assert_eq!(
        refusal(
            &deadlock,
            run(ModelCheckItem::RaceFreedom, ModelCheckItem::RaceFreedom)
        ),
        Some(DerivedItemMismatch::OtherItem {
            index: deadlock.index(),
            kind: ItemKind::DeadlockFreedom,
        })
    );
    assert_eq!(
        refusal(
            &race,
            run(ModelCheckItem::RaceFreedom, ModelCheckItem::DeadlockFreedom)
        ),
        Some(DerivedItemMismatch::OtherItem {
            index: race.index(),
            kind: ItemKind::RaceFreedom,
        })
    );
}

/// SR-1826001 FND-001 (FSpec FR-425, FR-368-AC-17): a protocol subject's
/// resolved models are part of its identity, so a run or a certificate
/// check over `SB` under `tso` is no run of the `ra` subject's derived item:
/// `derived_protocol_item` refuses it, and the `tso` subject's own item
/// accepts its own run.
#[trace("FSpec-TC-302", "FSpec-FR-368-AC-17")]
#[test]
fn a_protocol_derived_item_refuses_a_run_over_other_resolved_models() {
    let case = profiled_stores("y");
    let (ra_selection, tso_selection) = (ra(), tso());
    for kind in [ItemKind::DeadlockFreedom, ItemKind::RaceFreedom] {
        let item = if kind == ItemKind::RaceFreedom {
            ModelCheckItem::RaceFreedom
        } else {
            ModelCheckItem::DeadlockFreedom
        };
        let (derived, obligation) = written_item(
            &derived_request(
                &case,
                &case.subject(&ra_selection),
                &DerivedLimits::default(),
            ),
            kind,
        );
        let mismatch = Some(DerivedItemMismatch::OtherItem {
            index: derived.index(),
            kind,
        });
        let tso_run = protocol_run(&case, &tso_selection, item, item);
        assert_eq!(
            derived_protocol_item(&derived, &obligation, tso_run).err(),
            mismatch,
            "{kind:?}: a tso run for the ra item"
        );
        // The run over ra, its certificate check over tso.
        let mut mixed = protocol_run(&case, &ra_selection, item, item);
        mixed
            .certificate
            .as_mut()
            .expect("the protocol run has a certificate request")
            .subject
            .memory = case.subject(&tso_selection).memory;
        assert_eq!(
            derived_protocol_item(&derived, &obligation, mixed).err(),
            mismatch,
            "{kind:?}: a tso certificate check for the ra item"
        );
        let (tso_derived, tso_obligation) = written_item(
            &derived_request(
                &case,
                &case.subject(&tso_selection),
                &DerivedLimits::default(),
            ),
            kind,
        );
        assert!(derived_protocol_item(
            &tso_derived,
            &tso_obligation,
            protocol_run(&case, &tso_selection, item, item)
        )
        .is_ok());
    }
}

/// SR-1826002 FND-001 (FSpec FR-368-AC-20, FR-439): under `tso` the
/// caller's `max_store_buffer` reaches both EN-1's run and the certificate
/// check through `derived_protocol_item`. Thread `a` stores twice, so
/// a buffer of one entry limits the run, which the record states as
/// reached, and the stated bound is the certificate check's; the default
/// bound is not reached.
#[trace("FSpec-TC-431", "FSpec-FR-368-AC-20")]
#[test]
fn a_protocol_derived_items_max_store_buffer_reaches_the_run_and_the_check() {
    let run = litmus_run(
        &[
            (
                "a",
                steps("A", &[put("Sa", "x", "relaxed"), put("Sc", "y", "relaxed")]),
            ),
            ("b", steps("B", &[put("Sb", "y", "relaxed")])),
        ],
        "",
    );
    let case = Case::protocol_profiled(&(contracts() + &protocol("SB", &run) + NO_BOTH_ZERO), &MP);
    let selection = tso();
    let settle = |limits: &DerivedLimits| {
        let subject = case.subject(&selection);
        let written = derived_request(&case, &subject, limits);
        let (derived, obligation) = written_item(&written, ItemKind::DeadlockFreedom);
        let item = protocol_run(
            &case,
            &selection,
            ModelCheckItem::DeadlockFreedom,
            ModelCheckItem::DeadlockFreedom,
        );
        analyzed(
            vec![derived_protocol_item(&derived, &obligation, item)
                .expect("the deadlock-freedom run")],
            None,
        )
        .0
        .remove(0)
    };
    let stated = |record: &AnalyzeRecord| {
        record
            .protocol_check
            .as_ref()
            .and_then(|check| check.memory_bound())
            .map(|stated| (stated.bound, stated.reached))
    };
    let buffer = |value| MemoryBound {
        member: MemoryBoundMember::MaxStoreBuffer,
        value,
    };
    let one = DerivedLimits::from_settings([("max_store_buffer", 1)]).expect("a member");
    let limited = settle(&one);
    let (bound, reached) = stated(&limited).expect("a tso record states its bound");
    assert_eq!(
        bound,
        buffer(1),
        "the certificate check's bound: {limited:?}"
    );
    assert!(reached, "the run was limited by the caller's bound");
    let (bound, reached) =
        stated(&settle(&DerivedLimits::default())).expect("a tso record states its bound");
    assert_ne!(bound, buffer(1));
    assert!(!reached, "the default bound does not limit two stores");
}
