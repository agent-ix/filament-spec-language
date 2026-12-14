// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-570, FR-574, FR-575 (TC-1410, TC-1414, TC-1415): projecting a checked
//! global protocol onto one role (ADR-036 slice 3).

use filament_checked::model::protocol::Port;
use filament_contract_model::{
    CheckedNodeId, CheckedPackageDispatchResult, CheckedPackageReadLimits, CheckedPackageV2,
};
use filament_exact::Cancel;
use fsl_analyze::protocol_analysis::{
    project as project_with_cancel, unsupported_construct, ProjectionOutcome, ProjectionRefusal,
    ProjectionRequest,
};
use fsl_package::protocol_view::clause_activation_trigger;
use fsl_replay::protocol_analysis::{
    replay_projection_counterexample, AnalysisOutcome, AssessedRootDraft, CapacityPremise,
    ChoiceBasis, DecisionOwner, GlobalStructure, InconclusiveCause, JoinPolicy, LocalEventKind,
    OutstandingPolicy, ProjectionBoundsDraft, ProjectionCounterexample, ProjectionDecision,
    ProjectionWitness, ProtocolAnalysisEvidence, ProtocolAnalysisKey, RunBudget, UnsupportedSlug,
    WalkDisagreement,
};
use fsl_replay::spine::replay_protocol_analysis;
use fsl_replay::{DecidingElement, ModelCheckLimit, ObservationIdentity, ReplaySource};
use ix_trace_rs::trace;

use crate::fill::{document, package, PACKAGE};
use crate::fixture_ids::{effective_id, universe_id};

fn assert_projection_counterexample_fields(
    actual: &ProjectionCounterexample,
    expected: &ProjectionCounterexample,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.key, expected.key);
    assert_eq!(actual.role, expected.role);
    assert_eq!(actual.decision, expected.decision);
    let control = projection_record_control(expected);
    assert_projection_record_fields(&actual.separating_witness, &control, owner);
    assert_projection_record_fields(&expected.separating_witness, &control, owner);
}

fn projection_record_control(expected: &ProjectionCounterexample) -> fsl_replay::RefinementWitness {
    let (deciding, position) = match &expected.decision {
        ProjectionDecision::Choice {
            choice,
            paths,
            actions,
            ..
        } => (
            actions[0].as_ref().map_or(choice, |action| &action.at.node),
            paths[0].len().saturating_sub(1),
        ),
        ProjectionDecision::ActingInstance { event, .. } => (
            &event.node,
            expected
                .separating_witness
                .trace_position
                .as_ref()
                .expect("a protocol position")
                .as_str()
                .parse()
                .expect("a validated protocol position"),
        ),
    };
    let root = fsl_replay::protocol_analysis::AssessedRoot::new(Some(root()))
        .expect("the fixture root is complete");
    let control = fsl_replay::RefinementWitness::new(&root, deciding, position)
        .expect("the native decision names its witness");
    control
}

fn assert_projection_record_fields(
    record: &fsl_replay::SeparatingWitnessRecord,
    control: &fsl_replay::RefinementWitness,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert!(record.quantifier.is_none());
    assert!(record.deciding_comparison.is_none());
    assert!(record.operands.is_none());
    assert!(record.decision_path.is_none());
    assert!(record.index.is_none());
    assert!(control
        .is(record, owner)
        .expect("the supplied owner funds native witness comparison"));
}

fn assert_projection_result_fields(
    actual: &ProjectionOutcome,
    expected: &ProjectionOutcome,
    owner: &mut fsl_foundation::budget::OutputAdmission,
) {
    assert_eq!(actual.key, expected.key);
    match (&actual.outcome, &expected.outcome) {
        (AnalysisOutcome::Proved(actual), AnalysisOutcome::Proved(expected)) => {
            assert_eq!(actual, expected)
        }
        (AnalysisOutcome::Refuted(actual), AnalysisOutcome::Refuted(expected)) => {
            assert_projection_counterexample_fields(actual, expected, owner)
        }
        (AnalysisOutcome::Inconclusive(actual), AnalysisOutcome::Inconclusive(expected)) => {
            assert_eq!(actual, expected)
        }
        (AnalysisOutcome::Unsupported(actual), AnalysisOutcome::Unsupported(expected)) => {
            assert_eq!(actual, expected)
        }
        (AnalysisOutcome::Failed(actual), AnalysisOutcome::Failed(expected)) => {
            assert_eq!(actual, expected)
        }
        (actual, expected) => panic!("projection result variants differ: {actual:?}, {expected:?}"),
    }
}

const MEMBERS: &str = "role Buyer on M::Cell;\nrole Seller on M::Cell;\nrole Warehouse on M::Cell;\n\
    channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
    channel Report from Warehouse to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
    channel Decision from Seller to Warehouse carries Note ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
    channel Pick from Seller to Warehouse carries PickMsg ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
    channel Cancelled from Seller to Warehouse carries CancelMsg ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
    channel Back from Warehouse to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
    channel Back2 from Warehouse to Seller carries PickMsg ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
    channel Fwd from Warehouse to Buyer carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;";

const RECORDS: &str = "record Ack { ok: Boolean; }\nrecord Note { ok: Boolean; }\n\
    record PickMsg { ok: Boolean; }\nrecord CancelMsg { ok: Boolean; }\n";

fn source(members: &str, run: &str) -> String {
    format!(
        "{RECORDS}protocol Flow using pp over (k: M::Cell) on origin {{\n{members}\nrun {run}\n\
         finish Done as (zz: Boolean) {{ true }};\n}}\n"
    )
}

pub(crate) fn admitted_source(text: &str) -> Box<CheckedPackageV2> {
    admitted(&package(text), PACKAGE, &document())
}

/// `checked` emitted and admitted with the domain package `domain`'s
/// `document` as its evidence.
pub(crate) fn admitted(
    checked: &fsl_package::CheckedPackage,
    domain: &str,
    document: &[u8],
) -> Box<CheckedPackageV2> {
    match checked_dispatch(checked, domain, document) {
        CheckedPackageDispatchResult::AdmittedV2(admitted) => admitted,
        other => panic!("IR admits the package: {other:?}"),
    }
}

fn checked_dispatch(
    checked: &fsl_package::CheckedPackage,
    domain: &str,
    document: &[u8],
) -> CheckedPackageDispatchResult {
    let graph = checked.checker_record();
    let clock = fsl_package::ClockConfiguration::EventPosition {
        sequence_authority: "protocol-projection-events".into(),
    };
    let mut selections = Vec::new();
    for (protocol, facts) in graph
        .checked()
        .protocols()
        .iter()
        .zip(graph.protocol_facts())
    {
        for (index, template) in protocol.obligations().compensations().iter().enumerate() {
            if matches!(
                template.temporal_profile(),
                Some(
                    filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
                        | filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension
                        | filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow
                )
            ) {
                selections.push(fsl_package::temporal_clock_selection(
                    graph.source().clone(),
                    facts
                        .compensation_span(index)
                        .expect("the checker keeps the span of each template"),
                    clock.clone(),
                ));
            }
        }
        for (index, awaited) in protocol.awaits().iter().enumerate() {
            if matches!(
                awaited.profile(),
                Some(
                    filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
                        | filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension
                        | filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow
                )
            ) {
                selections.push(fsl_package::temporal_clock_selection(
                    graph.source().clone(),
                    facts
                        .await_span(index)
                        .expect("the checker keeps the span of each await"),
                    clock.clone(),
                ));
            }
        }
    }
    for (temporal, temporal_facts) in graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
    {
        if matches!(
            temporal.clause().profile(),
            filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
                | filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension
                | filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow
        ) {
            selections.push(fsl_package::temporal_clock_selection(
                graph.source().clone(),
                temporal_facts.span(),
                clock.clone(),
            ));
        }
    }
    for (hyper, hyper_facts) in graph
        .checked()
        .hyper_clauses()
        .iter()
        .zip(graph.hyper_clause_facts())
    {
        if matches!(
            hyper.profile(),
            filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
                | filament_checked::model::temporal::TemporalProfile::FixedSampleFalseExtension
                | filament_checked::model::temporal::TemporalProfile::TimestampedEventFiniteWindow
        ) {
            selections.push(fsl_package::temporal_clock_selection(
                graph.source().clone(),
                hyper_facts.span(),
                clock.clone(),
            ));
        }
    }
    let emission = fsl_package::emit(
        checked,
        &fsl_package::EmitRequest {
            temporal_selections: Some(&selections),
            ..fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
        }
        .through_original_operation(),
    )
    .expect("the protocol package emits");
    let mut evidence = emission.evidence().clone();
    evidence
        .insert_domain_package_document(domain, document)
        .expect("fresh domain evidence");
    filament_contract_model::read_checked_package(
        emission.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        &evidence,
    )
}

fn flow(run: &str) -> Box<CheckedPackageV2> {
    admitted_source(&source(MEMBERS, run))
}

pub(crate) fn clause(package: &CheckedPackageV2) -> CheckedNodeId {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| &*node.semantic_form == "protocol_clause")
        .expect("one protocol clause")
        .node_id
        .clone()
}

pub(crate) fn named(package: &CheckedPackageV2, last: &str) -> CheckedNodeId {
    package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            node.declaration.as_ref().is_some_and(|declaration| {
                declaration.qualified_name.last().map(|segment| &**segment) == Some(last)
            })
        })
        .unwrap_or_else(|| panic!("a node named {last}"))
        .node_id
        .clone()
}

pub(crate) fn root() -> AssessedRootDraft {
    AssessedRootDraft {
        observation: Some(ObservationIdentity {
            authority: "test".to_owned(),
            identity: "protocol-claim".to_owned(),
        }),
        object: Some(filament_exact::ObjectReference::new(
            universe_id("u"),
            effective_id("e"),
            filament_exact::ObjectId::new("flow-1").unwrap(),
        )),
    }
}

fn request(package: &CheckedPackageV2, role: &str) -> ProjectionRequest {
    ProjectionRequest {
        protocol: clause(package),
        definition_key: Some("ix://test/Flow".to_owned()),
        role: named(package, role),
        profile: Some("bounded-static".to_owned()),
        bounds: Some(ProjectionBoundsDraft {
            max_depth: Some(64),
        }),
        assessed_root: Some(root()),
        budget: RunBudget::default(),
    }
}

fn project(
    package: &CheckedPackageV2,
    request: ProjectionRequest,
) -> Result<ProjectionOutcome, ProjectionRefusal> {
    project_with_cancel(package, request, &Cancel::new())
}

fn run(package: &CheckedPackageV2, role: &str) -> ProjectionOutcome {
    project(package, request(package, role)).expect("the request is admitted")
}

fn witness(outcome: ProjectionOutcome) -> ProjectionWitness {
    match outcome.outcome {
        AnalysisOutcome::Proved(witness) => witness,
        other => panic!("expected a sound projection: {other:?}"),
    }
}

fn counterexample(outcome: ProjectionOutcome) -> ProjectionCounterexample {
    match outcome.outcome {
        AnalysisOutcome::Refuted(counterexample) => counterexample,
        other => panic!("expected a counterexample: {other:?}"),
    }
}

pub(crate) fn cancel_after_polls(
    threshold: usize,
) -> (
    filament_exact::Cancel,
    std::sync::Arc<std::sync::atomic::AtomicUsize>,
) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};

    let handle = Arc::new(OnceLock::<filament_exact::Cancel>::new());
    let handle_for_observer = Arc::clone(&handle);
    let polls = Arc::new(AtomicUsize::new(0));
    let observed_polls = Arc::clone(&polls);
    let cancel = filament_exact::Cancel::observing(move || {
        let poll = observed_polls.fetch_add(1, Ordering::Relaxed);
        if poll + 1 >= threshold {
            handle_for_observer
                .get()
                .expect("the cancellation handle is initialized")
                .cancel(filament_exact::CancelCause::Requested);
        }
    });
    handle
        .set(cancel.clone())
        .expect("the cancellation handle initializes once");
    (cancel, polls)
}

/// `Buyer` places an order; `Seller` reads it and owns `ship | cancel`.
fn worked(ship: &str, cancel: &str, before: &str) -> Box<CheckedPackageV2> {
    flow(&format!(
        "sequence Main {{\n{before}\
         send Placed via Order as (placed: Ack) {{ true }};\n\
         receive Got via Order of Placed as (got: Ack) {{ true }};\n\
         choice Decide by Seller visible (got.ok) {{\n\
           case no when {{ not got.ok }} sequence Cancel {{ {cancel} }}\n\
           case yes when {{ got.ok }} sequence Ship {{ {ship} }}\n\
         }} }}"
    ))
}

const PICK: &str = "send PickIt via Pick as (p: PickMsg) { true };\n\
    receive PickedUp via Pick of PickIt as (q: PickMsg) { true };";
const PICK2: &str = "send PickIt2 via Pick as (p2: PickMsg) { true };\n\
    receive PickedUp2 via Pick of PickIt2 as (q2: PickMsg) { true };";
const PICK3: &str = "send PickIt3 via Pick as (p3: PickMsg) { true };\n\
    receive PickedUp3 via Pick of PickIt3 as (q3: PickMsg) { true };";
const CANCELLED: &str = "send Cn via Cancelled as (c: CancelMsg) { true };\n\
    receive Cn2 via Cancelled of Cn as (d: CancelMsg) { true };";

/// FR-570-AC-6 (TC-1410 step 3, first variant): `receive pick` against end.
#[trace("TC-1410", "FR-570-AC-6", "FR-570-AC-5", "FR-174-AC-2")]
#[test]
fn the_worked_example_without_a_distinguishing_message_has_a_counterexample() {
    let package = worked(PICK, "", "");
    let found = counterexample(run(&package, "Warehouse"));
    assert_eq!(
        found.owner(),
        Some(&DecisionOwner::Role(named(&package, "Seller")))
    );
    assert_eq!(found.choice(), Some(&named(&package, "Decide")));
    assert_eq!(found.role, named(&package, "Warehouse"));
    let (_, path_a, action_a) = found.choice_side(0).expect("choice decision");
    let (_, path_b, action_b) = found.choice_side(1).expect("choice decision");
    let action = action_a.expect("A is the receive");
    assert_eq!(action.at.node, named(&package, "PickedUp"));
    assert_eq!(action_b, None, "B is the end of the branch");
    assert_eq!(
        path_a.iter().map(|at| at.node.clone()).collect::<Vec<_>>(),
        [named(&package, "PickIt"), named(&package, "PickedUp")]
    );
    assert!(path_b.is_empty());
    assert_eq!(found.length(), 2);
    assert_eq!(found.choice_side(0).unwrap().0, &named(&package, "Ship"));
    assert_eq!(found.choice_side(1).unwrap().0, &named(&package, "Cancel"));
}

/// FR-570-AC-6 (step 3, second variant): distinct first-receive message
/// types from one peer let `Warehouse` learn the branch.
#[trace("TC-1410", "FR-570-AC-6", "FR-570-AC-4", "FR-174-AC-5")]
#[test]
fn distinct_first_receive_types_from_one_peer_distinguish_the_branches() {
    let package = worked(PICK, CANCELLED, "");
    let found = witness(run(&package, "Warehouse"));
    let [evidence] = &found.merge_evidence[..] else {
        panic!("one choice");
    };
    assert_eq!(
        evidence.basis,
        ChoiceBasis::ReceiveDistinguished {
            peer: named(&package, "Seller")
        }
    );
    assert!(found
        .local_graph
        .events
        .iter()
        .any(|event| event.kind == LocalEventKind::ExternalChoice));
}

/// FR-570-AC-6 (step 3, third variant): an earlier message the role sent,
/// whose payload the choice's decision fact reads, carries the outcome.
#[trace("TC-1410", "FR-570-AC-6", "FR-570-AC-4", "FSpec-FR-053-AC-1")]
#[test]
fn an_earlier_message_whose_payload_the_decision_reads_carries_the_outcome() {
    let package = flow(&format!(
        "sequence Main {{\n\
         send Rep via Report as (rep: Ack) {{ true }};\n\
         receive Got via Report of Rep as (got: Ack) {{ true }};\n\
         choice Decide by Seller visible (got.ok) {{\n\
           case no when {{ not got.ok }} sequence Cancel {{ }}\n\
           case yes when {{ got.ok }} sequence Ship {{ {PICK} }}\n\
         }} }}"
    ));
    let found = witness(run(&package, "Warehouse"));
    assert!(matches!(
        found.merge_evidence[0].basis,
        ChoiceBasis::Informed { .. }
    ));
    // The owner holds an internal choice.
    let owner = witness(run(&package, "Seller"));
    assert!(owner
        .local_graph
        .events
        .iter()
        .any(|event| event.kind == LocalEventKind::InternalChoice));
}

/// FR-570-AC-6 (step 3, fourth variant): a `decision` message of one type in
/// both branches that no decision fact reads does not distinguish them.
#[trace("TC-1410", "FR-570-AC-6", "FR-570-AC-5")]
#[test]
fn a_decision_message_no_fact_reads_does_not_distinguish_the_branches() {
    let before = "send Dec via Decision as (dec: Note) { true };\n\
        receive Dec2 via Decision of Dec as (dec2: Note) { true };\n";
    let package = worked(PICK, "", before);
    let found = counterexample(run(&package, "Warehouse"));
    assert_eq!(found.choice_side(1).unwrap().2, None);
}

/// FR-570-AC-4: pairwise equal (direction, peer, message type) first events
/// merge, recursing on the continuations.
#[trace("TC-1410", "FR-570-AC-4", "FR-174-AC-5")]
#[test]
fn equal_first_actions_merge_and_recurse_on_their_continuations() {
    let package = worked(PICK, PICK2, "");
    let found = witness(run(&package, "Warehouse"));
    let [evidence] = &found.merge_evidence[..] else {
        panic!("one choice");
    };
    assert_eq!(evidence.basis, ChoiceBasis::MustMerge);
    assert_eq!(evidence.merged.len(), 1, "the receives pair off");
    assert_eq!(
        found.local_graph.alternatives.len(),
        1,
        "the paired receives are alternatives, not concurrent events"
    );
    // A continuation that differs after an equal first action does not merge.
    let longer = format!("{PICK}\nsend Tail via Back as (t: Ack) {{ true }};");
    let other = PICK2;
    let package = worked(&longer, other, "");
    let found = counterexample(run(&package, "Warehouse"));
    assert_eq!(
        found.choice_side(0).unwrap().2.map(|a| a.at.node.clone()),
        Some(named(&package, "Tail"))
    );
    assert_eq!(found.choice_side(1).unwrap().2, None);
}

/// FR-570-AC-4: a send against a receive, and sends with differing message
/// types or peers, do not merge.
#[trace("TC-1410", "FR-570-AC-4", "FR-570-AC-5", "FR-174-AC-5")]
#[test]
fn a_send_against_a_receive_and_differing_sends_do_not_merge() {
    let send = |name: &str, channel: &str, record: &str| {
        format!("send {name} via {channel} as (x{name}: {record}) {{ true }};")
    };
    let cases = [
        // A send against a receive.
        (send("S1", "Back", "Ack"), PICK.to_owned()),
        // Two sends, differing message types.
        (send("S1", "Back", "Ack"), send("S2", "Back2", "PickMsg")),
        // Two sends, differing peers.
        (send("S1", "Back", "Ack"), send("S2", "Fwd", "Ack")),
    ];
    for (ship, cancel) in cases {
        let package = worked(&ship, &cancel, "");
        let outcome = run(&package, "Warehouse");
        assert!(
            matches!(outcome.outcome, AnalysisOutcome::Refuted(_)),
            "{ship} against {cancel}: {:?}",
            outcome.outcome
        );
    }
}

/// FR-570-AC-5: for two failing choices the counterexample is the smallest
/// by length, then by choice node id.
#[trace("TC-1410", "FR-570-AC-5", "FR-174-AC-2")]
#[test]
fn the_counterexample_is_the_shortest_then_the_first_choice() {
    let choice = |name: &str, branch: &str| {
        format!(
            "choice {name} by Seller visible () {{\n\
             case a when {{ true }} sequence {name}A {{ {branch} }}\n\
             case b when {{ false }} sequence {name}B {{ }}\n}}"
        )
    };
    let receive = |tag: &str| {
        format!(
            "send P{tag} via Pick as (p{tag}: PickMsg) {{ true }};\n\
             receive R{tag} via Pick of P{tag} as (r{tag}: PickMsg) {{ true }};"
        )
    };
    let send = |tag: &str| format!("send W{tag} via Back as (w{tag}: Ack) {{ true }};");
    // Equal lengths: the choice that sorts first wins.
    let package = flow(&format!(
        "sequence Main {{\n{}\n{}\n}}",
        choice("First", &receive("1")),
        choice("Second", &receive("2"))
    ));
    assert_eq!(
        counterexample(run(&package, "Warehouse")).choice(),
        Some(&named(&package, "First"))
    );
    // A shorter path in the later choice wins over the earlier choice.
    let package = flow(&format!(
        "sequence Main {{\n{}\n{}\n}}",
        choice("First", &receive("1")),
        choice("Second", &send("2"))
    ));
    let found = counterexample(run(&package, "Warehouse"));
    assert_eq!(found.choice(), Some(&named(&package, "Second")));
    assert_eq!(found.length(), 1);
}

fn closure(witness: &ProjectionWitness) -> Vec<(u32, u32)> {
    let mut reach: Vec<(u32, u32)> = witness
        .local_graph
        .edges
        .iter()
        .map(|(from, to)| (from.0, to.0))
        .collect();
    loop {
        let mut grown = reach.clone();
        for (a, b) in &reach {
            for (c, d) in &reach {
                if b == c {
                    grown.push((*a, *d));
                }
            }
        }
        grown.sort_unstable();
        grown.dedup();
        if grown.len() == reach.len() {
            return reach;
        }
        reach = grown;
    }
}

fn parallel_flow(key: &str) -> Box<CheckedPackageV2> {
    let members = format!(
        "role Buyer on M::Cell;\nrole Seller on M::Cell;\nrole Warehouse on M::Cell;\n\
         channel Ch from Buyer to Seller carries Boolean ordering {key} \
         delivery exactly-once-premise capacity 4 overflow reject;\n\
         channel Side from Seller to Warehouse carries Boolean ordering unordered \
         delivery exactly-once-premise capacity 4 overflow reject;"
    );
    admitted_source(&source(
        &members,
        "sequence Main {\n\
         send S1 via Ch as (a: Boolean) { true };\n\
         send S2 via Ch as (b: Boolean) { true };\n\
         parallel Both {\n\
           branch left receive R1 via Ch of S1 as (c: Boolean) { true };\n\
           branch right receive R2 via Ch of S2 as (d: Boolean) { true };\n\
         } join all [left, right];\n\
         send Out via Side as (e: Boolean) { true };\n\
         receive In via Side of Out as (f: Boolean) { true };\n}",
    ))
}

/// FR-570-AC-1, AC-2, AC-3: the local graph's events and order equal the
/// global structure restricted through the correspondence table; one send and
/// one receive per communication; a `parallel` stays a partial order; two
/// receives of one FIFO key keep their order.
#[trace(
    "TC-1410",
    "FR-570-AC-1",
    "FR-570-AC-2",
    "FR-570-AC-3",
    "FR-174-AC-1",
    "FR-174-AC-4"
)]
#[test]
fn local_graphs_equal_the_global_structure_restricted_to_the_role() {
    for (key, ordered) in [
        ("fifo by (m: Boolean) { true }", true),
        ("fifo by (m: Boolean) { m }", false),
        ("unordered", false),
    ] {
        let package = parallel_flow(key);
        let structure =
            GlobalStructure::from_package(&package, &clause(&package), RunBudget::default())
                .unwrap();
        for role in ["Buyer", "Seller", "Warehouse"] {
            let found = witness(run(&package, role));
            let table = &found.correspondence.0;
            let local = closure(&found);
            for (first, a) in table {
                for (second, b) in table {
                    assert_eq!(
                        structure.precedes(first, second),
                        local.contains(&(a.0, b.0)),
                        "{role}: {first:?} -> {second:?} under {key}"
                    );
                }
            }
            assert_eq!(table.len(), found.local_graph.events.len(), "total and 1:1");
            let count = |wanted: fn(&LocalEventKind) -> bool| {
                found
                    .local_graph
                    .events
                    .iter()
                    .filter(|e| wanted(&e.kind))
                    .count()
            };
            let is_send = |kind: &LocalEventKind| matches!(kind, LocalEventKind::Send { .. });
            let is_receive = |kind: &LocalEventKind| matches!(kind, LocalEventKind::Receive { .. });
            match role {
                "Buyer" => assert_eq!((count(is_send), count(is_receive)), (2, 0)),
                "Seller" => assert_eq!((count(is_send), count(is_receive)), (1, 2)),
                _ => assert_eq!((count(is_send), count(is_receive)), (0, 1)),
            }
        }
        let seller = witness(run(&package, "Seller"));
        let region_events = seller
            .local_graph
            .events
            .iter()
            .filter(|e| matches!(e.kind, LocalEventKind::ParallelRegion))
            .count();
        assert_eq!(
            region_events, 1,
            "the parallel is a region, not interleavings"
        );
        let [r1, r2] = [named(&package, "R1"), named(&package, "R2")].map(|node| {
            seller.correspondence.0[&fsl_package::protocol_view::PortRef {
                node,
                port: filament_checked::model::protocol::Port::Enter,
            }]
        });
        let local = closure(&seller);
        assert_eq!(
            local.contains(&(r1.0, r2.0)),
            ordered,
            "FIFO keeps receive order exactly when the key is equal"
        );
        assert!(!local.contains(&(r2.0, r1.0)));
    }
}

/// FR-570-AC-7: a horizon smaller than the protocol needs is `inconclusive`
/// with no graph; a larger one decides.
#[trace("TC-1410", "FR-570-AC-7", "FR-174-AC-3")]
#[test]
fn a_horizon_short_of_the_protocol_is_inconclusive() {
    let package = parallel_flow("unordered");
    let mut short = request(&package, "Seller");
    short.bounds = Some(ProjectionBoundsDraft { max_depth: Some(2) });
    let outcome = project(&package, short).unwrap();
    assert!(matches!(
        outcome.outcome,
        AnalysisOutcome::Inconclusive(InconclusiveCause::Horizon)
    ));
}

/// PA-14: a run limit stops the run `failed`, stating the limit and value.
#[trace("TC-1410", "FR-570-AC-7")]
#[test]
fn a_run_limit_fails_the_run_naming_the_limit() {
    let package = parallel_flow("unordered");
    let mut limited = request(&package, "Seller");
    limited.budget = RunBudget {
        exploration: fsl_eval::simulation::ExplorationLimits {
            max_states: 3,
            max_transitions: 10_000,
        },
    };
    match project(&package, limited).unwrap().outcome {
        AnalysisOutcome::Failed(limit) => {
            assert_eq!((limit.limit, limit.value), (ModelCheckLimit::MaxStates, 3));
        }
        other => panic!("expected a run-limit failure: {other:?}"),
    }
    let mut limited = request(&package, "Seller");
    limited.budget = RunBudget {
        exploration: fsl_eval::simulation::ExplorationLimits {
            max_states: 100,
            max_transitions: 1,
        },
    };
    assert!(matches!(
        project(&package, limited).unwrap().outcome,
        AnalysisOutcome::Failed(limit) if limit.limit == ModelCheckLimit::MaxTransitions
    ));
}

/// FR-575-AC-1, AC-3: each profile-external construct answers `unsupported`
/// with its slug and node, and no graph; an unknown profile word is refused.
#[trace("TC-1415", "FR-575-AC-1", "FR-575-AC-3", "FR-174-AC-3")]
#[test]
fn constructs_outside_the_profile_answer_unsupported_with_no_graph() {
    let cases: [(&str, &str, &str, UnsupportedSlug, &str); 8] = [
        (
            MEMBERS,
            "sequence Main { }",
            "Flow",
            UnsupportedSlug::ActivationOnEach,
            "",
        ),
        (
            MEMBERS,
            "sequence Main { parallel Par { branch a sequence Ay { } branch b sequence Bee { } } \
             join any [a] outstanding cancel; }",
            "Par",
            UnsupportedSlug::UnsupportedJoin,
            "any",
        ),
        (
            MEMBERS,
            "sequence Main { repeat Loop by Buyer visible () max 1 while { true } \
             sequence Body { send RS via Order as (rs: Ack) { true }; } exhausted sequence Spent { } }",
            "Loop",
            UnsupportedSlug::Repeat,
            "",
        ),
        (
            MEMBERS,
            "sequence Main { check Gate using v { true }; }",
            "Gate",
            UnsupportedSlug::UnsupportedControl,
            "",
        ),
        (
            "role Buyer on M::Cell;\nrole Seller on M::Cell;\nrole Warehouse on M::Cell;\n\
             channel Order from Buyer to Seller carries Ack ordering unordered \
             delivery at-least-once capacity symbolic(Bound) overflow block;",
            "sequence Main { }",
            "Order",
            UnsupportedSlug::SymbolicQueueCapacity,
            "Bound",
        ),
        (
            MEMBERS,
            "sequence Main { parallel Par { branch a sequence Ay { } branch b sequence Bee { } } \
             join quorum(1) [a] outstanding continue; }",
            "Par",
            UnsupportedSlug::UnsupportedJoin,
            "quorum",
        ),
        (
            "role Buyer on M::Cell;\nrole Warehouse on M::Cell;\nrole Pool each M::Cell from cells max 2 lifetime workflow;",
            "sequence Main { }",
            "Pool",
            UnsupportedSlug::DynamicRolePopulation,
            "",
        ),
        (
            MEMBERS,
            "sequence Main { parallel Par { branch a sequence Ay { } branch b sequence Bee { } } \
             join predicate(both) [a, b] outstanding cancel; }",
            "Par",
            UnsupportedSlug::UnsupportedJoin,
            "predicate",
        ),
    ];
    for (members, run_text, node, slug, detail) in cases {
        let mut text = source(members, run_text);
        if slug == UnsupportedSlug::ActivationOnEach {
            text = text.replace("on origin", "on each (t: M::Cell)");
        }
        if detail == "predicate" {
            text = format!(
                "function both using v(a: Boolean, b: Boolean): Boolean pure {{ a and b }}\n{text}"
            );
        }
        let package = admitted_source(&text);
        let cause = unsupported_construct(&package, &clause(&package))
            .unwrap()
            .unwrap_or_else(|| panic!("{node}: a construct outside the profile"));
        assert_eq!(cause.slug, slug, "{node}");
        assert_eq!(cause.slug.code(), "unsupported_projection");
        if slug == UnsupportedSlug::ActivationOnEach {
            assert_eq!(cause.node, clause(&package));
        } else if slug != UnsupportedSlug::SymbolicQueueCapacity {
            assert_eq!(cause.node, named(&package, node));
        }
        if !detail.is_empty() {
            assert_eq!(cause.detail.as_deref(), Some(detail));
        }
        let outcome = run(&package, "Warehouse");
        assert!(
            matches!(&outcome.outcome, AnalysisOutcome::Unsupported(found) if found.slug == slug),
            "{node}: {:?}",
            outcome.outcome
        );
    }
    let package = worked(PICK, "", "");
    let mut open = request(&package, "Warehouse");
    open.profile = Some("open".to_owned());
    assert!(matches!(
        project(&package, open),
        Err(ProjectionRefusal::InvalidProfile(word)) if word == "open"
    ));
}

/// FR-574-AC-1..5: the record of a decisive counterexample, and the root it
/// copies; a missing root or component is refused naming it.
#[trace(
    "TC-1414",
    "FR-574-AC-1",
    "FR-574-AC-2",
    "FR-574-AC-3",
    "FR-574-AC-4",
    "FR-574-AC-5",
    "FR-574-AC-7"
)]
#[test]
fn a_decisive_counterexample_carries_one_record_and_a_missing_root_is_refused() {
    let package = worked(PICK, "", "");
    let found = counterexample(run(&package, "Warehouse"));
    let record = &found.separating_witness;
    assert!(record.quantifier.is_none() && record.index.is_none());
    assert_eq!(
        record.deciding_element,
        DecidingElement::Protocol(
            fsl_replay::shared_wire::node_id_text::node_text(&named(&package, "PickedUp")).unwrap()
        )
    );
    assert_eq!(
        record.trace_position.as_ref().map(|p| p.as_str()),
        Some("1")
    );
    assert!(record.value_path.steps.is_empty());
    assert_eq!(record.value_path.observation.identity, "protocol-claim");
    // A sound projection carries no record.
    let sound = run(&worked(PICK, CANCELLED, ""), "Warehouse");
    assert!(matches!(sound.outcome, AnalysisOutcome::Proved(_)));
    // The root is a request input, not a key member.
    let mut other = request(&package, "Warehouse");
    other.assessed_root.as_mut().unwrap().observation = Some(ObservationIdentity {
        authority: "test".to_owned(),
        identity: "another".to_owned(),
    });
    let second = project(&package, other).unwrap();
    assert_eq!(second.key, run(&package, "Warehouse").key);
    // Absent root and absent components.
    for (edit, member) in [
        (0, "assessed_root"),
        (1, "assessed_root.observation"),
        (2, "assessed_root.object"),
    ] {
        let mut broken = request(&package, "Warehouse");
        match edit {
            0 => broken.assessed_root = None,
            1 => broken.assessed_root.as_mut().unwrap().observation = None,
            _ => broken.assessed_root.as_mut().unwrap().object = None,
        }
        match project(&package, broken) {
            Err(ProjectionRefusal::Missing(missing)) => assert_eq!(missing.member, member),
            other => panic!("expected a refusal naming {member}: {other:?}"),
        }
    }
}

/// FR-574-AC-4: the position is the index of the divergent action in path A.
#[trace("TC-1414", "FR-574-AC-4")]
#[test]
fn the_trace_position_is_the_divergent_actions_index_in_path_a() {
    let long = format!(
        "send Other via Order as (o1: Ack) {{ true }};\n\
         receive Other2 via Order of Other as (o2: Ack) {{ true }};\n\
         send Early via Decision as (e1: Note) {{ true }};\n\
         receive Early2 via Decision of Early as (e2: Note) {{ true }};\n{PICK}"
    );
    let package = worked(&long, "", "");
    let found = counterexample(run(&package, "Warehouse"));
    assert_eq!(
        found.choice_side(0).unwrap().1.len(),
        4,
        "two events of other roles precede the divergence"
    );
    assert_eq!(
        found
            .separating_witness
            .trace_position
            .as_ref()
            .map(|p| p.as_str()),
        Some("3")
    );
    // The first divergent action is the Decision receive, third event on.
    assert_eq!(
        found.choice_side(0).unwrap().2.unwrap().at.node,
        named(&package, "Early2")
    );
    assert_eq!(
        found.choice_side(0).unwrap().1.last().unwrap().node,
        named(&package, "Early2")
    );
}

/// PA-20, FR-573-AC-3: the replay arm re-walks the paths and ends in the
/// stated divergence; a walk that does not settles as a disagreement.
#[trace("TC-1413", "FR-573-AC-3")]
#[test]
fn the_replay_arm_reproduces_a_counterexample_and_refuses_an_edited_one() {
    let package = worked(PICK, "", "");
    let found = counterexample(run(&package, "Warehouse"));
    let structure =
        GlobalStructure::from_package(&package, &clause(&package), RunBudget::default()).unwrap();
    assert_eq!(
        replay_projection_counterexample(&structure, &found, 64),
        Ok(())
    );
    let source = ReplaySource::ProtocolAnalysis(std::sync::Arc::new(ProtocolAnalysisEvidence {
        counterexample: found,
    }));
    let replayed =
        replay_protocol_analysis(&package, &clause(&package), &source, RunBudget::default())
            .unwrap();
    assert_eq!(
        replayed.category(),
        filament_semantic_value::catalog::Category::Success
    );
    // A step that is not an admitted successor.
    let mut skipped = counterexample(run(&package, "Warehouse"));
    if let ProjectionDecision::Choice { paths, .. } = &mut skipped.decision {
        paths[0].remove(0);
    }
    assert!(matches!(
        replay_projection_counterexample(&structure, &skipped, 64),
        Err(WalkDisagreement::StepNotSuccessor(_))
    ));
    // A walk that does not end in the stated divergence: the end is swapped
    // for a path that stops early.
    let mut early = counterexample(run(&package, "Warehouse"));
    if let ProjectionDecision::Choice { paths, .. } = &mut early.decision {
        paths[0].pop();
    }
    assert_eq!(
        replay_projection_counterexample(&structure, &early, 64),
        Err(WalkDisagreement::ActionMismatch)
    );
    let source = ReplaySource::ProtocolAnalysis(std::sync::Arc::new(ProtocolAnalysisEvidence {
        counterexample: early,
    }));
    let replayed =
        replay_protocol_analysis(&package, &clause(&package), &source, RunBudget::default())
            .unwrap();
    assert_eq!(
        replayed.category(),
        filament_semantic_value::catalog::Category::Inconclusive
    );
    // A role that is told the outcome has nothing to merge.
    let mut informed = counterexample(run(&package, "Warehouse"));
    informed.role = named(&package, "Seller");
    assert_eq!(
        replay_projection_counterexample(&structure, &informed, 64),
        Err(WalkDisagreement::NotMustMerge)
    );
}

/// PA-15: one key yields one result; the key carries the structural members.
#[trace("TC-1412")]
#[test]
fn two_runs_on_one_key_give_one_result() {
    let package = worked(PICK, CANCELLED, "");
    let mut owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: 1_000_000,
            output_bytes: 16_777_216,
        },
    );
    assert_projection_result_fields(
        &run(&package, "Warehouse"),
        &run(&package, "Warehouse"),
        &mut owner,
    );
}

/// FR-570 (nested choice): a choice nested in a branch contributes its
/// alternatives to the branch's actions, so a role that receives in one
/// branch and nothing in the other is not projectable.
#[trace("TC-1410", "FR-570-AC-8", "FR-570-AC-5")]
#[test]
fn a_choice_nested_in_a_branch_counts_toward_the_outer_merge() {
    let inner = format!(
        "choice Inner by Seller visible (got.ok) {{\n\
           case a when {{ got.ok }} sequence InnerA {{ {PICK} }}\n\
           case b when {{ not got.ok }} sequence InnerB {{ {PICK2} }}\n}}"
    );
    let package = worked(&inner, "", "");
    let found = counterexample(run(&package, "Warehouse"));
    assert_eq!(found.choice(), Some(&named(&package, "Decide")));
    assert_eq!(found.choice_side(1).unwrap().2, None);
}

fn two_senders(second: &str, guard_reads: &str) -> Box<CheckedPackageV2> {
    flow(&format!(
        "sequence Main {{\n\
         send Rep via Report as (rep: Ack) {{ true }};\n\
         receive Got via Report of Rep as (got: Ack) {{ true }};\n\
         send Placed via {second} as (placed: Ack) {{ true }};\n\
         receive Got2 via {second} of Placed as (got2: Ack) {{ true }};\n\
         choice Decide by Seller visible (got.ok, got2.ok) {{\n\
           case no when {{ not {guard_reads} }} sequence Cancel {{ }}\n\
           case yes when {{ {guard_reads} }} sequence Ship {{ {PICK} }}\n\
         }} }}"
    ))
}

/// FR-570 (told the outcome): a role is told only when every message the
/// decision reads is one it took part in.
#[trace("TC-1410", "FR-570-AC-4", "FR-570-AC-6", "FSpec-FR-053-AC-1")]
#[test]
fn a_decision_reading_a_message_the_role_took_no_part_in_does_not_inform_it() {
    // `got` came from Warehouse, `got2` from Buyer, and the guards test `got2`.
    let package = two_senders("Order", "got2.ok");
    let found = counterexample(run(&package, "Warehouse"));
    assert_eq!(found.choice(), Some(&named(&package, "Decide")));
    // Both messages are Warehouse's: the whole decision is known to it.
    let package = two_senders("Back", "got2.ok");
    let told = witness(run(&package, "Warehouse"));
    assert!(matches!(
        told.merge_evidence[0].basis,
        ChoiceBasis::Informed { .. }
    ));
    // The owner is told in both protocols.
    assert!(matches!(
        run(&package, "Seller").outcome,
        AnalysisOutcome::Proved(_)
    ));
}

/// FR-570 (horizon): a divergence in the first layer is a counterexample
/// even when the branch holds events beyond the horizon.
#[trace("TC-1410", "FR-570-AC-5", "FR-570-AC-7")]
#[test]
fn a_divergence_before_the_horizon_is_found_though_later_events_are_cut() {
    let tail = format!("{PICK}\nsend T1 via Back as (t1: Ack) {{ true }};");
    let package = worked(&tail, "", "");
    let mut shallow = request(&package, "Warehouse");
    shallow.bounds = Some(ProjectionBoundsDraft { max_depth: Some(5) });
    let found = match project(&package, shallow).unwrap().outcome {
        AnalysisOutcome::Refuted(found) => found,
        other => panic!("expected the shallow counterexample: {other:?}"),
    };
    assert_eq!(
        found.choice_side(0).unwrap().2.unwrap().at.node,
        named(&package, "PickedUp")
    );
}

/// FR-575-AC-1: constructs that need the counter model, taken from the
/// existing protocol fixtures (`protocol_compensation`, `protocol_system`).
#[trace("TC-1415", "FR-575-AC-1")]
#[test]
fn compensation_answers_unsupported() {
    let compensating = admitted_source(&crate::protocol_compensation::pay("false"));
    let cause = unsupported_construct(&compensating, &clause(&compensating))
        .unwrap()
        .expect("a compensation is outside the profile");
    assert_eq!(cause.slug, UnsupportedSlug::Compensation);
    assert_eq!(cause.node, named(&compensating, "Refund"));
    let outcome = run(&compensating, "w");
    assert!(matches!(
        outcome.outcome,
        AnalysisOutcome::Unsupported(ref found) if found.slug == UnsupportedSlug::Compensation
    ));
}

/// FR-575-AC-1: an admitted timed await is outside the bounded profile.
#[trace("TC-1415", "FR-575-AC-1")]
#[test]
fn a_timed_await_answers_unsupported_when_its_package_is_admitted() {
    use crate::fill::{contracts, protocol};
    let touch = crate::protocol_system::touch;
    let waiting = admitted_source(
        &(contracts("self.v = 0")
            + &protocol(
                "P",
                "",
                &format!(
                    "sequence Main {{ {} await Wait after Start using t0 clock \"c\" within [0,1] \
                     match event Seen by w as (seen: Boolean) {{ true }}; then {} timeout {} }}",
                    touch("Start"),
                    touch("Fine"),
                    touch("Late"),
                ),
                "d",
            )),
    );
    let cause = unsupported_construct(&waiting, &clause(&waiting))
        .unwrap()
        .expect("a timed await is outside the profile");
    assert_eq!(cause.slug, UnsupportedSlug::TimedAwait);
    assert_eq!(cause.node, named(&waiting, "Wait"));
}

/// FR-892-AC-3 (TC-2525): a protocol await control node is a valid temporal
/// binding declaration and admits through the strict package reader.
#[trace("FR-892-AC-1", "TC-2525")]
#[test]
fn a_timed_await_package_is_admitted_at_its_binding_row() {
    use crate::fill::{contracts, protocol};
    let waiting = package(
        &(contracts("self.v = 0")
            + &protocol(
                "P",
                "",
                &format!(
                    "sequence Main {{ event Start by w as (start: Boolean) {{ true }}; await Wait after Start using t0 clock \"c\" within [0,1] match event Seen by w as (seen: Boolean) {{ true }}; then {} timeout {} }}",
                    "sequence Fine { }",
                    "sequence Late { }",
                ),
                "d",
            )),
    );
    let admitted = match checked_dispatch(&waiting, PACKAGE, &document()) {
        CheckedPackageDispatchResult::AdmittedV2(admitted) => admitted,
        other => panic!("await temporal binding must admit: {other:?}"),
    };
    assert_eq!(admitted.temporal_bindings().map(|rows| rows.len()), Some(1));
}

/// FR-890-AC-2: a repeat projects onto a role in its body with its authored
/// bound when the role's continue and exit first receives differ by message
/// type: the body receives `Ack` and the exit receives `PickMsg`, both from
/// `Warehouse`.
#[trace("FR-890-AC-2", "TC-2521")]
#[test]
fn repeat_projects() {
    let package = flow(
        "sequence Main { repeat Loop by Buyer visible () max 2 while { true } \
         sequence Body { send O via Back as (o: Ack) { true }; \
         receive R via Back of O as (r: Ack) { true }; } \
         exhausted sequence Spent { } \
         send X via Back2 as (x: PickMsg) { true }; \
         receive Y via Back2 of X as (y: PickMsg) { true }; }",
    );
    let mut asked = request(&package, "Seller");
    asked.profile = Some("bounded".to_owned());
    let graph = witness(project(&package, asked).unwrap()).local_graph;
    let loop_id = graph
        .events
        .iter()
        .find(|event| {
            matches!(
                event.kind,
                LocalEventKind::ControlAction {
                    operation: fsl_package::protocol_view::ControlOperation::Repeat,
                    maximum: Some(2),
                    ..
                }
            )
        })
        .expect("the loop action carries its maximum")
        .id;
    let send_id = graph
        .events
        .iter()
        .find(|event| matches!(event.kind, LocalEventKind::Receive { .. }))
        .expect("the body receive projects")
        .id;
    assert!(graph.edges.contains(&(loop_id, send_id)));
}

/// FR-890-AC-2: a role with no action in a repeat carries no local loop.
#[trace("FR-890-AC-2", "TC-2521")]
#[test]
fn a_role_without_repeat_actions_has_no_local_loop() {
    let package = flow(
        "sequence Main { repeat Loop by Buyer visible () max 2 while { true } \
         sequence Body { event Tick by Warehouse as (tick: Boolean) { true }; } \
         exhausted sequence Spent { } }",
    );
    let mut asked = request(&package, "Buyer");
    asked.profile = Some("bounded".to_owned());
    let graph = witness(project(&package, asked).unwrap()).local_graph;
    assert!(!graph.events.iter().any(|event| matches!(
        event.kind,
        LocalEventKind::ControlAction {
            operation: fsl_package::protocol_view::ControlOperation::Repeat,
            ..
        }
    )));
}

/// FR-890-AC-3: a timed await projects with its closed window and clock.
#[trace("FR-890-AC-3", "FR-892-AC-3", "TC-2521", "TC-2525")]
#[test]
fn a_timed_await_projects_through_the_clock() {
    use crate::fill::{contracts, protocol};

    let package = admitted_source(
        &(contracts("self.v = 0")
            + &protocol(
                "P",
                "",
                &format!(
                    "sequence Main {{ event Start by w as (start: Boolean) {{ true }}; await Wait after Start using t0 clock \"c\" within [0,1] match event Seen by w as (seen: Boolean) {{ true }}; then {} timeout {} }}",
                    "sequence Fine { }",
                    "sequence Late { }",
                ),
                "d",
            )),
    );
    let mut asked = request(&package, "w");
    asked.profile = Some("bounded".to_owned());
    let graph = witness(project(&package, asked).unwrap()).local_graph;
    assert!(graph.events.iter().any(|event| matches!(
        event.kind,
        LocalEventKind::ControlAction {
            operation: fsl_package::protocol_view::ControlOperation::Await,
            window: Some((0, 1, ref clock)),
            ..
        } if clock == "c"
    )));
}

/// FR-890-AC-6: a compensation template projects to its owning role.
#[trace("FR-890-AC-6", "TC-2522")]
#[test]
fn compensation_projects() {
    let package = admitted_source(&crate::protocol_compensation::pay("false"));
    let mut asked = request(&package, "w");
    asked.profile = Some("bounded".to_owned());
    let graph = witness(project(&package, asked).unwrap()).local_graph;
    assert!(graph.events.iter().any(|event| matches!(
        event.kind,
        LocalEventKind::ControlAction {
            operation: fsl_package::protocol_view::ControlOperation::Compensate,
            ..
        }
    )));
}

/// FR-890-AC-1: the remaining step controls are admitted under `bounded`.
#[trace("FR-890-AC-1", "TC-2520")]
#[test]
fn each_remaining_control_projects() {
    let source = crate::protocol_compensation::pay("false").replace(
        crate::protocol_compensation::FAIL,
        &format!(
            "{} commit Cm by w as (cm: Boolean) {{ true }}; \
             fence F ordering seq_cst; check Gate using v {{ true }};",
            crate::protocol_compensation::FAIL
        ),
    );
    let package = admitted_source(&source);
    let mut asked = request(&package, "w");
    asked.profile = Some("bounded".to_owned());
    let projected = witness(project(&package, asked).unwrap());
    let graph = projected.local_graph;
    for operation in [
        fsl_package::protocol_view::ControlOperation::Attempt,
        fsl_package::protocol_view::ControlOperation::Effect,
        fsl_package::protocol_view::ControlOperation::Event,
        fsl_package::protocol_view::ControlOperation::Commit,
    ] {
        assert!(
            graph.events.iter().any(|event| matches!(
                event.kind,
                LocalEventKind::ControlAction {
                    operation: found,
                    record_type: Some(_),
                    ..
                } if found == operation
            )),
            "missing local action for {operation:?}"
        );
    }
    for control in ["F", "Gate"] {
        assert!(projected.correspondence.1.iter().any(|event| {
            event.node == named(&package, control)
                && event.port == filament_checked::model::protocol::Port::Enter
        }));
    }
}

/// FR-575-AC-1: an `outstanding` policy under `join all` is admitted by the
/// checker and answers `unsupported-join`.
#[trace("TC-1415", "FR-575-AC-1")]
#[test]
fn an_outstanding_policy_under_join_all_answers_unsupported() {
    let package = admitted_source(&source(
        MEMBERS,
        "sequence Main { parallel Par { branch a sequence Ay { } branch b sequence Bee { } } \
         join all [a, b] outstanding cancel; }",
    ));
    let cause = unsupported_construct(&package, &clause(&package))
        .unwrap()
        .expect("an outstanding policy has no rule");
    assert_eq!(cause.slug, UnsupportedSlug::UnsupportedJoin);
    assert_eq!(cause.detail.as_deref(), Some("outstanding"));
    assert_eq!(cause.node, named(&package, "Par"));
}

/// FR-570 (nested alternatives): each alternative of a nested choice is
/// compared against the other branch on its own. `Warehouse` receives exactly
/// one `PickMsg` on every path, so the projection is sound.
#[trace("TC-1410", "FR-570-AC-8", "FR-570-AC-4")]
#[test]
fn nested_alternatives_each_merge_with_the_other_branch() {
    let inner = format!(
        "choice Inner by Seller visible (got.ok) {{\n\
           case a when {{ got.ok }} sequence InnerA {{ {PICK} }}\n\
           case b when {{ not got.ok }} sequence InnerB {{ {PICK2} }}\n}}"
    );
    let package = worked(&inner, PICK3, "");
    let found = witness(run(&package, "Warehouse"));
    let [outer, ..] = &found.merge_evidence[..] else {
        panic!("the outer choice");
    };
    assert_eq!(outer.basis, ChoiceBasis::MustMerge);
    assert_eq!(outer.merged.len(), 2, "each alternative pairs with pick3");
}

fn assert_graph_equals_structure(package: &CheckedPackageV2, roles: &[&str]) {
    let structure =
        GlobalStructure::from_package(package, &clause(package), RunBudget::default()).unwrap();
    for role in roles {
        let found = witness(run(package, role));
        let table = &found.correspondence.0;
        let local = closure(&found);
        for (first, a) in table {
            for (second, b) in table {
                assert_eq!(
                    structure.precedes(first, second),
                    local.contains(&(a.0, b.0)),
                    "{role}: {first:?} -> {second:?}"
                );
            }
        }
        assert_eq!(table.len(), found.local_graph.events.len(), "total and 1:1");
    }
}

/// FR-570-AC-1 with a choice: the local graph equals the global structure
/// through the correspondence table when the role owns, is told, or learns
/// the choice by a receive.
#[trace("TC-1410", "FR-570-AC-1", "FR-174-AC-1")]
#[test]
fn local_graphs_with_a_choice_equal_the_global_structure() {
    let distinguished = worked(PICK, CANCELLED, "");
    assert_graph_equals_structure(&distinguished, &["Buyer", "Seller", "Warehouse"]);
    let merged = worked(PICK, PICK2, "");
    assert_graph_equals_structure(&merged, &["Buyer", "Seller", "Warehouse"]);
    let seller = witness(run(&distinguished, "Seller"));
    assert!(seller
        .local_graph
        .events
        .iter()
        .any(|event| event.kind == LocalEventKind::InternalChoice));
    let warehouse = witness(run(&distinguished, "Warehouse"));
    assert!(warehouse
        .local_graph
        .events
        .iter()
        .any(|event| event.kind == LocalEventKind::ExternalChoice));
}

/// PA-14: comparing the runs of nested alternatives is charged to
/// `max_transitions`; a run it stops settles `failed`, naming the limit.
#[trace("TC-1410", "FR-570-AC-7")]
#[test]
fn comparing_nested_runs_is_charged_to_the_transition_limit() {
    let inner = format!(
        "choice Inner by Seller visible (got.ok) {{\n\
           case a when {{ got.ok }} sequence InnerA {{ {PICK} }}\n\
           case b when {{ not got.ok }} sequence InnerB {{ {PICK2} }}\n}}"
    );
    let package = worked(&inner, PICK3, "");
    let built = GlobalStructure::from_package(&package, &clause(&package), RunBudget::default())
        .unwrap()
        .transition_count();
    let mut tight = request(&package, "Warehouse");
    tight.budget = RunBudget {
        exploration: fsl_eval::simulation::ExplorationLimits {
            max_states: 4096,
            max_transitions: built,
        },
    };
    match project(&package, tight).unwrap().outcome {
        AnalysisOutcome::Failed(limit) => {
            assert_eq!(
                (limit.limit, limit.value),
                (ModelCheckLimit::MaxTransitions, built)
            );
        }
        other => panic!("expected a run-limit failure: {other:?}"),
    }
    let mut enough = request(&package, "Warehouse");
    enough.budget = RunBudget {
        exploration: fsl_eval::simulation::ExplorationLimits {
            max_states: 4096,
            max_transitions: built + 8,
        },
    };
    assert!(matches!(
        project(&package, enough).unwrap().outcome,
        AnalysisOutcome::Proved(_)
    ));
}

/// `request` under the profile `bounded` (FR-575, ADR-036 PA-26).
fn bounded(package: &CheckedPackageV2, role: &str) -> ProjectionOutcome {
    let mut asked = request(package, role);
    asked.profile = Some("bounded".to_owned());
    project(package, asked).expect("the bounded profile is admitted")
}

/// FR-890-AC-1, FR-575-AC-5 (TC-2520): under `bounded`, constructs outside the
/// bounded-static fragment project onto every role without `unsupported`.
#[trace("TC-2520", "FR-890-AC-1", "FR-575-AC-5", "FSpec-FR-735-AC-1")]
#[test]
fn the_bounded_profile_projects_every_construct() {
    let runs = [
        "sequence Main { parallel Par { branch a sequence Ay { } branch b sequence Bee { } } \
         join any [a] outstanding cancel; }",
        "sequence Main { parallel Par { branch a sequence Ay { } branch b sequence Bee { } } \
         join quorum(1) [a] outstanding continue; }",
        "sequence Main { repeat Loop by Buyer visible () max 1 while { true } \
         sequence Body { send RS via Order as (rs: Ack) { true }; } exhausted sequence Spent { } }",
        "sequence Main { check Gate using v { true }; }",
    ];
    for run_text in runs {
        let package = flow(run_text);
        for role in ["Buyer", "Seller", "Warehouse"] {
            let outcome = bounded(&package, role);
            assert!(
                !matches!(outcome.outcome, AnalysisOutcome::Unsupported(_)),
                "{run_text} onto {role}: {:?}",
                outcome.outcome
            );
        }
    }
    let each = admitted_source(
        &source(MEMBERS, "sequence Main { }").replace("on origin", "on each (t: M::Cell)"),
    );
    assert!(!matches!(
        bounded(&each, "Seller").outcome,
        AnalysisOutcome::Unsupported(_)
    ));
}

/// FR-890-AC-1 (QSL-2212): a replicated role has one local graph for its
/// class, with the receive and later send in that graph.
#[trace("TC-2522", "FR-890-AC-5")]
#[test]
fn a_replicated_role_projects() {
    let members = "role Buyer on M::Cell;\nrole Pool each M::Cell from cells max 2 lifetime workflow;\n\
        channel Job from Buyer to Pool carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
        channel Done from Pool to Buyer carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;";
    let package = admitted_source(&source(
        members,
        "sequence Main { send J via Job as (j: Ack) { true }; \
         receive K via Job of J as (got_job: Ack) { true }; \
         send D via Done as (d: Ack) { true }; \
         receive R via Done of D as (r: Ack) { true }; }",
    ));
    let mut asked = request(&package, "Pool");
    asked.profile = Some("bounded".to_owned());
    let graph = witness(project(&package, asked).unwrap()).local_graph;
    assert_eq!(
        graph
            .events
            .iter()
            .filter(|event| matches!(event.kind, LocalEventKind::Receive { .. }))
            .count(),
        1
    );
    assert_eq!(
        graph
            .events
            .iter()
            .filter(|event| matches!(event.kind, LocalEventKind::Send { .. }))
            .count(),
        1
    );
}

/// FR-890-AC-1 (QSL-2212): activation on each is admitted by `bounded`.
#[trace("TC-2520", "FR-890-AC-1")]
#[test]
fn on_each_projects() {
    let package = admitted_source(
        &source(
            MEMBERS,
            "sequence Main { send S via Order as (s: Ack) { true }; }\n",
        )
        .replace("on origin", "on each (t: M::Cell)"),
    );
    let mut asked = request(&package, "Seller");
    asked.profile = Some("bounded".to_owned());
    let outcome = project(&package, asked).unwrap();
    let graph = match outcome.outcome {
        AnalysisOutcome::Proved(witness) => witness.local_graph,
        other => panic!("expected an on-each projection: {other:?}"),
    };
    let trigger = clause_activation_trigger(&package, &clause(&package))
        .unwrap()
        .expect("on each names a trigger");
    assert!(matches!(
        graph.events.first().map(|event| &event.kind),
        Some(LocalEventKind::Activate { trigger: held }) if held == &trigger
    ));
}

/// FR-890-AC-1 (QSL-2212): a symbolic capacity remains a channel premise,
/// while projection builds the same local communication graph as a literal.
#[trace("TC-2520", "FR-890-AC-1", "FR-890-AC-7")]
#[test]
fn a_symbolic_capacity_projects() {
    let package = admitted_source(
        &source(
            MEMBERS,
            "sequence Main { send S via Order as (s: Ack) { true }; \
             receive R via Order of S as (r: Ack) { true }; }",
        )
        .replace("capacity 4", "capacity symbolic(Bound)"),
    );
    let mut asked = request(&package, "Seller");
    asked.profile = Some("bounded".to_owned());
    let outcome = project(&package, asked).unwrap();
    assert!(matches!(outcome.outcome, AnalysisOutcome::Proved(_)));
    let ProtocolAnalysisKey::Projection(key) = outcome.key else {
        panic!("projection key");
    };
    assert!(key.channels.iter().any(|channel| matches!(
        &channel.capacity,
        CapacityPremise::Symbolic { name, .. } if name == "Bound"
    )));
}

/// FR-890-AC-1 (QSL-2212): each supported join form stays visible in the
/// projected role's local graph.
#[trace("TC-2520", "FR-890-AC-1")]
#[test]
fn join_any_projects() {
    join_projects(
        "join any [a] outstanding cancel;",
        JoinPolicy::Any,
        Some(OutstandingPolicy::Cancel),
        &["a"],
    );
}

#[trace("TC-2520", "FR-890-AC-1")]
#[test]
fn join_quorum_projects() {
    join_projects(
        "join quorum(1) [a] outstanding continue;",
        JoinPolicy::Quorum { count: 1 },
        Some(OutstandingPolicy::Continue),
        &["a"],
    );
}

#[trace("TC-2520", "FR-890-AC-1")]
#[test]
fn outstanding_projects() {
    join_projects(
        "join all [a, b] outstanding continue;",
        JoinPolicy::All,
        Some(OutstandingPolicy::Continue),
        &["a", "b"],
    );
}

fn join_projects(
    join: &str,
    expected_policy: JoinPolicy,
    expected_outstanding: Option<OutstandingPolicy>,
    expected_joined: &[&str],
) {
    let run = format!(
        "sequence Main {{ parallel Par {{ \
         branch a sequence Ay {{ send AS via Pick as (asnd: PickMsg) {{ true }}; receive AR via Pick of AS as (ar: PickMsg) {{ true }}; }} \
         branch b sequence Bee {{ send BS via Pick as (bsnd: PickMsg) {{ true }}; receive BR via Pick of BS as (br: PickMsg) {{ true }}; }} }} {join} }}"
    );
    let package = flow(&run);
    let mut asked = request(&package, "Warehouse");
    asked.profile = Some("bounded".to_owned());
    let graph = witness(project(&package, asked).unwrap()).local_graph;
    assert!(graph.events.iter().any(|event| matches!(
        &event.kind,
        LocalEventKind::ParallelJoin { policy, joined, outstanding }
            if policy == &expected_policy
                && joined.iter().map(String::as_str).eq(expected_joined.iter().copied())
                && outstanding == &expected_outstanding
    )));
}

/// FR-890-AC-2 (TC-2521): a `repeat` is a decision point owned by its `by`
/// role. A loop whose continue and exit alternatives give `Seller` nothing
/// to tell them apart is refuted, not answered `unsupported`.
#[trace("TC-2521", "FR-890-AC-2", "FSpec-FR-735-AC-2")]
#[test]
fn an_unmerged_repeat_is_refuted_for_the_role_it_hides_from() {
    let package = flow(
        "sequence Main { repeat Loop by Buyer visible () max 2 while { true } \
         sequence Body { send RS via Order as (rs: Ack) { true }; \
         receive RR via Order of RS as (rr: Ack) { true }; } \
         exhausted sequence Spent { send RX via Order as (rx: Ack) { true }; \
         receive RY via Order of RX as (ry: Ack) { true }; } }",
    );
    let refuted = counterexample(bounded(&package, "Seller"));
    assert_eq!(refuted.choice(), Some(&named(&package, "Loop")));
}

/// FR-890-AC-5 (TC-2522): a replicated role whose first event on a thread
/// is a send has no instance that knows it is to act; the projection is
/// refuted, never `unsupported`.
#[trace("TC-2522", "FR-890-AC-5", "FSpec-FR-735-AC-3")]
#[test]
fn a_replicated_role_that_sends_first_is_refuted() {
    let members = "role Buyer on M::Cell;\nrole Warehouse on M::Cell;\n\
        role Pool each M::Cell from cells max 2 lifetime workflow;\n\
        channel Job from Pool to Buyer carries Ack ordering unordered delivery \
        exactly-once-premise capacity 4 overflow reject;";
    let package = admitted_source(&source(
        members,
        "sequence Main { send J via Job as (j: Ack) { true }; \
          receive K via Job of J as (got_job: Ack) { true }; }",
    ));
    let mut request = request(&package, "Pool");
    request.profile = Some("bounded".to_owned());
    let outcome = project(&package, request).unwrap();
    assert!(
        matches!(outcome.outcome, AnalysisOutcome::Refuted(_)),
        "{:?}",
        outcome.outcome
    );
    let found = counterexample(outcome);
    assert!(matches!(
        &found.decision,
        ProjectionDecision::ActingInstance {
            event,
            owner: DecisionOwner::Environment,
            instances: [0, 1],
            maximum: 2,
        } if event.node == named(&package, "J")
    ));
    let structure =
        GlobalStructure::from_package(&package, &clause(&package), RunBudget::default()).unwrap();
    assert_eq!(
        replay_projection_counterexample(&structure, &found, 64),
        Ok(())
    );
}

#[trace("FR-276-AC-7", "FR-890-AC-5")]
#[test]
fn replicated_role_counterexample_is_discarded_if_cancelled_after_its_witness() {
    use filament_exact::CancelCause;

    let members = "role Buyer on M::Cell;\nrole Pool each M::Cell from cells max 2 lifetime workflow;\n\
        channel Job from Pool to Buyer carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;";
    let package = admitted_source(&source(
        members,
        "sequence Main { send J via Job as (j: Ack) { true }; \
          receive K via Job of J as (got_job: Ack) { true }; }",
    ));
    let mut asked = request(&package, "Pool");
    asked.profile = Some("bounded".to_owned());
    let structure =
        GlobalStructure::from_package(&package, &clause(&package), RunBudget::default())
            .expect("the protocol structure builds");
    let threshold = usize::try_from(structure.transition_count())
        .expect("the fixture transition count fits usize")
        + 3;
    let (cancel, polls) = cancel_after_polls(threshold);

    assert!(matches!(
        project_with_cancel(&package, asked, &cancel),
        Err(ProjectionRefusal::Cancelled(CancelCause::Requested))
    ));
    assert_eq!(
        polls.load(std::sync::atomic::Ordering::Relaxed),
        threshold,
        "cancellation after witness construction is polled before counterexample return"
    );
}

/// FR-890-AC-5: a bounded replicated role projects to one class graph whose
/// first action is the receive that pins later sends to the acting instance.
#[trace("TC-2522", "FR-890-AC-5")]
#[test]
fn a_bounded_spawn_projects_to_one_local_role_class() {
    let members = "role Buyer on M::Cell;\nrole Pool each M::Cell from cells max 2 lifetime workflow;\n\
        channel Job from Buyer to Pool carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
        channel Done from Pool to Buyer carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;";
    let package = admitted_source(&source(
        members,
        "sequence Main { send J via Job as (j: Ack) { true }; \
          receive K via Job of J as (got_job: Ack) { true }; \
         send D via Done as (d: Ack) { true }; \
         receive R via Done of D as (r: Ack) { true }; }",
    ));
    let mut request = request(&package, "Pool");
    request.profile = Some("bounded".to_owned());
    let found = witness(project(&package, request).unwrap());
    assert_eq!(found.local_graph.events.len(), 2);
    let receive = found
        .local_graph
        .events
        .iter()
        .find(|event| matches!(&event.kind, LocalEventKind::Receive { .. }))
        .expect("the pool class receives Job");
    let send = found
        .local_graph
        .events
        .iter()
        .find(|event| matches!(&event.kind, LocalEventKind::Send { .. }))
        .expect("the pool class sends Done");
    assert!(found.local_graph.edges.contains(&(receive.id, send.id)));
}

/// Both native projection decisions survive the shared outcome adapter with
/// their complete evidence, without a synthesized local graph.
#[trace(
    "FR-286-AC-35",
    "FR-286-AC-37",
    "FR-573-AC-2",
    "FR-570-AC-6",
    "FR-890-AC-5"
)]
#[test]
fn protocol_counterexample_outcomes_keep_both_projection_decisions() {
    use filament_exact::Cancel;
    use fsl_analyze::analyze::{
        analyze_document, analyze_items, split_records, Counterexample, Engines,
    };
    use fsl_analyze::protocol_analysis::{projection_item, ProtocolAnalysisArtifact};
    use fsl_foundation::RequestIndex;
    use fsl_replay::protocol_analysis::ProtocolAnalysisCounterexample;
    use serde_json::json;

    let hidden = source(
        MEMBERS,
        &format!(
            "sequence Main {{ send Placed via Order as (placed: Ack) {{ true }}; \
         receive Got via Order of Placed as (got: Ack) {{ true }}; \
         choice Decide by Seller visible (got.ok) {{ \
         case no when {{ not got.ok }} sequence Cancel {{ }} \
         case yes when {{ got.ok }} sequence Ship {{ {PICK} }} }} }}"
        ),
    );
    let replicated = source(
        "role Buyer on M::Cell; role Warehouse on M::Cell; \
         role Pool each M::Cell from cells max 18446744073709551615 lifetime workflow; \
         channel Job from Pool to Buyer carries Ack ordering unordered delivery \
         exactly-once-premise capacity 4 overflow reject;",
        "sequence Main { send J via Job as (j: Ack) { true }; \
         receive K via Job of J as (got_job: Ack) { true }; }",
    );
    for (text, role, profile, kind) in [
        (hidden, "Warehouse", "bounded-static", "choice"),
        (replicated, "Pool", "bounded", "acting-instance"),
    ] {
        let checked = package(&text);
        let admitted = admitted_source(&text);
        let mut request = request(&admitted, role);
        request.profile = Some(profile.to_owned());
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let records = analyze_items(
            &Engines::fsl().unwrap(),
            vec![projection_item(RequestIndex::new(0), &admitted, request)],
            &Cancel::new(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output");
        let artifact = records[0].protocol_analysis.as_ref().unwrap();
        let ProtocolAnalysisArtifact::Projection(result) = artifact.as_ref() else {
            panic!("a projection result");
        };
        let AnalysisOutcome::Refuted(native) = &result.outcome else {
            panic!("a real projection refutation: {:?}", result.outcome);
        };
        let native_key = native.key.clone();
        let native_role = native.role.clone();
        let native_decision = native.decision.clone();
        let witness_control = projection_record_control(native);
        assert_projection_record_fields(
            &native.separating_witness,
            &witness_control,
            &mut output_admission,
        );
        let record: serde_json::Value =
            serde_json::from_slice(&artifact.record().unwrap().to_bytes().unwrap()).unwrap();
        assert!(record.get("counterexample").is_none());
        let (mut terminals, found) = split_records(records, &checked);
        assert_eq!(found.len(), 1);
        let Counterexample::ProtocolAnalysis(typed) = &found[0].counterexample else {
            panic!("typed protocol counterexample");
        };
        let ProtocolAnalysisCounterexample::Projection(typed_found) = typed.as_ref() else {
            panic!("the native projection variant is retained");
        };
        assert_eq!(typed_found.key, native_key);
        assert_eq!(typed_found.role, native_role);
        assert_eq!(typed_found.decision, native_decision);
        assert_projection_record_fields(
            &typed_found.separating_witness,
            &witness_control,
            &mut output_admission,
        );
        assert_eq!(found[0].request_index, RequestIndex::new(0));
        assert_eq!(
            found[0].backend.as_str(),
            fsl_analyze::protocol_analysis::manifest::BACKEND_ID
        );
        let body = found[0].wire.as_ref().unwrap();
        assert_eq!(body.as_object().unwrap().len(), 6);
        assert_eq!(body["type"], "protocol-analysis-counterexample");
        assert_eq!(body["kind"], "projection");
        assert_eq!(
            body["key"],
            crate::protocol_realizability::counterexample_key(&record["analysis"]["key"])
        );
        assert_eq!(body["role"], json!(native_role));
        assert_eq!(body["separating_witness"], record["witness"]);
        let decision = &body["decision"];
        assert_eq!(decision["kind"], kind);
        match &native_decision {
            ProjectionDecision::Choice {
                point: _,
                choice,
                owner,
                cases,
                paths,
                actions,
            } => {
                assert_eq!(decision.as_object().unwrap().len(), 6);
                assert_eq!(decision["choice"], json!(choice));
                let DecisionOwner::Role(owner) = owner else {
                    panic!("a role choice");
                };
                assert_eq!(decision["owner"], json!({"kind": "role", "role": owner}));
                assert_eq!(decision["cases"], json!(cases));
                for side in 0..2 {
                    let path = decision["paths"][side].as_array().unwrap();
                    assert_eq!(path.len(), paths[side].len());
                    for (wire, native) in path.iter().zip(&paths[side]) {
                        assert_eq!(wire.as_object().unwrap().len(), 2);
                        assert_eq!(wire["node"], json!(native.node));
                        assert_eq!(
                            wire["port"],
                            match native.port {
                                filament_checked::model::protocol::Port::Enter => "enter",
                                filament_checked::model::protocol::Port::Exit => "exit",
                            }
                        );
                    }
                    match &actions[side] {
                        Some(action) => {
                            assert_eq!(
                                decision["actions"][side],
                                json!({
                                    "direction": "receive", "peer": action.peer,
                                    "message_type": action.message_type,
                                    "at": {"node": action.at.node, "port": "enter"},
                                })
                            );
                        }
                        None => assert!(decision["actions"][side].is_null()),
                    }
                }
            }
            ProjectionDecision::ActingInstance {
                event,
                owner,
                instances,
                maximum,
            } => {
                assert_eq!(decision.as_object().unwrap().len(), 5);
                assert_eq!(owner, &DecisionOwner::Environment);
                assert_eq!(decision["owner"], json!({"kind": "environment"}));
                assert_eq!(
                    decision["event"],
                    json!({"node": event.node, "port": "enter"})
                );
                assert_eq!(
                    decision["instances"],
                    json!(instances.map(|value| value.to_string()))
                );
                assert_eq!(*maximum, u64::MAX);
                assert_eq!(decision["maximum"], "18446744073709551615");
            }
        }
        let document = analyze_document(&mut terminals, &found, &mut output_admission).unwrap();
        let wire: serde_json::Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
        )
        .unwrap();
        assert_eq!(wire["items"][0]["result"], "refuted");
        assert_eq!(
            wire["last_stage"],
            if kind == "acting-instance" {
                "S7"
            } else {
                "S8"
            }
        );
        assert_eq!(&wire["items"][0]["counterexample"], body);
    }
}

#[trace("FR-276-AC-1")]
#[test]
fn pre_cancelled_projection_returns_cancelled_before_analysis() {
    use filament_exact::CancelCause;
    use fsl_analyze::analyze::{analyze_items, Engines};
    use fsl_analyze::protocol_analysis::projection_item;
    use fsl_foundation::RequestIndex;
    use fsl_replay::{IncompleteCause, TerminalValue};

    let package = parallel_flow("unordered");
    let mut request = request(&package, "Seller");
    request.profile = Some("unsupported-profile".to_owned());
    let (cancel, polls) = cancel_after_polls(usize::MAX);
    cancel.cancel(CancelCause::Requested);

    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("the protocol engine registers"),
        vec![projection_item(RequestIndex::new(0), &package, request)],
        &cancel,
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");

    assert_eq!(polls.load(std::sync::atomic::Ordering::Relaxed), 0);
    assert!(records[0].protocol_analysis.is_none());
    crate::state_graph::assert_terminal_fields(
        records[0]
            .terminal()
            .expect("a terminal cancellation")
            .value(),
        &TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }),
        &mut output_admission,
    );
}

#[trace("FR-276-AC-7")]
#[test]
fn projection_stops_at_the_cancelled_work_poll() {
    use filament_exact::CancelCause;
    use fsl_analyze::analyze::{analyze_items, Engines};
    use fsl_analyze::protocol_analysis::projection_item;
    use fsl_foundation::RequestIndex;
    use fsl_replay::{IncompleteCause, TerminalValue};

    let package = parallel_flow("unordered");
    let request = request(&package, "Seller");
    let (cancel, polls) = cancel_after_polls(3);

    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let records = analyze_items(
        &Engines::fsl().expect("the protocol engine registers"),
        vec![projection_item(RequestIndex::new(0), &package, request)],
        &cancel,
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output");

    assert_eq!(polls.load(std::sync::atomic::Ordering::Relaxed), 3);
    assert_eq!(cancel.cause(), Some(CancelCause::Requested));
    assert!(records[0].protocol_analysis.is_none());
    crate::state_graph::assert_terminal_fields(
        records[0]
            .terminal()
            .expect("a terminal cancellation")
            .value(),
        &TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested,
        }),
        &mut output_admission,
    );
}

#[trace("FR-276-AC-7")]
#[test]
fn projection_cancellation_is_polled_during_structure_edge_charge() {
    use filament_exact::CancelCause;

    let package = parallel_flow("unordered");
    let (cancel, polls) = cancel_after_polls(2);

    assert!(matches!(
        project_with_cancel(&package, request(&package, "Seller"), &cancel),
        Err(ProjectionRefusal::Cancelled(CancelCause::Requested))
    ));
    assert_eq!(polls.load(std::sync::atomic::Ordering::Relaxed), 2);
}

#[trace("FR-276-AC-7", "FR-570-AC-4")]
#[test]
fn nested_run_merge_stops_at_each_cancelled_charge() {
    use filament_exact::CancelCause;

    let inner = format!(
        "choice Inner by Seller visible (got.ok) {{\n\
           case a when {{ got.ok }} sequence InnerA {{ {PICK} }}\n\
           case b when {{ not got.ok }} sequence InnerB {{ {PICK2} }}\n}}"
    );
    let package = worked(&inner, PICK3, "");
    let role = named(&package, "Warehouse");
    let structure =
        GlobalStructure::from_package(&package, &clause(&package), RunBudget::default())
            .expect("the protocol structure builds");
    let decision = fsl_package::protocol_view::PortRef {
        node: named(&package, "Decide"),
        port: Port::Enter,
    };
    let point = structure
        .decision_point(&decision)
        .expect("the outer choice has a decision point");
    assert_eq!(
        structure.classify(&role, &decision),
        Some(ChoiceBasis::MustMerge)
    );
    let [first, second] = point.cases.as_slice() else {
        panic!("the outer choice has two cases");
    };
    let (cancel, polls) = cancel_after_polls(2);
    let mut calls = 8;
    let choice_event = structure
        .event(&decision)
        .expect("the decision names a structure event");

    assert_eq!(
        structure.merge_with_cancel(
            &role,
            choice_event,
            [first, second],
            64,
            &mut calls,
            &cancel,
        ),
        Err(CancelCause::Requested)
    );
    assert_eq!(polls.load(std::sync::atomic::Ordering::Relaxed), 2);
    assert_eq!(
        calls, 7,
        "the first comparison is charged before cancellation"
    );
}
