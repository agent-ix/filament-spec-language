// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1422 steps 6–8. Compare the projection with the concrete evaluator
//! and walk past the first visit to a class before lifting a cycle.

use super::{
    clause, fill, litmus, protocol_assumption_fairness, protocol_new, protocol_refinement_view,
    protocol_step_view, select, view, worked, Fixture, MemoryModelName, ModelSystem,
    ProtocolRefinementView, ProtocolStepView, StateIndex, StepKind, StepViewRefusal, CANCELLED,
    LIMIT, PICK,
};
use crate::route::TestRoot;
use filament_contract_model::CheckedNodeId;
use fsl_analyze::protocol_analysis::{
    ProtocolRefinementGraph, RefinementLabel, RefinementPathError,
};
use fsl_eval::simulation::model::TerminalClass;
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use ix_trace_rs::trace;

fn spinning() -> Fixture {
    worked(
        "exactly-once-premise",
        &format!(
            "repeat Spin by Seller visible () while {{ true }} sequence SpinBody {{ {PICK} }}"
        ),
        CANCELLED,
    )
}

fn visible(fixture: &Fixture, show_pick: bool) -> Vec<CheckedNodeId> {
    let mut channels = vec![fixture.named("Order"), fixture.named("Cancelled")];
    if show_pick {
        channels.push(fixture.named("Pick"));
    }
    channels
}

fn graph(fixture: &Fixture, show_pick: bool, limit: usize) -> Box<ProtocolRefinementGraph<'_>> {
    let result = protocol_refinement_view(
        &fixture.admitted,
        &clause(&fixture.admitted),
        &fixture.subject(),
        &visible(fixture, show_pick),
        limit,
        &mut TestRoot::new().exec(),
    )
    .expect("the complete graph fits");
    let ProtocolRefinementView::Steps(found) = result else {
        panic!("the worked protocol is supported");
    };
    found
}

/// Discover representatives directly from the concrete system. The worked
/// fixture fixes the channel of each named control independently of the view.
fn compare_with_successors(
    fixture: &Fixture,
    graph: &ProtocolRefinementGraph<'_>,
    show_pick: bool,
) {
    let subject = fixture.subject();
    let system = fill::concrete_sc_system(&subject);
    let mut states = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .unwrap();
    assert_eq!(states.len(), 1);
    assert_eq!(graph.initial(), &[StateIndex(0)]);
    let mut keys = vec![system
        .loop_state_key(&states[0], &crate::route::TestRoot::new().exec())
        .unwrap()];
    let mut finals = Vec::new();
    let mut edges = graph.edges().iter();
    for from in 0..graph.states() {
        let (expansion, cut) = system
            .successors_bounded(&states[from], &mut crate::route::TestRoot::new().exec())
            .unwrap();
        if matches!(
            system
                .terminal_class(
                    &states[from],
                    &expansion,
                    cut,
                    &mut crate::route::TestRoot::new().exec(),
                )
                .unwrap(),
            TerminalClass::Intended
        ) {
            finals.push(StateIndex(from));
        }
        for (step, target) in expansion.successors {
            let key = system
                .loop_state_key(&target, &crate::route::TestRoot::new().exec())
                .unwrap();
            let to = keys.iter().position(|old| *old == key).unwrap_or_else(|| {
                states.push(target);
                keys.push(key);
                keys.len() - 1
            });
            let control = step.node().unwrap().rsplit('/').next().unwrap();
            let label = match (step.kind(), control) {
                (StepKind::Send, "Placed") => RefinementLabel::Send(fixture.named("Order")),
                (StepKind::Receive, "Got") => RefinementLabel::Receive(fixture.named("Order")),
                (StepKind::Send, "Cn") => RefinementLabel::Send(fixture.named("Cancelled")),
                (StepKind::Receive, "Cn2") => RefinementLabel::Receive(fixture.named("Cancelled")),
                (StepKind::Send, "PickIt") if show_pick => {
                    RefinementLabel::Send(fixture.named("Pick"))
                }
                (StepKind::Receive, "PickedUp") if show_pick => {
                    RefinementLabel::Receive(fixture.named("Pick"))
                }
                (StepKind::Send, "PickIt")
                | (StepKind::Receive, "PickedUp")
                | (StepKind::Finish, _) => RefinementLabel::Internal,
                _ => panic!("unexpected worked step {step:?}"),
            };
            let edge = edges.next().expect("each successor has an edge");
            assert_eq!((edge.from, edge.to), (StateIndex(from), StateIndex(to)));
            assert_eq!(edge.label, label);
        }
    }
    assert!(edges.next().is_none());
    assert_eq!(graph.states(), states.len());
    assert_eq!(graph.final_states(), finals.as_slice());
    let model = ModelSystem::new(
        subject.model.simulation.clone(),
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let owner = protocol_new(model, &subject, &mut TestRoot::new().exec()).unwrap();
    assert_eq!(
        graph.assumptions(),
        protocol_assumption_fairness(&owner).unwrap().as_slice()
    );
}

#[trace("TC-1422", "FR-578-AC-8", "FR-1097-AC-16")]
#[test]
fn projected_limits_count_distinct_classes_and_keep_parallel_successors() {
    let narrow = worked("exactly-once-premise", "", CANCELLED);
    for (fixture, states, edges) in [(narrow, 8, 10), (spinning(), 11, 14)] {
        assert!(matches!(
            view(&fixture, states),
            Err(StepViewRefusal::StateLimit { max_states }) if max_states == states
        ));
        assert!(matches!(
            protocol_refinement_view(&fixture.admitted, &clause(&fixture.admitted),
                &fixture.subject(), &visible(&fixture, false), states - 1, &mut TestRoot::new().exec()),
            Err(StepViewRefusal::StateLimit { max_states }) if max_states == states - 1
        ));
        for show_pick in [false, true] {
            let spare_capacity = graph(&fixture, show_pick, states + 1);
            let graph = graph(&fixture, show_pick, states);
            assert_eq!((graph.states(), graph.edges().len()), (states, edges));
            assert_eq!(graph.initial(), spare_capacity.initial());
            assert_eq!(graph.edges(), spare_capacity.edges());
            assert_eq!(graph.final_states(), spare_capacity.final_states());
            compare_with_successors(&fixture, &graph, show_pick);
            assert_eq!(graph.final_states().len(), 1);
            assert_eq!(
                graph
                    .edges()
                    .iter()
                    .filter(|edge| graph.final_states().contains(&edge.to))
                    .count(),
                2
            );
            let internal: Vec<_> = graph
                .edges()
                .iter()
                .filter(|edge| edge.label == RefinementLabel::Internal)
                .collect();
            let hidden_round = internal
                .iter()
                .any(|a| internal.iter().any(|b| a.from == b.to && a.to == b.from));
            assert_eq!(hidden_round, states == 11 && !show_pick);
        }
    }
}

/// No message labels are created by this litmus. Every memory distinction
/// remains part of the projected key, including each enabled internal step.
#[trace("TC-1422", "FR-578-AC-8")]
#[test]
fn projection_preserves_the_litmus_memory_states_and_steps() {
    let (case, package) = litmus(1);
    for mode in [
        MemoryModelName::Sc,
        MemoryModelName::Tso,
        MemoryModelName::Ra,
    ] {
        let selection = [select("SB::Both", mode)];
        let subject = case.subject(&selection);
        let id = clause(&package);
        let ProtocolStepView::Steps(exact) =
            protocol_step_view(&package, &id, &subject, LIMIT, &mut TestRoot::new().exec())
                .unwrap()
        else {
            panic!("supported litmus");
        };
        let ProtocolRefinementView::Steps(projected) = protocol_refinement_view(
            &package,
            &id,
            &subject,
            &[],
            exact.states,
            &mut TestRoot::new().exec(),
        )
        .unwrap() else {
            panic!("supported projection");
        };
        assert_eq!(projected.states(), exact.states);
        assert_eq!(projected.initial(), exact.initial.as_slice());
        assert_eq!(projected.final_states(), exact.final_states.as_slice());
        assert_eq!(projected.assumptions(), exact.assumptions.as_slice());
        assert_eq!(projected.edges().len(), exact.steps.len());
        for (edge, step) in projected.edges().iter().zip(exact.steps) {
            assert_eq!((edge.from, edge.to), (step.from, step.to));
            assert_eq!(edge.label, RefinementLabel::Internal);
        }
    }
}

/// Find a real order followed by a hidden two-edge round. Traverse the
/// complete round before the split to force a non-tree stem.
fn walk(graph: &ProtocolRefinementGraph<'_>) -> ([usize; 4], [usize; 2]) {
    let edges = graph.edges();
    for (send, a) in edges
        .iter()
        .enumerate()
        .filter(|(_, e)| graph.initial().contains(&e.from))
    {
        for (receive, b) in edges.iter().enumerate().filter(|(_, e)| e.from == a.to) {
            for (pick, c) in edges
                .iter()
                .enumerate()
                .filter(|(_, e)| e.from == b.to && e.label == RefinementLabel::Internal)
            {
                if let Some(back) = edges.iter().position(|e| {
                    e.from == c.to && e.to == c.from && e.label == RefinementLabel::Internal
                }) {
                    return ([send, receive, pick, back], [pick, back]);
                }
            }
        }
    }
    panic!("no hidden Pick round after Order");
}

#[trace("TC-1422", "FR-578-AC-9", "FR-578-AC-10")]
#[test]
fn a_second_hidden_round_lifts_to_fresh_concrete_occurrences() {
    let fixture = spinning();
    let graph = graph(&fixture, false, 11);
    let (stem, cycle) = walk(&graph);
    let count = stem.len() + cycle.len();
    let run = graph
        .lift(&stem, &cycle, count, &mut TestRoot::new().exec())
        .unwrap();
    assert_eq!(run.split, stem.len());
    assert_eq!(run.transitions.len(), count);
    for (at, ordinal) in [(2, 0), (4, 1)] {
        let send = &run.transitions[at];
        let receive = &run.transitions[at + 1];
        assert_eq!(send.kind(), StepKind::Send);
        assert_eq!(receive.kind(), StepKind::Receive);
        assert!(send.node().unwrap().ends_with("/PickIt"));
        assert!(receive.node().unwrap().ends_with("/PickedUp"));
        let message = send.message().unwrap();
        assert_eq!(message.ordinal(), ordinal);
        assert_eq!(receive.delivery().unwrap().message(), message);
    }
    let system = fill::concrete_sc_system(&fixture.subject());
    let mut state = system
        .try_initial(&mut crate::route::TestRoot::new().exec())
        .unwrap()
        .remove(0);
    let mut entry = None;
    for (at, step) in run.transitions.iter().enumerate() {
        if at == run.split {
            entry = Some(state.clone());
        }
        state = system
            .successors(&state, &mut crate::route::TestRoot::new().exec())
            .unwrap()
            .successors
            .into_iter()
            .find(|(enabled, _)| enabled == step)
            .expect("enabled at the current concrete source")
            .1;
    }
    let entry = entry.unwrap();
    assert_ne!(
        system
            .canonical_state_key(&entry, &crate::route::TestRoot::new().exec())
            .unwrap(),
        system
            .canonical_state_key(&state, &crate::route::TestRoot::new().exec())
            .unwrap()
    );
    assert_eq!(
        system
            .loop_state_key(&entry, &crate::route::TestRoot::new().exec())
            .unwrap(),
        system
            .loop_state_key(&state, &crate::route::TestRoot::new().exec())
            .unwrap()
    );
    graph
        .replay(&stem, &cycle, &run, count, &mut TestRoot::new().exec())
        .unwrap();
}

#[trace("TC-1422", "FR-578-AC-10")]
#[test]
fn replay_requires_the_enabled_occurrence_and_its_send_record() {
    let fixture = spinning();
    let graph = graph(&fixture, false, 11);
    let (stem, cycle) = walk(&graph);
    let count = stem.len() + cycle.len();
    let run = graph
        .lift(&stem, &cycle, count, &mut TestRoot::new().exec())
        .unwrap();
    graph
        .replay(&stem, &cycle, &run, count, &mut TestRoot::new().exec())
        .unwrap();
    let send = &run.transitions[run.split];
    assert_eq!(send.message().unwrap().ordinal(), 1);
    assert!(send.send_record().is_some());
    let mut stripped = run.clone();
    stripped.transitions[run.split] = send.clone().carrying(None);
    assert_eq!(stripped.transitions[run.split], *send);
    assert!(stripped.transitions[run.split].send_record().is_none());
    assert!(matches!(
        graph.replay(&stem, &cycle, &stripped, count, &mut TestRoot::new().exec()),
        Err(RefinementPathError::InvalidPath)
    ));

    for at in [run.split, run.split + 1] {
        let mut stale = run.clone();
        stale.transitions[at] = run.transitions[at - cycle.len()].clone();
        assert!(matches!(
            graph.replay(&stem, &cycle, &stale, count, &mut TestRoot::new().exec()),
            Err(RefinementPathError::InvalidPath)
        ));
    }
    graph
        .replay(&stem, &cycle, &run, count, &mut TestRoot::new().exec())
        .unwrap();
}

#[trace("TC-1422", "FR-578-AC-10")]
#[test]
fn path_limits_cover_the_whole_walk_and_the_supplied_run() {
    let fixture = spinning();
    let graph = graph(&fixture, false, 11);
    let (stem, cycle) = walk(&graph);
    let count = stem.len() + cycle.len();
    let run = graph
        .lift(&stem, &cycle, count, &mut TestRoot::new().exec())
        .unwrap();
    graph
        .replay(&stem, &cycle, &run, count, &mut TestRoot::new().exec())
        .unwrap();
    assert!(
        matches!(graph.lift(&stem, &cycle, count - 1, &mut TestRoot::new().exec()),
        Err(RefinementPathError::StepLimit { max_steps }) if max_steps == count - 1)
    );
    assert!(
        matches!(graph.replay(&stem, &cycle, &run, count - 1, &mut TestRoot::new().exec()),
        Err(RefinementPathError::StepLimit { max_steps }) if max_steps == count - 1)
    );
    let mut altered = run.clone();
    altered.transitions.push(run.transitions[run.split].clone());
    assert!(
        matches!(graph.replay(&stem, &cycle, &altered, count, &mut TestRoot::new().exec()),
        Err(RefinementPathError::StepLimit { max_steps }) if max_steps == count)
    );
    altered.transitions.truncate(count - 1);
    assert!(matches!(
        graph.replay(&stem, &cycle, &altered, count, &mut TestRoot::new().exec()),
        Err(RefinementPathError::InvalidPath)
    ));
    for split in [run.split - 1, count + 1] {
        let mut altered = run.clone();
        altered.split = split;
        assert!(matches!(
            graph.replay(&stem, &cycle, &altered, count, &mut TestRoot::new().exec()),
            Err(RefinementPathError::InvalidPath)
        ));
    }
}

#[trace("TC-1422", "FR-578-AC-10")]
#[test]
fn lifting_and_replay_refuse_invalid_walks_and_visible_cycles() {
    let fixture = spinning();
    let hidden = graph(&fixture, false, 11);
    let (stem, cycle) = walk(&hidden);
    let run = hidden
        .lift(&stem, &cycle, LIMIT, &mut TestRoot::new().exec())
        .unwrap();
    let invalid = |graph: &ProtocolRefinementGraph<'_>, stem: &[usize], cycle: &[usize]| {
        assert!(matches!(
            graph.lift(stem, cycle, LIMIT, &mut TestRoot::new().exec()),
            Err(RefinementPathError::InvalidPath)
        ));
        assert!(matches!(
            graph.replay(stem, cycle, &run, LIMIT, &mut TestRoot::new().exec()),
            Err(RefinementPathError::InvalidPath)
        ));
    };
    let mut bad = stem;
    bad[1] = hidden.edges().len();
    invalid(&hidden, &bad, &cycle);
    invalid(&hidden, &stem[1..], &cycle);
    invalid(&hidden, &[stem[0], stem[0], stem[2], stem[3]], &cycle);
    invalid(&hidden, &stem, &[]);
    invalid(&hidden, &stem, &cycle[..1]);
    let shown = graph(&fixture, true, 11);
    assert_eq!(
        shown.edges()[cycle[0]].label,
        RefinementLabel::Send(fixture.named("Pick"))
    );
    assert_eq!(
        shown.edges()[cycle[1]].label,
        RefinementLabel::Receive(fixture.named("Pick"))
    );
    invalid(&shown, &stem, &cycle);
}

fn order_only(fixture: &Fixture) -> Box<ProtocolRefinementGraph<'_>> {
    let ProtocolRefinementView::Steps(graph) = protocol_refinement_view(
        &fixture.admitted,
        &clause(&fixture.admitted),
        &fixture.subject(),
        &[fixture.named("Order")],
        LIMIT,
        &mut TestRoot::new().exec(),
    )
    .unwrap() else {
        panic!("the worked protocol is supported")
    };
    graph
}

/// After observing Order in both directions, a walk of n internal edges
/// in n states repeats a state. Every reachable cycle admits such a walk.
fn diverges_after_order(graph: &ProtocolRefinementGraph<'_>, order: CheckedNodeId) -> bool {
    use std::collections::BTreeSet;
    let mut frontier: BTreeSet<_> = graph.initial().iter().copied().collect();
    for label in [
        RefinementLabel::Send(order.clone()),
        RefinementLabel::Receive(order),
    ] {
        frontier = graph
            .edges()
            .iter()
            .filter(|edge| frontier.contains(&edge.from) && edge.label == label)
            .map(|edge| edge.to)
            .collect();
        assert!(
            !frontier.is_empty(),
            "the observed Order prefix must be feasible"
        );
    }
    for _ in 0..graph.states() {
        frontier = graph
            .edges()
            .iter()
            .filter(|edge| frontier.contains(&edge.from))
            .map(|edge| {
                assert_eq!(edge.label, RefinementLabel::Internal);
                edge.to
            })
            .collect();
    }
    !frontier.is_empty()
}

#[trace("TC-1422", "FR-578-AC-8", "FR-578-AC-9", "FR-578-AC-10")]
#[test]
fn observing_only_order_preserves_shared_divergence_and_separates_narrow() {
    let narrow = worked("exactly-once-premise", "", CANCELLED);
    let implementation = spinning();
    let shared = spinning();
    assert!(!diverges_after_order(
        &order_only(&narrow),
        narrow.named("Order")
    ));
    let graph = order_only(&implementation);
    let peer = order_only(&shared);
    assert!(diverges_after_order(&graph, implementation.named("Order")));
    assert!(diverges_after_order(&peer, shared.named("Order")));

    let (stem, cycle) = walk(&graph);
    let count = stem.len() + cycle.len();
    let run = graph
        .lift(&stem, &cycle, count, &mut TestRoot::new().exec())
        .unwrap();
    assert_eq!(run.split, stem.len());
    assert!(run.transitions[0].node().unwrap().ends_with("/Placed"));
    assert!(run.transitions[1].node().unwrap().ends_with("/Got"));
    assert_eq!(
        run.transitions[0].message().unwrap(),
        run.transitions[1].delivery().unwrap().message()
    );
    assert_eq!(run.transitions[run.split].message().unwrap().ordinal(), 1);
    assert!(run.transitions[run.split]
        .node()
        .unwrap()
        .ends_with("/PickIt"));
    for view in [&graph, &peer] {
        let edges = view.edges();
        assert!(view.initial().contains(&edges[stem[0]].from));
        assert_eq!(
            edges[stem[0]].label,
            RefinementLabel::Send(implementation.named("Order"))
        );
        assert_eq!(
            edges[stem[1]].label,
            RefinementLabel::Receive(implementation.named("Order"))
        );
        for &at in stem[2..].iter().chain(&cycle) {
            assert_eq!(edges[at].label, RefinementLabel::Internal);
        }
        view.replay(&stem, &cycle, &run, count, &mut TestRoot::new().exec())
            .unwrap();
    }
}
