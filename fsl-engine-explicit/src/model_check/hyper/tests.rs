// SPDX-License-Identifier: AGPL-3.0-or-later

use fsl_engine_kernel::model_check::runtime_contract::Position;
use fsl_eval::hyper::HyperFinding;
use fsl_replay_base::model_check::outcome::UndecidedCause;
use ix_trace_rs::trace;
use std::collections::HashSet;
use std::hash::{BuildHasherDefault, Hasher};

use super::{finalize_refused_candidate, member_contract_candidates, Candidate, FirstHit};
use crate::model_check::RetainedGraph;

#[test]
#[trace("TC-602", "FR-177-AC-7")]
fn qsl3561_refused_only_member_conjunction_is_undecided() {
    let findings = [HyperFinding::MemberContract];
    let mut graph = RetainedGraph::<(), (), (), ()>::store();
    let id = graph.push_state((), ());
    let mut candidates = member_contract_candidates(id, 3, &findings);

    assert_eq!(
        candidates.len(),
        1,
        "one refused member finding is settled once"
    );
    let (depth, rank, candidate) = candidates.pop().expect("one member candidate");
    assert_eq!(depth, 3);
    assert_eq!(rank, 1, "a refusal follows undefined candidates");
    assert!(matches!(candidate, Candidate::Refused(_)));
    let hit = finalize_refused_candidate(depth, candidate).expect("refused result is undecided");
    assert!(matches!(
        &hit.1,
        FirstHit::Undecided(UndecidedCause::UndecidedSuccessor)
    ));
    assert!(!matches!(
        &hit.1,
        FirstHit::Violated(_) | FirstHit::Unstated
    ));
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct SharedHyperIdentity {
    aliases: Vec<u8>,
    bindings: Vec<u8>,
    per_trace_property: Vec<u8>,
    joint_property: u8,
    witness_sets: Vec<UniversalWitnessSet>,
    pending_moves: Vec<u8>,
    alignment_obligations: Vec<bool>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct WitnessMember {
    tuple: Vec<u8>,
    automaton_state: u8,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct UniversalWitnessSet {
    universal_tuple: Vec<u8>,
    members: Vec<WitnessMember>,
}

#[derive(Default)]
struct ConstantHasher;

impl Hasher for ConstantHasher {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, _bytes: &[u8]) {}
}

#[test]
#[trace("TC-602", "FR-177-AC-15")]
fn qsl5087_shared_position_identity_keeps_ordered_hyper_remainder() {
    let baseline = Position {
        model: vec![10, 20, 30],
        property: SharedHyperIdentity {
            aliases: vec![0, 1, 1],
            bindings: vec![1, 2, 3],
            per_trace_property: vec![3, 4, 4],
            joint_property: 5,
            witness_sets: vec![
                UniversalWitnessSet {
                    universal_tuple: vec![10, 20, 30],
                    members: vec![
                        WitnessMember {
                            tuple: vec![7, 8],
                            automaton_state: 1,
                        },
                        WitnessMember {
                            tuple: vec![8],
                            automaton_state: 2,
                        },
                    ],
                },
                UniversalWitnessSet {
                    universal_tuple: vec![10, 20, 31],
                    members: vec![WitnessMember {
                        tuple: vec![9],
                        automaton_state: 3,
                    }],
                },
                UniversalWitnessSet {
                    universal_tuple: vec![10, 20, 32],
                    members: Vec::new(),
                },
            ],
            pending_moves: vec![0, 2],
            alignment_obligations: vec![true, false],
        },
    };

    let mut positions = HashSet::with_hasher(BuildHasherDefault::<ConstantHasher>::default());
    assert!(positions.insert(baseline.clone()));
    assert!(
        !positions.insert(baseline.clone()),
        "an unchanged tuple and product remainder reuse one position"
    );

    let mut distinct = Vec::new();
    let mut reordered = baseline.clone();
    reordered.model.swap(0, 1);
    distinct.push(reordered);
    let mut changed = baseline.clone();
    changed.property.aliases = vec![0, 0, 1];
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.bindings.reverse();
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.per_trace_property[1] = 6;
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.joint_property = 6;
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.witness_sets[0]
        .members
        .push(WitnessMember {
            tuple: vec![9],
            automaton_state: 3,
        });
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.witness_sets[0].members[0].automaton_state = 4;
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.witness_sets[0].members[0].tuple.reverse();
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.witness_sets[0].members.reverse();
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.witness_sets[2].universal_tuple[2] = 33;
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.witness_sets.pop();
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.alignment_obligations[1] = true;
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.pending_moves[1] = 3;
    distinct.push(changed);

    for position in distinct {
        assert_ne!(
            baseline, position,
            "every ordered hyper component and current obligation is identity"
        );
        assert!(
            positions.insert(position),
            "a changed component tuple or obligation remains a distinct position"
        );
    }
}

#[test]
#[trace("TC-3319", "FR-1097-AC-3")]
fn qsl5087_graph_storage_preserves_parallel_edge_order() {
    let mut graph = RetainedGraph::<(), u8, (), ()>::store();
    let source = graph.push_state((), ());
    let target = graph.push_state((), ());

    graph
        .push_edge(source, target, 2)
        .expect("first producer occurrence is retained");
    graph
        .push_edge(source, target, 1)
        .expect("second producer occurrence is retained");

    let occurrences: Vec<_> = graph
        .outgoing(source)
        .map(|edge| {
            (
                edge.target,
                *graph
                    .transition(edge)
                    .expect("retained edge refers to its transition"),
            )
        })
        .collect();
    assert_eq!(occurrences, [(target, 2), (target, 1)]);
    assert_eq!(graph.edge_count(), 2);
}
