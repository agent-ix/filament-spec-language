// SPDX-License-Identifier: AGPL-3.0-or-later

use fsl_engine_kernel::model_check::runtime_contract::Position;
use fsl_eval::hyper::HyperFinding;
use fsl_replay_base::model_check::outcome::UndecidedCause;
use ix_trace_rs::trace;
use std::collections::BTreeSet;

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

#[derive(Clone, Debug, Eq, PartialEq)]
struct SharedHyperIdentity {
    aliases: Vec<u8>,
    bindings: Vec<u8>,
    per_trace_property: Vec<u8>,
    joint_property: u8,
    existential_witness_sets: Vec<BTreeSet<u8>>,
    witness_automaton_states: Vec<u8>,
    pending_moves: Vec<u8>,
    alignment_obligations: Vec<bool>,
}

#[test]
#[trace(
    "TC-601",
    "TC-603",
    "FR-1097-AC-11",
    "FR-177-AC-15",
    "FR-178-AC-10"
)]
fn qsl5087_shared_position_identity_keeps_ordered_hyper_remainder() {
    let baseline = Position {
        model: vec![10, 20, 30],
        property: SharedHyperIdentity {
            aliases: vec![0, 1, 1],
            bindings: vec![1, 2, 3],
            per_trace_property: vec![3, 4, 4],
            joint_property: 5,
            existential_witness_sets: vec![
                BTreeSet::from([7, 8]),
                BTreeSet::from([9]),
                BTreeSet::new(),
            ],
            witness_automaton_states: vec![1, 2, 3],
            pending_moves: vec![0, 2],
            alignment_obligations: vec![true, false],
        },
    };

    assert_eq!(baseline, baseline.clone());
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
    changed.property.existential_witness_sets[0].insert(9);
    distinct.push(changed);
    let mut changed = baseline.clone();
    changed.property.witness_automaton_states[2] = 4;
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
            "every ordered hyper component is identity"
        );
    }

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    enum EdgeMark {
        SkippedMix,
    }

    fn take_skipped_self_loop(
        position: &Position<SharedHyperIdentity, Vec<u8>>,
        provenance: &mut Vec<EdgeMark>,
    ) -> Position<SharedHyperIdentity, Vec<u8>> {
        provenance.push(EdgeMark::SkippedMix);
        position.clone()
    }

    // Repeating the same skipped self-loop grows edge provenance while the
    // typed finite product key remains equal on each transition.
    let mut provenance = Vec::new();
    let once = take_skipped_self_loop(&baseline, &mut provenance);
    let twice = take_skipped_self_loop(&once, &mut provenance);
    assert_eq!(once, baseline);
    assert_eq!(once, twice);
    assert_eq!(provenance, vec![EdgeMark::SkippedMix, EdgeMark::SkippedMix]);
}
