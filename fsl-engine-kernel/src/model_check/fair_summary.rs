// SPDX-License-Identifier: AGPL-3.0-or-later
//! The walk-summary algebra FR-899 decides a hidden-field refinement's
//! liveness half with (ADR-020 AX-5, AX-6): the per-label fairness marks a
//! walk accumulates, the candidate relation a walk induces on the hidden
//! valuations, and the subsumption order the retained summaries keep an
//! antichain under. The explicit-state product and the timed zone product
//! each search their own walks and share this algebra.

use std::collections::BTreeMap;

use fsl_replay_engine::contract_execution::refinement_kernel::AbstractClass;
use filament_semantic_value::fairness::{FairnessConstraint, FairnessKind};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::fairness::{Constraint, Strength};

/// One transition-label summary component: taken on some edge, enabled at
/// some source, and enabled at every source.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct FairMark {
    /// Whether some edge in the summarized walk takes this transition label.
    pub taken: bool,
    /// Whether the label is enabled at at least one source in the walk.
    pub enabled_somewhere: bool,
    /// Whether the label is enabled at every source in the walk.
    pub enabled_everywhere: bool,
}

/// Per-constraint fairness marks in constraint order.
pub type FairLabel = Vec<FairMark>;
pub(crate) type CandidateIdentity = (usize, Vec<u8>);
pub(crate) type CandidatePair = (CandidateIdentity, CandidateIdentity);
/// Fairness labels retained for each ordered hidden-candidate pair.
pub type CandidateRelation = BTreeMap<CandidatePair, Vec<FairLabel>>;

/// The concrete and candidate-path summaries of one retained walk.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct WalkSummary {
    /// Fairness marks collected from the concrete walk.
    pub concrete: FairLabel,
    /// Candidate paths induced by the same walk and their fairness marks.
    pub candidates: CandidateRelation,
}

/// Start a label with no taken edges, no enabled observations, and vacuous all-enabled status.
pub fn neutral_label(constraints: usize) -> FairLabel {
    vec![
        FairMark {
            taken: false,
            enabled_somewhere: false,
            enabled_everywhere: true,
        };
        constraints
    ]
}

/// Combine two walk labels using union for existential marks and intersection for universal marks.
pub fn compose_fair_labels(left: &[FairMark], right: &[FairMark]) -> FairLabel {
    left.iter()
        .zip(right)
        .map(|(left, right)| FairMark {
            taken: left.taken || right.taken,
            enabled_somewhere: left.enabled_somewhere || right.enabled_somewhere,
            enabled_everywhere: left.enabled_everywhere && right.enabled_everywhere,
        })
        .collect()
}

pub(crate) fn at_least_as_fair(left: &[FairMark], right: &[FairMark]) -> bool {
    left.iter().zip(right).all(|(left, right)| {
        (!right.taken || left.taken)
            && (!left.enabled_somewhere || right.enabled_somewhere)
            && (!left.enabled_everywhere || right.enabled_everywhere)
    })
}

/// Compare fairness summaries for cross-crate analyzer tests.
#[cfg(feature = "test-support")]
pub fn at_least_as_fair_for_test(left: &[FairMark], right: &[FairMark]) -> bool {
    at_least_as_fair(left, right)
}

/// Retain a nondominated fairness label for one candidate pair.
pub fn insert_relation_label(
    relation: &mut CandidateRelation,
    pair: CandidatePair,
    label: FairLabel,
) {
    let labels = relation.entry(pair).or_default();
    if labels
        .iter()
        .any(|existing| at_least_as_fair(existing, &label))
    {
        return;
    }
    labels.retain(|existing| !at_least_as_fair(&label, existing));
    labels.push(label);
    labels.sort();
}

/// Compose two candidate relations and return the number of compatible label pairs examined.
pub fn compose_candidate_relations(
    left: &CandidateRelation,
    right: &CandidateRelation,
) -> (CandidateRelation, usize) {
    let mut composed = CandidateRelation::new();
    let mut work = 0_usize;
    for ((start, middle), left_labels) in left {
        for ((next_middle, end), right_labels) in right {
            if middle != next_middle {
                continue;
            }
            for left_label in left_labels {
                for right_label in right_labels {
                    work = work.saturating_add(1);
                    insert_relation_label(
                        &mut composed,
                        (start.clone(), end.clone()),
                        compose_fair_labels(left_label, right_label),
                    );
                }
            }
        }
    }
    (composed, work)
}

pub(crate) fn relation_subsumes(left: &CandidateRelation, right: &CandidateRelation) -> bool {
    left.iter().all(|(pair, left_labels)| {
        right.get(pair).is_some_and(|right_labels| {
            left_labels.iter().all(|left_label| {
                right_labels
                    .iter()
                    .any(|right_label| at_least_as_fair(right_label, left_label))
            })
        })
    })
}

pub(crate) fn walk_summary_subsumes(left: &WalkSummary, right: &WalkSummary) -> bool {
    at_least_as_fair(&left.concrete, &right.concrete)
        && relation_subsumes(&left.candidates, &right.candidates)
}

/// Add a walk summary only when it is not subsumed by an existing summary.
pub fn insert_walk_summary(summaries: &mut Vec<WalkSummary>, summary: WalkSummary) -> bool {
    if summaries
        .iter()
        .any(|existing| walk_summary_subsumes(existing, &summary))
    {
        return false;
    }
    summaries.retain(|existing| !walk_summary_subsumes(&summary, existing));
    summaries.push(summary);
    true
}

/// Decide whether a concrete walk satisfies all weak and strong fairness constraints.
pub fn concrete_label_is_fair(label: &[FairMark], constraints: &[Constraint]) -> bool {
    label
        .iter()
        .zip(constraints)
        .all(|(mark, constraint)| match constraint.strength() {
            Strength::Weak => mark.taken || !mark.enabled_everywhere,
            Strength::Strong => mark.taken || !mark.enabled_somewhere,
        })
}

/// The abstract constraints a candidate run must satisfy: the first
/// `through + 1` of them jointly, or one alone.
#[derive(Clone, Copy)]
pub enum FairScope {
    /// Require all constraint indices through and including the given index.
    Through(usize),
    /// Require only the selected constraint index.
    Only(usize),
}

impl FairScope {
    /// Whether this scope includes `constraint`.
    pub fn covers(self, constraint: usize) -> bool {
        match self {
            Self::Through(last) => constraint <= last,
            Self::Only(only) => constraint == only,
        }
    }
}

pub(crate) fn candidate_label_is_fair(
    label: &[FairMark],
    classes: &[AbstractClass],
    fairness: &[FairnessConstraint],
    scope: FairScope,
) -> bool {
    label.iter().zip(classes).all(|(mark, class)| {
        if !scope.covers(class.constraint()) {
            return true;
        }
        match fairness
            .get(class.constraint())
            .map(FairnessConstraint::kind)
        {
            Some(FairnessKind::Weak) => mark.taken || !mark.enabled_everywhere,
            Some(FairnessKind::Strong) => mark.taken || !mark.enabled_somewhere,
            None => false,
        }
    })
}

/// Whether a candidate relation has a fair idempotent loop under every constraint.
pub fn idempotent_has_fair_candidate(
    relation: &CandidateRelation,
    classes: &[AbstractClass],
    fairness: &[FairnessConstraint],
) -> bool {
    idempotent_has_fair_candidate_in(
        relation,
        classes,
        fairness,
        FairScope::Through(fairness.len().saturating_sub(1)),
    )
}

/// Whether a candidate relation has a fair idempotent loop under the selected scope.
pub fn idempotent_has_fair_candidate_in(
    relation: &CandidateRelation,
    classes: &[AbstractClass],
    fairness: &[FairnessConstraint],
    scope: FairScope,
) -> bool {
    relation.iter().any(|((_, middle), _)| {
        relation
            .get(&(middle.clone(), middle.clone()))
            .is_some_and(|labels| {
                labels
                    .iter()
                    .any(|label| candidate_label_is_fair(label, classes, fairness, scope))
            })
    })
}

/// A hidden candidate's state key and the abstract transitions it enables.
pub type CandidateEnables<'a> = (usize, &'a [u8], &'a [ModelTransition]);

fn candidate_label(
    enabled: &[ModelTransition],
    classes: &[AbstractClass],
    taken: impl Fn(&AbstractClass) -> bool,
) -> FairLabel {
    classes
        .iter()
        .map(|class| {
            let is_enabled = class.is_enabled_in(enabled);
            FairMark {
                taken: taken(class),
                enabled_somewhere: is_enabled,
                enabled_everywhere: is_enabled,
            }
        })
        .collect()
}

/// One candidate step row: the candidate before, the abstract transition
/// taken (`None` for a stutter) and the candidate after.
pub(crate) type CandidateRow<'a> = (
    usize,
    &'a [u8],
    Option<&'a ModelTransition>,
    usize,
    &'a [u8],
);

/// A candidate step whose source or target no candidate block retains.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.invariant())]
pub enum CandidateInvariant {
    /// Candidate-step-target-is-retained.
    TargetNotRetained,
    /// Candidate-step-source-is-retained.
    SourceNotRetained,
}

impl CandidateInvariant {
    /// The failure's message.
    #[must_use]
    pub const fn invariant(self) -> &'static str {
        match self {
            Self::TargetNotRetained => "candidate-step-target-is-retained",
            Self::SourceNotRetained => "candidate-step-source-is-retained",
        }
    }
}

/// The relation one edge's candidate step rows induce between its source
/// and target candidates, each pair with the fair label of its row. The
/// error names the invariant a row broke.
pub fn candidate_steps_relation<'a>(
    rows: impl IntoIterator<Item = CandidateRow<'a>>,
    source: &[CandidateEnables<'_>],
    target: &[CandidateEnables<'_>],
    classes: &[AbstractClass],
) -> Result<CandidateRelation, CandidateInvariant> {
    let mut relation = CandidateRelation::new();
    for (pre_ordinal, pre, transition, post_ordinal, post) in rows {
        let (_, _, enabled) = source
            .iter()
            .find(|(ordinal, key, _)| *ordinal == pre_ordinal && *key == pre)
            .ok_or(CandidateInvariant::SourceNotRetained)?;
        if !target
            .iter()
            .any(|(ordinal, key, _)| *ordinal == post_ordinal && *key == post)
        {
            return Err(CandidateInvariant::TargetNotRetained);
        }
        let label = candidate_label(enabled, classes, |class| {
            transition.is_some_and(|transition| class.covers(transition))
        });
        insert_relation_label(
            &mut relation,
            ((pre_ordinal, pre.to_vec()), (post_ordinal, post.to_vec())),
            label,
        );
    }
    Ok(relation)
}

/// The relation a stutter, or a delay that takes no step, induces: each
/// source candidate that the target retains stays, taking no class.
pub fn candidate_stutter_relation(
    source: &[CandidateEnables<'_>],
    target: &[CandidateEnables<'_>],
    classes: &[AbstractClass],
) -> CandidateRelation {
    let mut relation = CandidateRelation::new();
    for (ordinal, key, enabled) in source {
        let source_occurrence = source
            .iter()
            .filter(|(candidate, candidate_key, _)| *candidate < *ordinal && *candidate_key == *key)
            .count();
        let target_matches: Vec<_> = target.iter().filter(|(_, held, _)| held == key).collect();
        if let Some(target) = target_matches.get(source_occurrence) {
            insert_relation_label(
                &mut relation,
                ((*ordinal, key.to_vec()), (target.0, key.to_vec())),
                candidate_label(enabled, classes, |_| false),
            );
        }
    }
    relation
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    /// Equal candidate keys can still name separate timed clock blocks. A
    /// stutter row for one block must not overwrite the other candidate's
    /// relation edge when the summary is keyed.
    #[trace("TC-2536", "FSpec-FR-740-AC-5", "FR-245-AC-12")]
    #[test]
    fn equal_candidate_keys_keep_distinct_block_ordinals_in_the_relation() {
        let key = b"same-state";
        let candidates = [(0, key.as_slice(), &[][..]), (1, key.as_slice(), &[][..])];
        let rows = [
            (0, key.as_slice(), None, 0, key.as_slice()),
            (1, key.as_slice(), None, 1, key.as_slice()),
        ];

        let relation = candidate_steps_relation(rows, &candidates, &candidates, &[])
            .expect("both candidate blocks are retained");

        assert_eq!(
            relation.keys().cloned().collect::<Vec<_>>(),
            [
                ((0, key.to_vec()), (0, key.to_vec())),
                ((1, key.to_vec()), (1, key.to_vec())),
            ]
        );
    }
}
