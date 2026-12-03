// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent checker fairness over already computed native graph data.
//!
//! The caller owns transition numbering, whole/each membership, graph
//! construction and resource admission. Constraint assembly normalizes supplied
//! membership; the predicates and finite-loop judgement borrow that data
//! without allocation or another resource scope.

use filament_semantic_value::fairness::FairnessKind;
use fsl_eval::fairness::{
    Constraint, Edge, EdgeLabel, FairnessError, Identity, LassoFairness, LoopStep, Obligation,
    Strength,
};
use ix_trace_rs::implements;
#[cfg(test)]
use ix_trace_rs::trace;
use std::collections::BTreeSet;

/// Select the authored enablement obligation and normalize its supplied members.
#[implements("FR-131-AC-1", "FR-131-AC-2")]
pub(crate) fn enablement_constraint(
    kind: FairnessKind,
    members: impl IntoIterator<Item = Identity>,
) -> Constraint {
    let strength = match kind {
        FairnessKind::Weak => Strength::Weak,
        FairnessKind::Strong => Strength::Strong,
    };
    Constraint {
        members: members.into_iter().collect(),
        obligation: Obligation::Enablement(strength),
    }
}

/// Membership in the constraint's actual stored transition set.
#[implements("FR-339-AC-1", "FR-339-AC-2")]
pub(crate) fn covers(constraint: &Constraint, identity: Identity) -> bool {
    constraint.members.contains(&identity)
}

/// Terminal stutter never discharges a fairness constraint.
#[implements("FR-339-AC-1", "FR-339-AC-2")]
pub(crate) fn is_taken_by(constraint: &Constraint, label: EdgeLabel) -> bool {
    match label {
        EdgeLabel::Transition(identity) => covers(constraint, identity),
        EdgeLabel::Stutter => false,
    }
}

/// A visibility pair is owed by a load at any depth. Enablement fairness
/// derives its obligation from vertices, so no edge alone owes it.
#[implements("FR-339-AC-3")]
pub(crate) fn is_owed_by(constraint: &Constraint, label: EdgeLabel) -> bool {
    match (&constraint.obligation, label) {
        (Obligation::Visibility { loads }, EdgeLabel::Transition(identity)) => {
            loads.contains(&identity)
        }
        (Obligation::Visibility { .. }, EdgeLabel::Stutter) | (Obligation::Enablement(_), _) => {
            false
        }
    }
}

/// Whole constraints are enabled by any of their members; each constraints
/// carry their one selected member. Visibility has no enablement predicate.
#[implements("FR-339-AC-1", "FR-339-AC-2", "FR-339-AC-7")]
pub(crate) fn is_enabled_in(constraint: &Constraint, enabled: &BTreeSet<Identity>) -> Option<bool> {
    match &constraint.obligation {
        Obligation::Enablement(_) => {
            for identity in &constraint.members {
                if enabled.contains(identity) {
                    return Some(true);
                }
            }
            Some(false)
        }
        Obligation::Visibility { .. } => None,
    }
}

/// Preserve stutter edges and remove exactly the selected transition labels
/// from a visibility refinement's graph.
#[implements("FR-339-AC-3")]
pub(crate) fn edge_is_live(edge: &Edge, removed: &BTreeSet<Identity>) -> bool {
    match edge.label {
        EdgeLabel::Stutter => true,
        EdgeLabel::Transition(identity) => !removed.contains(&identity),
    }
}

/// Judge the actual repeating steps, selecting the first failing constraint.
/// A continuously enabled weak member must be taken; a strong member enabled
/// anywhere must be taken. A visibility pair loaded anywhere must take a
/// fresh load somewhere. The caller retains any loop-closure and settlement
/// checks; this leaf derives neither a graph nor a proof.
#[implements("FR-131-AC-1", "FR-131-AC-2")]
pub(crate) fn check_loop(
    steps: &[LoopStep],
    constraints: &[Constraint],
) -> Result<LassoFairness, FairnessError> {
    if steps.is_empty() {
        return Err(FairnessError::EmptyLoop);
    }
    for (index, constraint) in constraints.iter().enumerate() {
        let mut discharged = false;
        for step in steps {
            if is_taken_by(constraint, step.label) {
                discharged = true;
                break;
            }
        }
        if discharged {
            continue;
        }
        let mut owes = match &constraint.obligation {
            Obligation::Enablement(Strength::Weak) => true,
            Obligation::Enablement(Strength::Strong) | Obligation::Visibility { .. } => false,
        };
        match &constraint.obligation {
            Obligation::Enablement(Strength::Weak) => {
                for step in steps {
                    if is_enabled_in(constraint, &step.enabled) != Some(true) {
                        owes = false;
                        break;
                    }
                }
            }
            Obligation::Enablement(Strength::Strong) => {
                for step in steps {
                    if is_enabled_in(constraint, &step.enabled) == Some(true) {
                        owes = true;
                        break;
                    }
                }
            }
            Obligation::Visibility { .. } => {
                for step in steps {
                    if is_owed_by(constraint, step.label) {
                        owes = true;
                        break;
                    }
                }
            }
        }
        if owes {
            return Ok(LassoFairness::Unfair { constraint: index });
        }
    }
    Ok(LassoFairness::Fair)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
#[test]
#[trace("FR-131-AC-1", "FR-131-AC-2")]
fn authored_enablement_normalizes_members_and_preserves_strength() {
    let identity = Identity::new;
    let steps = [
        LoopStep {
            enabled: [identity(7)].into_iter().collect(),
            label: EdgeLabel::Stutter,
        },
        LoopStep {
            enabled: BTreeSet::new(),
            label: EdgeLabel::Stutter,
        },
    ];
    for (kind, strength, expected) in [
        (FairnessKind::Weak, Strength::Weak, LassoFairness::Fair),
        (
            FairnessKind::Strong,
            Strength::Strong,
            LassoFairness::Unfair { constraint: 0 },
        ),
    ] {
        let constraint = enablement_constraint(kind, [identity(7), identity(2), identity(7)]);
        assert_eq!(
            constraint.members.into_iter().collect::<Vec<_>>(),
            [identity(2), identity(7)]
        );
        assert_eq!(constraint.obligation, Obligation::Enablement(strength));
        assert_eq!(
            check_loop(&steps, &[enablement_constraint(kind, [identity(7)])]),
            Ok(expected)
        );
    }
    assert_eq!(
        check_loop(&steps, &[enablement_constraint(FairnessKind::Strong, [])]),
        Ok(LassoFairness::Fair)
    );
}
