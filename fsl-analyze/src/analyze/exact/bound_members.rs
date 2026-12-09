// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own reading of FR-1042 "Conditions": which of the base's
//! optional `ranking` and `policy` members a `lower` or `upper` document
//! keeps (FR-1051 P-3). The checker reads the same table with its own code
//! when it unwraps a bound document; neither calls the other. The writers in
//! `fsl_replay` only state the side and write the members chosen here.
//!
//! | Base | `lower` | `upper` |
//! | --- | --- | --- |
//! | probability (workload, minimum, maximum) | `ranking` | no `ranking` |
//! | expected reward | no `ranking` | `ranking` |
//! | fair maximum | `ranking`, `policy` | neither |
//! | fair minimum | neither | `ranking`, `policy` |
//! | timed deadline | as written | as written |
//! | finite-horizon measure | `ranking` over the named states | no `ranking` |

use fsl_replay::{
    BoundMembers, MeasureProbabilityDocument, ProbabilityDocumentError, ProbabilityObjective,
    ProbabilityProofDocument, SubsystemBoundKind,
};

/// Both optional members, as the base wrote them.
const BOTH: BoundMembers = BoundMembers {
    ranking: true,
    policy: true,
};

test_support_public!(pub(super),
/// The members a proof document keeps as the `side` document.
///
/// # Errors
/// As `members`.
fn proof_members(
    document: &ProbabilityProofDocument,
    side: SubsystemBoundKind,
) -> Result<BoundMembers, ProbabilityDocumentError> {
    let base = document.document();
    members(
        Base {
            timed: base.timed.is_some(),
            fair: document.is_fair_mdp(),
            reward: base.reward.is_some(),
            optimization: base.optimization,
        },
        side,
    )
}
);

/// The facts of a base the table reads.
#[derive(Clone, Copy)]
pub(crate) struct Base {
    pub(crate) timed: bool,
    pub(crate) fair: bool,
    pub(crate) reward: bool,
    pub(crate) optimization: ProbabilityObjective,
}

/// The members a document of `base` keeps as the `side` document.
///
/// # Errors
/// `Unsupported` for a fair base whose optimization is neither a minimum
/// nor a maximum.
pub(crate) fn members(
    base: Base,
    side: SubsystemBoundKind,
) -> Result<BoundMembers, ProbabilityDocumentError> {
    if base.timed {
        return Ok(BOTH);
    }
    if base.fair {
        // The existential side carries the progressing policy: `upper` for a
        // minimum and `lower` for a maximum. The other end is certified for
        // every action and carries neither member.
        let existential = match (base.optimization, side) {
            (ProbabilityObjective::Minimum, SubsystemBoundKind::Upper)
            | (ProbabilityObjective::Maximum, SubsystemBoundKind::Lower) => true,
            (ProbabilityObjective::Minimum, SubsystemBoundKind::Lower)
            | (ProbabilityObjective::Maximum, SubsystemBoundKind::Upper) => false,
            _ => return Err(ProbabilityDocumentError::Unsupported),
        };
        return Ok(BoundMembers {
            ranking: existential,
            policy: existential,
        });
    }
    Ok(BoundMembers {
        ranking: match side {
            SubsystemBoundKind::Lower => !base.reward,
            SubsystemBoundKind::Upper => base.reward,
        },
        policy: true,
    })
}

/// A finite-horizon measure document as the `side` document, with the
/// members it keeps: a `lower` ranks the states it names alone, an `upper`
/// carries no ranking.
pub(crate) fn measure_side(
    document: &MeasureProbabilityDocument,
    side: SubsystemBoundKind,
) -> (MeasureProbabilityDocument, BoundMembers) {
    let mut document = document.clone();
    match side {
        SubsystemBoundKind::Lower => {
            let named = document
                .values
                .iter()
                .map(|row| row.state.clone())
                .collect::<std::collections::BTreeSet<_>>();
            document.ranking.retain(|(state, _)| named.contains(state));
            (document, BOTH)
        }
        SubsystemBoundKind::Upper => {
            document.ranking.clear();
            (
                document,
                BoundMembers {
                    ranking: false,
                    policy: true,
                },
            )
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use ProbabilityObjective::{Maximum, Minimum, Workload};
    use SubsystemBoundKind::{Lower, Upper};

    fn base(fair: bool, reward: bool, optimization: ProbabilityObjective) -> Base {
        Base {
            timed: false,
            fair,
            reward,
            optimization,
        }
    }

    const RANKING: BoundMembers = BoundMembers {
        ranking: true,
        policy: true,
    };
    const NO_RANKING: BoundMembers = BoundMembers {
        ranking: false,
        policy: true,
    };
    const NEITHER: BoundMembers = BoundMembers {
        ranking: false,
        policy: false,
    };

    /// The rows of FR-1042's "Conditions" table, written from its text.
    #[trace("FR-1042-AC-2", "FR-1042-AC-4", "FR-1042-AC-9")]
    #[test]
    fn each_base_keeps_the_members_the_conditions_table_names() {
        let rows = [
            (base(false, false, Workload), Lower, RANKING),
            (base(false, false, Workload), Upper, NO_RANKING),
            (base(false, false, Minimum), Lower, RANKING),
            (base(false, false, Minimum), Upper, NO_RANKING),
            (base(false, false, Maximum), Lower, RANKING),
            (base(false, false, Maximum), Upper, NO_RANKING),
            (base(false, true, Minimum), Lower, NO_RANKING),
            (base(false, true, Minimum), Upper, RANKING),
            (base(false, true, Maximum), Lower, NO_RANKING),
            (base(false, true, Maximum), Upper, RANKING),
            (base(true, false, Minimum), Lower, NEITHER),
            (base(true, false, Minimum), Upper, RANKING),
            (base(true, false, Maximum), Lower, RANKING),
            (base(true, false, Maximum), Upper, NEITHER),
        ];
        for (base, side, expected) in rows {
            assert_eq!(
                members(base, side).expect("the declared proof profile is admitted"),
                expected
            );
        }
        let timed = Base {
            timed: true,
            ..base(false, false, Minimum)
        };
        assert_eq!(
            members(timed, Upper).expect("the declared timed proof profile is admitted"),
            RANKING
        );
        assert!(matches!(
            members(base(true, false, Workload), Lower),
            Err(ProbabilityDocumentError::Unsupported)
        ));
    }
}
