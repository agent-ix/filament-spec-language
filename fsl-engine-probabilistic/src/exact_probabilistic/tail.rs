// SPDX-License-Identifier: AGPL-3.0-or-later
//! The tail value of a plain deadline monitor's tail-entry state (FR-196
//! "Idle tail of a plain deadline monitor", FR-196-AC-22).
//!
//! The value is a function of the key alone: the monitor kind and phase, the
//! deadline clock's place (is the window `[0, D]` still reachable, `z <= D`),
//! `q`'s letter, and the side the claim's bound makes the scheduler take. The
//! checker computes the same table itself and shares no code with this
//! function (FR-921).

use filament_checked::model::probabilistic::Bound;
use ix_trace_rs::implements;

use super::{DeadlineKind, DeadlinePhase};

/// Whether the scheduler wants acceptance: the claim's bound reads the
/// maximum (`<= c`), not the minimum (`>= c`) (design 6b, the table's
/// objective column).
pub(super) fn maximises(bound: &Bound) -> bool {
    matches!(bound, Bound::AtMost(_))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WindowReachability {
    Reachable,
    Unreachable,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum BodyValue {
    Holds,
    Fails,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Objective {
    Maximise,
    Minimise,
}

/// Whether the tail-entry state of `kind`, read under `phase`, accepts.
///
/// For `until`, `A` holding at every earlier position is carried by `phase`
/// (a pending monitor has read `A` true so far), so there is no `A` argument.
///
/// `window_reachable` is `z <= D` at `q`; `body_holds` is the monitor's body
/// (`B`) at `q`'s letter; `maximise` is true when the scheduler wants
/// acceptance (a maximum) and false when it wants rejection (a minimum).
#[implements("FR-196-AC-22")]
pub(super) fn plain_deadline_tail_accepts(
    kind: DeadlineKind,
    phase: DeadlinePhase,
    window: WindowReachability,
    body: BodyValue,
    objective: Objective,
) -> bool {
    match phase {
        DeadlinePhase::Accept => true,
        DeadlinePhase::Reject => false,
        DeadlinePhase::Pending => match kind {
            // The scheduler may place no stutter in the window, so a minimum
            // always rejects; a maximum accepts only when a stutter can land
            // and `q`'s letter satisfies the body.
            DeadlineKind::Eventually | DeadlineKind::Until => {
                objective == Objective::Maximise
                    && body == BodyValue::Holds
                    && window == WindowReachability::Reachable
            }
            // The scheduler may place no stutter, so a maximum always
            // accepts; a minimum rejects only when a stutter can land and
            // `q`'s letter violates the body.
            DeadlineKind::Always => {
                objective == Objective::Maximise
                    || body == BodyValue::Holds
                    || window == WindowReachability::Unreachable
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    /// The objective column of the FR-196 tail table: `<= c` maximises and
    /// `>= c` minimises, for every monitor kind.
    #[trace("FR-196-AC-22")]
    #[test]
    fn the_bound_side_maps_to_the_table_objective() {
        use filament_exact::{Integer, Rational};
        let item = super::super::item::fixture::item();
        // A kernel rational has no clone: each bound takes its own.
        let half = || {
            item.kernel(Rational::from_parts(
                &Integer::from(1_i64),
                &Integer::from(2_i64),
                item.bounds(),
                item.storage(),
            ))
            .expect("nonzero")
        };
        for _kind in [
            DeadlineKind::Eventually,
            DeadlineKind::Always,
            DeadlineKind::Until,
        ] {
            assert!(maximises(&Bound::AtMost(half())));
            assert!(!maximises(&Bound::AtLeast(half())));
        }
    }

    /// FR-196's table, one row per case: kind, side, `z <= D`, `B` at `q`,
    /// the hand value. Three kinds, two sides, two window places, two letters.
    #[trace("FR-196-AC-22")]
    #[test]
    fn plain_deadline_tail_value_table_matches_the_hand_rows() {
        use DeadlineKind::{Always, Eventually, Until};
        // (kind, maximum, window reachable, B holds, value)
        let rows: [(DeadlineKind, bool, bool, bool, bool); 24] = [
            (Eventually, true, true, true, true),
            (Eventually, true, true, false, false),
            (Eventually, true, false, true, false),
            (Eventually, true, false, false, false),
            (Eventually, false, true, true, false),
            (Eventually, false, true, false, false),
            (Eventually, false, false, true, false),
            (Eventually, false, false, false, false),
            (Until, true, true, true, true),
            (Until, true, true, false, false),
            (Until, true, false, true, false),
            (Until, true, false, false, false),
            (Until, false, true, true, false),
            (Until, false, true, false, false),
            (Until, false, false, true, false),
            (Until, false, false, false, false),
            (Always, true, true, true, true),
            (Always, true, true, false, true),
            (Always, true, false, true, true),
            (Always, true, false, false, true),
            (Always, false, true, true, true),
            (Always, false, true, false, false),
            (Always, false, false, true, true),
            (Always, false, false, false, true),
        ];
        for (kind, maximise, window, body, value) in rows {
            assert_eq!(
                plain_deadline_tail_accepts(
                    kind,
                    DeadlinePhase::Pending,
                    if window {
                        WindowReachability::Reachable
                    } else {
                        WindowReachability::Unreachable
                    },
                    if body {
                        BodyValue::Holds
                    } else {
                        BodyValue::Fails
                    },
                    if maximise {
                        Objective::Maximise
                    } else {
                        Objective::Minimise
                    },
                ),
                value,
                "{kind:?} maximise={maximise} window={window} body={body}"
            );
        }
    }

    /// A decided monitor keeps its verdict whatever the tail could do.
    #[trace("FR-196-AC-22")]
    #[test]
    fn a_decided_monitor_keeps_its_verdict_in_the_tail() {
        for kind in [
            DeadlineKind::Eventually,
            DeadlineKind::Until,
            DeadlineKind::Always,
        ] {
            for maximise in [true, false] {
                for window in [true, false] {
                    for body in [true, false] {
                        assert!(plain_deadline_tail_accepts(
                            kind,
                            DeadlinePhase::Accept,
                            if window {
                                WindowReachability::Reachable
                            } else {
                                WindowReachability::Unreachable
                            },
                            if body {
                                BodyValue::Holds
                            } else {
                                BodyValue::Fails
                            },
                            if maximise {
                                Objective::Maximise
                            } else {
                                Objective::Minimise
                            }
                        ));
                        assert!(!plain_deadline_tail_accepts(
                            kind,
                            DeadlinePhase::Reject,
                            if window {
                                WindowReachability::Reachable
                            } else {
                                WindowReachability::Unreachable
                            },
                            if body {
                                BodyValue::Holds
                            } else {
                                BodyValue::Fails
                            },
                            if maximise {
                                Objective::Maximise
                            } else {
                                Objective::Minimise
                            }
                        ));
                    }
                }
            }
        }
    }
}
