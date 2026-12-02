// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-038 RL-7: the route admission table, declared once.
//!
//! The table is data: its rows and the names of the conditions each row
//! tests, as FSpec FR-421 "Closed and strict conditions" and ADR-038's table
//! give them. EN-5 and EN-5's certificate checker both read it, and EN-1
//! reads its own rows. Nothing here reads a model, a claim or a state: each
//! side establishes every condition with its own code and then looks the
//! row up, so a wrong condition on one side is caught by the other and a
//! wrong row is a specification defect. The one exception is
//! [`workload_mean_time`], read from the claim shape by both sides.

use filament_checked::model::probabilistic::{CheckedProbabilisticClaim, ProbForm, ProbScheduler};
use ix_trace_rs::implements;

/// Whether `claim` is an expected elapsed time under a workload. Both sides
/// read this profile fact through one function; it grants no route exemption.
#[implements("FR-204-AC-24")]
pub fn workload_mean_time(claim: &CheckedProbabilisticClaim) -> bool {
    matches!(claim.form(), ProbForm::MeanTime { .. })
        && matches!(claim.scheduler(), ProbScheduler::Workload(_))
}

/// How a subject's delays are given.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DelayClass {
    /// Every delay is given by a `discrete` distribution.
    Given,
    /// No delay is given.
    Free,
    /// Some delays are given and others are not.
    Mixed,
}

/// The claim forms the table names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClaimForm {
    /// Reachability or until over state predicates, or its `always` dual.
    Reachability,
    /// `expected accumulate ... until`.
    ExpectedAccumulate,
    /// A step-bounded or long-run measure that reads only the sequence of
    /// discrete steps.
    DiscreteStepMeasure,
    /// `expected elapsed until holds(B)`.
    ExpectedElapsed,
    /// `eventually[0, D]`, `until[0, D]` over state predicates, or the
    /// `always[0, D]` complement.
    DeadlineEvent,
    /// A `steps` or `accumulate` measure within a time horizon, or a
    /// `fraction` over `[0, h]` `weighted by R`, `R` reading no clock.
    TimeHorizonMeasure,
    /// `M <= c` of an elapsed measure.
    ElapsedAtMost,
    /// A `weighted by delay` fraction.
    DelayWeightedFraction,
    /// Any other bounded-window or temporal formula.
    OtherFormula,
    /// A Boolean combination (`and`, `or`) of timed windows and state
    /// predicates, read the same way (QSL-3693), or a timed `eventually` or
    /// `always` whose operand is a timed `eventually` or `always`, nested to any
    /// depth over one state predicate, such as
    /// `always[0, 0] eventually[2, 2] P` or `always[0, 4] always[2, 2] P`. No
    /// table row admits it on digital clocks; the region process reads it
    /// with FR-196's window monitor (QSL-3324).
    NestedWindow,
    /// One `eventually`, `until` or `always` over state predicates whose timed
    /// window does not open at zero, such as `always[2 ms, 3 ms] P`. No table
    /// row admits it on digital clocks; the region process reads it
    /// (QSL-3495 6.4).
    SingleWindow,
    /// An unweighted fraction over a time window.
    UnweightedTimeFraction,
    /// Any other `elapsed` form.
    OtherElapsed,
}

/// Where the claim is read from.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReadFrom {
    /// `on origin`; for an elapsed measure, its first position is position 0
    /// on every run.
    Origin,
    /// `on each`; for an elapsed measure, its first position can follow
    /// position 0.
    Later,
}

/// The conditions one claim over one subject is looked up with. A side
/// fills every member from its own reading of the checked subject and claim.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RouteConditions {
    /// Every clock constraint and every timed interval of the claim, `M < c`
    /// included, is non-strict. No constraint compares two clocks.
    pub closed: bool,
    /// The subject's delay class.
    pub delays: DelayClass,
    /// Whether the claim states a fairness set.
    pub fairness: bool,
    /// The claim form.
    pub form: ClaimForm,
    /// The position the claim is read from.
    pub read_from: ReadFrom,
    /// Whether the value the item takes is the maximum of the probability of
    /// the reach, until or deadline event, which is the minimum of the
    /// matching `always`: a `<=` bound on `eventually` or `until`, or a `>=`
    /// bound on `always`.
    pub takes_event_maximum: bool,
    /// Whether the claim is an expected elapsed time under a workload
    /// ([`workload_mean_time`]). This profile fact does not exempt a mixed
    /// subject from the region route, including a claim of an infinite value.
    pub workload_mean_time: bool,
    /// Whether the claim runs under a workload scheduler. Each side reads it
    /// from the claim's own scheduler.
    pub workload: bool,
    /// This elapsed form is a quantile, rather than a probability event
    /// comparison. The exact elapsed quotient's capability is claim-specific.
    pub elapsed_quantile: bool,
}

/// What a row admits for a `free` subject.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FreeSubject {
    /// No `free` subject.
    Never,
    /// A `free` subject with no reachable time-lock.
    NoTimeLock,
    /// A `free` subject with no reachable time-lock, and with one for the
    /// maximum of the event alone.
    MaximumUnderTimeLock,
}

/// One row of EN-5's digital admission: the forms it covers at the positions
/// it covers them from. Every row admits a `given` subject and a `free` one
/// as `free` states; every row needs a closed subject and no fairness set.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct AdmissionRow {
    /// The claim forms.
    pub forms: &'static [ClaimForm],
    /// The positions.
    pub read_from: &'static [ReadFrom],
    /// What the row admits for a `free` subject.
    pub free: FreeSubject,
}

const ANY_POSITION: &[ReadFrom] = &[ReadFrom::Origin, ReadFrom::Later];

/// FSpec FR-421 "Closed and strict conditions", EN-5's digital rows.
pub const EN5_DIGITAL: &[AdmissionRow] = &[
    AdmissionRow {
        forms: &[ClaimForm::Reachability],
        read_from: ANY_POSITION,
        free: FreeSubject::MaximumUnderTimeLock,
    },
    AdmissionRow {
        forms: &[
            ClaimForm::ExpectedAccumulate,
            ClaimForm::DiscreteStepMeasure,
            ClaimForm::ExpectedElapsed,
        ],
        read_from: ANY_POSITION,
        free: FreeSubject::NoTimeLock,
    },
    AdmissionRow {
        forms: &[ClaimForm::DeadlineEvent],
        read_from: &[ReadFrom::Origin],
        free: FreeSubject::MaximumUnderTimeLock,
    },
    AdmissionRow {
        forms: &[ClaimForm::TimeHorizonMeasure, ClaimForm::ElapsedAtMost],
        read_from: &[ReadFrom::Origin],
        free: FreeSubject::NoTimeLock,
    },
    AdmissionRow {
        forms: &[
            ClaimForm::DeadlineEvent,
            ClaimForm::TimeHorizonMeasure,
            ClaimForm::ElapsedAtMost,
        ],
        read_from: &[ReadFrom::Later],
        free: FreeSubject::Never,
    },
    AdmissionRow {
        forms: &[ClaimForm::DelayWeightedFraction],
        read_from: ANY_POSITION,
        free: FreeSubject::Never,
    },
];

/// Why a claim leaves digital clocks.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum RegionCause {
    /// A strict constraint or interval.
    Strict,
    /// Some delays are given and others are not.
    MixedDelays,
    /// The claim states a fairness set.
    Fairness,
    /// A time-lock is reachable in a `free` subject, or its absence is not
    /// established, and the form needs it absent.
    TimeLock,
    /// A `free` subject read from a later position.
    LaterPosition,
    /// A bounded-window or temporal formula other than a deadline event.
    OtherFormula,
    /// One timed window over state predicates that does not open at zero
    /// ([`ClaimForm::SingleWindow`]).
    SingleWindow,
    /// A timed window nested under another, or an `and`/`or` combination of
    /// bounded windows ([`ClaimForm::NestedWindow`]).
    NestedWindow,
    /// An unweighted fraction over a time window.
    UnweightedTimeFraction,
    /// A `weighted by delay` fraction over a `free` subject.
    DelayWeightedFraction,
    /// An `elapsed` form other than `M <= c`.
    OtherElapsed,
}

impl RegionCause {
    /// The name a result states the cause by.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Strict => "strict-constraint",
            Self::MixedDelays => "mixed-delays",
            Self::Fairness => "fairness",
            Self::TimeLock => "time-lock",
            Self::LaterPosition => "later-position",
            Self::OtherFormula => "other-formula",
            Self::SingleWindow => "single-window",
            Self::NestedWindow => "nested-window",
            Self::UnweightedTimeFraction => "unweighted-time-fraction",
            Self::DelayWeightedFraction => "delay-weighted-fraction",
            Self::OtherElapsed => "other-elapsed",
        }
    }
}

/// What the table says of one set of conditions.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Admission {
    /// Digital clocks decide the claim.
    Digital,
    /// Digital clocks decide it only where no time-lock is reachable over the
    /// subject's dense runs; the caller establishes that and otherwise reads
    /// [`RegionCause::TimeLock`].
    DigitalIfNoTimeLock,
    /// Clock regions decide it.
    Region(RegionCause),
}

/// The strict claims whose second cause the grid walk decides, each with the
/// dense-oracle rows that pin its verdict (FR-922 interim, QSL-3495). A strict
/// claim with any other second cause takes that cause's outcome.
/// A plain deadline event is not served by this walk: it takes the region
/// product (`Region(Strict)` routes it to the producer, QSL-3495 6.3), so the
/// walk stands only for the other forms.
/// Its rows that name a deadline claim now run on the region product.
pub const STRICT_GRID_WALK: [(RegionCause, &[&str]); 4] = [
    (
        RegionCause::TimeLock,
        &[
            "row_3444_two_clock_regions_bounded_minimum_routes",
            "a_delay_reaches_the_region_between_two_clocks_integer_crossings",
        ],
    ),
    (
        RegionCause::OtherFormula,
        &[
            "row_3468_time_lock_strict_routes",
            "a_region_delay_instant_is_not_a_predicate_position",
        ],
    ),
    // One window not opening at zero keeps the walk it had as `OtherFormula`
    // when strict; closed, it is built only where `region_built` says.
    (
        RegionCause::SingleWindow,
        &["a_strict_single_window_keeps_the_grid_walk"],
    ),
    (
        RegionCause::OtherElapsed,
        &[
            "elapsed_quantile_altered_upper_value_is_rejected",
            "elapsed_quantile_at_least_is_certified_over_regions",
            "elapsed_quantile_tight_search_refutes",
        ],
    ),
];

/// The row of [`EN5_DIGITAL`] that admits `conditions`, or why none does.
/// A strict claim takes the grid walk when strictness is its only cause or
/// its second cause is one of [`STRICT_GRID_WALK`]; any other second cause
/// takes its own outcome.
#[implements("FSpec-FR-421-AC-8", "FR-921-AC-5")]
pub fn en5_admission(conditions: RouteConditions) -> Admission {
    let open = closed_admission(conditions);
    if conditions.closed {
        return open;
    }
    let walks = |cause| {
        STRICT_GRID_WALK
            .iter()
            .any(|(covered, _)| *covered == cause)
    };
    match open {
        Admission::Digital => Admission::Region(RegionCause::Strict),
        Admission::DigitalIfNoTimeLock if walks(RegionCause::TimeLock) => {
            Admission::Region(RegionCause::Strict)
        }
        Admission::DigitalIfNoTimeLock => open,
        Admission::Region(cause) if walks(cause) => Admission::Region(RegionCause::Strict),
        Admission::Region(_) => open,
    }
}

/// [`en5_admission`] of the claim read as closed.
#[implements("FR-204-AC-24")]
#[implements("FR-877-AC-7", "FR-877-AC-10")]
fn closed_admission(conditions: RouteConditions) -> Admission {
    let RouteConditions {
        closed: _,
        delays,
        fairness,
        form,
        read_from,
        takes_event_maximum,
        workload_mean_time: _,
        workload: _,
        elapsed_quantile: _,
    } = conditions;
    if delays == DelayClass::Mixed {
        return Admission::Region(RegionCause::MixedDelays);
    }
    if fairness {
        return Admission::Region(RegionCause::Fairness);
    }
    let row = EN5_DIGITAL
        .iter()
        .find(|row| row.forms.contains(&form) && row.read_from.contains(&read_from));
    let Some(row) = row else {
        return Admission::Region(match form {
            ClaimForm::UnweightedTimeFraction => RegionCause::UnweightedTimeFraction,
            ClaimForm::OtherElapsed => RegionCause::OtherElapsed,
            ClaimForm::SingleWindow => RegionCause::SingleWindow,
            ClaimForm::NestedWindow => RegionCause::NestedWindow,
            ClaimForm::OtherFormula
            | ClaimForm::Reachability
            | ClaimForm::ExpectedAccumulate
            | ClaimForm::DiscreteStepMeasure
            | ClaimForm::ExpectedElapsed
            | ClaimForm::DeadlineEvent
            | ClaimForm::TimeHorizonMeasure
            | ClaimForm::ElapsedAtMost
            | ClaimForm::DelayWeightedFraction => RegionCause::OtherFormula,
        });
    };
    if delays == DelayClass::Given {
        return Admission::Digital;
    }
    match row.free {
        FreeSubject::Never => Admission::Region(if form == ClaimForm::DelayWeightedFraction {
            RegionCause::DelayWeightedFraction
        } else {
            RegionCause::LaterPosition
        }),
        FreeSubject::MaximumUnderTimeLock if takes_event_maximum => Admission::Digital,
        FreeSubject::NoTimeLock | FreeSubject::MaximumUnderTimeLock => {
            Admission::DigitalIfNoTimeLock
        }
    }
}

/// What EN-5 and its checker do with one claim once the table and the
/// time-lock fact are read.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RouteChoice {
    /// Digital clocks build and certify the claim.
    Digital,
    /// The region process builds and certifies the claim.
    Region,
    /// The cause takes the claim off digital clocks and the region process
    /// does not build it yet.
    NotBuilt(RegionCause),
}

/// Whether the region process builds the claim `conditions` describes, which
/// `cause` sends to it. This declares capabilities; producer and checker
/// separately construct and validate their products. A strict claim is built
/// for every form it has a route for (the grid walk). A reachable time-lock is
/// built for the deadline event, and a single window not opening at zero over
/// free or given delays. A nested window (FR-196's window monitor, QSL-3324) is
/// built over free or given delays. An `and`/`or` combination of bounded
/// windows (QSL-3693) is built only over free delays. A workload window is
/// built over free delays (a single or nested window), and over given delays
/// only when it is a single window. Free-delay elapsed
/// quantiles use the symbolic region quotient, including later activation and
/// source time-locks. Workload and fairness capabilities remain distinct. A
/// claim named and not built stays `incomplete`.
/// Mixed-delay regions build reward-free reachability, deadline and window
/// formulas and elapsed quantiles. Expected elapsed and reward measures, and
/// fairness sets, keep their typed unavailable-region outcome.
#[implements("FR-877-AC-7", "FR-877-AC-10", "FR-877-AC-15")]
#[implements("FR-204-AC-21")]
#[implements("FR-204-AC-47")]
#[implements("FR-204-AC-9", "FR-204-AC-10", "FR-204-AC-11")]
#[implements("FR-877-AC-20", "FR-877-AC-21")]
pub const fn region_built(cause: RegionCause, conditions: RouteConditions) -> bool {
    match cause {
        RegionCause::Strict => true,
        RegionCause::TimeLock => {
            (matches!(conditions.form, ClaimForm::DeadlineEvent) && !conditions.workload)
                || (conditions.elapsed_quantile
                    && matches!(
                        conditions.form,
                        ClaimForm::ElapsedAtMost | ClaimForm::OtherElapsed
                    )
                    && matches!(conditions.delays, DelayClass::Free)
                    && !conditions.fairness)
        }
        RegionCause::SingleWindow => {
            matches!(conditions.delays, DelayClass::Given | DelayClass::Free)
        }
        RegionCause::NestedWindow => {
            matches!(conditions.delays, DelayClass::Free)
                || (matches!(conditions.delays, DelayClass::Given) && !conditions.workload)
        }
        RegionCause::LaterPosition | RegionCause::OtherElapsed => {
            conditions.elapsed_quantile
                && matches!(
                    conditions.form,
                    ClaimForm::ElapsedAtMost | ClaimForm::OtherElapsed
                )
                && matches!(conditions.delays, DelayClass::Free)
                && !conditions.fairness
        }
        RegionCause::MixedDelays => {
            !conditions.fairness
                && (matches!(
                    conditions.form,
                    ClaimForm::Reachability
                        | ClaimForm::DeadlineEvent
                        | ClaimForm::SingleWindow
                        | ClaimForm::NestedWindow
                ) || conditions.elapsed_quantile
                    && matches!(
                        conditions.form,
                        ClaimForm::ElapsedAtMost | ClaimForm::OtherElapsed
                    ))
        }
        RegionCause::Fairness
        | RegionCause::OtherFormula
        | RegionCause::UnweightedTimeFraction
        | RegionCause::DelayWeightedFraction => false,
    }
}

/// The route of a claim: [`en5_admission`] of `conditions`, with
/// `time_lock_reachable` read only where the table asks for it, and the
/// cause read as [`region_built`]. A reachable time-lock, or one not
/// established absent, reads [`RegionCause::TimeLock`]. EN-5 and its
/// checker each supply the fact from their own search and map the result to
/// their own outcome.
///
/// # Errors
///
/// The error of `time_lock_reachable`.
#[implements("FSpec-FR-421-AC-8", "FR-921-AC-5")]
pub fn en5_route<E>(
    conditions: RouteConditions,
    time_lock_reachable: impl FnOnce() -> Result<bool, E>,
) -> Result<RouteChoice, E> {
    let cause = match en5_admission(conditions) {
        Admission::Digital => return Ok(RouteChoice::Digital),
        Admission::DigitalIfNoTimeLock => {
            if !time_lock_reachable()? {
                return Ok(RouteChoice::Digital);
            }
            RegionCause::TimeLock
        }
        Admission::Region(cause) => cause,
    };
    Ok(if region_built(cause, conditions) {
        RouteChoice::Region
    } else {
        RouteChoice::NotBuilt(cause)
    })
}

/// The items of EN-1's `digital-clocks` method the table names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SearchItem {
    /// A temporal claim that is digitisable by FSL FR-243 (a) to (f).
    DigitisableTemporalClaim,
    /// `possible`: location reachability.
    Possible,
    /// Deadlock freedom.
    DeadlockFreedom,
    /// `always possible`.
    AlwaysPossible,
    /// `unique path`.
    UniquePath,
}

/// ADR-038's EN-1 rows: what `digital-clocks` admits over a closed subject.
pub const EN1_DIGITAL: &[SearchItem] = &[
    SearchItem::DigitisableTemporalClaim,
    SearchItem::Possible,
    SearchItem::DeadlockFreedom,
];

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    use Admission::{Digital, DigitalIfNoTimeLock, Region};
    use ClaimForm as F;
    use ReadFrom::{Later, Origin};

    fn closed(delays: DelayClass, form: ClaimForm, read_from: ReadFrom) -> RouteConditions {
        RouteConditions {
            closed: true,
            delays,
            fairness: false,
            form,
            read_from,
            takes_event_maximum: false,
            workload_mean_time: false,
            workload: false,
            elapsed_quantile: false,
        }
    }

    /// Each row of FSpec FR-421's table, written out by form and position:
    /// what a given subject gets, what a free one gets for the value that is
    /// not the event's maximum, and what it gets for the maximum.
    #[trace("FSpec-FR-421-AC-8")]
    #[test]
    fn every_row_gives_its_hand_route() {
        let later = Region(RegionCause::LaterPosition);
        let other = Region(RegionCause::OtherFormula);
        let single = Region(RegionCause::SingleWindow);
        let nested = Region(RegionCause::NestedWindow);
        let fraction = Region(RegionCause::UnweightedTimeFraction);
        let elapsed = Region(RegionCause::OtherElapsed);
        let weighted = Region(RegionCause::DelayWeightedFraction);
        let rows = [
            (
                F::Reachability,
                Origin,
                Digital,
                DigitalIfNoTimeLock,
                Digital,
            ),
            (
                F::Reachability,
                Later,
                Digital,
                DigitalIfNoTimeLock,
                Digital,
            ),
            (
                F::ExpectedAccumulate,
                Origin,
                Digital,
                DigitalIfNoTimeLock,
                DigitalIfNoTimeLock,
            ),
            (
                F::DiscreteStepMeasure,
                Later,
                Digital,
                DigitalIfNoTimeLock,
                DigitalIfNoTimeLock,
            ),
            (
                F::ExpectedElapsed,
                Origin,
                Digital,
                DigitalIfNoTimeLock,
                DigitalIfNoTimeLock,
            ),
            (
                F::DeadlineEvent,
                Origin,
                Digital,
                DigitalIfNoTimeLock,
                Digital,
            ),
            (F::DeadlineEvent, Later, Digital, later, later),
            (
                F::TimeHorizonMeasure,
                Origin,
                Digital,
                DigitalIfNoTimeLock,
                DigitalIfNoTimeLock,
            ),
            (F::TimeHorizonMeasure, Later, Digital, later, later),
            (
                F::ElapsedAtMost,
                Origin,
                Digital,
                DigitalIfNoTimeLock,
                DigitalIfNoTimeLock,
            ),
            (F::ElapsedAtMost, Later, Digital, later, later),
            (
                F::DelayWeightedFraction,
                Origin,
                Digital,
                weighted,
                weighted,
            ),
            (F::DelayWeightedFraction, Later, Digital, weighted, weighted),
            (F::OtherFormula, Origin, other, other, other),
            (F::NestedWindow, Origin, nested, nested, nested),
            (F::SingleWindow, Origin, single, single, single),
            (F::SingleWindow, Later, single, single, single),
            (
                F::UnweightedTimeFraction,
                Origin,
                fraction,
                fraction,
                fraction,
            ),
            (F::OtherElapsed, Origin, elapsed, elapsed, elapsed),
        ];
        for (form, from, given, free, maximum) in rows {
            let given_case = closed(DelayClass::Given, form, from);
            assert_eq!(en5_admission(given_case), given, "given {form:?} {from:?}");
            let free_case = closed(DelayClass::Free, form, from);
            assert_eq!(en5_admission(free_case), free, "free {form:?} {from:?}");
            let top = RouteConditions {
                takes_event_maximum: true,
                workload_mean_time: false,
                ..free_case
            };
            assert_eq!(en5_admission(top), maximum, "maximum {form:?} {from:?}");
        }
    }

    /// A strict claim takes the grid walk when strictness is its only cause or
    /// its second cause is one a green oracle row pins ([`STRICT_GRID_WALK`]:
    /// a time-lock, another formula, another elapsed measure). Every other
    /// second cause (mixed delays, fairness, an unweighted fraction, a delay
    /// weight, a later position) takes its own outcome.
    #[trace(
        "FSpec-FR-421-AC-10",
        "FSpec-FR-421-AC-13",
        "FR-921-AC-5",
        "FR-204-AC-21"
    )]
    #[test]
    fn strictness_is_read_after_every_other_cause() {
        let strict = |conditions: RouteConditions| RouteConditions {
            closed: false,
            ..conditions
        };
        assert_eq!(
            en5_admission(strict(closed(DelayClass::Given, F::DeadlineEvent, Origin))),
            Region(RegionCause::Strict)
        );
        assert_eq!(
            en5_admission(strict(closed(DelayClass::Free, F::Reachability, Origin))),
            Region(RegionCause::Strict)
        );
        assert_eq!(
            en5_admission(strict(closed(DelayClass::Mixed, F::Reachability, Origin))),
            Region(RegionCause::MixedDelays)
        );
        for delays in [DelayClass::Given, DelayClass::Free] {
            assert_eq!(
                en5_admission(strict(RouteConditions {
                    fairness: true,
                    ..closed(delays, F::Reachability, Origin)
                })),
                Region(RegionCause::Fairness)
            );
        }
        assert_eq!(
            en5_admission(strict(closed(
                DelayClass::Given,
                F::UnweightedTimeFraction,
                Origin
            ))),
            Region(RegionCause::UnweightedTimeFraction)
        );
        // The causes a green oracle row pins take the grid walk.
        for (cause, form) in [
            (RegionCause::OtherFormula, F::OtherFormula),
            (RegionCause::OtherElapsed, F::OtherElapsed),
        ] {
            assert!(STRICT_GRID_WALK
                .iter()
                .any(|(covered, _)| *covered == cause));
            assert_eq!(
                en5_admission(strict(closed(DelayClass::Given, form, Origin))),
                Region(RegionCause::Strict)
            );
        }
        // QSL-3324 / QSL-3845: a nested window is not a grid-walk form. Its
        // region monitor is built for every scheduler over free or given
        // delays, while nested workload cases remain out.
        for delays in [DelayClass::Given, DelayClass::Free] {
            assert_eq!(
                en5_admission(strict(closed(delays, F::NestedWindow, Origin))),
                Region(RegionCause::NestedWindow)
            );
        }
        let never = || -> Result<bool, ()> { Ok(false) };
        for delays in [DelayClass::Free, DelayClass::Given] {
            assert_eq!(
                en5_route(closed(delays, F::NestedWindow, Origin), never),
                Ok(RouteChoice::Region)
            );
        }
        let workload_nested = |delays| RouteConditions {
            workload: true,
            ..closed(delays, F::NestedWindow, Origin)
        };
        assert_eq!(
            en5_route(workload_nested(DelayClass::Free), never),
            Ok(RouteChoice::Region)
        );
        assert_eq!(
            en5_route(workload_nested(DelayClass::Given), never),
            Ok(RouteChoice::NotBuilt(RegionCause::NestedWindow))
        );
        assert_eq!(
            en5_route(closed(DelayClass::Given, F::SingleWindow, Origin), never),
            Ok(RouteChoice::Region)
        );
        assert_eq!(
            en5_route(closed(DelayClass::Mixed, F::NestedWindow, Origin), never),
            Ok(RouteChoice::Region)
        );
        assert_eq!(
            en5_admission(strict(closed(
                DelayClass::Free,
                F::DelayWeightedFraction,
                Origin
            ))),
            Region(RegionCause::DelayWeightedFraction)
        );
        assert_eq!(
            en5_admission(strict(closed(DelayClass::Free, F::DeadlineEvent, Later))),
            Region(RegionCause::LaterPosition)
        );
    }

    /// A strict plain deadline event reads `Region(Strict)` under either delay
    /// class, the route the producer serves, and never a grid-walk second
    /// cause (QSL-3495 6.3).
    #[trace("FSpec-FR-421-AC-10")]
    #[test]
    fn a_strict_deadline_event_reads_the_region_route() {
        for delays in [DelayClass::Given, DelayClass::Free] {
            let strict = RouteConditions {
                closed: false,
                ..closed(delays, F::DeadlineEvent, Origin)
            };
            assert_eq!(en5_admission(strict), Region(RegionCause::Strict));
        }
    }

    /// One window not opening at zero, by hand from the table: closed, no row
    /// admits it, so the cause is `SingleWindow`, built over free or given
    /// delays under either scheduler; strict,
    /// `STRICT_GRID_WALK` reads `Region(Strict)` under either delay class.
    #[trace("FSpec-FR-421-AC-8", "FSpec-FR-421-AC-10", "FR-204-AC-47")]
    #[test]
    fn a_single_window_is_built_over_free_delays_and_strict_keeps_the_grid_walk() {
        let never = || -> Result<bool, ()> { Ok(false) };
        let window = |delays| closed(delays, F::SingleWindow, Origin);
        assert_eq!(
            en5_route(window(DelayClass::Free), never),
            Ok(RouteChoice::Region)
        );
        assert_eq!(
            en5_route(window(DelayClass::Given), never),
            Ok(RouteChoice::Region)
        );
        assert_eq!(
            en5_route(
                RouteConditions {
                    workload: true,
                    ..window(DelayClass::Given)
                },
                never
            ),
            Ok(RouteChoice::Region)
        );
        assert_eq!(
            en5_route(
                RouteConditions {
                    workload: true,
                    ..window(DelayClass::Free)
                },
                never
            ),
            Ok(RouteChoice::Region)
        );
        for delays in [DelayClass::Given, DelayClass::Free] {
            let strict = RouteConditions {
                closed: false,
                ..window(delays)
            };
            assert_eq!(en5_admission(strict), Region(RegionCause::Strict));
            assert_eq!(en5_route(strict, never), Ok(RouteChoice::Region));
        }
    }

    /// Closedness, the delay class and fairness leave digital clocks for
    /// every form.
    #[trace("FSpec-FR-421-AC-10", "FSpec-FR-421-AC-13")]
    #[test]
    fn strict_mixed_and_fair_claims_are_not_digital() {
        let deadline = closed(DelayClass::Given, F::DeadlineEvent, Origin);
        assert_eq!(
            en5_admission(RouteConditions {
                closed: false,
                ..deadline
            }),
            Region(RegionCause::Strict)
        );
        assert_eq!(
            en5_admission(closed(DelayClass::Mixed, F::Reachability, Origin)),
            Region(RegionCause::MixedDelays)
        );
        for delays in [DelayClass::Given, DelayClass::Free] {
            assert_eq!(
                en5_admission(RouteConditions {
                    fairness: true,
                    ..closed(delays, F::Reachability, Origin)
                }),
                Region(RegionCause::Fairness)
            );
        }
    }

    /// Every mixed subject requires regions, including workload mean time.
    #[trace("FR-204-AC-24", "FSpec-FR-421-AC-8")]
    #[test]
    fn workload_mean_time_does_not_exempt_a_mixed_subject_from_regions() {
        let mixed = closed(DelayClass::Mixed, F::ExpectedElapsed, Origin);
        // Hand values: the ExpectedElapsed row admits a free subject only
        // without a reachable time-lock.
        assert_eq!(
            en5_admission(RouteConditions {
                workload_mean_time: true,
                ..mixed
            }),
            Region(RegionCause::MixedDelays)
        );
        assert_eq!(en5_admission(mixed), Region(RegionCause::MixedDelays));
        // A finite mixed claim of another form never takes the exemption.
        let reach = closed(DelayClass::Mixed, F::Reachability, Origin);
        assert_eq!(en5_admission(reach), Region(RegionCause::MixedDelays));
        // Fairness still declines it.
        assert_eq!(
            en5_admission(RouteConditions {
                workload_mean_time: true,
                fairness: true,
                ..mixed
            }),
            Region(RegionCause::MixedDelays)
        );
    }

    /// The route reads the time-lock fact only for the rows that ask for it,
    /// and maps each cause by [`region_built`].
    #[trace("FSpec-FR-421-AC-8", "FR-921-AC-5")]
    #[test]
    fn the_route_reads_the_time_lock_only_where_the_table_asks() {
        let never = || -> Result<bool, ()> { panic!("no time-lock fact is read") };
        let given = closed(DelayClass::Given, F::DeadlineEvent, Origin);
        assert_eq!(en5_route(given, never), Ok(RouteChoice::Digital));
        let strict = RouteConditions {
            closed: false,
            ..given
        };
        assert_eq!(en5_route(strict, never), Ok(RouteChoice::Region));
        let mixed = closed(DelayClass::Mixed, F::Reachability, Origin);
        assert_eq!(en5_route(mixed, never), Ok(RouteChoice::Region));
        let free = closed(DelayClass::Free, F::ExpectedElapsed, Origin);
        assert_eq!(
            en5_route(free, || Ok::<_, ()>(false)),
            Ok(RouteChoice::Digital)
        );
        assert_eq!(
            en5_route(free, || Ok::<_, ()>(true)),
            Ok(RouteChoice::NotBuilt(RegionCause::TimeLock))
        );
        assert_eq!(en5_route(free, || Err("stopped")), Err("stopped"));
    }

    /// QSL-3495 6.4: a reachable time-lock is built on regions for the
    /// deadline event (only under no workload), and a single window over free
    /// delays (under either scheduler, QSL-3496). Free elapsed quantiles additionally build later positions
    /// and source locks. Other later forms and unsupported delay policies
    /// retain their named capability boundary.
    #[trace("FR-921-AC-5")]
    #[test]
    fn a_time_lock_and_a_free_single_window_are_built_and_the_rest_are_named() {
        let never = || -> Result<bool, ()> { panic!("no time-lock fact is read") };
        let locked = closed(DelayClass::Free, F::DeadlineEvent, Origin);
        assert_eq!(
            en5_route(locked, || Ok::<_, ()>(true)),
            Ok(RouteChoice::Region)
        );
        assert_eq!(
            en5_route(locked, || Ok::<_, ()>(false)),
            Ok(RouteChoice::Digital)
        );
        let workload = RouteConditions {
            workload: true,
            ..locked
        };
        assert_eq!(
            en5_route(workload, || Ok::<_, ()>(true)),
            Ok(RouteChoice::NotBuilt(RegionCause::TimeLock))
        );
        let later = closed(DelayClass::Free, F::DeadlineEvent, Later);
        assert_eq!(
            en5_route(later, never),
            Ok(RouteChoice::NotBuilt(RegionCause::LaterPosition))
        );
        let elapsed = RouteConditions {
            elapsed_quantile: true,
            ..closed(DelayClass::Free, F::ElapsedAtMost, Later)
        };
        assert_eq!(en5_route(elapsed, never), Ok(RouteChoice::Region));
        assert_eq!(
            en5_route(
                RouteConditions {
                    elapsed_quantile: false,
                    ..elapsed
                },
                never
            ),
            Ok(RouteChoice::NotBuilt(RegionCause::LaterPosition))
        );
        let elapsed_origin = RouteConditions {
            elapsed_quantile: true,
            ..closed(DelayClass::Free, F::ElapsedAtMost, Origin)
        };
        assert_eq!(
            en5_route(elapsed_origin, || Ok::<_, ()>(true)),
            Ok(RouteChoice::Region)
        );
        assert_eq!(
            en5_route(
                RouteConditions {
                    workload: true,
                    ..elapsed
                },
                never
            ),
            Ok(RouteChoice::Region)
        );
        let window = closed(DelayClass::Free, F::SingleWindow, Origin);
        assert_eq!(en5_route(window, never), Ok(RouteChoice::Region));
        assert_eq!(
            en5_route(
                RouteConditions {
                    workload: true,
                    ..window
                },
                never
            ),
            Ok(RouteChoice::Region)
        );
        let given = closed(DelayClass::Given, F::SingleWindow, Origin);
        assert_eq!(en5_route(given, never), Ok(RouteChoice::Region));
        // Strict, a window keeps the grid walk it had.
        let strict = RouteConditions {
            closed: false,
            ..given
        };
        assert_eq!(en5_route(strict, never), Ok(RouteChoice::Region));
        assert_eq!(en5_admission(strict), Region(RegionCause::Strict));
        let reach = closed(DelayClass::Free, F::Reachability, Origin);
        assert_eq!(
            en5_route(reach, || Ok::<_, ()>(true)),
            Ok(RouteChoice::NotBuilt(RegionCause::TimeLock))
        );
        let mixed = closed(DelayClass::Mixed, F::SingleWindow, Origin);
        assert_eq!(en5_route(mixed, never), Ok(RouteChoice::Region));
        let fair = RouteConditions {
            fairness: true,
            ..closed(DelayClass::Given, F::SingleWindow, Origin)
        };
        assert_eq!(
            en5_route(fair, never),
            Ok(RouteChoice::NotBuilt(RegionCause::Fairness))
        );
    }

    #[trace("FR-204-AC-9", "FR-204-AC-37", "FR-877-AC-19")]
    #[test]
    fn mixed_regions_admit_reward_free_formulas_and_elapsed_quantiles_without_fairness() {
        for form in [
            F::Reachability,
            F::DeadlineEvent,
            F::SingleWindow,
            F::NestedWindow,
        ] {
            let conditions = closed(DelayClass::Mixed, form, Origin);
            assert!(region_built(RegionCause::MixedDelays, conditions));
            assert!(!region_built(
                RegionCause::MixedDelays,
                RouteConditions {
                    fairness: true,
                    ..conditions
                }
            ));
        }
        for form in [
            F::ExpectedElapsed,
            F::TimeHorizonMeasure,
            F::ExpectedAccumulate,
            F::DelayWeightedFraction,
        ] {
            assert!(!region_built(
                RegionCause::MixedDelays,
                RouteConditions {
                    elapsed_quantile: true,
                    workload: true,
                    ..closed(DelayClass::Mixed, form, Origin)
                }
            ));
        }
    }

    #[trace("FR-877-AC-20", "FR-877-AC-21")]
    #[test]
    fn mixed_elapsed_admission_requires_the_quantile_form_and_no_fairness() {
        let never = || -> Result<bool, ()> { panic!("mixed admission reads no time-lock fact") };
        for form in [F::ElapsedAtMost, F::OtherElapsed] {
            for workload in [false, true] {
                let conditions = RouteConditions {
                    elapsed_quantile: true,
                    workload,
                    ..closed(DelayClass::Mixed, form, Origin)
                };
                assert!(region_built(RegionCause::MixedDelays, conditions));
                assert_eq!(en5_route(conditions, never), Ok(RouteChoice::Region));
                assert!(!region_built(
                    RegionCause::MixedDelays,
                    RouteConditions {
                        elapsed_quantile: false,
                        ..conditions
                    }
                ));
                assert!(!region_built(
                    RegionCause::MixedDelays,
                    RouteConditions {
                        fairness: true,
                        ..conditions
                    }
                ));
            }
        }
    }

    #[trace("FR-243-AC-5")]
    #[test]
    fn en1_admits_possible_and_deadlock_freedom_only_of_the_state_forms() {
        assert!(EN1_DIGITAL.contains(&SearchItem::Possible));
        assert!(EN1_DIGITAL.contains(&SearchItem::DeadlockFreedom));
        assert!(!EN1_DIGITAL.contains(&SearchItem::AlwaysPossible));
        assert!(!EN1_DIGITAL.contains(&SearchItem::UniquePath));
    }
}
