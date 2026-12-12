// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-840, TC-848 (FR-330): `run_clause`'s `Temporal` selection over
//! the `Counter` unit, from source, through genuine FR-106 admission and the
//! TemporalTrace evaluator.
//!
//! The package is TC-1043's `Counter` (`value`, `step`, operation `noop`).
//! Each clause below is the spec's, with `Counters::Counter` for the model
//! alias and `noop` for the fairness operation.

use fsl_replay_spine::spine::temporal_verdict::SharedWindowEvaluationExt as _;
use crate::settle::replay_result_function_json;
use filament_semantic_value::catalog::Category;
use filament_semantic_value::fairness::{FairnessGranularity, FairnessKind};
use fsl_foundation::diagnostic::Code;
use fsl_semantics::check::{CheckCause, TemporalCause};
use fsl_semantics::model::observation::AdmissionFailure;

use super::receiver_frames::{counter, fixture, snapshot, unit_and_packages};
use super::*;
use fsl_replay_engine::execute::{run_spine_with_temporal_selections_and_execution_points, SpineUnit};
use fsl_replay_base::proof_result::SettlementBasis;
use crate::spine::clause::ClauseRunReport;
use fsl_replay_spine::spine::{OverObject, TemporalTraceRefusal, TemporalVerdict, TraceInput};
use crate::ReplayRequestWire;
use filament_exact::Identifier;
use std::collections::BTreeMap;

const OPERATIONS: &[&str] = &["noop"];

// These paired fixtures contain metadata verdicts; native causes require their
// own funded source assertions rather than an equality implementation.
fn assert_temporal_metadata(actual: &TemporalVerdict, expected: &TemporalVerdict) {
    use TemporalVerdict::*;
    match (actual, expected) {
        (Inactive, Inactive) | (Holds, Holds) | (Pending, Pending) => {},
        (Violated { at: a }, Violated { at: b }) |
        (PendingNextEvent { at: a }, PendingNextEvent { at: b }) => assert_eq!(a, b),
        (PendingWindow { at: a, deadline: ad }, PendingWindow { at: b, deadline: bd }) => assert_eq!((a, ad), (b, bd)),
        (Indeterminate { at: a, reason: ar }, Indeterminate { at: b, reason: br }) => assert_eq!((a, ar), (b, br)),
        (Undefined { at: a, cause: ac }, Undefined { at: b, cause: bc }) => assert_eq!((a, ac), (b, bc)),
        (MissingFairnessPremise { constraint: a }, MissingFairnessPremise { constraint: b }) => assert_eq!(a, b),
        (ActivationIncomplete { at: a, guard: ag }, ActivationIncomplete { at: b, guard: bg }) => assert_eq!((a, ag), (b, bg)),
        (WindowLimitReached { limit: al, value: av, setting: as_ }, WindowLimitReached { limit: bl, value: bv, setting: bs }) => assert_eq!((al, av, as_), (bl, bv, bs)),
        (ProgressLimitReached(a), ProgressLimitReached(b)) => assert_eq!(a, b),
        (ExpansionLimitReached(a), ExpansionLimitReached(b)) => assert_eq!(a, b),
        (Incomplete(a), Incomplete(b)) => assert_eq!(a, b),
        (Cancelled(a), Cancelled(b)) => assert_eq!(a, b),
        (actual, expected) => panic!("metadata verdicts differ or require a funded native assertion: actual={actual:?}, expected={expected:?}"),
    }
}

/// The helper whose `mod` divides by zero where `n` is 2, appended to a unit
/// that calls it and compiled under `Kernel`: S3 refuses that `mod` written in
/// a declared clause (FR-337-AC-7).
const TEMPORAL_MOD_UNDEFINED: &str =
    "\nfunction temporal_mod_undefined using v(n: Integer): Boolean pure { 3 mod (2 - n) >= 0 }\n";

/// The clauses `D0` to `D24` of the differential tests, over `clock`: the
/// atoms `U` (undefined where `c.value` is 2), `R` (refused where it is 1 or
/// more) and `F` (false where it is not 0), in conjunctions, scans, `on each`
/// activations, a refused `when` guard and a refused capture.
macro_rules! differential_clauses {
    ($clock:literal) => {
        concat!(
            "type Zero = Int[0, 0];\n",
            "function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] \
             pure { xs }\n",
            "temporal D0 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { always[0,2] (holds(temporal_mod_undefined(c.value)) and \
             holds(refusingCount(c.value) = 0)) }\n",
            "temporal D1 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { always[0,2] (holds(refusingCount(c.value) = 0) and \
             holds(temporal_mod_undefined(c.value))) }\n",
            "temporal D2 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { always[0,2] (holds(c.value = 0) and \
             holds(refusingCount(c.value) = 0)) }\n",
            "temporal D3 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { always[0,2] holds(refusingCount(c.value) = 0) }\n",
            "temporal D4 using t over (c: Counters::Counter) clock ",
            $clock,
            " \
             on each (q: Counters::Counter) \
             { once[0,2] holds(refusingCount(c.value) = 0) }\n",
            "temporal D5 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { eventually[0,2] (holds(temporal_mod_undefined(c.value)) and \
             holds(refusingCount(c.value) = 0)) }\n",
            "temporal D6 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { eventually[0,2] holds(refusingCount(c.value) = 0) }\n",
            "temporal D7 using t over (c: Counters::Counter) clock ",
            $clock,
            " \
             on each (q: Counters::Counter) \
             { always[0,0] (holds(temporal_mod_undefined(c.value)) and \
             holds(refusingCount(c.value) = 0)) }\n",
            "temporal D8 using t over (c: Counters::Counter) clock ",
            $clock,
            " \
             on each (q: Counters::Counter) \
             { once[0,2] (holds(c.value = 0) and \
             holds(refusingCount(c.value) = 0)) }\n",
            "temporal D9 using t over (c: Counters::Counter) clock ",
            $clock,
            " \
             on each (q: Counters::Counter) \
             { once[0,2] (holds(temporal_mod_undefined(c.value)) and \
             holds(refusingCount(c.value) = 0)) }\n",
            "temporal D10 using t over (c: Counters::Counter) clock ",
            $clock,
            " \
             on each (q: Counters::Counter) \
             when (refusingCount(q.value mod 2) = 0) \
             { always[0,0] holds(c.value = 0) }\n",
            "temporal D11 using t over (c: Counters::Counter) clock ",
            $clock,
            " \
             on each (q: Counters::Counter) \
             { capture z: Zero = refusingCount(q.value mod 2); \
             always[0,0] holds(c.value = 0) }\n",
            "temporal D12 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { always[0,2] (holds(c.value = 0) and holds(temporal_mod_undefined(c.value))) }\n",
            "temporal D14 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { eventually[0,2] (holds(temporal_mod_undefined(c.value)) or \
             holds(refusingCount(c.value) = 0)) }\n",
            "temporal D15 using t over (c: Counters::Counter) clock ",
            $clock,
            " on origin \
             { eventually[0,2] (holds(refusingCount(c.value) = 0) or \
             holds(temporal_mod_undefined(c.value))) }\n",
            "temporal D16 using t over (c: Counters::Counter) clock ",
            $clock,
            " \
             on each (q: Counters::Counter) \
             { always[0,0] (holds(refusingCount(c.value) = 0) and \
             holds(temporal_mod_undefined(c.value))) }\n",
            "temporal D17 using t over (c: Counters::Counter) clock ", $clock, " \
             on each (q: Counters::Counter) when (refusingCount(q.value) = 0) { holds(temporal_mod_undefined(c.value)) and eventually[0,2] holds(c.value >= 0) }\n",
            "temporal D18 using t over (c: Counters::Counter) clock ", $clock, " \
             on each (q: Counters::Counter) when (refusingCount(q.value) = 0) { eventually[0,2] holds(c.value >= 0) and holds(temporal_mod_undefined(c.value)) }\n",
            "temporal D19 using t over (c: Counters::Counter) clock ", $clock, " \
             on each (q: Counters::Counter) when (refusingCount(q.value) = 0) { holds(temporal_mod_undefined(c.value)) and not eventually[0,2] holds(c.value < 0) }\n",
            "temporal D20 using t over (c: Counters::Counter) clock ", $clock, " \
             on each (q: Counters::Counter) when (refusingCount(q.value) = 0) { holds(temporal_mod_undefined(c.value)) and once[0,2] holds(c.value >= 0) }\n",
            "temporal D21 using t over (c: Counters::Counter) clock ", $clock, " \
             on each (q: Counters::Counter) { capture z: Zero = refusingCount(q.value); holds(temporal_mod_undefined(c.value)) and eventually[0,2] holds(c.value >= 0) }\n",
            "temporal D22 using t over (c: Counters::Counter) clock ", $clock, " \
             on each (q: Counters::Counter) { capture z: Zero = refusingCount(q.value); eventually[0,2] holds(c.value >= 0) and holds(temporal_mod_undefined(c.value)) }\n",
            "temporal D23 using t over (c: Counters::Counter) clock ", $clock, " \
             on each (q: Counters::Counter) { capture z: Zero = refusingCount(q.value); holds(temporal_mod_undefined(c.value)) and not eventually[0,2] holds(c.value < 0) }\n",
            "temporal D24 using t over (c: Counters::Counter) clock ", $clock, " \
             on each (q: Counters::Counter) { capture z: Zero = refusingCount(q.value); holds(temporal_mod_undefined(c.value)) and once[0,2] holds(c.value >= 0) }\n",
            "temporal D13 using t over (c: Counters::Counter) clock ",
            $clock,
            " \
             on each (q: Counters::Counter) \
             { once[0,2] (holds(refusingCount(c.value) = 0) and \
             holds(temporal_mod_undefined(c.value))) }\n",
        )
    };
}

enum ObservedReplayExpectation {
    Formula,
    Undefined(fsl_eval::temporal::UndefinedCause),
    UndefinedAtNode(fsl_eval::temporal::UndefinedCause, usize),
}

/// A unit holds one temporal profile, so the bounded and the infinite-trace
/// clauses of the spec's `Counter` unit are two units.
#[derive(Clone, Copy)]
pub(in crate::spine::clause::tests) enum Unit {
    /// `Bounded`, under event-position false-extension.
    Bounded,
    /// `Bounded` and its same-body twin under a third name `Twin2`.
    RenamedTwin,
    /// `Reaches` and `Fair`, under infinite-trace.
    Infinite,
    /// `Undefined`, under the bounded profile, with integer modulo by zero
    /// at position 2 (FR-330-AC-5).
    Undefined,
    /// `Window`: FR-327-AC-7's `always[0,2] A` over the model `Counter`,
    /// under the bounded profile (FR-330-AC-8).
    AggregateModel,
    /// `Guarded`, under the bounded profile: an `on each` clause activated
    /// where the counter's value is 1 (FR-337, FR-330).
    Guarded,
    /// An on-each activation guard that becomes undefined at value 2.
    GuardUndefined,
    /// Timestamped finite-window evaluation (FR-501).
    Timestamped,
    /// Timestamped finite-window `[0,1]` property.
    TimestampedOne,
    /// Timestamped finite-window `[0,2]` property.
    TimestampedTwo,
    /// Timestamped finite-window `[2,3]` existential.
    TimestampedLaterEventually,
    /// Timestamped finite-window `[2,3]` universal.
    TimestampedLaterAlways,
    /// Timestamped finite-window `on each` property.
    TimestampedEach,
    /// `Window` under the finite-window profile, `on each`, whose atom is
    /// false where `c.value` is 0 and refused where it is 1 or more
    /// (FR-501 "an atom that evaluates Undefined or a condition that
    /// refuses is returned as FR-327 states").
    TimestampedRefusing,
    /// `D0` to `D13` under event-position false-extension.
    DifferentialEvent,
    /// `D0` to `D13` under the finite-window profile.
    DifferentialWindow,
    /// `Window` under the finite-window profile, `on origin`, reading an
    /// atom undefined where `c.value` is 2 and refused where it is 1.
    TimestampedUndefinedThenRefused,
    /// Timestamped finite-window `[0,5]` universal.
    TimestampedAlwaysFive,
    /// Timestamped finite-window past operator.
    TimestampedOnce,
    /// `Sample`: `eventually[0,3]` under fixed-sample (FR-504).
    FixedEventually,
    /// `Sample`: `always[0,3]` under fixed-sample (FR-504).
    FixedAlways,
    /// `Sample`: `eventually[0,3]` under event-position (FR-504).
    EventEventually,
    /// `Sample`: `always[0,3]` under event-position (FR-504).
    EventAlways,
    /// `Sample`: `once[0,2]` `on each` under event-position (FR-504).
    EventOnce,
    /// `Sample`: `eventually[0,10^12]` under fixed-sample (large reach).
    FixedHugeReach,
    /// `Sample`: `eventually[0,1]` `on each` under fixed-sample.
    FixedEach,
    /// TC-144 `Reach`: `eventually[0,2] holds(c.value = 2)` under
    /// event-position, `on origin`.
    OwnerReach,
    /// TC-144 `Window` and `Other`: `eventually[0,5] holds(c.value = 2)` under
    /// finite-window, `on origin`.
    OwnerWindow,
    /// `Safety`: FR-328-AC-1's `always holds(c.value <= 1)` under
    /// infinite-trace.
    Safety,
    /// FR-330-AC-13's `Implies`, `Until`, `Past` and `Negated` over the
    /// infinite-trace profile, `on origin`.
    Descent,
    /// FR-330-AC-14/15's `Each`, `PastEnd` and `Between`, over the
    /// event-position false-extension profile, `on origin`.
    DescentBounded,
    /// `Decisive`: FR-283-AC-10's `forall` over a collection, built inside
    /// the atom from `c.value`, and `Plain`, an atom no quantifier decides,
    /// each activated at every position under the bounded profile.
    Decisive,
    /// `RefusedAfterTrue`, `FalseThenRefused` and `RefusedWhole`: `holds`
    /// atoms whose S6a result is a kernel `integer_out_of_domain` refusal
    /// where `c.value` is 1 or more (FR-327 "Refused condition"), under the
    /// bounded profile.
    Refusing,
    /// A nested `InUnitAny` call, which refuses while coercing its argument
    /// to `InUnit`'s narrower parameter type.
    InUnitRefused,
    /// The same atom under infinite-trace.
    RefusingInfinite,
}

impl Unit {
    fn profile(self) -> &'static str {
        match self {
            Self::Bounded | Self::RenamedTwin => {
                "profile t = \"filament.temporal.event-position.false-extension/v1\";\n"
            }
            Self::Infinite | Self::Safety | Self::Descent | Self::RefusingInfinite => {
                "profile t = \"filament.temporal.infinite-trace/v1\";\n"
            }
            Self::Undefined
            | Self::AggregateModel
            | Self::Guarded
            | Self::GuardUndefined
            | Self::Decisive
            | Self::DescentBounded
            | Self::Refusing
            | Self::InUnitRefused => {
                "profile t = \"filament.temporal.event-position.false-extension/v1\";\n"
            }
            Self::Timestamped => {
                "profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n"
            }
            Self::TimestampedOne
            | Self::TimestampedTwo
            | Self::TimestampedLaterEventually
            | Self::TimestampedLaterAlways => {
                "profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n"
            }
            Self::DifferentialEvent => {
                "profile t = \"filament.temporal.event-position.false-extension/v1\";\n"
            }
            Self::TimestampedEach
            | Self::DifferentialWindow
            | Self::TimestampedRefusing
            | Self::TimestampedUndefinedThenRefused => {
                "profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n"
            }
            Self::TimestampedAlwaysFive | Self::TimestampedOnce => {
                "profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n"
            }
            Self::FixedEventually | Self::FixedAlways | Self::FixedHugeReach | Self::FixedEach => {
                "profile t = \"filament.temporal.fixed-sample.false-extension/v1\";\n"
            }
            Self::EventEventually | Self::EventAlways | Self::EventOnce | Self::OwnerReach => {
                "profile t = \"filament.temporal.event-position.false-extension/v1\";\n"
            }
            Self::OwnerWindow => {
                "profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n"
            }
        }
    }

    fn clauses(self) -> &'static str {
        match self {
            Self::Bounded => {
                "temporal Bounded using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value = 2) }\n\
                 temporal Twin using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value = 2) }\n"
            }
            Self::RenamedTwin => {
                "temporal Bounded using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value = 2) }\n\
                 temporal Twin2 using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value = 2) }\n"
            }
            Self::Infinite => {
                "temporal Reaches using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually holds(c.value = 2) }\n\
                 temporal Fair using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { fair weak Counters::Counter::noop; \
                 always eventually holds(c.value = 2) }\n"
            }
            Self::Undefined => {
                "temporal Undefined using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[0,2] holds(temporal_mod_undefined(c.value)) }\n"
            }
            Self::AggregateModel => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[0,2] (count where holds(c.value != 2) over past[0, 0] \
                 min_count 1 >= 1) }\n"
            }
            Self::Guarded => {
                "temporal Guarded using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) when (q.value = 1) \
                 { eventually[0,1] holds(c.value = 2) }\n"
            }
            Self::GuardUndefined => {
                "temporal GuardUndefined using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) when (temporal_mod_undefined(q.value)) \
                 { always[0,0] holds(c.value = c.value) }\n"
            }
            Self::Timestamped => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,5] holds(c.value > 0) }\n"
            }
            Self::TimestampedOne => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value > 0) }\n"
            }
            Self::TimestampedTwo => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,2] holds(c.value > 0) }\n"
            }
            Self::TimestampedLaterEventually => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[2,3] holds(c.value > 0) }\n"
            }
            Self::TimestampedLaterAlways => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[2,3] holds(c.value > 0) }\n"
            }
            Self::DifferentialEvent => differential_clauses!("\"model-steps\""),
            Self::DifferentialWindow => differential_clauses!("\"model-steps\""),
            Self::TimestampedUndefinedThenRefused => concat!(
                "type Zero = Int[0, 0];\n",
                "function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] \
                 pure { xs }\n",
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[0,10] holds(temporal_mod_undefined(c.value) and \
                 refusingCount(c.value mod 2) = 0) }\n",
            ),
            Self::TimestampedRefusing => concat!(
                "type Zero = Int[0, 0];\n",
                "function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] \
                 pure { xs }\n",
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) { always[0,0] holds(c.value = 1 and \
                 refusingCount(c.value) = 0) }\n",
            ),
            Self::TimestampedEach => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) { eventually[0,2] holds(c.value > 0) }\n"
            }
            Self::TimestampedAlwaysFive => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[0,5] holds(c.value > 0) }\n"
            }
            Self::TimestampedOnce => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) { once[0,4] holds(c.value > 0) }\n"
            }
            Self::FixedEventually => {
                "temporal Sample using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,3] holds(c.value = 1) }\n"
            }
            Self::FixedHugeReach => {
                "temporal Sample using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1000000000000] holds(c.value = 1) }\n"
            }
            Self::FixedEach => {
                "temporal Sample using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) { eventually[0,1] holds(c.value = 1) }\n"
            }
            Self::FixedAlways => {
                "temporal Sample using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[0,3] holds(c.value = 1) }\n"
            }
            Self::EventEventually => {
                "temporal Sample using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,3] holds(c.value = 1) }\n"
            }
            Self::EventAlways => {
                "temporal Sample using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[0,3] holds(c.value = 1) }\n"
            }
            Self::EventOnce => {
                "temporal Sample using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) { once[0,2] holds(c.value = 1) }\n"
            }
            Self::OwnerReach => {
                "temporal Reach using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,2] holds(c.value = 2) }\n"
            }
            Self::OwnerWindow => {
                "temporal Window using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,5] holds(c.value = 2) }\n\
                 temporal Other using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,5] holds(c.value > 1) }\n"
            }
            Self::Safety => {
                "temporal Safety using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always holds(c.value <= 1) }\n"
            }
            Self::Descent => {
                "temporal Implies using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always (holds(c.value = 1) implies eventually[0,1] holds(c.value = 3)) }\n\
                 temporal Until using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { holds(c.value <= 1) until holds(c.value = 9) }\n\
                 temporal Past using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always (holds(c.value = 0) implies once[1,1] holds(c.value = 9)) }\n\
                 temporal Negated using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always not holds(c.value = 2) }\n\
                 temporal Wrap using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always (holds(c.value = 1) implies eventually[1,1] holds(c.value = 1)) }\n"
            }
            Self::DescentBounded => {
                "temporal Each using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[0,2] holds(c.value <= 1) }\n\
                 temporal PastEnd using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { always[0,3] holds(c.value <= 2) }\n\
                 temporal Between using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { holds(c.value = 1) until[1,2] holds(c.value = 3) }\n"
            }
            Self::Refusing => concat!(
                "type Zero = Int[0, 0];\n",
                "function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] \
                 pure { xs }\n",
                "temporal RefusedAfterTrue using t over (c: Counters::Counter) \
                 clock \"model-steps\" on origin \
                 { always[0,2] holds(refusingCount(c.value) = 0) }\n",
                "temporal FalseThenRefused using t over (c: Counters::Counter) \
                 clock \"model-steps\" on origin \
                 { always[0,2] holds(c.value = 1 and \
                 refusingCount(c.value) = 0) }\n",
                "temporal UndefinedThenRefused using t over (c: Counters::Counter) \
                 clock \"model-steps\" on origin \
                 { always[0,2] holds(temporal_mod_undefined(c.value) and \
                 refusingCount(c.value mod 2) = 0) }\n",
                "temporal UndefinedBesideRefused using t over (c: Counters::Counter) \
                 clock \"model-steps\" on origin \
                 { always[0,2] (holds(temporal_mod_undefined(c.value)) and \
                 holds(refusingCount(c.value) = 0)) }\n",
            ),
            Self::InUnitRefused => {
                "temporal RefusedInUnit using t over (c: Counters::Counter) \
                 clock \"model-steps\" on origin \
                 { always[0,1] holds(InUnitAny(c.value)) }\n"
            }
            Self::RefusingInfinite => concat!(
                "type Zero = Int[0, 0];\n",
                "function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] \
                 pure { xs }\n",
                "temporal RefusedWhole using t over (c: Counters::Counter) \
                 clock \"model-steps\" on origin \
                 { always holds(refusingCount(c.value) = 0) }\n",
            ),
            Self::Decisive => {
                "function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] \
                 pure { xs }\n\
                 temporal Decisive using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) \
                 { always[0,0] holds(forall(n in ints(sequence[3, c.value, 5]): n > 0)) }\n\
                 temporal Plain using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) { always[0,0] holds(c.value > 0) }\n"
            }
        }
    }
}

/// The binding a trace of the `Window` clause asserts (FR-522): its profile,
/// clock name and clock parameters.
fn finite_window_binding() -> fsl_replay_spine::spine::TraceBinding {
    fsl_replay_spine::spine::TraceBinding {
        profile: "filament.temporal.timestamped-event.finite-window/v1".to_owned(),
        clock_name: "model-steps".to_owned(),
        parameters: fsl_package::ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ms".into(),
        },
    }
}

/// The binding a trace of a progressed clause asserts (FR-522): the profile
/// and clock name the unit's clause is checked under.
fn progressed_binding(unit: Unit) -> fsl_replay_spine::spine::TraceBinding {
    let (profile, clock_name, parameters) = match unit {
        Unit::FixedEventually | Unit::FixedAlways | Unit::FixedHugeReach | Unit::FixedEach => (
            "filament.temporal.fixed-sample.false-extension/v1",
            "model-steps",
            fsl_package::ClockConfiguration::FixedSample {
                epoch: fsl_package::ClockExactNumber::Integer {
                    decimal: "0".into(),
                },
                period: fsl_package::ClockExactNumber::Integer {
                    decimal: "1".into(),
                },
                unit: "sample".into(),
            },
        ),
        _ => (
            "filament.temporal.event-position.false-extension/v1",
            "model-steps",
            fsl_package::ClockConfiguration::EventPosition {
                sequence_authority: "counter-event-sequence".into(),
            },
        ),
    };
    fsl_replay_spine::spine::TraceBinding {
        profile: profile.to_owned(),
        clock_name: clock_name.to_owned(),
        parameters,
    }
}

/// `Window` over timestamped finite-window positions.
fn timestamped(
    stamps: &[u64],
    values: &[i64],
    watermark: u64,
    complete_through: Option<u64>,
) -> ClauseRunRequest {
    timestamped_with(
        Unit::Timestamped,
        stamps,
        values,
        watermark,
        complete_through,
    )
}

fn timestamped_with(
    unit: Unit,
    stamps: &[u64],
    values: &[i64],
    watermark: u64,
    complete_through: Option<u64>,
) -> ClauseRunRequest {
    timestamped_named(unit, "Window", stamps, values, watermark, complete_through)
}

fn timestamped_named(
    unit: Unit,
    name: &str,
    stamps: &[u64],
    values: &[i64],
    watermark: u64,
    complete_through: Option<u64>,
) -> ClauseRunRequest {
    assert_eq!(stamps.len(), values.len());
    request(
        unit,
        |labels| ClauseRunSelection::Temporal {
            name: name.to_owned(),
            trace: TraceInput::Timestamped {
                observations: labels
                    .iter()
                    .zip(stamps)
                    .map(|(document, stamp)| fsl_replay_spine::spine::TimestampedObservation {
                        document: document.clone(),
                        stamp: *stamp,
                        order_key: None,
                    })
                    .collect(),
                progress: fsl_foundation::progress::ProgressAssertion {
                    watermark,
                    completeness: complete_through.map_or(
                        fsl_foundation::progress::ProgressCompleteness::Incomplete,
                        |through| fsl_foundation::progress::ProgressCompleteness::Complete {
                            through,
                        },
                    ),
                    scope: fsl_foundation::progress::ProgressClosure::Closed,
                    execution: fsl_foundation::progress::ProgressClosure::Closed,
                },
                window: Box::new(fsl_replay_spine::spine::TimestampedWindow {
                    binding: Some(finite_window_binding()),
                    authoritative_origin: true,
                    cover: None,
                    missing_valuations: Vec::new(),
                    late: Default::default(),
                }),
            },
            over: over("c1"),
            ledger: None,
        },
        values,
    )
}

/// The `Counter` unit and a request for `selection` over snapshots with
/// `c1.value` at each of `values`, in the order the trace names them.
fn request(
    unit: Unit,
    selection: impl FnOnce(&[DocumentRef]) -> ClauseRunSelection,
    values: &[i64],
) -> ClauseRunRequest {
    let (text, packages) = unit_and_packages(OPERATIONS);
    // The profile declaration belongs to the header, before any clause.
    let header = "profile v = \"filament.value.complete/v1\";\n";
    assert!(text.contains(header), "{text}");
    let mut text = text.replacen(header, &format!("{header}{}", unit.profile()), 1);
    text.push_str(unit.clauses());
    let documents: Vec<(DocumentRef, Vec<u8>)> = values
        .iter()
        .enumerate()
        .map(|(position, value)| {
            document_ref_and_bytes(&format!("counter-{position}"), |label| {
                snapshot(label, "current", &[counter("c1", *value)])
            })
        })
        .collect();
    let labels: Vec<DocumentRef> = documents.iter().map(|(label, _)| label.clone()).collect();
    let selection = selection(&labels);
    if matches!(unit, Unit::DifferentialEvent | Unit::DifferentialWindow) {
        let ClauseRunSelection::Temporal { name, .. } = &selection else {
            panic!("a differential case selects one temporal clause");
        };
        text = text
            .lines()
            .filter(|line| {
                let mut words = line.split_whitespace();
                words.next() != Some("temporal") || words.next() == Some(name.as_str())
            })
            .collect::<Vec<_>>()
            .join("\n");
        text.push('\n');
    }
    if text.contains("refusingCount(") {
        text.push_str("function refusingCount using v(n: Integer): Zero pure { count<Zero>(m in ints(sequence[n]): m > 0) }\n");
    }
    if text.contains("InUnitAny(") {
        text.push_str(
            "function InUnit using v(x: Int[0, 1]): Boolean pure { x >= 0 }\n\
             function InUnitAny using v(x: Int[0, 3]): Boolean pure { InUnit(x) }\n",
        );
    }
    if text.contains("temporal_mod_undefined(") {
        text.push_str(TEMPORAL_MOD_UNDEFINED);
    }
    let mut request =
        config_version_request_for(text, packages, "counter-temporal.native", selection);
    for (label, bytes) in documents {
        request.snapshots.insert(label.clone(), bytes);
    }
    request
}

#[trace("FR-255-AC-16", "FR-096-AC-10")]
#[test]
fn temporal_single_and_batch_reads_honor_the_callers_i2_limits() {
    use fsl_replay_spine::spine::{run_clause_batch, ClauseRunBatchOutcome, CompileRefusal};
    use fsl_foundation::setting::Setting;

    for batch in [false, true] {
        for setting in [
            Setting::I2WorkUnits,
            Setting::I2ReadStorageBytes,
            Setting::I2Nodes,
        ] {
            let mut request = finite(Unit::Bounded, "Bounded", &[0, 2]);
            match setting {
                Setting::I2WorkUnits => request.limits.imports.work = 0,
                Setting::I2ReadStorageBytes => request.limits.imports.read_storage_bytes = 0,
                Setting::I2Nodes => request.limits.imports.nodes = 0,
                _ => unreachable!("the test names only three I2 settings"),
            }
            let report = if batch {
                match run_clause_batch(vec![request]).expect("the batch has one compile input") {
                    ClauseRunBatchOutcome::CompileRefusal(report) => *report,
                    ClauseRunBatchOutcome::Reports(_) => {
                        panic!("the zero {setting:?} must refuse admission")
                    }
                }
            } else {
                fsl_replay_spine::spine::run_clause(request).expect("the source is nonempty")
            };
            let ClauseDisposition::Compile(refusal) = report.disposition.semantic() else {
                panic!(
                    "the zero {setting:?} must retain its limit: {:?}",
                    report.disposition
                );
            };
            let CompileRefusal::Limit(limit) = refusal.as_ref() else {
                panic!("the read must retain a typed I2 limit: {refusal:?}");
            };
            assert_eq!(limit.setting(), setting);
            assert_eq!(limit.configured_bound(), 0);
            assert!(limit.actual() > 0);
            if setting == Setting::I2Nodes {
                let Some(fsl_foundation::diagnostic::Locus::Artifact { identity, pointer }) =
                    limit.locus()
                else {
                    panic!("the semantic-node limit must retain its artifact locus: {limit:?}");
                };
                assert_eq!(identity.authority(), "agent-ix");
                assert_eq!(identity.identity(), "clause-run-fixture");
                assert_eq!(pointer.as_str(), "/semantic_graph/nodes/0");
            }
        }
        let request = finite(Unit::Bounded, "Bounded", &[0, 2]);
        let report = if batch {
            match run_clause_batch(vec![request]).expect("the batch has one compile input") {
                ClauseRunBatchOutcome::Reports(mut reports) => reports.remove(0),
                ClauseRunBatchOutcome::CompileRefusal(report) => {
                    panic!("the bounded request must admit: {:?}", report.disposition)
                }
            }
        } else {
            fsl_replay_spine::spine::run_clause(request).expect("the source is nonempty")
        };
        assert!(
            matches!(
                report.disposition.semantic(),
                ClauseDisposition::Temporal(TemporalVerdict::Holds)
            ),
            "the bounded read must reach temporal evaluation: {:?}",
            report.disposition
        );
    }
}

fn over(key: &str) -> OverObject {
    OverObject {
        population: fsl_semantics::model::key::PopulationKey::decode(fixture::id("counters")),
        key: key.to_owned(),
    }
}

/// `name` over a finite trace of `values`.
pub(in crate::spine::clause::tests) fn finite(
    unit: Unit,
    name: &str,
    values: &[i64],
) -> ClauseRunRequest {
    request(
        unit,
        |labels| ClauseRunSelection::Temporal {
            name: name.to_owned(),
            trace: TraceInput::Finite(labels.to_vec()),
            over: over("c1"),
            ledger: None,
        },
        values,
    )
}

/// `Reaches` over `Finite` 0, 1, 2 with an `over` naming key `ghost`.
fn ghost() -> ClauseRunRequest {
    request(
        Unit::Infinite,
        |labels| ClauseRunSelection::Temporal {
            name: "Reaches".to_owned(),
            trace: TraceInput::Finite(labels.to_vec()),
            over: over("ghost"),
            ledger: None,
        },
        &[0, 1, 2],
    )
}

/// FR-350-AC-35: whole-trace admission reports the first missing bound object
/// before an unrelated later snapshot admission failure.
#[trace("FR-350-AC-35")]
#[test]
fn a_complete_empty_snapshot_wins_over_a_later_bad_snapshot_in_the_whole_trace() {
    let mut request = finite(Unit::Infinite, "Reaches", &[0, 1, 2]);
    let documents = match &request.selection {
        ClauseRunSelection::Temporal {
            trace: TraceInput::Finite(documents),
            ..
        } => documents.clone(),
        _ => panic!("a finite temporal trace"),
    };
    request.snapshots.insert(
        documents[1].clone(),
        snapshot(&documents[1], "current", &[]),
    );
    request.snapshots.insert(
        documents[2].clone(),
        snapshot(&documents[2], "pre", &[counter("c1", 2)]),
    );

    let report = fsl_replay_spine::spine::run_clause(request).expect("the whole trace reports");
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &report.disposition else {
        panic!(
            "the complete empty population is the first refusal: {:?}",
            report.disposition
        );
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "wrong-role-mapping");
    assert_eq!(report.refused_at, Some(1));
}

/// FR-330-AC-3, FR-350-AC-35: whole-trace admission keeps checking listed
/// snapshots after a position-0 `over` miss, so a later admission failure
/// remains the first refusal.
#[trace("FR-330-AC-3", "FR-350-AC-35")]
#[test]
fn a_later_bad_snapshot_wins_over_an_unbound_over_in_the_whole_trace() {
    let mut request = ghost();
    let documents = match &request.selection {
        ClauseRunSelection::Temporal {
            trace: TraceInput::Finite(documents),
            ..
        } => documents.clone(),
        _ => panic!("a finite temporal trace"),
    };
    request.snapshots.insert(
        documents[1].clone(),
        snapshot(&documents[1], "pre", &[counter("c1", 1)]),
    );

    let report = fsl_replay_spine::spine::run_clause(request).expect("the whole trace reports");
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &report.disposition else {
        panic!(
            "the later snapshot is the first refusal: {:?}",
            report.disposition
        );
    };
    assert_eq!(record.catalog.code(), "wrong_snapshot");
    assert_eq!(record.catalog.cause(), "wrong-observation");
    assert_eq!(report.refused_at, Some(1));
}

/// `name` over a lasso whose prefix is the first `prefix` of `values` and
/// whose loop is the rest.
pub(in crate::spine::clause::tests) fn lasso(
    unit: Unit,
    name: &str,
    prefix: usize,
    values: &[i64],
) -> ClauseRunRequest {
    request(
        unit,
        |labels| ClauseRunSelection::Temporal {
            name: name.to_owned(),
            trace: TraceInput::Lasso {
                prefix: labels[..prefix].to_vec(),
                repeat: labels[prefix..].to_vec(),
            },
            over: over("c1"),
            ledger: None,
        },
        values,
    )
}

fn temporal_clock_selections(
    identity: &fsl_foundation::SourceIdentity,
    path: &str,
    bytes: &[u8],
) -> Vec<fsl_package_base::TemporalClockSelection> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use fsl_forms::DeclarationForm;
    use fsl_package::{ClockConfiguration, TemporalClockSelection};

    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        identity.clone(),
        path,
        bytes,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the test source parses");
    let unit = fsl_forms::build_unit(&parsed).expect("the test source forms");
    let profiles = &unit.selections().profiles;
    unit.forms()
        .iter()
        .filter_map(|form| {
            let DeclarationForm::Temporal(clause) = form.form() else {
                return None;
            };
            let selected = profiles
                .iter()
                .find(|profile| profile.selection.alias == clause.profile.alias)
                .expect("the temporal profile is selected");
            let clock = match selected.selection.identity.as_str() {
                "filament.temporal.event-position.false-extension/v1" => {
                    ClockConfiguration::EventPosition {
                        sequence_authority: "counter-event-sequence".into(),
                    }
                }
                "filament.temporal.timestamped-event.finite-window/v1" => {
                    ClockConfiguration::TimestampedEvent {
                        timestamp_unit: "ms".into(),
                    }
                }
                "filament.temporal.fixed-sample.false-extension/v1" => {
                    ClockConfiguration::FixedSample {
                        epoch: fsl_package::ClockExactNumber::Integer {
                            decimal: "0".into(),
                        },
                        period: fsl_package::ClockExactNumber::Integer {
                            decimal: "1".into(),
                        },
                        unit: "sample".into(),
                    }
                }
                _ => return None,
            };
            Some(fsl_package::temporal_clock_selection(
                parsed.source().reference().clone(),
                form.span(),
                clock,
            ))
        })
        .collect()
}

fn outcome(report: &ClauseRunReport) -> &TemporalVerdict {
    let ClauseDisposition::Temporal(outcome) = &report.disposition else {
        panic!("expected a temporal outcome, got {:?}", report.disposition);
    };
    outcome
}

fn exit_code(report: &ClauseRunReport) -> u8 {
    report.disposition.exit_code()
}

struct ObservedReplayInput {
    wire: ReplayRequestWire,
    temporal_selections: Vec<fsl_package_base::TemporalClockSelection>,
}

impl std::ops::Deref for ObservedReplayInput {
    type Target = ReplayRequestWire;

    fn deref(&self) -> &Self::Target {
        &self.wire
    }
}

impl std::ops::DerefMut for ObservedReplayInput {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.wire
    }
}

fn replay_observed(
    input: ObservedReplayInput,
    replay_limits: crate::ReplayLimits,
) -> Result<crate::ReplayResult, crate::ReplayRefusal> {
    let ObservedReplayInput {
        wire,
        temporal_selections,
    } = input;
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: wire.accounting_limits.work_units,
            output_bytes: u64::MAX,
        },
    );
    crate::replay(crate::ReplayJob {
        route: crate::ReplayRoute::Source {
            temporal_selections: &temporal_selections,
        },
        ..crate::ReplayJob::new(
            fsl_replay_certificate_check::request::decoder::decode(wire, replay_limits),
            &packages,
            replay_limits,
            &mut output_owner,
        )
    })
}

#[trace("TC-841", "FR-331-AC-1")]
#[test]
fn replay_facade_replays_the_observed_temporal_lasso() {
    let false_packet = observed_replay_request(
        "Reaches",
        Unit::Infinite,
        &[0, 1],
        Some(0),
        0,
        ObservedReplayExpectation::Formula,
    );
    let reproduced = replay_observed(false_packet, crate::ReplayLimits::default())
        .expect("the observed lasso is admissible");
    let crate::ReplayResult::ObservedTemporal(reproduced) = reproduced else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        reproduced.settlement(),
        crate::ObservedTemporalSettlement::ReproducedWithEvaluatedWitness,
        "{reproduced:?}"
    );
    assert_eq!(reproduced.category(), Category::Violation);
    assert!(matches!(
        reproduced.outcome(),
        fsl_eval::temporal::TemporalOutcome::Violated { at } if at.index() == 0
    ));

    let holding_packet = observed_replay_request(
        "Reaches",
        Unit::Infinite,
        &[0, 1, 2],
        Some(0),
        0,
        ObservedReplayExpectation::Formula,
    );
    let inconclusive = replay_observed(holding_packet, crate::ReplayLimits::default())
        .expect("the observed lasso is admissible");
    let crate::ReplayResult::ObservedTemporal(inconclusive) = inconclusive else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        inconclusive.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert_eq!(inconclusive.category(), Category::Success);
    assert!(inconclusive.parity().is_some());
}

#[trace("TC-841", "FR-331-AC-2")]
#[test]
fn observed_temporal_replay_checks_bounded_interval_and_position() {
    let reproduced = observed_replay_request(
        "Bounded",
        Unit::Bounded,
        &[0, 1, 2],
        None,
        0,
        ObservedReplayExpectation::Formula,
    );
    let replayed = replay_observed(reproduced, crate::ReplayLimits::default())
        .expect("the bounded counterexample is admissible");
    let replay = replayed;
    let crate::ReplayResult::ObservedTemporal(replayed) = &replay else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::ReproducedWithEvaluatedWitness
    );
    assert_eq!(replayed.category(), Category::Violation);

    let wrong_position = observed_replay_request(
        "Bounded",
        Unit::Bounded,
        &[0, 1, 2],
        None,
        1,
        ObservedReplayExpectation::Formula,
    );
    let replayed = replay_observed(wrong_position, crate::ReplayLimits::default())
        .expect("the bounded counterexample is admissible");
    let crate::ReplayResult::ObservedTemporal(replayed) = replayed else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert_eq!(replayed.position().index(), 1);

    let wrong_interval = rewrite_observed_payload(
        observed_replay_request(
            "Bounded",
            Unit::Bounded,
            &[0, 1, 2],
            None,
            0,
            ObservedReplayExpectation::Formula,
        ),
        |payload| payload.interval = None,
    );
    assert!(matches!(
        replay_observed(wrong_interval, crate::ReplayLimits::default()),
        Err(crate::ReplayRefusal::ObservedTemporalMismatch { member: "interval" })
    ));
}

#[trace("TC-847", "FR-331-AC-4")]
#[trace("TC-847", "FR-072-AC-6")]
#[test]
fn replay_facade_preserves_and_matches_an_observed_undefined_value() {
    let cause =
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero);
    let packet = observed_replay_request(
        "Undefined",
        Unit::Undefined,
        &[0, 1, 2],
        None,
        2,
        ObservedReplayExpectation::Undefined(cause.clone()),
    );
    let reproduced = replay_observed(packet, crate::ReplayLimits::default())
        .expect("the undefined temporal packet is admissible");
    let crate::ReplayResult::ObservedTemporal(reproduced) = reproduced else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        reproduced.settlement(),
        crate::ObservedTemporalSettlement::ReproducedWithEvaluatedWitness,
        "{reproduced:?}"
    );
    assert_eq!(reproduced.position().index(), 2);
    assert!(reproduced.undefined_locus().is_some());
    assert!(matches!(
        reproduced.outcome(),
        fsl_eval::temporal::TemporalOutcome::Undefined(undefined)
            if undefined.at.index() == 2 && undefined.cause == cause
    ));

    let packet = observed_replay_request(
        "Undefined",
        Unit::Undefined,
        &[0, 1, 2],
        None,
        1,
        ObservedReplayExpectation::Undefined(fsl_eval::temporal::UndefinedCause::Kernel(
            filament_exact::Undefined::DivisionByZero,
        )),
    );
    let inconclusive = replay_observed(packet, crate::ReplayLimits::default())
        .expect("the undefined temporal packet is admissible");
    let crate::ReplayResult::ObservedTemporal(inconclusive) = inconclusive else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        inconclusive.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert_eq!(inconclusive.position().index(), 1);
    assert!(matches!(
        inconclusive.outcome(),
        fsl_eval::temporal::TemporalOutcome::Undefined(undefined)
            if undefined.at.index() == 2
    ));
    assert!(inconclusive.parity().is_some());
}

/// FR-331-AC-9: observed packets can name undefined atom evaluations, but
/// cannot identify an undefined `on each` activation guard.
#[trace("TC-847", "FR-331-AC-9")]
#[test]
fn an_observed_undefined_on_each_guard_settles_inconclusive() {
    let cause =
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero);
    let packet = observed_replay_request(
        "GuardUndefined",
        Unit::GuardUndefined,
        &[2, 0, 1],
        None,
        0,
        ObservedReplayExpectation::Undefined(cause.clone()),
    );
    let replayed = replay_observed(packet, crate::ReplayLimits::default())
        .expect("the observed guarded packet is admissible");
    let crate::ReplayResult::ObservedTemporal(replayed) = replayed else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive,
        "the packet has no activation locus"
    );
    assert_eq!(replayed.position().index(), 0);
    assert!(matches!(
        replayed.outcome(),
        fsl_eval::temporal::TemporalOutcome::Undefined(undefined)
            if undefined.at.index() == 0 && undefined.cause == cause
    ));
    assert_eq!(replayed.undefined_locus(), None);
    assert!(replayed.parity().is_some());
}

#[trace("TC-847", "FR-331-AC-8")]
#[test]
fn observed_temporal_replay_retains_short_incomplete_and_mismatched_values() {
    let cause =
        fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero);
    let mut wrong_cause = observed_replay_request(
        "Undefined",
        Unit::Undefined,
        &[0, 1, 2],
        None,
        2,
        ObservedReplayExpectation::Undefined(cause.clone()),
    );
    wrong_cause = rewrite_observed_payload(wrong_cause, |payload| {
        let crate::ObservedTemporalKind::UndefinedEvaluation { cause, .. } = &mut payload.kind
        else {
            unreachable!("the packet describes an undefined evaluation");
        };
        *cause = fsl_eval::temporal::UndefinedCause::Kernel(filament_exact::Undefined::NoneValue);
    });
    let replay = replay_observed(wrong_cause, crate::ReplayLimits::default())
        .expect("the mismatched undefined packet is admissible");
    let crate::ReplayResult::ObservedTemporal(replayed) = &replay else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert!(matches!(
        replayed.outcome(),
        fsl_eval::temporal::TemporalOutcome::Undefined(undefined)
            if undefined.at.index() == 2 && undefined.cause == cause
    ));
    let parity = replayed.parity().expect("the cause mismatch has parity");
    let crate::ObservedTemporalKind::UndefinedEvaluation {
        locus: fsl_eval::temporal::ObservedLocus::Atom(expected_locus),
        ..
    } = parity.expected()
    else {
        panic!("the packet's undefined-evaluation expectation is retained");
    };
    let expected_locus = expected_locus.index();
    assert_eq!(
        Some(expected_locus),
        replayed.undefined_locus().map(|locus| locus.index())
    );
    let charges = replayed.charges();
    let row = replay_result_function_json(&replay, None)
        .expect("the undefined-evaluation parity row serializes");
    let row: serde_json::Value = serde_json::from_str(&row).expect("the result row is JSON");
    assert_eq!(
        row,
        serde_json::json!({
            "arm": "observed-temporal",
            "settlement": "inconclusive",
            "category": "violation",
            "position": "2",
            "outcome": {"kind": "undefined", "position": 2, "reason": "division-by-zero"},
            "undefined_locus": replayed.undefined_locus().map(|locus| locus.index()),
            "parity": {
                "expected": {
                    "kind": "undefined-evaluation",
                    "locus": {"formula_node": expected_locus},
                    "cause": "none-value",
                },
                "expected_position": "2",
                "actual_locus": replayed.undefined_locus().map(|locus| locus.index()),
            },
            "charges": {
                "integer_bits": charges.integer_bits.to_string(),
                "decimal_digits": charges.decimal_digits.to_string(),
                "scale_expansion": charges.scale_expansion.to_string(),
                "text_input_bytes": charges.text_input_bytes.to_string(),
                "text_scalars": charges.text_scalars.to_string(),
                "normalized_scalars": charges.normalized_scalars.to_string(),
                "unit_edges": charges.unit_edges.to_string(),
                "value_occurrences": charges.value_occurrences.to_string(),
                "work_units": charges.work_units.to_string(),
                "result_units": charges.result_units.to_string(),
                "projection_bytes": charges.projection_bytes.to_string(),
            },
        }),
        "undefined-evaluation parity row"
    );
    let insufficient = fsl_eval::temporal::TemporalOutcome::InsufficientData(
        fsl_eval::temporal::InsufficientDataEvaluation {
            at: fsl_eval::temporal::TemporalPosition::new(0),
            atom: filament_checked::model::temporal::FormulaNodeId::from_arena_index(
                replayed
                    .undefined_locus()
                    .expect("the replay records its checked atom")
                    .index(),
            ),
            data: fsl_eval::temporal::InsufficientData {
                count: 1,
                min_count: 2,
            },
        },
    );
    let settled = crate::ObservedTemporalResult::settle(
        crate::ObservedTemporalKind::Formula,
        fsl_eval::temporal::TemporalPosition::new(0),
        insufficient,
        None,
        replayed.charges(),
    );
    assert_eq!(
        settled.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    let fsl_eval::temporal::TemporalOutcome::InsufficientData(actual) = settled.outcome() else {
        panic!("the original insufficient-data outcome is retained");
    };
    assert_eq!(actual.at.index(), 0);
    assert_eq!(
        actual.atom.index(),
        replayed.undefined_locus().unwrap().index()
    );
    assert_eq!(actual.data.count, 1);
    assert_eq!(actual.data.min_count, 2);

    let wrong_locus = observed_replay_request(
        "Undefined",
        Unit::Undefined,
        &[0, 1, 2],
        None,
        2,
        ObservedReplayExpectation::UndefinedAtNode(cause.clone(), 0),
    );
    let replayed = replay_observed(wrong_locus, crate::ReplayLimits::default())
        .expect("the mismatched-locus packet is admissible");
    let crate::ReplayResult::ObservedTemporal(replayed) = replayed else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert!(replayed.undefined_locus().is_some());

    let mut limited = observed_replay_request(
        "Bounded",
        Unit::Bounded,
        &[0, 1, 2],
        None,
        0,
        ObservedReplayExpectation::Formula,
    );
    limited.accounting_limits.work_units = 0;
    let replayed = replay_observed(limited, crate::ReplayLimits::default())
        .expect("the limited temporal packet is admissible");
    let crate::ReplayResult::ObservedTemporal(replayed) = replayed else {
        panic!("the replay returns its observed-temporal arm");
    };
    assert_eq!(
        replayed.settlement(),
        crate::ObservedTemporalSettlement::Inconclusive
    );
    assert!(matches!(
        replayed.outcome(),
        fsl_eval::temporal::TemporalOutcome::Incomplete(_)
    ));
    assert_eq!(replayed.category(), Category::Incomplete);
    assert!(replayed.limit().is_some());
}

#[trace("TC-841", "FR-331-AC-5")]
#[test]
fn observed_temporal_replay_refuses_a_missing_fairness_premise() {
    let wire = observed_replay_request(
        "Fair",
        Unit::Infinite,
        &[0, 1],
        Some(0),
        0,
        ObservedReplayExpectation::Formula,
    );
    let refusal = replay_observed(wire, crate::ReplayLimits::default())
        .expect_err("an observed trace has no enabledness for fairness");
    assert!(matches!(
        refusal,
        crate::ReplayRefusal::MissingFairnessPremise { .. }
    ));
    assert_eq!(refusal.code().as_str(), "unsupported_projection");
    assert_eq!(refusal.cause(), Some("missing-fairness-premise"));
}

#[trace("TC-847", "FR-331-AC-6")]
#[trace("TC-847", "FR-071-AC-8")]
#[trace("TC-847", "FR-331-AC-3")]
#[test]
fn observed_temporal_source_and_target_refusals_precede_admission() {
    let mut wrong_source = observed_replay_request(
        "Reaches",
        Unit::Infinite,
        &[0, 1],
        Some(0),
        0,
        ObservedReplayExpectation::Formula,
    );
    let crate::ReplaySource::ObservedTemporal(envelope) = &wrong_source.source else {
        unreachable!("the helper constructs an observed temporal source");
    };
    let mut packet = envelope.to_packet().expect("external target encodes");
    packet.source = Some(crate::EnvelopeSource::Input(Vec::new()));
    let envelope = fsl_replay_base::witness::WitnessEnvelope::<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>::reconstruct(
        packet,
        crate::ReplayLimits::default(),
    )
    .expect("the envelope admits either source arm");
    wrong_source.source = crate::ReplaySource::ObservedTemporal(Box::new(envelope));
    let refusal = replay_observed(wrong_source, crate::ReplayLimits::default())
        .expect_err("the observed temporal source must be a witness envelope");
    assert_eq!(refusal.pointer().as_deref(), Some("/replay/source"));
    assert_eq!(refusal.code().as_str(), "invalid_runtime_input");
    assert_eq!(refusal.cause(), Some("invalid-value"));

    let mut wrong_target = observed_replay_request(
        "Reaches",
        Unit::Infinite,
        &[0, 1],
        Some(0),
        0,
        ObservedReplayExpectation::Formula,
    );
    wrong_target.replay_target.members.state_clause = None;
    wrong_target.replay_target.members.function =
        Some(crate::QualifiedName::new(vec![Identifier::new("Reaches").unwrap()]).unwrap());
    wrong_target.invocation = Some(crate::test_invocation_ref());
    wrong_target.observation = Some(crate::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "observed-temporal-wrong-target".to_owned(),
    });
    let crate::ReplaySource::ObservedTemporal(envelope) = &wrong_target.source else {
        unreachable!("the helper constructs an observed source");
    };
    wrong_target.replay_target.occurrence_key = Some(envelope.occurrence_key().clone());
    wrong_target.replay_target.over = None;
    let refusal = replay_observed(wrong_target, crate::ReplayLimits::default())
        .expect_err("the observed temporal arm requires a state-clause target");
    assert_eq!(
        refusal.pointer().as_deref(),
        Some("/replay/observed_counterexample")
    );
    assert_eq!(refusal.cause(), Some("unknown-member"));

    let mut ordinary_state_clause = observed_replay_request(
        "Reaches",
        Unit::Infinite,
        &[0, 1],
        Some(0),
        0,
        ObservedReplayExpectation::Formula,
    );
    ordinary_state_clause.source = crate::ReplaySource::Input(Vec::new());
    assert!(matches!(
        replay_observed(ordinary_state_clause, crate::ReplayLimits::default()),
        Err(crate::ReplayRefusal::WrongReplayTarget { .. })
    ));

    let mismatched_position = rewrite_observed_packet(
        observed_replay_request(
            "Reaches",
            Unit::Infinite,
            &[0, 1],
            Some(0),
            0,
            ObservedReplayExpectation::Formula,
        ),
        |packet| packet.trace_position = Some(Some(crate::TracePosition::new("1".to_owned()))),
    );
    let refusal = replay_observed(mismatched_position, crate::ReplayLimits::default())
        .expect_err("the envelope and payload positions must agree");
    assert_eq!(
        refusal.pointer().as_deref(),
        Some("/replay/observed_counterexample/trace_position")
    );
    assert_eq!(refusal.code().as_str(), "invalid_runtime_input");
    assert_eq!(refusal.cause(), Some("invalid-value"));

    let empty_loop = rewrite_observed_payload(
        observed_replay_request(
            "Reaches",
            Unit::Infinite,
            &[0, 1],
            Some(0),
            0,
            ObservedReplayExpectation::Formula,
        ),
        |payload| payload.loop_start = Some(2),
    );
    let refusal = replay_observed(empty_loop, crate::ReplayLimits::default())
        .expect_err("an observed lasso cannot have an empty loop");
    assert_eq!(
        refusal.pointer().as_deref(),
        Some("/replay/observed_counterexample/loop")
    );
    assert_eq!(refusal.cause(), Some("invalid-value"));

    let out_of_range = rewrite_observed_packet(
        observed_replay_request(
            "Reaches",
            Unit::Infinite,
            &[0, 1],
            Some(0),
            0,
            ObservedReplayExpectation::Formula,
        ),
        |packet| {
            packet
                .family_payload
                .as_mut()
                .expect("the envelope carries its temporal payload")
                .trace_position = fsl_eval::temporal::TemporalPosition::new(7);
            packet.trace_position = Some(Some(crate::TracePosition::new("7".to_owned())));
        },
    );
    let refusal = replay_observed(out_of_range, crate::ReplayLimits::default())
        .expect_err("the decoded position must lie in the observed trace");
    assert_eq!(
        refusal.pointer().as_deref(),
        Some("/replay/observed_counterexample/trace_position")
    );
    assert_eq!(refusal.cause(), Some("invalid-value"));
}

/// Build an FR-331 observed temporal request for a generated temporal unit.
fn observed_replay_request(
    name: &str,
    unit: Unit,
    values: &[i64],
    loop_start: Option<u64>,
    position: u64,
    expectation: ObservedReplayExpectation,
) -> ObservedReplayInput {
    use fsl_replay_base::model_check::counterexample::ObservedTemporalStep;
    use crate::{
        ReplayOverBinding, ReplaySource, ReplayTarget, TracePosition, Witness, WitnessEnvelope,
        WitnessPacket,
    };
    use filament_semantic_value::provenance::OccurrenceKey;

    let (base, packages) = unit_and_packages(OPERATIONS);
    let header = "profile v = \"filament.value.complete/v1\";\n";
    let mut text = base.replacen(header, &format!("{header}{}", unit.profile()), 1);
    text.push_str(unit.clauses());
    let mut function_modes = BTreeMap::new();
    if text.contains("temporal_mod_undefined(") {
        text.push_str(TEMPORAL_MOD_UNDEFINED);
        function_modes.insert(
            "temporal_mod_undefined".to_owned(),
            filament_semantic_value::checking::CheckMode::Kernel,
        );
    }
    let source_bytes = text.into_bytes();
    let source_identity = fsl_foundation::SourceIdentity::new("agent-ix", "clause-run-fixture");
    let path = "counter-temporal.native";
    let temporal_selections = temporal_clock_selections(&source_identity, path, &source_bytes);
    let package_name = fsl_semantics::library::LibraryName::new("fixture").expect("a library name");
    let dependencies = fsl_replay_spine::spine::DependencyInput::default();
    let execution_points = fsl_replay_spine::spine::StateClauseExecutionPoints::new();
    let compiled = run_spine_with_temporal_selections_and_execution_points(
        SpineUnit {
            identity: &source_identity,
            package: &package_name,
            path,
            bytes: &source_bytes,
        },
        &packages,
        &dependencies,
        &execution_points,
        &temporal_selections,
        None,
        (!function_modes.is_empty()).then_some(&function_modes),
        fsl_replay_spine::spine::SpineLimits::default(),
    )
    .expect("the temporal fixture compiles with its explicit clock selection");
    let package = compiled.checked.package();
    let (clause_node, clause_facts) = package
        .checked()
        .temporal_clauses()
        .iter()
        .zip(package.checker_record().temporal_clause_facts())
        .find(|(node, _)| node.clause().name() == name)
        .expect("the fixture temporal clause exists");
    let node = clause_node.identity().clone();
    let occurrence = OccurrenceKey::new(node.clone(), clause_node.claim().clone());
    let domain_document = packages.values().next().expect("one model package");
    let documents: Vec<(DocumentRef, Vec<u8>)> = values
        .iter()
        .enumerate()
        .map(|(index, value)| {
            document_ref_and_bytes(&format!("replay-counter-{index}"), |label| {
                snapshot(label, "current", &[counter("c1", *value)])
            })
        })
        .collect();
    let document_refs: Vec<_> = documents
        .iter()
        .map(|(document, _)| ObservedTemporalStep {
            document: document.clone(),
        })
        .collect();
    let target = ReplayTarget::state_clause(
        crate::QualifiedName::new(vec![Identifier::new(name).expect("fixture name")])
            .expect("qualified name"),
    );
    let mut wire = super::frame_replay::request_from_package(
        compiled.emitted.package().bytes(),
        &source_bytes,
        &domain_document.to_json_bytes(),
        &documents,
        target.clone(),
    );
    wire.replay_target.over = Some(ReplayOverBinding {
        population: fsl_semantics::model::key::PopulationKey::decode(fixture::id("counters")),
        key: "c1".to_owned(),
    });
    let kind = match expectation {
        ObservedReplayExpectation::Formula => crate::ObservedTemporalKind::Formula,
        ObservedReplayExpectation::Undefined(cause) => {
            let locus = clause_node
                .clause()
                .formula()
                .nodes()
                .iter()
                .position(|node| {
                    matches!(node, filament_checked::model::temporal::FormulaNode::Holds)
                })
                .and_then(|index| clause_node.clause().formula().node_id(index))
                .map(|node| {
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(node.index())
                })
                .expect("the formula has a holds atom");
            crate::ObservedTemporalKind::UndefinedEvaluation {
                locus: fsl_eval::temporal::ObservedLocus::Atom(locus),
                cause,
            }
        }
        ObservedReplayExpectation::UndefinedAtNode(cause, index) => {
            let locus = clause_node
                .clause()
                .formula()
                .node_id(index)
                .map(|node| {
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(node.index())
                })
                .expect("the formula node exists");
            crate::ObservedTemporalKind::UndefinedEvaluation {
                locus: fsl_eval::temporal::ObservedLocus::Atom(locus),
                cause,
            }
        }
    };
    let payload = fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample {
        prefix: document_refs,
        loop_start,
        fairness: clause_node.clause().fairness().to_vec(),
        interval: match &kind {
            crate::ObservedTemporalKind::Formula => {
                clause_facts.operators().iter().find_map(|operator| {
                    match operator.interval.as_ref() {
                        Some(filament_checked::model::temporal::CheckedInterval::Steps(
                            interval,
                        )) => Some(*interval),
                        _ => None,
                    }
                })
            }
            crate::ObservedTemporalKind::UndefinedEvaluation { .. } => None,
        },
        kind,
        trace_position: fsl_eval::temporal::TemporalPosition::new(position),
    };
    let packet = WitnessPacket::<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample> {
        obligation_identity: Some(wire.obligation_identity.clone()),
        occurrence_key: Some(occurrence),
        clause_node: Some(node),
        replay_target: target
            .try_into()
            .expect("the fixture replay target is external"),
        profile_selections: Some(Vec::new()),
        run_limits: Some(wire.accounting_limits),
        declared_domains: Some(Vec::new()),
        backend: Some("kani-backend-1".to_owned()),
        trace_position: Some(Some(TracePosition::new(position.to_string()))),
        source: Some(crate::EnvelopeSource::Witness(
            Witness::parse("<<<assertion|temporal_harness|temporal|>>>").unwrap(),
        )),
        family_payload: Some(payload),
    };
    let envelope = WitnessEnvelope::reconstruct(packet, crate::ReplayLimits::default())
        .expect("the typed temporal envelope reconstructs");
    wire.source = ReplaySource::ObservedTemporal(Box::new(envelope));
    ObservedReplayInput {
        wire,
        temporal_selections,
    }
}

fn rewrite_observed_payload(
    wire: ObservedReplayInput,
    rewrite: impl FnOnce(&mut fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample),
) -> ObservedReplayInput {
    rewrite_observed_packet(wire, |packet| {
        rewrite(
            packet
                .family_payload
                .as_mut()
                .expect("the envelope carries its temporal payload"),
        );
    })
}

fn rewrite_observed_packet(
    mut wire: ObservedReplayInput,
    rewrite: impl FnOnce(&mut crate::WitnessPacket<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>),
) -> ObservedReplayInput {
    let crate::ReplaySource::ObservedTemporal(envelope) = &wire.source else {
        unreachable!("the helper constructs an observed source");
    };
    let mut packet = envelope.to_packet().expect("external target encodes");
    rewrite(&mut packet);
    let envelope = fsl_replay_base::witness::WitnessEnvelope::<fsl_replay_base::model_check::counterexample::ObservedTemporalCounterexample>::reconstruct(
        packet,
        crate::ReplayLimits::default(),
    )
    .expect("the changed payload remains a complete envelope");
    wire.source = crate::ReplaySource::ObservedTemporal(Box::new(envelope));
    wire
}

/// `Bounded` (`eventually[0,1] holds(c.value = 2)`) over `Finite` 0, 1, 2 is
/// a violation at position 0.
#[trace("TC-840", "FR-330-AC-1")]
#[test]
fn a_bounded_clause_over_a_finite_trace_violates_at_its_position() {
    let report = report(finite(Unit::Bounded, "Bounded", &[0, 1, 2]));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    match outcome(&report) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_eq!(report.disposition.category(), Category::Violation);
    assert_eq!(exit_code(&report), 10);
}

/// FR-330-AC-5 / TC-847: the third value makes the integer modulo divisor
/// zero, and the undefined evaluation is reported as the temporal violation
/// at position 2.
#[trace("TC-847", "FR-330-AC-5")]
#[test]
fn an_undefined_evaluation_over_a_finite_trace_is_a_violation_at_its_position() {
    let report = report(finite(Unit::Undefined, "Undefined", &[0, 1, 2]));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert!(matches!(
        outcome(&report),
        TemporalVerdict::Undefined { at: 2, .. }
    ));
    assert_eq!(report.disposition.category(), Category::Violation);
    assert_eq!(exit_code(&report), 10);
}

/// FR-330-AC-8: FR-194 refuses a window aggregate over a model subject, so
/// FR-327-AC-7's clause written over the model `Counter` compiles to a
/// refusal at the `count` term and no run reaches the evaluator. The clause's
/// `InsufficientData` outcome over a non-model subject is FR-327-AC-7's.
#[trace("TC-847", "FR-330-AC-8")]
#[test]
fn a_window_aggregate_over_a_model_subject_is_refused_at_compile() {
    let request = finite(Unit::AggregateModel, "Window", &[0, 1, 2]);
    let text = match &request.source {
        ClauseRunSource::Program { bytes, .. } => String::from_utf8(bytes.clone()).expect("utf-8"),
        _ => panic!("a program source"),
    };
    let report = run_clause(request).expect("a well-formed request always reports");
    assert_eq!(report.disposition.stage(), ClauseRunStage::Compile);
    assert_eq!(report.disposition.category(), Category::Unsupported);
    assert_eq!(report.disposition.category().exit_code(), 21);
    let ClauseDisposition::Compile(refusal) = &report.disposition else {
        panic!("expected a compile refusal, got {:?}", report.disposition);
    };
    let CompileRefusal::Check { refusals } = refusal.as_ref() else {
        panic!("expected a checker refusal, got {refusal:?}");
    };
    let [only] = refusals.as_slice() else {
        panic!("one refusal, not {refusals:?}");
    };
    let CheckCause::Temporal(cause) = &*only.cause else {
        panic!("a temporal cause, not {:?}", only.cause);
    };
    let TemporalCause::AggregateModelSubject { span } = cause.as_ref() else {
        panic!("the model-subject refusal, not {cause:?}");
    };
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::UnsupportedConstruct, "expression-form")
    );
    assert!(
        text[span.start..span.end].starts_with("count where holds(c.value != 2)"),
        "{}",
        &text[span.start..span.end]
    );
}

/// `Reaches` over the same `Finite` trace 0, 1, 2 is a good prefix: success,
/// exit 0, truth `true` (FR-328). Over the `Finite` trace 0, 1, which neither
/// satisfies nor violates it for every extension, it is pending: the
/// catalog's pending, exit 0, no truth. Over a lasso with loop 0, 1 it
/// violates at position 0; over a lasso with loop 0, 1, 2 it holds.
#[trace("TC-840", "FR-330-AC-2")]
#[trace("TC-769", "FR-285-AC-9")]
#[test]
fn an_infinite_trace_clause_settles_a_good_prefix_pends_the_rest_and_reads_a_lasso_exactly() {
    let good = report(finite(Unit::Infinite, "Reaches", &[0, 1, 2]));
    assert!(matches!(outcome(&good), TemporalVerdict::Holds));
    assert_eq!(good.disposition.category(), Category::Success);
    assert_eq!(exit_code(&good), 0);
    assert_eq!(good.disposition.truth(), Some(true));

    let pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    assert!(matches!(outcome(&pending), TemporalVerdict::Pending));
    assert_eq!(pending.disposition.category(), Category::Pending);
    assert_eq!(exit_code(&pending), 0);
    assert_eq!(pending.disposition.truth(), None);

    let violated = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1]));
    match outcome(&violated) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };

    let holds = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]));
    assert!(matches!(outcome(&holds), TemporalVerdict::Holds));
    assert_eq!(holds.disposition.category(), Category::Success);
    assert_eq!(exit_code(&holds), 0);
    assert_eq!(holds.disposition.truth(), Some(true));
}

/// A name that selects nothing reports at `select`; a bounded clause over a
/// lasso, an `over` naming key `ghost` and a lasso with an empty loop report
/// at `admit`, `admit` and `evaluate`.
#[trace("TC-840", "FR-330-AC-3")]
#[test]
fn a_selection_that_cannot_run_reports_its_stage_and_cause() {
    let absent = report(finite(Unit::Infinite, "Absent", &[0, 1, 2]));
    assert_eq!(absent.disposition.stage(), ClauseRunStage::Select);
    assert!(
        matches!(&absent.disposition, ClauseDisposition::MissingName { name } if name == "Absent"),
        "{:?}",
        absent.disposition
    );

    let bounded_lasso = report(lasso(Unit::Bounded, "Bounded", 0, &[0, 1, 2]));
    assert_trace_refused(&bounded_lasso, ClauseRunStage::Admit, "trace-kind-mismatch");

    let ghost = report(ghost());
    assert_eq!(ghost.disposition.stage(), ClauseRunStage::Admit);
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &ghost.disposition else {
        panic!("expected an admission refusal, got {:?}", ghost.disposition);
    };
    assert_eq!(
        (record.catalog.code(), record.catalog.cause()),
        ("invalid_runtime_input", "wrong-role-mapping")
    );

    let empty_loop = report(lasso(Unit::Infinite, "Reaches", 3, &[0, 1, 2]));
    assert_trace_refused(&empty_loop, ClauseRunStage::Evaluate, "empty-lasso-loop");
}

/// `Reaches` over the loop 0, 1, 2 with no work budget is incomplete, exit
/// 22; every request of AC-1 to AC-3 reports the same twice.
#[trace("TC-840", "FR-330-AC-4")]
#[test]
fn a_zero_work_budget_is_incomplete_and_a_repeated_run_reports_equal() {
    let mut starved = lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]);
    starved.accounting = default_accounting(0);
    let starved = report(starved);
    assert!(
        matches!(outcome(&starved), TemporalVerdict::Incomplete(_)),
        "{:?}",
        starved.disposition
    );
    assert_eq!(starved.disposition.category(), Category::Incomplete);
    assert_eq!(exit_code(&starved), 22);

    let requests: [fn() -> ClauseRunRequest; 8] = [
        || finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        || finite(Unit::Infinite, "Reaches", &[0, 1, 2]),
        || lasso(Unit::Infinite, "Reaches", 0, &[0, 1]),
        || lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]),
        || finite(Unit::Infinite, "Absent", &[0, 1, 2]),
        || lasso(Unit::Bounded, "Bounded", 0, &[0, 1, 2]),
        ghost,
        || lasso(Unit::Infinite, "Reaches", 3, &[0, 1, 2]),
    ];
    for build in requests {
        assert_eq!(
            format!("{:?}", report(build())),
            format!("{:?}", report(build()))
        );
    }
}

/// `Fair` (`always eventually holds(c.value = 2)` under `fair weak noop`)
/// over a lasso is unsupported: an observed trace carries no enabledness.
///
/// The report carries the outcome, not a catalog code: the FR-267 writer
/// derives the wire cause `unsupported_projection`/`missing-fairness-premise`
/// from `MissingFairnessPremise`.
#[trace("TC-848", "FR-330-AC-6")]
#[test]
fn a_fairness_premise_over_a_supplied_trace_is_unsupported() {
    let report = report(lasso(Unit::Infinite, "Fair", 0, &[0, 1, 2]));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    let TemporalVerdict::MissingFairnessPremise { constraint } = outcome(&report) else {
        panic!("expected a missing premise, got {:?}", report.disposition);
    };
    assert_eq!(constraint.kind(), FairnessKind::Weak);
    assert_eq!(constraint.granularity(), FairnessGranularity::Whole);
    assert_eq!(constraint.operation().name(), "noop");
    assert_eq!(report.disposition.category(), Category::Unsupported);
    assert_eq!(exit_code(&report), 21);
}

/// FR-109-AC-13: a completed temporal verdict reports its consequent source
/// events as the typed temporal refusal, not an empty list; a pending verdict
/// completes no truth and reports them unavailable.
#[trace("TC-1269", "FR-109-AC-13")]
#[test]
fn a_temporal_run_refuses_consequent_events_typed() {
    use fsl_replay_spine::spine::{ConsequentEventRefusal, ConsequentSourceEvents};
    let held = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]));
    assert_eq!(held.disposition.truth(), Some(true));
    assert_eq!(
        held.consequent_source_events,
        ConsequentSourceEvents::Refused(ConsequentEventRefusal::Temporal)
    );
    let violated = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1]));
    assert_eq!(
        violated.consequent_source_events,
        ConsequentSourceEvents::Refused(ConsequentEventRefusal::Temporal)
    );
    let pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    assert_eq!(pending.disposition.truth(), None);
    assert_eq!(
        pending.consequent_source_events,
        ConsequentSourceEvents::Unavailable
    );
}

/// `Reaches` run at S6a on a lasso where it holds is evidence for that trace
/// only: it settles no truth and derives no witness, so nothing joins it to a
/// requested item. This is the report half of FR-332-AC-4; the accounting
/// record half does not exist in FSL yet, so the test is not tagged.
#[test]
fn a_clause_run_over_a_trace_settles_no_item() {
    // FR-266's Temporal row: the verdict is decided over the whole trace
    // (`closed-scope`), and no separating witness is derived.
    let held = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]));
    assert!(matches!(outcome(&held), TemporalVerdict::Holds));
    assert_eq!(held.basis, SettlementBasis::ClosedScope);
    assert!(held.witness.is_none());

    let violated = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1]));
    assert_eq!(violated.basis, SettlementBasis::ClosedScope);
    assert!(violated.witness.is_none());
}

/// A temporal refusal's category comes from its own catalog code: a malformed
/// trace is a refusal, a profile the evaluator does not read is unsupported
/// (exit 21), and a broken invariant is an internal failure (exit 30).
#[test]
fn a_temporal_refusal_takes_its_category_from_its_catalog_code() {
    use filament_checked::model::temporal::TemporalProfile;
    let category = |refusal| ClauseDisposition::TemporalRefusal(refusal).category();
    assert_eq!(category(TemporalTraceRefusal::EmptyLoop), Category::Refusal);
    assert_eq!(
        category(TemporalTraceRefusal::ProfileNotEvaluated {
            profile: TemporalProfile::TimestampedEventFiniteWindow
        }),
        Category::Unsupported
    );
    assert_eq!(
        category(TemporalTraceRefusal::Fault(
            filament_semantic_value::catalog::InternalFault::new("temporal", "broken")
        )),
        Category::InternalFailure
    );
}

/// FR-501-AC-1/2 (TC-1295): timestamp distances select a sparse finite
/// window, and a closed window does not synthesize a false tail.
#[trace("TC-1295", "FR-501-AC-1", "FR-501-AC-2", "FR-043-AC-2", "FR-043-AC-4")]
#[test]
fn timestamped_windows_use_ticks_and_close_without_false_extension() {
    let outside = report(timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5)));
    assert_eq!(outside.disposition.stage(), ClauseRunStage::Evaluate);
    assert!(matches!(outcome(&outside), TemporalVerdict::Holds));
    assert_eq!(outside.usage.temporal_visits, 7);

    let boundary = report(timestamped(&[0, 5], &[0, 1], 5, Some(5)));
    assert!(matches!(outcome(&boundary), TemporalVerdict::Holds));

    let sparse = report(timestamped(&[0], &[1], 1, Some(1)));
    assert!(matches!(outcome(&sparse), TemporalVerdict::Holds));

    let excluded = report(timestamped(&[0, 6], &[0, 1], 6, Some(6)));
    match outcome(&excluded) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };

    let bound_one = report(timestamped_with(
        Unit::TimestampedOne,
        &[0, 2],
        &[0, 1],
        2,
        Some(2),
    ));
    match outcome(&bound_one) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };

    let bound_two = report(timestamped_with(
        Unit::TimestampedTwo,
        &[0, 2],
        &[0, 1],
        2,
        Some(2),
    ));
    assert!(matches!(outcome(&bound_two), TemporalVerdict::Holds));

    let empty_exists = report(timestamped_with(
        Unit::TimestampedLaterEventually,
        &[0],
        &[1],
        3,
        Some(3),
    ));
    match outcome(&empty_exists) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };

    let empty_forall = report(timestamped_with(
        Unit::TimestampedLaterAlways,
        &[0],
        &[1],
        3,
        Some(3),
    ));
    assert!(matches!(outcome(&empty_forall), TemporalVerdict::Holds));
}

/// FR-501-AC-3 (TC-1295): an open future window remains pending until its
/// deadline, while a witness already inside it is decisive.
#[trace("TC-1295", "FR-501-AC-3", "FR-043-AC-11")]
#[test]
fn timestamped_windows_pending_and_decisive_witnesses() {
    let pending = report(timestamped(&[0, 1], &[0, 0], 1, Some(1)));
    match outcome(&pending) {
        TemporalVerdict::PendingWindow {
            at: actual_at,
            deadline: actual_deadline,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(actual_deadline, &(5));
        }
        actual => panic!("expected PendingWindow, got {actual:?}"),
    };
    assert_eq!(pending.category_label(), "pending");

    let settled = report(timestamped(&[0, 1], &[0, 0], 5, Some(5)));
    match outcome(&settled) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };

    let witness = report(timestamped(&[0, 1], &[0, 1], 1, Some(1)));
    assert!(matches!(outcome(&witness), TemporalVerdict::Holds));

    let incomplete = report(timestamped(&[0, 1], &[0, 0], 5, None));
    match outcome(&incomplete) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::IncompleteInput)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };
    assert_eq!(incomplete.category_label(), "indeterminate");

    let incomplete_universal = report(timestamped_with(
        Unit::TimestampedAlwaysFive,
        &[0],
        &[1],
        5,
        None,
    ));
    match outcome(&incomplete_universal) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::IncompleteInput)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };

    let short_completeness = report(timestamped_with(
        Unit::TimestampedLaterEventually,
        &[0],
        &[1],
        3,
        Some(2),
    ));
    match outcome(&short_completeness) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::IncompleteInput)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };

    let on_each_false_then_pending = report(timestamped_with(
        Unit::TimestampedEach,
        &[0, 10],
        &[0, 0],
        10,
        Some(10),
    ));
    match outcome(&on_each_false_then_pending) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };

    let on_each_pending = report(timestamped_with(
        Unit::TimestampedEach,
        &[0, 10],
        &[1, 0],
        10,
        Some(10),
    ));
    match outcome(&on_each_pending) {
        TemporalVerdict::PendingWindow {
            at: actual_at,
            deadline: actual_deadline,
        } => {
            assert_eq!(actual_at, &(1));
            assert_eq!(actual_deadline, &(12));
        }
        actual => panic!("expected PendingWindow, got {actual:?}"),
    };
}

/// FR-330-AC-9 (TC-1295): only the finite-window profile reads timestamped
/// input, and it rejects a position-only trace at admission.
#[trace("TC-1295", "FR-330-AC-9")]
#[test]
fn timestamped_profile_and_trace_shape_must_match() {
    let timestamped_clause_on_positions = request(
        Unit::Timestamped,
        |labels| ClauseRunSelection::Temporal {
            name: "Window".to_owned(),
            trace: TraceInput::Finite(labels.to_vec()),
            over: over("c1"),
            ledger: None,
        },
        &[1],
    );
    let first_report = report(timestamped_clause_on_positions);
    assert_trace_refused(&first_report, ClauseRunStage::Admit, "trace-kind-mismatch");

    let position_clause_on_timestamps = request(
        Unit::Bounded,
        |labels| ClauseRunSelection::Temporal {
            name: "Bounded".to_owned(),
            trace: TraceInput::Timestamped {
                observations: labels
                    .iter()
                    .map(|document| fsl_replay_spine::spine::TimestampedObservation {
                        document: document.clone(),
                        stamp: 0,
                        order_key: None,
                    })
                    .collect(),
                progress: fsl_foundation::progress::ProgressAssertion {
                    watermark: 0,
                    completeness: Some(0).map_or(
                        fsl_foundation::progress::ProgressCompleteness::Incomplete,
                        |through| fsl_foundation::progress::ProgressCompleteness::Complete {
                            through,
                        },
                    ),
                    scope: fsl_foundation::progress::ProgressClosure::Closed,
                    execution: fsl_foundation::progress::ProgressClosure::Closed,
                },
                window: Box::new(fsl_replay_spine::spine::TimestampedWindow {
                    binding: Some(finite_window_binding()),
                    authoritative_origin: true,
                    cover: None,
                    missing_valuations: Vec::new(),
                    late: Default::default(),
                }),
            },
            over: over("c1"),
            ledger: None,
        },
        &[1],
    );
    let second_report = report(position_clause_on_timestamps);
    assert_trace_refused(&second_report, ClauseRunStage::Admit, "trace-kind-mismatch");
}

/// FR-501-AC-11/FR-285 (TC-1295): temporal-only result classes retain their
/// category and exit semantics through the FSL-local spine report.
#[trace("TC-1295", "FR-501-AC-11")]
#[test]
fn finite_window_report_preserves_pending_and_indeterminate_exit_classes() {
    let true_report = report(timestamped(&[0, 5], &[0, 1], 5, Some(5)));
    assert_eq!(true_report.category_label(), "success");
    assert_eq!(exit_code(&true_report), 0);

    let false_report = report(timestamped(&[0], &[0], 5, Some(5)));
    assert_eq!(false_report.category_label(), "violation");
    assert_eq!(exit_code(&false_report), 10);

    let pending = report(timestamped(&[0], &[0], 1, Some(1)));
    assert_eq!(pending.category_label(), "pending");
    assert_eq!(exit_code(&pending), 0);

    let indeterminate = report(timestamped(&[0], &[0], 5, None));
    assert_eq!(indeterminate.category_label(), "indeterminate");
    assert_eq!(exit_code(&indeterminate), 11);

    let indeterminate = || TemporalVerdict::Indeterminate {
        at: 0,
        reason: fsl_replay_spine::spine::TemporalIndeterminateReason::MissingValuation {
            position: 1,
            atom: "holds(c.value > 0)".to_owned(),
            instance: None,
            also_held_by: Vec::new(),
        },
    };
    let outcomes = [indeterminate(), TemporalVerdict::Violated { at: 0 }];
    assert_eq!(fsl_replay_spine::spine::temporal_batch_exit_code(&outcomes), 10);
    let outcomes = [indeterminate(), TemporalVerdict::Holds];
    assert_eq!(fsl_replay_spine::spine::temporal_batch_exit_code(&outcomes), 11);
}

/// FR-501-AC-9 (TC-1295): counter-tick cover comparisons preserve the
/// half-open endpoints, and an eligible witness whose cover straddles the
/// interval bound is indeterminate.
#[trace("TC-1295", "FR-501-AC-9")]
#[test]
fn timestamped_counter_cover_uses_half_open_boundary_rules() {
    use fsl_eval::temporal::{ClockCover, Containment};

    let exact = ClockCover::Exact;
    let counter0 = ClockCover::Counter { uncertainty: 0 };
    let counter1 = ClockCover::Counter { uncertainty: 1 };
    // Every vector of FSpec's tick-cover file, read at test time: the
    // expected value of each is the file's.
    // A required input: the conformance vectors are FSpec's, and a run
    // without them proves nothing.
    let document: serde_json::Value = serde_json::from_slice(
        filament_specification::published_file(
            "proposals/checked-package-v2/tick-cover-vectors.json",
        )
        .expect("pinned FSpec publishes tick-cover vectors"),
    )
    .expect("the vectors parse");
    let cases = document["cases"].as_array().expect("cases");
    assert_eq!(cases.len(), 15);
    for case in cases {
        let id = case["id"].as_str().expect("id");
        let cover = ClockCover::Counter {
            uncertainty: case["uncertainty"].as_u64().expect("uncertainty"),
        };
        match case["kind"].as_str().expect("kind") {
            "within_bound" => {
                let got = cover.within_bound(
                    case["bound"].as_i64().expect("bound"),
                    case["request_tick"].as_u64().expect("request"),
                    case["ack_tick"].as_u64().expect("ack"),
                );
                let want = match case["expected"].as_str().expect("expected") {
                    "true" => Containment::True,
                    "false" => Containment::False,
                    _ => Containment::Indeterminate,
                };
                assert_eq!(got, want, "{id}");
            }
            _ => assert_eq!(
                cover.definitely_before(
                    case["a_tick"].as_u64().expect("a"),
                    case["b_tick"].as_u64().expect("b"),
                ),
                case["expected"].as_bool().expect("expected"),
                "{id}"
            ),
        }
    }

    assert_eq!(exact.within_bound(0, 3000, 3000), Containment::True);

    fn request(ack_tick: u64, cover: ClockCover) -> ClauseRunRequest {
        let mut request = timestamped(&[0, ack_tick], &[1, 2], ack_tick.max(3_010), Some(3_010));
        let bytes = program_source_bytes(&mut request);
        let source = String::from_utf8(bytes.clone()).unwrap();
        *bytes = source
            .replace(
                "eventually[0,5] holds(c.value > 0)",
                "holds(c.value = 1) implies eventually[0,3000] holds(c.value = 2)",
            )
            .into_bytes();
        let trace = timestamped_trace_mut(&mut request);
        trace.window.cover = Some(spine_cover(cover));
        request
    }

    assert!(matches!(
        outcome(&report(request(2_998, counter0))),
        TemporalVerdict::Holds
    ));
    match outcome(&report(request(3_000, counter0))) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::StraddlesBound)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };
    match outcome(&report(request(3_001, counter0))) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert!(matches!(
        outcome(&report(request(3_000, exact))),
        TemporalVerdict::Holds
    ));
    assert!(matches!(
        outcome(&report(request(2_997, counter1))),
        TemporalVerdict::Holds
    ));
    match outcome(&report(request(2_998, counter1))) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::StraddlesBound)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };
    match outcome(&report(request(3_003, counter1))) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
}

/// FR-501-AC-4 (TC-1295): an unresolved atom reading is a possibility, a
/// later witness can settle around it, and differing same-stamp readings are
/// reported as conflicting valuation.
#[trace("TC-1295", "FR-501-AC-4", "FR-043-AC-7")]
#[test]
fn timestamped_missing_and_conflicting_atom_readings_are_indeterminate() {
    fn missing(values: &[i64], watermark: u64) -> ClauseRunReport {
        let mut request = timestamped(&[0, 2, 5], values, watermark, Some(5));
        let trace = timestamped_trace_mut(&mut request);
        trace
            .window
            .missing_valuations
            .push(fsl_replay_spine::spine::TimestampedMissingValuation {
                position: 1,
                atom: 1,
            });
        report(request)
    }

    let missing_closed = missing(&[0, 2, 0], 5);
    match outcome(&missing_closed) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::MissingValuation {
                    position: 1,
                    atom: "holds(c.value > 0)".to_owned(),
                    instance: None,
                    also_held_by: Vec::new(),
                })
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };
    match outcome(&missing(&[0, 2, 0], 3)) {
        TemporalVerdict::PendingWindow {
            at: actual_at,
            deadline: actual_deadline,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(actual_deadline, &(5));
        }
        actual => panic!("expected PendingWindow, got {actual:?}"),
    };
    assert!(matches!(
        outcome(&missing(&[0, 2, 1], 5)),
        TemporalVerdict::Holds
    ));

    // Observations that share a stamp are readings of one instant: differing
    // readings of the atom are a conflict, named at the lowest canonical
    // position of the stamp, whatever order they were listed in.
    let conflicting = report(timestamped(&[0, 2, 2, 5], &[0, 1, 0, 0], 5, Some(5)));
    let conflict = TemporalVerdict::Indeterminate {
        at: 0,
        reason: fsl_replay_spine::spine::TemporalIndeterminateReason::ConflictingValuation {
            position: 1,
            atom: "holds(c.value > 0)".to_owned(),
        },
    };
    assert_temporal_metadata(outcome(&conflicting), &conflict);
    let reversed = report(listed_in(
        timestamped(&[0, 2, 2, 5], &[0, 1, 0, 0], 5, Some(5)),
        &[3, 2, 1, 0],
    ));
    assert_temporal_metadata(outcome(&reversed), &conflict);
    assert_eq!(
        window_report(&reversed).identity,
        window_report(&conflicting).identity
    );
    // A later witness settles around the conflict.
    let later_witness = report(timestamped(&[0, 2, 2, 5], &[0, 1, 0, 1], 5, Some(5)));
    assert!(matches!(outcome(&later_witness), TemporalVerdict::Holds));
}

/// FR-501-AC-23 (TC-1295 row 37): equal readings at one stamp are not a
/// conflict.
#[trace("TC-1295", "FR-501-AC-23")]
#[test]
fn timestamped_equal_readings_at_one_stamp_are_not_a_conflict() {
    let report = report(timestamped(&[0, 2, 2, 5], &[0, 1, 1, 0], 5, Some(5)));
    assert!(matches!(outcome(&report), TemporalVerdict::Holds));
}

/// FR-501-AC-22, AC-24, AC-25 (TC-1295 rows 36, 38, 39): the cover comes from
/// the trace input and defaults to `Exact`; the execution closure is carried
/// and does not change the verdict.
#[trace("TC-1295", "FR-501-AC-22")]
#[trace("TC-1295", "FR-501-AC-24")]
#[trace("TC-1295", "FR-501-AC-25")]
#[test]
fn timestamped_cover_and_execution_come_from_the_trace_input() {
    use fsl_eval::temporal::ClockCover;
    use fsl_foundation::progress::ProgressClosure as Closure;
    let handshake = |ack: u64, watermark: u64, through: u64, cover: Option<ClockCover>| {
        let request = with_clause_body(
            timestamped(&[0, ack], &[1, 2], watermark, Some(through)),
            "holds(c.value = 1) implies eventually[0,3000] holds(c.value = 2)",
        );
        report(timestamped_changed(request, |trace| {
            trace.window.cover = cover.map(spine_cover)
        }))
    };
    // AC-22: no cover is `Exact`.
    assert!(matches!(
        outcome(&handshake(2_998, 3_001, 3_001, None)),
        TemporalVerdict::Holds
    ));
    assert!(matches!(
        outcome(&handshake(3_000, 3_001, 3_001, None)),
        TemporalVerdict::Holds
    ));
    match outcome(&handshake(3_001, 3_001, 3_001, None)) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    // AC-24: a supplied cover is the one used.
    let counter = Some(ClockCover::Counter { uncertainty: 1 });
    let supplied = handshake(3_500, 3_001, 3_002, counter);
    let exact = handshake(3_500, 3_001, 3_002, Some(ClockCover::Exact));
    match outcome(&supplied) {
        TemporalVerdict::PendingWindow {
            at: actual_at,
            deadline: actual_deadline,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(actual_deadline, &(3_002));
        }
        actual => panic!("expected PendingWindow, got {actual:?}"),
    };
    match outcome(&exact) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_ne!(
        window_report(&supplied).identity,
        window_report(&exact).identity
    );
    // AC-25: the execution closure is carried and changes no verdict.
    let closed = report(timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5)));
    let open = report(timestamped_changed(
        timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5)),
        |trace| trace.progress.execution = fsl_foundation::progress::ProgressClosure::Open,
    ));
    assert_temporal_metadata(outcome(&open), outcome(&closed));
    assert_eq!(window_report(&closed).premises.execution, Closure::Closed);
    assert_eq!(window_report(&open).premises.execution, Closure::Open);
}

/// FR-501-AC-12 (TC-1295): a closed `[0,5]` existential on stamps 0,2,5
/// charges one root visit, three atom reads and three scan positions.
#[trace("TC-1295", "FR-501-AC-12")]
#[test]
fn timestamped_window_charges_exact_visits_and_stops_on_the_denied_visit() {
    let full = report(timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5)));
    assert!(matches!(outcome(&full), TemporalVerdict::Holds));
    assert_eq!(full.usage.temporal_visits, 7);
    let work = full
        .usage
        .evaluation_consumed
        .iter()
        .find(|(kind, _)| *kind == filament_exact::LimitKind::WorkUnits)
        .map(|(_, consumed)| *consumed)
        .unwrap();

    // Every ceiling below the run's work denies a charge and returns no truth
    // value; a ceiling of zero denies the first, a `temporal.visit`.
    for ceiling in 0..work {
        let mut starved = timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5));
        starved.accounting.work_units = ceiling;
        let starved = report(starved);
        let TemporalVerdict::Incomplete(incomplete) = outcome(&starved) else {
            panic!("ceiling {ceiling}: {:?}", starved.disposition);
        };
        assert_eq!(starved.disposition.truth(), None);
        if ceiling == 0 {
            assert_eq!(
                incomplete.charge_point,
                filament_exact::ChargePoint::TemporalVisit
            );
        }
    }

    let mut seven = timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5));
    seven.accounting.work_units = work;
    let seven = report(seven);
    assert!(matches!(outcome(&seven), TemporalVerdict::Holds));
    assert_eq!(seven.usage.temporal_visits, 7);

    let full_siblings = report(timestamped_with(
        Unit::TimestampedEach,
        &[0, 10],
        &[0, 0],
        12,
        Some(12),
    ));
    match outcome(&full_siblings) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    let total_work = full_siblings
        .usage
        .evaluation_consumed
        .iter()
        .find(|(kind, _)| *kind == filament_exact::LimitKind::WorkUnits)
        .map(|(_, consumed)| *consumed)
        .unwrap();
    let mut preserved_first = false;
    for ceiling in 0..total_work {
        let mut request = timestamped_with(Unit::TimestampedEach, &[0, 10], &[0, 0], 12, Some(12));
        request.accounting.work_units = ceiling;
        let partial = report(request);
        if matches!(outcome(&partial), TemporalVerdict::Violated { at: 0 })
            && partial.usage.temporal_visits < full_siblings.usage.temporal_visits
        {
            preserved_first = true;
            break;
        }
    }
    assert!(
        preserved_first,
        "a settled first activation survives a later denied charge"
    );
}

/// FR-501-AC-7/18 (TC-1295): order-sensitive operators require comparable
/// authority-scoped keys for equal stamps; insertion order does not decide
/// an ordered reading.
#[trace("TC-1295", "FR-501-AC-7", "FR-043-AC-5")]
#[test]
fn order_sensitive_equal_stamps_require_one_authority_and_sort_by_key() {
    fn until_request(values: &[i64]) -> ClauseRunRequest {
        let mut request = timestamped(&[0, 1, 1], values, 1, Some(1));
        let bytes = program_source_bytes(&mut request);
        let source = String::from_utf8(bytes.clone()).unwrap();
        *bytes = source
            .replace(
                "eventually[0,5] holds(c.value > 0)",
                "holds(c.value > 0) until[0,1] holds(c.value = 2)",
            )
            .into_bytes();
        request
    }
    fn set_keys(request: &mut ClauseRunRequest, keys: &[(&str, i64)]) {
        let trace = timestamped_trace_mut(request);
        for (position, (authority, key)) in trace.positions.iter_mut().zip(keys) {
            position.order_key = Some(fsl_replay_spine::spine::TimestampedOrderKey {
                authority: (*authority).to_owned(),
                key: *key,
            });
        }
    }

    let refused = report(until_request(&[1, 0, 2]));
    assert!(matches!(
        refused.disposition,
        ClauseDisposition::TemporalRefusal(TemporalTraceRefusal::SameStampOrderUnavailable {
            position: 2,
        })
    ));

    let mut ordered = until_request(&[1, 0, 2]);
    set_keys(&mut ordered, &[("ledger", 0), ("ledger", 1), ("ledger", 2)]);
    let ordered = report(ordered);

    let mut reversed = until_request(&[1, 0, 2]);
    set_keys(
        &mut reversed,
        &[("ledger", 0), ("ledger", 1), ("ledger", 2)],
    );
    let trace = timestamped_trace_mut(&mut reversed);
    trace.positions.swap(1, 2);
    let reversed = report(reversed);
    assert_temporal_metadata(outcome(&ordered), outcome(&reversed));

    let mut incomparable = until_request(&[1, 0, 2]);
    set_keys(
        &mut incomparable,
        &[("ledger-a", 0), ("ledger-a", 1), ("ledger-b", 2)],
    );
    assert!(matches!(
        report(incomparable).disposition,
        ClauseDisposition::TemporalRefusal(TemporalTraceRefusal::SameStampOrderUnavailable {
            position: 2,
        })
    ));
}

/// FR-501-AC-8 (TC-1295): a past window before a history cutoff is
/// indeterminate only when the represented history does not decide it.
#[trace("TC-1295", "FR-501-AC-8", "FR-043-AC-9")]
#[test]
fn timestamped_past_windows_respect_history_cutoff() {
    fn once(values: &[i64], authoritative_origin: bool) -> ClauseRunReport {
        let mut request = timestamped_with(Unit::TimestampedOnce, &[3, 4], values, 4, Some(4));
        let trace = timestamped_trace_mut(&mut request);
        trace.window.authoritative_origin = authoritative_origin;
        report(request)
    }

    let cutoff = once(&[0, 0], false);
    match outcome(&cutoff) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::MissingHistory)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };
    match outcome(&once(&[0, 0], true)) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert!(matches!(
        outcome(&once(&[1, 0], false)),
        TemporalVerdict::Holds
    ));
}

/// FR-501-AC-10 (TC-1295): guarded finite-window activations run only where
/// their guard is true, with the same first-false ordering as unguarded runs.
#[trace("TC-1295", "FR-501-AC-10")]
#[test]
fn timestamped_guarded_on_each_activations_are_evaluated() {
    fn guarded(values: &[i64]) -> ClauseRunReport {
        let mut request = timestamped_with(Unit::TimestampedEach, &[0, 10], values, 12, Some(12));
        let bytes = program_source_bytes(&mut request);
        let source = String::from_utf8(bytes.clone()).unwrap();
        *bytes = source
            .replace(
                "on each (q: Counters::Counter) { eventually[0,2] holds(c.value > 0) }",
                "on each (q: Counters::Counter) when (q.value = 1) { eventually[0,2] holds(c.value > 1) }",
            )
            .into_bytes();
        report(request)
    }

    // Every guard is false over a closed, complete scope: no activation exists
    // (FR-044-AC-7), so the clause is inactive, not a true obligation.
    assert!(matches!(
        outcome(&guarded(&[0, 0])),
        TemporalVerdict::Inactive
    ));
    match outcome(&guarded(&[1, 0])) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
}

/// FR-337 and FR-330: an `on each ... when (g)` clause over a finite trace
/// evaluates its guard on the observed trace (no evaluator fault): over the
/// values 0, 1, 2 the guard holds at position 1 alone, where the property
/// holds; over 0, 1, 1 the property is violated at that position.
#[trace("TC-840", "FR-330-AC-1")]
#[test]
fn a_guarded_on_each_clause_over_a_finite_trace_is_evaluated_at_its_guard() {
    let report = report(finite(Unit::Guarded, "Guarded", &[0, 1, 2]));
    assert_eq!(report.disposition.stage(), ClauseRunStage::Evaluate);
    assert!(
        !matches!(outcome(&report), TemporalVerdict::Violated { .. }),
        "{:?}",
        report.disposition
    );
    let report = self::report(finite(Unit::Guarded, "Guarded", &[0, 1, 1]));
    match outcome(&report) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(1));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
}

/// The program source bytes of `request`, which these tests rewrite.
fn program_source_bytes(request: &mut ClauseRunRequest) -> &mut Vec<u8> {
    match &mut request.source {
        ClauseRunSource::Program { bytes, .. } => bytes,
        _ => panic!("a program source"),
    }
}

/// The spine's form of an evaluator cover.
fn spine_cover(cover: fsl_eval::temporal::ClockCover) -> fsl_replay_spine::spine::TimestampedCover {
    match cover {
        fsl_eval::temporal::ClockCover::Exact => fsl_replay_spine::spine::TimestampedCover::Exact,
        fsl_eval::temporal::ClockCover::Counter { uncertainty } => {
            fsl_replay_spine::spine::TimestampedCover::Counter { uncertainty }
        }
        fsl_eval::temporal::ClockCover::Bounded { uncertainty } => {
            fsl_replay_spine::spine::TimestampedCover::Bounded { uncertainty }
        }
    }
}

/// The parts of a request's timestamped trace a test changes.
struct TsMut<'a> {
    positions: &'a mut Vec<fsl_replay_spine::spine::TimestampedObservation>,
    progress: &'a mut fsl_foundation::progress::ProgressAssertion,
    window: &'a mut fsl_replay_spine::spine::TimestampedWindow,
}

/// The timestamped trace of `request`, by part.
fn timestamped_trace_mut(request: &mut ClauseRunRequest) -> TsMut<'_> {
    let ClauseRunSelection::Temporal {
        trace:
            TraceInput::Timestamped {
                observations,
                progress,
                window,
            },
        ..
    } = &mut request.selection
    else {
        panic!("a timestamped selection");
    };
    TsMut {
        positions: observations,
        progress,
        window,
    }
}

fn closure(closed: bool) -> fsl_foundation::progress::ProgressClosure {
    if closed {
        fsl_foundation::progress::ProgressClosure::Closed
    } else {
        fsl_foundation::progress::ProgressClosure::Open
    }
}

/// `request` with its timestamped trace changed by `change`.
fn timestamped_changed(
    mut request: ClauseRunRequest,
    change: impl FnOnce(&mut TsMut<'_>),
) -> ClauseRunRequest {
    let mut trace = timestamped_trace_mut(&mut request);
    change(&mut trace);
    request
}

fn window_report(report: &ClauseRunReport) -> crate::spine::clause::FiniteWindowReport {
    snapshot_window_report(
        report
            .finite_window
            .as_ref()
            .expect("a finite-window run carries its result report"),
    )
}

/// Assertion metadata only; the retained evaluator cause is never projected or copied.
fn snapshot_window_report(
    view: &crate::spine::clause::FiniteWindowReportView,
) -> crate::spine::clause::FiniteWindowReport {
    use crate::spine::clause::{FiniteWindowAssessment, FiniteWindowReportView};
    use fsl_replay_spine::spine::TimestampedCover;
    match view {
        FiniteWindowReportView::Owned(report) => report.clone(),
        FiniteWindowReportView::Shared(report) => {
            let evaluation = report.evaluation.as_inner();
            let premises = &evaluation.premises;
            crate::spine::clause::FiniteWindowReport {
                basis: view.basis(),
                support: evaluation
                    .support
                    .iter()
                    .map(|pair| {
                        let atom = pair.atom;
                        crate::spine::clause::FiniteWindowSupport {
                            position: pair.position.index(),
                            atom: report
                                .atom_names
                                .get(&atom)
                                .expect("support retains its name")
                                .clone(),
                        }
                    })
                    .collect(),
                atom_regions: report.atom_regions.clone(),
                named_atom_region: report.named_atom_region.clone(),
                premises: fsl_replay_spine::spine::FiniteWindowPremises {
                    scope: premises.scope.into(),
                    execution: premises.execution.into(),
                    assessment: match premises.assessment {
                        fsl_eval::temporal::Assessment::Completed => {
                            FiniteWindowAssessment::Completed
                        }
                        fsl_eval::temporal::Assessment::Failed => FiniteWindowAssessment::Failed,
                    },
                    completeness: premises.completeness.into(),
                    watermark: premises.watermark,
                    authoritative_origin: premises.lower_boundary
                        == fsl_eval::temporal::LowerBoundary::AuthoritativeOrigin,
                    cover: match premises.cover {
                        fsl_eval::temporal::ClockCover::Exact => TimestampedCover::Exact,
                        fsl_eval::temporal::ClockCover::Counter { uncertainty } => {
                            TimestampedCover::Counter { uncertainty }
                        }
                        fsl_eval::temporal::ClockCover::Bounded { uncertainty } => {
                            TimestampedCover::Bounded { uncertainty }
                        }
                    },
                    unit: premises.unit.clone(),
                },
                identity: report.evaluation.identity().to_owned(),
                late: report.late.clone(),
                admitted_late: report.admitted_late.clone(),
                unmatched_admissions: report.unmatched_admissions.clone(),
                correction: report.correction.clone(),
                key: report.key.clone(),
            }
        }
    }
}

/// FR-501-AC-13 (TC-1295 row 27): the counter margin `2u` holds an
/// activation pending until `t0 + H + 2u`; the exact cover has no margin.
#[trace("TC-1295", "FR-501-AC-13")]
#[test]
fn timestamped_counter_margin_delays_establishment() {
    fn handshake(
        watermark: u64,
        through: u64,
        cover: fsl_eval::temporal::ClockCover,
    ) -> ClauseRunReport {
        let mut request = timestamped(&[0], &[1], watermark, Some(through));
        let bytes = program_source_bytes(&mut request);
        let source = String::from_utf8(bytes.clone()).unwrap();
        *bytes = source
            .replace(
                "eventually[0,5] holds(c.value > 0)",
                "holds(c.value = 1) implies eventually[0,3000] holds(c.value = 2)",
            )
            .into_bytes();
        report(timestamped_changed(request, |trace| {
            trace.window.cover = Some(spine_cover(cover))
        }))
    }
    let counter = fsl_eval::temporal::ClockCover::Counter { uncertainty: 1 };
    match outcome(&handshake(3_001, 3_002, counter)) {
        TemporalVerdict::PendingWindow {
            at: actual_at,
            deadline: actual_deadline,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(actual_deadline, &(3_002));
        }
        actual => panic!("expected PendingWindow, got {actual:?}"),
    };
    match outcome(&handshake(3_002, 3_002, counter)) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    match outcome(&handshake(
        3_000,
        3_000,
        fsl_eval::temporal::ClockCover::Exact,
    )) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
}

/// FR-501-AC-14 (TC-1295 row 28): the basis, verdict and decision support
/// are separate fields of the report.
#[trace("TC-1295", "FR-501-AC-14")]
#[test]
fn timestamped_report_gives_basis_and_decision_support() {
    let always = |scope_closed: bool| {
        report(timestamped_changed(
            timestamped_with(
                Unit::TimestampedAlwaysFive,
                &[0, 2, 5],
                &[1, 0, 1],
                5,
                Some(5),
            ),
            |trace| trace.progress.scope = closure(scope_closed),
        ))
    };
    let closed = always(true);
    match outcome(&closed) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_eq!(window_report(&closed).basis, SettlementBasis::ClosedScope);
    let support: Vec<u64> = window_report(&closed)
        .support
        .iter()
        .map(|pair| pair.position)
        .collect();
    assert_eq!(support, vec![1]);
    let open = always(false);
    match outcome(&open) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_eq!(
        window_report(&open).basis,
        SettlementBasis::DecisiveCounterexample
    );
    assert_eq!(window_report(&open).support, window_report(&closed).support);

    let witnessed = report(timestamped(&[0, 2, 5], &[0, 0, 1], 5, Some(5)));
    assert!(matches!(outcome(&witnessed), TemporalVerdict::Holds));
    assert_eq!(
        window_report(&witnessed).basis,
        SettlementBasis::ClosedScope
    );
    let support: Vec<u64> = window_report(&witnessed)
        .support
        .iter()
        .map(|pair| pair.position)
        .collect();
    assert_eq!(support, vec![2]);

    let pending = report(timestamped(&[0, 1], &[0, 0], 1, Some(1)));
    assert_eq!(window_report(&pending).basis, SettlementBasis::Unsettled);
    let incomplete = report(timestamped(&[0, 1], &[0, 0], 5, None));
    assert_eq!(
        window_report(&incomplete).basis,
        SettlementBasis::Unavailable
    );
}

/// FR-501-AC-15 (TC-1295 row 29): scope closure, surrounding-execution
/// closure, assessment disposition and input completeness stay four
/// independent fields.
#[trace("TC-1295", "FR-501-AC-15", "FR-043-AC-10")]
#[test]
fn timestamped_report_keeps_four_independent_dimensions() {
    use fsl_replay_spine::spine::FiniteWindowAssessment as Assessment;
    use fsl_foundation::progress::{
        ProgressClosure as Closure, ProgressCompleteness as Completeness,
    };
    let base = || {
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 2, 5],
            &[1, 0, 1],
            5,
            Some(5),
        )
    };
    let closed = report(base());
    let open = report(timestamped_changed(base(), |trace| {
        trace.progress.scope = fsl_foundation::progress::ProgressClosure::Open
    }));
    assert_temporal_metadata(outcome(&open), outcome(&closed));
    assert_eq!(window_report(&open).support, window_report(&closed).support);
    assert_ne!(window_report(&open).basis, window_report(&closed).basis);
    assert_eq!(window_report(&open).premises.scope, Closure::Open);
    assert_eq!(
        window_report(&open).premises.execution,
        window_report(&closed).premises.execution
    );
    assert_eq!(
        window_report(&open).premises.completeness,
        window_report(&closed).premises.completeness
    );

    let moved = report(timestamped_changed(base(), |trace| {
        trace.progress.execution = fsl_foundation::progress::ProgressClosure::Open;
    }));
    assert_eq!(window_report(&moved).premises.execution, Closure::Open);
    assert_eq!(window_report(&moved).premises.scope, Closure::Closed);
    assert_temporal_metadata(outcome(&moved), outcome(&closed));
    assert_eq!(window_report(&moved).basis, window_report(&closed).basis);

    assert_eq!(
        window_report(&closed).premises.assessment,
        Assessment::Completed
    );
    let mut starved = base();
    starved.accounting.work_units = 1;
    let failed = report(starved);
    assert!(matches!(outcome(&failed), TemporalVerdict::Incomplete(_)));
    assert_eq!(
        window_report(&failed).premises.assessment,
        Assessment::Failed
    );

    let incomplete = report(timestamped_changed(
        timestamped_with(Unit::TimestampedAlwaysFive, &[0, 2, 5], &[1, 1, 1], 5, None),
        |_| {},
    ));
    match outcome(&incomplete) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::IncompleteInput)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };
    assert_eq!(
        window_report(&incomplete).premises.completeness,
        Completeness::Incomplete
    );
    assert_eq!(window_report(&incomplete).premises.scope, Closure::Closed);
}

/// FR-622-AC-1, AC-4 and FR-267-AC-22 (TC-1582); FSpec FR-521-AC-1 (TC-1081):
/// the clause-run document carries the four axes, and closing or opening
/// the trace's scope changes only `axes.settlement`.
#[trace("TC-1582", "FR-622-AC-1")]
#[trace("TC-1582", "FR-622-AC-4")]
#[trace("TC-1582", "FR-267-AC-22")]
#[trace("TC-1081", "FSpec-FR-521-AC-1")]
#[test]
fn clause_run_document_carries_four_independent_axes() {
    let base = || {
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 2, 5],
            &[1, 0, 1],
            5,
            Some(5),
        )
    };
    let written = |report: &ClauseRunReport| -> serde_json::Value {
        serde_json::from_slice(
            &fsl_replay_spine::spine::write_clause_run_result(report).expect("the record writes"),
        )
        .expect("the record is JSON")
    };
    let closed = written(&report(base()));
    let open = written(&report(timestamped_changed(base(), |trace| {
        trace.progress.scope = fsl_foundation::progress::ProgressClosure::Open
    })));
    let axes = &closed["axes"];
    for member in ["activation", "execution", "truth", "settlement"] {
        assert!(axes.get(member).is_some(), "axes.{member} in {closed}");
    }
    assert_eq!(axes["activation"], "active");
    assert_eq!(open["axes"]["activation"], axes["activation"]);
    assert_eq!(open["axes"]["execution"], axes["execution"]);
    assert_eq!(open["axes"]["truth"], axes["truth"]);
    assert_ne!(open["axes"]["settlement"], axes["settlement"]);
}

/// FR-622 "Clause runs and monitor items", FR-621 `axes`: every `monitor`
/// item carries the four axes of the clause run it was built from, copied
/// from the run (a pending run's `truth` `pending` and settlement
/// `unsettled`, a refuted run's `false`), not recomputed from the category.
#[trace("TC-1582", "FR-622-AC-1")]
#[test]
fn every_monitor_item_carries_its_clause_runs_axes() {
    let pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    let refuted = report(finite(Unit::Bounded, "Bounded", &[0, 1, 2]));
    let (_, json) = monitor_json(&[("Reaches", &pending), ("Bounded", &refuted)]);
    for (item, run) in json
        .as_array()
        .expect("items")
        .iter()
        .zip([&pending, &refuted])
    {
        assert_eq!(
            item["axes"],
            serde_json::to_value(run.axes()).expect("the axes write"),
            "{item}"
        );
    }
    assert_eq!(json[0]["axes"]["truth"], "pending");
    assert_eq!(json[1]["axes"]["truth"], "false");
}

/// FR-501-AC-16 (TC-1295 row 30): one result identity per input; each input
/// changed alone gives a distinct identity.
#[trace("TC-1295", "FR-501-AC-16", "FR-043-AC-13")]
#[test]
fn timestamped_result_identity_follows_every_input() {
    let base = || {
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 2, 5],
            &[1, 0, 1],
            5,
            Some(5),
        )
    };
    let identity = |request: ClauseRunRequest| window_report(&report(request)).identity.clone();
    let original = identity(base());
    assert_eq!(original, identity(base()));
    let mut seen = vec![original.clone()];
    let mut record = |name: &str, request: ClauseRunRequest| {
        let changed = identity(request);
        assert!(
            !seen.contains(&changed),
            "{name} did not change the identity"
        );
        seen.push(changed);
    };
    record(
        "cover",
        timestamped_changed(base(), |trace| {
            trace.window.cover = Some(fsl_replay_spine::spine::TimestampedCover::Counter { uncertainty: 0 });
        }),
    );
    record(
        "stamp",
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 3, 5],
            &[1, 0, 1],
            5,
            Some(5),
        ),
    );
    record(
        "valuation",
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 2, 5],
            &[1, 1, 1],
            5,
            Some(5),
        ),
    );
    record(
        "order key",
        timestamped_changed(base(), |trace| {
            trace.positions[2].order_key = Some(fsl_replay_spine::spine::TimestampedOrderKey {
                authority: "A".to_owned(),
                key: 1,
            });
        }),
    );
    record(
        "watermark",
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 2, 5],
            &[1, 0, 1],
            6,
            Some(5),
        ),
    );
    record(
        "through",
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 2, 5],
            &[1, 0, 1],
            5,
            Some(6),
        ),
    );
    record(
        "lower boundary",
        timestamped_changed(base(), |trace| trace.window.authoritative_origin = false),
    );
    let mut ceiling = base();
    ceiling.accounting.work_units = 1_000;
    record("ceiling", ceiling);
    assert_eq!(original, identity(base()));
}

/// FR-501-AC-17 (TC-1295 row 31): completeness may run ahead of the
/// watermark; an empty trace is refused at stage `admit`,
/// `invalid_runtime_input`/`invalid-value`; a listing whose stamps decrease is
/// read in canonical order, not refused.
#[trace("TC-1295", "FR-501-AC-17")]
#[test]
fn timestamped_completeness_may_run_ahead_and_an_empty_trace_is_refused() {
    let ahead = report(timestamped(&[0, 2, 5], &[0, 0, 0], 5, Some(9)));
    match outcome(&ahead) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    let short = report(timestamped(&[0, 2, 5], &[0, 0, 0], 3, Some(9)));
    match outcome(&short) {
        TemporalVerdict::PendingWindow {
            at: actual_at,
            deadline: actual_deadline,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(actual_deadline, &(5));
        }
        actual => panic!("expected PendingWindow, got {actual:?}"),
    };
    let refused = report(timestamped(&[], &[], 5, Some(5)));
    assert_eq!(refused.disposition.stage(), ClauseRunStage::Admit);
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &refused.disposition else {
        panic!(
            "expected an admission refusal, got {:?}",
            refused.disposition
        );
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "invalid-value");
    assert_eq!(refused.usage.temporal_visits, 0);
    let decreasing = report(timestamped(&[0, 5, 2], &[0, 0, 0], 5, Some(5)));
    match outcome(&decreasing) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
}

/// `request` with the positions of its timestamped trace listed in `order`.
fn listed_in(request: ClauseRunRequest, order: &[usize]) -> ClauseRunRequest {
    timestamped_changed(request, |trace| {
        let listed = trace.positions.clone();
        *trace.positions = order.iter().map(|index| listed[*index].clone()).collect();
    })
}

/// FR-501-AC-18 (TC-1295 row 32): the outcome, decision support and
/// `result_identity` do not depend on the listing order.
#[trace("TC-1295", "FR-501-AC-18")]
#[test]
fn timestamped_listing_order_changes_neither_outcome_support_nor_identity() {
    let base = || {
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 2, 5],
            &[1, 0, 1],
            5,
            Some(5),
        )
    };
    let canonical = report(base());
    for order in [[2, 0, 1], [1, 2, 0], [2, 1, 0], [1, 0, 2]] {
        let listed = report(listed_in(base(), &order));
        assert_temporal_metadata(outcome(&listed), outcome(&canonical));
        assert_eq!(
            window_report(&listed),
            window_report(&canonical),
            "{order:?}"
        );
    }
}

/// FR-501-AC-19 (TC-1295 row 33): positions and support are indices in
/// canonical order, not in the listed order.
#[trace("TC-1295", "FR-501-AC-19")]
#[test]
fn timestamped_positions_are_canonical_indices() {
    let listed = report(listed_in(
        timestamped_with(
            Unit::TimestampedAlwaysFive,
            &[0, 2, 5],
            &[1, 0, 1],
            5,
            Some(5),
        ),
        &[2, 0, 1],
    ));
    match outcome(&listed) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    let support: Vec<u64> = window_report(&listed)
        .support
        .iter()
        .map(|pair| pair.position)
        .collect();
    assert_eq!(support, vec![1]);
}

/// FR-501-AC-20 (TC-1295 row 34): the `until` of AC-7 over keys from one
/// authority gives one outcome for the listed order and for its reverse.
#[trace("TC-1295", "FR-501-AC-20")]
#[test]
fn timestamped_until_over_one_authority_is_the_same_reversed() {
    let until = || {
        let mut request = timestamped_with(Unit::Timestamped, &[0, 1, 1], &[1, 0, 2], 1, Some(1));
        let bytes = program_source_bytes(&mut request);
        let source = String::from_utf8(bytes.clone()).unwrap();
        *bytes = source
            .replace(
                "eventually[0,5] holds(c.value > 0)",
                "holds(c.value > 0) until[0,1] holds(c.value = 2)",
            )
            .into_bytes();
        timestamped_changed(request, |trace| {
            for (index, position) in trace.positions.iter_mut().enumerate() {
                position.order_key = Some(fsl_replay_spine::spine::TimestampedOrderKey {
                    authority: "ledger".to_owned(),
                    key: i64::try_from(index).unwrap(),
                });
            }
        })
    };
    let forward = report(until());
    let backward = report(listed_in(until(), &[2, 1, 0]));
    assert_temporal_metadata(outcome(&forward), outcome(&backward));
    assert_eq!(window_report(&forward), window_report(&backward));
}

/// FR-501-AC-21 (TC-1295 row 35): four observations at one stamp, keyed A1,
/// A2 (authority A), B1 (authority B) and none, listed in three orders, give
/// one canonical order and one `result_identity`.
#[trace("TC-1295", "FR-501-AC-21")]
#[test]
fn timestamped_mixed_authorities_have_one_canonical_order() {
    // Equal readings; the B1 observation's valuation is absent, so the
    // position the reason names is B1's index in canonical order: A1, A2, B1,
    // the keyless one puts it at 2 under every listing.
    let keyed = || {
        timestamped_changed(
            timestamped_with(Unit::Timestamped, &[0, 0, 0, 0], &[0, 0, 0, 0], 5, Some(5)),
            |trace| {
                let keys = [Some(("A", 1)), Some(("A", 2)), Some(("B", 1)), None];
                for (position, key) in trace.positions.iter_mut().zip(keys) {
                    position.order_key =
                        key.map(|(authority, key)| fsl_replay_spine::spine::TimestampedOrderKey {
                            authority: authority.to_owned(),
                            key,
                        });
                }
            },
        )
    };
    let run = |order: &[usize]| {
        report(timestamped_changed(listed_in(keyed(), order), |trace| {
            let b1 = trace
                .positions
                .iter()
                .position(|position| {
                    position
                        .order_key
                        .as_ref()
                        .is_some_and(|key| key.authority == "B")
                })
                .unwrap();
            trace
                .window
                .missing_valuations
                .push(fsl_replay_spine::spine::TimestampedMissingValuation {
                    position: u64::try_from(b1).unwrap(),
                    atom: 1,
                });
        }))
    };
    let canonical = run(&[0, 1, 2, 3]);
    assert!(
        matches!(
            outcome(&canonical),
            TemporalVerdict::Indeterminate {
                at: 0,
                reason: fsl_replay_spine::spine::TemporalIndeterminateReason::MissingValuation {
                    position: 2,
                    ..
                },
            }
        ),
        "{:?}",
        canonical.disposition
    );
    for order in [[3, 2, 1, 0], [1, 3, 0, 2], [2, 0, 3, 1]] {
        let listed = run(&order);
        assert_temporal_metadata(outcome(&listed), outcome(&canonical));
        assert_eq!(
            window_report(&listed),
            window_report(&canonical),
            "{order:?}"
        );
    }
}

/// FR-330-AC-11 (TC-1317): a timestamped request with no binding, or whose
/// binding asserts another profile or clock name, is refused at stage `admit`,
/// `invalid_runtime_input`/`invalid-value`, naming the first differing
/// dimension, before any position is visited.
#[trace("TC-1295", "FR-330-AC-9")]
#[trace("TC-1317", "FR-330-AC-11")]
#[trace("TC-1317", "FR-522-AC-6")]
#[test]
fn timestamped_binding_is_required_and_authenticated() {
    let refusal = |request: ClauseRunRequest| {
        let mut refused = report(request);
        assert_eq!(refused.disposition.stage(), ClauseRunStage::Admit);
        assert!(refused.authenticated_temporal_selection.is_none());
        assert_eq!(refused.usage.temporal_visits, 0);
        assert_eq!(refused.usage.admission_consumed.objects, 0);
        assert!(matches!(&refused.disposition, ClauseDisposition::Admit(_)));
        let AdmissionFailure::Refused(record) = refused
            .disposition
            .take_admission()
            .expect("matched admission disposition")
        else {
            panic!("expected an admission refusal");
        };
        assert_eq!(record.catalog.code(), "invalid_runtime_input");
        assert_eq!(record.catalog.cause(), "invalid-value");
        record.fields
    };
    let base = || timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5));
    assert!(refusal(timestamped_changed(base(), |trace| trace.window.binding = None)).is_empty());
    let clock = refusal(timestamped_changed(base(), |trace| {
        trace.window.binding.as_mut().unwrap().clock_name = "us".to_owned();
    }));
    assert_eq!(
        clock.get("mismatched_dimension").map(String::as_str),
        Some("Clock")
    );
    assert_eq!(clock.get("asserted").map(String::as_str), Some("us"));
    assert_eq!(
        clock.get("expected").map(String::as_str),
        Some("model-steps")
    );
    // Both differ: the first dimension in order, `Profile`, is reported, and
    // it is reported even for an empty trace.
    let profile = refusal(timestamped_changed(
        timestamped(&[], &[], 5, Some(5)),
        |trace| {
            let binding = trace.window.binding.as_mut().unwrap();
            binding.clock_name = "us".to_owned();
            binding.profile = "filament.temporal.infinite-trace/v1".to_owned();
        },
    ));
    assert_eq!(
        profile.get("mismatched_dimension").map(String::as_str),
        Some("Profile")
    );
    // FR-522-AC-6: a timestamp unit other than the `temporal_bindings` row's
    // is refused with `TimestampUnit`, naming both units.
    let unit = refusal(timestamped_changed(base(), |trace| {
        trace.window.binding.as_mut().unwrap().parameters =
            fsl_package::ClockConfiguration::TimestampedEvent {
                timestamp_unit: "us".into(),
            };
    }));
    assert_eq!(
        unit.get("mismatched_dimension").map(String::as_str),
        Some("TimestampUnit")
    );
    assert_eq!(unit.get("asserted").map(String::as_str), Some("us"));
    assert_eq!(unit.get("expected").map(String::as_str), Some("ms"));
    // FR-522-AC-3: another configuration alternative is `ClockParameters`.
    let alternative = refusal(timestamped_changed(base(), |trace| {
        trace.window.binding.as_mut().unwrap().parameters =
            fsl_package::ClockConfiguration::EventPosition {
                sequence_authority: "ms".into(),
            };
    }));
    assert_eq!(
        alternative.get("mismatched_dimension").map(String::as_str),
        Some("ClockParameters")
    );
    assert_eq!(
        alternative.get("asserted").map(String::as_str),
        Some("event_position")
    );
    assert_eq!(
        alternative.get("expected").map(String::as_str),
        Some("timestamped_event")
    );
    // An agreeing binding runs.
    assert!(matches!(outcome(&report(base())), TemporalVerdict::Holds));
}

/// The successful checked-spine run strictly reads its emitted package and
/// retains the exact declaration locus, profile and typed clock row used to
/// authenticate it.
#[trace("TC-138", "TC-150", "FR-050-AC-6")]
#[test]
fn strict_readback_temporal_run_retains_authenticated_selection() {
    let successful = report(timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5)));
    let selection = successful
        .authenticated_temporal_selection
        .as_ref()
        .expect("a matching clock-bearing trace retains its checked selection");

    assert_eq!(
        selection.profile.identity.as_ref(),
        "filament.temporal.timestamped-event.finite-window/v1"
    );
    assert_eq!(selection.clock_name.as_ref(), "model-steps");
    assert_eq!(
        selection.clock,
        fsl_package::ClockConfiguration::TimestampedEvent {
            timestamp_unit: "ms".into(),
        }
    );
    assert!(!selection.declaration.path.is_empty());
    assert_eq!(selection.source_regions.len(), 1);
    let source_region = &selection.source_regions[0];
    assert_eq!(source_region.source.authority.as_ref(), "agent-ix");
    assert_eq!(source_region.source.identity.as_ref(), "clause-run-fixture");
    let mut request = timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5));
    let source_bytes = program_source_bytes(&mut request);
    let source_text = std::str::from_utf8(source_bytes).expect("fixture source is UTF-8");
    let declaration = "temporal Window using t over (c: Counters::Counter) clock \"model-steps\"";
    let declaration_start = source_text
        .find(declaration)
        .expect("fixture declares the checked Window temporal clause");
    let declaration_name_start = declaration_start + "temporal ".len();
    let expected_start = u64::try_from(declaration_name_start).expect("fixture offset fits");
    let expected_end = expected_start + u64::try_from("Window".len()).expect("name length fits");
    assert_eq!(
        (source_region.start, source_region.end),
        (expected_start, expected_end)
    );
}

/// `unit`'s `Sample` clause over a progressed trace asserting `binding`.
fn progressed_sample(unit: Unit, binding: fsl_replay_spine::spine::TraceBinding) -> ClauseRunRequest {
    let mut request = finite(unit, "Sample", &[0, 1, 0]);
    let ClauseRunSelection::Temporal { trace, .. } = &mut request.selection else {
        panic!("a temporal selection");
    };
    let TraceInput::Finite(documents) = trace.clone() else {
        panic!("a finite source trace");
    };
    *trace = TraceInput::Progressed {
        trace: documents,
        progress: fsl_foundation::progress::ProgressAssertion {
            watermark: 100,
            completeness: fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
            scope: fsl_foundation::progress::ProgressClosure::Open,
            execution: fsl_foundation::progress::ProgressClosure::Open,
        },
        lower_boundary: fsl_replay_spine::spine::ProgressLowerBoundary::AuthoritativeOrigin,
        binding,
    };
    request
}

/// FR-050-AC-6, FR-522-AC-3 (TC-138, TC-150): a progressed run of an
/// event-position or fixed-sample clause strictly reads its emitted package
/// and retains the exact authenticated profile, clock name and typed clock row;
/// each differing dimension of the asserted binding is refused at stage `admit`
/// naming that dimension, the asserted and the expected value, before any
/// position is visited and with no selection retained; a fresh run of the
/// same request retains the same selection.
#[trace("TC-138", "TC-150", "FR-050-AC-6")]
#[trace("TC-1317", "FR-522-AC-3")]
#[test]
fn progressed_binding_dimensions_are_each_authenticated_and_retained() {
    use fsl_package::{ClockConfiguration as Clock, ClockExactNumber as Number};

    let integer = |decimal: &str| Number::Integer {
        decimal: decimal.into(),
    };
    let refused_fields = |request: ClauseRunRequest| {
        let mut refused = report(request);
        assert_eq!(refused.disposition.stage(), ClauseRunStage::Admit);
        assert!(refused.authenticated_temporal_selection.is_none());
        assert_eq!(refused.usage.temporal_visits, 0);
        assert!(matches!(&refused.disposition, ClauseDisposition::Admit(_)));
        let AdmissionFailure::Refused(record) = refused
            .disposition
            .take_admission()
            .expect("matched admission disposition")
        else {
            panic!("expected an admission refusal");
        };
        assert_eq!(record.catalog.code(), "invalid_runtime_input");
        assert_eq!(record.catalog.cause(), "invalid-value");
        record.fields
    };
    let field = |fields: &BTreeMap<&'static str, String>, name: &str| {
        fields.get(name).cloned().unwrap_or_default()
    };

    // Event-position.
    let event = || progressed_binding(Unit::EventEventually);
    let retained = report(progressed_sample(Unit::EventEventually, event()))
        .authenticated_temporal_selection
        .expect("the matching event-position binding is retained");
    assert_eq!(
        retained.profile.identity.as_ref(),
        "filament.temporal.event-position.false-extension/v1"
    );
    assert_eq!(retained.clock_name.as_ref(), "model-steps");
    assert_eq!(
        retained.clock,
        Clock::EventPosition {
            sequence_authority: "counter-event-sequence".into()
        }
    );
    let authority = refused_fields(progressed_sample(Unit::EventEventually, {
        let mut binding = event();
        binding.parameters = Clock::EventPosition {
            sequence_authority: "other-sequence".into(),
        };
        binding
    }));
    assert_eq!(
        field(&authority, "mismatched_dimension"),
        "SequenceAuthority"
    );
    assert_eq!(field(&authority, "asserted"), "other-sequence");
    assert_eq!(field(&authority, "expected"), "counter-event-sequence");
    let name = refused_fields(progressed_sample(Unit::EventEventually, {
        let mut binding = event();
        binding.clock_name = "other-clock".to_owned();
        binding
    }));
    assert_eq!(field(&name, "mismatched_dimension"), "Clock");
    assert_eq!(field(&name, "asserted"), "other-clock");
    assert_eq!(field(&name, "expected"), "model-steps");
    let profile = refused_fields(progressed_sample(Unit::EventEventually, {
        let mut binding = event();
        binding.profile = "filament.temporal.fixed-sample.false-extension/v1".to_owned();
        binding
    }));
    assert_eq!(field(&profile, "mismatched_dimension"), "Profile");
    assert_eq!(
        field(&profile, "asserted"),
        "filament.temporal.fixed-sample.false-extension/v1"
    );

    // Fixed-sample.
    let fixed = || progressed_binding(Unit::FixedEventually);
    let retained = report(progressed_sample(Unit::FixedEventually, fixed()))
        .authenticated_temporal_selection
        .expect("the matching fixed-sample binding is retained");
    assert_eq!(retained.clock_name.as_ref(), "model-steps");
    assert_eq!(
        retained.clock,
        Clock::FixedSample {
            epoch: integer("0"),
            period: integer("1"),
            unit: "sample".into(),
        }
    );
    for (changed, dimension, asserted, expected) in [
        (
            Clock::FixedSample {
                epoch: integer("5"),
                period: integer("1"),
                unit: "sample".into(),
            },
            "Epoch",
            None,
            None,
        ),
        (
            Clock::FixedSample {
                epoch: integer("0"),
                period: integer("2"),
                unit: "sample".into(),
            },
            "SamplePeriod",
            None,
            None,
        ),
        (
            Clock::FixedSample {
                epoch: integer("0"),
                period: integer("1"),
                unit: "tick".into(),
            },
            "ClockUnit",
            Some("tick"),
            Some("sample"),
        ),
        (
            Clock::EventPosition {
                sequence_authority: "samples".into(),
            },
            "ClockParameters",
            Some("event_position"),
            Some("fixed_sample"),
        ),
    ] {
        let fields = refused_fields(progressed_sample(Unit::FixedEventually, {
            let mut binding = fixed();
            binding.parameters = changed;
            binding
        }));
        assert_eq!(field(&fields, "mismatched_dimension"), dimension);
        assert!(!field(&fields, "asserted").is_empty(), "{dimension}");
        assert!(!field(&fields, "expected").is_empty(), "{dimension}");
        if let Some(asserted) = asserted {
            assert_eq!(field(&fields, "asserted"), asserted);
        }
        if let Some(expected) = expected {
            assert_eq!(field(&fields, "expected"), expected);
        }
    }

    // A fresh run of the same request authenticates the same selection.
    let again = report(progressed_sample(Unit::FixedEventually, fixed()))
        .authenticated_temporal_selection
        .expect("a fresh retry retains its selection");
    assert_eq!(again, retained);
}

/// `request` with its `Window` clause body replaced by `body`.
fn with_clause_body(mut request: ClauseRunRequest, body: &str) -> ClauseRunRequest {
    let bytes = program_source_bytes(&mut request);
    let source = String::from_utf8(bytes.clone()).unwrap();
    let source = [
        "eventually[0,5] holds(c.value > 0)",
        "eventually[0,2] holds(c.value > 0)",
        "once[0,4] holds(c.value > 0)",
    ]
    .iter()
    .fold(source, |source, pattern| source.replace(pattern, body));
    *bytes = source.into_bytes();
    request
}

/// FR-501 "Verdicts" (TC-1295 rows 8 to 10, 19): through `run_clause`, a
/// valuation absent at one position settles a clause that does not depend on
/// it (`p or not p`), and a history cutoff is `MissingHistory` only when the
/// history present does not already decide.
#[trace("TC-1295", "FR-501-AC-4", "FR-043-AC-7")]
#[trace("TC-1295", "FR-501-AC-8")]
#[test]
fn timestamped_possibility_lift_settles_independent_of_an_absent_valuation() {
    let tautology = with_clause_body(
        timestamped(&[0], &[0], 0, Some(0)),
        "holds(c.value > 0) or not holds(c.value > 0)",
    );
    let tautology = timestamped_changed(tautology, |trace| {
        // The atom's valuation is absent at position 0: both nodes of the one
        // atom lose it.
        trace
            .window
            .missing_valuations
            .push(fsl_replay_spine::spine::TimestampedMissingValuation {
                position: 0,
                atom: 1,
            });
    });
    assert!(matches!(
        outcome(&report(tautology)),
        TemporalVerdict::Holds
    ));

    let historically = |values: &[i64]| {
        timestamped_changed(
            with_clause_body(
                timestamped_with(Unit::TimestampedOnce, &[3, 4], values, 6, Some(6)),
                "historically[0,4] holds(c.value > 0)",
            ),
            |trace| trace.window.authoritative_origin = false,
        )
    };
    match outcome(&report(historically(&[0, 1]))) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    match outcome(&report(historically(&[1, 1]))) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::MissingHistory)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };
}

/// FR-285-AC-10 and AC-12 (TC-769), FR-501-AC-11 (TC-1295 row 24): the
/// catalog category gives a finite-window outcome's label and exit, and the
/// multi-item ranking reads the same one: pending `pending`/0, indeterminate
/// `indeterminate`/11, true `success`/0, false `violation`/10, work stop
/// `incomplete`/22.
#[trace("TC-769", "FR-285-AC-10")]
#[trace("TC-769", "FR-285-AC-12")]
#[trace("TC-1295", "FR-501-AC-11")]
#[test]
fn timestamped_category_label_and_exit_come_from_one_mapping() {
    let mut starved = timestamped(&[0, 2], &[0, 0], 5, Some(5));
    starved.accounting.work_units = 0;
    let runs = [
        (
            report(timestamped(&[0, 5], &[0, 1], 5, Some(5))),
            "success",
            0,
        ),
        (report(timestamped(&[0], &[0], 5, Some(5))), "violation", 10),
        (report(timestamped(&[0], &[0], 1, Some(1))), "pending", 0),
        (
            report(timestamped(&[0], &[0], 5, None)),
            "indeterminate",
            11,
        ),
        (report(starved), "incomplete", 22),
    ];
    for (run, label, exit) in &runs {
        assert_eq!(run.category_label(), *label);
        assert_eq!(run.disposition.exit_code(), *exit);
        // The ranking of the one outcome is the run path's pair.
        let ClauseDisposition::Temporal(verdict) = &run.disposition else {
            panic!("expected a temporal verdict, got {:?}", run.disposition);
        };
        assert_eq!(
            fsl_replay_spine::spine::temporal_batch_outcome([verdict]),
            Some((*label, *exit))
        );
    }
    // FR-285's order: {violation, indeterminate} exits 10, {success,
    // indeterminate} 11, {indeterminate, incomplete} 22.
    let verdicts: Vec<&TemporalVerdict> = runs
        .iter()
        .map(|(run, _, _)| match &run.disposition {
            ClauseDisposition::Temporal(verdict) => verdict,
            other => panic!("{other:?}"),
        })
        .collect();
    let pick = |indices: &[usize]| {
        fsl_replay_spine::spine::temporal_batch_exit_code(indices.iter().map(|index| verdicts[*index]))
    };
    assert_eq!(pick(&[1, 3]), 10);
    assert_eq!(pick(&[0, 3]), 11);
    assert_eq!(pick(&[3, 4]), 22);
    assert_eq!(pick(&[0, 2]), 0);
}

/// FR-285-AC-11 (TC-769 step 10): a pending finite-window clause is the
/// catalog's `Category::Pending` and an indeterminate one its
/// `Category::Indeterminate`; the label and exit are the catalog's, the exits
/// are 0 and 11, and the trace exit equals the exit.
#[trace("TC-769", "FR-285-AC-11")]
#[test]
fn pending_and_indeterminate_outcomes_read_the_catalog_label_and_exit() {
    let pending = report(timestamped(&[0], &[0], 1, Some(1)));
    let indeterminate = report(timestamped(&[0], &[0], 5, None));
    for (run, category, label, exit) in [
        (&pending, Category::Pending, "pending", 0),
        (&indeterminate, Category::Indeterminate, "indeterminate", 11),
    ] {
        assert_eq!(run.disposition.category(), category);
        assert_eq!(run.category_label(), label);
        assert_eq!(category.as_str(), label);
        assert_eq!(run.disposition.exit_code(), exit);
        assert_eq!(category.exit_code(), exit);
        assert_eq!(category.trace_exit_code(), exit);
    }
    let table = [
        Category::Success,
        Category::Violation,
        Category::Undefined,
        Category::Refusal,
        Category::Unsupported,
        Category::Incomplete,
        Category::Pending,
        Category::Indeterminate,
        Category::Inconclusive,
        Category::InternalFailure,
    ]
    .map(Category::exit_code);
    assert_eq!(table, [0, 10, 10, 20, 21, 22, 0, 11, 22, 30]);
}

/// FR-501-AC-12 (TC-1295 row 26): running a request twice gives equal outcomes
/// and one result report.
#[trace("TC-1295", "FR-501-AC-12")]
#[test]
fn timestamped_requests_run_twice_give_equal_reports() {
    let requests: [fn() -> ClauseRunRequest; 4] = [
        || timestamped(&[0, 2, 5], &[0, 1, 0], 5, Some(5)),
        || timestamped(&[0, 1], &[0, 0], 1, Some(1)),
        || timestamped(&[0], &[0], 5, None),
        || timestamped_with(Unit::TimestampedEach, &[0, 10], &[0, 0], 12, Some(12)),
    ];
    for make in requests {
        let first = report(make());
        let second = report(make());
        assert_temporal_metadata(outcome(&first), outcome(&second));
        assert_eq!(
            first.finite_window.as_ref().map(snapshot_window_report),
            second.finite_window.as_ref().map(snapshot_window_report)
        );
        assert_eq!(first.usage.temporal_visits, second.usage.temporal_visits);
    }
}

/// FR-501 "Established window": the watermark settles an activation at exactly
/// its deadline and not one tick before.
#[trace("TC-1295", "FR-501-AC-3", "FR-043-AC-11")]
#[test]
fn timestamped_watermark_at_the_deadline_settles() {
    let at_deadline = report(timestamped(&[0, 1], &[0, 0], 5, Some(5)));
    match outcome(&at_deadline) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    let before = report(timestamped(&[0, 1], &[0, 0], 4, Some(5)));
    match outcome(&before) {
        TemporalVerdict::PendingWindow {
            at: actual_at,
            deadline: actual_deadline,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(actual_deadline, &(5));
        }
        actual => panic!("expected PendingWindow, got {actual:?}"),
    };
    let incomplete = report(timestamped(&[0, 1], &[0, 0], 5, Some(4)));
    match outcome(&incomplete) {
        TemporalVerdict::Indeterminate {
            at: actual_at,
            reason: actual_reason,
        } => {
            assert_eq!(actual_at, &(0));
            assert_eq!(
                actual_reason,
                &(fsl_replay_spine::spine::TemporalIndeterminateReason::IncompleteInput)
            );
        }
        actual => panic!("expected Indeterminate, got {actual:?}"),
    };
}

fn with_progress(
    mut request: ClauseRunRequest,
    watermark: u64,
    completeness: fsl_foundation::progress::ProgressCompleteness,
    carried: &fsl_replay_spine::spine::ProgressLedger,
) -> ClauseRunRequest {
    let ClauseRunSelection::Temporal { trace, ledger, .. } = &mut request.selection else {
        panic!("a temporal selection");
    };
    let documents = match trace {
        TraceInput::Finite(documents) => documents.clone(),
        _ => panic!("a finite source trace"),
    };
    *trace = TraceInput::Progressed {
        trace: documents,
        progress: fsl_foundation::progress::ProgressAssertion {
            watermark,
            completeness,
            scope: fsl_foundation::progress::ProgressClosure::Open,
            execution: fsl_foundation::progress::ProgressClosure::Open,
        },
        lower_boundary: fsl_replay_spine::spine::ProgressLowerBoundary::AuthoritativeOrigin,
        binding: progressed_binding(Unit::Bounded),
    };
    *ledger = Some(carried.clone());
    request
}

/// A ledger returned by an accepted `run_clause` progress request.
fn retained_ledger() -> (
    fsl_foundation::progress::LedgerBinding,
    fsl_replay_spine::spine::ProgressLedger,
) {
    let report = report(with_progress(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        100,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        &fsl_replay_spine::spine::ProgressLedger::new(),
    ));
    let ledger = report
        .ledger
        .expect("an accepted request returns its updated ledger");
    let binding = ledger
        .bindings()
        .next()
        .expect("the request retained one binding")
        .clone();
    (binding, ledger)
}

fn with_ledger(
    mut request: ClauseRunRequest,
    carried: &fsl_replay_spine::spine::ProgressLedger,
) -> ClauseRunRequest {
    let ClauseRunSelection::Temporal { ledger, .. } = &mut request.selection else {
        panic!("a temporal selection");
    };
    *ledger = Some(carried.clone());
    request
}

/// FR-645: the run was refused with `reason` at `stage`, as a refusal.
fn assert_trace_refused(report: &ClauseRunReport, stage: ClauseRunStage, reason: &str) {
    let ClauseDisposition::TraceRefused(refusal) = &report.disposition else {
        panic!("expected a trace refusal, got {:?}", report.disposition);
    };
    assert_eq!(refusal.reason, reason);
    assert_eq!(report.disposition.stage(), stage);
    assert_eq!(report.disposition.category(), Category::Refusal);
}

fn assert_admit_invalid_value(report: &ClauseRunReport) {
    let ClauseDisposition::Admit(AdmissionFailure::Refused(record)) = &report.disposition else {
        panic!(
            "expected an admission refusal, got {:?}",
            report.disposition
        );
    };
    assert_eq!(record.catalog.code(), "invalid_runtime_input");
    assert_eq!(record.catalog.cause(), "invalid-value");
    assert_eq!(report.disposition.stage(), ClauseRunStage::Admit);
    assert_eq!(report.disposition.category(), Category::Refusal);
}

#[trace("FR-502-AC-5", "TC-1296")]
#[test]
fn a_ledger_with_a_finite_trace_without_progress_is_refused_at_admit_and_returned_unchanged() {
    let (_, ledger) = retained_ledger();
    let report = report(with_ledger(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        &ledger,
    ));
    assert_trace_refused(&report, ClauseRunStage::Admit, "ledger-without-progress");
    assert_eq!(report.ledger, Some(ledger));
}

#[trace("FR-502-AC-5", "TC-1296")]
#[test]
fn a_ledger_with_a_lasso_is_refused_at_admit_and_returned_unchanged() {
    let (_, ledger) = retained_ledger();
    let report = report(with_ledger(
        lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]),
        &ledger,
    ));
    assert_trace_refused(&report, ClauseRunStage::Admit, "ledger-without-progress");
    assert_eq!(report.ledger, Some(ledger));
}

#[trace("FR-502-AC-5", "TC-1296")]
#[test]
fn a_ledger_with_an_infinite_trace_clause_is_refused_at_admit_and_returned_unchanged() {
    let (_, ledger) = retained_ledger();
    let report = report(with_ledger(
        finite(Unit::Infinite, "Reaches", &[0, 1, 2]),
        &ledger,
    ));
    assert_trace_refused(&report, ClauseRunStage::Admit, "ledger-without-progress");
    assert_eq!(report.ledger, Some(ledger));
}

#[trace("FR-502-AC-6", "TC-1296")]
#[test]
fn a_request_without_a_ledger_evaluates_its_trace_and_returns_none() {
    let report = report(finite(Unit::Bounded, "Bounded", &[0, 1, 2]));
    assert_eq!(report.ledger, None);
    match outcome(&report) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
}

#[trace("FR-502-AC-1", "FR-502-AC-6", "FR-330-AC-9", "TC-1296", "FR-043-AC-12")]
#[test]
fn run_clause_returns_the_updated_ledger_and_preserves_it_on_regression() {
    let first = report(with_progress(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        100,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        &fsl_replay_spine::spine::ProgressLedger::new(),
    ));
    // FR-330-AC-10: a progressed event-position request evaluates (FR-504)
    // and returns its ledger; it is never `ProfileNotEvaluated`. The clause
    // `eventually[0,1] holds(c.value = 2)` over 0, 1, 2 is false at origin.
    assert_eq!(first.disposition.stage(), ClauseRunStage::Evaluate);
    match outcome(&first) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    let ledger = first
        .ledger
        .expect("the accepted run returns its updated ledger");
    let binding = ledger
        .bindings()
        .next()
        .expect("the accepted run retained its binding");
    assert_eq!(
        ledger.entry(binding).map(|entry| entry.watermark()),
        Some(100)
    );

    let second = report(with_progress(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        60,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        &ledger,
    ));
    assert_eq!(second.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(second.disposition.category(), Category::Refusal);
    assert_eq!(second.ledger, Some(ledger));
    let ClauseDisposition::ProgressContradiction(refusal) = &second.disposition else {
        panic!(
            "expected a progress contradiction, got {:?}",
            second.disposition
        );
    };
    assert_eq!(refusal.record.catalog.code(), "invalid_runtime_input");
    assert_eq!(refusal.record.catalog.cause(), "invalid-value");
    assert_eq!(
        refusal.record.fields.clone(),
        std::collections::BTreeMap::from([
            ("contradicted_dimension", "Watermark".to_owned()),
            ("clock", "model-steps".to_owned()),
            ("retained", "100".to_owned()),
            ("asserted", "60".to_owned()),
        ])
    );
}

#[trace("FR-502-AC-8", "TC-1296")]
#[test]
fn covered_positions_over_the_setting_report_incomplete_with_the_limit_fields() {
    let binding = retained_ledger().0;
    let positions: Vec<fsl_foundation::progress::ObservedPosition> = (0..4)
        .map(|stamp| fsl_foundation::progress::ObservedPosition {
            identity: format!("p{stamp}"),
            stamp,
            fingerprint: None,
        })
        .collect();
    let assertion = fsl_foundation::progress::ProgressAssertion {
        watermark: 3,
        completeness: fsl_foundation::progress::ProgressCompleteness::Incomplete,
        scope: fsl_foundation::progress::ProgressClosure::Open,
        execution: fsl_foundation::progress::ProgressClosure::Open,
    };
    let disposition = fsl_replay_spine::spine::admit_progress(
        &fsl_replay_spine::spine::ProgressLedger::new(),
        &binding,
        assertion,
        &positions,
        3,
    )
    .expect_err("four positions over a capacity of three");
    assert_eq!(disposition.category(), Category::Incomplete);
    let ClauseDisposition::Temporal(TemporalVerdict::ProgressLimitReached(reached)) = *disposition
    else {
        panic!("expected a progress limit outcome");
    };
    assert_eq!(
        (reached.limit, reached.value, reached.setting),
        ("node count", 3, "progress.covered_positions")
    );
}

/// A progress assertion that retains `watermark` with the given completeness.
fn assertion(
    watermark: u64,
    completeness: fsl_foundation::progress::ProgressCompleteness,
) -> fsl_foundation::progress::ProgressAssertion {
    fsl_foundation::progress::ProgressAssertion {
        watermark,
        completeness,
        scope: fsl_foundation::progress::ProgressClosure::Open,
        execution: fsl_foundation::progress::ProgressClosure::Open,
    }
}

fn observed(identity: &str, stamp: u64) -> fsl_foundation::progress::ObservedPosition {
    fsl_foundation::progress::ObservedPosition {
        identity: identity.to_owned(),
        stamp,
        fingerprint: None,
    }
}

/// FR-502-AC-9: the covered-positions capacity is counted over every entry of
/// the ledger together. With a capacity of 3 and two covered positions held
/// under one binding, a second binding covering two positions would make four
/// and returns the limit outcome with the ledger unchanged; the second binding
/// covering one position makes three and is accepted.
#[trace("FR-502-AC-9", "TC-1296")]
#[test]
fn the_covered_positions_capacity_counts_every_binding_of_the_ledger() {
    let first = retained_ledger().0;
    let second = fsl_foundation::progress::LedgerBinding {
        occurrence: first.occurrence + 1,
        ..first.clone()
    };
    let incomplete = || {
        assertion(
            3,
            fsl_foundation::progress::ProgressCompleteness::Incomplete,
        )
    };
    let held = fsl_replay_spine::spine::admit_progress(
        &fsl_replay_spine::spine::ProgressLedger::new(),
        &first,
        incomplete(),
        &[observed("a0", 0), observed("a1", 1)],
        3,
    )
    .expect("two positions fit a capacity of three");
    let before = held.clone();

    let disposition = fsl_replay_spine::spine::admit_progress(
        &held,
        &second,
        incomplete(),
        &[observed("b0", 0), observed("b1", 1)],
        3,
    )
    .expect_err("four covered positions exceed a capacity of three");
    assert_eq!(disposition.category(), Category::Incomplete);
    let ClauseDisposition::Temporal(TemporalVerdict::ProgressLimitReached(reached)) = *disposition
    else {
        panic!("expected a progress limit outcome");
    };
    assert_eq!(
        (reached.limit, reached.value, reached.setting),
        ("node count", 3, "progress.covered_positions")
    );
    assert_eq!(held, before, "the ledger is unchanged");

    let accepted =
        fsl_replay_spine::spine::admit_progress(&held, &second, incomplete(), &[observed("b0", 0)], 3)
            .expect("three covered positions fit a capacity of three");
    assert_eq!(accepted.len(), 2);
}

/// FR-502-AC-10: after `Complete { through: 100 }` is retained over a position
/// of identity `p1` stamped 80, a later trace holding another identity
/// stamped 80 is refused `Completeness`, and one holding `p1` stamped 80 is
/// accepted.
#[trace("FR-502-AC-10", "TC-1296")]
#[test]
fn a_position_of_another_identity_inside_the_retained_extent_is_refused() {
    let binding = retained_ledger().0;
    let complete = || {
        assertion(
            100,
            fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        )
    };
    let held = fsl_replay_spine::spine::admit_progress(
        &fsl_replay_spine::spine::ProgressLedger::new(),
        &binding,
        complete(),
        &[observed("p1", 80)],
        1_000,
    )
    .expect("the first assertion");

    let refused =
        fsl_replay_spine::spine::admit_progress(&held, &binding, complete(), &[observed("p2", 80)], 1_000)
            .expect_err("another identity at a stamp the retained assertion covered");
    let contradiction = (*refused)
        .into_progress_refusal()
        .expect("expected a progress contradiction");
    assert_eq!(
        contradiction
            .record
            .fields
            .get("contradicted_dimension")
            .map(String::as_str),
        Some("Completeness")
    );

    fsl_replay_spine::spine::admit_progress(&held, &binding, complete(), &[observed("p1", 80)], 1_000)
        .expect("the covered identity at the covered stamp is accepted");
}

/// FR-502-AC-11: the report of a request refused by FR-502 returns the ledger
/// the request supplied, equal to it: a watermark regression returns the
/// retained ledger, and a request that outgrows `progress.covered_positions`
/// returns the empty ledger it carried. A request that supplied no ledger and
/// is stopped (here by an exhausted evaluation meter) returns none.
#[trace("FR-502-AC-11", "TC-1296")]
#[test]
fn a_refused_request_returns_the_ledger_it_supplied() {
    let (_, ledger) = retained_ledger();
    let regressed = report(with_progress(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        50,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        &ledger,
    ));
    let ClauseDisposition::ProgressContradiction(_) = &regressed.disposition else {
        panic!(
            "expected a progress contradiction: {:?}",
            regressed.disposition
        );
    };
    assert_eq!(regressed.ledger, Some(ledger));

    let empty = fsl_replay_spine::spine::ProgressLedger::new();
    let mut request = with_progress(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        100,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        &empty,
    );
    request.limits.progress.covered_positions = 2;
    let limited = report(request);
    assert_eq!(limited.disposition.category(), Category::Incomplete);
    assert_eq!(limited.ledger, Some(empty));

    let mut unledgered = finite(Unit::Bounded, "Bounded", &[0, 1, 2]);
    unledgered.accounting = default_accounting(0);
    let stopped = report(unledgered);
    assert_eq!(stopped.disposition.category(), Category::Incomplete);
    assert_eq!(stopped.ledger, None);
}

/// FR-522-AC-14: the `Finite` and `Lasso` traces carry no `TraceBinding`, and
/// their reports hold no authenticated selection; a progressed trace, which
/// carries one, does. This does not exercise a `Model` trace: the replay's
/// `TraceInput` has none (the model lasso lives in `fsl-analyze`).
#[trace("FR-522-AC-14", "TC-1317")]
#[test]
fn a_finite_trace_and_a_lasso_report_no_authenticated_selection() {
    let finite_report = report(finite(Unit::Bounded, "Bounded", &[0, 1, 2]));
    match outcome(&finite_report) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert!(finite_report.authenticated_temporal_selection.is_none());

    let lasso_report = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]));
    assert!(matches!(
        lasso_report.disposition,
        ClauseDisposition::Temporal(_)
    ));
    assert!(lasso_report.authenticated_temporal_selection.is_none());

    let progressed = report(with_progress(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        100,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        &fsl_replay_spine::spine::ProgressLedger::new(),
    ));
    assert!(progressed.authenticated_temporal_selection.is_some());
}

/// FR-044-AC-7: incomplete scope evidence cannot establish inactivity even
/// when every observed guard is false.
#[trace("TC-1295", "FR-044-AC-7")]
#[test]
fn timestamped_incomplete_guard_scope_remains_unknown() {
    let mut request = timestamped_with(Unit::TimestampedEach, &[0, 10], &[0, 0], 12, None);
    let bytes = program_source_bytes(&mut request);
    let source = String::from_utf8(bytes.clone()).unwrap();
    *bytes = source
        .replace(
            "on each (q: Counters::Counter) { eventually[0,2] holds(c.value > 0) }",
            "on each (q: Counters::Counter) when (q.value = 1) { eventually[0,2] holds(c.value > 0) }",
        )
        .into_bytes();
    let report = report(request);
    assert!(matches!(outcome(&report), TemporalVerdict::Pending));
    assert_eq!(report.disposition.truth(), None);
}

/// The finite-window request of `TimestampedEach` with the guard `guard`.
fn timestamped_guarded_by(guard: &str, values: &[i64], closed: bool) -> ClauseRunReport {
    let mut request = timestamped_with(Unit::TimestampedEach, &[0, 10], values, 12, Some(12));
    let bytes = program_source_bytes(&mut request);
    let source = String::from_utf8(bytes.clone()).unwrap();
    *bytes = source
        .replace(
            "on each (q: Counters::Counter) { eventually[0,2] holds(c.value > 0) }",
            &format!(
                "on each (q: Counters::Counter) when ({guard}) {{ eventually[0,2] holds(c.value > 0) }}"
            ),
        )
        .into_bytes();
    report(timestamped_changed(request, |trace| {
        trace.progress.scope = closure(closed);
    }))
}

/// FR-044-AC-5, FR-044-AC-7, FR-267-AC-28 (TC-1278): a closed, complete scope
/// whose every guard is false is inactive on the finite-window path as on the
/// batch path; an open scope in the same shape is not decided; a true guard
/// still evaluates.
#[trace("TC-1278", "FR-044-AC-7")]
#[test]
fn a_finite_window_scope_with_every_guard_false_matches_the_batch_inactive_result() {
    let batch = report(finite(Unit::Guarded, "Guarded", &[0, 0, 0]));
    assert!(matches!(outcome(&batch), TemporalVerdict::Inactive));

    let closed = timestamped_guarded_by("q.value = 1", &[0, 0], true);
    assert_temporal_metadata(outcome(&closed), outcome(&batch));
    assert_eq!(closed.category_label(), batch.category_label());
    assert_eq!(closed.disposition.truth(), None);
    assert_eq!(closed.axes().activation, crate::ActivationAxis::Inactive);
    assert_eq!(closed.axes().truth, None);
    assert_eq!(window_report(&closed).basis, SettlementBasis::ClosedScope);

    // The guard becomes true at one position: the clause is active again.
    let active = timestamped_guarded_by("q.value = 1", &[0, 1], true);
    assert!(
        !matches!(outcome(&active), TemporalVerdict::Inactive),
        "{:?}",
        active.disposition
    );
    assert_eq!(active.axes().activation, crate::ActivationAxis::Active);
}

/// FR-044 "Outputs": an open scope whose every guard is false may still
/// activate; the finite-window path does not decide it and reports no truth.
#[trace("TC-1278", "FR-044-AC-5")]
#[test]
fn a_finite_window_open_scope_with_every_guard_false_is_not_decided() {
    let open = timestamped_guarded_by("q.value = 1", &[0, 0], false);
    assert!(matches!(outcome(&open), TemporalVerdict::Pending));
    assert_eq!(open.disposition.truth(), None);
    assert_eq!(open.axes().activation, crate::ActivationAxis::Unknown);
    assert_eq!(open.axes().truth, Some(crate::TruthAxis::Pending));
    assert_eq!(window_report(&open).basis, SettlementBasis::Unsettled);
}

/// A defined undefined guard retains its position, guard locus and cause
/// in both closed and open finite-window scopes.
#[trace("TC-1278", "FR-267-AC-14", "FR-331-AC-9", "FR-044-AC-7")]
#[test]
fn a_finite_window_undefined_on_each_guard_retains_its_cause_and_locus() {
    for closed in [true, false] {
        let mut request = timestamped_named(
            Unit::GuardUndefined,
            "GuardUndefined",
            &[0, 10],
            &[2, 2],
            12,
            Some(12),
        );
        let bytes = program_source_bytes(&mut request);
        *bytes = String::from_utf8(bytes.clone())
            .unwrap()
            .replace(
                "filament.temporal.event-position.false-extension/v1",
                "filament.temporal.timestamped-event.finite-window/v1",
            )
            .into_bytes();
        let window = report(timestamped_changed(request, |trace| {
            trace.progress.scope = closure(closed);
        }));
        match outcome(&window) {
            TemporalVerdict::Undefined {
                at: actual_at,
                cause: actual_cause,
            } => {
                assert_eq!(actual_at, &(0), "closed={closed}");
                assert_eq!(
                    actual_cause,
                    &(fsl_replay_spine::spine::TemporalUndefinedCause::Kernel(
                        filament_exact::Undefined::DivisionByZero,
                    )),
                    "closed={closed}"
                );
            }
            actual => panic!("expected Undefined, got {actual:?}"),
        };
        assert_eq!(window.disposition.exit_code(), 10);
        assert_eq!(window.disposition.truth(), None);
        let fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Observed(counterexample) = window
            .counterexample
            .as_ref()
            .expect("undefined guard evidence")
        else {
            panic!("an observed counterexample");
        };
        assert_eq!(counterexample.trace_position.index(), 0);
        assert_eq!(counterexample.prefix.len(), 1);
        assert_eq!(
            counterexample.kind,
            crate::ObservedTemporalKind::UndefinedEvaluation {
                locus: fsl_eval::temporal::ObservedLocus::Activation,
                cause: fsl_eval::temporal::UndefinedCause::Kernel(
                    filament_exact::Undefined::DivisionByZero,
                ),
            },
        );
    }
}

/// FR-330-AC-9, FR-502 (TC-1295, TC-1296): a finite-window request that
/// carries a ledger retains its progress; a later request under the same
/// binding with a lower watermark is refused for `Watermark`, stage
/// `evaluate`, category `refusal`.
#[trace("TC-1295", "FR-330-AC-9")]
#[test]
fn timestamped_progress_is_admitted_into_the_ledger() {
    let with_ledger_and_watermark = |watermark: u64, carried: &fsl_replay_spine::spine::ProgressLedger| {
        let mut request = timestamped(&[0, 2, 5], &[0, 1, 0], 100, Some(100));
        let trace = timestamped_trace_mut(&mut request);
        trace.progress.watermark = watermark;
        let ClauseRunSelection::Temporal { ledger, .. } = &mut request.selection else {
            panic!("a temporal selection");
        };
        *ledger = Some(carried.clone());
        request
    };
    let first = report(with_ledger_and_watermark(
        100,
        &fsl_replay_spine::spine::ProgressLedger::new(),
    ));
    assert!(matches!(outcome(&first), TemporalVerdict::Holds));
    let retained = first
        .ledger
        .expect("an accepted request returns its updated ledger");
    assert_eq!(retained.len(), 1);
    let refused = report(with_ledger_and_watermark(60, &retained));
    assert_eq!(refused.disposition.stage(), ClauseRunStage::Evaluate);
    assert_eq!(refused.disposition.category(), Category::Refusal);
    let ClauseDisposition::ProgressContradiction(refusal) = &refused.disposition else {
        panic!(
            "expected a progress contradiction, got {:?}",
            refused.disposition
        );
    };
    assert_eq!(
        refusal
            .record
            .fields
            .get("contradicted_dimension")
            .map(String::as_str),
        Some("Watermark")
    );
    assert_eq!(refused.ledger.as_ref(), Some(&retained));
}

mod checked_route_owner;
mod differential;
mod fspec_kinds;
mod progressed;
mod refused;
mod requests;
mod wire;
use requests::emit_original;
pub(in crate::spine::clause::tests) use requests::report;

/// FR-502 (per-occurrence binding): two clauses with equal bodies and
/// different names share one checked clause node, so a binding keyed by the
/// node alone gives them one retained entry. They are two occurrences and
/// each keeps its own progress: `Twin` accepts a watermark below the one
/// `Bounded` retained.
#[trace("FR-502-AC-12", "TC-1296")]
#[test]
fn two_clauses_with_one_body_keep_separate_progress_bindings() {
    let (bounded, ledger) = retained_ledger();
    assert_eq!(ledger.len(), 1);
    let report = report(with_progress(
        finite(Unit::Bounded, "Twin", &[0, 1, 2]),
        50,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 50 },
        &ledger,
    ));
    let updated = report
        .ledger
        .expect("a lower watermark under another occurrence is accepted");
    assert_eq!(updated.len(), 2);
    let twin = updated
        .bindings()
        .find(|binding| **binding != bounded)
        .expect("a second binding")
        .clone();
    assert_eq!(twin.clause, bounded.clause, "equal bodies share one node");
    assert_ne!(twin.occurrence, bounded.occurrence);
    assert_eq!(
        updated
            .entry(&bounded)
            .expect("Bounded's entry")
            .watermark(),
        100
    );
    assert_eq!(updated.entry(&twin).expect("Twin's entry").watermark(), 50);
    // A later lower watermark under `Bounded` is still a regression, and it
    // names the retained 100.
    let regress = report_of_progress(&updated);
    assert_eq!(regress.ledger, Some(updated.clone()));
    // Renaming `Twin` to `Twin2` changes neither entry's key: the same
    // occurrence under the new name finds `Twin`'s entry (watermark 50, so a
    // watermark of 50 is not a regression) and adds no binding.
    let renamed = self::report(with_progress(
        finite(Unit::RenamedTwin, "Twin2", &[0, 1, 2]),
        50,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 50 },
        &updated,
    ));
    let after = renamed.ledger.expect("the renamed clause is accepted");
    let keys =
        |ledger: &fsl_replay_spine::spine::ProgressLedger| ledger.bindings().cloned().collect::<Vec<_>>();
    assert_eq!(keys(&after), keys(&updated));
}

/// `Bounded` asserting a watermark below the 100 it retained: refused.
fn report_of_progress(ledger: &fsl_replay_spine::spine::ProgressLedger) -> ClauseRunReport {
    let report = report(with_progress(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        60,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 60 },
        ledger,
    ));
    let ClauseDisposition::ProgressContradiction(refusal) = &report.disposition else {
        panic!("a progress contradiction, got {:?}", report.disposition);
    };
    assert_eq!(
        refusal
            .record
            .fields
            .get("contradicted_dimension")
            .map(String::as_str),
        Some("Watermark")
    );
    assert_eq!(
        refusal.record.fields.get("retained").map(String::as_str),
        Some("100")
    );
    report
}

fn monitor_json(runs: &[(&str, &ClauseRunReport)]) -> (crate::OutcomeDocument, serde_json::Value) {
    let document = crate::OutcomeDocument::from_clause_runs(None, runs.iter().copied())
        .expect("every run is an item");
    let items = serde_json::to_value(document.items()).expect("typed outcome items serialize");
    (document, items)
}

/// FR-286-AC-8, FR-285-AC-9 (TC-770 step 7): a real clause run that is
/// pending at the end of its finite trace is the only item of a `monitor`
/// document; the item carries the catalog label `pending`, the clause name,
/// no cause and no terminal record, and the document is pending, exit 0.
#[trace("TC-770", "FR-286-AC-8")]
#[trace("TC-770", "FR-285-AC-9")]
#[test]
fn a_pending_clause_run_is_a_pending_monitor_document_that_exits_zero() {
    let pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    let (document, json) = monitor_json(&[("Counters::Counter::Reaches", &pending)]);
    assert_eq!(document.category(), Category::Pending);
    assert_eq!(document.category().exit_code(), 0);
    assert_eq!(document.operation(), crate::Operation::Monitor);
    let items = json.as_array().expect("items");
    assert_eq!(items.len(), 1);
    assert_eq!(items[0]["result"], "pending");
    assert_eq!(items[0]["category"], "pending");
    assert_eq!(items[0]["clause"], "Counters::Counter::Reaches");
    assert_eq!(items[0]["request_index"], 0);
    assert_eq!(items[0].get("cause"), Some(&serde_json::Value::Null));
    for member in ["basis", "certification", "measured", "method"] {
        assert!(
            items[0].get(member).is_none(),
            "{member} is a terminal-record member"
        );
    }
    assert!(!json.to_string().contains("\"undefined\""));
    assert_eq!(items[0]["category"], pending.category().as_str());
}

/// FR-286-AC-9 (TC-770 step 8): an indeterminate run serializes with the
/// catalog label and FR-501's reason and exits 11; with a pending run it is
/// indeterminate; with a `Completed(false)` run it is a violation, exit 10;
/// a `Completed(true)` run alone is the item `tested`, success.
#[trace("TC-770", "FR-286-AC-9")]
#[test]
fn indeterminate_and_mixed_clause_runs_rank_by_severity() {
    let indeterminate = report(timestamped(&[0], &[0], 5, None));
    let pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    let refuted = report(finite(Unit::Bounded, "Bounded", &[0, 1, 2]));
    let held = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]));

    let (document, json) = monitor_json(&[("Indeterminate", &indeterminate)]);
    assert_eq!(document.category(), Category::Indeterminate);
    assert_eq!(document.category().exit_code(), 11);
    assert_eq!(json[0]["result"], "indeterminate");
    assert_eq!(json[0]["category"], "indeterminate");
    assert_eq!(json[0]["clause"], "Indeterminate");
    assert_eq!(json[0]["cause"]["kind"], "incomplete-input");
    assert_eq!(json[0]["cause"]["where"], "position 0");

    let (document, json) =
        monitor_json(&[("Reaches", &pending), ("Indeterminate", &indeterminate)]);
    assert_eq!(document.category(), Category::Indeterminate);
    assert_eq!(json[1]["request_index"], 1);

    let (document, json) = monitor_json(&[
        ("Reaches", &pending),
        ("Indeterminate", &indeterminate),
        ("Bounded", &refuted),
    ]);
    assert_eq!(document.category(), Category::Violation);
    assert_eq!(document.category().exit_code(), 10);
    assert_eq!(json[2]["result"], "refuted");
    assert_eq!(json[2]["category"], "violation");

    let (document, json) = monitor_json(&[("Reaches", &pending), ("Bounded", &refuted)]);
    assert_eq!(document.category(), Category::Violation);
    assert_eq!(json[0]["result"], "pending");

    let (document, json) = monitor_json(&[("Reaches", &held)]);
    assert_eq!(document.category(), Category::Success);
    assert_eq!(json[0]["result"], "tested");
    assert_eq!(json[0]["category"], "success");
    for (run, item) in [&indeterminate, &pending, &refuted, &held].into_iter().zip(
        monitor_json(&[
            ("a", &indeterminate),
            ("b", &pending),
            ("c", &refuted),
            ("d", &held),
        ])
        .0
        .items(),
    ) {
        assert_eq!(item.category(), run.category());
        assert_eq!(item.category().as_str(), run.disposition.category_label());
        assert_eq!(item.category().exit_code(), run.disposition.exit_code());
    }
}

/// FR-286 table (TC-770 step 8): the label `undefined` appears exactly when
/// the item's category is undefined, a monitor `InsufficientData` item with
/// reason `insufficient-data`; a refusal is `declined` and an evaluator
/// fault is no item.
#[trace("TC-770", "FR-286-AC-8")]
#[test]
fn the_undefined_label_is_written_only_for_the_undefined_category() {
    let synthetic = |disposition| ClauseRunReport {
        binding: None,
        basis: SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: super::super::ClauseRunUsage::default(),
        consequent_source_events: crate::spine::clause::ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
        ledger: None,
    };
    let insufficient = synthetic(ClauseDisposition::Temporal(TemporalVerdict::Undefined {
        at: 3,
        cause: fsl_replay_spine::spine::TemporalUndefinedCause::InsufficientData {
            atom: 0,
            count: 1,
            min_count: 2,
        },
    }));
    let (document, json) = monitor_json(&[("Window", &insufficient)]);
    assert_eq!(document.category(), Category::Undefined);
    assert_eq!(json[0]["result"], "undefined");
    assert_eq!(json[0]["cause"]["kind"], "insufficient-data");

    let violated = report(finite(Unit::Undefined, "Undefined", &[0, 1, 2]));
    let (_, json) = monitor_json(&[("Undefined", &violated)]);
    assert_eq!(json[0]["result"], "refuted");
    assert_eq!(json[0]["cause"]["kind"], "undefined-evaluation");
    assert_eq!(json[0]["cause"]["where"], "position 2");

    let fault = synthetic(ClauseDisposition::EvaluateFault(
        filament_semantic_value::catalog::InternalFault::new("monitor", "test"),
    ));
    assert!(matches!(
        crate::OutcomeDocument::from_clause_runs(None, [("Fault", &fault)]),
        Err(crate::ClauseRunNotAnItem::Category(
            Category::InternalFailure
        ))
    ));
}

fn synthetic_report(disposition: ClauseDisposition) -> ClauseRunReport {
    ClauseRunReport {
        binding: None,
        basis: SettlementBasis::Unavailable,
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: super::super::ClauseRunUsage::default(),
        consequent_source_events: crate::spine::clause::ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
        ledger: None,
    }
}

pub(in crate::spine::clause::tests) fn item_json(
    clause: &str,
    run: &ClauseRunReport,
) -> serde_json::Value {
    monitor_json(&[(clause, run)]).1[0].clone()
}

/// FR-286-AC-10, FR-286-AC-11, FR-286-AC-12 (TC-770 step 9): a violated item
/// carries FR-283's position and counterexample and no cause; an undefined
/// evaluation adds the `undefined-evaluation` cause; insufficient data
/// carries position, count and min_count and no counterexample.
#[trace("TC-770", "FR-286-AC-10")]
#[trace("TC-770", "FR-286-AC-11")]
#[trace("TC-770", "FR-286-AC-12")]
#[test]
fn violated_undefined_and_insufficient_data_items_carry_their_record_members() {
    let violated = item_json(
        "Bounded",
        &report(finite(Unit::Bounded, "Bounded", &[0, 1, 2])),
    );
    assert_eq!(violated["result"], "refuted");
    assert_eq!(violated["category"], "violation");
    assert_eq!(violated["clause"], "Bounded");
    assert_eq!(violated["position"], 0);
    assert_eq!(violated.get("cause"), Some(&serde_json::Value::Null));
    assert_eq!(violated["counterexample"]["trace_position"], 0);
    assert_eq!(
        violated["counterexample"]["prefix"]
            .as_array()
            .map(Vec::len),
        Some(3)
    );
    assert_eq!(violated["counterexample"]["loop"], serde_json::json!([]));
    assert!(violated.get("witness").is_none());
    assert!(violated.get("count").is_none() && violated.get("min_count").is_none());

    let undefined = item_json(
        "Undefined",
        &report(finite(Unit::Undefined, "Undefined", &[0, 1, 2])),
    );
    assert_eq!(undefined["result"], "refuted");
    assert_eq!(undefined["category"], "violation");
    assert_eq!(undefined["position"], 2);
    assert_eq!(undefined["counterexample"]["trace_position"], 2);
    assert_eq!(undefined["cause"]["kind"], "undefined-evaluation");
    assert_eq!(undefined["cause"]["where"], "position 2");
    assert_eq!(undefined["cause"]["cause"], "division-by-zero");
    assert!(undefined["cause"].get("code").is_none());
    assert!(undefined.get("witness").is_none());

    let insufficient = synthetic_report(ClauseDisposition::Temporal(TemporalVerdict::Undefined {
        at: 0,
        cause: fsl_replay_spine::spine::TemporalUndefinedCause::InsufficientData {
            atom: 0,
            count: 1,
            min_count: 2,
        },
    }));
    let json = item_json("Window", &insufficient);
    assert_eq!(json["result"], "undefined");
    assert_eq!(json["category"], "undefined");
    assert_eq!(json["cause"]["kind"], "insufficient-data");
    assert_eq!(json["position"], 0);
    assert_eq!(json["count"], 1);
    assert_eq!(json["min_count"], 2);
    assert!(json.get("counterexample").is_none() && json.get("witness").is_none());
    let document = crate::OutcomeDocument::from_clause_runs(None, [("Window", &insufficient)])
        .expect("an item");
    assert_eq!(document.category().exit_code(), 10);
}

/// FR-286 table (TC-770 step 8): the incomplete, unsupported and declined
/// rows each carry their label, category, exit and cause from a real run.
#[trace("TC-770", "FR-286-AC-9")]
#[test]
fn incomplete_unsupported_and_declined_rows_carry_their_labels_and_causes() {
    let mut starved = lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]);
    starved.accounting = default_accounting(0);
    let starved = item_json("Reaches", &report(starved));
    assert_eq!(starved["result"], "incomplete");
    assert_eq!(starved["category"], "incomplete");
    assert_eq!(starved["cause"]["kind"], "limit-reached");
    assert_eq!(starved["cause"]["limit"], "work_units");
    assert_eq!(starved["cause"]["setting"], "accounting.work_units");

    let fair = report(lasso(Unit::Infinite, "Fair", 0, &[0, 1, 2]));
    assert_eq!(fair.disposition.exit_code(), 21);
    let fair = item_json("Fair", &fair);
    assert_eq!(fair["result"], "unsupported");
    assert_eq!(fair["category"], "unsupported");
    assert_eq!(fair["cause"]["kind"], "missing-fairness-premise");
    assert_eq!(fair["cause"]["code"], "unsupported_projection");

    let empty_loop = report(lasso(Unit::Infinite, "Reaches", 3, &[0, 1, 2]));
    assert_eq!(empty_loop.disposition.exit_code(), 20);
    let empty_loop = item_json("Reaches", &empty_loop);
    assert_eq!(empty_loop["result"], "declined");
    assert_eq!(empty_loop["category"], "refusal");
    assert_eq!(empty_loop["cause"]["kind"], "invalid-value");
    assert_eq!(empty_loop["cause"]["code"], "invalid_runtime_input");
    assert!(empty_loop["cause"]["message"]
        .as_str()
        .is_some_and(|message| message.contains("loop")));

    let empty_finite = item_json("Reaches", &report(finite(Unit::Infinite, "Reaches", &[])));
    assert_eq!(empty_finite["result"], "declined");
    assert!(empty_finite["cause"]["message"]
        .as_str()
        .is_some_and(|message| message.contains("trace")));

    let nonempty_lasso = item_json(
        "Reaches",
        &report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2])),
    );
    assert_ne!(nonempty_lasso["result"], "declined");

    let ghost = item_json("Reaches", &report(ghost()));
    assert_eq!(ghost["result"], "declined");
    assert_eq!(ghost["cause"]["kind"], "wrong-role-mapping");
    assert_eq!(ghost["cause"]["code"], "invalid_runtime_input");
}

/// FR-286 table (FR-501): the item's indeterminate cause is the result
/// report's own spelling of each of the five reasons, and a reason that names
/// a position puts it on the item.
#[trace("TC-770", "FR-286-AC-9")]
#[test]
fn every_indeterminate_reason_is_spelled_as_the_result_report_spells_it() {
    use fsl_replay_spine::spine::TemporalIndeterminateReason as Reason;
    let reasons = [
        Reason::MissingValuation {
            position: 1,
            atom: "p".to_owned(),
            instance: None,
            also_held_by: Vec::new(),
        },
        Reason::MissingValuation {
            position: 1,
            atom: "p".to_owned(),
            instance: Some("i".to_owned()),
            also_held_by: vec!["j".to_owned()],
        },
        Reason::ConflictingValuation {
            position: 1,
            atom: "p".to_owned(),
        },
        Reason::IncompleteInput,
        Reason::MissingHistory,
        Reason::StraddlesBound,
    ];
    for reason in reasons {
        let run = synthetic_report(ClauseDisposition::Temporal(
            TemporalVerdict::Indeterminate {
                at: 0,
                reason: reason.clone(),
            },
        ));
        let item = item_json("W", &run);
        let record: serde_json::Value = serde_json::from_slice(
            &fsl_replay_spine::spine::write_clause_run_result(&run).expect("the record writes"),
        )
        .expect("the record is JSON");
        let mut cause = item["cause"].clone();
        assert_eq!(cause["where"], "position 0");
        cause.as_object_mut().expect("object").remove("where");
        assert_eq!(
            cause, record["disposition"]["temporal"]["reason"],
            "{reason:?}"
        );
        assert_eq!(
            item["position"],
            cause.get("position").cloned().unwrap_or_default()
        );
    }
}

/// FR-286 table: finite-window and next-event pending runs are pending items
/// with no cause and no record members.
#[trace("TC-770", "FR-286-AC-8")]
#[test]
fn window_and_next_event_pending_runs_are_bare_pending_items() {
    let window = report(timestamped(&[0], &[0], 1, Some(1)));
    assert!(matches!(
        outcome(&window),
        TemporalVerdict::PendingWindow { .. }
    ));
    let next = synthetic_report(ClauseDisposition::Temporal(
        TemporalVerdict::PendingNextEvent { at: 1 },
    ));
    for run in [&window, &next] {
        let item = item_json("W", run);
        assert_eq!(item["result"], "pending");
        assert_eq!(item["category"], "pending");
        assert_eq!(item.get("cause"), Some(&serde_json::Value::Null));
        for member in [
            "position",
            "counterexample",
            "witness",
            "count",
            "min_count",
        ] {
            assert!(item.get(member).is_none(), "{member}");
        }
    }
}

/// FR-286-AC-10 (TC-770 step 9): a violated item carries a `witness` member
/// exactly when the report holds a separating witness record, in the
/// `native-run-result/2` writer's spelling; the closed-scope run holds none.
#[trace("TC-770", "FR-286-AC-10")]
#[test]
fn a_violated_item_carries_a_witness_exactly_when_the_report_holds_one() {
    let mut run = report(finite(Unit::Bounded, "Bounded", &[0, 1, 2]));
    assert!(run.witness.is_none());
    assert!(item_json("Bounded", &run).get("witness").is_none());

    run.witness = super::witness::run("AllBelow", super::witness::Snapshot::High, "mid").witness;
    let item = item_json("Bounded", &run);
    let expected = super::witness::decisive_witness_wire();
    assert!(expected.is_object());
    assert_eq!(item["witness"], expected);
    assert_eq!(item["position"], 0);
    assert_eq!(item["counterexample"]["trace_position"], 0);
    assert_eq!(item.get("cause"), Some(&serde_json::Value::Null));

    let mut pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    pending.witness = run.witness.clone();
    assert!(item_json("Reaches", &pending).get("witness").is_none());
}

/// An item whose clause-run record cannot be written is an error, not an
/// item without its members: a violation whose report holds no counterexample.
#[trace("TC-770", "FR-286-AC-10")]
#[test]
fn a_violation_without_its_counterexample_is_a_record_error() {
    let run = synthetic_report(ClauseDisposition::Temporal(TemporalVerdict::Violated {
        at: 0,
    }));
    assert!(matches!(
        crate::OutcomeDocument::from_clause_runs(None, [("V", &run)]),
        Err(crate::ClauseRunNotAnItem::Record(error))
            if matches!(error.as_ref(), fsl_replay_spine::spine::NativeRunResultError::Counterexample)
    ));
}

/// Temporal Holds, Pending and Undefined reports have no witness (FR-266).
#[trace("TC-1160", "FR-266-AC-4")]
#[test]
fn valid_temporal_reports_have_no_witness_item_member() {
    let held = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1, 2]));
    assert!(matches!(outcome(&held), TemporalVerdict::Holds));

    let pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    assert!(matches!(outcome(&pending), TemporalVerdict::Pending));

    let pending_window = report(timestamped(&[0], &[0], 1, Some(1)));
    assert!(matches!(
        outcome(&pending_window),
        TemporalVerdict::PendingWindow { .. }
    ));

    let undefined = report(finite(Unit::Undefined, "Undefined", &[0, 1, 2]));
    assert!(matches!(
        outcome(&undefined),
        TemporalVerdict::Undefined { .. }
    ));

    for run in [&held, &pending, &pending_window, &undefined] {
        assert!(run.witness.is_none());
        let item = item_json("V", run);
        assert!(item.get("witness").is_none());
    }
    for run in [&held, &pending] {
        let item = item_json("V", run);
        for member in [
            "position",
            "counterexample",
            "witness",
            "count",
            "min_count",
        ] {
            assert!(item.get(member).is_none(), "{member}");
        }
    }
}

/// FR-330-AC-12: a temporal violation carries `decisive` beside its
/// counterexample. Over a
/// three-position trace whose position-2 collection is 3, 0, 5, the `forall`
/// violation names the `forall`'s occurrence key, element 0, index 1 and
/// the value path to that element; an atom no quantifier decides gives
/// element `false`, no quantifier, no index and the empty path at the
/// observation's root. Neither carries a witness, a held run carries no
/// `decisive`, and FR-267's written record holds none.
#[trace("TC-840", "FR-330-AC-12", "FR-267-AC-19")]
#[test]
fn a_temporal_violation_carries_its_decisive_information() {
    use crate::{ValuePathStep, ValuePathSubject};
    let forall = report(finite(Unit::Decisive, "Decisive", &[1, 1, 0]));
    match outcome(&forall) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(2));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert!(forall.witness.is_none());
    let decisive = forall.decisive.as_ref().expect("a decisive record");
    let quantifier = decisive.quantifier.as_ref().expect("the forall decides");
    assert_eq!(decisive.index, Some(1));
    assert!(
        matches!(&decisive.element, filament_exact::Value::Integer(n) if *n == filament_exact::Integer::from(0_i64))
    );
    assert_eq!(decisive.value_path.observation.identity, "counter-2");
    assert!(matches!(
        decisive.value_path.subject,
        ValuePathSubject::Built(_)
    ));
    assert!(matches!(
        decisive.value_path.steps.as_slice(),
        [ValuePathStep::Index(1)]
    ));
    assert_eq!(
        forall
            .counterexample
            .as_ref()
            .map(|counterexample| match counterexample {
                fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Observed(observed) =>
                    observed.trace_position.index(),
                fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Model(model) => model.trace_position.index(),
            }),
        Some(2)
    );

    let item = item_json("Decisive", &forall);
    assert_eq!(item["position"], 2);
    assert_eq!(item["counterexample"]["trace_position"], 2);
    assert!(item["counterexample"].get("decisive").is_none());
    assert!(item.get("witness").is_none());
    assert_eq!(item["decisive"]["index"], 1);
    assert_eq!(
        item["decisive"]["quantifier"]["ordinal"],
        quantifier.origin().ordinal()
    );
    assert!(item["decisive"]["quantifier"]["node_id"].is_string());
    assert_eq!(
        item["decisive"]["value_path"]["steps"],
        serde_json::json!([{"tag": "index", "index": 1}])
    );
    assert!(item["decisive"].get("element").is_some());

    let plain = report(finite(Unit::Decisive, "Plain", &[1, 1, 0]));
    match outcome(&plain) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(2));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    let decisive = plain.decisive.as_ref().expect("a decisive record");
    assert_eq!(decisive.quantifier, None);
    assert_eq!(decisive.index, None);
    assert!(matches!(
        decisive.element,
        filament_exact::Value::Boolean(false)
    ));
    assert_eq!(decisive.value_path.observation.identity, "counter-2");
    assert!(matches!(
        decisive.value_path.subject,
        ValuePathSubject::Object(_)
    ));
    assert!(decisive.value_path.steps.is_empty());
    let item = item_json("Plain", &plain);
    assert!(item["decisive"].get("quantifier").is_none());
    assert!(item["decisive"].get("index").is_none());
    assert_eq!(
        item["decisive"]["element"],
        serde_json::json!({"kind": "boolean", "value": false})
    );
    assert_eq!(
        item["decisive"]["value_path"]["steps"],
        serde_json::json!([])
    );

    let held = report(finite(Unit::Decisive, "Decisive", &[1, 1, 1]));
    assert!(matches!(outcome(&held), TemporalVerdict::Holds));
    assert!(held.decisive.is_none());
    assert!(item_json("Decisive", &held).get("decisive").is_none());

    // FR-267-AC-19: the written record holds no `decisive` anywhere.
    let written = fsl_replay_spine::spine::write_clause_run_result(&forall).expect("the record writes");
    let written = String::from_utf8(written).expect("UTF-8");
    assert!(!written.contains("decisive\""), "{written}");

    let value: serde_json::Value = serde_json::from_str(&written).expect("JSON");
    assert_eq!(value["disposition"]["temporal"]["kind"], "violated");
    assert_eq!(value["disposition"]["temporal"]["position"], 2);
    assert_eq!(
        value["disposition"]["temporal"]["counterexample"]["trace_position"],
        2
    );
    assert!(value["disposition"]["temporal"].get("decisive").is_none());
    let fsl_replay_spine::spine::NativeRunResult::Clause(record) =
        fsl_replay_spine::spine::read_native_run_result(written.as_bytes()).expect("the result reads")
    else {
        panic!("a clause result");
    };
    let Some(fsl_replay_spine::spine::TemporalRecord::Violated { position, .. }) = record.temporal() else {
        panic!("a violated temporal result");
    };
    assert_eq!(*position, 2);
    let decoded_verdict = record
        .temporal()
        .and_then(fsl_replay_spine::spine::TemporalRecord::verdict)
        .expect("the violated record retains its verdict");
    assert_temporal_metadata(&decoded_verdict, outcome(&forall));
    let Some(fsl_replay_spine::spine::TemporalRecord::Violated { counterexample, .. }) = record.temporal()
    else {
        unreachable!("the temporal result was checked above");
    };
    assert_eq!(counterexample.trace_position(), 2);
    let fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Observed(expected) = forall
        .counterexample
        .as_ref()
        .expect("the report counterexample")
    else {
        panic!("the observed trace counterexample");
    };
    // A finite trace reads back as its documents in `prefix` and an empty
    // `loop` (FR-330 Outputs).
    let documents = [
        ("test", "counter-0"),
        ("test", "counter-1"),
        ("test", "counter-2"),
    ];
    assert_eq!(
        expected
            .prefix
            .iter()
            .map(|step| (
                step.document.authority.as_str(),
                step.document.identity.as_str()
            ))
            .collect::<Vec<_>>(),
        documents
    );
    assert_eq!(expected.loop_start, None);
    assert_eq!(counterexample.prefix().collect::<Vec<_>>(), documents);
    assert_eq!(counterexample.loop_documents().count(), 0);
    assert_eq!(
        value["disposition"]["temporal"]["counterexample"]["loop"],
        serde_json::json!([])
    );
    assert_eq!(record.basis(), "closed-scope");

    let mut injected = value;
    injected["disposition"]["temporal"]["decisive"] = serde_json::json!({});
    let error = match fsl_replay_spine::spine::read_native_run_result(
        &serde_json::to_vec(&injected).expect("JSON bytes"),
    ) {
        Err(error) => error,
        Ok(_) => panic!("decisive is not a temporal member"),
    };
    assert!(error.to_string().contains("decisive"), "{error}");
}

/// The decisive record of an atom no quantifier decides: element `false`,
/// no quantifier, no index and the empty path at the root of the observation
/// `identity`.
fn assert_undecided(report: &ClauseRunReport, identity: &str, position: u64) {
    let decisive = report.decisive.as_ref().expect("a decisive record");
    assert_eq!(decisive.position, Some(position));
    assert_eq!(decisive.quantifier, None);
    assert_eq!(decisive.index, None);
    assert!(matches!(
        decisive.element,
        filament_exact::Value::Boolean(false)
    ));
    assert_eq!(decisive.value_path.observation.identity, identity);
    assert!(matches!(
        decisive.value_path.subject,
        crate::ValuePathSubject::Object(_)
    ));
    assert!(decisive.value_path.steps.is_empty());
}

/// FR-330-AC-12: `Bounded` over `Finite` 0, 1, 2 violates at position 0,
/// where its atom no quantifier decides is false: `decisive` is undecided at
/// the root of the position-0 observation. A pending run (`Reaches` over
/// 0, 1) and an `Undefined` run (FR-330-AC-5's clause) carry none.
#[trace("TC-840", "FR-330-AC-12")]
#[test]
fn only_a_temporal_violation_carries_decisive_information() {
    let bounded = report(finite(Unit::Bounded, "Bounded", &[0, 1, 2]));
    match outcome(&bounded) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&bounded, "counter-0", 0);

    let pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    assert!(matches!(outcome(&pending), TemporalVerdict::Pending));
    assert!(pending.decisive.is_none());

    let undefined = report(finite(Unit::Undefined, "Undefined", &[0, 1, 2]));
    assert!(matches!(
        outcome(&undefined),
        TemporalVerdict::Undefined { at: 2, .. }
    ));
    assert!(undefined.decisive.is_none());
    assert!(item_json("Undefined", &undefined).get("decisive").is_none());
}

/// FR-330-AC-12, AC-14: a lasso and a progressed violation each read the
/// deciding atom over the observation at the decisive position, and a
/// timestamped violation carries no `decisive`.
#[trace("TC-840", "FR-330-AC-12", "FR-330-AC-14")]
#[test]
fn every_trace_shape_reads_decisive_information_at_its_decisive_observation() {
    let looped = report(lasso(Unit::Infinite, "Reaches", 0, &[0, 1]));
    match outcome(&looped) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&looped, "counter-0", 0);

    // AC-14: prefix 0 and loop 1, 2, `always holds(c.value <= 1)`.
    let wrapped = report(lasso(Unit::Safety, "Safety", 1, &[0, 1, 2]));
    match outcome(&wrapped) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&wrapped, "counter-2", 2);

    let progressed = report(with_progress(
        finite(Unit::Bounded, "Bounded", &[0, 1, 2]),
        100,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        &fsl_replay_spine::spine::ProgressLedger::new(),
    ));
    match outcome(&progressed) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&progressed, "counter-0", 0);

    let progressed_each = report(with_progress(
        finite(Unit::DescentBounded, "Each", &[0, 1, 2]),
        100,
        fsl_foundation::progress::ProgressCompleteness::Complete { through: 100 },
        &fsl_replay_spine::spine::ProgressLedger::new(),
    ));
    match outcome(&progressed_each) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&progressed_each, "counter-2", 2);

    let timestamped = report(timestamped(&[0, 1], &[0, 0], 5, Some(5)));
    match outcome(&timestamped) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert!(timestamped.decisive.is_none());
}

/// FR-330-AC-12: the infinite-trace `always holds(c.value <= 1)` over
/// `c.value` 0, 1, 2 is violated at position 0 with the decisive atom read
/// at position 2.
#[trace("TC-840", "FR-330-AC-12")]
#[test]
fn a_violation_reports_the_decisive_position_not_the_activation() {
    let safety = report(finite(Unit::Safety, "Safety", &[0, 1, 2]));
    match outcome(&safety) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&safety, "counter-2", 2);
}

/// FR-330-AC-13: the descent into an implication's consequent, an `until`'s
/// first failing left operand, and the clauses with no decisive atom.
#[trace("TC-840", "FR-330-AC-13")]
#[test]
fn the_decisive_atom_descends_by_operator() {
    let trace = [0, 1, 2];
    let implies = report(finite(Unit::Descent, "Implies", &trace));
    match outcome(&implies) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&implies, "counter-1", 1);

    // An unbounded `until` is outside FR-328's safety fragment, so a finite
    // prefix leaves it pending; a lasso settles it.
    let pending = report(finite(Unit::Descent, "Until", &trace));
    assert!(matches!(outcome(&pending), TemporalVerdict::Pending));
    let until = report(lasso(Unit::Descent, "Until", 1, &trace));
    match outcome(&until) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&until, "counter-2", 2);

    for clause in ["Past", "Negated"] {
        let none = report(finite(Unit::Descent, clause, &trace));
        match outcome(&none) {
            TemporalVerdict::Violated { at: actual_at } => {
                assert_eq!(actual_at, &(0), "{clause}");
            }
            actual => panic!("expected Violated, got {actual:?}"),
        };
        assert!(none.decisive.is_none(), "{clause}");
    }
}

/// FR-330 "The decisive atom": over a lasso whose descent crosses the loop's
/// closing edge, `decisive.position` is the in-trace position, not the
/// unrolled one. With an empty prefix and loop 0, 1 the `eventually[1,1]` of
/// the activation at 1 reads the unrolled position 2, which is position 0.
#[trace("TC-840", "FR-330-AC-12")]
#[test]
fn a_lasso_decisive_position_is_the_in_trace_position() {
    let wrapped = report(lasso(Unit::Descent, "Wrap", 0, &[0, 1]));
    match outcome(&wrapped) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&wrapped, "counter-0", 0);
}

/// FR-330-AC-15: a violation only past the last position has no decisive
/// atom, and the left operand of a bounded `until` is not required at the
/// anchor.
#[trace("TC-840", "FR-330-AC-15")]
#[test]
fn a_false_extension_position_is_no_decisive_atom() {
    let trace = [0, 1, 2];
    let past_end = report(finite(Unit::DescentBounded, "PastEnd", &trace));
    match outcome(&past_end) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert!(past_end.decisive.is_none());

    let between = report(finite(Unit::DescentBounded, "Between", &trace));
    match outcome(&between) {
        TemporalVerdict::Violated { at: actual_at } => {
            assert_eq!(actual_at, &(0));
        }
        actual => panic!("expected Violated, got {actual:?}"),
    };
    assert_undecided(&between, "counter-2", 2);
}

/// FR-330-AC-12: a decisive search that cannot finish within the run's work
/// budget is the run's own `incomplete`, never a violation without its
/// decisive record.
#[trace("TC-840", "FR-330-AC-12")]
#[test]
fn a_decisive_search_the_budget_stops_is_incomplete() {
    let mut stopped = 0;
    for ceiling in 0..60 {
        let mut request = finite(Unit::Safety, "Safety", &[0, 1, 2]);
        request.accounting.work_units = ceiling;
        let run = report(request);
        match outcome(&run) {
            TemporalVerdict::Violated { at: 0 } => {
                assert_undecided(&run, "counter-2", 2);
            }
            _ => {
                assert_eq!(run.disposition.category(), Category::Incomplete);
                assert!(run.decisive.is_none());
                stopped += 1;
            }
        }
    }
    assert!(stopped > 0);
}

/// A lasso position past its prefix reads the observation it wraps to in
/// the loop; an empty loop has none.
#[trace("TC-840", "FR-330-AC-12")]
#[test]
fn a_lasso_position_wraps_into_its_loop() {
    use crate::spine::clause::temporal::observation_slot;
    let request = lasso(Unit::Infinite, "Reaches", 1, &[0, 1, 2]);
    let ClauseRunSelection::Temporal { trace, .. } = &request.selection else {
        panic!("a temporal selection");
    };
    let slots: Vec<_> = (0..6).map(|at| observation_slot(trace, at)).collect();
    assert_eq!(
        slots,
        [Some(0), Some(1), Some(2), Some(1), Some(2), Some(1)]
    );
    let TraceInput::Lasso { prefix, .. } = trace else {
        panic!("a lasso");
    };
    let empty = TraceInput::Lasso {
        prefix: prefix.clone(),
        repeat: Vec::new(),
    };
    assert_eq!(observation_slot(&empty, 0), Some(0));
    assert_eq!(observation_slot(&empty, 1), None);
}

/// A unit with a `duration` window written in seconds and milliseconds of
/// the selected package's `Time`, with a clock in `ms` selected. The unit is
/// named as the model package, not as a library of its own. The I2 reader
/// looks a clause's clock unit node up in the clause's package (QuireIR
/// `check_clause`), while the emitter writes a model-owned unit node in the
/// model's (FR-322-AC-99), so a model-owned clock under a differently named
/// library is refused at read-back with `unit-mismatch`; the fixture stays on
/// the one naming the reader accepts until the IR clock-unit-node resolution
/// is ruled on (QSL-1662).
struct MixedUnitClock {
    checked: fsl_replay_spine::spine::CheckedUnit,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    selections: Vec<fsl_package_base::TemporalClockSelection>,
    millisecond: String,
}

fn mixed_unit_clock(checked_with_selections: bool) -> MixedUnitClock {
    mixed_unit_clock_in(
        super::receiver_frames::fixture::PACKAGE,
        checked_with_selections,
    )
}

/// [`mixed_unit_clock`] with the unit compiled as `library`, a package other
/// than the model package that owns the time units (FSpec FR-370-AC-20: the
/// clock unit node is the unit's own node in its owning package).
fn mixed_unit_clock_in(library: &str, checked_with_selections: bool) -> MixedUnitClock {
    mixed_unit_clock_with_declarations(library, checked_with_selections, "", "")
}

fn mixed_unit_clock_with_declarations(
    library: &str,
    checked_with_selections: bool,
    profiles: &str,
    declarations: &str,
) -> MixedUnitClock {
    use fsl_replay_spine::spine::{check, parse, select, DependencyInput, ParseRequest, SpineLimits};

    let package = super::receiver_frames::fixture::PACKAGE;
    let mut document = super::receiver_frames::fixture::document(&[], &[]);
    let origin = document["types"][0]["origin"].clone();
    let time = format!("ix://{package}/dimension/Time");
    let second = format!("ix://{package}/unit/s");
    let millisecond = format!("ix://{package}/unit/ms");
    document["dimensions"] = json!([{
        "identity": time, "name": "Time", "base": true, "terms": [], "origin": origin,
    }]);
    document["units"] = json!([
        {"identity": second, "name": "s", "dimension": time, "scale": "1", "offset": "0",
         "origin": origin},
        {"identity": millisecond, "name": "ms", "dimension": time, "target": second,
         "scale": "1/1000", "offset": "0", "origin": origin},
    ]);
    let document = serde_json::to_vec(&document).expect("the fixture stays JSON");
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
         {profiles}\
         model Counters = {package:?};\n\
         record Sample {{ v: Int[0, 9]; }}\n\
         temporal Window using t over (e: Sample) clock \"plant-ms\" on origin \
         {{ always[0,3] (count over past[0 Counters::s, 300000 Counters::ms] >= 1) }}\n\
         {declarations}"
    );
    let identity = fsl_foundation::SourceIdentity::new("test", "window");
    let cancel = filament_exact::Cancel::new();
    let limits = SpineLimits::default();
    let parsed = parse(
        &ParseRequest {
            source: &identity,
            path: "window.native",
            bytes: text.as_bytes(),
        },
        limits.source,
        &cancel,
    )
    .expect("S1 and S2 read the unit")
    .into_value();
    let span = parsed
        .unit()
        .forms()
        .iter()
        .find(|form| matches!(form.form(), fsl_forms::DeclarationForm::Temporal(_)))
        .map(fsl_forms::ParsedForm::span)
        .expect("the clause form");
    let selections = vec![fsl_package::temporal_clock_selection(
        parsed.source().reference().clone(),
        span,
        fsl_package::ClockConfiguration::TimestampedEvent {
            timestamp_unit: millisecond.as_str().into(),
        },
    )];
    let models = select(&parsed, &packages, limits.model, &cancel)
        .expect("I1 admits the package")
        .into_value();
    let checked = check(
        fsl_replay_spine::spine::CheckSubject {
            parsed: &parsed,
            execution_points: Some(&BTreeMap::new()),
        },
        fsl_replay_spine::spine::UnitCheckOptions {
            temporal_selections: if checked_with_selections {
                &selections
            } else {
                &[]
            },
            ..fsl_replay_spine::spine::UnitCheckOptions::new(
                library.to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                &cancel,
            )
        },
    )
    .unwrap_or_else(|failure| panic!("the unit checks: {failure:?}"))
    .into_value();
    MixedUnitClock {
        checked,
        packages,
        selections,
        millisecond,
    }
}

/// FR-337 "Aggregate formula emission" item 7 through the spine: the clock
/// selection the check stage receives reaches S3, so a `duration` window
/// written in seconds and milliseconds of the selected package's `Time` is
/// emitted in the selected clock unit, both bounds converted exactly
/// (FSpec FR-370, `past[0 s, 300000 ms]` under a clock in `ms` is `0` and
/// `300000` of `ms`).
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_spine_converts_a_duration_window_to_the_selected_clock_unit() {
    use fsl_replay_spine::spine::{package_with_temporal_selections, PackageEmissionLimits};

    let MixedUnitClock {
        checked,
        selections,
        millisecond,
        ..
    } = mixed_unit_clock(true);
    let cancel = filament_exact::Cancel::new();
    let emitted = package_with_temporal_selections(
        &checked,
        &selections,
        PackageEmissionLimits::default(),
        &cancel,
    )
    .unwrap_or_else(|failure| panic!("the unit emits: {failure:?}"))
    .into_value();
    let wire: serde_json::Value =
        serde_json::from_slice(emitted.package().bytes()).expect("the package is JSON");
    let nodes = wire["semantic_graph"]["nodes"].as_array().expect("nodes");
    let [aggregate] = nodes
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.temporal.aggregate")
        .collect::<Vec<_>>()[..]
    else {
        panic!("one aggregate node");
    };
    let bound = |name: &str| {
        aggregate["body"]["arguments"][0]["members"]
            .as_array()
            .expect("members")
            .iter()
            .find(|member| member["name"] == name)
            .map(|member| member["value"].clone())
            .unwrap_or_else(|| panic!("a binding {name}"))
    };
    for (name, value) in [("lower", "0"), ("upper", "300000")] {
        let bound = bound(name);
        assert_eq!(bound["value"], value, "{name}");
        assert_eq!(
            bound["type"]["path"],
            json!(["scalar_type", "unit", millisecond]),
            "{name}"
        );
    }
}

/// QSL-1662, FR-337 "Aggregate formula emission": the model-check re-emit
/// resolves a clause's identity from a package checked with the same clock
/// selections, for a `duration` window written in a unit other than the
/// clock unit. The item and closure re-emit paths resolve through this one
/// call (`ModelCheckItem::instances_for`).
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_model_check_reemit_accepts_a_duration_window_in_another_unit() {
    use fsl_replay_base::model_check::identity::ClauseIdentity;

    let MixedUnitClock {
        checked,
        packages,
        selections,
        ..
    } = mixed_unit_clock(true);
    let package = checked.package();
    let [node] = package.checked().temporal_clauses() else {
        panic!("one clause");
    };
    let identity = ClauseIdentity::resolve(
        package,
        &packages,
        node.clause(),
        &selections,
        &filament_exact::Cancel::new(),
        fsl_package_base::EmitLimits::fixture(),
    )
    .unwrap_or_else(|refusal| panic!("the re-emit resolves the clause: {refusal}"));
    assert!(identity.over().is_some(), "the clause ranges over `e`");
    assert_eq!(
        identity.occurrence(),
        &fsl_replay_base::model_check::identity::node_occurrence(node)
    );
    // The package the re-emit wrote holds the window's bounds in the clock
    // unit: `0` and `300000` of `ms`.
    let emitted = emit_original(package, &selections)
        .unwrap_or_else(|refusal| panic!("the package emits: {refusal}"));
    let wire: serde_json::Value =
        serde_json::from_slice(emitted.package().bytes()).expect("the package is JSON");
    let bounds = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.temporal.aggregate")
        .flat_map(|node| node["body"]["arguments"][0]["members"].as_array().cloned())
        .flatten()
        .filter(|member| member["name"] == "lower" || member["name"] == "upper")
        .map(|member| {
            (
                member["name"].as_str().map(str::to_owned),
                member["value"]["value"].as_str().map(str::to_owned),
                member["value"]["type"]["path"][2]
                    .as_str()
                    .map(str::to_owned),
            )
        })
        .collect::<Vec<_>>();
    let ms = Some(format!(
        "ix://{}/unit/ms",
        super::receiver_frames::fixture::PACKAGE
    ));
    assert_eq!(
        bounds,
        [
            (Some("lower".to_owned()), Some("0".to_owned()), ms.clone()),
            (Some("upper".to_owned()), Some("300000".to_owned()), ms),
        ]
    );
}

/// QSL-1662: the re-emit does not run S3, so a package checked without the
/// clock selection keeps its `duration` bounds in the written unit and the
/// emitter refuses it, naming `timestamp_unit`, rather than emitting a bound
/// that is not in the clock unit. The subject of a model check is checked with
/// the same selections it is re-emitted with. Pinned as the current contract;
/// a spec ruling on whether the re-emit paths re-run S3 instead is pending
/// (QSL-1662), and this test follows it.
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_model_check_reemit_refuses_a_package_checked_without_the_clock_selection() {
    use fsl_replay_base::model_check::identity::{ClauseIdentity, ClauseRootRefusal};

    let MixedUnitClock {
        checked,
        packages,
        selections,
        ..
    } = mixed_unit_clock(false);
    let package = checked.package();
    let [node] = package.checked().temporal_clauses() else {
        panic!("one clause");
    };
    let refusal = ClauseIdentity::resolve(
        package,
        &packages,
        node.clause(),
        &selections,
        &filament_exact::Cancel::new(),
        fsl_package_base::EmitLimits::fixture(),
    )
    .expect_err("a bound in the written unit is no bound in the clock unit");
    let ClauseRootRefusal::Package(message) = refusal else {
        panic!("a package refusal: {refusal:?}");
    };
    assert!(
        message.starts_with("temporal clock selection at ")
            && message.ends_with("has an invalid timestamp_unit"),
        "{message}"
    );
}

/// FR-255-AC-24: the clause-root read-back runs under the caller's
/// `i2.input_bytes`, not a fixed 16 MiB. A bound equal to the emitted package
/// admits; one byte below refuses naming `i2.input_bytes`, that bound and the
/// package's size.
#[trace("TC-3242", "FR-255-AC-24")]
#[test]
fn the_clause_root_read_takes_the_callers_i2_input_bytes() {
    use fsl_replay_base::model_check::identity::{ClauseIdentity, ClauseRootRefusal};
    use fsl_foundation::Setting;

    let MixedUnitClock {
        checked,
        packages,
        selections,
        ..
    } = mixed_unit_clock(true);
    let package = checked.package();
    let [node] = package.checked().temporal_clauses() else {
        panic!("one clause");
    };
    let size = emit_original(package, &selections)
        .unwrap_or_else(|refusal| panic!("the package emits: {refusal}"))
        .package()
        .bytes()
        .len();
    let resolve = |artifact_bytes: usize| {
        let read = fsl_package_base::V2ReadLimits {
            artifact_bytes,
            ..fsl_package_base::V2ReadLimits::bounded(0)
        };
        ClauseIdentity::resolve(
            package,
            &packages,
            node.clause(),
            &selections,
            &filament_exact::Cancel::new(),
            fsl_package_base::EmitLimits::fixture().with_read(read),
        )
    };
    resolve(size).unwrap_or_else(|refusal| panic!("a bound at the size admits: {refusal}"));
    let refusal = resolve(size - 1).expect_err("one byte under the package refuses");
    let ClauseRootRefusal::Limit(limit) = refusal else {
        panic!("a limit refusal naming its setting: {refusal:?}");
    };
    assert_eq!(limit.setting(), Setting::I2InputBytes);
    assert_eq!(limit.configured_bound(), (size - 1) as u64);
    assert_eq!(limit.actual(), size as u128);
}

/// A model-check letter reader no re-emit test reaches.
struct NoLetters;

impl fsl_eval::model_subject::ModelLetters for NoLetters {
    fn atom(
        &self,
        _atom: filament_checked::model::temporal::FormulaNodeId,
        _instance: &fsl_eval::model_subject::ModelInstance,
        _state: &fsl_eval::simulation::model::ModelSimState,
        _meter: &mut filament_exact::Meter,
    ) -> Result<fsl_eval::temporal::AtomReading, fsl_eval::model_subject::AtomStop> {
        unreachable!("the identity of the clause is resolved before any letter is read")
    }

    fn activation(
        &self,
        _instance: &fsl_eval::model_subject::ModelInstance,
        _state: &fsl_eval::simulation::model::ModelSimState,
        _meter: &mut filament_exact::Meter,
    ) -> Result<fsl_eval::temporal::AtomReading, fsl_eval::model_subject::AtomStop> {
        unreachable!("the identity of the clause is resolved before any letter is read")
    }

    fn activation_reads(
        &self,
    ) -> Result<
        std::collections::BTreeSet<fsl_semantics::model::footprint::SymbolicLocation>,
        fsl_semantics::model::footprint::FootprintRefusal,
    > {
        unreachable!("the identity of the clause is resolved before any footprint is read")
    }

    fn reads(
        &self,
        _atom: filament_checked::model::temporal::FormulaNodeId,
    ) -> Result<
        std::collections::BTreeSet<fsl_semantics::model::footprint::SymbolicLocation>,
        fsl_semantics::model::footprint::FootprintRefusal,
    > {
        unreachable!("the identity of the clause is resolved before any footprint is read")
    }
}

/// The model-check subject of [`mixed_unit_clock`]'s package: no population,
/// so the identity of the clause is resolved and nothing else is read.
fn reemit_subject<'a>(
    package: &'a fsl_package::CheckedPackage,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
) -> fsl_eval::model_subject::ModelSubject<'a> {
    fsl_eval::model_subject::ModelSubject {
        simulation: fsl_eval::simulation::model::ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(package),
            packages,
            normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            snapshots,
            initial: Vec::new(),
            universes: Vec::new(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            expansion: fsl_eval::simulation::model::ExpansionLimits {
                max_candidates: 1_000,
            },
            meter: filament_exact::ScalarLimits {
                integer_bits: 1 << 20,
                decimal_digits: 1 << 20,
                scale_expansion: 1 << 20,
                text_input_bytes: 1 << 20,
                text_scalars: 1 << 20,
                normalized_scalars: 1 << 20,
                unit_edges: 1 << 20,
                value_occurrences: 1 << 20,
                work_units: 1 << 30,
                result_units: 1 << 30,
                projection_bytes: 1 << 30,
            },
            emit: fsl_package_base::EmitLimits::fixture(),
        },
        proof_bounds: Vec::new(),
    }
}

/// QSL-1662, the item path (`ModelCheckItem::instances_for`, `item.rs`): the
/// clause's identity is resolved from the subject's package under the
/// selections the caller passes, so a package checked with them is re-emitted
/// and the item goes on to its instances, while the same call without them is
/// refused as `clause-root-unresolved` before any instance is built.
fn item_path_reemits_in(library: &str) {
    use fsl_replay_base::model_check::identity::ClauseRootRefusal;
    use fsl_replay_base::model_check::item::{ItemRefusal, ModelCheckItem};
    use fsl_eval::automaton::SubjectKind;

    let MixedUnitClock {
        checked,
        packages,
        selections,
        ..
    } = mixed_unit_clock_in(library, true);
    let package = checked.package();
    let [node] = package.checked().temporal_clauses() else {
        panic!("one clause");
    };
    let snapshots = std::collections::BTreeMap::new();
    let subject = reemit_subject(package, &packages, &snapshots);
    let system = fsl_eval::simulation::model::ModelSystem::new(subject.simulation.clone())
        .unwrap_or_else(|failure| panic!("the subject admits: {failure:?}"));
    let item = ModelCheckItem::Clause {
        clause: node.clause(),
        letters: &NoLetters,
    };
    let cancel = filament_exact::Cancel::new();
    let with = item.instances_for(
        &subject,
        &system,
        &selections,
        &cancel,
        SubjectKind::Ordinary,
        64,
    );
    assert!(
        !matches!(with, Err(ItemRefusal::ClauseRoot(_))),
        "the selections reach the re-emit: {:?}",
        with.err()
    );
    let without = item.instances_for(&subject, &system, &[], &cancel, SubjectKind::Ordinary, 64);
    assert!(
        matches!(
            without,
            Err(ItemRefusal::ClauseRoot(ClauseRootRefusal::Package(_)))
        ),
        "a re-emit without the selections is refused: {:?}",
        without.err()
    );
}

#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_item_path_passes_the_clock_selections_to_the_reemit() {
    item_path_reemits_in(super::receiver_frames::fixture::PACKAGE);
}

/// QSL-1662: the same path with the unit compiled in a library other than the
/// model package that owns the time units. The owning package itself is
/// asserted by the identity-path test (FSpec FR-370-AC-20).
#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_item_path_places_the_clock_unit_in_the_owning_package() {
    item_path_reemits_in(OTHER_LIBRARY);
}

/// Run actual timestamped record samples through the selected event clock.
fn event_path_forwards_clock_in(library: &str) {
    let MixedUnitClock {
        checked,
        packages,
        selections,
        millisecond,
    } = mixed_unit_clock_in(library, true);
    let request = || ClauseRunRequest {
        source: ClauseRunSource::Program {
            identity: checked.source().identity().clone(),
            path: checked.source().path().to_owned(),
            bytes: checked.source().text().as_bytes().to_vec(),
        },
        package_name: library.to_owned(),
        packages: packages.clone(),
        dependencies: DependencyInput::default(),
        snapshots: BTreeMap::new(),
        invocations: BTreeMap::new(),
        selection: ClauseRunSelection::SampledTemporal {
            name: "Window".to_owned(),
            trace: TraceInput::Timestamped {
                observations: (0..=3)
                    .map(|stamp| fsl_replay_spine::spine::TimestampedObservation {
                        document: fsl_replay_spine::spine::sample_position(r#"{"v":{"integer":"0"}}"#),
                        stamp,
                        order_key: None,
                    })
                    .collect(),
                progress: fsl_foundation::progress::ProgressAssertion {
                    watermark: 3,
                    completeness: fsl_foundation::progress::ProgressCompleteness::Complete {
                        through: 3,
                    },
                    scope: fsl_foundation::progress::ProgressClosure::Closed,
                    execution: fsl_foundation::progress::ProgressClosure::Closed,
                },
                window: Box::new(fsl_replay_spine::spine::TimestampedWindow {
                    binding: Some(fsl_replay_spine::spine::TraceBinding {
                        profile: "filament.temporal.timestamped-event.finite-window/v1".to_owned(),
                        clock_name: "plant-ms".to_owned(),
                        parameters: fsl_package::ClockConfiguration::TimestampedEvent {
                            timestamp_unit: millisecond.as_str().into(),
                        },
                    }),
                    authoritative_origin: true,
                    cover: None,
                    missing_valuations: Vec::new(),
                    late: Default::default(),
                }),
            },
            ledger: None,
        },
        limits: SpineLimits::default(),
        observation_limits: ObservationLimits::default(),
        accounting: default_accounting(1_000_000),
        clocks: Default::default(),
    };
    let with = fsl_replay_spine::spine::run_clause(crate::spine::clause::ClauseRun {
        temporal_selections: &selections,
        ..crate::spine::clause::ClauseRun::from(request())
    })
    .expect("the event request is formed");
    assert!(
        matches!(
            with.disposition,
            ClauseDisposition::Temporal(TemporalVerdict::Holds)
        ),
        "the selected duration window runs over actual events: {:?}",
        with.disposition
    );
    let authenticated = with
        .authenticated_temporal_selection
        .as_ref()
        .expect("the actual event run authenticates its declaration and clock");
    assert_eq!(authenticated.clock_name.as_ref(), "plant-ms");
    assert_eq!(
        authenticated.clock,
        fsl_package::ClockConfiguration::TimestampedEvent {
            timestamp_unit: millisecond.as_str().into(),
        }
    );
    let actual_library: &str = with
        .binding
        .as_ref()
        .expect("the event run retains its package")
        .package_id
        .name
        .as_ref();
    assert_eq!(actual_library, library);

    let without = fsl_replay_spine::spine::run_clause(crate::spine::clause::ClauseRun {
        temporal_selections: &[],
        ..crate::spine::clause::ClauseRun::from(request())
    })
    .expect("the event request is formed without a selected clock");
    let ClauseDisposition::Compile(failure) = &without.disposition else {
        panic!(
            "missing event clock refuses compilation: {:?}",
            without.disposition
        );
    };
    let CompileRefusal::Emit(fsl_package_base::EmitRefusal::ClockSelection(refusal), _) =
        failure.as_ref()
    else {
        panic!("the exact clock selection is missing: {failure:?}");
    };
    assert_eq!(
        refusal.cause,
        fsl_package_base::ClockSelectionCause::MissingClockSelection
    );
    assert_eq!(refusal.clock, "plant-ms");
}

#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_event_path_passes_the_clock_selections_to_the_run() {
    event_path_forwards_clock_in(super::receiver_frames::fixture::PACKAGE);
}

#[trace("TC-1267", "FR-337-AC-15")]
#[test]
fn the_event_path_places_the_clock_unit_in_the_owning_package() {
    event_path_forwards_clock_in(OTHER_LIBRARY);
}

/// The producer's half of a source-package closure check (ADR-043): the
/// checker emits nothing itself and reads what the producer provides.
fn source_provision(
    package: &fsl_package::CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    limits: fsl_package_base::EmitLimits,
) -> Result<Option<fsl_package_base::PackageProvision>, fsl_package::ImportViewRefusal> {
    let cancel = filament_exact::Cancel::new();
    fsl_package::provide_package(package, selections, limits, &cancel).map(Some)
}

/// The intrinsic model-steps clock needs no caller clock selection.
/// Empty model states refuse before instancing and produce no proof.
#[trace("FR-125-AC-13")]
#[test]
fn a_model_closure_without_initial_states_refuses_before_instances() {
    use crate::ClosureCertificate;
    use fsl_replay_certificate_check::certificate::closure::{check_closure, CertificateRequest, ClosureRefusal};
    use fsl_replay_certificate_check::certificate::subject::{
        CheckedSubject, SubjectBinding, SubjectPackage, SubjectRunLimits,
    };
    use fsl_replay_base::model_check::item::CheckItem;

    let (text, packages) = unit_and_packages(OPERATIONS);
    let header = "profile v = \"filament.value.complete/v1\";\n";
    assert!(text.contains(header));
    let text = text.replacen(header, &format!("{header}{}", Unit::Safety.profile()), 1);
    let text = format!("{text}{}", Unit::Safety.clauses());
    let unit = fsl_replay_spine::spine::compose(
        fsl_foundation::SourceIdentity::new("test", "empty-model-closure"),
        "empty-model-closure.native",
        text.as_bytes(),
        &packages,
        &DependencyInput::default(),
        SpineLimits::default(),
    )
    .expect("the genuine model clause checks with its intrinsic clock");
    let package = unit.package.as_ref();
    let [node] = package.checked().temporal_clauses() else {
        panic!("one model clause");
    };
    let snapshots = BTreeMap::new();
    let simulation = reemit_subject(package, &packages, &snapshots).simulation;
    let claim = fsl_replay_base::model_check::identity::node_occurrence(node);
    let package_provision = source_provision(package, &[], simulation.emit);
    let request = CertificateRequest {
        subject: CheckedSubject {
            reference_budget: None,
            package: SubjectPackage::Source {
                package,
                read: None,
            },
            binding: SubjectBinding {
                packages: simulation.packages,
                snapshots: simulation.snapshots,
                initial: simulation.initial,
                universes: vec![fsl_eval::simulation::model::PopulationUniverse {
                    population: filament_checked::key::DeclarationKey {
                        package: fixture::PACKAGE.to_owned(),
                        node: fixture::id("counters"),
                    },
                    keys: vec!["c1".to_owned()],
                }],
            },
            limits: SubjectRunLimits {
                normalization: simulation.normalization,
                observation: simulation.observation,
                expansion: simulation.expansion,
                meter: simulation.meter,
                emit: simulation.emit,
            },
            proof_bounds: Vec::new(),
        },
        package_provision,
        temporal_clock_selections: &[],
        item: CheckItem::Clause { claim: &claim },
        smt_encoding: fsl_eval::smt::SmtEncodingLimits::default(),
    };
    assert!(request.subject.binding.initial.is_empty());
    let checked = check_closure(
        &request,
        &ClosureCertificate { states: Vec::new() },
        &crate::ModelCheckLimits::default(),
        &filament_exact::Cancel::new(),
    );
    assert!(
        matches!(checked, Err(ClosureRefusal::NoInitialState)),
        "a valid model closure with no initial states refuses exactly: {checked:?}"
    );
}

/// QSL-1662, the certificate closure path (`check_closure`, `closure.rs`): the
/// clause identity of a model clause beside a trace aggregate is looked up in
/// the emission made under the request's selections. Valid selections and an
/// omitted unrelated clock reach the empty subject; an invalid selection
/// refuses the package.
fn closure_path_reemits_in(library: &str) {
    use crate::ClosureCertificate;
    use fsl_replay_certificate_check::certificate::closure::{check_closure, CertificateRequest, ClosureRefusal};
    use fsl_replay_certificate_check::certificate::subject::{
        CheckedSubject, SubjectBinding, SubjectPackage, SubjectRunLimits,
    };
    use fsl_replay_base::model_check::identity::ClauseRootRefusal;
    use fsl_replay_base::model_check::item::{CheckItem, ItemRefusal};

    let MixedUnitClock {
        checked,
        packages,
        selections,
        ..
    } = mixed_unit_clock_with_declarations(
        library,
        true,
        "profile m = \"filament.temporal.infinite-trace/v1\";\n",
        "temporal Model using m over (c: Counters::Counter) clock \"model-steps\" \
         on origin { always holds(c.value >= 0) }\n",
    );
    let package = checked.package();
    let node = package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "Model")
        .expect("the model clause accompanies the trace aggregate");
    let snapshots = std::collections::BTreeMap::new();
    let mut simulation = reemit_subject(package, &packages, &snapshots).simulation;
    simulation.universes = vec![fsl_eval::simulation::model::PopulationUniverse {
        population: filament_checked::key::DeclarationKey {
            package: super::receiver_frames::fixture::PACKAGE.to_owned(),
            node: super::receiver_frames::fixture::id("counters"),
        },
        keys: Vec::new(),
    }];
    let claim = fsl_replay_base::model_check::identity::node_occurrence(node);
    let request = |selections| CertificateRequest {
        subject: CheckedSubject {
            package: SubjectPackage::Source {
                package,
                read: None,
            },
            binding: SubjectBinding {
                packages: simulation.packages,
                snapshots: simulation.snapshots,
                initial: simulation.initial.clone(),
                universes: simulation.universes.clone(),
            },
            limits: SubjectRunLimits {
                normalization: simulation.normalization,
                observation: simulation.observation,
                expansion: simulation.expansion,
                meter: simulation.meter,
                emit: simulation.emit,
            },
            proof_bounds: Vec::new(),
            reference_budget: simulation
                .input
                .reference_budget()
                .map(|(budget, identity)| (std::sync::Arc::clone(budget), identity)),
        },
        package_provision: source_provision(package, selections, simulation.emit),
        temporal_clock_selections: selections,
        item: CheckItem::Clause { claim: &claim },
        smt_encoding: fsl_eval::smt::SmtEncodingLimits::default(),
    };
    let certificate = ClosureCertificate { states: Vec::new() };
    let limits = crate::ModelCheckLimits::default();
    let cancel = filament_exact::Cancel::new();
    let with = check_closure(&request(&selections), &certificate, &limits, &cancel);
    assert!(
        matches!(&with, Err(ClosureRefusal::NoInitialState)),
        "the selections resolve before the empty subject is refused: {with:?}"
    );
    let without = check_closure(&request(&[]), &certificate, &limits, &cancel);
    assert!(
        matches!(&without, Err(ClosureRefusal::NoInitialState)),
        "an unrelated missing clock preserves the model identity: {without:?}"
    );
    let mut invalid = selections.clone();
    invalid[0].clock = fsl_package::ClockConfiguration::TimestampedEvent {
        timestamp_unit: super::receiver_frames::fixture::id("unit/s").into(),
    };
    let refused = check_closure(&request(&invalid), &certificate, &limits, &cancel);
    let Err(ClosureRefusal::Item(ItemRefusal::ClauseRoot(ClauseRootRefusal::Package(message)))) =
        refused
    else {
        panic!("a different duration unit reaches the emission and refuses it: {refused:?}");
    };
    assert!(
        message.ends_with("has an invalid timestamp_unit"),
        "{message}"
    );
}

#[trace("TC-1267", "FR-337-AC-15", "FR-125-AC-13", "FR-621-AC-31")]
#[test]
fn the_closure_path_passes_the_clock_selections_to_the_reemit() {
    closure_path_reemits_in(super::receiver_frames::fixture::PACKAGE);
}

/// QSL-1662: the same path with the unit compiled in a library other than the
/// model package that owns the time units. The owning package itself is
/// asserted by the identity-path test (FSpec FR-370-AC-20).
#[trace("TC-1267", "FR-337-AC-15", "FR-125-AC-13", "FR-621-AC-31")]
#[test]
fn the_closure_path_places_the_clock_unit_in_the_owning_package() {
    closure_path_reemits_in(OTHER_LIBRARY);
}

/// The library a unit is compiled as when it is not the model package.
const OTHER_LIBRARY: &str = "acme/orders";

/// QSL-1662, FSpec FR-370-AC-20, the identity path: a `duration` window
/// `past[0 M::s, 300000 M::ms]` under a clock in `M::ms`, in a library other
/// than the model package that owns the time units, re-emits with both bounds
/// typed by the model's own `ms` node and reads back.
#[trace("TC-1267", "FSpec-FR-370-AC-20")]
#[test]
fn the_identity_path_places_the_clock_unit_in_its_owning_package() {
    use fsl_replay_base::model_check::identity::ClauseIdentity;

    let MixedUnitClock {
        checked,
        packages,
        selections,
        millisecond,
    } = mixed_unit_clock_in(OTHER_LIBRARY, true);
    let package = checked.package();
    let [node] = package.checked().temporal_clauses() else {
        panic!("one clause");
    };
    let identity = ClauseIdentity::resolve(
        package,
        &packages,
        node.clause(),
        &selections,
        &filament_exact::Cancel::new(),
        fsl_package_base::EmitLimits::fixture(),
    )
    .unwrap_or_else(|refusal| panic!("the re-emit resolves the clause: {refusal}"));
    assert!(identity.over().is_some(), "the clause ranges over `e`");
    let emitted = emit_original(package, &selections)
        .unwrap_or_else(|refusal| panic!("the package emits: {refusal}"));
    let wire: serde_json::Value =
        serde_json::from_slice(emitted.package().bytes()).expect("the package is JSON");
    let owners = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("nodes")
        .iter()
        .filter(|node| node["body"]["operation"]["identity"] == "filament.op.temporal.aggregate")
        .flat_map(|node| node["body"]["arguments"][0]["members"].as_array().cloned())
        .flatten()
        .filter(|member| member["name"] == "lower" || member["name"] == "upper")
        .map(|member| {
            (
                member["value"]["type"]["package"]
                    .as_str()
                    .map(str::to_owned),
                member["value"]["type"]["path"][2]
                    .as_str()
                    .map(str::to_owned),
            )
        })
        .collect::<Vec<_>>();
    let model = Some(super::receiver_frames::fixture::PACKAGE.to_owned());
    let unit = Some(millisecond);
    assert_eq!(owners, [(model.clone(), unit.clone()), (model, unit)]);
}
