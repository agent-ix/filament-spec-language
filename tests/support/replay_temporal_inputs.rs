// SPDX-License-Identifier: AGPL-3.0-or-later
// The Clause temporal tests use the full authored fixture set.

include!("replay_temporal_requests.rs");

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
/// A unit holds one temporal profile, so the bounded and the infinite-trace
/// clauses of the spec's `Counter` unit are two units.
#[derive(Clone, Copy)]
pub(crate) enum Unit {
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
    pub(crate) fn profile(self) -> &'static str {
        match self {
            Self::Bounded | Self::RenamedTwin => BOUNDED_PROFILE,
            Self::Infinite | Self::Safety | Self::Descent | Self::RefusingInfinite => {
                INFINITE_PROFILE
            }
            Self::Undefined => crate::temporal_fixture::UNDEFINED_PROFILE,
            Self::AggregateModel
            | Self::Guarded
            | Self::GuardUndefined
            | Self::DescentBounded
            | Self::Refusing
            | Self::InUnitRefused => {
                "profile t = \"filament.temporal.event-position.false-extension/v1\";\n"
            }
            Self::Timestamped => TIMESTAMPED_PROFILE,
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

    pub(crate) fn clauses(self) -> &'static str {
        match self {
            Self::Bounded => BOUNDED_CLAUSES,
            Self::RenamedTwin => {
                "temporal Bounded using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value = 2) }\n\
                 temporal Twin2 using t over (c: Counters::Counter) clock \"model-steps\" \
                 on origin { eventually[0,1] holds(c.value = 2) }\n"
            }
            Self::Infinite => INFINITE_CLAUSES,
            Self::Undefined => crate::temporal_fixture::UNDEFINED_CLAUSE,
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
            Self::Timestamped => TIMESTAMPED_CLAUSES,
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
        }
    }
}

pub(crate) fn request(
    unit: Unit,
    selection: impl FnOnce(&[DocumentRef]) -> ClauseRunSelection,
    values: &[i64],
) -> ClauseRunRequest {
    crate::temporal_fixture::request_from_source(
        unit.profile(),
        unit.clauses(),
        matches!(unit, Unit::DifferentialEvent | Unit::DifferentialWindow),
        selection,
        values,
    )
}
