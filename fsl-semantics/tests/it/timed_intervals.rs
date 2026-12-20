// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-234 (TC-689): the `TemporalTrace` family's check of a clause under the
//! timed profile `filament.temporal.timed/v1`, over TC-458's `ConfigVersion`
//! fixture package (`crate::model_operations`) with the unit's own `Time`
//! dimension and `ms` and `s` units.
//!
//! No `time` member reaches S3 (FR-230's facet gate), so the model `Config`
//! is made timed by supplying its checked time source, `dense` in `ms`, as
//! [`PackageDeclarations::time_sources`]. The family check does not type
//! `holds` conditions (the package check does, FR-337), so atoms are text.

use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::TemporalProfile;
use filament_checked::model::temporal::TimeSourceKind;
use filament_checked::model::temporal::TimedPropertyForm;
use filament_exact::{Integer, Rational};
use filament_semantic_value::bound::{InvalidTimedInterval, TimedInterval};
use filament_semantic_value::checking::CheckMode;
use fsl_foundation::diagnostic::{Code, StageFailure};
use fsl_foundation::Span;
use fsl_semantics::check::{
    check_clauses, claim_requirements, interval_key, model_time_binding, timed_interval_key,
    CheckCause, ClauseCheck, ModelTimeSource, PackageDeclarations, SemanticCheckRefusal,
    TemporalCause, TemporalTraceFamily, TimeUnitCause,
};
use fsl_semantics::family::{FamilyContract, UnsupportedItem};
use ix_trace_rs::trace;
use serde_json::json;

use crate::model_operations::{
    admit_and_assemble_with_profiles, attempt_update_modifies_version_number,
    config_unit_with_profiles, config_version_document, PACKAGE_IDENTITY,
};

/// A structural node key for a fixture, distinct per `tag`.
fn fixture_key(tag: u8) -> filament_exact::NodeKey {
    crate::kernel::node_key(
        "fixture",
        vec![filament_exact::PathSegment::Text(format!("node{tag}"))],
        0,
    )
    .expect("a valid fixture key")
}

const TIMED: &str = "filament.temporal.timed/v1";
const OVER: &str = "Config::ConfigVersion";
const UNITS: &str = "dimension Time;\n\
     dimension Length;\n\
     unit s : Time = rational(1, 1);\n\
     unit ms : Time = rational(1, 1000) * s;\n\
     unit m : Length = rational(1, 1);\n";

type Outcome = Result<ClauseCheck, StageFailure<SemanticCheckRefusal>>;

fn document() -> Vec<u8> {
    config_version_document(
        attempt_update_modifies_version_number(),
        Vec::new(),
        Vec::new(),
        json!([]),
    )
}

/// The checked time source that makes `Config` a timed model.
fn dense_ms() -> ModelTimeSource {
    ModelTimeSource {
        model: "Config".to_owned(),
        span: fsl_foundation::Span { start: 0, end: 1 },
        declared_in: None,
        // The model node of `Config`'s state object, which names the timed
        // model's package.
        model_node: fsl_semantics::model::key::object_type_node_key(
            &filament_checked::key::DeclarationKey {
                package: PACKAGE_IDENTITY.to_owned(),
                node: format!("ix://{PACKAGE_IDENTITY}/ConfigVersion"),
            },
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("a model node key"),
        tick_operation_key: None,
        tick_operation_span: None,
        tick_operation_anchor: None,
        source: TimeSourceKind::Dense,
        unit: "ms".to_owned(),
        unit_node: fixture_key(0),
        time_dimension: fixture_key(0),
        nominal_nodes: Vec::new(),
    }
}

/// A unit under the timed profile with `units` declared and one clause `C`
/// over `c: over` with the clock role `clock` and `body`, `Config` timed by
/// `sources`: the unit text, the assembled package and the checked clause.
fn check_with(
    units: &str,
    over: &str,
    clock: &str,
    body: &str,
    sources: Vec<ModelTimeSource>,
) -> (String, PackageDeclarations, Outcome) {
    let profiles = format!("profile t = \"{TIMED}\";\n");
    let declarations = format!(
        "{units}temporal C using t over (c: {over}) clock \"{clock}\" on origin {{ {body} }}"
    );
    let mut package = admit_and_assemble_with_profiles(&document(), &profiles, &declarations)
        .unwrap_or_else(|refusal| panic!("{body}: the unit assembles: {refusal:?}"));
    package.time_sources = sources;
    let (text, _) = config_unit_with_profiles(&document(), &profiles, &declarations);
    let mut checked = check_clauses(&package);
    let Some(outcome) = checked.pop() else {
        panic!("{body}: one clause");
    };
    assert!(checked.is_empty(), "{body}: one clause");
    (text, package, outcome)
}

fn checked(body: &str) -> (String, ClauseCheck) {
    match check_with(UNITS, OVER, "model-time", body, vec![dense_ms()]) {
        (text, _, Ok(clause)) => (text, clause),
        (_, _, Err(failure)) => panic!("{body}: the clause checks, not {failure:?}"),
    }
}

fn cause_of(outcome: Outcome) -> TemporalCause {
    match outcome {
        Err(StageFailure::Refused(refusal)) => match *refusal.cause {
            CheckCause::Temporal(cause) => cause.into_inner(),
            other => panic!("a temporal refusal, not {other:?}"),
        },
        other => panic!("a temporal refusal, not {other:?}"),
    }
}

fn refused(body: &str) -> (String, TemporalCause) {
    let (text, _, outcome) = check_with(UNITS, OVER, "model-time", body, vec![dense_ms()]);
    (text, cause_of(outcome))
}

/// The span of the first occurrence of `needle` in `text`.
fn first(text: &str, needle: &str) -> Span {
    let start = text.find(needle).expect("the needle is in the unit");
    Span {
        start,
        end: start + needle.len(),
    }
}

fn ratio(numerator: u64, denominator: u64) -> Rational {
    crate::kernel::rational(Integer::from(numerator), Integer::from(denominator)).expect("nonzero")
}

fn whole(value: u64) -> Rational {
    ratio(value, 1)
}

/// Check one named model clause through the real S2 declarations and S3 family.
fn model_clause(
    document: &[u8],
    profiles: &str,
    body: &str,
    sources: Vec<ModelTimeSource>,
) -> (String, Outcome) {
    let mut package = admit_and_assemble_with_profiles(document, profiles, body)
        .expect("the model clock fixture assembles");
    package.time_sources = sources;
    let (text, _) = config_unit_with_profiles(document, profiles, body);
    let mut clauses = check_clauses(&package);
    let clause = clauses.pop().expect("one temporal clause");
    assert!(clauses.is_empty());
    (text, clause)
}

/// ADR-026's actual Call model, selected under the Rpc model alias.
fn rpc_time(source: TimeSourceKind) -> ModelTimeSource {
    ModelTimeSource {
        model: "Rpc".to_owned(),
        model_node: fsl_semantics::model::key::object_type_node_key(
            &filament_checked::key::DeclarationKey {
                package: PACKAGE_IDENTITY.to_owned(),
                node: crate::timed_model::call("")
                    .trim_end_matches('/')
                    .to_owned(),
            },
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("the Call model node"),
        source,
        ..dense_ms()
    }
}

/// FR-233-AC-1: actual Rpc clauses default to model time under the timed
/// profile, while NoLateReply and the untimed Counter count model steps.
#[trace("TC-688", "FR-233-AC-1")]
#[test]
fn model_clock_defaults_equal_explicit_bindings_and_refuse_untimed_time() {
    let rpc_document = crate::timed_model::rpc_document(&["x"]);
    let profiles = format!(
        "profile t = \"{TIMED}\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         model Rpc = \"{PACKAGE_IDENTITY}\";\n"
    );
    let settles = |clock: &str| {
        let (_, result) = model_clause(
            &rpc_document,
            &profiles,
            &format!(
                "{UNITS}temporal Settles using t over (c: Rpc::Call) {clock}on origin {{ \
                always (holds(c.waiting) implies eventually[0 ms, 3 ms] holds(not c.waiting)) }}"
            ),
            vec![rpc_time(TimeSourceKind::Dense)],
        );
        result.expect("Rpc Settles checks under model time")
    };
    let defaulted = settles("");
    let explicit = settles("clock \"model-time\" ");
    let binding = model_time_binding("Rpc".to_owned(), TimeSourceKind::Dense, "ms".to_owned());
    assert_eq!(defaulted.0.clock(), "model-time");
    assert_eq!(defaulted.1.time_binding(), Some(&binding));
    assert_eq!(defaulted.1.time_binding(), explicit.1.time_binding());
    assert_eq!(defaulted.0.clock_binding(), explicit.0.clock_binding());
    let (_, no_late_reply) = model_clause(
        &rpc_document,
        &profiles,
        &format!(
            "{UNITS}temporal NoLateReply using inf over (c: Rpc::Call) \
            clock \"model-steps\" on origin {{ always holds(not c.late) }}"
        ),
        vec![rpc_time(TimeSourceKind::Dense)],
    );
    let no_late_reply = no_late_reply.expect("NoLateReply checks under model steps");
    assert_eq!(no_late_reply.0.clock(), "model-steps");
    assert_eq!(no_late_reply.1.time_binding(), None);

    let counter_profiles = format!(
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile t = \"{TIMED}\";\n\
         model Counter = \"{PACKAGE_IDENTITY}\";\n"
    );
    let counter = |profile: &str, clock: &str| {
        model_clause(
            &document(),
            &counter_profiles,
            &format!(
                "temporal Counts using {profile} over (c: Counter::ConfigVersion) {clock}\
                on origin {{ always holds(c.versionNumber >= 0) }}"
            ),
            Vec::new(),
        )
    };
    let (_, defaulted) = counter("inf", "");
    let defaulted = defaulted.expect("the untimed Counter defaults to model steps");
    assert_eq!(defaulted.0.clock(), "model-steps");
    assert_eq!(defaulted.1.time_binding(), None);
    let (_, explicit) = counter("inf", "clock \"model-steps\" ");
    assert_eq!(
        defaulted.0.clock_binding(),
        explicit
            .expect("explicit Counter steps check")
            .0
            .clock_binding()
    );
    let (text, refusal) = counter("t", "clock \"model-time\" ");
    let cause = cause_of(refusal);
    assert!(
        matches!(&cause, TemporalCause::ModelTimeOnUntimedModel { model, span }
        if model == "Counter" && *span == first(&text, "\"model-time\""))
    );
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::InvalidTimedModel, "model-time-on-untimed-model")
    );
}

/// FR-233-AC-3: actual binding keys distinguish dense from tick and tick
/// periods; public interval keys distinguish equal numeric step/time bounds.
#[trace("TC-688", "FR-233-AC-3")]
#[test]
fn model_time_source_and_period_change_binding_keys_and_time_differs_from_steps() {
    let document = crate::timed_model::rpc_document(&["x"]);
    let profiles = format!(
        "profile t = \"{TIMED}\";\n\
         profile ev = \"filament.temporal.event-position.false-extension/v1\";\n\
         model Rpc = \"{PACKAGE_IDENTITY}\";\n"
    );
    let clause = |source, profile: &str, clock: &str, interval: &str| {
        model_clause(
            &document,
            &profiles,
            &format!(
                "{UNITS}temporal Settles using {profile} over (c: Rpc::Call) \
                clock \"{clock}\" on origin {{ eventually{interval} holds(not c.waiting) }}"
            ),
            vec![rpc_time(source)],
        )
        .1
        .expect("the Rpc interval checks")
    };
    let dense = clause(TimeSourceKind::Dense, "t", "model-time", "[0 ms, 3 ms]");
    let tick = |period| TimeSourceKind::Tick {
        operation: "send".to_owned(),
        period: whole(period),
    };
    let tick_one = clause(tick(1), "t", "model-time", "[0 ms, 3 ms]");
    let tick_two = clause(tick(2), "t", "model-time", "[0 ms, 3 ms]");
    let expected = |source| model_time_binding("Rpc".to_owned(), source, "ms".to_owned());
    assert_eq!(dense.0.profile(), TemporalProfile::Timed);
    assert_eq!(tick_one.0.profile(), dense.0.profile());
    assert_eq!(tick_two.0.profile(), dense.0.profile());
    assert_eq!(
        dense.1.time_binding(),
        Some(&expected(TimeSourceKind::Dense))
    );
    assert_eq!(tick_one.1.time_binding(), Some(&expected(tick(1))));
    assert_eq!(tick_two.1.time_binding(), Some(&expected(tick(2))));
    assert_ne!(dense.1.time_binding(), tick_one.1.time_binding());
    assert_ne!(tick_one.1.time_binding(), tick_two.1.time_binding());
    let steps = clause(TimeSourceKind::Dense, "ev", "model-steps", "[0,3]");
    let step_node = steps.1.operators()[0].node;
    let time_node = dense.1.operators()[0].node;
    assert_eq!(
        timed_interval_key(
            &steps.0,
            &steps.1,
            step_node,
            &crate::kernel::bounds(),
            &crate::kernel::storage()
        )
        .expect("the key renders"),
        None
    );
    assert_eq!(interval_key(&dense.0, &dense.1, time_node), None);
    let step_key = interval_key(&steps.0, &steps.1, step_node).expect("a typed step interval key");
    let time_key = timed_interval_key(
        &dense.0,
        &dense.1,
        time_node,
        &crate::kernel::bounds(),
        &crate::kernel::storage(),
    )
    .expect("the key renders")
    .expect("a typed timed interval key");
    assert_eq!((step_key.lower(), step_key.upper()), (0, 3));
    assert_eq!(
        (time_key.interval().lower(), time_key.interval().upper()),
        (&whole(0), Some(&whole(3)))
    );
    assert_ne!(
        (step_key.profile(), step_key.clock_binding()),
        (time_key.profile(), time_key.clock_binding())
    );
}

/// The timed interval of the clause's only interval operator.
fn only_interval(clause: &ClauseCheck) -> &TimedInterval {
    let timed: Vec<&TimedInterval> = clause
        .1
        .operators()
        .iter()
        .filter_map(|operator| match &operator.interval {
            Some(CheckedInterval::Timed(interval)) => Some(interval),
            _ => None,
        })
        .collect();
    let [interval] = timed.as_slice() else {
        panic!("one timed interval: {timed:?}");
    };
    interval
}

/// "Forms", over the timed `Config` model: `Settles` is timed safety,
/// `always holds(I)` a timed invariant and an `on origin` interval-only
/// formula a bounded window whose horizon is the sum of its upper bounds.
/// `always eventually[0 ms, 5 ms] holds(P)` is in ADR-014 A-4's safety
/// fragment as ADR-018 IV-4 states it: `TimedSafety`. An unbounded
/// `eventually` is outside the fragment: `TimedLiveness`.
#[trace("TC-689")]
#[test]
fn timed_clauses_classify_in_fr234_order() {
    for (body, form) in [
        (
            "always (holds(c.healthy) implies eventually[0 ms, 3 ms] holds(not c.healthy))",
            TimedPropertyForm::TimedSafety,
        ),
        (
            "always holds(not c.healthy)",
            TimedPropertyForm::TimedInvariant,
        ),
        (
            "eventually[0 ms, 3 ms] holds(c.versionNumber = 2)",
            TimedPropertyForm::BoundedWindow { horizon: whole(3) },
        ),
        (
            "always[0 ms, 1 ms] eventually(1 ms, 3 ms] holds(c.healthy)",
            TimedPropertyForm::BoundedWindow { horizon: whole(4) },
        ),
        (
            "always eventually[0 ms, 5 ms] holds(c.versionNumber = 0)",
            TimedPropertyForm::TimedSafety,
        ),
        (
            "always eventually holds(c.versionNumber = 0)",
            TimedPropertyForm::TimedLiveness,
        ),
        (
            "eventually always[0 ms, 5 ms] holds(c.healthy)",
            TimedPropertyForm::TimedLiveness,
        ),
        // A formula with no temporal operator: vacuously interval-only.
        (
            "holds(c.healthy)",
            TimedPropertyForm::BoundedWindow { horizon: whole(0) },
        ),
    ] {
        let (_, clause) = checked(body);
        assert_eq!(clause.0.profile(), TemporalProfile::Timed, "{body}");
        assert_eq!(clause.0.timed_form(), Some(&form), "{body}");
        assert_eq!(clause.0.property_form(), None, "{body}");
        assert_eq!(clause.0.horizon(), None, "{body}");
        assert_eq!(
            clause.1.time_binding(),
            Some(&model_time_binding(
                "Config".to_owned(),
                TimeSourceKind::Dense,
                "ms".to_owned(),
            )),
            "{body}"
        );
        assert_eq!(clause.1.unsupported_punctual(), None, "{body}");
    }
}

/// FR-234-AC-2: `[0 ms, 3 ms)` and `(1 ms, 3 ms]` check with their ends'
/// openness recorded and FR-255 keys unequal to `[0 ms, 3 ms]`'s;
/// `(2 ms, 2 ms]` and `[3 ms, 2 ms]` refuse
/// `invalid_timed_model`/`invalid-interval` at the interval's span. A bound
/// in `s` converts exactly to the binding's `ms` (FR-233 "Intervals").
#[trace("TC-689", "FR-234-AC-2")]
#[test]
fn timed_intervals_keep_their_openness_and_refuse_empty_or_inverted_bounds() {
    let key = |body: &str| {
        let (_, clause) = checked(body);
        let operator = clause.1.operators()[0].node;
        assert_eq!(interval_key(&clause.0, &clause.1, operator), None, "{body}");
        let key = timed_interval_key(
            &clause.0,
            &clause.1,
            operator,
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("the key renders")
        .expect("a timed interval key");
        (clause, key)
    };
    let (closed, closed_key) = key("eventually[0 ms, 3 ms] holds(c.healthy)");
    let closed = only_interval(&closed);
    let (right_open, right_open_key) = key("eventually[0 ms, 3 ms) holds(c.healthy)");
    let right_open = only_interval(&right_open);
    let (left_open, left_open_key) = key("eventually(1 ms, 3 ms] holds(c.healthy)");
    let left_open = only_interval(&left_open);
    assert_eq!((closed.lower_closed(), closed.upper_closed()), (true, true));
    assert_eq!(
        (right_open.lower_closed(), right_open.upper_closed()),
        (true, false)
    );
    assert_eq!(
        (left_open.lower_closed(), left_open.upper_closed()),
        (false, true)
    );
    assert_eq!(
        (left_open.lower(), left_open.upper()),
        (&whole(1), Some(&whole(3)))
    );
    assert_ne!(right_open_key, closed_key);
    assert_ne!(left_open_key, closed_key);
    let (seconds, seconds_key) = key("eventually[0 s, decimal(3, 3) s] holds(c.healthy)");
    let seconds = only_interval(&seconds);
    assert_eq!(seconds, closed);
    assert_eq!(seconds_key, closed_key);
    let (_, half) = checked("eventually[0 ms, rational(1, 2) ms] holds(c.healthy)");
    assert_eq!(only_interval(&half).upper(), Some(&ratio(1, 2)));

    for (body, interval, reason) in [
        (
            "eventually(2 ms, 2 ms] holds(c.healthy)",
            "(2 ms, 2 ms]",
            InvalidTimedInterval::EmptyOpenEnd,
        ),
        (
            "eventually[3 ms, 2 ms] holds(c.healthy)",
            "[3 ms, 2 ms]",
            InvalidTimedInterval::Inverted,
        ),
    ] {
        let (text, cause) = refused(body);
        assert!(
            matches!(&cause, TemporalCause::InvalidTimedInterval { reason: found, span }
            if *found == reason && *span == first(&text, interval)),
            "{body}"
        );
        assert_eq!(cause.code(), Code::InvalidTimedModel);
        assert_eq!(cause.tag(), "invalid-interval");
    }
    let (text, cause) = refused("eventually[1 s, 2 ms] holds(c.healthy)");
    assert!(matches!(&cause, TemporalCause::InvalidTimedInterval {
        reason: InvalidTimedInterval::Inverted, span }
        if *span == first(&text, "[1 s, 2 ms]")));
}

/// FR-234-AC-3: the punctual `always (holds(p) implies eventually[2 ms,
/// 2 ms] holds(q))` over the timed subject is disposed `Unsupported`,
/// `PunctualInterval`, naming the interval, in its requirement record; the
/// bounded `eventually[2 ms, 2 ms] holds(q)` on origin is admitted as
/// `BoundedWindow{horizon: 2}` with no disposition.
#[trace("TC-689", "FR-234-AC-3")]
#[test]
fn a_punctual_interval_is_unsupported_outside_a_bounded_window() {
    let (text, unbounded) =
        checked("always (holds(c.healthy) implies eventually[2 ms, 2 ms] holds(not c.healthy))");
    let span = first(&text, "[2 ms, 2 ms]");
    assert!(only_interval(&unbounded).is_punctual());
    assert_eq!(unbounded.1.unsupported_punctual(), Some(span));
    let [claim] = TemporalTraceFamily::requirements(&unbounded)
        .try_into()
        .expect("one claim");
    let requirements = claim_requirements(
        &claim,
        unbounded.1.unsupported_punctual(),
        fixture_key(1),
        &[fixture_key(2)],
        &[filament_semantic_value::bound::DomainKey::Population {
            member_type: fixture_key(3),
            ordinal: 0,
        }],
        &[],
    )
    .expect("the record is keyed");
    assert_eq!(
        requirements.unsupported(),
        Some(&UnsupportedItem::PunctualInterval { span })
    );

    let (_, bounded) = checked("eventually[2 ms, 2 ms] holds(not c.healthy)");
    assert_eq!(
        bounded.0.timed_form(),
        Some(&TimedPropertyForm::BoundedWindow { horizon: whole(2) })
    );
    assert!(only_interval(&bounded).is_punctual());
    assert_eq!(bounded.1.unsupported_punctual(), None);
}

/// FR-233 as the requirement reads it: `model-time` over a model with no time source
/// refuses `invalid_timed_model`/`model-time-on-untimed-model` at the clock
/// clause naming the model; `clock "model-steps"` contradicts the timed
/// profile and refuses `ill_typed`/`type-mismatch` at the clock string
/// (FR-233-AC-5); `model-time` over a record trace subject refuses
/// `invalid_timed_model`/`model-time-on-trace-subject` at the clock (FR-642).
#[trace("TC-689")]
#[trace("TC-2389", "FR-233-AC-5")]
#[trace("TC-1664", "FR-642-AC-1")]
#[test]
fn the_timed_profile_needs_a_model_time_binding_over_a_timed_model() {
    let body = "eventually[0 ms, 3 ms] holds(c.healthy)";
    let (text, _, outcome) = check_with(UNITS, OVER, "model-time", body, Vec::new());
    let cause = cause_of(outcome);
    assert!(
        matches!(&cause, TemporalCause::ModelTimeOnUntimedModel { model, span }
        if model == "Config" && *span == first(&text, "\"model-time\""))
    );
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::InvalidTimedModel, "model-time-on-untimed-model")
    );

    let (text, _, outcome) = check_with(UNITS, OVER, "model-steps", body, vec![dense_ms()]);
    let cause = cause_of(outcome);
    assert!(
        matches!(&cause, TemporalCause::TimedProfileModelSteps { span }
        if *span == first(&text, "\"model-steps\""))
    );
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::IllTyped, "type-mismatch")
    );

    let units = format!("{UNITS}record Loose {{ n: Integer; }}\n");
    let (text, _, outcome) = check_with(&units, "Loose", "model-time", body, vec![dense_ms()]);
    // FR-642 "Checking": a record trace subject has no model time source.
    let cause = cause_of(outcome);
    assert!(
        matches!(&cause, TemporalCause::ModelTimeOnTraceSubject { span }
        if *span == first(&text, "\"model-time\""))
    );
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::InvalidTimedModel, "model-time-on-trace-subject")
    );
    // FR-610 "Model binding names": `model-steps` binds no trace subject.
    let (text, _, outcome) = check_with(&units, "Loose", "model-steps", body, vec![dense_ms()]);
    let cause = cause_of(outcome);
    assert!(matches!(&cause, TemporalCause::ClockRoleSpellsTick {
        role, profile: TemporalProfile::Timed, span }
        if role == "model-steps" && *span == first(&text, "\"model-steps\"")));
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::IllTyped, "type-mismatch")
    );
}

/// FR-610 "Unit-spelled role" (TC-1541): under the timed profile too, a
/// trace subject's clock role that spells a time unit refuses
/// `ill_typed`/`type-mismatch` at the clock string, whatever `timed` unit
/// the role is configured with; the same configuration under a free-text
/// role binds.
#[test]
#[trace("TC-1541", "FR-610-AC-2")]
fn a_unit_spelled_role_over_a_trace_subject_refuses_under_the_timed_profile() {
    let units = format!("{UNITS}record Loose {{ n: Integer; }}\n");
    let body = "eventually[0 ms, 3 ms] holds(c.n = 1)";
    let timed_role = |clock: &str| {
        let (text, package, _) = check_with(&units, "Loose", clock, body, Vec::new());
        let clocks = std::collections::BTreeMap::from([(
            clock.to_owned(),
            filament_contract_model::ClockConfiguration::Timed { unit: "s".into() },
        )]);
        let mut checked = check_clauses(&package.with_clock_configurations(&clocks));
        let outcome = checked.pop().expect("one clause");
        (text, outcome)
    };
    let (text, outcome) = timed_role("ms");
    let cause = cause_of(outcome);
    assert!(matches!(&cause, TemporalCause::ClockRoleSpellsTick {
        role, profile: TemporalProfile::Timed, span }
        if role == "ms" && *span == first(&text, "\"ms\"")));
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::IllTyped, "type-mismatch")
    );
    let (_, outcome) = timed_role("plant");
    assert!(
        outcome.is_ok(),
        "a free-text role binds its timed unit: {outcome:?}"
    );
}

/// FR-233 "Intervals" through FR-230's time units: a step interval has
/// bounds with no unit (`ill_typed`/`type-mismatch`), `[a, *]` included
/// (FR-943), and a bound whose unit is unknown or of another
/// dimension refuses at the unit. A supplied time source whose unit is no
/// time unit is a broken input, not a refusal: FR-230 checks the unit.
#[trace("TC-689")]
#[test]
fn timed_bounds_are_time_quantities_of_the_unit_graph() {
    let (text, cause) = refused("eventually[0, 3] holds(c.healthy)");
    assert!(matches!(&cause, TemporalCause::UnitlessTimedBound { span }
        if *span == first(&text, "[0, 3]")));
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::IllTyped, "type-mismatch")
    );
    let (text, cause) = refused("eventually[3, *] holds(c.healthy)");
    assert!(matches!(&cause, TemporalCause::UnitlessTimedBound { span }
        if *span == first(&text, "[3, *]")));
    // A zero denominator is a temporal refusal at the bound, and the
    // clause's earliest refusal still wins over it.
    let (text, cause) = refused("eventually[0 ms, rational(1, 0) ms] holds(c.healthy)");
    assert!(matches!(&cause, TemporalCause::ZeroDenominator { span }
        if *span == first(&text, "rational(1, 0)")));
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::UndefinedExpression, "unproved-nonzero")
    );
    let (text, cause) =
        refused("always[3 ms, 2 ms] eventually[0 ms, rational(1, 0) ms] holds(c.healthy)");
    assert!(
        matches!(&cause, TemporalCause::InvalidTimedInterval { span, .. }
            if *span == first(&text, "[3 ms, 2 ms]")),
        "{cause:?}"
    );

    for (body, unit, expected) in [
        (
            "eventually[0 ms, 3 hour] holds(c.healthy)",
            "hour",
            TimeUnitCause::UnknownUnit {
                name: "hour".to_owned(),
            },
        ),
        (
            "eventually[0 ms, 3 m] holds(c.healthy)",
            "m]",
            TimeUnitCause::NotTimeDimension {
                name: "m".to_owned(),
            },
        ),
    ] {
        let (text, cause) = refused(body);
        let mut at = first(&text, unit);
        at.end = at.start + unit.trim_end_matches(']').len();
        assert!(
            matches!(&cause, TemporalCause::TimeQuantity { cause: found, span }
            if found.as_ref() == &expected && *span == at),
            "{body}"
        );
    }
    let (_, cause) = refused("eventually[0 ms, 3 hour] holds(c.healthy)");
    assert_eq!(
        (cause.code(), cause.tag()),
        (Code::MissingDeclaration, "missing-name")
    );

    let no_time = "dimension Length;\nunit m : Length = rational(1, 1);\n";
    let (_, _, outcome) = check_with(
        no_time,
        OVER,
        "model-time",
        "eventually[0 m, 3 m] holds(c.healthy)",
        vec![ModelTimeSource {
            unit: "m".to_owned(),
            ..dense_ms()
        }],
    );
    assert!(
        matches!(outcome, Err(StageFailure::Fault(_))),
        "a time source whose unit is not a time unit is a broken input: {outcome:?}"
    );
}

/// A clause that checks under the timed profile emits the FSpec FR-370 timed
/// interval member and reaches the package check.
#[trace("TC-689")]
#[test]
fn a_checked_timed_clause_reaches_package_check() {
    let body = "eventually[0 ms, 3 ms] holds(c.versionNumber = 2)";
    let (_, package, outcome) = check_with(UNITS, OVER, "model-time", body, vec![dense_ms()]);
    assert!(outcome.is_ok(), "{outcome:?}");
    package
        .check(
            CheckMode::Linked,
            filament_semantic_value::checking::CheckingLimits::default(),
            &crate::reward_evaluator::ZeroRewardEvaluator,
        )
        .expect("FR-370 carries the checked timed interval through S4");
}
