// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-420 "Windows on an idle tail": a claim predicate, `when` guard or
//! `elapsed` `A` that reads a clock can start its window at an idle-tail
//! stutter position. The sampler and the record checker end a run by one
//! rule (FSpec FR-410 `idle-tail`): a quiescent run whose window has not
//! started ends `idle-tail` where a clock-reading start can still start it,
//! and `complete` where it never can. A claim predicate that reads a clock
//! of the claim's `over` object checks, is written as a `clock_predicate`
//! (FSpec FR-322) and is sampled (FR-254-AC-11, AC-12, AC-14); the reads
//! with no package form are refused (FR-254-AC-13, AC-15).

use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::ClockId;
use filament_exact::{Cancel, NodeKey, ObjectReference, Rational, ValueType};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    sample_timed_from, PlaceConstraint, PredicateReading, TimedReading, TimedSample, TimedState,
    TimedSystem, WindowStart,
};
use fsl_eval::simulation::{
    replay_timed_record, ChoicePoint, SampleEnd, SampledDisagreement, TimedRecord, TimedReplay,
};
use fsl_package::{AnalysisView, BarePackage, CheckedPackageV2, EmitLimits, V2ReadLimits};
use fsl_replay::statistical::{
    Decision, IdleTailReason, StatisticalOutcome, StatisticalStop, StatisticalUnsupported,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_origin, fixture_storage, prelude::*};
use fsl_semantics::check::SemanticCheckRefusal;
use fsl_semantics::check::{CheckCause, TemporalCause, TimedConstruct};
use ix_trace_rs::trace;

use super::clock_readers::{after_go, settle, verdict};
use super::models::{formula, sampled, PROFILES};
use crate::analyze_cli_support::{analyze, package_selection, request_over, Workspace};
use crate::timed_world::{self, DENSE};

/// The hand model of QSL-3678: `go` takes `phase` 0 to 1 after exactly
/// 1 ms; the clock `x` is never reset, so it equals the model time. Over the
/// sampled run the only stamps are the initial state at 0 ms, the post-state
/// of `go` at 1 ms and the idle tail from 1 ms on.
pub(super) fn body(claims: &str) -> String {
    format!(
        "{DENSE}pre Go using v on M::Call::go {{ self.phase = 0 }}\n\
         post Went using v on M::Call::go {{ self.phase = 1 }}\n\
         delay M::Call::go ~ discrete {{ 1 ms: 1 }};\n\
         workload W on M {{ weight Call::go = 1; }}\n\
         {claims}"
    )
}

pub(super) fn document() -> Vec<u8> {
    timed_world::document(&["x"], &[("go", &["phase"])])
}

/// The FR-254-AC-11 claims over `Wake` (`go` at 1 ms, then an idle tail with
/// `x` = 1 ms and never reset), as (activation, event): each reads a clock in
/// a predicate, so its reading differs between completions.
const AC_11: [(&str, &str); 2] = [
    (
        "on origin",
        "quantile 0.5 of (elapsed from holds(c.x >= 2 ms) until holds(c.phase = 0) \
         within 2 ms) <= 1 ms",
    ),
    (
        "on origin",
        "mean of (fraction holds(c.x >= 2 ms) over [0, 4 ms]) <= 0.25",
    ),
];

/// The FR-254-AC-13 claim over `Wake`: an `on each` claim whose `when` guard
/// reads a clock.
const AC_13: (&str, &str) = (
    "on each (k: M::Call) when (k.x >= 2 ms)",
    "probability >= 0.5 [eventually[0 ms, 1 ms] holds(k.phase = 0)]",
);

/// The FR-254-AC-12 claims over `Wake`: each reads a clock in a predicate and
/// has one reading on every completion.
const AC_12: [(&str, &str); 2] = [
    (
        "on origin",
        "probability >= 0.5 [elapsed from holds(c.x >= 1 ms) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    ),
    (
        "on origin",
        "mean of (fraction holds(c.x >= 2 ms) over [0, 1 ms]) <= 0.25",
    ),
];

/// The claim `form` with the activation `on` and the `over` binder `c`.
fn claim_on(on: &str, form: &str) -> String {
    format!(
        "probabilistic Clk using ev on M over (c: M::Call) under W {on} \
         with alpha 0.1, beta 0.1, indifference 0.005 {{ {form} }}\n"
    )
}

/// [`claim_on`] with no `over` binder.
fn claim_free(form: &str) -> String {
    format!(
        "probabilistic Clk using ev on M under W on origin \
         with alpha 0.1, beta 0.1, indifference 0.005 {{ {form} }}\n"
    )
}

fn is_clock_predicate_refusal(refusal: &SemanticCheckRefusal) -> bool {
    matches!(
        refusal.cause.as_ref(),
        CheckCause::TimedNotChecked {
            construct: TimedConstruct::ClockReadingPredicate,
            ..
        }
    )
}

/// A statistical claim `name` of `form` over `c` under `W` on origin.
fn named(name: &str, form: &str) -> String {
    format!(
        "probabilistic {name} using ev on M over (c: M::Call) under W on origin \
         with alpha 0.1, beta 0.1, indifference 0.005 {{ {form} }}\n"
    )
}

/// `Wake` with the FR-254-AC-11 claims `N0`, `N1` and the AC-12 claims `D0`,
/// `D1`, checked from source.
fn admitted() -> crate::timed_world::World {
    let claims: String = AC_11
        .iter()
        .enumerate()
        .map(|(at, (_, form))| named(&format!("N{at}"), form))
        .chain(
            AC_12
                .iter()
                .enumerate()
                .map(|(at, (_, form))| named(&format!("D{at}"), form)),
        )
        .collect();
    timed_world::world(&document(), PROFILES, &body(&claims))
}

fn checked<'w>(world: &'w crate::timed_world::World, name: &str) -> fsl_replay::ClaimRef<'w> {
    crate::claims::claim_ref(world.package.checker_record(), name)
}

/// FSpec FR-420-AC-20: each claim of FR-254-AC-11, checked from source,
/// reads differently between completions and stops typed at the state just
/// after `go`, never `measured`.
#[trace(
    "TC-709",
    "FR-254-AC-11",
    "FR-254-AC-14",
    "FSpec-TC-374",
    "FSpec-FR-420-AC-20"
)]
#[test]
fn a_source_clock_claim_that_differs_between_completions_stops_typed() {
    let world = admitted();
    for name in ["N0", "N1"] {
        match settle(&world, checked(&world, name)) {
            StatisticalOutcome::Unsupported {
                cause: StatisticalUnsupported::NotStochasticIdleTail { state },
                ..
            } => assert_eq!(state, after_go(&world), "{name}"),
            StatisticalOutcome::Stopped {
                stop: StatisticalStop::IdleTailUndecided(stopped),
                ..
            } => assert_eq!(
                (stopped.state, stopped.reason),
                (after_go(&world), IdleTailReason::ClockPredicate),
                "{name}"
            ),
            other => panic!("{name}: a typed idle-tail stop, got {other:?}"),
        }
    }
}

/// FSpec FR-420-AC-21: each claim of FR-254-AC-12, checked from source, has
/// one reading on every completion: `x >= 1 ms` and `phase = 1` both first
/// hold at the sampled 1 ms position (estimate 1), and `x >= 2 ms` holds
/// nowhere in `[0, 1 ms]` (mean 0).
#[trace(
    "TC-709",
    "FR-254-AC-12",
    "FR-254-AC-14",
    "FSpec-TC-374",
    "FSpec-FR-420-AC-21"
)]
#[test]
fn a_source_clock_claim_with_one_reading_is_decided() {
    let world = admitted();
    for (name, estimate) in [("D0", ms(1)), ("D1", ms(0))] {
        let decided = verdict(settle(&world, checked(&world, name)));
        assert_eq!(
            (decided.estimate, decided.decision),
            (Some(estimate), Decision::Accepted),
            "{name}"
        );
    }
}

/// The wire ids of the `clock_predicate` nodes of the package of `world`,
/// emitted and admitted by the strict reader, which checks each node's id,
/// its part and constraint order, and that the `timed_model` root lists each
/// constraint it names.
fn clock_predicates(world: &crate::timed_world::World) -> Vec<NodeKey> {
    with_bare_package(world, |admitted, bare| {
        // A written id names its operands by their position in this package,
        // so ids of two packages compare by the structural key each rebuilds.
        let mut ids: Vec<NodeKey> = admitted
            .resolved_graph()
            .nodes
            .iter()
            .filter(|node| node.semantic_form.as_ref() == "clock_predicate")
            .map(|node| {
                bare.node_key(&node.node_id, fixture_bounds(), fixture_storage())
                    .expect("fixture key fits")
                    .expect("the node has a structural key")
            })
            .collect();
        ids.sort();
        ids
    })
}

/// FSpec FR-322 "Clock-reading predicate expression": the claims of AC-11
/// and AC-12 read two distinct predicates, `x >= 2 ms` and `x >= 1 ms`, one
/// node each.
#[trace("TC-709", "FR-254-AC-14", "FSpec-TC-353")]
#[test]
fn a_clock_reading_claim_is_written_as_one_clock_predicate_per_predicate() {
    assert_eq!(clock_predicates(&admitted()).len(), 2);
}

/// The structural key of the claim `name` in the package of `world`.
fn claim_key(world: &crate::timed_world::World, name: &str) -> NodeKey {
    with_bare_package(world, |_, bare| {
        let selected = AnalysisView::claim_name(bare, name).expect("the package names the claim");
        bare.node_key(&selected.declaration, fixture_bounds(), fixture_storage())
            .expect("fixture key fits")
            .expect("the claim has a structural key")
    })
}

/// `read` over the package of `world`, emitted and admitted by the strict
/// reader.
fn with_bare_package<T>(
    world: &crate::timed_world::World,
    read: impl FnOnce(&CheckedPackageV2, &BarePackage<'_>) -> T,
) -> T {
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the package emits");
    let domain = fsl_model_intake::package_input(
        [document().as_slice()],
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the domain package admits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &domain,
        V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits the written bytes");
    read(&admitted, &BarePackage::new(&admitted))
}

/// FSpec TC-353 PF-30: the written order of parts and of constraints, and
/// `1000 ms` for `1 s`, are no part of a `clock_predicate`'s identity or of
/// its claim's; the comparison and the bound are.
#[trace("TC-709", "FR-254-AC-14", "FSpec-TC-353")]
#[test]
fn a_clock_predicate_id_reads_neither_source_order_nor_unit_spelling() {
    let ids = |predicate: &str| {
        let claim = named(
            "P",
            &format!("mean of (fraction holds({predicate}) over [0, 4 ms]) <= 0.25"),
        );
        let world = timed_world::world(&document(), PROFILES, &body(&claim));
        let ids = clock_predicates(&world);
        assert_eq!(ids.len(), 1, "{predicate}: {ids:?}");
        (ids, claim_key(&world, "P"))
    };
    let written = ids("c.phase = 1 and c.x >= 1 s or c.x >= 2 ms and c.x <= 3 ms or c.x = 5 ms");
    assert_eq!(
        written,
        ids("c.x = 5 ms or c.x <= 3 ms and c.x >= 2 ms or c.x >= 1000 ms and c.phase = 1")
    );
    for other in [
        // Another comparison, then another bound.
        "c.phase = 1 and c.x > 1 s or c.x >= 2 ms and c.x <= 3 ms or c.x = 5 ms",
        "c.phase = 1 and c.x >= 1 s or c.x >= 2 ms and c.x <= 4 ms or c.x = 5 ms",
    ] {
        let (predicates, claim) = ids(other);
        assert_ne!(written.0, predicates, "{other}");
        assert_ne!(written.1, claim, "{other}");
    }
}

/// FR-254-AC-15: a disjunct that constrains no clock has no part, and a
/// formula atom, a claim without `over` and an `on each` guard have no
/// package form for their reads; each is refused, so no package is written
/// and no sample drawn.
#[trace("TC-709", "FR-254-AC-15")]
#[test]
fn a_clock_read_with_no_package_form_is_refused() {
    let data_only = claim_on(
        "on origin",
        "mean of (fraction holds(c.x >= 2 ms or c.phase = 0) over [0, 4 ms]) <= 0.25",
    );
    let refusals = timed_world::refusals(&document(), PROFILES, &body(&data_only));
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::UnsupportedConstruct,
            Some("expression-form")
        ),
        "{refusal:?}"
    );

    let elapsed = "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
                   within 2 ms <= 1 ms]";
    let claims = [
        (
            claim_on(
                "on origin",
                "probability >= 0.5 [eventually[0 ms, 1 ms] holds(c.x >= 2 ms)]",
            ),
            "c.x",
        ),
        (
            claim_on("on each (q: M::Call) when (q.x >= 2 ms)", elapsed),
            "q.x",
        ),
        (
            claim_on("on each (q: M::Call) when (c.x >= 2 ms)", elapsed),
            "c.x",
        ),
        (
            claim_free(
                "probability >= 0.5 [elapsed from holds(exists(d in M::calls: d.x >= 2 ms)) \
                 until holds(exists(d in M::calls: d.phase = 1)) within 2 ms <= 1 ms]",
            ),
            "d.x",
        ),
        (
            claim_free(
                "mean of (fraction holds(forall(d in M::calls: d.x >= 2 ms)) over [0, 4 ms]) \
                 <= 0.25",
            ),
            "d.x",
        ),
    ];
    for (claim, read) in claims {
        refused_at(&document(), &body(&claim), read);
    }
}

/// The unit `body` over `document` emits no package and is refused
/// `unsupported_construct`/`not-yet-implemented` at the clock read `read`.
fn refused_at(document: &[u8], body: &str, read: &str) {
    let refusals = timed_world::try_refusals(document, PROFILES, body)
        .expect_err("the clock-reading claim must be refused, not checked");
    let refusal = refusals
        .iter()
        .find(|refusal| is_clock_predicate_refusal(refusal))
        .unwrap_or_else(|| panic!("{body}: {refusals:?}"));
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::UnsupportedConstruct,
            Some("not-yet-implemented")
        ),
        "{refusal:?}"
    );
    let CheckCause::TimedNotChecked { span, .. } = refusal.cause.as_ref() else {
        panic!("{refusal:?}");
    };
    let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, body);
    assert_eq!(&unit[span.start..span.end], read, "{body}");
}

/// `Wake`'s document whose `Call` also holds `ts: Timer [0, 2]` (`Timer {
/// x: Clock; n: Phase }`), `other: Call` and `v: Option<Clock>`.
fn linked_document() -> Vec<u8> {
    let timers = timed_world::timers_document(2, &[("go", &["phase"])]);
    let mut document: serde_json::Value = serde_json::from_slice(&timers).expect("JSON");
    let other = timed_world::wire_field("other", &timed_world::ident("Call"));
    let x = timed_world::wire_field("x", "ix://filament/native/Clock");
    let mut v = timed_world::wire_field("v", "ix://filament/native/Clock");
    v["presence"] = serde_json::json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .extend([x, other, v]);
    document.to_string().into_bytes()
}

/// FR-254-AC-18: foreign clocks and authored `self` have no predicate part.
#[trace("TC-709", "FR-254-AC-18")]
#[test]
fn an_over_claim_reading_a_clock_other_than_its_own_is_refused() {
    let mean = |predicate: &str| {
        claim_on(
            "on origin",
            &format!("mean of (fraction holds({predicate}) over [0, 4 ms]) <= 0.25"),
        )
    };
    for (predicate, read) in [
        // A population binder, beside and without a read of `c`.
        ("exists(d in M::calls: d.x >= 2 ms)", "d.x"),
        ("c.phase = 0 and forall(d in M::calls: d.x >= 2 ms)", "d.x"),
        ("c.x >= 1 ms and exists(d in M::calls: d.x >= 2 ms)", "c.x"),
        // A reference.
        ("c.other.x >= 2 ms", "c.other.x"),
        // A collection.
        ("exists(t in c.ts: t.x >= 2 ms)", "t.x"),
        // A presence, of the object's own and of another object's place.
        ("present(c.v) and value(c.v) >= 1 ms", "present(c.v)"),
        ("present(c.other.v) and c.x >= 1 ms", "present(c.other.v)"),
        // An authored `self`.
        ("c.x >= 2 ms and self.phase = 0", "c.x"),
    ] {
        refused_at(&linked_document(), &body(&mean(predicate)), read);
    }
}

/// `Wake`'s document whose `Call` also holds the union `p: Phase` (`Armed`
/// carrying a `Clock`, and `Idle`), a case clock place.
fn case_clock_document() -> Vec<u8> {
    let mut document: serde_json::Value =
        serde_json::from_slice(&timed_world::document(&["x"], &[("go", &["phase"])]))
            .expect("JSON");
    let union = timed_world::ident("Stage");
    let variant = |name: &str, payload: Option<&str>| {
        let identity = timed_world::ident(&format!("variant/Stage-{name}"));
        let mut variant = serde_json::json!({
            "identity": identity, "name": name,
            "origin": {"source": {"sourceIdentity": identity, "path": "stage.fspec",
                "startLine": 1, "startColumn": 1}},
        });
        if let Some(payload) = payload {
            variant["payloadType"] = serde_json::json!(payload);
        }
        variant
    };
    document["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(serde_json::json!({
            "kind": {"module": timed_world::PACKAGE, "name": "variant_type"},
            "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "enumeration",
                "members": {"variants": "required"},
                "meaning": fsl_semantics::model::intake::meaning::VARIANT_TYPE}
        }));
    let types = document["types"].as_array_mut().expect("types");
    types.push(timed_world::wire_type(
        &union,
        "variant_type",
        serde_json::json!({"variants": [
            variant("Armed", Some("ix://filament/native/Clock")),
            variant("Idle", None),
        ]}),
    ));
    types[1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(timed_world::wire_field("p", &union));
    document.to_string().into_bytes()
}

/// `Wake`'s document whose `Call` also holds `v: Option<Clock>`, a bit clock
/// place.
fn bit_clock_document() -> Vec<u8> {
    let mut document: serde_json::Value =
        serde_json::from_slice(&timed_world::document(&["x"], &[("go", &["phase"])]))
            .expect("JSON");
    let mut v = timed_world::wire_field("v", "ix://filament/native/Clock");
    v["presence"] = serde_json::json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(v);
    document.to_string().into_bytes()
}

/// FR-254-AC-19: a claim predicate reads no bit place (`Option<Clock>`) and
/// no case place (a union case's `Clock` payload); each read is refused at
/// the read. The `c.v != absent` vector reads the bit by a comparison, not by
/// `present(c.v)` as AC-18 does.
/// Every vector is refused by the presence/data path; the `!bit && !guarded`
/// filter in `claim_clock_parts` is not independently exercised.
#[trace("TC-709", "FR-254-AC-19")]
#[test]
fn a_claim_reading_a_bit_or_case_clock_place_is_refused() {
    let mean = |predicate: &str| {
        body(&claim_on(
            "on origin",
            &format!("mean of (fraction holds({predicate}) over [0, 4 ms]) <= 0.25"),
        ))
    };
    for (predicate, read) in [
        ("present(c.v) and value(c.v) >= 1 ms", "present(c.v)"),
        ("present(c.v) and c.x >= 1 ms", "present(c.v)"),
        ("c.v != absent and value(c.v) >= 1 ms", "c.v != absent"),
    ] {
        refused_at(&bit_clock_document(), &mean(predicate), read);
    }
    refused_at(
        &case_clock_document(),
        &mean("present(c.p.Armed) and value(c.p.Armed) >= 1 ms"),
        "present(c.p.Armed)",
    );
}

/// FR-254-AC-19: a claim over a `time tick` model that reads a clock is
/// refused at the time declaration (the package field has no span, STD-493),
/// `invalid_timed_model`/`clock-without-dense-time`. The unit stops at that
/// refusal, so it is the only one and the claim has no read to refuse.
#[trace("TC-709", "FR-254-AC-19")]
#[test]
fn a_claim_reading_a_clock_over_a_tick_model_is_refused() {
    let time = "time M tick M::Call::tick period 5 ms unit ms;";
    let tick = format!(
        "dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n{time}\n"
    );
    let document = timed_world::document(&["x"], &[("go", &["phase"]), ("tick", &["phase"])]);
    let claim = claim_on(
        "on origin",
        "mean of (fraction holds(c.x >= 2 ms) over [0, 4 ms]) <= 0.25",
    );
    let body = format!(
        "{tick}pre Tick using v on M::Call::tick {{ self.phase = 1 }}\n\
         post Ticked using v on M::Call::tick {{ self.phase = 0 }}\n\
         workload W on M {{ weight Call::tick = 1; }}\n{claim}"
    );
    let refusals = timed_world::try_refusals(&document, PROFILES, &body)
        .expect_err("a clock over a tick model must be refused");
    let [refusal] = refusals.as_slice() else {
        panic!("the clock-without-dense-time refusal alone: {refusals:?}");
    };
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::InvalidTimedModel,
            Some("clock-without-dense-time")
        ),
        "{refusal:?}"
    );
    let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
        panic!("{refusal:?}");
    };
    let TemporalCause::ClockWithoutDenseTime { span, .. } = cause.as_ref() else {
        panic!("{cause:?}");
    };
    let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &body);
    assert_eq!(&unit[span.start..span.end], time);
}

/// A traversal over data beside an own-clock constraint remains the data
/// predicate of that part; no traversal body reads another object's clock.
#[trace("TC-709", "FR-254-AC-14", "FR-254-AC-18")]
#[test]
fn a_data_only_traversal_beside_an_own_clock_constraint_checks() {
    for predicate in [
        "c.x >= 1 ms and exists(d in M::calls: d.phase = 0)",
        "c.x >= 1 ms and exists(t in c.ts: t.n = 0)",
    ] {
        let claim = claim_on(
            "on origin",
            &format!("mean of (fraction holds({predicate}) over [0, 4 ms]) <= 0.25"),
        );
        timed_world::try_refusals(&linked_document(), PROFILES, &body(&claim))
            .expect("a data-only traversal does not make the own-clock predicate unsupported");
    }
}

/// The foreign-read refusal must not mask an invalid scalar use of an own
/// clock, alone or beside a supported atomic clock constraint.
#[trace("TC-709", "FR-254-AC-18")]
#[test]
fn an_own_clock_scalar_read_retains_its_invalid_timed_model_cause() {
    let mean = |predicate: &str| {
        claim_on(
            "on origin",
            &format!("mean of (fraction holds({predicate}) over [0, 4 ms]) <= 0.25"),
        )
    };

    for predicate in ["c.x + 1 ms >= 2 ms", "c.x >= 1 ms and c.x + 1 ms >= 2 ms"] {
        let own_scalar = body(&mean(predicate));
        let refusals = timed_world::try_refusals(&linked_document(), PROFILES, &own_scalar)
            .expect_err("an own clock cannot be read as a scalar");
        let [refusal] = refusals.as_slice() else {
            panic!("one scalar misuse refusal: {refusals:?}");
        };
        assert_eq!(
            (refusal.cause.code(), refusal.cause.cause()),
            (
                fsl_foundation::diagnostic::Code::InvalidTimedModel,
                Some("clock-read-outside-constraint")
            ),
            "{refusal:?}"
        );
        let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
            panic!("an own-clock scalar misuse is a timed-model error: {refusal:?}");
        };
        let TemporalCause::ClockReadOutsideConstraint { span } = cause.as_ref() else {
            panic!("the specific own-clock scalar cause is retained: {cause:?}");
        };
        let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &own_scalar);
        assert_eq!(&unit[span.start..span.end], "c.x");
    }
}

/// The occurrence of the checked claim `name` of `world`.
fn source_claim_occurrence<'w>(world: &'w timed_world::World, name: &str) -> &'w OccurrenceKey {
    crate::claims::claim_ref(world.package.checker_record(), name)
        .claim()
        .occurrence()
        .expect("the source claim holds its occurrence")
}

/// The package occurrence of the claim `E` over `holds(predicate)`, and the
/// checked claim's own, from one unit.
fn claim_occurrences(predicate: &str) -> (OccurrenceKey, OccurrenceKey) {
    claim_occurrences_in(&document(), predicate)
}

/// [`claim_occurrences`] over the domain package `document`.
fn claim_occurrences_in(document: &[u8], predicate: &str) -> (OccurrenceKey, OccurrenceKey) {
    let claim = format!(
        "probabilistic E using inf on M over (c: M::Call) under every scheduler on origin \
         {{ expected elapsed until holds({predicate}) <= 3 ms }}\n"
    );
    let world = timed_world::world(document, PROFILES, &body(&claim));
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the package emits");
    let domain = fsl_model_intake::package_input([document], fixture_bounds(), fixture_storage())
        .expect("the domain package admits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &domain,
        V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits the written bytes");
    let bare = BarePackage::new(&admitted);
    let selected =
        AnalysisView::claim_name(&bare, "E").expect("the package names its probabilistic claim");
    let packaged = OccurrenceKey::new(
        bare.node_key(&selected.declaration, fixture_bounds(), fixture_storage())
            .expect("fixture key fits")
            .expect("the claim has a structural key"),
        fixture_origin("claim", selected.occurrence.ordinal),
    );
    (source_claim_occurrence(&world, "E").clone(), packaged)
}

/// A part whose constraints differ in comparison is keyed in the order the
/// package lists them, so the claim node is the package's.
#[trace("FR-254-AC-17")]
#[test]
fn a_part_of_two_comparisons_keys_its_claim_as_the_package_does() {
    let (source, packaged) = claim_occurrences("c.x >= 2 ms and c.x <= 5 ms");
    assert_eq!(source, packaged);
}

/// A part whose constraints differ in bound is ordered by the number, not
/// its spelling.
#[trace("FR-254-AC-17")]
#[test]
fn a_part_of_two_bounds_keys_its_claim_as_the_package_does() {
    let (source, packaged) = claim_occurrences("c.x >= 2 ms and c.x >= 10 ms");
    assert_eq!(source, packaged);
}

/// Two parts are listed in the package's order.
#[trace("FR-254-AC-17")]
#[test]
fn a_two_part_disjunction_keys_its_claim_as_the_package_does() {
    let (source, packaged) =
        claim_occurrences("(c.phase = 1 and c.x >= 2 ms) or (c.phase = 0 and c.x <= 5 ms)");
    assert_eq!(source, packaged);
}

/// Every shape of clock-reading claim keys as the package does: the source
/// claim occurrence equals the package's. Rows: a claim on the first, the
/// second and both clocks of a two-clock model, two comparisons and two bounds
/// on one clock, two comparisons on each of two clocks, and a disjunction over
/// both clocks.
#[trace("FR-254-AC-17")]
#[test]
fn every_clock_claim_shape_keys_its_claim_as_the_package_does() {
    let one = document();
    let two = timed_world::document(&["x", "y"], &[("go", &["phase"])]);
    let rows: &[(&str, &[u8], &str)] = &[
        ("one clock, one comparison", &one, "c.x >= 2 ms"),
        ("two clocks, claim on the first", &two, "c.x >= 2 ms"),
        ("two clocks, claim on the second", &two, "c.y >= 2 ms"),
        (
            "two clocks, claim on both",
            &two,
            "c.x >= 2 ms and c.y <= 5 ms",
        ),
        (
            "second clock, two comparisons",
            &two,
            "c.y >= 2 ms and c.y <= 5 ms",
        ),
        (
            "second clock, two bounds",
            &two,
            "c.y >= 2 ms and c.y >= 10 ms",
        ),
        (
            "two clocks, two comparisons each",
            &two,
            "c.x >= 2 ms and c.x <= 5 ms and c.y >= 3 ms and c.y <= 9 ms",
        ),
        (
            "two parts over two clocks",
            &two,
            "(c.phase = 1 and c.y >= 2 ms) or (c.phase = 0 and c.x <= 5 ms)",
        ),
        (
            "two parts on the second clock",
            &two,
            "(c.phase = 1 and c.y >= 2 ms and c.y <= 7 ms) or (c.phase = 0 and c.y <= 5 ms)",
        ),
    ];
    let disagreeing: Vec<_> = rows
        .iter()
        .filter(|(_, document, predicate)| {
            let (source, packaged) = claim_occurrences_in(document, predicate);
            source != packaged
        })
        .map(|(row, _, _)| *row)
        .collect();
    assert!(
        disagreeing.is_empty(),
        "rows keyed differently: {disagreeing:?}"
    );
}

/// FSpec TC-353 PF-34: no package route reads a `clock_predicate` yet, so a
/// claim holding one reads back typed pending.
#[trace("TC-709", "FR-254-AC-16", "FR-254-AC-17", "FSpec-TC-353")]
#[test]
fn a_package_clock_reading_claim_stays_typed_pending() {
    let claim = "probabilistic E using inf on M over (c: M::Call) under every scheduler on origin \
                 { expected elapsed until holds(c.x >= 2 ms) <= 3 ms }\n";
    let world = timed_world::world(&document(), PROFILES, &body(claim));
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the package emits");
    let domain = fsl_model_intake::package_input(
        [document().as_slice()],
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the domain package admits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &domain,
        V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits the written bytes");
    let bare = BarePackage::new(&admitted);
    let selected =
        AnalysisView::claim_name(&bare, "E").expect("the package names its probabilistic claim");
    let occurrence = OccurrenceKey::new(
        bare.node_key(&selected.declaration, fixture_bounds(), fixture_storage())
            .expect("fixture key fits")
            .expect("the claim has a structural key"),
        fixture_origin("claim", selected.occurrence.ordinal),
    );
    assert_eq!(
        source_claim_occurrence(&world, "E"),
        &occurrence,
        "the source claim's occurrence is the package claim's"
    );
    match {
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            fixture_bounds(),
            fixture_storage(),
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        let timed_keys = fsl_package_base::wire_id::WireGraph::try_of_admitted_package_native(
            bare.package(),
            &mut preparation,
        )
        .expect("the original graph prepares");
        let timed_nodes =
            fsl_package::TimedModelNodes::from_admitted_funded(bare.package(), &mut preparation)
                .expect("the original timed projection prepares");
        bare.probability_claim_form(&occurrence, &timed_nodes, &timed_keys, &mut preparation)
    } {
        Err(fsl_package::ProbabilityReadFailure::Policy(policy)) => {
            let (construct, fact, node) = policy.test_parts();
            assert_eq!(fact, "probabilistic-clock-predicate");
            assert_eq!(construct, TimedConstruct::ClockReadingPredicate);
            assert_eq!(
                bare.node_key(node, fixture_bounds(), fixture_storage())
                    .unwrap()
                    .unwrap(),
                *occurrence.node()
            );
        }
        other => panic!("typed pending, got {other:?}"),
    }

    // The same package analyzed over the claim settles no item.
    let workspace = Workspace::new("clock-claim-package-route");
    let unit = String::from_utf8(world.extra.unit.clone()).expect("a UTF-8 unit");
    let snapshots: Vec<Vec<u8>> = world.documents.snapshots.values().cloned().collect();
    let items = serde_json::json!({"items": [{"claim": "E"}]});
    let request = request_over(
        &workspace,
        &unit,
        &world.documents.document,
        &snapshots,
        items,
    );
    let written = std::fs::read(&request).expect("the request reads");
    let written: serde_json::Value = serde_json::from_slice(&written).expect("JSON");
    let (members, _) = package_selection(&workspace, &written["request"]);
    let package = serde_json::json!({"format": "native-analyze/1", "request": members});
    let run = analyze(&workspace.write("analyze-package.json", package.to_string().as_bytes()));
    let result = run.document();
    assert_eq!(
        (
            run.exit,
            &result["diagnostics"][0]["code"],
            &result["diagnostics"][0]["cause"],
            &result["items"],
        ),
        (
            21,
            &serde_json::json!("unsupported_construct"),
            &serde_json::json!("not-yet-implemented"),
            &serde_json::json!([]),
        ),
        "{result}"
    );
}

#[trace("TC-709", "FR-254-AC-16", "FR-254-AC-17")]
#[test]
fn an_explicit_statistical_package_clock_claim_stays_typed_pending() {
    let claims = format!(
        "{}{}",
        named("ClockStat", AC_12[1].1),
        named(
            "PlainStat",
            "mean of (fraction holds(c.phase = 0) over [0, 1 ms]) <= 0.25"
        )
    );
    let world = timed_world::world(&document(), PROFILES, &body(&claims));
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .unwrap();
    let domain = fsl_model_intake::package_input(
        [document().as_slice()],
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &domain,
        V2ReadLimits::fixture(),
    )
    .unwrap();
    let bare = BarePackage::new(&admitted);
    let mut preparation = fsl_package::input_preparation::InputPreparation::new(
        fixture_bounds(),
        fixture_storage(),
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "timed-model-input",
        },
    );
    let keys = fsl_package_base::wire_id::WireGraph::try_of_admitted_package_native(
        bare.package(),
        &mut preparation,
    )
    .unwrap();
    let timed =
        fsl_package::TimedModelNodes::from_admitted_funded(bare.package(), &mut preparation)
            .unwrap();
    for name in ["ClockStat", "PlainStat"] {
        let selected = AnalysisView::claim_name(&bare, name).unwrap();
        let occurrence = OccurrenceKey::new(
            bare.node_key(&selected.declaration, fixture_bounds(), fixture_storage())
                .unwrap()
                .unwrap(),
            fixture_origin("claim", selected.occurrence.ordinal),
        );
        assert_eq!(source_claim_occurrence(&world, name), &occurrence);
        let policy = bare.probability_claim_policy(&occurrence, &timed, &keys, &mut preparation);
        if name == "ClockStat" {
            let Err(fsl_package::ProbabilityReadFailure::Policy(policy)) = policy else {
                panic!("the represented clock is a policy refusal: {policy:?}")
            };
            let (construct, fact, node) = policy.test_parts();
            assert_eq!(construct, TimedConstruct::ClockReadingPredicate);
            assert_eq!(fact, "probabilistic-clock-predicate");
            assert_eq!(keys.key(node).unwrap(), *occurrence.node());
        } else {
            policy.unwrap();
            assert!(
                matches!(
                    bare.probability_claim_form(&occurrence, &timed, &keys, &mut preparation),
                    Err(fsl_package::ProbabilityReadFailure::Form(
                        fsl_package::BareClauseRefusal::Pending { .. }
                    ))
                ),
                "confidence-bearing PlainStat remains unread without being a clock"
            );
        }
    }

    let unit = String::from_utf8(world.extra.unit.clone()).unwrap();
    let snapshots: Vec<Vec<u8>> = world.documents.snapshots.values().cloned().collect();
    for (name, method) in [
        ("ClockStat", "okamoto"),
        ("PlainStat", "okamoto"),
        ("ClockStat", "invalid-method"),
    ] {
        let workspace = Workspace::new(&format!("explicit-statistical-{name}-{method}"));
        let request = request_over(
            &workspace,
            &unit,
            &world.documents.document,
            &snapshots,
            serde_json::json!({"items": [{"claim": name, "kind": "probabilistic-satisfaction",
                "probabilistic": {"evidence": "statistical", "method": {"type": method}, "seed": "0", "max_witnesses": 0}}]}),
        );
        let written: serde_json::Value =
            serde_json::from_slice(&std::fs::read(request).unwrap()).unwrap();
        let (members, _) = package_selection(&workspace, &written["request"]);
        let run = analyze(
            &workspace.write(
                "package-statistical.json",
                serde_json::json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        let result = run.document();
        if method == "invalid-method" {
            assert_eq!(
                run.exit,
                i32::from(
                    fsl_foundation::Code::InvalidRuntimeInput
                        .category()
                        .exit_code()
                ),
                "{result}"
            );
            let items = result["items"].as_array().unwrap();
            let [item] = items.as_slice() else {
                panic!("one original invalid request: {result}")
            };
            assert_eq!(item["request_index"], 0);
            assert_eq!(item["claim_name"], "ClockStat");
            assert_eq!(
                item["record"]["diagnostic"]["code"], "invalid_runtime_input",
                "{result}"
            );
            assert_eq!(
                item["record"]["diagnostic"]["cause"], "invalid-value",
                "{result}"
            );
            continue;
        }
        assert_eq!(run.exit, 21, "{result}");
        assert_eq!(
            result["diagnostics"][0]["code"], "unsupported_construct",
            "{result}"
        );
        assert_eq!(
            result["diagnostics"][0]["cause"], "not-yet-implemented",
            "{result}"
        );
        let items = result["items"].as_array().unwrap();
        if name == "ClockStat" {
            assert!(items.is_empty(), "{result}");
        } else {
            let [item] = items.as_slice() else {
                panic!("one selected missing family: {result}")
            };
            assert!(result["diagnostics"][0]["message"]
                .as_str()
                .unwrap()
                .contains("missing-claim-profile"));
            assert_eq!(item["request_index"], 0);
            assert_eq!(item["claim_name"], "PlainStat");
            assert_eq!(item["category"], "unsupported");
            assert_eq!(item.get("request"), Some(&serde_json::Value::Null));
            assert_eq!(item["accounting"]["request_index"], 0);
            assert_eq!(item["accounting"]["settled_by"], "disposition");
            assert_eq!(item["record"]["result"], "unsupported");
            assert_eq!(item["record"]["settled_by"], "disposition");
            for field in [
                "verdict",
                "certificate",
                "counterexample",
                "measurement",
                "replay",
                "plan",
            ] {
                assert!(item.get(field).is_none(), "{result}");
            }
        }
        for field in [
            "verdict",
            "certificate",
            "counterexample",
            "measurement",
            "replay",
            "plan",
        ] {
            assert!(result.get(field).is_none(), "{result}");
        }
    }
}

#[trace("FR-940-AC-65")]
#[test]
fn a_program_data_only_claim_keeps_source_completion_at_its_original_sample_limit() {
    let world = timed_world::world(
        &document(),
        PROFILES,
        &body(&named(
            "PlainStat",
            "mean of (fraction holds(c.phase = 0) over [0, 1 ms]) <= 0.25",
        )),
    );
    let workspace = Workspace::new("program-data-only-original-sample-limit");
    let unit = String::from_utf8(world.extra.unit.clone()).unwrap();
    let snapshots: Vec<Vec<u8>> = world.documents.snapshots.values().cloned().collect();
    let path = request_over(
        &workspace,
        &unit,
        &world.documents.document,
        &snapshots,
        serde_json::json!({"items": [{"claim": "PlainStat", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "statistical", "method": {"type": "okamoto"},
                "seed": "0", "max_witnesses": 0, "limits": {"max_samples": 1}}}]}),
    );
    let run = analyze(&path);
    let result = run.document();
    let items = result["items"].as_array().unwrap();
    let [item] = items.as_slice() else {
        panic!("the original source completion: {result}")
    };
    assert_eq!(item["request_index"], 0);
    assert_eq!(item["claim_name"], "PlainStat");
    assert_eq!(item["record"]["result"], "incomplete", "{result}");
    assert_eq!(item["record"]["cause"]["limit"], "max_samples", "{result}");
    assert_eq!(item["record"]["cause"]["value"], 1, "{result}");
    assert!(
        item["record"]["cause"]["required"]
            .as_str()
            .unwrap()
            .parse::<u64>()
            .unwrap()
            > 1
    );
    assert_eq!(item["request"]["probabilistic"]["limits"]["max_samples"], 1);
}

#[trace("FR-254-AC-17")]
#[test]
fn a_program_clock_claim_retains_its_original_identity_refusal() {
    let world = timed_world::world(
        &document(),
        PROFILES,
        &body(&named("ClockStat", AC_12[1].1)),
    );
    let workspace = Workspace::new("program-clock-original-identity-refusal");
    let unit = String::from_utf8(world.extra.unit.clone()).unwrap();
    let snapshots: Vec<Vec<u8>> = world.documents.snapshots.values().cloned().collect();
    let path = request_over(
        &workspace,
        &unit,
        &world.documents.document,
        &snapshots,
        serde_json::json!({"items": [{"claim": "ClockStat", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "statistical", "method": {"type": "okamoto"},
                "seed": "0", "max_witnesses": 0, "limits": {"max_samples": 1}}}]}),
    );
    let error =
        fsl_command::command::analyze(&path, &crate::analyze_cli_support::Fr290, &Cancel::new())
            .unwrap_err();
    let fsl_command::command::RunCause::AnalyzeEmission(
        fsl_analyze::analyze::GraphUnavailable::EmitRefused(refusal),
    ) = &error.cause
    else {
        panic!("the original source identity refusal: {error:?}")
    };
    assert!(
        matches!(refusal.as_ref(), fsl_package::EmitRefusal::RequirementNotEmitted { kind, shape }
        if *kind == "probabilistic-satisfaction" && *shape == "clock-reading claim named outside its package")
    );
    assert_eq!(error.category().exit_code(), 21);
    let result: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document()).unwrap(),
    )
    .unwrap();
    assert_eq!(result["diagnostics"][0]["code"], "unsupported_construct");
    assert_eq!(result["diagnostics"][0]["cause"], "not-yet-implemented");
    assert_eq!(result["items"], serde_json::json!([]));
}

/// FR-230 "Clock constraints and guards": a clock in a measure's threshold
/// is no predicate or guard, and no atomic clock constraint: it is read as a
/// value the measure is compared with, so it refuses
/// `invalid_timed_model`/`clock-read-outside-constraint` at the read, through
/// the `over` binder (`c.x`) and through the `on each` binder (`k.x`) alike.
#[trace("TC-709")]
#[test]
fn a_clock_in_a_threshold_is_read_outside_a_constraint() {
    for (on, binder) in [("on origin", "c"), ("on each (k: M::Call)", "k")] {
        let claim = claim_on(
            on,
            &format!(
                "probability >= 0.5 [elapsed from holds({binder}.phase = 0) \
                 until holds({binder}.phase = 1) within 2 ms <= {binder}.x]"
            ),
        );
        let body = body(&claim);
        let refusals = timed_world::refusals(&document(), PROFILES, &body);
        let [refusal] = refusals.as_slice() else {
            panic!("{on}: one refusal: {refusals:?}");
        };
        assert_eq!(
            (refusal.cause.code(), refusal.cause.cause()),
            (
                fsl_foundation::diagnostic::Code::InvalidTimedModel,
                Some("clock-read-outside-constraint")
            ),
            "{on}: {refusal:?}"
        );
        let CheckCause::Temporal(cause) = refusal.cause.as_ref() else {
            panic!("{on}: a timed-model refusal: {refusal:?}");
        };
        let TemporalCause::ClockReadOutsideConstraint { span } = cause.as_ref() else {
            panic!("{on}: a read outside a constraint: {cause:?}");
        };
        let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &body);
        assert_eq!(&unit[span.start..span.end], format!("{binder}.x"), "{on}");
    }
}

/// FR-254-AC-13: the `on each` claim whose `when` guard reads `k.x` is
/// refused at checking `unsupported_construct`/`not-yet-implemented`
/// (`TimedNotChecked{ClockReadingPredicate}`) at the read `k.x`, never
/// `UnknownField`; the unit emits no package, so no sample is drawn.
#[trace("TC-709", "FR-254-AC-13", "FSpec-TC-374", "FSpec-FR-420-AC-22")]
#[test]
fn an_on_each_claim_whose_guard_reads_a_clock_is_refused_at_checking() {
    let body = body(&claim_on(AC_13.0, AC_13.1));
    let refusals = timed_world::try_refusals(&document(), PROFILES, &body)
        .expect_err("the unit emits no package");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal: {refusals:?}");
    };
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (
            fsl_foundation::diagnostic::Code::UnsupportedConstruct,
            Some("not-yet-implemented")
        ),
        "{refusal:?}"
    );
    let CheckCause::TimedNotChecked {
        construct: TimedConstruct::ClockReadingPredicate,
        span,
    } = refusal.cause.as_ref()
    else {
        panic!("a clock-reading predicate refusal: {refusal:?}");
    };
    let unit = timed_world::unit_text(timed_world::PACKAGE, PROFILES, &body);
    assert_eq!(&unit[span.start..span.end], "k.x");
}

/// The same claim over the discrete `phase` reads no clock and checks.
#[trace("TC-709")]
#[test]
fn a_claim_predicate_reading_no_clock_checks() {
    let claims = sampled(
        "W",
        "Idle",
        "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    ) + &formula("Moved", "holds(c.phase = 1)");
    let _ = timed_world::world(&document(), PROFILES, &body(&claims));
}

/// A start predicate over `Wake`'s call, read as FR-230 reads a guard part:
/// the data predicate `data` at the discrete state (`true` when absent), and
/// where it holds the clock constraint `x op bound` on the call's clock.
struct ClockStart<'t, 's, 'a> {
    timed: &'t TimedSystem<'s, 'a>,
    over: ObjectReference,
    data: Option<&'t CheckedPredicate>,
    op: ClockOp,
    bound: Rational,
}

impl ClockStart<'_, '_, '_> {
    fn reading(&self, state: &TimedState, ctx: &mut EvalContext<'_>) -> TimedReading {
        let holds = match self.data {
            None => true,
            Some(data) => {
                let readings = self
                    .timed
                    .claim_readings(state, &[(data, Some(&self.over))], ctx)
                    .expect("the data predicate reads");
                matches!(
                    readings.first().map(|reading| reading
                        .at(state.clocks(), ctx)
                        .expect("the predicate fits")),
                    Some(PredicateReading::True)
                )
            }
        };
        let place = self
            .timed
            .place(&self.over, ClockId::from_index(0))
            .expect("the call has its clock");
        TimedReading::Clocked(if holds {
            vec![vec![PlaceConstraint::new(
                place,
                self.op,
                self.bound.fixture_copy(),
            )]]
        } else {
            Vec::new()
        })
    }
}

impl WindowStart for ClockStart<'_, '_, '_> {
    fn starts(&mut self, state: &TimedState) -> bool {
        let root = crate::route::TestRoot::new();
        let mut ctx = root.exec();
        matches!(
            self.reading(state, &mut ctx)
                .at(state.clocks(), &ctx)
                .expect("fixture predicate fits"),
            PredicateReading::True
        )
    }

    fn can_start_on_idle_tail(&mut self, state: &TimedState) -> bool {
        let root = crate::route::TestRoot::new();
        let mut ctx = root.exec();
        self.reading(state, &mut ctx)
            .holds_after(state.clocks(), &ctx)
            .expect("fixture delay set fits")
            .is_some_and(|delays| !delays.is_empty())
    }
}

fn ms(value: i64) -> Rational {
    fixture_rational(value, 1)
}

/// `Wake` with a claim over the discrete `phase` only, whose `A` is the data
/// predicate `phase = 0` the window starts read. With `still`, `go` is
/// never enabled, so the initial state is quiescent at stamp 0.
fn wake(still: bool) -> crate::timed_world::World {
    let claim = claim_on(
        "on origin",
        "probability >= 0.5 [elapsed from holds(c.phase = 0) until holds(c.phase = 1) \
         within 2 ms <= 1 ms]",
    );
    let body = if still {
        body(&claim).replace("{ self.phase = 0 }\npost", "{ self.phase = 1 }\npost")
    } else {
        body(&claim)
    };
    timed_world::world(&document(), PROFILES, &body)
}

/// The `phase = 0` predicate of [`wake`]'s claim.
fn phase_zero(world: &crate::timed_world::World) -> &CheckedPredicate {
    let claim = crate::claims::claim_ref(world.package.checker_record(), "Clk").claim();
    let ProbForm::Probability {
        event:
            Event::Compare {
                measure: BoundedMeasure::Elapsed { from, .. },
                ..
            },
        ..
    } = &claim.form()
    else {
        panic!("an elapsed comparison: {:?}", claim.form());
    };
    from
}

/// The run of trace 0 under seed 7 through a 2 ms window that `start` opens,
/// and its replay from its own steps with `end` as recorded.
fn run_and_replay(
    world: &crate::timed_world::World,
    data: bool,
    op: ClockOp,
    bound: Rational,
    recorded_end: Option<SampleEnd>,
) -> (TimedSample, TimedReplay) {
    let system = world.system();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let timed = TimedSystem::new(&system, "M", &exec).expect("a timed subject");
    let workload = world
        .package
        .checked()
        .probabilistic_model()
        .workload("W")
        .expect("the workload checks");
    let object = match crate::claims::claim_ref(world.package.checker_record(), "Clk")
        .over()
        .expect("an over binder")
        .1
    {
        ValueType::Reference(object) => object.clone(),
        other => panic!("an object type: {other:?}"),
    };
    let instances = system
        .claim_instances(
            &ValueType::Reference(object.clone()),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("one call");
    let over = system
        .written_reference(
            object,
            instances.first(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("fixture reference fits")
        .expect("the call's reference");
    let predicate = phase_zero(world);
    let mut start = ClockStart {
        timed: &timed,
        over,
        data: data.then_some(predicate),
        op,
        bound,
    };
    let initial = timed
        .initial(&exec)
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let at = ChoicePoint {
        seed: 7,
        trace: 0,
        step: 0,
        choice: 0,
    };
    let run = sample_timed_from(
        &timed,
        &initial,
        workload,
        at,
        64,
        &ms(2),
        &mut start,
        100,
        &mut exec,
    )
    .expect("the run samples");
    let end = recorded_end.unwrap_or_else(|| run.end.clone());
    let replayed = replay_timed_record(
        &timed,
        &initial,
        workload,
        at,
        64,
        TimedRecord {
            steps: &run.steps,
            end: &end,
        },
        &ms(2),
        &mut start,
        &mut exec,
    )
    .expect("the record replays");
    (run, replayed)
}

/// Whether `replayed` reproduced a run ending `end`.
fn reproduced(replayed: &TimedReplay, end: &SampleEnd) -> bool {
    matches!(replayed, TimedReplay::Reproduced(run) if run.end == *end)
}

/// FSpec FR-410 `idle-tail` (#4185 FND-006): on `Wake`, `x >= 2 ms` holds at
/// neither sampled position (0 and 1 ms) and after a delay of 1 ms from the
/// idle tail's first position (`x = 1 ms`), so the quiescent run ends
/// `idle-tail` with no window started, never `complete`, in the sampler and
/// in the record checker; a record of it that says `complete` disagrees at
/// its end.
#[trace("TC-709")]
#[test]
fn a_window_a_clock_can_still_start_ends_its_run_on_the_idle_tail() {
    let world = wake(false);
    let (run, replayed) = run_and_replay(&world, false, ClockOp::GreaterOrEqual, ms(2), None);
    assert_eq!(
        (run.steps.len(), &run.end, &run.window_end),
        (1, &SampleEnd::DenseIdleTail, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::DenseIdleTail));
    let (_, rewritten) = run_and_replay(
        &world,
        false,
        ClockOp::GreaterOrEqual,
        ms(2),
        Some(SampleEnd::Complete),
    );
    assert!(matches!(
        rewritten,
        TimedReplay::Disagrees(SampledDisagreement::End)
    ));
}

/// FSpec FR-410 `complete` (T7): `x >= 2 ms and phase = 0` is false at 0
/// (`x = 0`) and at 1 ms (`phase = 1`), and on the idle tail its data part
/// `phase = 0` is false, so no delay starts it: the quiescent run ends
/// `complete` in the sampler and the record checker, and a record of it
/// that says `idle-tail` disagrees at its end.
#[trace("TC-709")]
#[test]
fn a_window_no_stutter_can_start_ends_its_run_complete() {
    let world = wake(false);
    let (run, replayed) = run_and_replay(&world, true, ClockOp::GreaterOrEqual, ms(2), None);
    assert_eq!(
        (run.steps.len(), &run.end, &run.window_end),
        (1, &SampleEnd::Complete, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::Complete));
    let (_, rewritten) = run_and_replay(
        &world,
        true,
        ClockOp::GreaterOrEqual,
        ms(2),
        Some(SampleEnd::DenseIdleTail),
    );
    assert!(matches!(
        rewritten,
        TimedReplay::Disagrees(SampledDisagreement::End)
    ));
}

/// `x >= 1 ms` holds at the sampled position stamped exactly 1 ms, so the
/// window starts there, ends at 3 ms and is open on the idle tail; `x > 1 ms`
/// is false there and starts no sampled window, but can at any stutter.
#[trace("TC-709")]
#[test]
fn a_clock_start_at_its_bound_starts_on_the_sampled_position() {
    let world = wake(false);
    let (run, replayed) = run_and_replay(&world, false, ClockOp::GreaterOrEqual, ms(1), None);
    assert_eq!(
        (&run.end, &run.window_end),
        (&SampleEnd::DenseIdleTail, &Some(ms(3)))
    );
    assert!(reproduced(&replayed, &SampleEnd::DenseIdleTail));
    let (strict, replayed) = run_and_replay(&world, false, ClockOp::Greater, ms(1), None);
    assert_eq!(
        (&strict.end, &strict.window_end),
        (&SampleEnd::DenseIdleTail, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::DenseIdleTail));
}

/// An idle tail at stamp 0: with `go` never enabled the initial state is
/// quiescent with `x = 0`. `x >= 2 ms` can start the window after 2 ms, so
/// the run of no step ends `idle-tail`; `x < 0 ms` fails at 0 and after
/// every delay, so it ends `complete`.
#[trace("TC-709")]
#[test]
fn an_idle_tail_at_the_first_position_ends_by_the_same_rule() {
    let world = wake(true);
    let (run, replayed) = run_and_replay(&world, false, ClockOp::GreaterOrEqual, ms(2), None);
    assert_eq!(
        (run.steps.len(), &run.end, &run.window_end),
        (0, &SampleEnd::DenseIdleTail, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::DenseIdleTail));
    let (never, replayed) = run_and_replay(&world, false, ClockOp::Less, ms(0), None);
    assert_eq!(
        (&never.end, &never.window_end),
        (&SampleEnd::Complete, &None)
    );
    assert!(reproduced(&replayed, &SampleEnd::Complete));
}

/// FR-254-AC-17: the package of a unit holds no node of a clock-reading
/// claim's source key, so neither a verification plan nor an `analyze` result
/// that would name it is written; a run naming only another claim of the unit
/// is unchanged.
#[trace("TC-709", "FR-254-AC-17")]
#[test]
fn nothing_names_a_clock_reading_claim_outside_its_package() {
    let claims = format!(
        "{}{}verify Release using ev {{\n\
           check measured claim N1 method probabilistic_statistical domain M::Call;\n\
         }}\n",
        named("N1", AC_11[1].1),
        named(
            "Plain",
            "mean of (fraction holds(c.phase = 0) over [0, 4 ms]) <= 0.25"
        ),
    );
    let world = timed_world::world(&document(), PROFILES, &body(&claims));

    let refusal = fsl_package::emit_verification_plans(&world.package)
        .expect_err("a plan naming a clock-reading claim is not written");
    assert_eq!(
        (refusal.code(), refusal.cause()),
        (
            fsl_foundation::diagnostic::Code::UnsupportedConstruct,
            Some("not-yet-implemented")
        ),
        "{refusal:?}"
    );

    let workspace = Workspace::new("clock-claim-outside-package");
    let unit = String::from_utf8(world.extra.unit.clone()).expect("a UTF-8 unit");
    let snapshots: Vec<Vec<u8>> = world.documents.snapshots.values().cloned().collect();
    let run = |claim: &str| {
        let items = serde_json::json!({"items": [{"claim": claim}]});
        let request = request_over(
            &workspace,
            &unit,
            &world.documents.document,
            &snapshots,
            items,
        );
        analyze(&request).document()
    };
    let refused = run("N1");
    assert_eq!(
        (
            &refused["diagnostics"][0]["code"],
            &refused["diagnostics"][0]["cause"]
        ),
        (
            &serde_json::json!("unsupported_construct"),
            &serde_json::json!("not-yet-implemented")
        ),
        "{refused}"
    );
    assert_eq!(refused["items"], serde_json::json!([]), "{refused}");
    let other = run("Plain");
    assert_eq!(other["items"][0]["claim_name"], "Plain", "{other}");
}
