// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-643: timed observations, completeness, restart and atomic ordering.

use super::*;
use fsl_package::number::ExactRational;
use fsl_replay::spine::TimedObservation;
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_clause::spine::clause::PackageTemporalRequest;

#[path = "../../../../fsl-analyze/tests/support/timed_world.rs"]
mod timed_world;

pub(super) const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t = "filament.temporal.timed/v1";
dimension Time;
unit ms : Time = rational(1, 1);
record Reading { req: Boolean; ack: Boolean; }
temporal Ack using t over (r: Reading) clock "plant" on origin {
    always (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))
}
temporal Bound using t over (r: Reading) clock "plant" on origin {
    always[0 ms, 300 ms] (holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack))
}
temporal Fraction using t over (r: Reading) clock "plant" on origin {
    eventually[0 ms, 0.5 ms] holds(r.ack)
}
"#;

fn stamp(n: i64, d: i64) -> ExactRational {
    ExactRational::new(n, d).expect("the test stamp is reduced with a positive denominator")
}

#[test]
#[trace("FR-643-AC-15")]
fn a_deadline_at_a_through_commit_leaves_the_timed_session_unchanged() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(&["Ack"], MonitorTraceKind::Timed, None, 2)
        .unwrap();
    feed(&mut session, true, false, stamp(0, 1)).unwrap();
    let saved = session.checkpoint().unwrap();
    let cancel = Cancel::new();
    let result = session.assert_through_with_checkpoint(stamp(250, 1), &cancel, &|| {
        cancel.cancel(filament_exact::CancelCause::Deadline)
    });
    assert!(matches!(
        result,
        Err(StageFailure::Cancelled(
            filament_exact::CancelCause::Deadline
        ))
    ));
    assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes());
    let step = session
        .assert_through(stamp(250, 1), &Cancel::new())
        .unwrap();
    assert_eq!(
        step.statuses[0].1.record().verdict,
        MonitorVerdict::Violated
    );
}

fn sample(req: bool, ack: bool) -> String {
    format!(r#"{{"req":{{"boolean":{req}}},"ack":{{"boolean":{ack}}}}}"#)
}

fn feed(
    session: &mut MonitorSession<'_>,
    req: bool,
    ack: bool,
    stamp: ExactRational,
) -> Result<fsl_analyze::monitor_session::MonitorStep, StageFailure<MonitorRefusal>> {
    let text = sample(req, ack);
    session.step(
        MonitorObservation {
            position: MonitorPosition::Sample(&text),
            stamp: Some(MonitorStamp::Exact(stamp)),
            order_key: None,
            missing: &[],
        },
        &Cancel::new(),
    )
}

fn batch(
    world: &World,
    name: &str,
    positions: &[(bool, bool, ExactRational)],
    through: Option<ExactRational>,
) -> fsl_replay_clause::spine::clause::ClauseRunReport {
    let rational = |value: ExactRational| fixture_rational(value.numerator(), value.denominator());
    let trace = TraceInput::Timed {
        prefix: positions
            .iter()
            .map(|(req, ack, stamp)| TimedObservation {
                document: spine::sample_position(&sample(*req, *ack)),
                stamp: rational(*stamp),
            })
            .collect(),
        repeat: vec![],
        period: None,
        through: through.map(rational),
        binding: None,
    };
    let authentication = spine::authenticate_emission(
        world.unit.package(),
        &world.selections,
        &world.packages,
        &SpineLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    run_package_temporal(&PackageTemporalRequest {
        bounds: Default::default(),
        package: world.unit.package(),
        packages: &world.packages,
        model_limits: ModelNormalizationLimits::default(),
        snapshots: &DocumentProvision::new(),
        observation_limits: ObservationLimits::default(),
        name,
        trace: &trace,
        over: None,
        ledger: None,
        sources: &world.sources,
        authentication: Some(authentication.temporal()),
    })
}

#[test]
#[trace("FR-643-AC-10", "FR-642-AC-6")]
fn late_ack_settles_at_the_observation_and_keeps_the_batch_report() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(&["Ack"], MonitorTraceKind::Timed, None, 2)
        .unwrap();
    let first = feed(&mut session, true, false, stamp(0, 1)).unwrap();
    assert!(!first.statuses[0].1.is_settled());
    assert_eq!(
        members(first.statuses[0].1.record().report()),
        members(&batch(&world, "Ack", &[(true, false, stamp(0, 1))], None))
    );
    let second = feed(&mut session, false, true, stamp(250, 1)).unwrap();
    let status = &second.statuses[0].1;
    assert!(status.is_settled());
    assert_eq!(status.record().verdict, MonitorVerdict::Violated);
    assert_eq!(
        members(status.record().report()),
        members(&batch(
            &world,
            "Ack",
            &[(true, false, stamp(0, 1)), (false, true, stamp(250, 1))],
            None
        ))
    );
    let reading = status.settlement().unwrap().reading.as_ref().unwrap();
    assert_eq!(reading.horizon, MonitorStamp::Exact(stamp(250, 1)));
    assert_eq!(reading.position, Some(0));
    assert_eq!(reading.through, None);
    let frozen = members(status.record().report());
    let saved = session.checkpoint().unwrap();
    let open = MonitorOpen {
        clauses: clauses(&["Ack"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &saved,
        open,
        &limits(2),
        &Cancel::new(),
    )
    .unwrap();
    let later = feed(&mut resumed, false, false, stamp(300, 1)).unwrap();
    assert_eq!(members(later.statuses[0].1.record().report()), frozen);
}

/// FR-820-AC-3: a timed snapshot state read back from its checkpoint gives the
/// report of the state that wrote it, and a cancelled advance leaves its bytes
/// unchanged. A timed clause reads no window aggregate (FR-194-AC-4 refuses one
/// over a model subject), so it has no window limit to carry.
#[test]
#[trace("TC-2320", "FR-820-AC-3")]
fn a_timed_snapshot_state_reads_back_its_report() {
    use filament_exact::CancelCause::Deadline;
    use fsl_replay::spine::{CarriedClauseLimits, ClauseTraceKind, OverObject};
    use fsl_replay_clause::spine::clause::ClauseOpen;

    let document = timed_world::document(&[], &[]);
    let profiles = "profile tt = \"filament.temporal.timed/v1\";\n";
    let body = "dimension Time;\n\
        unit ms : Time = rational(1, 1);\n\
        time M dense unit ms;\n\
        temporal Timed using tt over (c: M::Call) clock \"model-time\" on origin { \
            eventually[0 ms, 10 ms] holds(c.phase = 3) }\n";
    let world = timed_world::world(&document, profiles, body);
    let text = timed_world::unit_text(timed_world::PACKAGE, profiles, body);
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new("test", "fr-239"),
        "fr-239.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the unit parses");
    let source = parsed.source().clone();
    let sources = [source];
    let request = world.request();
    let (reference, snapshot) = world
        .documents
        .snapshots
        .iter()
        .next()
        .expect("initial snapshot is provisioned");
    let node = world
        .package
        .checked()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == "Timed")
        .expect("the timed clause is declared");
    let open = ClauseOpen {
        kind: ClauseTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        sources: &sources,
        authentication: None,
        packages: request.packages,
        over: Some(OverObject {
            population: fsl_semantics::model::key::PopulationKey::decode(timed_world::ident(
                "calls",
            )),
            key: "c".to_owned(),
        }),
        limits: CarriedClauseLimits {
            model: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        },
    };
    let cancel = Cancel::new();
    let mut state = ClauseState::open(&world.package, node, &open).expect("opens");
    let advance = state
        .advance_timed(
            AdmittedPosition {
                reference: reference.clone(),
                stamp: 0,
                order_key: None,
                absent: Vec::new(),
                value: AdmittedValue::Snapshot(snapshot),
            },
            stamp(0, 1),
            &cancel,
        )
        .expect("advances");
    assert!(
        matches!(
            advance.report.disposition,
            spine::ClauseDisposition::Temporal(_)
        ),
        "{:?}",
        advance.report.disposition
    );

    let bytes = state.to_bytes().expect("writes");
    let resumed =
        ClauseState::from_bytes(&world.package, node, &open, &bytes, &cancel).expect("reads back");
    assert_eq!(members(&resumed.report()), members(&state.report()));

    let cancelled = Cancel::new();
    cancelled.cancel(Deadline);
    let refused = state.advance_timed(
        AdmittedPosition {
            reference: reference.clone(),
            stamp: 1,
            order_key: None,
            absent: Vec::new(),
            value: AdmittedValue::Snapshot(snapshot),
        },
        stamp(20, 1),
        &cancelled,
    );
    assert!(refused.is_err(), "a cancelled advance is a refusal");
    assert_eq!(state.to_bytes().expect("writes"), bytes);
}
#[test]
#[trace("FR-643-AC-10", "FR-643-AC-4")]
fn through_decides_a_deadline_and_resumes_with_the_same_counted_call() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(&["Ack"], MonitorTraceKind::Timed, None, 1)
        .unwrap();
    feed(&mut session, true, false, stamp(0, 1)).unwrap();
    session
        .assert_through(stamp(100, 1), &Cancel::new())
        .unwrap();
    let saved = session.checkpoint().unwrap();
    let open = MonitorOpen {
        clauses: clauses(&["Ack"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &saved,
        open,
        &limits(1),
        &Cancel::new(),
    )
    .unwrap();
    let original = session
        .assert_through(stamp(250, 1), &Cancel::new())
        .unwrap();
    let restored = resumed
        .assert_through(stamp(250, 1), &Cancel::new())
        .unwrap();
    assert_eq!(
        members(original.statuses[0].1.record().report()),
        members(restored.statuses[0].1.record().report())
    );
    assert_eq!(
        original.statuses[0].1.settlement(),
        restored.statuses[0].1.settlement()
    );
    let settlement = original.statuses[0].1.settlement().unwrap();
    assert_eq!(settlement.step, 3);
    assert_eq!(
        settlement.reading.as_ref().unwrap().through,
        Some(stamp(250, 1))
    );
    assert_eq!(
        original.statuses[0].1.record().verdict,
        MonitorVerdict::Violated
    );
}

#[test]
#[trace("FR-643-AC-4", "FR-643-AC-10")]
fn through_decided_checkpoint_keeps_its_original_reading() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(&["Ack"], MonitorTraceKind::Timed, None, 1)
        .unwrap();
    feed(&mut session, true, false, stamp(0, 1)).unwrap();
    let step = session
        .assert_through(stamp(250, 1), &Cancel::new())
        .unwrap();
    let settlement = step.statuses[0].1.settlement().unwrap().clone();
    let reading = settlement.reading.as_ref().unwrap();
    assert_eq!(settlement.step, 2);
    assert_eq!(reading.horizon, MonitorStamp::Exact(stamp(250, 1)));
    assert_eq!(reading.through, Some(stamp(250, 1)));
    let saved = session.checkpoint().unwrap();
    let open = || MonitorOpen {
        clauses: clauses(&["Ack"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let restored = MonitorSession::resume(
        world.unit.package(),
        &saved,
        open(),
        &limits(1),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(restored.checkpoint().unwrap(), saved);
    let mut altered: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    altered["clauses"][0]["reading"]
        .as_object_mut()
        .unwrap()
        .remove("through");
    altered["clauses"][0]["reading"]["horizon"] = serde_json::json!("0");
    let invalid = MonitorState::from_bytes(serde_json::to_vec(&altered).unwrap());
    assert!(matches!(
        MonitorSession::resume(
            world.unit.package(),
            &invalid,
            open(),
            &limits(1),
            &Cancel::new(),
        ),
        Err(StageFailure::Refused(MonitorRefusal::State { .. }))
    ));
    feed(&mut session, false, false, stamp(301, 1)).unwrap();
    let later = session.checkpoint().unwrap();
    let mut restored = MonitorSession::resume(
        world.unit.package(),
        &later,
        open(),
        &limits(1),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(restored.checkpoint().unwrap(), later);
    let continued = feed(&mut restored, false, false, stamp(302, 1)).unwrap();
    assert_eq!(continued.statuses[0].1.settlement(), Some(&settlement));
    assert_eq!(
        continued.statuses[0].1.record().verdict,
        MonitorVerdict::Violated
    );
}

#[test]
#[trace("FR-643-AC-10", "FR-642-AC-4")]
fn timed_success_waits_for_finish_and_exact_fractional_stamps_are_retained() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(&["Ack", "Bound"], MonitorTraceKind::Timed, None, 1)
        .unwrap();
    feed(&mut session, true, false, stamp(0, 1)).unwrap();
    feed(&mut session, false, true, stamp(150, 1)).unwrap();
    let complete = session
        .assert_through(stamp(500, 1), &Cancel::new())
        .unwrap();
    assert!(complete
        .statuses
        .iter()
        .all(|(_, status)| !status.is_settled()));
    let outcome = session.finish(&Cancel::new()).unwrap();
    assert_eq!(outcome.records[0].verdict, MonitorVerdict::Pending);
    assert_eq!(outcome.records[1].verdict, MonitorVerdict::Tested);
    let mut fraction = world
        .open(&["Fraction"], MonitorTraceKind::Timed, None, 1)
        .unwrap();
    feed(&mut fraction, false, false, stamp(0, 1)).unwrap();
    let seen = feed(&mut fraction, false, true, stamp(1, 3)).unwrap();
    assert!(!seen.statuses[0].1.is_settled());
    assert_eq!(seen.statuses[0].1.record().verdict, MonitorVerdict::Tested);
    assert_eq!(
        fraction.finish(&Cancel::new()).unwrap().records[0].verdict,
        MonitorVerdict::Tested
    );
}

fn reason(failure: StageFailure<MonitorRefusal>) -> String {
    let StageFailure::Refused(MonitorRefusal::Trace(refusal)) = failure else {
        panic!("expected timed refusal")
    };
    assert!(
        refusal.locus.is_some(),
        "the original clause locus is retained"
    );
    refusal.reason.to_owned()
}

#[test]
#[trace("FR-643-AC-10", "FR-643-AC-4")]
fn decreasing_stamps_and_completeness_refuse_atomically() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(&["Ack"], MonitorTraceKind::Timed, None, 1)
        .unwrap();
    feed(&mut session, true, false, stamp(0, 1)).unwrap();
    feed(&mut session, false, true, stamp(150, 1)).unwrap();
    let before = session.checkpoint().unwrap();
    assert_eq!(
        reason(
            session
                .assert_through(stamp(100, 1), &Cancel::new())
                .unwrap_err()
        ),
        "timed-through-before-last-stamp"
    );
    assert_eq!(session.checkpoint().unwrap(), before);
    session
        .assert_through(stamp(300, 1), &Cancel::new())
        .unwrap();
    let before = session.checkpoint().unwrap();
    assert_eq!(
        reason(
            session
                .assert_through(stamp(250, 1), &Cancel::new())
                .unwrap_err()
        ),
        "timed-stamps-decrease"
    );
    for time in [260, 300] {
        assert_eq!(
            reason(feed(&mut session, false, true, stamp(time, 1)).unwrap_err()),
            "timed-stamps-decrease"
        );
        assert_eq!(session.checkpoint().unwrap(), before);
    }
    feed(&mut session, false, true, stamp(301, 1)).unwrap();
    assert_eq!(session.observations_seen(), 3);
    let saved = session.checkpoint().unwrap();
    let open = MonitorOpen {
        clauses: clauses(&["Ack"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &saved,
        open,
        &limits(1),
        &Cancel::new(),
    )
    .unwrap();
    let original = feed(&mut session, false, false, stamp(301, 1)).unwrap();
    let restored = feed(&mut resumed, false, false, stamp(301, 1)).unwrap();
    assert_eq!(
        members(original.statuses[0].1.record().report()),
        members(restored.statuses[0].1.record().report())
    );
    let finite_world = super::world();
    let mut finite = finite_world
        .open(&["Reaches"], MonitorTraceKind::Finite, None, 1)
        .unwrap();
    assert!(matches!(
        finite.assert_through(stamp(1, 1), &Cancel::new()),
        Err(StageFailure::Refused(MonitorRefusal::Observation {
            member: "through",
            cause: "invalid-request"
        }))
    ));
}

#[test]
#[trace("FR-643-AC-4")]
fn timed_checkpoint_rejects_missing_or_inconsistent_metadata() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(&["Ack"], MonitorTraceKind::Timed, None, 1)
        .unwrap();
    feed(&mut session, true, false, stamp(0, 1)).unwrap();
    let saved = session.checkpoint().unwrap();
    let original: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    let open = || MonitorOpen {
        clauses: clauses(&["Ack"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let restored = MonitorSession::resume(
        world.unit.package(),
        &saved,
        open(),
        &limits(1),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(restored.checkpoint().unwrap(), saved);
    for altered in [
        {
            let mut v = original.clone();
            v["timed"] = serde_json::json!([v["timed"]["newest"], v["timed"]["through"]]);
            v
        },
        {
            let mut v = original.clone();
            let mut clause: serde_json::Value =
                serde_json::from_str(v["clauses"][0]["state"].as_str().unwrap()).unwrap();
            clause["timed"] =
                serde_json::json!([clause["timed"]["stamps"], clause["timed"]["through"]]);
            v["clauses"][0]["state"] = serde_json::json!(serde_json::to_string(&clause).unwrap());
            v
        },
        {
            let mut v = original.clone();
            v.as_object_mut().unwrap().remove("timed");
            v
        },
        {
            let mut v = original.clone();
            v["timed"]["newest"] = serde_json::Value::Null;
            v
        },
        {
            let mut v = original.clone();
            v["timed"]["extra"] = serde_json::json!(1);
            v
        },
        {
            let mut v = original.clone();
            v["timed"].as_object_mut().unwrap().remove("through");
            v
        },
        {
            let mut v = original.clone();
            v["timed"]["newest"] = serde_json::to_value(stamp(1, 1)).unwrap();
            v
        },
        {
            let mut v = original.clone();
            v["timed"]["newest"] =
                serde_json::json!({"kind": "rational", "numerator": "2", "denominator": "2"});
            v
        },
    ] {
        let state = MonitorState::from_bytes(serde_json::to_vec(&altered).unwrap());
        assert!(matches!(
            MonitorSession::resume(
                world.unit.package(),
                &state,
                open(),
                &limits(1),
                &Cancel::new()
            ),
            Err(StageFailure::Refused(MonitorRefusal::State { .. }))
        ));
    }
    assert_eq!(session.checkpoint().unwrap(), saved);

    let finite_world = super::world();
    let mut finite = finite_world
        .open(&["Reaches"], MonitorTraceKind::Finite, None, 1)
        .unwrap();
    let level = super::text(2);
    finite.step(super::sample(&level), &Cancel::new()).unwrap();
    let valid = finite.checkpoint().unwrap();
    let original: serde_json::Value = serde_json::from_slice(valid.as_bytes()).unwrap();
    let open = || MonitorOpen {
        clauses: clauses(&["Reaches"]),
        kind: MonitorTraceKind::Finite,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &finite_world.packages,
        sources: &finite_world.sources,
        temporal_selections: &finite_world.selections,
    };
    let restored = MonitorSession::resume(
        finite_world.unit.package(),
        &valid,
        open(),
        &limits(1),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(
        restored.finish(&Cancel::new()).unwrap().records[0].verdict,
        MonitorVerdict::Tested
    );
    for altered in [
        {
            let mut v = original.clone();
            v["clauses"][0]["reading"]["horizon"] = serde_json::json!("0");
            v
        },
        {
            let mut v = original.clone();
            v["clauses"][0]["reading"]["through"] = serde_json::Value::Null;
            v
        },
        {
            let mut v = original.clone();
            v["clauses"][0]["reading"]["through"] = serde_json::json!("1/3");
            v
        },
    ] {
        let invalid = MonitorState::from_bytes(serde_json::to_vec(&altered).unwrap());
        assert!(matches!(
            MonitorSession::resume(
                finite_world.unit.package(),
                &invalid,
                open(),
                &limits(1),
                &Cancel::new()
            ),
            Err(StageFailure::Refused(MonitorRefusal::State { .. }))
        ));
    }
}

#[test]
#[trace("FR-643-AC-11", "FR-643-AC-10")]
fn timed_identity_window_bounds_stamp_storage_and_preserves_a_settled_peer() {
    let world = world_source(SOURCE);
    let mut bound = limits(0);
    bound.retained_identities = 2;
    let mut session = MonitorSession::open(
        world.unit.package(),
        MonitorOpen {
            clauses: clauses(&["Ack", "Fraction"]),
            kind: MonitorTraceKind::Timed,
            lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
            binding: None,
            cover: None,
            ledger: None,
            packages: &world.packages,
            sources: &world.sources,
            temporal_selections: &world.selections,
        },
        &bound,
        &Cancel::new(),
    )
    .unwrap();
    let first = feed(&mut session, false, false, stamp(0, 1)).unwrap();
    assert!(first
        .statuses
        .iter()
        .all(|(_, status)| !status.is_settled()));
    let second = feed(&mut session, false, false, stamp(1, 1)).unwrap();
    assert!(
        !second.statuses[0].1.is_settled(),
        "read letters retain no sample values"
    );
    assert_eq!(
        second.statuses[1].1.record().verdict,
        MonitorVerdict::Violated
    );
    assert!(second.statuses[1].1.is_settled());
    let frozen = members(second.statuses[1].1.record().report());
    let third = feed(&mut session, false, false, stamp(2, 1)).unwrap();
    assert!(!third.statuses[0].1.is_settled());
    assert_eq!(third.statuses[0].1.record().verdict, MonitorVerdict::Pending);
    assert_eq!(members(third.statuses[1].1.record().report()), frozen);
    let saved: serde_json::Value =
        serde_json::from_slice(session.checkpoint().unwrap().as_bytes()).unwrap();
    let active: serde_json::Value =
        serde_json::from_str(saved["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(active["identity_window"]["base"], 1);
    assert_eq!(active["timed"]["stamps"].as_array().unwrap().len(), 2);
    let decided: serde_json::Value =
        serde_json::from_str(saved["clauses"][1]["decided_state"].as_str().unwrap()).unwrap();
    assert_eq!(decided["timed"]["stamps"].as_array().unwrap().len(), 2);
    let fourth = feed(&mut session, false, false, stamp(3, 1)).unwrap();
    assert!(!fourth.statuses[0].1.is_settled());
    assert_eq!(members(fourth.statuses[1].1.record().report()), frozen);
    let later: serde_json::Value =
        serde_json::from_slice(session.checkpoint().unwrap().as_bytes()).unwrap();
    assert_eq!(saved["clauses"][1], later["clauses"][1]);
    let active: serde_json::Value =
        serde_json::from_str(later["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(active["identity_window"]["base"], 2);
    assert_eq!(active["timed"]["stamps"].as_array().unwrap().len(), 2);
}

const BOUNDED: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t = "filament.temporal.timed/v1";
dimension Time;
unit ms : Time = rational(1, 1);
record Step { open_calls: Int[0, 100000]; started: Boolean; }
temporal Bounded using t over (s: Step) clock "wall" on origin {
    always holds(s.open_calls <= 5)
}
"#;

#[test]
#[trace("FR-643-AC-11", "FR-820-AC-8")]
fn timed_origin_capture_outlives_the_original_sample_and_stamp() {
    let source = BOUNDED.replace(
        "always holds(s.open_calls <= 5)",
        "capture start: Int[0,100000] = s.open_calls; always holds(s.open_calls >= start)",
    );
    let world = world_source(&source);
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 4, ..limits(2) };
    let request = || MonitorOpen {
        clauses: clauses(&["Bounded"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    let step = |session: &mut MonitorSession<'_>, at, calls| {
        session.step(MonitorObservation {
            position: MonitorPosition::Sample(&step_sample(calls)),
            stamp: Some(MonitorStamp::Exact(stamp(at, 1))),
            order_key: None,
            missing: &[],
        }, &cancel).unwrap_or_else(|failure| panic!("position {at}: {failure:?}"))
    };
    for at in 0..40 {
        let item = step(&mut session, at, if at == 0 { 3 } else { 5 });
        assert!(!item.statuses[0].1.is_settled(), "{at}: {:?}", item.statuses[0].1);
    }
    let saved = session.checkpoint().unwrap();
    let wire: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    let active: serde_json::Value =
        serde_json::from_str(wire["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(active["identity_window"]["base"], 36);
    assert_eq!(active["timed"]["stamps"].as_array().unwrap().len(), 4);
    session = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel).unwrap();
    assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes());
    for (at, calls, expected) in [(40, 4, None), (41, 2, Some(41)), (42, 5, None), (43, 1, Some(43))] {
        let result = step(&mut session, at, calls);
        let breach = result.statuses.iter().find(|(name, status)| {
            result.changed.contains(name) && status.record().category.exit_code() == 10
        }).map(|(_, status)| status.settlement().unwrap().reading.as_ref().unwrap().position.unwrap());
        assert_eq!(breach, expected);
    }
}

#[test]
#[trace("FR-643-AC-19", "FR-820-AC-8")]
fn undefined_timed_origin_capture_settles_once_and_releases_the_reader() {
    let source = dividing("capture start: Integer = k(r.level); always holds(r.level >= start)")
        .replace("on each (q: Reading) when (q.go)", "on origin");
    let world = world_source_mode(&source, Some(CheckMode::Kernel));
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 4, ..limits(3) };
    let request = || MonitorOpen {
        clauses: clauses(&["Divides"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    let observe = |session: &mut MonitorSession<'_>, at, level| {
        let record = format!(r#"{{"level":{{"integer":"{level}"}},"go":{{"boolean":true}}}}"#);
        session.step(MonitorObservation {
            position: MonitorPosition::Sample(&record),
            stamp: Some(MonitorStamp::Exact(stamp(at, 1))),
            order_key: None,
            missing: &[],
        }, &cancel).unwrap()
    };
    let first = observe(&mut session, 0, 0);
    let status = &first.statuses[0].1;
    assert_eq!(status.record().verdict, MonitorVerdict::Undefined);
    assert_eq!(status.settlement().unwrap().reading.as_ref().unwrap().position, Some(0));
    let saved = session.checkpoint().unwrap();
    let mut resumed = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel).unwrap();
    assert_eq!(resumed.checkpoint().unwrap().as_bytes(), saved.as_bytes());
    for monitor in [&mut session, &mut resumed] {
        for at in 1..=12 {
            let step = observe(monitor, at, 1);
            assert!(step.changed.is_empty(), "published the origin again at {at}");
        }
        let checkpoint = monitor.checkpoint().unwrap();
        let wire: serde_json::Value = serde_json::from_slice(checkpoint.as_bytes()).unwrap();
        assert!(wire["clauses"][0]["state"].is_null());
        assert_eq!(wire["clauses"][0]["counts"]["breaches"], 1);
        assert_eq!(wire["clauses"][0]["counts"]["breaches_complete"], true);
    }
}

#[test]
#[trace("FR-643-AC-19", "FR-820-AC-8")]
fn timed_undefined_checkpoint_recovers_the_older_activation_capture() {
    let source = dividing(
        "capture start: Int[0,9] = q.level; always[0 ms,2 ms] holds(k(start + 1 - r.level) >= 0)",
    );
    let world = world_source_mode(&source, Some(CheckMode::Kernel));
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 4, ..limits(3) };
    let request = || MonitorOpen {
        clauses: clauses(&["Divides"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut original = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    for (at, level) in [(0, 0), (1, 1)] {
        let sample = format!(r#"{{"level":{{"integer":"{level}"}},"go":{{"boolean":true}}}}"#);
        let step = original.step(MonitorObservation {
            position: MonitorPosition::Sample(&sample),
            stamp: Some(MonitorStamp::Exact(stamp(at, 1))),
            order_key: None,
            missing: &[],
        }, &cancel).unwrap();
        if at == 1 {
            assert_eq!(step.statuses[0].1.record().verdict, MonitorVerdict::Undefined);
        }
    }
    let saved = original.checkpoint().unwrap();
    let resumed = MonitorSession::resume(world.unit.package(), &saved, request(), &limits, &cancel).unwrap();
    assert_eq!(resumed.checkpoint().unwrap().as_bytes(), saved.as_bytes());
    let before = original.finish(&cancel).unwrap();
    let after = resumed.finish(&cancel).unwrap();
    assert_eq!(members(before.records[0].report()), members(after.records[0].report()));
}

#[test]
#[trace("FR-643-AC-11", "FR-820-AC-8")]
fn timed_completed_captures_release_stamps_and_values_before_settlement() {
    let world = world_source(&format!(
        "{SOURCE}\n\
         temporal Capture using t over (r: Reading) clock \"plant\"\n\
         on each (q: Reading) when (q.req) {{\n\
            capture needs_ack: Boolean = q.req;\n\
            eventually[0 ms, 200 ms] holds(r.ack = needs_ack)\n\
         }}"
    ));
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 4, ..limits(3) };
    let request = || MonitorOpen {
        clauses: clauses(&["Capture"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    };
    let mut session = MonitorSession::open(world.unit.package(), request(), &limits, &cancel).unwrap();
    for at in 0..60 {
        let step = feed(&mut session, at % 3 == 0, at % 3 == 1, stamp(at * 100, 1)).unwrap();
        assert!(!step.statuses[0].1.is_settled(), "at {at}");
    }
    let state = session.checkpoint().unwrap();
    let saved: serde_json::Value = serde_json::from_slice(state.as_bytes()).unwrap();
    let active: serde_json::Value =
        serde_json::from_str(saved["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(active["identity_window"]["base"], 56);
    assert_eq!(active["timed"]["stamps"].as_array().unwrap().len(), 4);
    assert!(active["texts"].as_array().unwrap().is_empty());
    session = MonitorSession::resume(world.unit.package(), &state, request(), &limits, &cancel).unwrap();
    assert_eq!(session.checkpoint().unwrap().as_bytes(), state.as_bytes());
    for (at, req) in [(60, true), (61, false), (62, false), (63, false)] {
        let step = feed(&mut session, req, false, stamp(at * 100, 1)).unwrap();
        if at == 63 {
            let status = &step.statuses[0].1;
            assert_eq!(status.record().category.exit_code(), 10, "{status:?}");
            assert_eq!(status.settlement().unwrap().reading.as_ref().unwrap().position, Some(60));
        }
    }
}

fn step_sample(open_calls: u32) -> String {
    format!(
        r#"{{"open_calls":{{"integer":"{open_calls}"}},"started":{{"boolean":{}}}}}"#,
        open_calls > 0
    )
}

/// FR-820-AC-5: a timed clause with bounded state reads 2,000 observations
/// one at a time under the default limits and stays pending.
#[test]
#[trace("FR-820-AC-5", "FR-643-AC-10")]
fn a_bounded_timed_session_reads_two_thousand_observations() {
    let world = world_source(BOUNDED);
    let mut session = world
        .open(
            &["Bounded"],
            MonitorTraceKind::Timed,
            None,
            fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS,
        )
        .unwrap();
    for index in 0..2000_u32 {
        let text = step_sample(index % 2);
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Sample(&text),
                    stamp: Some(MonitorStamp::Exact(stamp(i64::from(index) * 1000, 1))),
                    order_key: None,
                    missing: &[],
                },
                &Cancel::new(),
            )
            .unwrap();
        assert!(!step.statuses[0].1.is_settled(), "observation {index}");
    }
}

/// The time the last `tail` of `count` observations of `source`'s `clause` take.
fn tail_time(source: &str, clause: &str, count: u32, tail: u32) -> std::time::Duration {
    let world = world_source(source);
    let mut session = world
        .open(
            &[clause],
            MonitorTraceKind::Timed,
            None,
            fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS,
        )
        .unwrap();
    let mut began = std::time::Instant::now();
    for index in 0..count {
        if index + tail == count {
            began = std::time::Instant::now();
        }
        let text = step_sample(index % 2);
        session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Sample(&text),
                    stamp: Some(MonitorStamp::Exact(stamp(i64::from(index) * 1000, 1))),
                    order_key: None,
                    missing: &[],
                },
                &Cancel::new(),
            )
            .unwrap();
    }
    began.elapsed()
}

/// FR-820-AC-5: a step costs the same however many records came before it:
/// the last 500 steps of a 4,000-record stream take under 1.6 times the last
/// 500 of a 1,000-record stream (FR-820 "Timed values").
#[test]
#[trace("FR-820-AC-5")]
fn a_timed_step_costs_the_same_after_four_thousand_records_as_after_one_thousand() {
    // The faster of two runs of each, so a busy host does not decide it.
    let best = |count| {
        (0..2)
            .map(|_| tail_time(BOUNDED, "Bounded", count, 500))
            .min()
            .unwrap_or_default()
    };
    let (short, long) = (best(1000), best(4000));
    assert!(
        long.as_secs_f64() < short.as_secs_f64() * 1.6,
        "1,000 records: {short:?}, 4,000 records: {long:?}"
    );
}

/// An `on each` rule whose atom divides by zero where `level` is 2.
fn dividing(body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.timed/v1\";\n\
         dimension Time;\n\
         unit ms : Time = rational(1, 1);\n\
         record Reading {{ level: Int[0, 9]; go: Boolean; }}\n\
         function k using v(x: Integer): Integer pure {{ 3 mod x }}\n\
         temporal Divides using t over (r: Reading) clock \"plant\" \
         on each (q: Reading) when (q.go) {{ {body} }}\n"
    )
}

/// FR-642-AC-8: an atom with no value decides an `on each` clause at the first
/// position that reaches it, at an activation's own position as at any other,
/// and not where the stamp alone has already decided the activation; `run`, a
/// session, its `finish` and a resumed session agree.
#[test]
#[trace("FR-642-AC-8")]
fn an_undefined_atom_decides_only_where_it_is_read() {
    type Rows<'a> = &'a [(u8, bool, i64)];
    let always = "always[0 ms, 2 ms] holds(k(2 - r.level) >= 0)";
    let eventually = "eventually[0 ms, 2 ms] holds(k(2 - r.level) >= 5)";
    let cases: [(&str, Rows<'_>, u8, bool); 5] = [
        (always, &[(2, true, 0)], 10, true),
        (always, &[(0, false, 0), (2, true, 1)], 10, true),
        (always, &[(0, true, 0), (2, false, 1)], 10, true),
        (always, &[(0, true, 0), (0, false, 1), (2, false, 5)], 0, false),
        (eventually, &[(0, true, 0), (0, false, 1), (2, false, 5)], 10, false),
    ];
    let level = |level: u8, go: bool| {
        format!(r#"{{"level":{{"integer":"{level}"}},"go":{{"boolean":{go}}}}}"#)
    };
    for (body, rows, exit, undefined) in cases {
        let world = world_source_mode(&dividing(body), Some(CheckMode::Kernel));
        let step = |session: &mut MonitorSession<'_>, (value, go, at): (u8, bool, i64)| {
            let text = level(value, go);
            session
                .step(
                    MonitorObservation {
                        position: MonitorPosition::Sample(&text),
                        stamp: Some(MonitorStamp::Exact(stamp(at, 1))),
                        order_key: None,
                        missing: &[],
                    },
                    &Cancel::new(),
                )
                .unwrap();
        };
        let finished = |session: MonitorSession<'_>| {
            let outcome = session.finish(&Cancel::new()).unwrap();
            let record = &outcome.records[0];
            (
                record.report().disposition.exit_code(),
                record.verdict == MonitorVerdict::Undefined,
            )
        };
        let open = || {
            world
                .open(&["Divides"], MonitorTraceKind::Timed, None, 8)
                .unwrap()
        };

        let trace = TraceInput::Timed {
            prefix: rows
                .iter()
                .map(|(value, go, at)| TimedObservation {
                    document: spine::sample_position(&level(*value, *go)),
                    stamp: fixture_rational(*at, 1),
                })
                .collect(),
            repeat: vec![],
            period: None,
            through: None,
            binding: None,
        };
        let authentication = spine::authenticate_emission(
            world.unit.package(),
            &world.selections,
            &world.packages,
            &SpineLimits::default(),
            &Cancel::new(),
        )
        .unwrap();
        let report = run_package_temporal(&PackageTemporalRequest {
            bounds: Default::default(),
            package: world.unit.package(),
            packages: &world.packages,
            model_limits: ModelNormalizationLimits::default(),
            snapshots: &DocumentProvision::new(),
            observation_limits: ObservationLimits::default(),
            name: "Divides",
            trace: &trace,
            over: None,
            ledger: None,
            sources: &world.sources,
            authentication: Some(authentication.temporal()),
        });
        assert_eq!(
            report.disposition.exit_code(),
            exit,
            "{body} {rows:?}: {:?}",
            report.disposition
        );

        let mut session = open();
        for row in rows {
            step(&mut session, *row);
        }
        assert_eq!(finished(session), (exit, undefined), "{body} {rows:?}");

        let (last, first) = rows.split_last().expect("a row");
        let mut session = open();
        for row in first {
            step(&mut session, *row);
        }
        let saved = session.checkpoint().unwrap();
        let mut resumed = MonitorSession::resume(
            world.unit.package(),
            &saved,
            MonitorOpen {
                clauses: clauses(&["Divides"]),
                kind: MonitorTraceKind::Timed,
                lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
                binding: None,
                cover: None,
                ledger: None,
                packages: &world.packages,
                sources: &world.sources,
                temporal_selections: &world.selections,
            },
            &limits(8),
            &Cancel::new(),
        )
        .unwrap();
        step(&mut resumed, *last);
        assert_eq!(finished(resumed), (exit, undefined), "{body} {rows:?}");
    }
}

const BREACHES: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t = "filament.temporal.timed/v1";
dimension Time;
unit ms : Time = rational(1, 1);
record Reading { req: Boolean; ack: Boolean; }
temporal Each using t over (r: Reading) clock "plant" on each (x: Reading) {
    holds(r.req) implies eventually[0 ms, 200 ms] holds(r.ack)
}
temporal Window using t over (r: Reading) clock "plant" on origin {
    always[0 ms, 300 ms] holds(r.req = false)
}
temporal Mixed using t over (r: Reading) clock "plant" on origin {
    always ((holds(r.req) implies eventually[0 ms, 500 ms] holds(r.ack))
        and holds(r.req or r.ack))
}
"#;

/// A status a step reports as changed: its record, position and horizon, or
/// `None` for a limit.
type Reported = (usize, Option<(u64, ExactRational)>);

fn reading(status: &fsl_analyze::monitor_session::ClauseStatus) -> Option<(u64, ExactRational)> {
    let reading = status.settlement()?.reading.as_ref()?;
    match &reading.horizon {
        MonitorStamp::Exact(horizon) => Some((reading.position?, *horizon)),
        MonitorStamp::Tick(_) => None,
    }
}

/// Every settled status `step` names as changed.
fn reported(record: usize, step: &fsl_analyze::monitor_session::MonitorStep) -> Vec<Reported> {
    step.statuses
        .iter()
        .filter(|(name, status)| step.changed.contains(name) && status.is_settled())
        .map(|(_, status)| (record, reading(status)))
        .collect()
}

/// Every breach the one `clause` of `source` reports over `rows`, one sample
/// and stamp each. The settled report and the outcome stay the first breach's.
fn breaches(source: &str, clause: &str, rows: &[(String, i64)]) -> Vec<Reported> {
    let world = world_source_mode(source, Some(CheckMode::Kernel));
    let limit = fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS;
    let mut session = world
        .open(&[clause], MonitorTraceKind::Timed, None, limit)
        .unwrap();
    let mut found = Vec::new();
    let mut settled = None;
    for (record, (text, at)) in rows.iter().enumerate() {
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Sample(text),
                    stamp: Some(MonitorStamp::Exact(stamp(*at, 1))),
                    order_key: None,
                    missing: &[],
                },
                &Cancel::new(),
            )
            .unwrap();
        found.extend(reported(record, &step));
        let first = &step.statuses[0].1;
        if settled.is_none() && first.is_settled() {
            settled = Some((
                members(first.record().report()),
                first.settlement().cloned(),
            ));
        }
        if step.changed.is_empty() {
            if let Some((report, settlement)) = &settled {
                assert_eq!(&members(first.record().report()), report);
                assert_eq!(&first.settlement().cloned(), settlement);
            }
        }
    }
    let outcome = session.finish(&Cancel::new()).unwrap();
    if let Some((report, settlement)) = settled {
        assert_eq!(members(outcome.records[0].report()), report);
        assert_eq!(Some(outcome.settlements[0].clone()), settlement);
    }
    found
}

fn at(record: usize, position: u64, horizon: i64) -> Reported {
    (record, Some((position, stamp(horizon, 1))))
}

/// `(req, ack, stamp)` rows as samples.
fn requests(rows: &[(bool, bool, i64)]) -> Vec<(String, i64)> {
    rows.iter()
        .map(|(req, ack, at)| (sample(*req, *ack), *at))
        .collect()
}

/// FR-643-AC-18: each request that misses its deadline is one breach, at the
/// request's position, for the origin clause and the `on each` one.
#[test]
#[trace("FR-643-AC-18")]
fn each_missed_deadline_is_a_breach_of_its_own() {
    let rows = requests(&[
        (true, false, 0),
        (false, false, 100),
        (false, false, 250),
        (true, false, 300),
        (false, false, 600),
        (false, false, 700),
    ]);
    let expected = vec![at(2, 0, 250), at(4, 3, 600)];
    assert_eq!(breaches(SOURCE, "Ack", &rows), expected);
    assert_eq!(breaches(BREACHES, "Each", &rows), expected);
}

/// FR-643-AC-18: breaches one call shows are one status each, by position, in
/// the call that settles the clause and in a later one.
#[test]
#[trace("FR-643-AC-18")]
fn breaches_of_one_call_are_reported_in_position_order() {
    let rows = requests(&[
        (true, false, 0),
        (true, false, 100),
        (false, false, 500),
        (true, false, 600),
        (true, false, 700),
        (false, false, 1000),
    ]);
    let expected = vec![
        at(2, 0, 500),
        at(2, 1, 500),
        at(5, 3, 1000),
        at(5, 4, 1000),
    ];
    assert_eq!(breaches(SOURCE, "Ack", &rows), expected);
    assert_eq!(breaches(BREACHES, "Each", &rows), expected);
}

/// FR-643-AC-18: an `always` over a state predicate reports each violating
/// position, and a bounded one none past its window.
#[test]
#[trace("FR-643-AC-18")]
fn an_always_clause_reports_each_violating_position() {
    let calls: Vec<_> = (0_i64..)
        .zip([0, 0, 6, 0, 7, 8, 0])
        .map(|(index, calls)| (step_sample(calls), index * 1000))
        .collect();
    assert_eq!(
        breaches(BOUNDED, "Bounded", &calls),
        vec![at(2, 2, 2000), at(4, 4, 4000), at(5, 5, 5000)]
    );
    let rows = requests(&[
        (false, false, 0),
        (true, false, 100),
        (true, false, 200),
        (false, false, 400),
        (true, false, 500),
    ]);
    assert_eq!(
        breaches(BREACHES, "Window", &rows),
        vec![at(1, 1, 100), at(2, 2, 200)]
    );
}

/// FR-643-AC-18: a breach is reported when it is known, though the value at an
/// earlier position is not, and the earlier one is reported when it is decided.
#[test]
#[trace("FR-643-AC-18")]
fn an_undecided_position_delays_no_later_breach() {
    let rows = requests(&[
        (true, false, 0),
        (false, false, 100),
        (false, false, 200),
        (true, false, 600),
    ]);
    assert_eq!(
        breaches(BREACHES, "Mixed", &rows),
        vec![at(1, 1, 100), at(2, 2, 200), at(3, 0, 600)]
    );
}

/// FR-643-AC-18: an undefined value is one breach at its position however many
/// activations read it, and the next violation is still reported.
#[test]
#[trace("FR-643-AC-18")]
fn an_undefined_value_is_one_breach_and_reading_goes_on() {
    let level = |level: u8, at: i64| {
        let text = format!(r#"{{"level":{{"integer":"{level}"}},"go":{{"boolean":true}}}}"#);
        (text, at)
    };
    // `k(2 - level)` is 1 at level 0, 0 at level 1 and undefined at level 2.
    let source = dividing("always[0 ms, 2 ms] holds(k(2 - r.level) >= 1)");
    let rows = [
        level(0, 0),
        level(0, 1),
        level(2, 2),
        level(1, 10),
        level(0, 20),
        level(2, 30),
    ];
    assert_eq!(
        breaches(&source, "Divides", &rows),
        vec![at(2, 2, 2), at(3, 3, 10), at(5, 5, 30)]
    );
}

#[test]
#[trace("FR-643-AC-21", "FSpec-FR-114-AC-6", "FSpec-FR-114-AC-8")]
fn finite_monitor_breach_continues_after_separate_undefined_positions() {
    let source = dividing("always holds(k(2 - r.level) >= 1)")
        .replace(
            "filament.temporal.timed/v1",
            "filament.temporal.infinite-trace/v1",
        )
        .replace("on each (q: Reading) when (q.go)", "on origin");
    let world = world_source_mode(&source, Some(CheckMode::Kernel));
    let mut session = world
        .open(
            &["Divides"],
            MonitorTraceKind::Finite,
            None,
            DEFAULT_RETAINED_POSITIONS,
        )
        .unwrap();
    let cancel = Cancel::new();
    let mut positions = Vec::new();
    let mut first = None;
    for level in [1, 2, 0, 1, 2, 0] {
        let text = format!(r#"{{"level":{{"integer":"{level}"}},"go":{{"boolean":true}}}}"#);
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Sample(&text),
                    stamp: None,
                    order_key: None,
                    missing: &[],
                },
                &cancel,
            )
            .unwrap();
        let settled = &step.statuses[0].1;
        if first.is_none() {
            first = Some((
                members(settled.record().report()),
                settled.settlement().unwrap().clone(),
            ));
        } else if step.changed.is_empty() {
            let (report, settlement) = first.as_ref().unwrap();
            assert_eq!(&members(settled.record().report()), report);
            assert_eq!(settled.settlement(), Some(settlement));
        }
        for (name, status) in step
            .statuses
            .iter()
            .filter(|(name, status)| step.changed.contains(name) && status.is_settled())
        {
            assert_eq!(name, "Divides");
            let reading = status.settlement().unwrap().reading.as_ref().unwrap();
            let undefined = matches!(
                status.record().report().disposition,
                spine::ClauseDisposition::Temporal(spine::TemporalVerdict::Undefined { .. })
            );
            positions.push((reading.position.unwrap(), undefined));
        }
    }
    assert_eq!(positions, [(0, false), (1, true), (3, false), (4, true)]);
    let outcome = session.finish(&cancel).unwrap();
    let (report, settlement) = first.unwrap();
    assert_eq!(members(outcome.records[0].report()), report);
    assert_eq!(outcome.settlements[0], settlement);
}

/// The request of a session over `Ack`.
fn ack_open<'a>(world: &'a World) -> MonitorOpen<'a> {
    MonitorOpen {
        clauses: clauses(&["Ack"]),
        kind: MonitorTraceKind::Timed,
        lower_boundary: ProgressLowerBoundary::AuthoritativeOrigin,
        binding: None,
        cover: None,
        ledger: None,
        packages: &world.packages,
        sources: &world.sources,
        temporal_selections: &world.selections,
    }
}

/// FR-643-AC-19: a checkpoint taken after a later breach, one request still
/// open, resumes to the same state and reports the same later breaches.
#[test]
#[trace("FR-643-AC-19", "FR-643-AC-4")]
fn a_checkpoint_after_a_later_breach_resumes_with_its_open_requests() {
    let world = world_source(SOURCE);
    let mut session =
        MonitorSession::open(world.unit.package(), ack_open(&world), &limits(8), &Cancel::new())
            .unwrap();
    for (req, at) in [(true, 0), (false, 250), (true, 300), (true, 600)] {
        feed(&mut session, req, false, stamp(at, 1)).unwrap();
    }
    let saved = session.checkpoint().unwrap();
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &saved,
        ack_open(&world),
        &limits(8),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(resumed.checkpoint().unwrap(), saved);
    let mut found = Vec::new();
    for (record, (req, at)) in [(false, 700), (false, 900), (true, 1000), (false, 1300)]
        .into_iter()
        .enumerate()
    {
        let kept = feed(&mut session, req, false, stamp(at, 1)).unwrap();
        let again = feed(&mut resumed, req, false, stamp(at, 1)).unwrap();
        let texts = |step: &fsl_analyze::monitor_session::MonitorStep| {
            step.statuses
                .iter()
                .map(|(_, status)| members(status.record().report()))
                .collect::<Vec<_>>()
        };
        assert_eq!(texts(&kept), texts(&again));
        assert_eq!(reported(record, &kept), reported(record, &again));
        found.extend(reported(record, &kept));
    }
    assert_eq!(found, vec![at(1, 3, 900), at(3, 6, 1300)]);
    assert_eq!(
        resumed.checkpoint().unwrap(),
        session.checkpoint().unwrap()
    );
}

/// FR-643-AC-19: a refused and a cancelled step after a breach change nothing,
/// and the next breach is reported once.
#[test]
#[trace("FR-643-AC-19", "FR-643-AC-15")]
fn a_refused_or_cancelled_step_after_a_breach_changes_nothing() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(&["Ack"], MonitorTraceKind::Timed, None, 8)
        .unwrap();
    for (req, at) in [(true, 0), (false, 250), (true, 300)] {
        feed(&mut session, req, false, stamp(at, 1)).unwrap();
    }
    let saved = session.checkpoint().unwrap();
    assert!(feed(&mut session, true, false, stamp(10, 1)).is_err());
    assert_eq!(session.checkpoint().unwrap(), saved);
    // The cancel comes after the call has read the breach of the request at 300.
    let cancel = Cancel::new();
    let cancelled = session.assert_through_with_checkpoint(stamp(600, 1), &cancel, &|| {
        cancel.cancel(filament_exact::CancelCause::Deadline)
    });
    assert!(matches!(cancelled, Err(StageFailure::Cancelled(_))));
    assert_eq!(session.checkpoint().unwrap(), saved);
    let step = session
        .assert_through(stamp(600, 1), &Cancel::new())
        .unwrap();
    assert_eq!(reported(0, &step), vec![at(0, 2, 600)]);
    let after = feed(&mut session, false, false, stamp(700, 1)).unwrap();
    assert_eq!(reported(1, &after), vec![]);
}

#[test]
#[trace("FR-643-AC-19", "FSpec-FR-364-AC-30")]
fn timed_identity_window_resumes_an_older_open_activation() {
    let world = world_source(SOURCE);
    let cancel = Cancel::new();
    let limits = MonitorLimits {
        retained_identities: 4,
        ..limits(DEFAULT_RETAINED_POSITIONS)
    };
    let mut original =
        MonitorSession::open(world.unit.package(), ack_open(&world), &limits, &cancel).unwrap();
    for (req, at) in [
        (true, 0),
        (false, 100),
        (false, 250),
        (true, 300),
        (false, 350),
        (false, 400),
        (false, 450),
        (false, 480),
        (false, 500),
    ] {
        feed(&mut original, req, false, stamp(at, 1)).unwrap();
    }
    let saved = original.checkpoint().unwrap();
    let document: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    let state: serde_json::Value =
        serde_json::from_str(document["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(state["identity_window"]["base"], 3);
    assert_eq!(state["timed"]["stamps"].as_array().unwrap().len(), 6);
    let mut resumed = MonitorSession::resume(
        world.unit.package(),
        &saved,
        ack_open(&world),
        &limits,
        &cancel,
    )
    .unwrap();
    assert_eq!(resumed.checkpoint().unwrap(), saved);
    for session in [&mut original, &mut resumed] {
        let step = session.assert_through(stamp(550, 1), &cancel).unwrap();
        assert_eq!(reported(0, &step), [at(0, 3, 550)]);
        let report = published_document(step.statuses[0].1.record().report());
        let evidence = &report["disposition"]["temporal"]["counterexample"];
        assert_eq!(evidence["trace_position"], 3);
        assert_eq!(evidence["omitted_prefix"], "2");
        assert_eq!(evidence["prefix"][0]["sample"], "5");
    }
    assert_eq!(
        original.checkpoint().unwrap(),
        resumed.checkpoint().unwrap()
    );
}

/// FR-643-AC-19: a settled timed clause still reports breaches after its
/// identity window fills.
#[test]
#[trace("FR-643-AC-19", "FR-643-AC-11")]
fn a_timed_identity_window_does_not_end_breach_reading() {
    let world = world_source(SOURCE);
    let mut bound = limits(8);
    bound.retained_identities = 4;
    let mut session = MonitorSession::open(
        world.unit.package(),
        ack_open(&world),
        &bound,
        &Cancel::new(),
    )
    .unwrap();
    let mut found = Vec::new();
    for (record, (req, at)) in [
        (true, 0),
        (false, 100),
        (true, 250),
        (false, 300),
        (false, 400),
        (false, 900),
    ]
    .into_iter()
    .enumerate()
    {
        let step = feed(&mut session, req, false, stamp(at, 1)).unwrap();
        found.extend(reported(record, &step));
    }
    assert_eq!(found, vec![at(2, 0, 250), at(5, 2, 900)]);
    let saved: serde_json::Value =
        serde_json::from_slice(session.checkpoint().unwrap().as_bytes()).unwrap();
    assert!(saved["clauses"][0]["state"].is_string());
    let outcome = session.finish(&Cancel::new()).unwrap();
    assert_eq!(outcome.records[0].verdict, MonitorVerdict::Violated);
}

#[test]
#[trace("FR-643-AC-19", "FSpec-FR-114-AC-8")]
fn timed_window_forgets_a_quiet_prefix_before_the_first_breach() {
    let world = world_source(SOURCE);
    let cancel = Cancel::new();
    let limits = MonitorLimits { retained_identities: 4, ..limits(DEFAULT_RETAINED_POSITIONS) };
    let mut session = MonitorSession::open(world.unit.package(), ack_open(&world), &limits, &cancel).unwrap();
    for at in [0, 100, 200, 300, 400, 500, 600] {
        let step = feed(&mut session, false, false, stamp(at, 1)).unwrap();
        assert!(step.statuses.iter().all(|(_, status)| !status.is_settled()));
    }
    let saved = session.checkpoint().unwrap();
    let document: serde_json::Value = serde_json::from_slice(saved.as_bytes()).unwrap();
    let state: serde_json::Value = serde_json::from_str(document["clauses"][0]["state"].as_str().unwrap()).unwrap();
    assert_eq!(state["identity_window"]["base"], 3);
    assert_eq!(state["timed"]["stamps"].as_array().unwrap().len(), 4);
    session = MonitorSession::resume(world.unit.package(), &saved, ack_open(&world), &limits, &cancel).unwrap();
    assert_eq!(session.checkpoint().unwrap(), saved);
    feed(&mut session, true, false, stamp(700, 1)).unwrap();
    let step = feed(&mut session, false, false, stamp(950, 1)).unwrap();
    assert_eq!(reported(8, &step), [at(8, 7, 950)]);
    let report = published_document(step.statuses[0].1.record().report());
    let evidence = &report["disposition"]["temporal"]["counterexample"];
    assert_eq!(evidence["omitted_prefix"], "5");
    assert_eq!(evidence["prefix"][0]["sample"], "5");
    let finished = session.checkpoint().unwrap();
    let resumed = MonitorSession::resume(world.unit.package(), &finished, ack_open(&world), &limits, &cancel).unwrap();
    assert_eq!(resumed.checkpoint().unwrap(), finished);
    assert_eq!(members(resumed.finish(&cancel).unwrap().records[0].report()), members(step.statuses[0].1.record().report()));
}
