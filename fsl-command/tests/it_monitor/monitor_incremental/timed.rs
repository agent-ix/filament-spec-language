// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-643: timed observations, completeness, restart and atomic ordering.

use super::*;
use fsl_package::number::ExactRational;
use fsl_replay::spine::TimedObservation;
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_clause::spine::clause::PackageTemporalRequest;

#[path = "../../../../fsl-analyze/tests/support/timed_world.rs"]
mod timed_world;

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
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

/// FR-820-AC-3: a timed snapshot checkpoint keeps its persisted incomplete
/// report when readback recomputes the snapshot.
#[test]
#[trace("TC-2320", "FR-820-AC-3")]
fn an_exhausted_timed_snapshot_reads_back_with_its_limit() {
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
            max_window_values: 0,
            covered_positions: 0,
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
    assert!(matches!(
        advance.report.disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::WindowLimitReached {
            limit: "max_window_values",
            value: 0,
            setting: "monitor.max_window_values",
        })
    ));

    let bytes = state.to_bytes().expect("writes");
    let resumed =
        ClauseState::from_bytes(&world.package, node, &open, &bytes, &cancel).expect("reads back");
    assert_eq!(members(&resumed.report()), members(&state.report()));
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

/// FR-820-AC-3: a timed window-bound checkpoint keeps its result on readback.
#[test]
#[trace("TC-2320", "FR-820-AC-3", "FR-194-AC-1")]
fn a_timed_window_limited_snapshot_reads_back_from_its_checkpoint() {
    use fsl_replay::spine::{CarriedClauseLimits, ClauseTraceKind, OverObject};
    use fsl_replay_clause::spine::clause::ClauseOpen;

    let document = timed_world::document(&[], &[]);
    let profiles = "profile tt = \"filament.temporal.timed/v1\";\n";
    let body = "dimension Time;\n\
        unit ms : Time = rational(1, 1);\n\
        time M dense unit ms;\n\
        temporal Timed using tt over (c: M::Call) clock \"model-time\" on origin { \
            always (count over past[0 ms, 10 ms] min_count 0 <= 1) }\n";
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
    let sources = [parsed.source().clone()];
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
            max_window_values: 0,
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
        .expect("advances to the window bound");
    assert!(matches!(
        advance.report.disposition,
        spine::ClauseDisposition::Temporal(spine::TemporalVerdict::WindowLimitReached {
            limit: "max_window_values",
            value: 0,
            ..
        })
    ));

    let bytes = state.to_bytes().expect("writes");
    let resumed =
        ClauseState::from_bytes(&world.package, node, &open, &bytes, &cancel).expect("reads back");
    assert_eq!(members(&resumed.report()), members(&state.report()));
    assert_eq!(resumed.to_bytes().expect("writes again"), bytes);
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
fn timed_identity_limit_bounds_stamp_storage_and_preserves_a_settled_peer() {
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
    assert!(third.statuses[0].1.is_settled());
    assert_eq!(
        third.statuses[0].1.record().verdict,
        MonitorVerdict::Incomplete
    );
    let fsl_replay::spine::ClauseDisposition::Temporal(
        fsl_replay::spine::TemporalVerdict::ProgressLimitReached(limit),
    ) = &third.statuses[0].1.record().report().disposition
    else {
        panic!("identity limit must be explicit")
    };
    assert_eq!(limit.setting, "monitor.retained_identities");
    assert_eq!(limit.value, 2);
    assert_eq!(members(third.statuses[1].1.record().report()), frozen);
    let saved: serde_json::Value =
        serde_json::from_slice(session.checkpoint().unwrap().as_bytes()).unwrap();
    assert!(
        saved["clauses"][0]["state"].is_null(),
        "limited stamp storage is dropped"
    );
    let decided: serde_json::Value =
        serde_json::from_str(saved["clauses"][1]["decided_state"].as_str().unwrap()).unwrap();
    assert_eq!(decided["timed"]["stamps"].as_array().unwrap().len(), 2);
    let fourth = feed(&mut session, false, false, stamp(3, 1)).unwrap();
    assert_eq!(members(fourth.statuses[1].1.record().report()), frozen);
    let later: serde_json::Value =
        serde_json::from_slice(session.checkpoint().unwrap().as_bytes()).unwrap();
    assert_eq!(
        saved["clauses"], later["clauses"],
        "settled clauses hold no growing timed history"
    );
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

/// The settlement `(position, horizon)` of each step at which the first
/// clause changed and was settled, over `samples` fed one at a time.
fn breaches(
    source: &str,
    clause: &str,
    samples: &[(String, ExactRational)],
) -> Vec<(Option<u64>, MonitorStamp)> {
    let world = world_source(source);
    let mut session = world
        .open(
            &[clause],
            MonitorTraceKind::Timed,
            None,
            fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS,
        )
        .unwrap();
    let mut found = Vec::new();
    for (text, at) in samples {
        let step = session
            .step(
                MonitorObservation {
                    position: MonitorPosition::Sample(text),
                    stamp: Some(MonitorStamp::Exact(*at)),
                    order_key: None,
                    missing: &[],
                },
                &Cancel::new(),
            )
            .unwrap();
        if step.changed.iter().any(|name| name == clause) {
            if let Some(settlement) = step.statuses[0].1.settlement() {
                let reading = settlement.reading.as_ref().unwrap();
                found.push((reading.position, reading.horizon.clone()));
            }
        }
    }
    found
}

/// FR-643-AC-16: a deadline clause reports each later breach with the
/// position of the request that missed its deadline.
#[test]
#[trace("FR-643-AC-16")]
fn a_deadline_clause_reports_each_breach_at_its_request_position() {
    let steps = [
        (sample(true, false), stamp(0, 1)),
        (sample(false, false), stamp(100, 1)),
        (sample(false, false), stamp(250, 1)),
        (sample(true, false), stamp(300, 1)),
        (sample(false, false), stamp(600, 1)),
        (sample(false, false), stamp(700, 1)),
    ];
    assert_eq!(
        breaches(SOURCE, "Ack", &steps),
        vec![
            (Some(0), MonitorStamp::Exact(stamp(250, 1))),
            (Some(3), MonitorStamp::Exact(stamp(600, 1))),
        ]
    );
}

/// FR-643-AC-16: an `always holds` clause reports each violating position.
#[test]
#[trace("FR-643-AC-16")]
fn an_always_clause_reports_each_violating_position() {
    let steps: Vec<_> = [0, 0, 6, 0, 7, 0, 0]
        .iter()
        .enumerate()
        .map(|(index, calls)| (step_sample(*calls), stamp(index as i64 * 1000, 1)))
        .collect();
    let found = breaches(BOUNDED, "Bounded", &steps);
    let positions: Vec<_> = found.iter().map(|(position, _)| *position).collect();
    assert_eq!(positions, vec![Some(2), Some(4)], "{found:?}");
}

const SHAPES: &str = r#"language "ix:native" edition "1-draft";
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
"#;

/// FR-643-AC-16: an `on each` clause reports each violated activation with
/// its own position and horizon.
#[test]
#[trace("FR-643-AC-16")]
fn an_on_each_clause_reports_each_violated_activation() {
    let steps = [
        (sample(true, false), stamp(0, 1)),
        (sample(false, false), stamp(100, 1)),
        (sample(false, false), stamp(250, 1)),
        (sample(true, false), stamp(300, 1)),
        (sample(false, false), stamp(600, 1)),
    ];
    assert_eq!(
        breaches(SHAPES, "Each", &steps),
        vec![
            (Some(0), MonitorStamp::Exact(stamp(250, 1))),
            (Some(3), MonitorStamp::Exact(stamp(600, 1))),
        ]
    );
}

/// FR-643-AC-16: a bounded `always` clause reports each breach inside its
/// window and none after it.
#[test]
#[trace("FR-643-AC-16")]
fn a_bounded_always_clause_reports_each_breach_inside_its_window() {
    let steps = [
        (sample(false, false), stamp(0, 1)),
        (sample(true, false), stamp(100, 1)),
        (sample(true, false), stamp(200, 1)),
        (sample(false, false), stamp(400, 1)),
        (sample(true, false), stamp(500, 1)),
    ];
    let found = breaches(SHAPES, "Window", &steps);
    let positions: Vec<_> = found.iter().map(|(position, _)| *position).collect();
    assert_eq!(positions, vec![Some(1), Some(2)], "{found:?}");
}

/// The report members of a step's first clause.
fn first_members(step: &fsl_analyze::monitor_session::MonitorStep) -> String {
    members(step.statuses[0].1.record().report())
}

/// FR-643-AC-16: a session resumed from a checkpoint taken after a later
/// breach reports that breach's deciding prefix and then every breach the
/// uninterrupted session reports.
#[test]
#[trace("FR-643-AC-16", "FR-643-AC-4")]
fn a_checkpoint_after_a_later_breach_resumes_with_the_deciding_report() {
    let world = world_source(SOURCE);
    let limit = fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS;
    let mut session = world
        .open(&["Ack"], MonitorTraceKind::Timed, None, limit)
        .unwrap();
    let head = [
        (true, false, 0),
        (false, false, 100),
        (false, false, 250),
        (true, false, 300),
        (false, false, 600),
        (false, false, 700),
    ];
    for (req, ack, at) in head {
        feed(&mut session, req, ack, stamp(at, 1)).unwrap();
    }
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
        &limits(limit),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(resumed.checkpoint().unwrap().as_bytes(), saved.as_bytes());
    let tail = [(true, false, 800), (false, false, 1100)];
    for (req, ack, at) in tail {
        let kept = feed(&mut session, req, ack, stamp(at, 1)).unwrap();
        let again = feed(&mut resumed, req, ack, stamp(at, 1)).unwrap();
        assert_eq!(first_members(&kept), first_members(&again));
        assert_eq!(
            kept.statuses[0].1.settlement().map(|s| s.reading.clone()),
            again.statuses[0].1.settlement().map(|s| s.reading.clone())
        );
    }
}

/// FR-643-AC-16: a refused step after a breach leaves the session as it was,
/// and the next breach is still reported.
#[test]
#[trace("FR-643-AC-16", "FR-643-AC-11")]
fn a_refused_step_after_a_breach_leaves_the_rearmed_session_unchanged() {
    let world = world_source(SOURCE);
    let mut session = world
        .open(
            &["Ack"],
            MonitorTraceKind::Timed,
            None,
            fsl_analyze::monitor::DEFAULT_RETAINED_POSITIONS,
        )
        .unwrap();
    for (req, ack, at) in [(true, false, 0), (false, false, 100), (false, false, 250)] {
        feed(&mut session, req, ack, stamp(at, 1)).unwrap();
    }
    let saved = session.checkpoint().unwrap();
    assert!(feed(&mut session, true, false, stamp(10, 1)).is_err());
    assert_eq!(session.checkpoint().unwrap().as_bytes(), saved.as_bytes());
    feed(&mut session, true, false, stamp(300, 1)).unwrap();
    let step = feed(&mut session, false, false, stamp(600, 1)).unwrap();
    let reading = step.statuses[0].1.settlement().unwrap().reading.clone().unwrap();
    assert_eq!(reading.position, Some(3));
}
