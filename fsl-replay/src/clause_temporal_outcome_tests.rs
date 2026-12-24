// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole temporal monitor assertions above clause and outcome owners.
use crate::temporal_input_fixture::{
    assert_temporal_metadata, assert_undecided, finite, ghost, lasso, outcome, report, timestamped,
    Unit,
};
use filament_semantic_value::catalog::Category;
use fsl_replay_base::proof_result::SettlementBasis;
use fsl_replay_clause::spine::clause::{ClauseDisposition, ClauseRunReport};
use fsl_replay_spine::spine::TemporalVerdict;
use ix_trace_rs::trace;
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
        member_reads: Vec::new(),
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: fsl_replay_clause::spine::clause::ClauseRunUsage::default(),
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

    let violated = fsl_replay_clause::test_support::undefined_finite_kernel_report()
        .expect("the canonical finite Undefined source run succeeds");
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
        member_reads: Vec::new(),
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: fsl_replay_clause::spine::clause::ClauseRunUsage::default(),
        consequent_source_events: crate::spine::clause::ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        authenticated_temporal_selection: None,
        refused_at: None,
        ledger: None,
    }
}

pub(crate) fn item_json(clause: &str, run: &ClauseRunReport) -> serde_json::Value {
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
        &fsl_replay_clause::test_support::undefined_finite_kernel_report()
            .expect("the canonical finite Undefined source run succeeds"),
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
    // The trace's value 2 needs two integer bits; the run allows one.
    starved.accounting = filament_exact::ValueLimits {
        integer_bits: 1,
        ..crate::limits::default_value_limits()
    };
    let starved = item_json("Reaches", &report(starved));
    assert_eq!(starved["result"], "incomplete");
    assert_eq!(starved["category"], "incomplete");
    assert_eq!(starved["cause"]["kind"], "limit-reached");
    assert_eq!(starved["cause"]["bound"], "1");
    assert_eq!(starved["cause"]["setting"], "value.integer_bits");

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

    run.witness =
        crate::witness_fixture::run("AllBelow", crate::witness_fixture::Snapshot::High, "mid")
            .witness;
    let item = item_json("Bounded", &run);
    let expected = crate::witness_fixture::decisive_witness_wire();
    assert!(expected.is_object());
    assert_eq!(item["witness"], expected);
    assert_eq!(item["position"], 0);
    assert_eq!(item["counterexample"]["trace_position"], 0);
    assert_eq!(item.get("cause"), Some(&serde_json::Value::Null));

    let mut pending = report(finite(Unit::Infinite, "Reaches", &[0, 1]));
    pending.witness = run
        .witness
        .as_ref()
        .map(fsl_replay_base::test_support::FixtureCheckedCopy::fixture_copy);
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

    let undefined = fsl_replay_clause::test_support::undefined_finite_kernel_report()
        .expect("the canonical finite Undefined source run succeeds");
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

/// `Decisive`: FR-283-AC-10's `forall` over a collection, built inside
/// the atom from `c.value`, and `Plain`, an atom no quantifier decides,
/// each activated at every position under the bounded profile.
fn decisive_finite(name: &str, values: &[i64]) -> fsl_replay_spine::spine::ClauseRunRequest {
    crate::temporal_fixture::request_from_source(
        "profile t = \"filament.temporal.event-position.false-extension/v1\";\n",
        "function ints using v(xs: Sequence<Integer>[0, 3]): Sequence<Integer>[0, 3] \
                 pure { xs }\n\
                 temporal Decisive using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) \
                 { always[0,0] holds(forall(n in ints(sequence[3, c.value, 5]): n > 0)) }\n\
                 temporal Plain using t over (c: Counters::Counter) clock \"model-steps\" \
                 on each (q: Counters::Counter) { always[0,0] holds(c.value > 0) }\n",
        false,
        |labels| crate::temporal_input_fixture::finite_selection(name, labels),
        values,
    )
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
    let forall = report(decisive_finite("Decisive", &[1, 1, 0]));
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
                fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Observed(
                    observed,
                ) => observed.trace_position.index(),
                fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Model(
                    model,
                ) => model.trace_position.index(),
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

    let plain = report(decisive_finite("Plain", &[1, 1, 0]));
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

    let held = report(decisive_finite("Decisive", &[1, 1, 1]));
    assert!(matches!(outcome(&held), TemporalVerdict::Holds));
    assert!(held.decisive.is_none());
    assert!(item_json("Decisive", &held).get("decisive").is_none());

    // FR-267-AC-19: the written record holds no `decisive` anywhere.
    let written =
        fsl_replay_spine::spine::write_clause_run_result(&forall).expect("the record writes");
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
        fsl_replay_spine::spine::read_native_run_result(written.as_bytes())
            .expect("the result reads")
    else {
        panic!("a clause result");
    };
    let Some(fsl_replay_spine::spine::TemporalRecord::Violated { position, .. }) =
        record.temporal()
    else {
        panic!("a violated temporal result");
    };
    assert_eq!(*position, 2);
    let decoded_verdict = record
        .temporal()
        .and_then(|record| {
            record
                .verdict(
                    fsl_replay_base::test_support::fixture_bounds(),
                    fsl_replay_base::test_support::fixture_storage(),
                )
                .expect("bounded temporal verdict")
        })
        .expect("the violated record retains its verdict");
    assert_temporal_metadata(&decoded_verdict, outcome(&forall));
    let Some(fsl_replay_spine::spine::TemporalRecord::Violated { counterexample, .. }) =
        record.temporal()
    else {
        unreachable!("the temporal result was checked above");
    };
    assert_eq!(counterexample.trace_position(), 2);
    let fsl_replay_base::model_check::counterexample::ClauseRunCounterexample::Observed(expected) =
        forall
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

    let undefined = fsl_replay_clause::test_support::undefined_finite_kernel_report()
        .expect("the canonical finite Undefined source run succeeds");
    assert!(matches!(
        outcome(&undefined),
        TemporalVerdict::Undefined { at: 2, .. }
    ));
    assert!(undefined.decisive.is_none());
    assert!(item_json("Undefined", &undefined).get("decisive").is_none());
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
