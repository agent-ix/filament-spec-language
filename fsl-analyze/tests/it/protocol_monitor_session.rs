// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-895 "Stream assessment": the carried protocol session over the genuine
//! package-route input, against the finite recording assessment of the same
//! evidence.

use filament_exact::{Cancel, CancelCause};
use fsl_analyze::protocol_analysis::monitor_session::{
    ProtocolEvent, ProtocolMonitor, ProtocolMonitorLimits, ProtocolMonitorOpen, ProtocolRecord,
};
use fsl_analyze::protocol_analysis::recording::{
    recording_assessment_package, recording_prefixes_package, RecordingAssessment, RecordingCause, RecordingVerdict,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::ModelCheckInput;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::protocol_recording::package::{flow, with_package_input};
use crate::protocol_recording::{
    compensation_attempt, complete_observations, paid_effect, paid_recording, recording,
    workflow_key,
};
use crate::protocol_system::Case;
use crate::route::TestRoot;

fn local_order() -> Value {
    json!({"Buyer": [0], "Seller": [1, 2, 3]})
}

fn open<'s, 'a>(
    input: &'s ModelCheckInput<'a>,
    name: &'s str,
    exec: &mut EvalContext<'_>,
    limits: ProtocolMonitorLimits,
) -> ProtocolMonitor<'s, 'a> {
    ProtocolMonitor::open(
        input,
        ProtocolMonitorOpen {
            protocol: name,
            execution_instance: Some(workflow_key()),
            limits,
        },
        exec,
    )
    .expect("the session opens over the package route")
}

fn observation(
    monitor: &mut ProtocolMonitor<'_, '_>,
    observation: &Value,
    correlates: Option<usize>,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<ProtocolEvent>, fsl_analyze::protocol_analysis::recording::RecordingRefusal> {
    monitor.step(ProtocolRecord::Observation {
        observation: observation.clone(),
        correlates,
    }, exec)
}

fn close(
    monitor: &mut ProtocolMonitor<'_, '_>,
    run: &Value,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<ProtocolEvent>, fsl_analyze::protocol_analysis::recording::RecordingRefusal> {
    monitor.step(ProtocolRecord::Closure {
        closure: run["closure"].clone(),
        lifecycle: None,
    }, exec)
}

fn rows(assessment: &RecordingAssessment) -> Value {
    serde_json::to_value(&assessment.obligations()).expect("rows serialize")
}

/// Every row with each witness index sent through `map`, sorted.
fn mapped_rows(assessment: &RecordingAssessment, map: &[usize]) -> Vec<String> {
    fn walk(value: &mut Value, map: &[usize]) {
        match value {
            Value::Array(items) => items.iter_mut().for_each(|item| walk(item, map)),
            Value::Object(members) => {
                for (name, member) in members.iter_mut() {
                    if name == "witness" {
                        if let Value::Array(indices) = member {
                            for index in indices.iter_mut() {
                                if let Some(at) = index.as_u64() {
                                    *index = json!(map[at as usize]);
                                }
                            }
                            indices.sort_by_key(|index| index.as_u64());
                        }
                    } else {
                        walk(member, map);
                    }
                }
            }
            _ => {}
        }
    }
    let mut rows: Vec<String> = assessment
        .obligations()
        .iter()
        .map(|row| {
            let mut value = serde_json::to_value(row).expect("row serializes");
            walk(&mut value, map);
            value.to_string()
        })
        .collect();
    rows.sort();
    rows
}

/// The rows without their witness indices, for evidence admitted in another
/// causal order than the recording's array order.
fn verdicts(assessment: &RecordingAssessment) -> Vec<(String, Option<String>, String, String)> {
    let mut rows: Vec<_> = assessment
        .obligations()
        .iter()
        .map(|row| {
            (
                row.obligation.kind.clone(),
                row.obligation.node.clone(),
                format!("{:?}", row.verdict),
                format!("{:?}", row.cause),
            )
        })
        .map(|(kind, node, verdict, cause)| (kind, node, verdict, cause))
        .collect();
    rows.sort();
    rows
}

fn flow_case() -> Case {
    Case::new(&flow(), &[0])
}

fn the_flow_stream() -> Vec<(Value, Option<usize>)> {
    complete_observations()
        .as_array()
        .expect("observations")
        .iter()
        .enumerate()
        .map(|(index, value)| (value.clone(), (index == 1).then_some(0)))
        .collect()
}

/// Trace: FR-895-AC-64.
#[test]
#[trace("FR-895-AC-64")]
fn a_causal_order_stream_agrees_with_the_finite_prefixes_and_terminal() {
    use fsl_replay::TerminalValue;
    let case = flow_case();
    let run = recording(complete_observations(), local_order(), "closed");
    with_package_input(&case, "Flow", |input, _| {
        let bytes = run.to_string();
        let prefixes = recording_prefixes_package(
            input,
            "Flow",
            bytes.as_bytes(),
            Some(&workflow_key()),
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the finite prefixes");
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
        for (index, (value, correlates)) in the_flow_stream().iter().enumerate() {
            observation(&mut monitor, value, *correlates, &mut exec).expect("admitted");
            if index + 1 < prefixes.len() {
                assert_eq!(
                    rows(&monitor.summary().assessment),
                    rows(&prefixes[index]),
                    "rows after admission {index}"
                );
            }
        }
        close(&mut monitor, &run, &mut exec).expect("closure admitted");
        let batch = recording_assessment_package(
            input,
            "Flow",
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the batch assessment");
        let summary = monitor.summary();
        assert_eq!(rows(&summary.assessment), rows(&batch));
        assert_eq!(summary.assessment.global(), batch.global());
        assert_eq!(summary.assessment.global().label, "proved");
        // No lifecycle was qualified against a native subject, so the finite item
        // publishes this same incomplete-input decline, never a proof.
        assert!(matches!(
            summary.terminal.value(),
            TerminalValue::Declined {
                cause: fsl_replay::ProofRefusalCause::IncompleteInput,
                ..
            }
        ));
    });
}

#[test]
#[trace("FR-289-AC-3")]
fn a_generic_session_with_a_supplied_requirement_monitor_never_issues_native_completion() {
    use fsl_analyze::protocol_analysis::recording::{
        ProtocolSession, RequirementRun, RequirementVerdict, SessionOpen, SessionRecord,
    };
    use std::sync::atomic::{AtomicUsize, Ordering};
    static CALLS: AtomicUsize = AtomicUsize::new(0);
    fn supplied(
        _: RequirementRun<'_, '_, '_>,
    ) -> Result<RequirementVerdict, fsl_analyze::protocol_analysis::recording::RecordingRefusal>
    {
        CALLS.fetch_add(1, Ordering::Relaxed);
        Ok(Some((RecordingVerdict::Violated, None)))
    }
    let case = requirement_case_of(
        "requires temporal AlwaysOk;\n",
        "temporal AlwaysOk using ev over (a: Ack) clock \"events\" on each (trigger: Ack) { always[0,0] holds(a.ok) }\n",
        "",
    );
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let selection = || SessionOpen {
            protocol: "Flow",
            execution_instance: Some(workflow_key()),
            workflow_bindings: None,
            compensation_limits: Default::default(),
            retained_positions: 4,
            observation_input_bytes: 1_048_576,
        };
        let mut generic = ProtocolSession::open(input, selection(), &mut exec, supplied).unwrap();
        assert!(generic.take_native_completion().is_none());
        let before = CALLS.load(Ordering::Relaxed);
        let sample = complete_observations()[0].clone();
        generic
            .step(SessionRecord::Observation {
                observation: sample.clone(),
                correlates: None,
            }, &mut exec)
            .unwrap();
        assert!(
            CALLS.load(Ordering::Relaxed) > before,
            "the supplied monitor actually ran"
        );
        assert_eq!(generic.assessment().global().label, "refuted");
        assert!(
            generic.take_native_completion().is_none(),
            "observational evaluation grants no native standing"
        );

        let mut native = ProtocolSession::open_native(input, selection(), &mut exec).unwrap();
        let original = native
            .take_native_completion()
            .expect("the fixed native open captures its actual assessment");
        assert!(
            fsl_replay::settle::protocol_analysis::settle_recording_native(original, None)
                .0
                .is_some()
        );
        native
            .step(SessionRecord::Observation {
                observation: sample,
                correlates: None,
            }, &mut exec)
            .unwrap();
        assert_ne!(
            native.assessment().global().label,
            "refuted",
            "the fixed monitor evaluates the genuine true sample"
        );
        let original = native
            .take_native_completion()
            .expect("the actual admitted native step captures once");
        let (terminal, observations) =
            fsl_replay::settle::protocol_analysis::settle_recording_native(original, None);
        assert!(!matches!(
            terminal.unwrap().value(),
            fsl_replay::TerminalValue::Refuted
        ));
        assert_eq!(
            observations.0.global().label,
            native.assessment().global().label
        );
        assert!(
            native.take_native_completion().is_none(),
            "the same admitted transition is consumed once"
        );
    });
}

/// Trace: FR-895-AC-65.
#[test]
#[trace("FR-895-AC-65")]
fn a_receive_before_its_send_is_refused_for_that_record_and_admitted_after() {
    let case = flow_case();
    // The recording lists the receive first; the stream sends the send first.
    let mut observations = complete_observations();
    observations.as_array_mut().unwrap().swap(0, 1);
    let run = json!({
        "format": "filament.protocol-recording/1", "execution_instance": workflow_key(),
        "protocol": "Flow", "observations": observations,
        "local_order": {"Buyer": [1], "Seller": [0, 2, 3]},
        "correlations": [{"send": 1, "receive": 0}],
        "closure": {"state": "closed", "premises": [
            {"kind":"execution", "node":"Flow::Done"},
            {"kind":"branch", "node":"Flow::Main::Decide::no"},
            {"kind":"branch", "node":"Flow::Main::Decide::yes"}]}
    });
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
        let [receive, send, case_yes, finish] = [0, 1, 2, 3].map(|at| &run["observations"][at]);
        let before = rows(&monitor.summary().assessment);
        let refusal =
            observation(&mut monitor, receive, Some(0), &mut exec).expect_err("the send is not admitted yet");
        assert_eq!(refusal.pointer(), Some("/correlates"));
        assert_eq!(refusal.code().cause(), "invalid-value");
        assert_eq!(rows(&monitor.summary().assessment), before);
        observation(&mut monitor, send, None, &mut exec).expect("the send");
        observation(&mut monitor, receive, Some(0), &mut exec).expect("the receive after its send");
        observation(&mut monitor, case_yes, None, &mut exec).expect("the case");
        observation(&mut monitor, finish, None, &mut exec).expect("the finish");
        close(&mut monitor, &run, &mut exec).expect("closure");
        let batch = recording_assessment_package(
            input,
            "Flow",
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the batch assessment");
        assert_eq!(
            verdicts(&monitor.summary().assessment),
            verdicts(&batch),
            "the final equality of a non-array causal order"
        );
        // The stream admitted the send first: stream index i is the recording's
        // index [1, 0, 2, 3][i]. Mapped back, every row, witness included, and
        // the global result equal the batch's.
        let summary = monitor.summary();
        assert_eq!(
            mapped_rows(&summary.assessment, &[1, 0, 2, 3]),
            mapped_rows(&batch, &[0, 1, 2, 3]),
        );
        assert_eq!(summary.assessment.global(), batch.global());
    });
}

const EVENT_PROFILE: &str =
    "profile ev = \"filament.temporal.event-position.false-extension/v1\";\n";

/// The order protocol requiring two clauses over `Ack`: `NeverRefused`, whose
/// guard is false at every recorded `Ack`, and `Refused`, violated by any
/// `Ack` whose `ok` is true.
pub(crate) fn requirement_case(extra: &str) -> Case {
    requirement_case_of(
        "requires temporal NeverRefused;\nrequires temporal Refused;\n",
        "temporal NeverRefused using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) when (not trigger.ok) { always[0,0] holds(a.ok) }\n\
         temporal Refused using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) { always[0,0] holds(not a.ok) }\n",
        extra,
    )
}

fn requirement_case_of(requires: &str, clauses: &str, extra: &str) -> Case {
    requirement_case_with("record Ack { ok: Boolean; }\n", requires, clauses, extra)
}

fn requirement_case_with(ack: &str, requires: &str, clauses: &str, extra: &str) -> Case {
    let mut case = flow_case();
    let protocol = flow().replacen(
        "run sequence Main {",
        &format!("{requires}{extra}run sequence Main {{"),
        1,
    );
    case.checked = crate::fill::package_with(
        &format!("{}{EVENT_PROFILE}", crate::fill::PROTOCOL_PROFILE),
        &format!(
            "{ack}{clauses}{}",
            protocol.replacen("record Ack { ok: Boolean; }\n", "", 1)
        ),
    );
    case
}

fn requirement_verdicts(
    assessment: &RecordingAssessment,
) -> Vec<(Option<String>, RecordingVerdict)> {
    assessment
        .obligations()
        .iter()
        .filter(|row| row.obligation.kind == "requirement")
        .map(|row| (row.obligation.node.clone(), row.verdict))
        .collect()
}

/// The source monitor rejects a timestamped clause over samples at admission.
/// Its package counterpart returns a trace-kind mismatch in the report.
#[test]
#[trace("FR-645-AC-3", "FR-895-AC-73")]
fn a_finite_recording_refuses_a_timestamped_requirement_on_both_routes() {
    let mut case = flow_case();
    let protocol = flow().replacen(
        "run sequence Main {",
        "requires temporal Seen;\nrun sequence Main {",
        1,
    );
    case.checked = crate::fill::package_with(
        &format!("{}profile t = \"filament.temporal.timestamped-event.finite-window/v1\";\n", crate::fill::PROTOCOL_PROFILE),
        &format!(
            "record Ack {{ ok: Boolean; }}\n\
             dimension Time;\n\
             unit s : Time = rational(1, 1);\n\
             unit ms : Time = rational(1, 1000) * s;\n\
             temporal Seen using t over (a: Ack) clock \"events\" on origin {{ eventually[0,5] holds(a.ok) }}\n{}",
            protocol.replacen("record Ack { ok: Boolean; }\n", "", 1)
        ),
    );
    let bytes = recording(complete_observations(), local_order(), "closed").to_string();
    let source = fsl_analyze::protocol_analysis::recording::assess_recording(
        &case.checked,
        bytes.as_bytes(),
        Some(&workflow_key()),
        None,
        &mut TestRoot::new().exec(),
    )
    .expect_err("the source monitor rejects the sample profile");
    assert_eq!(source.code().code(), "invalid_runtime_input");
    assert_eq!(source.code().cause(), "invalid-value");
    assert!(source.to_string().contains("Seen"), "{source}");
    with_package_input(&case, "Flow", |input, _| {
        let refusal = recording_assessment_package(
            input,
            "Flow",
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect_err("the package clause requires timestamps");
        assert_eq!(refusal.code(), source.code());
        let detail = refusal.to_string();
        assert!(detail.contains("Seen"), "{detail}");
        assert!(detail.contains("timestamped"), "{detail}");
        assert!(detail.contains("finite"), "{detail}");
    });
}

/// Trace: FR-895-AC-67.
#[test]
#[trace("FR-895-AC-67")]
fn requirements_assess_equally_on_the_source_and_the_package_route() {
    let case = requirement_case("");
    for (closure, wanted) in [
        ("closed", RecordingVerdict::Satisfied),
        ("open", RecordingVerdict::Pending),
    ] {
        let run = recording(complete_observations(), local_order(), closure);
        let bytes = run.to_string();
        let source = fsl_analyze::protocol_analysis::recording::assess_recording(
            &case.checked,
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &mut TestRoot::new().exec(),
        )
        .expect("the source route assesses");
        with_package_input(&case, "Flow", |input, _| {
            let package = recording_assessment_package(
                input,
                "Flow",
                bytes.as_bytes(),
                Some(&workflow_key()),
                None,
                &Default::default(),
                &mut TestRoot::new().exec(),
            )
            .expect("the package route no longer refuses a protocol with requires");
            let on_package = requirement_verdicts(&package);
            assert_eq!(on_package, requirement_verdicts(&source), "{closure}");
            assert_eq!(on_package.len(), 2);
            let never_refused = on_package
                .iter()
                .find(|(node, _)| node.as_deref() == Some("temporal:0"))
                .expect("the first requirement row");
            assert_eq!(never_refused.1, wanted);
            let refused = package.obligations().iter().find(|row| {
                row.obligation.kind == "requirement" && row.verdict == RecordingVerdict::Violated
            });
            assert!(
                refused.is_some() || closure == "open",
                "{:#?}",
                package.obligations()
            );
        });
    }
}

#[test]
#[trace("FR-895-AC-67", "FR-515-AC-7")]
fn required_temporal_shared_node_preserves_the_authored_occurrence() {
    use fsl_package::AnalysisView;

    for (requirements, expected_count) in [
        (
            "requires temporal NeverRefused;\nrequires temporal Refused;\n",
            2,
        ),
        (
            concat!(
                "requires temporal NeverRefused;\nrequires temporal NeverRefused;\n",
                "requires temporal Unselected;\nrequires temporal Refused;\n",
            ),
            3,
        ),
    ] {
        let case = requirement_case_of(
            requirements,
            "temporal Unselected using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) when (not trigger.ok) { always[0,0] holds(a.ok) }\n\
         temporal NeverRefused using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) when (not trigger.ok) { always[0,0] holds(a.ok) }\n\
         temporal Refused using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) { always[0,0] holds(not a.ok) }\n",
            "",
        );
        with_package_input(&case, "Flow", |input, _| {
            let owner = input.package_owner().expect("package owner");
            let protocol = input.evaluator.package_protocol("Flow").expect("Flow");
            let requirements = protocol.protocol.requirements();
            assert_eq!(requirements.len(), 2);
            let shared = requirements
                .iter()
                .map(|node| {
                    owner
                        .package()
                        .temporal_subject(node)
                        .expect("required node")
                })
                .find(|subject| subject.occurrences().len() == 2)
                .expect("the required clause shares an admitted node");
            assert!(shared.name_row().is_none());
            let mut names = shared
                .occurrences()
                .iter()
                .map(|occurrence| shared.name_of(occurrence).expect("occurrence name"))
                .collect::<Vec<_>>();
            names.sort_unstable();
            assert_eq!(names, ["NeverRefused", "Unselected"]);

            let results = [
                ("closed", RecordingVerdict::Satisfied),
                ("open", RecordingVerdict::Pending),
            ]
            .map(|(closure, verdict)| {
                let bytes = recording(complete_observations(), local_order(), closure).to_string();
                let source = fsl_analyze::protocol_analysis::recording::assess_recording(
                    &case.checked,
                    bytes.as_bytes(),
                    Some(&workflow_key()),
                    None,
                    &mut TestRoot::new().exec(),
                )
                .expect("the source route assesses the authored requirements");
                let rows = requirement_verdicts(&source);
                assert!(
                    rows.contains(&(Some("temporal:1".to_owned()), verdict)),
                    "{closure}: {rows:?}"
                );
                assert_eq!(rows.len(), expected_count, "{closure}: {rows:?}");
                assert_eq!(
                    rows.contains(&(Some("temporal:0".to_owned()), verdict)),
                    expected_count == 3,
                    "{closure}: {rows:?}",
                );
                assert!(
                    rows.contains(&(Some("temporal:2".to_owned()), RecordingVerdict::Violated)),
                    "{closure}: {rows:?}"
                );
                let package = recording_assessment_package(
                    input,
                    "Flow",
                    bytes.as_bytes(),
                    Some(&workflow_key()),
                    None,
                    &Default::default(),
                    &mut TestRoot::new().exec(),
                );
                eprintln!(
                    "{closure}: source {rows:?}; package {:?}",
                    package.as_ref().map(requirement_verdicts)
                );
                (source, package)
            });
            for (source, package) in results {
                let package =
                    package.expect("an admitted required node keeps its authored occurrence");
                assert_eq!(
                    serde_json::to_value(package.obligations()).expect("package rows"),
                    serde_json::to_value(source.obligations()).expect("source rows")
                );
            }
        });
    }
}

#[test]
#[trace("FSpec-FR-464-AC-30", "FR-895-AC-67")]
fn legacy_required_temporal_provenance_refuses_only_exact_assessment() {
    let case = requirement_case("");
    let bytes = recording(complete_observations(), local_order(), "closed").to_string();
    let source = fsl_analyze::protocol_analysis::recording::assess_recording(
        &case.checked,
        bytes.as_bytes(),
        Some(&workflow_key()),
        None,
        &mut TestRoot::new().exec(),
    )
    .unwrap();
    assert_eq!(requirement_verdicts(&source).len(), 2);
    crate::protocol_recording::package::with_legacy_requirement_input(&case, "Flow", |input| {
        let activation = input
            .admitted_package()
            .unwrap()
            .protocol_activation_relation();
        assert_eq!(activation.len(), 2);
        let refusal = recording_assessment_package(
            input,
            "Flow",
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect_err("assessment requires the original authored occurrence");
        assert!(refusal.is_unavailable(), "{refusal:?}");
        assert!(refusal
            .to_string()
            .contains("unavailable_protocol_requirement_provenance"));
    });
}

#[test]
#[trace("FR-895-AC-66", "FR-895-AC-71", "FSpec-FR-059-AC-16")]
fn duplicate_effect_stream_replaces_evidence_after_late_independent_first() {
    assert_duplicate_stream(
        ["z", "a"],
        [(1, [0, 1], true), (0, [2, 0], true), (1, [2, 1], true)],
    );
}

#[test]
#[trace("FR-895-AC-66", "FR-990-AC-21", "FR-644-AC-27")]
fn duplicate_effect_stream_replaces_typed_rank_without_repeating_wire_evidence() {
    assert_duplicate_stream(
        ["a", "z"],
        [(1, [0, 1], true), (2, [0, 2], true), (1, [0, 1], false)],
    );
}

fn assert_duplicate_stream([first, second]: [&str; 2], expected: [(usize, [usize; 2], bool); 3]) {
    let source = crate::protocol_compensation::pay("true").replace(
        "role w on M::Cell;",
        "role w on M::Cell; role observer on M::Cell;",
    );
    let case = Case::new(&source, &[0]);
    let mut run = paid_recording(json!([
        paid_effect(first, "operation-1"),
        paid_effect(second, "operation-1"),
        crate::protocol_recording::independent_effect("m")
    ]));
    run["local_order"] = json!({"w":[0,1],"observer":[2]});
    with_package_input(&case, "Pay", |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Pay", &mut exec, ProtocolMonitorLimits::default());
        let mut subscriber = std::collections::BTreeMap::new();
        let mut updates = Vec::new();
        for value in run["observations"].as_array().unwrap() {
            for event in observation(&mut monitor, value, None, &mut exec).expect("admitted") {
                if let ProtocolEvent::Row {
                    row,
                    settled,
                    wire_changed,
                } = event
                {
                    if row.obligation.kind == "duplicate-effect" {
                        assert!(settled);
                        assert_eq!(row.verdict, RecordingVerdict::Violated);
                        assert_eq!(row.cause, Some(RecordingCause::Duplicated));
                        let id = row.duplicate_observation().unwrap();
                        let pair: [usize; 2] =
                            row.witness.as_slice().try_into().expect("witness pair");
                        updates.push((id, pair, wire_changed));
                        subscriber.insert(id, *row);
                    }
                }
            }
        }
        assert_eq!(updates, expected);
        let finite = recording_assessment_package(
            input,
            "Pay",
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("batch");
        let duplicates: Vec<_> = finite
            .obligations()
            .iter()
            .filter(|row| row.obligation.kind == "duplicate-effect")
            .collect();
        assert_eq!(subscriber.len(), 2);
        for row in &duplicates {
            let id = row.duplicate_observation().unwrap();
            assert_eq!(&subscriber[&id], *row, "including publication rank");
        }
        let mut published: Vec<_> = subscriber.values().collect();
        published.sort_by(|left, right| {
            left.publication_key.compare(
                left.obligation.instance.as_ref(),
                left.obligation.role_instance.as_ref(),
                &right.publication_key,
                right.obligation.instance.as_ref(),
                right.obligation.role_instance.as_ref(),
            )
        });
        assert_eq!(published, duplicates);
        for (rank, row) in published.iter().enumerate() {
            assert!(matches!(row.publication_key.occurrence,
                fsl_engine_protocol::protocol_analysis::obligation_order::Occurrence::DuplicateEffect { rank: actual, .. } if actual == rank));
        }
    });
}

/// Trace: FR-895-AC-66.
#[test]
#[trace("FR-895-AC-66")]
fn a_satisfied_row_that_becomes_violated_is_provisional_then_settled() {
    let case = requirement_case_of(
        "requires temporal AlwaysOk;\n",
        "temporal AlwaysOk using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) { always[0,0] holds(a.ok) }\n",
        "",
    );
    let observations = complete_observations();
    let mut later = observations[1].clone();
    later["keys"] = json!({"message": "m-2", "delivery": "d-2"});
    later["record"] = json!({"ok": false});
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
        let requirement_events = |events: Vec<ProtocolEvent>| -> Vec<(RecordingVerdict, bool)> {
            events
                .into_iter()
                .filter_map(|event| match event {
                    ProtocolEvent::Row { row, settled, .. }
                        if row.obligation.kind == "requirement" =>
                    {
                        Some((row.verdict, settled))
                    }
                    _ => None,
                })
                .collect()
        };
        let first = requirement_events(observation(&mut monitor, &observations[0], None, &mut exec).unwrap());
        assert!(
            first
                .iter()
                .any(|(verdict, settled)| *verdict == RecordingVerdict::Satisfied && !settled),
            "{first:?}"
        );
        let second =
            requirement_events(observation(&mut monitor, &observations[1], Some(0), &mut exec).unwrap());
        assert!(
            second.is_empty(),
            "an unchanged row is not republished: {second:?}"
        );
        let third = requirement_events(observation(&mut monitor, &later, Some(0), &mut exec).unwrap());
        assert_eq!(
            third
                .iter()
                .find(|(verdict, _)| *verdict == RecordingVerdict::Violated),
            Some(&(RecordingVerdict::Violated, true)),
            "{third:?}"
        );
        let run = recording(complete_observations(), local_order(), "closed");
        let closed = close(&mut monitor, &run, &mut exec).expect("closure");
        assert!(
            closed
                .iter()
                .all(|event| matches!(event, ProtocolEvent::Row { settled: true, .. })),
            "{closed:?}"
        );
        observation(&mut monitor, &observations[2], None, &mut exec)
            .expect_err("an observation record is refused once the closure is closed");
        assert!(monitor
            .summary()
            .assessment
            .obligations()
            .iter()
            .any(|row| row.verdict == RecordingVerdict::Violated));
    });
}

/// Trace: FR-895-AC-68.
#[test]
#[trace("FR-895-AC-68")]
fn a_fired_cancel_ends_a_step_and_a_requirement_evaluation_without_a_new_row() {
    use fsl_analyze::protocol_analysis::recording::RecordingRefusal;
    let case = requirement_case("");
    let observations = complete_observations();
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
        observation(&mut monitor, &observations[0], None, &mut exec).expect("admitted");
        let before = rows(&monitor.summary().assessment);
        cancel.cancel(CancelCause::Requested);
        let refusal: RecordingRefusal =
            observation(&mut monitor, &observations[1], Some(0), &mut exec).expect_err("cancelled");
        assert!(matches!(
            refusal.native_prefix(),
            Some(fsl_replay::NativeProtocolPrefixRefusal::Stopped {
                stop: filament_exact::Stop::Cancelled { cause: CancelCause::Requested },
                ..
            })
        ));
        assert_eq!(rows(&monitor.summary().assessment), before);

        let run = recording(complete_observations(), local_order(), "closed");
        let finite = recording_assessment_package(
            input,
            "Flow",
            run.to_string().as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut exec,
        )
        .expect_err("finite assessment under a cancelled handle");
        assert!(matches!(
            finite.native_prefix(),
            Some(fsl_replay::NativeProtocolPrefixRefusal::Stopped {
                stop: filament_exact::Stop::Cancelled { cause: CancelCause::Requested },
                ..
            })
        ));
    });
}

/// Trace: FR-895-AC-69.
#[test]
#[trace("FR-895-AC-69")]
fn the_retained_positions_limit_settles_the_session_incomplete_without_refusing() {
    let case = flow_case();
    let observations = complete_observations();
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let limits = ProtocolMonitorLimits {
            retained_positions: 2,
            ..ProtocolMonitorLimits::default()
        };
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, limits);
        observation(&mut monitor, &observations[0], None, &mut exec).unwrap();
        observation(&mut monitor, &observations[1], Some(0), &mut exec).unwrap();
        let two = rows(&monitor.summary().assessment);
        let events = observation(&mut monitor, &observations[2], None, &mut exec)
            .expect("a record over the bound is not refused");
        let limit = events
            .iter()
            .find_map(|event| match event {
                ProtocolEvent::Limit { limit } => Some(limit),
                ProtocolEvent::Row { .. } => None,
            })
            .expect("one limit event");
        assert_eq!(
            (limit.limit, limit.value, limit.setting),
            ("node count", 2, "monitor.retained_positions")
        );
        assert_eq!(events.len(), 1);
        let summary = monitor.summary();
        assert_eq!(rows(&summary.assessment), two);
        assert_eq!(summary.limit.as_ref().map(|limit| limit.value), Some(2));
        assert!(observation(&mut monitor, &observations[3], None, &mut exec)
            .expect("later records change nothing")
            .is_empty());
        assert_eq!(rows(&monitor.summary().assessment), two);
        // SR-002 FND-002: a closure after the limit is absorbed too, and the
        // stream published exactly one limit event.
        let run = recording(complete_observations(), local_order(), "closed");
        assert!(close(&mut monitor, &run, &mut exec)
            .expect("a closure is absorbed")
            .is_empty());
        assert_eq!(rows(&monitor.summary().assessment), two);
        assert!(!monitor.is_closed(), "the absorbed closure closes nothing");
        assert!(monitor.summary().limit.is_some());

        let tight = ProtocolMonitorLimits {
            observation_input_bytes: 8,
            ..ProtocolMonitorLimits::default()
        };
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, tight);
        let empty = rows(&monitor.summary().assessment);
        let refusal = observation(&mut monitor, &observations[0], None, &mut exec)
            .expect_err("an oversized observation record is refused");
        assert_eq!(
            refusal.code(),
            filament_semantic_value::catalog::CatalogCode::new(
                "stage_limit_exceeded",
                "work-budget-exceeded"
            )
        );
        assert_eq!(rows(&monitor.summary().assessment), empty);
        // The bound is exact: a record of exactly the bound's bytes is read.
        let size = observations[0].to_string().len() as u64;
        for (bound, refused) in [(size, false), (size - 1, true)] {
            let limits = ProtocolMonitorLimits {
                observation_input_bytes: bound,
                ..ProtocolMonitorLimits::default()
            };
            let root = TestRoot::with_cancel(&cancel);
            let mut exec = root.exec();
            let mut monitor = open(input, "Flow", &mut exec, limits);
            assert_eq!(
                observation(&mut monitor, &observations[0], None, &mut exec).is_err(),
                refused,
                "bound {bound} for a record of {size} bytes"
            );
        }
    });
}

/// Trace: FR-895-AC-64.
#[test]
#[trace("FR-895-AC-64")]
fn no_stream_verdict_is_certified() {
    use fsl_replay::{Certification, TerminalValue};
    let case = flow_case();
    let run = recording(complete_observations(), local_order(), "closed");
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
        for (value, correlates) in the_flow_stream() {
            observation(&mut monitor, &value, correlates, &mut exec).unwrap();
            assert!(!matches!(
                monitor.summary().terminal.value(),
                TerminalValue::Proved {
                    certification: Certification::Certified,
                    ..
                }
            ));
        }
        close(&mut monitor, &run, &mut exec).unwrap();
        assert!(matches!(
            monitor.summary().terminal.value(),
            TerminalValue::Declined { .. }
        ));
    });
}

/// Streams the observations of `run` in array order and compares the final
/// rows with the finite assessment of `run`.
fn stream_equals_finite(case: &Case, name: &str, run: &Value) -> RecordingAssessment {
    let bytes = run.to_string();
    with_package_input(case, name, |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, name, &mut exec, ProtocolMonitorLimits::default());
        for value in run["observations"].as_array().expect("observations") {
            observation(&mut monitor, value, None, &mut exec).expect("admitted");
        }
        if run["closure"]["state"] == "closed" {
            close(&mut monitor, run, &mut exec).expect("closure");
        }
        let finite = recording_assessment_package(
            input,
            name,
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the finite assessment");
        let streamed = monitor.summary().assessment;
        assert_eq!(rows(&streamed), rows(&finite));
        assert_eq!(streamed.global(), finite.global());
        finite
    })
}

fn compensation_of(
    assessment: &RecordingAssessment,
) -> (
    RecordingVerdict,
    Option<RecordingCause>,
    Vec<(usize, String)>,
) {
    let row = assessment
        .obligations()
        .iter()
        .find(|row| row.obligation.kind == "compensation")
        .expect("a compensation row");
    let outcomes = row
        .attempt_outcomes
        .iter()
        .flatten()
        .map(|outcome| (outcome.observation, outcome.outcome.clone()))
        .collect();
    (row.verdict, row.cause, outcomes)
}

/// Trace: FR-644-AC-30 (the session half), FR-895-AC-64.
#[test]
#[trace("FR-644-AC-30", "FR-895-AC-64")]
fn compensation_pending_failed_and_successful_attempt_streams_equal_the_finite_item() {
    let case = Case::new(&crate::protocol_compensation::pay("true"), &[0]);
    let effect = paid_effect("effect-1", "operation-1");

    let pending = paid_recording(json!([effect]));
    let assessed = stream_equals_finite(&case, "Pay", &pending);
    assert_eq!(
        compensation_of(&assessed),
        (RecordingVerdict::Pending, None, vec![])
    );

    let failed = paid_recording(json!([
        effect,
        compensation_attempt("comp-1", "failed", None)
    ]));
    let assessed = stream_equals_finite(&case, "Pay", &failed);
    assert_eq!(
        compensation_of(&assessed),
        (
            RecordingVerdict::Pending,
            None,
            vec![(1, "failed".to_owned())]
        )
    );

    // An open recording with a successful attempt still awaits its closure;
    // the completed, recovered case is the fixture's qualified recovery
    // (it_package monitor_stream).
    let attempted = paid_recording(json!([
        effect,
        compensation_attempt("comp-1", "successful", None)
    ]));
    let assessed = stream_equals_finite(&case, "Pay", &attempted);
    assert_eq!(
        compensation_of(&assessed),
        (
            RecordingVerdict::Pending,
            None,
            vec![(1, "successful".to_owned())]
        )
    );
}

/// Trace: FR-644-AC-31, FR-895-AC-52.
#[test]
#[trace("FR-644-AC-31", "FR-895-AC-52")]
fn a_window_without_a_reading_is_pending_until_the_closure_makes_it_missing() {
    let case = Case::new(&crate::protocol_compensation::pay("true"), &[0]);
    let mut attempt = compensation_attempt("comp-1", "successful", None);
    attempt["clocks"] = json!({});
    let window = |assessment: &RecordingAssessment| {
        let row = assessment
            .obligations()
            .iter()
            .find(|row| row.obligation.kind == "window")
            .expect("a window row");
        (row.verdict, row.cause, row.witness.clone())
    };
    let open_run = paid_recording(json!([attempt]));
    let assessed = stream_equals_finite(&case, "Pay", &open_run);
    assert_eq!(window(&assessed), (RecordingVerdict::Pending, None, vec![]));

    let mut closed = open_run;
    closed["closure"]["state"] = json!("closed");
    closed["closure"]["premises"] = json!([{"kind": "execution", "node": "Pay::Done"}]);
    let assessed = stream_equals_finite(&case, "Pay", &closed);
    assert_eq!(
        window(&assessed),
        (
            RecordingVerdict::Violated,
            Some(RecordingCause::Missing),
            vec![]
        )
    );
}

/// A handle that counts every poll made under it and cancels itself
/// when the count reaches the target `trip` holds.
fn tripping() -> (
    Cancel,
    std::sync::Arc<std::sync::atomic::AtomicUsize>,
    std::sync::Arc<std::sync::atomic::AtomicUsize>,
) {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};
    let polls = Arc::new(AtomicUsize::new(0));
    let trip = Arc::new(AtomicUsize::new(usize::MAX));
    let slot: Arc<OnceLock<Cancel>> = Arc::new(OnceLock::new());
    let (seen, target, handle) = (polls.clone(), trip.clone(), slot.clone());
    let cancel = Cancel::observing(move || {
        let count = seen.fetch_add(1, Ordering::SeqCst) + 1;
        if count == target.load(Ordering::SeqCst) {
            if let Some(cancel) = handle.get() {
                cancel.cancel(CancelCause::Requested);
            }
        }
    });
    assert!(slot.set(cancel.clone()).is_ok());
    (cancel, polls, trip)
}

/// SR-003 FND-005. Trace: FR-895-AC-68.
#[test]
#[trace("FR-895-AC-68")]
fn a_cancel_tripped_during_requirement_evaluation_ends_the_step_with_no_row() {
    use std::sync::atomic::Ordering;
    let case = requirement_case("");
    let observations = complete_observations();
    with_package_input(&case, "Flow", |input, _| {
        // The handle is live before the step; count the polls the second
        // observation's evaluation makes.
        let polls_per_step = {
            let (cancel, polls, _) = tripping();
            let root = TestRoot::with_cancel(&cancel);
            let mut exec = root.exec();
            let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
            observation(&mut monitor, &observations[0], None, &mut exec).expect("admitted");
            let before = polls.load(Ordering::SeqCst);
            observation(&mut monitor, &observations[1], Some(0), &mut exec).expect("admitted");
            polls.load(Ordering::SeqCst) - before
        };
        assert!(
            polls_per_step > 2,
            "the step evaluates requirements under the handle: {polls_per_step}"
        );
        for at in [2, polls_per_step / 2, polls_per_step] {
            let (cancel, polls, trip) = tripping();
            let root = TestRoot::with_cancel(&cancel);
            let mut exec = root.exec();
            let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
            observation(&mut monitor, &observations[0], None, &mut exec).expect("admitted");
            let before = rows(&monitor.summary().assessment);
            trip.store(polls.load(Ordering::SeqCst) + at, Ordering::SeqCst);
            let refusal = observation(&mut monitor, &observations[1], Some(0), &mut exec)
                .expect_err("the handle fires inside the step");
            assert!(
                matches!(
                    refusal.native_prefix(),
                    Some(fsl_replay::NativeProtocolPrefixRefusal::Stopped {
                        stop: filament_exact::Stop::Cancelled { cause: CancelCause::Requested },
                        ..
                    })
                ),
                "poll {at}: {refusal:?}"
            );
            assert_eq!(rows(&monitor.summary().assessment), before, "poll {at}");
        }
    });
}

fn await_case() -> Case {
    let body = crate::protocol_replay_mode::await_protocol();
    let mut case = Case::new(&body, &[0]);
    case.checked = crate::fill::package_with(
        &format!(
            "{}profile t0 = \"filament.temporal.timed/v1\";\n",
            crate::fill::PROTOCOL_PROFILE,
        ),
        &body,
    );
    case
}

/// The rows of `await` node `P::Main::W1` for the recording's instance.
fn w1_windows(
    assessment: &RecordingAssessment,
) -> Vec<(RecordingVerdict, Option<RecordingCause>, Vec<usize>)> {
    assessment
        .obligations()
        .iter()
        .filter(|row| {
            row.obligation.kind == "window"
                && row.obligation.node.as_deref() == Some("P::Main::W1")
                && row.obligation.instance.as_ref() == Some(&workflow_key())
        })
        .map(|row| (row.verdict, row.cause, row.witness.clone()))
        .collect()
}

/// Trace: FR-644-AC-31, FR-895-AC-52.
#[test]
#[trace("FR-644-AC-31", "FR-895-AC-52")]
fn an_await_stays_pending_through_unrelated_input_and_its_late_reading_settles_it_violated() {
    let case = await_case();
    let mut run =
        crate::protocol_replay_mode::await_recording(&["Start", "W2::Seen2", "W1::Seen1"]);
    run["closure"] = json!({"state": "open", "premises": []});
    run["observations"][2]["clocks"] = json!({"c": 2});
    with_package_input(&case, "P", |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "P", &mut exec, ProtocolMonitorLimits::default());
        for (at, unrelated) in run["observations"].as_array().unwrap()[..2]
            .iter()
            .enumerate()
        {
            observation(&mut monitor, unrelated, None, &mut exec).expect("unrelated input");
            assert_eq!(
                w1_windows(&monitor.summary().assessment),
                [(RecordingVerdict::Pending, None, vec![])],
                "after record {at}"
            );
        }
        let events =
            observation(&mut monitor, &run["observations"][2], None, &mut exec).expect("the late reading");
        assert_eq!(
            w1_windows(&monitor.summary().assessment),
            [(
                RecordingVerdict::Violated,
                Some(RecordingCause::Unexpected),
                vec![2]
            )]
        );
        assert!(
            events.iter().any(|event| matches!(
                event,
                ProtocolEvent::Row { row, settled: true, .. }
                    if row.obligation.kind == "window"
                        && row.obligation.node.as_deref() == Some("P::Main::W1")
                        && row.verdict == RecordingVerdict::Violated
                        && row.witness == [2]
            )),
            "{events:?}"
        );
    });
    let finite = stream_equals_finite(&case, "P", &run);
    assert_eq!(
        w1_windows(&finite),
        [(
            RecordingVerdict::Violated,
            Some(RecordingCause::Unexpected),
            vec![2]
        )]
    );

    // The closed control: no W1 reading on a closed recording is Missing.
    let closed = crate::protocol_replay_mode::await_recording(&["Start", "W2::Seen2", "End"]);
    let finite = stream_equals_finite(&case, "P", &closed);
    assert_eq!(
        w1_windows(&finite),
        [(
            RecordingVerdict::Violated,
            Some(RecordingCause::Missing),
            vec![]
        )]
    );
}

/// The flow's observations with a nested `flag` record field on each `Ack`.
fn nested_observations() -> Value {
    let mut observations = complete_observations();
    for at in [0, 1] {
        observations[at]["record"]["flag"] = json!({"up": true});
    }
    observations
}

fn nested_requirement_case() -> Case {
    requirement_case_with(
        "record Flag { up: Boolean; }\nrecord Ack { ok: Boolean; flag: Flag; }\n",
        "requires temporal Refused;\n",
        "temporal Refused using ev over (a: Ack) clock \"events\" \
         on each (trigger: Ack) { always[0,0] holds(not a.ok) }\n",
        "",
    )
}

/// FR-895-AC-67: a requirement over a record with a nested record field. The
/// source route reads both samples and the deciding one violates the clause;
/// the package route cannot carry the sample and refuses it at its record,
/// finite and streamed alike, never dropping it into a `Missing` row.
#[test]
#[trace("FR-895-AC-67")]
fn a_nested_record_sample_decides_on_the_source_route_and_is_refused_on_the_package_route() {
    let case = nested_requirement_case();
    let run = recording(nested_observations(), local_order(), "closed");
    let bytes = run.to_string();
    let source = fsl_analyze::protocol_analysis::recording::assess_recording(
        &case.checked,
        bytes.as_bytes(),
        Some(&workflow_key()),
        None,
        &mut TestRoot::new().exec(),
    )
    .expect("the source route reads the nested samples");
    assert_eq!(
        source
            .obligations()
            .iter()
            .filter(|row| row.obligation.kind == "requirement")
            .map(|row| (row.verdict, row.cause))
            .collect::<Vec<_>>(),
        [(RecordingVerdict::Violated, Some(RecordingCause::Unexpected))],
        "a dropped sample would leave the clause Missing"
    );
    with_package_input(&case, "Flow", |input, _| {
        let refusal = recording_assessment_package(
            input,
            "Flow",
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect_err("the package route refuses the nested sample");
        assert!(refusal.is_unavailable(), "{refusal:?}");
        assert_eq!(
            refusal.pointer(),
            Some("/observations/0/record"),
            "{refusal:?}"
        );

        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
        let before = rows(&monitor.summary().assessment);
        let refusal = observation(&mut monitor, &nested_observations()[0], None, &mut exec)
            .expect_err("the stream refuses the nested sample");
        assert!(refusal.is_unavailable(), "{refusal:?}");
        assert_eq!(
            refusal.pointer(),
            Some("/observations/0/record"),
            "{refusal:?}"
        );
        assert_eq!(rows(&monitor.summary().assessment), before);
    });
}

fn small_value_limit() -> filament_exact::ValueLimits {
    filament_exact::ValueLimits {
        // A present sample is a record containing a Boolean field.
        value_occurrences: 1,
        ..crate::route::value_limits()
    }
}

/// The source route's assessment under the supplied value limits.
fn source_under(
    case: &Case,
    bytes: &[u8],
    limits: filament_exact::ValueLimits,
) -> Result<RecordingAssessment, fsl_analyze::protocol_analysis::recording::RecordingRefusal> {
    use fsl_analyze::protocol_analysis::recording::{
        assess_selected_recording, monitor_requirement, RecordingSelection,
    };
    let root = TestRoot::with_limits(limits, &Cancel::new());
    assess_selected_recording(
        &fsl_engine_protocol::protocol_analysis::recording_input::Input::Source(&case.checked),
        "Flow",
        bytes,
        RecordingSelection {
            monitor_requirement,
            population: None,
            capacities: &[],
            compensation_limits: &Default::default(),
            execution_instance: Some(&workflow_key()),
            workflow_bindings: None,
        },
        &mut root.exec(),
    )
}

/// FR-895-AC-67: a present sample that exceeds its value limit is
/// a typed limit stop on both routes, never a violated `Missing` row; a
/// requirement with no sample at all is the genuine `Missing` control.
#[test]
#[trace("FR-895-AC-67")]
fn a_value_limit_is_a_typed_stop_and_only_an_absent_sample_is_missing() {
    let present = requirement_case("");
    let run = recording(complete_observations(), local_order(), "closed");
    let bytes = run.to_string();
    let assert_value_stop = |refusal: &fsl_analyze::protocol_analysis::recording::RecordingRefusal| {
        assert!(matches!(refusal.native_prefix(), Some(fsl_replay::NativeProtocolPrefixRefusal::Stopped {
            stop: filament_exact::Stop::ValueLimit { limit: filament_exact::LimitKind::ValueOccurrences, bound: 1, .. },
            ..
        })), "{refusal:?}");
    };
    let refusal = source_under(&present, bytes.as_bytes(), small_value_limit())
        .expect_err("the source route stops at the value limit");
    assert_value_stop(&refusal);
    with_package_input(&present, "Flow", |input, _| {
        let cancel = Cancel::new();
        let limits = ProtocolMonitorLimits::default();
        let root = TestRoot::with_limits(small_value_limit(), &cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, limits);
        let before = rows(&monitor.summary().assessment);
        let refusal = observation(&mut monitor, &complete_observations()[0], None, &mut exec)
            .expect_err("the package route stops at the value limit");
        assert_value_stop(&refusal);
        assert_eq!(rows(&monitor.summary().assessment), before);
        assert!(monitor
            .summary()
            .assessment
            .obligations()
            .iter()
            .all(|row| row.cause != Some(RecordingCause::Missing)));
    });

    let absent = requirement_case_of(
        "requires temporal Gone;\n",
        "record Gone { gone: Boolean; }\n\
         temporal Gone using ev over (g: Gone) clock \"events\" \
         on each (trigger: Gone) { always[0,0] holds(g.gone) }\n",
        "",
    );
    let missing = vec![(RecordingVerdict::Violated, Some(RecordingCause::Missing))];
    let requirement_rows = |assessment: &RecordingAssessment| -> Vec<_> {
        assessment
            .obligations()
            .iter()
            .filter(|row| row.obligation.kind == "requirement")
            .map(|row| (row.verdict, row.cause))
            .collect()
    };
    let source =
        source_under(&absent, bytes.as_bytes(), small_value_limit()).expect("no sample runs no evaluation");
    assert_eq!(requirement_rows(&source), missing);
    with_package_input(&absent, "Flow", |input, _| {
        let finite = recording_assessment_package(
            input,
            "Flow",
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &Default::default(),
            &mut TestRoot::new().exec(),
        )
        .expect("the package route assesses");
        assert_eq!(requirement_rows(&finite), missing);
        let cancel = Cancel::new();
        let limits = ProtocolMonitorLimits::default();
        let root = TestRoot::with_limits(small_value_limit(), &cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, limits);
        for (value, correlates) in the_flow_stream() {
            observation(&mut monitor, &value, correlates, &mut exec).expect("admitted");
        }
        close(&mut monitor, &run, &mut exec).expect("closure");
        assert_eq!(requirement_rows(&monitor.summary().assessment), missing);
    });
}

/// FR-644-AC-34, FR-895-AC-69: the prefix summary reads the typed assessment.
/// A complete (proved) prefix is withheld as incomplete input; a refuted
/// prefix is refuted; an open prefix is inconclusive; a retention limit is
/// incomplete whatever the rows say.
#[test]
#[trace("FR-644-AC-34", "FR-895-AC-69")]
fn the_prefix_summary_decides_from_the_typed_assessment_result() {
    use fsl_replay::TerminalValue;
    let case = flow_case();
    let observations = complete_observations();
    with_package_input(&case, "Flow", |input, _| {
        let cancel = Cancel::new();
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
        observation(&mut monitor, &observations[0], None, &mut exec).expect("admitted");
        let summary = monitor.summary();
        assert!(!summary.assessment.global().complete);
        assert!(
            matches!(summary.terminal.value(), TerminalValue::Inconclusive(_)),
            "{:?}",
            summary.terminal.value()
        );

        for (value, correlates) in the_flow_stream().into_iter().skip(1) {
            observation(&mut monitor, &value, correlates, &mut exec).expect("admitted");
        }
        let run = recording(complete_observations(), local_order(), "closed");
        close(&mut monitor, &run, &mut exec).expect("closure");
        let summary = monitor.summary();
        assert!(
            summary.assessment.global().complete,
            "{:?}",
            summary.assessment.global()
        );
        assert!(
            matches!(summary.terminal.value(), TerminalValue::Declined { .. }),
            "{:?}",
            summary.terminal.value()
        );

        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, ProtocolMonitorLimits::default());
        observation(&mut monitor, &observations[0], None, &mut exec).expect("admitted");
        let mut again = observations[0].clone();
        again["keys"] = json!({"message": "m-2", "delivery": "d-2"});
        observation(&mut monitor, &again, None, &mut exec).expect("admitted");
        let summary = monitor.summary();
        assert!(!summary.assessment.global().complete);
        assert!(
            matches!(summary.terminal.value(), TerminalValue::Refuted),
            "{:?}",
            summary.terminal.value()
        );

        let limits = ProtocolMonitorLimits {
            retained_positions: 1,
            ..ProtocolMonitorLimits::default()
        };
        let root = TestRoot::with_cancel(&cancel);
        let mut exec = root.exec();
        let mut monitor = open(input, "Flow", &mut exec, limits);
        observation(&mut monitor, &observations[0], None, &mut exec).expect("admitted");
        observation(&mut monitor, &observations[1], Some(0), &mut exec).expect("absorbed");
        let summary = monitor.summary();
        assert!(summary.limit.is_some());
        assert!(
            matches!(summary.terminal.value(), TerminalValue::Incomplete(_)),
            "{:?}",
            summary.terminal.value()
        );
    });
}

/// FR-895-AC-67: the requirement fallback reads the admitted closure fact: a
/// requirement with no sample is pending on an open recording and violated
/// `Missing` on a closed one, on the source and the package route.
#[test]
#[trace("FR-895-AC-67")]
fn an_unsampled_requirement_is_pending_while_open_and_missing_once_closed() {
    let absent = requirement_case_of(
        "requires temporal Gone;\n",
        "record Gone { gone: Boolean; }\n\
         temporal Gone using ev over (g: Gone) clock \"events\" \
         on each (trigger: Gone) { always[0,0] holds(g.gone) }\n",
        "",
    );
    for (closure, wanted) in [
        ("open", (RecordingVerdict::Pending, None)),
        (
            "closed",
            (RecordingVerdict::Violated, Some(RecordingCause::Missing)),
        ),
    ] {
        let run = recording(complete_observations(), local_order(), closure);
        let bytes = run.to_string();
        let source = fsl_analyze::protocol_analysis::recording::assess_recording(
            &absent.checked,
            bytes.as_bytes(),
            Some(&workflow_key()),
            None,
            &mut TestRoot::new().exec(),
        )
        .expect("the source route assesses");
        let rows = |assessment: &RecordingAssessment| -> Vec<_> {
            assessment
                .obligations()
                .iter()
                .filter(|row| row.obligation.kind == "requirement")
                .map(|row| (row.verdict, row.cause))
                .collect()
        };
        assert_eq!(rows(&source), [wanted], "{closure}");
        with_package_input(&absent, "Flow", |input, _| {
            let package = recording_assessment_package(
                input,
                "Flow",
                bytes.as_bytes(),
                Some(&workflow_key()),
                None,
                &Default::default(),
                &mut TestRoot::new().exec(),
            )
            .expect("the package route assesses");
            assert_eq!(rows(&package), [wanted], "{closure}");
        });
    }
}
