// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255 Behavior 15 on the monitor batch run route: a caller override is
//! applied or the request is refused `invalid-request` naming it.

use std::collections::BTreeMap;
use std::path::PathBuf;

use fsl_command::command::{self, RequestOverrides, RunCause, RunError, RunResult};
use fsl_foundation::diagnostic::{JsonPointer, Locus};
use fsl_foundation::{AccountingSetting, Setting, SettingName};
use fsl_replay::spine::CompileRefusal;
use ix_trace_rs::trace;
use serde_json::value::RawValue;
use serde_json::{json, Value};

use crate::negotiation::Fr290;

/// A finite monitor program calling `f`, whose body holds `1 + 1 + 1`.
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile t = \"filament.temporal.infinite-trace/v1\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    record Load { bins: Int[0, 15]; }\n\
    function f using v(): Integer pure { 1 + 1 + 1 }\n\
    temporal StaysLow using t over (s: Load) clock \"steps\" on origin {\n\
        always holds(f() + s.bins <= 6)\n\
    }\n";

const SAMPLE_RECORDS: &str =
    "{\"observation\":{\"sample\":{\"bins\":{\"integer\":\"2\"}}}}\n{\"end\":true}\n";

/// A directory holding the program, a record stream that only ends, and a
/// batch `native-monitor/1` request over them with `members` added.
fn monitor_request(members: Value) -> (tempfile::TempDir, PathBuf) {
    monitor_request_with_input(members, Some("records.jsonl"))
}

fn monitor_request_with_input(
    members: Value,
    records: Option<&str>,
) -> (tempfile::TempDir, PathBuf) {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("load.fsl"), SOURCE).unwrap();
    let mut request = json!({"format": "native-monitor/1", "request": {
        "models": [], "program": {"source": {"file": "load.fsl", "authority": "monitor-contracts",
            "identity": "load", "document": "LoadMonitor", "formal_revision": 1}},
        "clauses": [{"name": "StaysLow"}], "trace": {"kind": "finite"}}});
    if let Some(records) = records {
        std::fs::write(directory.path().join(records), "{\"end\":true}\n").unwrap();
        request["request"]["records"] = json!(records);
    }
    for (name, member) in members.as_object().unwrap() {
        request["request"][name] = member.clone();
    }
    let path = directory.path().join("monitor.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    (directory, path)
}

fn run(
    path: &std::path::Path,
    overrides: &RequestOverrides<'_>,
) -> Result<RunResult, Box<RunError>> {
    command::run(&fsl_command::command::RunRequest {
        overrides: *overrides,
        ..fsl_command::command::RunRequest::new(path, &Fr290)
    })
}

fn refusal(path: &std::path::Path, overrides: &RequestOverrides<'_>) -> Value {
    run(path, overrides)
        .expect_err("the run refuses")
        .value()
        .expect("a refusal envelope")
}

/// FR-255-AC-32: a monitor request whose source holds five expression nodes,
/// run with the caller's `s3.nodes` at 4, returns `stage_limit_exceeded` with
/// bound 4, count 5 and setting `s3.nodes`.
#[test]
#[trace("FR-255-AC-2", "FR-255-AC-32")]
fn a_monitor_run_applies_the_callers_stage_limit() {
    let (directory, path) = monitor_request(json!({}));
    std::fs::write(directory.path().join("records.jsonl"), SAMPLE_RECORDS).unwrap();
    let accounting = BTreeMap::from([(AccountingSetting::WorkUnits, 1000)]);
    let control = run(
        &path,
        &RequestOverrides {
            accounting: Some(&accounting),
            ..Default::default()
        },
    )
    .expect("the control run completes with room for evaluation");
    assert_eq!(control.exit_code, 0);

    let language_name = SOURCE
        .find("\"ix:native\"")
        .expect("the second source token");
    let last_literal = SOURCE.find("1 }\n").expect("the fifth expression node");
    for (setting, bound, start, width) in [
        (Setting::S1Tokens, 1, language_name, "\"ix:native\"".len()),
        (Setting::S3Nodes, 4, last_literal, 1),
    ] {
        let limits = BTreeMap::from([(setting, bound)]);
        let error = run(
            &path,
            &RequestOverrides {
                limits: Some(&limits),
                accounting: Some(&accounting),
                ..Default::default()
            },
        )
        .expect_err("an ample runtime allowance cannot fund a stage");
        let envelope = error.value().expect("a refusal envelope");
        assert_eq!(envelope["code"], "stage_limit_exceeded", "{envelope}");
        assert!(envelope.to_string().contains(setting.name()), "{envelope}");
        let RunCause::Spine(failure) = &error.cause else {
            panic!("expected a checked stage cause, got {error:?}");
        };
        let CompileRefusal::Limit(denied) = &failure.refusal else {
            panic!("expected a typed stage limit, got {failure:?}");
        };
        assert_eq!(denied.setting(), setting);
        assert_eq!(denied.configured_bound(), bound);
        assert_eq!(denied.actual(), u128::from(bound) + 1);
        let Some(Locus::Region(region)) = denied.locus() else {
            panic!("expected a source region, got {denied:?}");
        };
        assert_eq!(failure.path, "load.fsl");
        assert_eq!(usize::try_from(region.start()).unwrap(), start);
        assert_eq!(usize::try_from(region.end()).unwrap(), start + width);
    }
}

/// FR-255 Behavior 15: the caller's clocks reach the monitor's compile, a
/// request that also carries `clocks` is refused, and a clock the program does
/// not declare is refused by name as the request member would be.
#[test]
#[trace("FR-640-AC-14")]
fn a_monitor_run_applies_the_callers_clocks() {
    let spare = json!({"spare": {"kind": "event_position", "sequence_authority": "spare"}});
    let supplied = RawValue::from_string(spare.to_string()).unwrap();
    let overrides = RequestOverrides {
        clocks: Some(&supplied),
        ..Default::default()
    };
    let (_directory, bare) = monitor_request(json!({}));
    let envelope = refusal(&bare, &overrides);
    assert_eq!(envelope["cause"], "unused-clock-selection", "{envelope}");

    let (_directory, doubled) = monitor_request(json!({"clocks": {}}));
    let envelope = refusal(&doubled, &overrides);
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(
        envelope["message"].as_str().unwrap().contains("--clocks"),
        "{envelope}"
    );
}

/// A monitor refuses an output override, while its supported progress bound
/// applies to the actual fingerprinted positions of a progressed stream.
#[test]
#[trace("FR-255-AC-36", "FR-255-AC-62")]
fn a_monitor_run_refuses_an_override_it_cannot_apply() {
    let (directory, path) = monitor_request(json!({}));
    let output = directory.path().join("out.json");
    let envelope = refusal(
        &path,
        &RequestOverrides {
            output: Some(&output),
            ..Default::default()
        },
    );
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(
        envelope["message"].as_str().unwrap().contains("output"),
        "{envelope}"
    );
    assert!(!output.exists());

    let profile = "filament.temporal.event-position.false-extension/v1";
    let clock = json!({"kind": "event_position", "sequence_authority": "steps"});
    let (_stream_directory, stream_path) = monitor_request(json!({
        "clocks": {"steps": clock},
        "trace": {"kind": "progressed", "lower_boundary": "authoritative-origin",
            "binding": {"profile": profile, "clock": "steps", "parameters": clock}}
    }));
    let stream_source = SOURCE
        .replace("filament.temporal.infinite-trace/v1", profile)
        .replace(
            "always holds(s.bins <= 6)",
            "always[0,9] holds(s.bins <= 6)",
        );
    std::fs::write(
        stream_path.parent().unwrap().join("load.fsl"),
        stream_source,
    )
    .unwrap();
    let records = [
        json!({"observation": {"sample": {"bins": {"integer": "1"}}}}),
        json!({"observation": {"sample": {"bins": {"integer": "2"}}}}),
        json!({"observation": {"sample": {"bins": {"integer": "3"}}}}),
        json!({"progress": {"watermark": 2, "completeness": {"complete": {"through": 2}}, "scope": "open", "execution": "open"}}),
        json!({"end": true}),
    ];
    let spelled = records
        .iter()
        .map(|record| format!("{record}\n"))
        .collect::<String>();
    std::fs::write(stream_path.parent().unwrap().join("records.jsonl"), spelled).unwrap();
    for bound in [3, 2] {
        let limits = BTreeMap::from([(Setting::ProgressCoveredPositions, bound)]);
        let result = run(
            &stream_path,
            &RequestOverrides {
                limits: Some(&limits),
                ..Default::default()
            },
        );
        let completed = match result {
            Ok(completed) => completed,
            Err(error) => panic!(
                "valid progressed stream with bound {bound}: cause={:?}; envelope={}",
                error.cause,
                error.value().unwrap()
            ),
        };
        let document: Value = serde_json::from_str(&completed.value.to_string()).unwrap();
        if bound == 3 {
            assert_eq!(completed.exit_code, 0, "{document}");
            assert_eq!(document["summary"]["records"], 5, "{document}");
            assert_eq!(document["summary"]["refused"], 0, "{document}");
        } else {
            assert_eq!(completed.exit_code, 22, "{document}");
            let disposition = &document["summary"]["clauses"][0]["disposition"];
            assert_eq!(
                disposition["temporal"]["kind"], "progress-limit-reached",
                "{document}"
            );
            assert_eq!(disposition["temporal"]["limit"], "node count", "{document}");
            assert_eq!(disposition["temporal"]["value"], "2", "{document}");
            assert_eq!(
                disposition["temporal"]["setting"], "progress.covered_positions",
                "{document}"
            );
        }
    }
}

/// FR-255 Behavior 15: the caller's accounting counter reaches the stream,
/// whose `incomplete` outcome names it.
#[test]
#[trace("FR-255-AC-24")]
fn a_monitor_run_applies_the_callers_accounting_counter() {
    let (directory, path) = monitor_request(json!({}));
    std::fs::write(directory.path().join("records.jsonl"), SAMPLE_RECORDS).unwrap();
    let limits = BTreeMap::from([(Setting::S1Tokens, 1000), (Setting::S3Nodes, 1000)]);
    let accounting = BTreeMap::from([(AccountingSetting::WorkUnits, 0)]);
    let result = run(
        &path,
        &RequestOverrides {
            limits: Some(&limits),
            accounting: Some(&accounting),
            ..Default::default()
        },
    )
    .expect("an exhausted budget settles, it does not refuse");
    let document = result.value.as_value();
    assert_eq!(result.exit_code, 22, "{document}");
    assert_monitor_work_denial(document["events"].as_array().expect("monitor events"));
}

fn assert_monitor_work_denial(events: &[Value]) {
    let settled: Vec<_> = events
        .iter()
        .filter(|event| event["settled"] == true)
        .collect();
    let [event] = settled.as_slice() else {
        panic!("expected one settled clause, got {events:?}");
    };
    assert_eq!(event["clause"], "StaysLow");
    assert_eq!(event["category"], "incomplete");
    assert_eq!(
        event["disposition"]["outcome"],
        json!({
            "kind": "incomplete",
            "limit": "work_units",
            "value": "0",
            "setting": "accounting.work_units"
        })
    );
}

fn assert_direct_checked_work_denial(package: &fsl_package::CheckedPackage) {
    use filament_eval::FamilyOutcome;
    use filament_exact::{ChargePoint, LimitKind, Meter, Outcome};
    use fsl_eval::value::CheckedPackageEvaluation;

    let mut meter = Meter::new(fsl_replay::spine::default_accounting(0));
    let stopped = package
        .call(
            &fsl_foundation::QualifiedName::unqualified("f").unwrap(),
            Vec::new(),
            &Default::default(),
            &mut meter,
        )
        .expect("the direct checked call returns its incomplete record");
    let FamilyOutcome::Evaluated(Outcome::Incomplete(record)) = stopped.outcome else {
        panic!("expected a checked work denial, got {:?}", stopped.outcome);
    };
    assert_eq!(record.limit_kind, LimitKind::WorkUnits);
    assert_eq!(record.limit, 0);
    assert_eq!(record.consumed, 0);
    assert_eq!(record.charge_point, ChargePoint::FunctionCall);
    let location = stopped
        .location
        .expect("the checked stop retains its location");
    let region = package
        .checker_record()
        .region(&location)
        .expect("the call stop resolves in the declaring checked graph");
    assert_eq!(region.source().authority(), "monitor-contracts");
    assert_eq!(region.source().identity(), "load");
    let start = SOURCE.find("1 + 1 + 1").expect("f's checked body");
    assert_eq!(usize::try_from(region.start()).unwrap(), start);
    assert_eq!(
        usize::try_from(region.end()).unwrap(),
        start + "1 + 1 + 1".len()
    );
}

#[test]
#[trace("FR-255-AC-24")]
fn monitor_preparation_refusal_preserves_the_driver_limit_and_locus() {
    use command::{CommandLimits, MonitorPreparation, MonitorPreparationLimits, PreparationBound};
    let (_directory, path) = monitor_request_with_input(
        json!({"target": {
            "counter": "tick",
            "unit": "step",
            "width_bits": 16,
            "uncertainty": {"kind": "rational", "numerator": "0", "denominator": "1"},
            "max_event_rate": null,
            "max_reading_gap": 1
        }}),
        None,
    );
    let operand = path.to_string_lossy().into_owned();
    let pointer = JsonPointer::root().key("request").key("target");
    let locus = Locus::Input {
        operand: operand.clone(),
        member: None,
        pointer: Some(pointer.clone()),
    };
    let options = fsl_analyze::provider::ProviderOptions::default();
    for (work, storage, runtime, denied) in [
        (1, 2, 1000, Some(PreparationBound::Work)),
        (2, 1, 1000, Some(PreparationBound::Storage)),
        (2, 2, 0, None),
        (2, 2, 1000, None),
    ] {
        let mut caller = CommandLimits::monitor(MonitorPreparationLimits { work, storage });
        caller
            .set(SettingName::Stage(Setting::MonitorMaxActivations), 8)
            .unwrap();
        caller
            .set(
                SettingName::Accounting(AccountingSetting::WorkUnits),
                runtime,
            )
            .unwrap();
        let mut prepare = |package: &fsl_package::CheckedPackage,
                           target: &fsl_replay::MonitorTarget,
                           caller: &CommandLimits| {
            assert_eq!(target.counter, "tick");
            let bounds = caller.preparation();
            for (kind, bound) in [
                (PreparationBound::Work, bounds.work),
                (PreparationBound::Storage, bounds.storage),
            ] {
                if bound < 2 {
                    return Err(Box::new(RunCause::from(
                        bounds.refusal(kind, 2).at(locus.clone()),
                    )));
                }
            }
            if runtime == 0 {
                // The closed v1 monitor event preserves the budget fields.
                // The clause calls the same checked function, so inspect its
                // source point through the direct checked API.
                assert_direct_checked_work_denial(package);
            }
            Ok(())
        };
        let mut records_read = 0;
        let records = SAMPLE_RECORDS.lines().map(|record| {
            records_read += 1;
            Ok(record.as_bytes().to_vec())
        });
        let mut events = Vec::new();
        let result = command::monitor_with_target_preparer(
            &path,
            records,
            &mut |event| events.push(event.as_value().clone()),
            command::MonitorProviders {
                negotiate: &Fr290,
                providers: Vec::new(),
                options: &options,
            },
            command::RunLimits::default(),
            MonitorPreparation::new(&caller, &mut prepare),
            &filament_exact::Cancel::new(),
        );
        if let Some(bound) = denied {
            let error = result.expect_err("preparation refuses before opening the stream");
            assert_eq!(records_read, 0);
            assert!(events.is_empty());
            let envelope = error.value().expect("a refusal envelope");
            assert_eq!(envelope["code"], "stage_limit_exceeded");
            assert_eq!(
                envelope["details"]["kind"],
                bound.setting().kind().catalog_cause()
            );
            assert_eq!(envelope["details"]["setting"], bound.setting().name());
            assert_eq!(envelope["details"]["bound"], "1");
            assert_eq!(envelope["details"]["actual"], "2");
            let document = error.outcome_document();
            let [diagnostic] = document.diagnostics() else {
                panic!("expected one preparation diagnostic, got {error}");
            };
            assert_eq!(
                diagnostic.locus(),
                Some(&fsl_replay::OutcomeLocus::from(&locus))
            );
        } else {
            let summary = result.expect("an admitted plan reaches the live runtime allowance");
            assert!(records_read > 0);
            if runtime == 0 {
                assert_eq!(summary.exit_code, 22);
                assert_monitor_work_denial(&events);
            } else {
                assert_eq!(summary.exit_code, 0);
                assert!(!events.is_empty());
                assert!(events.iter().all(|event| event["category"] != "incomplete"));
            }
        }
    }
}
