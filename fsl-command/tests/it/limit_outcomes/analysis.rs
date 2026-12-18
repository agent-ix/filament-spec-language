// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public limits on analysis, streaming monitor and replay.

use super::{guard, Outcome, Phase};
use crate::cli_contract::Case;
use crate::negotiation::Fr290;
use filament_exact::{Cancel, CancelCause};
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, CommandLimits, RunLimits, RunRoute};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

fn analyze(path: &Path, phase: Phase) -> Outcome {
    let mut limits = CommandLimits::analyze();
    phase.apply(&mut limits);
    if phase == Phase::During {
        let cancel = Cancel::new();
        let result = command::with_analyze_execution(
            path,
            RunLimits::default(),
            &limits,
            &Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &cancel,
            |execution| {
                cancel.cancel(CancelCause::Requested);
                execution.execute()
            },
        )
        .expect("the control is admitted before cancellation");
        return Outcome::run(result);
    }
    Outcome::run(command::analyze_with_limits(
        path,
        RunLimits::default(),
        &limits,
        &Fr290,
        &phase.cancel(),
    ))
}

#[test]
#[trace("FR-285-AC-3")]
#[trace("TC-721", "FR-255-AC-71")]
fn analyze_protocol_limits() {
    use fsl_foundation::{Setting, SettingName};
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../examples/protocol-recommendation/analyze.json");
    guard(RunRoute::Analyze, 10, |phase| {
        let outcome = analyze(&path, phase);
        if matches!(phase, Phase::Control) {
            let item = &outcome.value["items"][0];
            assert_eq!(
                item["counterexample"]["kind"], "deadlock",
                "{}",
                outcome.value
            );
            assert_eq!(item["replay"]["reproduced"], true, "{item}");
        }
        let spill = Setting::ModelCheckSpillMemoryCeilingBytes;
        if phase == Phase::Limit(SettingName::Stage(spill), 1) {
            assert_eq!(outcome.exit, 22, "{}", outcome.value);
            let item = &outcome.value["items"][0];
            assert_eq!(
                item["accounting"]["spill_memory_ceiling_bytes"], 1,
                "{item}"
            );
            assert_eq!(
                item["record"]["cause"],
                json!({
                    "kind":"limit-reached","limit":"spill_memory_bytes",
                    "setting":spill.name(),"value":1
                }),
                "{item}"
            );
        }
        if matches!(phase, Phase::Before | Phase::During) {
            assert_eq!(outcome.exit, 22, "{}", outcome.value);
        }
        outcome
    });
}

#[test]
#[trace("FR-285-AC-3")]
#[trace("FR-255-AC-1", "FR-255-AC-50", "FR-255-AC-71")]
fn monitor_limits() {
    use fsl_analyze::analyze::ENGINE_SETTINGS;
    use fsl_foundation::{Setting, SettingName};

    let case = Case::new();
    case.write(
        "load.fsl",
        br#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.infinite-trace/v1";
profile v = "filament.value.complete/v1";
record Load { bins: Int[0, 15]; }
temporal StaysLow using t over (s: Load) clock "steps" on origin {
    always holds(s.bins <= 6)
}
function Even using v(n: Integer): Boolean pure { n * 2 - n = n }
"#,
    );
    let mut request = json!({"format":"native-monitor/2", "accounting_policy":"filament.value.accounting/v2","request":{
        "models":[], "program":{"source":{"file":"load.fsl","authority":"monitor-contracts",
            "identity":"load","document":"LoadMonitor","formal_revision":1}},
        "clauses":[{"name":"StaysLow"}],"trace":{"kind":"finite"}}});
    let path = case.json("monitor.json", &request);
    let mut routed = request.clone();
    routed["request"]["items"] = json!([{"claim":"Even","kind":"value-validity"}]);
    let routed_path = case.json("routed.json", &routed);
    request["request"]["target"] = json!({
        "counter":"tick","unit":"step","width_bits":16,
        "uncertainty":{"kind":"rational","numerator":"0","denominator":"1"},
        "max_event_rate":null,"max_reading_gap":1
    });
    let target_path = case.json("target.json", &request);
    let records = br#"{"observation":{"sample":{"bins":{"integer":"2"}}}}
{"observation":{"sample":{"bins":{"integer":"9"}}}}
{"end":true}
"#;
    guard(RunRoute::Monitor, 10, |phase| {
        let defaults = command::MonitorPreparationLimits {
            work: 16_777_216,
            storage: 268_435_456,
        };
        let mut limits = CommandLimits::monitor(defaults);
        phase.apply(&mut limits);
        let routed_limit = match phase {
            Phase::Limit(SettingName::Stage(key), bound)
                if ENGINE_SETTINGS.contains(&key) || key.is_emission_limit() =>
            {
                Some((key, bound))
            }
            _ => None,
        };
        let cancel = Cancel::new();
        if phase == Phase::Before {
            cancel.cancel(CancelCause::Requested);
        }
        let mut events = Vec::new();
        let stream = std::io::BufRead::split(&records[..], b'\n');
        let mut sink = |event: &command::MonitorEvent| {
            events.push(event.as_value().clone());
            if phase == Phase::During {
                cancel.cancel(CancelCause::Requested);
            }
        };
        let providers = command::MonitorProviders {
            negotiate: &Fr290,
            providers: Vec::new(),
            options: &ProviderOptions::default(),
        };
        let result = if let Phase::Limit(
            SettingName::Stage(
                key @ (Setting::MonitorMaxActivations
                | Setting::MonitorPreparationWorkUnits
                | Setting::MonitorPreparationStorage),
            ),
            bound,
        ) = phase
        {
            // The target requires an activation capacity even when probing a preparation limit.
            let mut expected = defaults;
            let capacity = if key == Setting::MonitorMaxActivations {
                bound
            } else {
                limits
                    .set(SettingName::Stage(Setting::MonitorMaxActivations), 8)
                    .unwrap();
                if key == Setting::MonitorPreparationWorkUnits {
                    expected.work = bound;
                } else {
                    expected.storage = bound;
                }
                8
            };
            let mut prepared = false;
            let mut prepare = |_: &fsl_package::CheckedPackage,
                               target: &fsl_replay::MonitorTarget,
                               caller: &CommandLimits| {
                assert_eq!(target.counter, "tick");
                assert_eq!(target.max_activations, capacity);
                assert_eq!(caller.preparation(), expected);
                prepared = true;
                Ok(())
            };
            let result = command::monitor_with_target_preparer(
                &target_path,
                stream,
                &mut sink,
                providers,
                RunLimits::default(),
                command::MonitorPreparation::new(&limits, &mut prepare),
                &cancel,
            );
            assert!(prepared, "{key:?} did not reach the target preparer");
            result
        } else {
            command::monitor(
                if routed_limit.is_some() {
                    &routed_path
                } else {
                    &path
                },
                stream,
                &mut sink,
                providers,
                RunLimits::default(),
                &limits,
                &cancel,
            )
        };
        match result {
            Ok(summary) => {
                let value = summary.as_value();
                assert!(
                    !matches!(
                        routed_limit,
                        Some((Setting::ModelCheckSpillMemoryCeilingBytes, _))
                    ),
                    "value-validity alone cannot use a spill ceiling: {value}"
                );
                assert!(
                    !matches!(
                        routed_limit,
                        Some((
                            Setting::EmitUseLocationWorkUnits | Setting::EmitUseLocationStorage,
                            _
                        ))
                    ),
                    "expected E4 source capture to stop: {value}"
                );
                if routed_limit.is_some() {
                    assert!(
                        value["items"]
                            .as_array()
                            .is_some_and(|items| !items.is_empty()),
                        "{phase:?}: {value}"
                    );
                }
                if phase == Phase::Control {
                    assert_eq!(value["records"], 3, "{value}");
                    assert_eq!(events[1]["category"], "violation", "{events:?}");
                }
                if matches!(phase, Phase::Before | Phase::During) {
                    assert_eq!(summary.exit_code, 22, "{value}");
                    assert_eq!(value["cancelled"], "requested", "{value}");
                    assert_eq!(
                        value["records"],
                        u64::from(phase == Phase::During),
                        "{value}"
                    );
                }
                Outcome::new(summary.exit_code, json!({"events":events,"summary":value}))
            }
            Err(error) => {
                assert!(!matches!(phase, Phase::Before | Phase::During), "{error:?}");
                assert!(events.is_empty(), "{events:?}");
                let outcome = Outcome::error(&error);
                if let Some((name, bound)) = routed_limit {
                    // The finite stream is observed, and Even is the only
                    // routed item. Neither runs a state-key search.
                    if name == Setting::ModelCheckSpillMemoryCeilingBytes {
                        let value = &outcome.value;
                        assert_eq!(bound, 1);
                        assert_eq!(outcome.exit, 20, "{value}");
                        assert_eq!(value["stage"], "request", "{value}");
                        assert_eq!(value["code"], "invalid-request", "{value}");
                        assert!(
                            value["message"]
                                .as_str()
                                .is_some_and(|message| message.contains(&format!(
                                    "`--limit {}` requires a state search",
                                    name.name()
                                ))),
                            "{value}"
                        );
                        return outcome;
                    }
                    assert_eq!(outcome.exit, 22, "{phase:?}: {}", outcome.value);
                    assert_eq!(
                        outcome.value["code"], "stage_limit_exceeded",
                        "{}",
                        outcome.value
                    );
                    // E4 can stop at source capture before item settlement.
                    // Its command error carries a source locus in details.
                    let value = &outcome.value;
                    if matches!(
                        name,
                        Setting::EmitUseLocationWorkUnits | Setting::EmitUseLocationStorage
                    ) {
                        let command::RunCause::Spine(failure) = &error.cause else {
                            panic!("expected E4 refusal: {error:?}");
                        };
                        let fsl_replay::spine::CompileRefusal::Link(
                            fsl_package::LinkRefusal::SourceCapture(
                                fsl_package::EmitRefusal::UseLocationLimit { limit, .. },
                            ),
                        ) = &failure.refusal
                        else {
                            panic!("expected source capture limit: {failure:?}");
                        };
                        assert_eq!(limit.setting(), name);
                        assert_eq!(limit.configured_bound(), bound);
                        let (cause, actual) = if name == Setting::EmitUseLocationWorkUnits {
                            ("work-budget-exceeded", 1)
                        } else {
                            ("logical-storage-exceeded", 2)
                        };
                        assert_eq!(bound, 0);
                        assert_eq!(limit.actual(), actual);
                        assert_eq!(value["stage"], "emit", "{value}");
                        assert_eq!(value["cause"], cause, "{value}");
                        let fields = json!({"kind": cause, "bound": "0", "actual": actual.to_string(), "setting": name.name()});
                        let mut expected = fields.clone();
                        expected["source"] =
                            json!({"authority":"monitor-contracts","identity":"load"});
                        expected["path"] = json!("load.fsl");
                        expected["span"] = Value::Null;
                        assert_eq!(value["details"], expected, "{value}");
                        let bytes = fsl_foundation::canonical_json::encode(value).unwrap();
                        assert!(
                            matches!(
                                fsl_replay::spine::read_native_run_result(&bytes),
                                Ok(fsl_replay::spine::NativeRunResult::CommandError(_))
                            ),
                            "{value}"
                        );
                        let bytes = fsl_command::outcome_format::outcome_document_bytes(
                            &error.outcome_document(),
                        )
                        .unwrap();
                        let read = fsl_replay::read_outcome_document(&bytes)
                            .expect("monitor E4 diagnostic");
                        assert_eq!(read.operation(), fsl_replay::Operation::Monitor);
                        let diagnostic = &read.diagnostics()[0];
                        assert_eq!(diagnostic["code"], "stage_limit_exceeded");
                        assert_eq!(diagnostic["cause"], cause);
                        assert_eq!(diagnostic["details"], fields);
                    } else {
                        let details = &value["details"];
                        assert_eq!(details["setting"], name.name(), "{value}");
                        assert_eq!(details["bound"], bound.to_string(), "{value}");
                        assert_eq!(details["kind"], name.kind().catalog_cause(), "{value}");
                        let actual = details["actual"].as_str().unwrap().parse::<u128>().unwrap();
                        assert!(actual > u128::from(bound), "{value}");
                    }
                }
                outcome
            }
        }
    });
}

/// Replace the reader example's skeletal graph with the checked package
/// and both keys from the same call site as the supplied source.
fn replay_request(case: &Case) -> Value {
    let source = br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function entry using v(): Boolean pure { true }
"#;
    case.write("entry.fsl", source);
    case.write(
        "source-invocation.json",
        include_bytes!("../../fixtures/cli-contract/source-invocation.json"),
    );
    case.write(
        "source-pre.json",
        include_bytes!("../../fixtures/cli-contract/source-pre.json"),
    );
    let site = fsl_replay::call_site(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("example", "entry"),
        fsl_replay::CallSiteUnit::new("entry".to_owned(), "entry.fsl", source),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay::DependencyInput::default(),
        &fsl_replay::RequestClocks::default(),
        &fsl_replay::QualifiedName::new(vec![filament_exact::Identifier::new("entry").unwrap()])
            .unwrap(),
    )
    .expect("the replay control checks");
    let mut body: Value =
        serde_json::from_str(&command::request_example("native-replay/2", None).unwrap()).unwrap();
    let request = &mut body["request"];
    request["package"] = serde_json::from_slice(&site.package).unwrap();
    let graph = fsl_replay::WireGraph::of_package_value(&request["package"]).unwrap();
    let occurrence = &site.site.declaration;
    let obligation = site.site.obligation_identity();
    request["replay_target"]["occurrence_key"] = json!({
        "node_id":graph.wire_value(occurrence.node()).unwrap(),
        "role":occurrence.origin().role().as_str(),
        "ordinal":occurrence.origin().ordinal().to_string()
    });
    request["obligation_identity"] = json!({
        "node_id":graph.wire_value(obligation.node()).unwrap(),
        "model":null,"ordinal":obligation.ordinal()
    });
    body
}

#[test]
#[trace("FR-285-AC-3")]
fn replay_limits() {
    let case = Case::new();
    let path = case.json("replay.json", &replay_request(&case));
    guard(RunRoute::Replay, 0, |phase| {
        let mut limits = CommandLimits::replay();
        phase.apply(&mut limits);
        let outcome = Outcome::run(command::replay_with_limits(
            &path,
            RunLimits::default(),
            &limits,
        ));
        if matches!(phase, Phase::Control) {
            assert_eq!(
                outcome.value["results"].as_array().map(Vec::len),
                Some(1),
                "{}",
                outcome.value
            );
        }
        outcome
    });
}

/// Exercise the recording evaluator with a temporal requirement over the
/// recovery sample. A malformed observation must stop at recording intake.
#[test]
#[trace("FR-895-AC-53", "FR-895-AC-73")]
fn recording_requirement_limits() {
    use fsl_foundation::{AccountingSetting, SettingName};
    let case = Case::new();
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("src/command/analyze/persisted/fixtures/source");
    for file in [
        "analyze.json",
        "model.json",
        "snapshot-0.json",
        "recording.json",
    ] {
        case.write(file, &std::fs::read(fixture.join(file)).unwrap());
    }
    let source = std::fs::read_to_string(fixture.join("program.fsl")).unwrap()
        .replace("model M =", "profile ev = \"filament.temporal.event-position.false-extension/v1\";\nmodel M =")
        .replace("protocol Pay ", "temporal Recovered using ev over (a: Recovery) clock \"events\" on each (trigger: Recovery) { always[0,0] holds(a.bal = 0) }\nprotocol Pay ")
        .replace("run sequence Main {", "requires temporal Recovered;\nrun sequence Main {");
    case.write("program.fsl", source.as_bytes());
    let path = case.path("analyze.json");
    let control = analyze(&path, Phase::Control);
    let item = &control.value["items"][0];
    assert_eq!(control.exit, 22, "{item}");
    assert!(
        item["obligations"].as_array().is_some_and(|rows| {
            rows.iter().any(|row| {
                row["obligation"]["kind"] == "requirement" && row["verdict"] == "satisfied"
            })
        }),
        "{}",
        control.value
    );
    let limited = analyze(
        &path,
        Phase::Limit(SettingName::Accounting(AccountingSetting::WorkUnits), 0),
    );
    let diagnostic = &limited.value["items"][0]["record"]["diagnostic"];
    assert_eq!(limited.exit, 22, "{}", limited.value);
    assert_eq!(diagnostic["code"], "resource_exhausted", "{diagnostic}");
    assert_eq!(
        diagnostic["detail"]["resource"], "work_units",
        "{diagnostic}"
    );
    // A finite sequence of Recovery samples carries no timestamps.
    let stamped = source
        .replace(
            "event-position.false-extension",
            "timestamped-event.finite-window",
        )
        .replace("on each (trigger: Recovery)", "on origin");
    case.write("program.fsl", stamped.as_bytes());
    let profile = analyze(&path, Phase::Control);
    let detail = &profile.value["items"][0]["record"]["diagnostic"]["detail"]["detail"];
    assert!(
        detail
            .as_str()
            .is_some_and(|text| text.contains("Recovered")),
        "{}",
        profile.value
    );
    case.write("program.fsl", source.as_bytes());
    let mut recording: Value =
        serde_json::from_slice(&std::fs::read(case.path("recording.json")).unwrap()).unwrap();
    recording["observations"][4]["outcome"] = json!("Successful");
    case.json("recording.json", &recording);
    let malformed = analyze(&path, Phase::Control);
    for result in [malformed, profile] {
        let diagnostic = &result.value["items"][0]["record"]["diagnostic"];
        assert_eq!(result.exit, 20, "{}", result.value);
        assert_eq!(diagnostic["code"], "invalid_runtime_input", "{diagnostic}");
        assert_eq!(diagnostic["cause"], "invalid-value", "{diagnostic}");
    }
}

#[test]
#[trace("FR-285-AC-1")]
fn simulation_plan_projection_limits() {
    use fsl_foundation::{AccountingSetting, SettingName};
    let case = Case::new();
    case.write(
        "counter.json",
        include_bytes!("../../fixtures/cli-contract/counter.semantic-ir.json"),
    );
    case.write(
        "initial.json",
        include_bytes!("../../../../examples/protocol-recommendation/start.json"),
    );
    case.write(
        "unit.native",
        br#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile t = "filament.temporal.infinite-trace/v1";
model M = "test/counter";
pre Space using v on M::Counter::inc { self.value < 2 }
post Add using v on M::Counter::inc { self.value - pre(self.value) = 1 }
temporal Safe using t over (c: M::Counter) clock "model-steps" on origin {
    always holds(c.value <= 2)
}
verify Release using v {
    check runs claim Safe method simulate domain M::Counter bound 2;
}
"#,
    );
    let path = case.json(
        "run.json",
        &json!({"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":{
            "program":{"source":super::source("unit.native")},
            "models":[{"format":"semantic-ir/2.0.0","source":super::source("counter.json")}],
            "verification_plan":{"plan":"Release","execute":true,"initial":"initial.json"}
        }}),
    );
    for phase in [
        Phase::Control,
        Phase::Limit(
            SettingName::Accounting(AccountingSetting::ProjectionBytes),
            0,
        ),
        Phase::Limit(SettingName::Accounting(AccountingSetting::WorkUnits), 0),
    ] {
        let outcome = phase.with_overrides(|overrides| {
            Outcome::run(command::run(&command::RunRequest {
                overrides,
                ..command::RunRequest::new(&path, &Fr290)
            }))
        });
        assert_eq!(outcome.exit, 22, "{}", outcome.value);
        assert_eq!(
            outcome.value["verification_plan"]["dispositions"]["runs"]["status"], "incomplete",
            "{}",
            outcome.value
        );
        if phase == Phase::Control {
            assert_eq!(
                outcome.value["verification_plan"]["dispositions"]["runs"]["result"]["kind"],
                "simulation",
                "{}",
                outcome.value
            );
        }
        assert!(!super::invariant(&outcome.value), "{}", outcome.value);
    }
}

/// Inspect the failing model-check step itself. A spelling elsewhere in
/// the enclosing request or the human-readable message is not evidence.
#[test]
#[trace("TC-720", "FR-255-AC-68")]
fn verification_plan_run_end_names_accounting_work() {
    use crate::config_version_spine::spine;
    use fsl_foundation::{AccountingSetting, SettingName};
    let case = Case::new();
    case.write("domain.json", spine::DOMAIN_PACKAGE.as_bytes());
    case.write(
        "world.native",
        br#"language "ix:native" edition "1-draft";
profile v = "filament.model.complete/v1";
profile inf = "filament.temporal.infinite-trace/v1";
model Config = "example/config-version";
temporal Safe using inf over (c: Config::ConfigVersion) clock "model-steps" on origin {
    always holds(c.versionNumber >= 0)
}
verify Release using v {
    check safe claim Safe method model_check domain Config::ConfigVersion bound 2;
}
"#,
    );
    let objects: Vec<Value> = [("root", "1"), ("child", "2")]
        .into_iter()
        .map(|(key, number)| {
            json!({
                "key":key,"type":"ix://example/config-version/ConfigVersion",
                "fields":{"versionNumber":{"integer":number},"parent":{"absent":{}}}
            })
        })
        .collect();
    case.json("initial.json", &json!({
        "format":"filament.state.snapshot/v1","identity":{"authority":"test","identity":"current"},
        "observation":"current","anchor":{"kind":"initialization","name":"start"},
        "model":{"identity":spine::PACKAGE_IDENTITY},
        "populations":[{"population":"ix://example/config-version/config_history",
                        "complete":true,"objects":objects}]
    }));
    let path = case.json("plan-accounting.json",&json!({"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":{
        "program":{"source":{"file":"world.native","authority":"run-contracts",
            "identity":"contracts:packing","document":"Packing","formal_revision":1}},
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"domain.json",
            "authority":"test","identity":"domain","document":"Domain","formal_revision":1}}],
        "verification_plan":{"plan":"Release","initial":"initial.json","emit":true,"execute":true},
        "requirements":{"backend":"en-1"}
    }}));
    let phase = Phase::Limit(SettingName::Accounting(AccountingSetting::WorkUnits), 0);
    let outcome = phase.with_overrides(|overrides| {
        Outcome::run(command::run(&command::RunRequest {
            overrides,
            cancel: Some(&filament_exact::Cancel::new()),
            ..command::RunRequest::new(&path, &Fr290)
        }))
    });
    assert_eq!(outcome.exit, 22, "{}", outcome.value);
    let step = &outcome.value["verification_plan"]["dispositions"]["safe"];
    assert_eq!(step["status"], "incomplete", "{}", outcome.value);
    let diagnostic = &step["result"]["diagnostics"][0];
    assert_eq!(diagnostic["code"], "stage_limit_exceeded", "{step}");
    assert_eq!(diagnostic["cause"], "work-budget-exceeded", "{step}");
    let message = diagnostic["message"]
        .as_str()
        .expect("output retention message");
    assert!(message.contains("accounting.work_units"), "{message}");
    assert!(!message.contains("Work {"), "{message}");
    assert_eq!(
        diagnostic["details"]["setting"], "accounting.work_units",
        "{diagnostic}"
    );
    assert_eq!(
        diagnostic["details"],
        json!({
            "kind": "work-budget-exceeded", "setting": "accounting.work_units",
            "bound": "0", "actual": "1",
        }),
        "{diagnostic}"
    );
}
