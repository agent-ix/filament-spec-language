// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2474: `fsl export <request>` at the command surface the driver calls
//! (`command::run` with `--output` and `--limit` as request overrides):
//! an assembled export, a below-floor refusal, an exhausted output budget,
//! output protection, limit refusals, and odd input.

use fsl_command::command::{ExportSelection, RequestOverrides};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use super::{export, Case, INVALID_UTF8};

/// The Counter unit: one model invariant the export obligation names.
pub(super) const COUNTER: &str = include_str!("../../fixtures/cli-contract/counter.native");

const MODEL: &[u8] = include_bytes!("../../fixtures/cli-contract/counter.semantic-ir.json");
const NATIVE_MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "test/counter";
object Counter {
  value: Int[0, 5];
  operation inc() modifies self.value;
}
population counters: Counter;
"#;

pub(super) fn member() -> Value {
    json!({"profile": "filament.output.tla2/v1", "obligations": ["Bounded"],
        "minimum_fidelity": "any", "initial": "start.json"})
}

/// Write the model, the initial snapshot and the unit `source` into `case`
/// and return the `native-run/1` request that exports under `member`.
pub(super) fn counter_request(case: &Case, source: &[u8], member: Value) -> Value {
    case.write("unit.native", source);
    case.write("counter.json", MODEL);
    case.json(
        "start.json",
        &json!({"format": "filament.state.snapshot/v1",
            "identity": {"authority": "contracts", "identity": "queue-start"},
            "observation": "current", "model": {"identity": "test/counter"},
            "anchor": {"kind": "initialization", "name": "queue-start"},
            "populations": [{"population": "ix://test/counter/counters", "complete": true,
                "objects": [{"key": "queue-east", "type": "ix://test/counter/Counter",
                    "fields": {"value": {"integer": "0"}}}]}]}),
    );
    json!({"format": "native-run/1", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "counter.json",
            "authority": "contracts", "identity": "counter-reference",
            "document": "CounterInput", "formal_revision": 1}}],
        "program": {"source": {"file": "unit.native", "authority": "export-contracts",
            "identity": "contracts:counter", "document": "Counter", "formal_revision": 1}},
        "export": member}})
}

fn native_model_counter_request(case: &Case, source: &[u8], member: Value) -> std::path::PathBuf {
    let mut request = counter_request(case, source, member);
    case.write("counter.native", NATIVE_MODEL.as_bytes());
    request["request"]["models"] = json!([{
        "format": "native-model-unit/1",
        "source": {"file": "counter.native", "authority": "contracts",
            "identity": "counter-native", "document": "CounterUnit", "formal_revision": 1}
    }]);
    case.json("export.json", &request)
}

fn braking(source: &[u8], member: Value) -> (Case, std::path::PathBuf) {
    let case = Case::new();
    let request = counter_request(&case, source, member);
    let path = case.json("export.json", &request);
    (case, path)
}

fn plain(path: &std::path::Path) -> super::Outcome {
    export(path, &RequestOverrides::default())
}

fn export_with_read_storage_limit(path: &std::path::Path, bound: u64) -> super::Outcome {
    let limits =
        std::collections::BTreeMap::from([(fsl_foundation::Setting::I2ReadStorageBytes, bound)]);
    export(
        path,
        &RequestOverrides {
            limits: Some(&limits),
            ..RequestOverrides::default()
        },
    )
}

fn has_read_storage_refusal(outcome: &super::Outcome) -> bool {
    outcome.document["diagnostics"]
        .as_array()
        .into_iter()
        .flatten()
        .any(|diagnostic| diagnostic["details"]["stop"]["setting"] == "i2.read_storage_bytes")
}

fn minimum_read_storage_bound(mut is_refused: impl FnMut(u64) -> bool) -> u64 {
    let mut high = 1_u64;
    while is_refused(high) {
        assert!(
            high < 16_777_216,
            "fixture exceeds the published byte default"
        );
        high *= 2;
    }
    let mut low = 0;
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        if is_refused(middle) {
            low = middle;
        } else {
            high = middle;
        }
    }
    high
}

/// FR-286-AC-22: an assembled export writes one `export` outcome,
/// success at S4, `result.kind` `exported`, exit 0.
#[test]
#[trace("FR-286-AC-22")]
fn an_assembled_export_exits_0() {
    let (_case, path) = braking(COUNTER.as_bytes(), member());
    let outcome = plain(&path);
    let document = outcome.expect("export", "success", 0);
    assert_eq!(document["last_stage"], "S4", "{document}");
    assert_eq!(document["result"]["kind"], "exported", "{document}");
}

/// FR-756-AC-3: a native model-unit refusal names the supported JSON model route.
#[test]
#[trace("FR-756-AC-3")]
fn an_export_names_the_supported_model_input_for_a_native_model_unit() {
    let case = Case::new();
    let mut export = member();
    export["output"] = json!({"file": "counter.tla"});
    let path = native_model_counter_request(&case, COUNTER.as_bytes(), export);
    let outcome = plain(&path);
    let document = outcome.expect("export", "unsupported", 21);
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], "unimplemented_capability", "{document}");
    let message = diagnostic["message"]
        .as_str()
        .expect("the unsupported diagnostic has a message");
    assert!(message.contains("native-model-unit/1"), "{message}");
    assert!(message.contains("semantic-ir/2.0.0"), "{message}");
    assert!(message.contains("JSON package"), "{message}");
    assert_eq!(
        document["result"]["export"]["refusal"]["construct"],
        "model/package"
    );
    assert!(!case.path("counter.tla").exists());
}

const BOOLEAN_PARAMETER_COUNTER: &str = r#"language "ix:native" edition "1-draft";
profile m = "filament.model.complete/v1";
profile t = "filament.temporal.infinite-trace/v1";
model Counter = "test/counter";
pre AcceptInput using m on Counter::Counter::inc { enabled or self.value = 0 }
post SetValue using m on Counter::Counter::inc {
  (enabled implies self.value = 1) and (not enabled implies self.value = 0)
}
temporal Bounded using t over (c: Counter::Counter) clock "model-steps" on origin {
  always holds(c.value <= 1)
}
"#;

fn boolean_parameter_request(case: &Case, source: &str, profile: &str) -> Value {
    let request = counter_request(
        case,
        source.as_bytes(),
        json!({"profile": profile, "obligations": ["Bounded"], "initial": "start.json"}),
    );
    let mut model: Value = serde_json::from_slice(MODEL).unwrap();
    let identity = "ix://test/counter/Counter/inc/enabled";
    let operation = &mut model["types"][1]["operations"][0];
    operation["params"] = json!([{
        "identity": identity,
        "name": "enabled",
        "typeRef": "ix://filament/native/Boolean",
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}}
    }]);
    operation["returns"] = json!({
        "typeRef": "ix://filament/native/Boolean",
        "nullable": false,
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true}
    });
    case.json("counter.json", &model);
    request
}

fn export_boolean_parameter(profile: &str, extension: &str) -> String {
    let case = Case::new();
    let request = boolean_parameter_request(&case, BOOLEAN_PARAMETER_COUNTER, profile);
    let filename = format!("counter.{extension}");
    let target = case.path(&filename);
    let path = case.json("export.json", &request);
    let outcome = selected_export(
        &path,
        &RequestOverrides {
            output: Some(&target),
            ..RequestOverrides::default()
        },
    );
    let document = outcome.expect("export", "success", 0);
    let export = &document["result"]["export"];
    assert_eq!(export["status"], "assembled", "{document}");
    assert_eq!(export["mapping_profile_id"], profile);
    let text = export["target_text"].as_str().unwrap();
    assert_eq!(std::fs::read(target).unwrap(), text.as_bytes());
    let records = export["records"].as_array().unwrap();
    assert_eq!(records.len(), 1, "{records:?}");
    let record = &records[0];
    assert_eq!(record["obligation"], "Bounded");
    assert_eq!(record["disposition"], "preserved", "{record}");
    assert_eq!(record["conditions"], json!([]));
    assert_eq!(record["causes"], json!([]));
    let regions = record["regions"].as_array().unwrap();
    assert!(!regions.is_empty(), "{record}");
    for region in regions {
        let start = usize::try_from(region[0].as_u64().unwrap()).unwrap();
        let end = usize::try_from(region[1].as_u64().unwrap()).unwrap();
        assert!(!text[start..end].is_empty(), "{region}");
        let comment = text[..start].lines().last().unwrap();
        assert!(comment.contains("fsl: "), "{comment}");
        assert!(
            comment.contains("export-contracts/contracts:counter:"),
            "{comment}"
        );
    }
    text.to_owned()
}

fn selected_export(path: &std::path::Path, overrides: &RequestOverrides<'_>) -> super::Outcome {
    use fsl_command::command::{run, RunRequest};
    match run(&mut RunRequest {
        export: Some(ExportSelection::Ordinary),
        overrides: *overrides,
        ..RunRequest::new(path, &mut crate::negotiation::Fr290)
    }) {
        Ok(result) => super::Outcome::from_document(&result.outcome.unwrap(), result.exit_code),
        Err(error) => super::Outcome::refusal(&error),
    }
}

#[test]
#[trace("TC-2106", "FR-756-AC-4")]
fn boolean_parameter_exports_tla_transition_and_fidelity() {
    let text = export_boolean_parameter("filament.output.tla2/v1", "tla");
    assert!(
        text.contains("p_enabled \\in BOOLEAN : op_Counter_inc(r_self, p_enabled)"),
        "{text}"
    );
    assert!(
        text.contains("p_enabled \\/ (v_Counter[r_self].fld_value = 0)"),
        "{text}"
    );
    assert!(
        text.contains("p_enabled => (v_Counter'[r_self].fld_value = 1)"),
        "{text}"
    );
    assert!(
        text.contains("~p_enabled => (v_Counter'[r_self].fld_value = 0)"),
        "{text}"
    );
}

#[test]
#[trace("TC-2106", "FR-756-AC-4")]
fn boolean_parameter_exports_lean_transition_and_fidelity() {
    let text = export_boolean_parameter("filament.output.lean4/v1", "lean");
    assert!(text.contains("(p_enabled : Bool) : Prop :="), "{text}");
    assert!(
        text.contains("exists p_enabled, op_Counter_inc s s' r_self p_enabled"),
        "{text}"
    );
    assert!(
        text.contains("(p_enabled = true) \\/ ((F_get_Counter r_self s.v_Counter).fld_value = 0)"),
        "{text}"
    );
    assert!(
        text.contains("(p_enabled = true) -> ((F_get_Counter r_self s'.v_Counter).fld_value = 1)"),
        "{text}"
    );
    assert!(
        text.contains(
            "Not (p_enabled = true) -> ((F_get_Counter r_self s'.v_Counter).fld_value = 0)"
        ),
        "{text}"
    );
}

#[test]
#[trace("TC-2106", "FR-756-AC-4")]
fn boolean_parameter_export_refuses_a_referenced_operation_result() {
    let source =
        BOOLEAN_PARAMETER_COUNTER.replace("(enabled implies self.value = 1)", "(result = enabled)");
    for profile in ["filament.output.tla2/v1", "filament.output.lean4/v1"] {
        let case = Case::new();
        let request = boolean_parameter_request(&case, &source, profile);
        let target = case.path("exported");
        let outcome = selected_export(
            &case.json("export.json", &request),
            &RequestOverrides {
                output: Some(&target),
                ..RequestOverrides::default()
            },
        );
        let document = outcome.expect("export", "unsupported", 21);
        assert_eq!(
            document["result"]["export"]["refusal"]["construct"],
            "value/parameter"
        );
        let diagnostic = outcome.diagnostic("unimplemented_capability");
        let message = diagnostic["message"].as_str().unwrap();
        assert!(message.contains("reads the operation result"), "{message}");
        assert!(!target.exists());
    }
}

#[test]
#[trace("FR-276-AC-7", "FR-620-AC-6", "FR-810-AC-2")]
fn export_publication_samples_the_deadline_and_preserves_a_committed_target() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_command::command::{self, DeadlineCheckpoint, ExportSelection, RunRequest};
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    };
    use std::time::Duration;

    for explicit in [false, true] {
        for file in [false, true] {
            for expire in [false, true] {
                let mut export = member();
                if file {
                    export["output"] = json!({"file":"counter.tla"});
                }
                let (case, path) = braking(COUNTER.as_bytes(), export);
                let target = case.path("counter.tla");
                let reached = Arc::new(AtomicBool::new(false));
                let observed = reached.clone();
                let published_target = target.clone();
                let now = Arc::new(move |checkpoint| {
                    if checkpoint == DeadlineCheckpoint::RunPublication {
                        observed.store(true, Ordering::Relaxed);
                    }
                    // The clock may reach its deadline after a successful
                    // file link. The publication decision was already made.
                    Duration::from_millis(
                        if (expire && observed.load(Ordering::Relaxed)) || published_target.exists()
                        {
                            100
                        } else {
                            0
                        },
                    )
                });
                let cancel = Cancel::new();
                let mut request = RunRequest::new(&path, crate::negotiation::fr290());
                request.cancel = Some(&cancel);
                request.limits.deadline_ms = Some(100);
                request.export = explicit.then_some(ExportSelection::Ordinary);
                let result = command::run_with_test_clock(&mut request, now.clone());
                assert!(
                    reached.load(Ordering::Relaxed),
                    "the assembled export reached final publication"
                );
                if expire {
                    let error =
                        result.expect_err("an expired export publishes no result or target");
                    assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
                    assert_eq!(error.category().exit_code(), 22);
                    let document: Value = serde_json::from_slice(
                        &fsl_command::outcome_format::outcome_document_bytes(
                            &error.outcome_document(),
                        )
                        .unwrap(),
                    )
                    .unwrap();
                    assert_eq!(document["operation"], "export", "{document}");
                    assert_eq!(
                        document["diagnostics"][0]["cause"], "deadline",
                        "{document}"
                    );
                    assert!(document["result"].is_null(), "{document}");
                    assert!(!target.exists());
                } else {
                    let outcome =
                        result.expect("an export completed within its publication window");
                    assert_eq!(cancel.cause(), None);
                    assert_eq!(outcome.exit_code, 0);
                    assert_eq!(target.is_file(), file);
                    if file {
                        assert_eq!(now(DeadlineCheckpoint::Elapsed), Duration::from_millis(100));
                        cancel.cancel(CancelCause::Requested);
                        assert!(target.is_file());
                    }
                    let document: Value = serde_json::from_slice(
                        &fsl_command::outcome_format::outcome_document_bytes(
                            outcome.outcome.as_ref().unwrap(),
                        )
                        .unwrap(),
                    )
                    .unwrap();
                    assert_eq!(document["result"]["kind"], "exported", "{document}");
                }
            }
        }
    }
}

#[test]
#[trace("FR-276-AC-7", "FR-810-AC-2")]
fn an_export_deadline_after_staging_begins_stops_before_the_target_link() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_command::command::{self, DeadlineCheckpoint, ExportSelection, RunRequest};
    use std::sync::{
        atomic::{AtomicBool, AtomicU64, Ordering},
        Arc,
    };
    use std::time::Duration;

    for expire_at in [
        None,
        Some(DeadlineCheckpoint::FileStaging),
        Some(DeadlineCheckpoint::RunPublication),
    ] {
        let mut export = member();
        export["output"] = json!({"file":"counter.tla"});
        let (case, path) = braking(COUNTER.as_bytes(), export);
        let target = case.path("counter.tla");
        let observed_staging = Arc::new(AtomicBool::new(false));
        let observed_publication = Arc::new(AtomicBool::new(false));
        let staged = observed_staging.clone();
        let publication = observed_publication.clone();
        let staged_directory = case.path("");
        let observed_target = target.clone();
        let elapsed = Arc::new(AtomicU64::new(0));
        let now = elapsed.clone();
        let clock = Arc::new(move |checkpoint| {
            if matches!(
                checkpoint,
                DeadlineCheckpoint::FileStaging | DeadlineCheckpoint::RunPublication
            ) {
                let has_staged_bytes = std::fs::read_dir(&staged_directory).unwrap().any(|entry| {
                    let entry = entry.unwrap();
                    entry
                        .file_name()
                        .to_string_lossy()
                        .starts_with(".counter.tla.")
                        && entry.metadata().unwrap().len() > 0
                });
                if checkpoint == DeadlineCheckpoint::FileStaging && has_staged_bytes {
                    staged.store(true, Ordering::Relaxed);
                }
                if checkpoint == DeadlineCheckpoint::RunPublication {
                    assert!(
                        has_staged_bytes,
                        "publication is sampled only after the complete file was staged"
                    );
                    assert!(!observed_target.exists(), "the target has not been linked");
                    publication.store(true, Ordering::Relaxed);
                }
                if expire_at == Some(checkpoint) && has_staged_bytes {
                    now.store(100, Ordering::Relaxed);
                }
            }
            Duration::from_millis(now.load(Ordering::Relaxed))
        });
        let cancel = Cancel::new();
        let mut request = RunRequest::new(&path, crate::negotiation::fr290());
        request.cancel = Some(&cancel);
        request.limits.deadline_ms = Some(100);
        request.export = Some(ExportSelection::Ordinary);
        let result = command::run_with_test_clock(&mut request, clock);
        assert!(
            observed_staging.load(Ordering::Relaxed),
            "the staging poll sees actual written bytes"
        );
        assert_eq!(
            observed_publication.load(Ordering::Relaxed),
            expire_at != Some(DeadlineCheckpoint::FileStaging)
        );
        assert!(std::fs::read_dir(case.path("")).unwrap().all(|entry| !entry
            .unwrap()
            .file_name()
            .to_string_lossy()
            .starts_with(".counter.tla.")));
        if expire_at.is_some() {
            let error = result.expect_err("the expired staging operation cannot link its target");
            assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
            assert_eq!(error.category().exit_code(), 22);
            let document: Value = serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                    .unwrap(),
            )
            .unwrap();
            assert_eq!(document["operation"], "export", "{document}");
            assert_eq!(
                document["diagnostics"][0]["cause"], "deadline",
                "{document}"
            );
            assert!(document["result"].is_null(), "{document}");
            assert!(!target.exists());
        } else {
            let result = result.expect("the timely control links its complete output");
            assert_eq!(cancel.cause(), None);
            assert_eq!(result.exit_code, 0);
            assert!(std::fs::metadata(&target).unwrap().len() > 0);
        }
    }
}

/// FR-255-AC-51: source export charges its generated package's measured
/// strict-read heap bytes to the caller's independent byte setting.
#[test]
#[trace("TC-721", "TC-3300", "FR-255-AC-51", "FR-286-AC-42")]
fn source_export_honors_exact_strict_read_storage_bounds() {
    let (_case, path) = braking(COUNTER.as_bytes(), member());
    let minimum = minimum_read_storage_bound(|bound| {
        has_read_storage_refusal(&export_with_read_storage_limit(&path, bound))
    });
    assert!(minimum > 0);

    // An export keeps the catalog category of `stage_limit_exceeded`, exit 22
    // (FSpec FR-255-AC-51, FR-286-AC-42); only a plan request's reader limit
    // refuses at exit 20 (FSpec FR-805-AC-13).
    for bound in [0, minimum - 1] {
        let outcome = export_with_read_storage_limit(&path, bound);
        let refusal = outcome.refused("export", 22, "stage_limit_exceeded");
        let details = &refusal["details"];
        let stop = &details["stop"];
        assert_eq!(
            stop["setting"], "i2.read_storage_bytes",
            "{}",
            outcome.document
        );
        assert_eq!(stop["bound"], bound.to_string());
        assert_eq!(stop["cause"], "storage-limit");
        assert_eq!(stop["needed"]["kind"], "exact");
        assert_eq!(stop["needed"]["unit"], "bytes");
        let needed = stop["needed"]["amount"]
            .as_str()
            .unwrap()
            .parse::<u64>()
            .unwrap();
        assert!(needed > bound);
        if bound == minimum - 1 {
            assert_eq!(needed, minimum);
        }
        for key in ["kind", "bound", "actual", "setting"] {
            assert!(details.get(key).is_none(), "{details}");
        }
        if !stop["location"].is_null() {
            assert!(
                stop["location"]
                    .as_str()
                    .is_some_and(|path| path.starts_with('/')),
                "package pointer must remain an RFC 6901 path: {}",
                outcome.document
            );
        }
    }

    let exact = export_with_read_storage_limit(&path, minimum);
    exact.expect("export", "success", 0);
    assert!(!has_read_storage_refusal(&exact), "{}", exact.document);
}

/// A genuine assembled package binds, then an absent tool settles the typed
/// `tool-unavailable` evidence result (FR-1022-AC-8, AC-20) naming that package,
/// without claiming proof verification.
#[test]
#[trace("FR-1022-AC-3", "FR-1022-AC-8")]
fn an_assembled_package_reaches_the_typed_evidence_result() {
    use fsl_command::command::{run, ExportSelection, RunLimits};

    let (case, path) = braking(COUNTER.as_bytes(), member());
    let ordinary = plain(&path);
    let exported = ordinary.expect("export", "success", 0);
    let package = &exported["result"]["export"]["package"];
    assert!(package.is_object(), "{exported}");
    let mut input: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    input["request"].as_object_mut().unwrap().remove("export");
    input["request"]["export_evidence"] = json!({
        "package": package, "obligation": "Bounded", "tool": "tlc", "export": member(),
        "artifact": "not-read-until-settlement-is-implemented.cfg"
    });
    let path = case.json("evidence.json", &input);
    assert!(
        ["FSL_TOOL_JAVA", "FSL_TOOL_TLA2TOOLS"]
            .iter()
            .all(|name| std::env::var_os(name).is_none()),
        "the evidence oracle assumes a host with neither FSL_TOOL_JAVA nor FSL_TOOL_TLA2TOOLS"
    );
    let result = run(&mut fsl_command::command::RunRequest {
        export: Some(ExportSelection::Evidence),
        limits: RunLimits::default(),
        overrides: RequestOverrides::default(),
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .unwrap();
    assert_eq!(result.exit_code, 21);
    assert!(result.outcome.is_none(), "no outcome document");
    let document = &result.value.as_value()["export_evidence"];
    assert_eq!(document["value"], "unsupported", "{document}");
    assert_eq!(document["tool"], "tlc", "{document}");
    assert_eq!(
        document["diagnostics"][0]["code"], "tool-unavailable",
        "{document}"
    );
    assert_eq!(&document["package"], package, "{document}");
    assert!(
        !document.to_string().contains("unimplemented_capability"),
        "{document}"
    );

    let generic = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .unwrap();
    assert_eq!(generic.exit_code, 21);
    assert_eq!(generic.value.as_value(), result.value.as_value());
}

/// Explicit selection retains FSL's dependent bounds, output ownership and stage limits.
#[test]
#[trace("TC-104")]
fn explicit_export_selection_preserves_bounds_and_output_overrides() {
    use fsl_command::command::{run, ExportSelection, RunLimits};

    let (case, path) = braking(COUNTER.as_bytes(), member());
    let target = case.path("selected.tla");
    let overrides = RequestOverrides {
        output: Some(&target),
        ..RequestOverrides::default()
    };
    let limited = run(&mut fsl_command::command::RunRequest {
        export: Some(ExportSelection::Ordinary),
        limits: RunLimits {
            dependent_bytes: 1,
            ..RunLimits::default()
        },
        overrides,
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .unwrap_err();
    assert_eq!(limited.category().exit_code(), 22);
    assert!(!target.exists());

    let spine = std::collections::BTreeMap::from([(fsl_foundation::Setting::ExportOutputBytes, 1)]);
    let exhausted = run(&mut fsl_command::command::RunRequest {
        export: Some(ExportSelection::Ordinary),
        limits: RunLimits::default(),
        overrides: RequestOverrides {
            limits: Some(&spine),
            ..overrides
        },
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .unwrap();
    assert_eq!(exhausted.exit_code, 22);
    assert!(!target.exists());

    let result = run(&mut fsl_command::command::RunRequest {
        export: Some(ExportSelection::Ordinary),
        limits: RunLimits::default(),
        overrides,
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .unwrap();
    assert_eq!(result.exit_code, 0);
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&result.outcome.unwrap()).unwrap(),
    )
    .unwrap();
    assert_eq!(document["result"]["kind"], "exported");
    let text = document["result"]["export"]["target_text"]
        .as_str()
        .unwrap();
    assert_eq!(std::fs::read(target).unwrap(), text.as_bytes());
}

/// `--output <file>`: the override writes the target, and a second run over
/// the existing path refuses `invalid-request`, exit 20, `last_stage` null,
/// leaving the bytes unchanged.
#[test]
#[trace("FR-286-AC-22")]
fn output_override_writes_once_and_never_overwrites() {
    let (case, path) = braking(COUNTER.as_bytes(), member());
    let target = case.path("counter.tla");
    let overrides = RequestOverrides {
        output: Some(&target),
        ..RequestOverrides::default()
    };
    export(&path, &overrides).expect("export", "success", 0);
    let bytes = std::fs::read(&target).expect("the target file");
    assert!(!bytes.is_empty());

    let again = export(&path, &overrides);
    again.refused("export", 20, "invalid-request");
    assert!(again.document["last_stage"].is_null(), "{}", again.document);
    assert_eq!(std::fs::read(&target).unwrap(), bytes);
}

/// `--output` beside an `export.output` member refuses, exit 20, and writes
/// neither file.
#[test]
fn output_override_beside_an_output_member_refuses() {
    let mut with_output = member();
    with_output["output"] = json!({"file": "member.tla"});
    let (case, path) = braking(COUNTER.as_bytes(), with_output);
    let target = case.path("flag.tla");
    let overrides = RequestOverrides {
        output: Some(&target),
        ..RequestOverrides::default()
    };
    let outcome = export(&path, &overrides);
    let refusal = outcome.refused("export", 20, "invalid-request");
    let text = refusal.to_string();
    assert!(
        text.contains("output") && text.contains("--output"),
        "{refusal}"
    );
    assert!(!target.exists());
    assert!(!case.path("member.tla").exists());
}

/// FR-1015-AC-6: a refused record fails the default fidelity floor, the export is
/// unsupported, exit 21, and writes no file.
#[test]
#[trace("FR-1015-AC-6")]
fn an_export_below_its_floor_is_unsupported() {
    let mut floor = member();
    floor.as_object_mut().unwrap().remove("minimum_fidelity");
    floor["output"] = json!({"file": "m.tla"});
    floor["obligations"] = json!(["Nope", "Bounded"]);
    let (case, path) = braking(COUNTER.as_bytes(), floor);
    plain(&path).expect("export", "unsupported", 21);
    assert!(!case.path("m.tla").exists());
}

/// FR-1015-AC-2 (`--limit export.output_bytes=1`): the override stops the
/// export `incomplete`, exit 22, with no file; the same setting in the
/// member and the override refuses, exit 20.
#[test]
#[trace("FR-1015-AC-2", "FR-255-AC-22")]
fn the_output_byte_limit_is_reached_through_the_override() {
    let (case, path) = braking(COUNTER.as_bytes(), member());
    let target = case.path("limited.tla");
    let limits =
        std::collections::BTreeMap::from([(fsl_foundation::Setting::ExportOutputBytes, 1)]);
    let overrides = RequestOverrides {
        output: Some(&target),
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let limited_run = export(&path, &overrides);
    limited_run.expect("export", "incomplete", 22);
    assert!(
        limited_run
            .document
            .to_string()
            .contains("export.output_bytes"),
        "{}",
        limited_run.document
    );
    assert!(!target.exists());

    let mut limited = member();
    limited["limits"] = json!({"export.output_bytes": 1});
    let (_case, path) = braking(COUNTER.as_bytes(), limited);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let outcome = export(&path, &overrides);
    let refusal = outcome.refused("export", 20, "invalid-request");
    let text = refusal.to_string();
    assert!(
        text.contains("limits") && text.contains("export.output_bytes"),
        "{refusal}"
    );
}

/// a `limits` entry that is not a setting name refuses
/// `invalid-request`, exit 20.
#[test]
#[trace("FR-1015-AC-2")]
fn an_unknown_limit_name_refuses() {
    let mut unknown = member();
    unknown["limits"] = json!({"output_bytes": 1});
    let (_case, path) = braking(COUNTER.as_bytes(), unknown);
    let outcome = plain(&path);
    let refusal = outcome.refused("export", 20, "invalid-request");
    assert!(refusal.to_string().contains("output_bytes"), "{refusal}");
}

/// invalid UTF-8 in the program, and a missing, a directory and an
/// empty request operand, each refuse, exit 20, with one diagnostic.
#[test]
#[trace("FR-001-AC-3")]
fn odd_input_refuses() {
    let (case, path) = braking(INVALID_UTF8, member());
    plain(&path).expect("export", "refusal", 20);
    std::fs::create_dir_all(case.path("folder")).unwrap();
    for path in [
        case.path("absent.json"),
        case.path("folder"),
        case.write("empty.json", b""),
    ] {
        let outcome = plain(&path);
        outcome.expect("execute", "refusal", 20);
        assert_eq!(
            outcome.document["diagnostics"].as_array().map(Vec::len),
            Some(1),
            "{}",
            outcome.document
        );
    }
}

/// FR-1015-AC-18: `call_site`, `output` and `handoff` are compile members; an
/// export request that carries one at the top level refuses `invalid-request`
/// naming it, exit 20, and writes no file.
#[test]
#[trace("TC-3213", "FR-1015-AC-18")]
fn a_compile_only_member_beside_an_export_refuses_naming_it() {
    let members = [
        (
            "call_site",
            json!({"kind": "imported-function", "library": "test/units", "function": "big"}),
        ),
        ("output", json!({"package": "out.json"})),
        (
            "handoff",
            json!({"directory": "handoff", "package_name": "parcel",
                "native_join": {"storage": 1_u64 << 24}}),
        ),
    ];
    for (name, value) in members {
        let case = Case::new();
        let mut request = counter_request(&case, COUNTER.as_bytes(), member());
        request["request"][name] = value;
        let outcome = plain(&case.json("export.json", &request));
        let refusal = outcome.refused("export", 20, "invalid-request");
        assert!(refusal.to_string().contains(name), "{name}: {refusal}");
        assert!(
            outcome.document["last_stage"].is_null(),
            "{}",
            outcome.document
        );
        assert!(!case.path("out.json").exists() && !case.path("handoff").exists());
    }
}
