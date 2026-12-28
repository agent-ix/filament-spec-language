// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4099: the library prove entry shares FR-520 input and FSL's provider,
//! package, terminal and outcome writers with analyze.

use filament_exact::Cancel;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, CommandLimits, RunLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::sync::Arc;

use super::Case;

const MODEL: &[u8] = include_bytes!("../../fixtures/cli-contract/counter.semantic-ir.json");
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile values = \"filament.value.complete/v1\";\n\
    profile paths = \"filament.temporal.infinite-trace/v1\";\n\
    model Queue = \"test/counter\";\n\
    temporal WithinCapacity using paths over (q: Queue::Counter) clock \"model-steps\" on origin {\n\
      always holds(q.value <= 3)\n\
    }\n\
    function Positive using values(n: Int[0, 3]): Boolean pure { n >= 0 }\n";

fn proof_eligible_source() -> String {
    format!(
        "{SOURCE}\
         refinement Ref using paths abstract Queue concrete Queue {{\
           population Queue::counters from Queue::counters;\
           object Queue::Counter from Queue::Counter {{ value = self.value; }}\
           step Queue::Counter::inc -> Queue::Counter::inc(self);\
         }}\n"
    )
}

fn model_selection() -> Value {
    json!({"format":"semantic-ir/2.0.0","source":{"file":"counter.json",
        "authority":"contracts","identity":"counter-reference",
        "document":"CounterInput","formal_revision":1}})
}

fn source_selection() -> Value {
    json!({"file":"workflow.fsl","authority":"contracts","identity":"qsl-4099-workflow",
        "document":"ProveWorkflow","formal_revision":1})
}

fn start() -> Value {
    json!({"format":"filament.state.snapshot/v1",
        "identity":{"authority":"contracts","identity":"queue-start"},
        "observation":"current","model":{"identity":"test/counter"},
        "anchor":{"kind":"initialization","name":"queue-start"},
        "populations":[{"population":"ix://test/counter/counters","complete":true,
            "objects":[{"key":"queue-east","type":"ix://test/counter/Counter",
                "fields":{"value":{"integer":"0"}}}]}]})
}

fn prove_request(package: bool) -> Value {
    let subject = if package {
        json!({"package":{"directory":"handoff"}})
    } else {
        json!({"program":{"source":source_selection()}})
    };
    let mut request = json!({
        "models":[model_selection()],
        "documents":[{"file":"start.json"}],
        "items":[{"claim":"WithinCapacity"}]
    });
    request
        .as_object_mut()
        .unwrap()
        .extend(subject.as_object().unwrap().clone());
    json!({"format":"native-prove/1","request":request})
}

fn prove_request_for_backend(backend: &str) -> (Case, std::path::PathBuf) {
    let (case, path) = prepare_source_case();
    let bytes = std::fs::read(path).expect("prove request was written");
    let mut request: Value = serde_json::from_slice(&bytes).expect("prove request is JSON");
    request["request"]["items"][0]["backend"] = json!(backend);
    let path = case.json(&format!("prove-{backend}.json"), &request);
    (case, path)
}

fn prepare_source_case() -> (Case, std::path::PathBuf) {
    let case = Case::new();
    case.write("workflow.fsl", SOURCE.as_bytes());
    case.write("counter.json", MODEL);
    case.json("start.json", &start());
    let path = case.json("prove.json", &prove_request(false));
    (case, path)
}

fn assert_prove_result(result: &command::ProveResult) {
    assert_eq!(result.exit_code, 0, "{}", result.outcome.as_json());
    assert_eq!(result.outcome.operation(), fsl_replay::Operation::Prove);
    assert_eq!(result.outcome.category(), "success");
    assert_eq!(result.outcome.items().len(), 1);
    assert_eq!(result.outcome.items()[0]["result"], "proved");
    assert_eq!(result.outcome.items()[0]["record"]["settled_by"], "result");
    assert_eq!(result.outcome.items()[0]["record"]["result"], "proved");
    assert!(result.outcome.items()[0]["record"]["basis"].is_object());
    assert!(result.outcome.items()[0]["record"]["certification"].is_string());
    assert!(result.outcome.registry().is_some());
    assert_eq!(result.outcome.aggregate().unwrap()["status"], "complete");
    assert!(result.outcome.aggregate().unwrap()["gaps"]
        .as_array()
        .unwrap()
        .is_empty());
    let bytes = result.outcome.to_bytes().unwrap();
    let canonical = fsl_foundation::canonical_json::encode(&result.outcome.as_json()).unwrap();
    assert_eq!(bytes, canonical);
}

#[test]
#[trace("FSpec-FR-833-AC-2", "FR-620-AC-19")]
fn prove_observer_acknowledges_the_complete_native_inventory_before_launch() {
    let (case, _) = prepare_source_case();
    case.write("workflow.fsl", proof_eligible_source().as_bytes());
    let compile = case.json(
        "compile-observed.json",
        &json!({
            "format":"native-compile/1",
            "request":{
                "models":[model_selection()], "program":{"source":source_selection()},
                "output":{"package":"package.json"},
                "handoff":{"directory":"handoff","package_name":"prove-observer",
                    "native_join":{"storage":16777216_u64}}
            }
        }),
    );
    command::compile(&command::CompileRequest::new(&compile)).expect("checked handoff");

    for package in [false, true] {
        let mut request = prove_request(package);
        request["request"]["deadline_ms"] = 30_000.into();
        // Package intake cannot infer whether a missing name denotes one of
        // the handoff's unnamed claims. Select a known temporal clause with
        // an inapplicable capability to produce the early Package disposition.
        let sibling = if package {
            json!({"claim":"WithinCapacity","kind":"composition"})
        } else {
            json!({"claim":"Missing","kind":"value-validity","backend":"opaque"})
        };
        request["request"]["items"] = json!([
            {"claim":"Positive","kind":"value-validity","backend":"opaque"},
            sibling
        ]);
        let sibling_name = request["request"]["items"][1]["claim"].as_str().unwrap();
        let path = case.json(&format!("observed-{package}.json"), &request);
        let mut pre_engine_item = None;
        for (accept, interrupt) in [
            (true, None),
            (false, None),
            (
                true,
                Some((filament_exact::CancelCause::Requested, "requested")),
            ),
            (
                true,
                Some((filament_exact::CancelCause::Deadline, "deadline")),
            ),
        ] {
            let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
            let mut observations = 0;
            let cancel = Cancel::new();
            let settled = command::prove_with_admission_observer(
                &path,
                RunLimits::default(),
                &CommandLimits::prove(),
                &mut crate::negotiation::Fr290,
                vec![proof_backend("opaque", Arc::clone(&recorded))],
                &ProviderOptions::default(),
                command::ProveRunControls {
                    require_certified: None,
                    cancel: &cancel,
                },
                &mut |admission| {
                    observations += 1;
                    assert!(recorded.lock().unwrap().is_empty());
                    let [checked, unresolved] = admission.members else {
                        panic!("both resolved request rows must reach the observer");
                    };
                    assert_eq!(checked.request_index.get(), 0);
                    assert_eq!(checked.claim_name.as_deref(), Some("Positive"));
                    assert!(checked.occurrence.is_some());
                    assert_eq!(
                        checked.owning_model.as_ref().map(|model| model.as_str()),
                        Some("test/counter")
                    );
                    assert!(checked.component_package.is_none());
                    assert_eq!(unresolved.request_index.get(), 1);
                    assert_eq!(unresolved.claim_name.as_deref(), Some(sibling_name));
                    assert!(unresolved.occurrence.is_none());
                    assert!(unresolved.owning_model.is_none());
                    assert!(unresolved.component_package.is_none());
                    let mut selected = admission.selection.indexed_providers();
                    let (index, backend) = selected
                        .next()
                        .expect("the checked item selects a provider");
                    assert_eq!(index, checked.request_index);
                    assert_eq!(backend.id().as_str(), "opaque");
                    assert!(selected.next().is_none());
                    if let Some((cause, _)) = interrupt {
                        cancel.cancel(cause);
                    }
                    accept
                },
            );
            assert_eq!(
                observations, 1,
                "package={package}, accept={accept}, interrupt={interrupt:?}, settlement={settled:?}"
            );
            if let Some((_, expected_source)) = interrupt {
                let result = settled.expect("the acknowledged interruption settles");
                let [stopped, sibling] = result.outcome.items() else {
                    panic!("the interrupted result retains both original rows");
                };
                assert_eq!(stopped["request_index"], 0);
                assert_eq!(stopped["claim_name"], "Positive");
                assert_eq!(stopped["result"], "incomplete");
                assert_eq!(stopped["record"]["cause"]["kind"], "cancelled");
                assert_eq!(stopped["record"]["cause"]["source"], expected_source);
                assert_eq!(Some(sibling), pre_engine_item.as_ref());
                assert!(recorded.lock().unwrap().is_empty());
            } else if accept {
                let result = settled.expect("the acknowledged proof settles");
                let [_, sibling] = result.outcome.items() else {
                    panic!("the complete result retains both original rows");
                };
                pre_engine_item = Some(sibling.clone());
                assert_eq!(recorded.lock().unwrap().len(), 1);
            } else {
                let error = settled.expect_err("observer refusal cannot settle a proof");
                assert!(matches!(error.cause, command::RunCause::AnalyzeFault));
                assert!(recorded.lock().unwrap().is_empty());
            }
        }
        assert_prove_recovery(&path, pre_engine_item.as_ref().expect("original sibling"));
        assert_prove_worker_terminal(&path);
    }
}

fn assert_prove_worker_terminal(path: &std::path::Path) {
    use fsl_foundation::canonical_json::encode;
    use fsl_foundation::stop_record::{StopCause, StopRecord, StopUnit};
    use sha2::{Digest, Sha256};

    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &cancel,
    );
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let limits = command::RecoveryLimits {
        bytes: fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES,
        meaning_bytes: (RunLimits::default().request_bytes + RunLimits::default().dependent_bytes)
            as u64,
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        workspace_bytes: filament_eval::StorageLimits::default().builder_bytes,
    };
    let raw = std::fs::read(path).unwrap();
    let original_digest: [u8; 32] = Sha256::digest(&raw).into();
    let caller = CommandLimits::prove();
    let opened =
        command::OpenedProve::open(path, RunLimits::default(), &caller, &cancel, exec.builder())
            .expect("the supervisor acquires one request before configuring providers");
    assert_eq!(opened.request_bytes(), raw.as_slice());
    assert_eq!(opened.request_milliseconds(), Some(30_000));
    assert_eq!(
        command::RecoveryRequest::request_milliseconds(&raw).unwrap(),
        Some(30_000)
    );
    std::fs::write(path, b"{}").unwrap();
    let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
    let mut commitment = None;
    let mut acknowledgments = Vec::new();
    let result = opened
        .settle_with_admission_observer(
            &caller,
            &mut crate::negotiation::Fr290,
            vec![proof_backend("opaque", Arc::clone(&recorded))],
            &ProviderOptions::default(),
            None,
            &mut |admission| {
                assert!(recorded.lock().unwrap().is_empty());
                let opened = admission.opened_request_bytes();
                assert_eq!(opened, raw.as_slice());
                let binding = admission.recovery_binding([9; 32]);
                assert_eq!(binding.request_sha256, original_digest);
                let request =
                    command::RecoveryRequest::from_retained(opened, [9; 32], limits, &exec)
                        .expect("the supervisor decodes the original worker-acquired bytes");
                assert_eq!(binding, request.binding());
                let receipt = admission.project_recovery(binding, limits, &exec).unwrap();
                commitment = Some(receipt.commitment());
                // Each control consumes its own acknowledged verifier. Only this
                // native worker produces the proof and its pre-engine disposition.
                for _ in 0..18 {
                    let checked = request
                        .admit(receipt.bytes(), receipt.commitment(), limits, &exec)
                        .unwrap();
                    acknowledgments.push(
                        checked
                            .acknowledge(|echo| {
                                assert_eq!(echo, receipt.commitment());
                                Ok::<(), ()>(())
                            })
                            .unwrap(),
                    );
                }
                true
            },
        )
        .expect("the worker writes its original canonical prove result");
    assert_eq!(recorded.lock().unwrap().len(), 1);
    let original = result.outcome.to_bytes().unwrap();
    let commitment = commitment.unwrap();
    let mut acknowledged = || acknowledgments.pop().unwrap();
    let accepted = acknowledged()
        .finish_worker(&original, commitment, || None, &exec)
        .unwrap_or_else(|error| {
            panic!(
                "native terminal refused: {error:?}\n{}",
                String::from_utf8_lossy(&original)
            )
        });
    assert_eq!(accepted.outcome().to_bytes().unwrap(), original);

    let mut changed_operand = result.outcome.as_json();
    let held = changed_operand["items"][0]["request"]["claim"]["node"]["path"]
        .as_array_mut()
        .and_then(|segments| segments.iter_mut().find(|segment| segment["node"].is_u64()))
        .expect("the canonical Source and Package echoes contain a held operand");
    let index = held["node"].as_u64().unwrap();
    held["node"] = (index + 1).into();
    assert!(matches!(
        acknowledged().finish_worker(&encode(&changed_operand).unwrap(), commitment, || None, &exec),
        Err(command::RecoveryRefusal::TerminalRequestEcho { index: 0 })
    ));

    let mut installed_tool = result.outcome.as_json();
    installed_tool["items"][0]["accounting"]["tool"] =
        json!({"name":"installed-proof-tool","version":"1.2.3"});
    let installed_tool = acknowledged()
        .finish_worker(
            &encode(&installed_tool).unwrap(),
            commitment,
            || None,
            &exec,
        )
        .expect("installed tool accounting is independent of the producer registry");
    assert_eq!(
        installed_tool
            .outcome()
            .accounting(0)
            .unwrap()
            .tool()
            .unwrap()
            .version(),
        "1.2.3"
    );

    let mut mismatched = serde_json::to_value(commitment).unwrap();
    mismatched["binding"]["run"] = serde_json::to_value([10_u8; 32]).unwrap();
    let mismatched = serde_json::from_value(mismatched).unwrap();
    assert!(matches!(
        acknowledged().finish_worker(&original, mismatched, || None, &exec),
        Err(command::RecoveryRefusal::Association)
    ));

    let mut noncanonical = original.clone();
    noncanonical.push(b'\n');
    assert!(matches!(
        acknowledged().finish_worker(&noncanonical, commitment, || None, &exec),
        Err(command::RecoveryRefusal::Malformed)
    ));

    let edits: [fn(&mut Value); 12] = [
        |value: &mut Value| {
            value["items"].as_array_mut().unwrap().pop();
        },
        |value: &mut Value| value["items"][1] = value["items"][0].clone(),
        |value: &mut Value| value["items"].as_array_mut().unwrap().swap(0, 1),
        |value: &mut Value| value["items"][1]["extra"] = true.into(),
        |value: &mut Value| value["items"][0]["request"]["extra"] = true.into(),
        |value: &mut Value| value["registry"][0]["tool"]["version"] = "wrong".into(),
        |value: &mut Value| value["operation"] = "analyze".into(),
        |value: &mut Value| value["aggregate"]["gaps"] = json!([]),
        |value: &mut Value| value["items"][0]["record"]["basis"] = json!({}),
        |value: &mut Value| value["items"][0]["record"]["certification"] = "self-certified".into(),
        |value: &mut Value| value["items"][0]["identity"] = json!({"node_id":{"package":"other","path":["operand"],"ordinal":0},"model":"other","ordinal":0}),
        |value: &mut Value| {
            value["items"][0]["record"]["cause"]["location"] = json!({"kind":"document"})
        },
    ];
    for edit in edits {
        let mut damaged = result.outcome.as_json();
        edit(&mut damaged);
        let refused =
            acknowledged().finish_worker(&encode(&damaged).unwrap(), commitment, || None, &exec);
        assert!(refused.is_err(), "the terminal verifier accepted {damaged}");
    }

    let stop = StopRecord::named_limit(
        StopCause::StorageLimit,
        "proof.worker.memory",
        8,
        9,
        StopUnit::Bytes,
    )
    .unwrap();
    let mut polls = 0;
    let recovery_owner = acknowledged();
    let terminal = recovery_owner
        .verify_worker(&original, commitment, &exec)
        .expect("a borrowed terminal keeps the acknowledged recovery owner live");
    assert_eq!(terminal.outcome().to_bytes().unwrap(), original);
    drop(terminal);
    let late = recovery_owner.finish_worker(
        &original,
        commitment,
        || {
            polls += 1;
            (polls == 2).then(|| Box::new(stop.clone()))
        },
        &exec,
    );
    let Err(command::RecoveryRefusal::TerminalStopped {
        stop: reached,
        recovery,
    }) = late
    else {
        panic!("the original supervisor stop must retain the ACK recovery owner");
    };
    assert_eq!(*reached, stop);
    let settled = recovery.settle(*reached, &exec).unwrap();
    assert_eq!(
        settled.outcome().items()[0]["record"]["cause"]["setting"],
        "proof.worker.memory"
    );
    assert_eq!(settled.outcome().items()[1], result.outcome.items()[1]);
}

fn assert_prove_recovery(path: &std::path::Path, sibling: &Value) {
    use fsl_foundation::stop_record::StopRecord;
    use sha2::{Digest, Sha256};

    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &Cancel::new(),
    );
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let limits = command::RecoveryLimits {
        bytes: fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES,
        meaning_bytes: (RunLimits::default().request_bytes + RunLimits::default().dependent_bytes)
            as u64,
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        workspace_bytes: filament_eval::StorageLimits::default().builder_bytes,
    };
    let request_bytes = std::fs::read(path).unwrap();
    let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
    let mut recovery = None;
    let normal = command::prove_with_admission_observer(
        path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        vec![proof_backend("opaque", Arc::clone(&recorded))],
        &ProviderOptions::default(),
        command::ProveRunControls {
            require_certified: None,
            cancel: &cancel,
        },
        &mut |admission| {
            let opened = admission.opened_request_bytes();
            assert_eq!(opened, request_bytes.as_slice());
            let request = command::RecoveryRequest::from_retained(opened, [7; 32], limits, &exec)
                .expect("the retained native request identifies its explicit members");
            let insufficient_meaning = command::RecoveryLimits {
                meaning_bytes: 1,
                ..limits
            };
            assert!(matches!(
                admission.project_recovery(request.binding(), insufficient_meaning, &exec),
                Err(command::RecoveryRefusal::CanonicalMeaning(_))
            ));
            let receipt = admission
                .project_recovery(request.binding(), limits, &exec)
                .unwrap_or_else(|error| {
                    panic!("native recovery receipt for {}: {error:?}", path.display())
                });
            let commitment = receipt.commitment();
            let wrong =
                command::RecoveryRequest::from_retained(opened, [8; 32], limits, &exec)
                    .expect("a separate supervisor can bind the same raw request");
            assert!(matches!(
                wrong.admit(receipt.bytes(), commitment, limits, &exec),
                Err(command::RecoveryRefusal::Association)
            ));
            let mut damaged: Value = serde_json::from_slice(receipt.bytes()).unwrap();
            damaged["members"].as_array_mut().unwrap().pop().unwrap();
            damaged["member_count"] = 1.into();
            damaged["explicit_members"] = 1.into();
            let damaged = fsl_foundation::canonical_json::encode(&damaged).unwrap();
            assert!(matches!(
                request.admit(&damaged, commitment, limits, &exec),
                Err(command::RecoveryRefusal::Association)
            ));
            let mut noncanonical = receipt.bytes().to_vec();
            noncanonical.push(b'\n');
            let mut matching_digest = serde_json::to_value(commitment).unwrap();
            let digest: [u8; 32] = Sha256::digest(&noncanonical).into();
            matching_digest["receipt_sha256"] = serde_json::to_value(digest).unwrap();
            let matching_digest = serde_json::from_value(matching_digest).unwrap();
            assert!(matches!(
                request.admit(&noncanonical, matching_digest, limits, &exec),
                Err(command::RecoveryRefusal::Malformed)
            ));
            let mut wrong_request = serde_json::to_value(commitment).unwrap();
            wrong_request["canonical_request_sha256"] = serde_json::to_value([0_u8; 32]).unwrap();
            let wrong_request = serde_json::from_value(wrong_request).unwrap();
            assert!(matches!(
                request.admit(receipt.bytes(), wrong_request, limits, &exec),
                Err(command::RecoveryRefusal::Association)
            ));
            let constrained = command::RecoveryLimits {
                workspace_bytes: 1,
                ..limits
            };
            assert!(matches!(
                request.admit(receipt.bytes(), commitment, constrained, &exec),
                Err(command::RecoveryRefusal::Limit)
            ));
            let rejected = request
                .admit(receipt.bytes(), commitment, limits, &exec)
                .expect("the matching receipt can be checked before ACK")
                .acknowledge(|expected| {
                    assert_eq!(expected, commitment);
                    Err("failed ACK")
                });
            assert!(matches!(rejected, Err("failed ACK")));
            recovery = Some(
                request
                    .admit(receipt.bytes(), commitment, limits, &exec)
                    .expect("FSL admits the matching private receipt")
                    .acknowledge(|expected| {
                        assert_eq!(expected, commitment);
                        Ok::<(), ()>(())
                    })
                    .expect("successful ACK retains the exact admitted bytes"),
            );
            cancel.cancel(filament_exact::CancelCause::Requested);
            true
        },
    )
    .expect("the cooperative stop settles");
    assert!(recorded.lock().unwrap().is_empty());
    let recovered = recovery
        .expect("the acknowledged inventory was retained")
        .settle(
            StopRecord::interruption(filament_exact::CancelCause::Requested),
            &exec,
        )
        .expect("the same location-free stop settles after worker loss");
    let [stopped, retained] = recovered.outcome().items() else {
        panic!("host recovery settles both admitted members");
    };
    assert_eq!(stopped["record"], normal.outcome.items()[0]["record"]);
    assert_eq!(
        stopped["claim_name"],
        normal.outcome.items()[0]["claim_name"]
    );
    assert_eq!(retained, sibling);
    assert_eq!(recovered.outcome().registry(), normal.outcome.registry());
}

#[test]
#[trace("FSpec-FR-833-AC-20", "FR-865-AC-27")]
fn authenticated_native_prove_retains_checked_incident_refutation() {
    let case = Case::new();
    case.write(
        "model.fsl",
        br#"
language "ix:native" edition "1-draft";
domain "example/review";
enum Status { Planned, Blocked, InReview }
enum Image { First, Second }
object Incident identity (id) {
  id: Int[0, 9];
  status: Status;
  reviewed: Boolean;
  operation to_blocked(): Boolean modifies self.status;
  operation retest(image: Image, passes: Boolean): Boolean modifies self.status, self.reviewed;
}
population changes: Incident;
"#,
    );
    case.write("program.fsl", br#"
language "ix:native" edition "1-draft";
profile values = "filament.value.complete/v1";
profile paths = "filament.temporal.infinite-trace/v1";
model R = "example/review";
pre CanBlock using values on R::Incident::to_blocked { self.status = R::Status::Planned }
post Blocks using values on R::Incident::to_blocked { self.status = R::Status::Blocked }
pre CanReview using values on R::Incident::retest { self.status = R::Status::Blocked and image = R::Image::First and passes }
post Reviews using values on R::Incident::retest { self.status = R::Status::InReview and self.reviewed }
temporal NeverInReview using paths over (c: R::Incident) clock "model-steps" on origin {
  always holds(c.status != R::Status::InReview)
}
function CheckedSibling using values(n: Int[0, 3]): Boolean pure { n >= 0 }
"#);
    case.json(
        "start.json",
        &json!({
            "format":"filament.state.snapshot/v1",
            "identity":{"authority":"agent-ix","identity":"test:review:start"},
            "model":{"identity":"example/review"},"observation":"current",
            "anchor":{"kind":"initialization","name":"start"},
            "populations":[{"population":"ix://example/review/changes","complete":true,
                "objects":[{"key":"incident","type":"ix://example/review/Incident","fields":{
                    "id":{"integer":"1"},"reviewed":{"boolean":false},
                    "status":{"variant":{"type":"ix://example/review/Status","case":"Planned"}}
                }}]
            }]
        }),
    );
    let source = |file: &str| json!({"file":file,"authority":"agent-ix","identity":format!("test:review:{file}"),"document":file,"formal_revision":1});
    let path = case.json(
        "incident-proof.json",
        &json!({"format":"native-prove/1","request":{
            "models":[{"format":"native-model-unit/1","source":source("model.fsl")}],
            "documents":[{"file":"start.json"}],
            "program":{"source":source("program.fsl")},
            "items":[
                {"claim":"NeverInReview"},
                {"claim":"Missing","kind":"value-validity"},
                {"claim":"CheckedSibling","kind":"value-validity","backend":"kani",
                 "options":{"crate":"proof-crate/Cargo.toml"}}
            ]
        }}),
    );
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &cancel,
    );
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let limits = command::RecoveryLimits {
        bytes: fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES,
        meaning_bytes: 257 * 1024 * 1024,
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        workspace_bytes: filament_eval::StorageLimits::default().builder_bytes,
    };
    let caller = CommandLimits::prove();
    let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
    let run_proof = |caller: &CommandLimits, session| {
        let opened = command::OpenedProve::open(
            &path,
            RunLimits::default(),
            caller,
            &cancel,
            exec.builder(),
        )
        .unwrap();
        let mut accepted = None;
        let terminal = opened.settle_native_terminal(
            caller,
            &mut crate::negotiation::Fr290,
            vec![proof_backend("kani", Arc::clone(&recorded))],
            &ProviderOptions::default(),
            None,
            &mut |admission| {
                let checked = &admission.members[2];
                assert_eq!(checked.claim_name.as_deref(), Some("CheckedSibling"));
                assert!(checked.occurrence.is_some());
                let request = command::RecoveryRequest::from_retained(
                    admission.opened_request_bytes(),
                    session,
                    limits,
                    &exec,
                )
                .unwrap();
                let receipt = admission
                    .project_recovery(request.binding(), limits, &exec)
                    .unwrap();
                let projected: Value = serde_json::from_slice(receipt.bytes()).unwrap();
                assert_eq!(projected["configured_replay_bytes"], caller.replay_input_bytes());
                let commitment = receipt.commitment();
                accepted = Some((
                    request
                        .admit(receipt.bytes(), commitment, limits, &exec)
                        .unwrap()
                        .acknowledge(|echo| {
                            assert_eq!(echo, commitment);
                            Ok::<(), ()>(())
                        })
                        .unwrap(),
                    u64::try_from(receipt.bytes().len()).unwrap(),
                    commitment,
                ));
                Some(commitment)
            },
            limits,
            &exec,
        );
        (terminal, accepted.unwrap())
    };
    let (terminal, (accepted, receipt_bytes, _)) = run_proof(&caller, [11; 32]);
    let terminal = terminal.unwrap();
    assert!(recorded.lock().unwrap().is_empty());
    let proof = command::verify_native_prove_terminal(
        &accepted,
        terminal.outcome_bytes(),
        terminal.render_bytes(),
        terminal.commitment(),
        limits,
        &exec,
    )
    .unwrap();
    let [refuted, sibling, checked] = proof.outcome().items() else {
        panic!("expected temporal, unbound and checked pre-engine rows");
    };
    assert_eq!(refuted["record"]["result"], "refuted");
    assert_eq!(sibling["claim_name"], "Missing");
    assert_eq!(sibling["record"]["diagnostic"]["cause"], "unknown-claim");
    assert_eq!(checked["claim_name"], "CheckedSibling");
    assert_eq!(checked["record"]["diagnostic"]["cause"], "missing-member");
    assert_eq!(checked["record"]["diagnostic"]["detail"]["option"], "toolchain");
    let held_claim = &checked["request"]["claim"]["node"];
    assert!(
        held_claim["path"]
            .as_array()
            .is_some_and(|path| path.iter().any(|segment| segment["node"].is_u64())),
        "expected the checked sibling's graph-held claim identity: {held_claim}"
    );
    let lines = proof
        .render_sources()
        .counterexample_lines(&refuted["counterexample"])
        .unwrap();
    assert!(
        lines
            .iter()
            .any(|line| line.contains("Incident::retest(image = First, passes = true)")),
        "{lines:?}"
    );
    let mut changed = proof.outcome().as_json();
    changed["items"][0]["counterexample"]["prefix"][0]["transition"]["operation"] =
        "unrelated".into();
    let changed = fsl_foundation::canonical_json::encode(&changed).unwrap();
    assert!(matches!(
        command::verify_native_prove_terminal(
            &accepted,
            &changed,
            terminal.render_bytes(),
            terminal.commitment(),
            limits,
            &exec,
        ),
        Err(command::RecoveryRefusal::Association)
    ));
    let checked = checked.clone();
    drop(proof);
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use fsl_foundation::semantic_incomplete::{IncompleteFields, SemanticIncomplete};
    use fsl_foundation::stop_record::{StopCause, StopUnit};
    let bound = limits.projected_nodes;
    let mut owner = OutputAdmission::new(OutputAdmissionLimits { projected_nodes: bound });
    owner.admit_projected_nodes(bound).unwrap();
    let original = SemanticIncomplete {
        code: "semantic_incomplete".to_owned(),
        cause: "missing-value".to_owned(),
        fields: IncompleteFields::Projected(None),
        occurrence_index: None,
        value_path: None,
        source: None,
    };
    let wire = fsl_foundation::identity_text::WireLimits::new(exec.bounds(), exec.builder());
    let Err(fsl_replay::CauseCodecError::OutputAdmission(refused)) =
        fsl_replay_base::result::wire::temporal::retained_family_wire(&original, Some(&mut owner), wire)
    else {
        panic!("the native codec must report the real projected-node admission denial");
    };
    assert!(matches!(
        accepted.projection_stop(command::ProofProjectionLimit::ProjectedNodes {
            bound: bound - 1,
            consumed: bound - 1,
            requested: 1,
        }),
        Err(command::RecoveryRefusal::Association)
    ));
    let stop = accepted.projection_stop(refused.into()).unwrap();
    assert_eq!(stop.cause, StopCause::SearchLimit);
    assert_eq!(stop.setting, Some("output.projected_nodes"));
    assert_eq!(stop.bound, Some(bound));
    assert_eq!(stop.needed.as_ref().unwrap().unit, StopUnit::Count);
    let recovered = accepted
        .settle(stop, &exec)
        .expect("the checked pre-engine row survives the registered projection stop");
    let [open, _, retained] = recovered.outcome().items() else {
        panic!("recovery must retain the complete acknowledged roster");
    };
    assert_eq!(open["record"]["result"], "incomplete");
    assert_eq!(open["record"]["cause"]["setting"], "output.projected_nodes");
    assert_eq!(*retained, checked);
    let compact_bytes = u64::try_from(recovered.outcome().to_bytes().unwrap().len()).unwrap();
    drop(recovered);

    let open_bytes = receipt_bytes.max(compact_bytes);
    let terminal_bytes = u64::try_from(terminal.outcome_bytes().len()).unwrap();
    assert!(open_bytes < terminal_bytes);
    let byte_bound = open_bytes + (terminal_bytes - open_bytes) / 2;
    let mut limited = caller;
    limited
        .set(fsl_foundation::Setting::ReplayInputBytes, byte_bound)
        .unwrap();
    assert_eq!(limited.replay_input_bytes(), byte_bound);
    let (small, (accepted, limited_receipt_bytes, commitment)) = run_proof(&limited, [12; 32]);
    let small = small.expect("native settlement may produce a smaller outcome under the bound");
    assert!(u64::try_from(small.outcome_bytes().len()).unwrap() <= byte_bound);
    assert!(limited_receipt_bytes <= byte_bound);
    let small_outcome = fsl_replay::read_outcome_document(small.outcome_bytes()).unwrap();
    assert_eq!(small_outcome.items().len(), 3);
    assert_eq!(small_outcome.items()[2], checked);

    // Exercise the parent byte gate with the real larger native outcome, as
    // if the authenticated worker had sent it after accepting the lower bound.
    let outcome = terminal.outcome_bytes();
    let render = terminal.render_bytes();
    assert!(matches!(
        command::verify_native_prove_terminal(
            &accepted, outcome, render, terminal.commitment(), limits, &exec,
        ),
        Err(command::RecoveryRefusal::Association)
    ));
    let oversized =
        command::NativeTerminalCommitment::for_verified_native(commitment, outcome, render);
    let limit = match command::verify_native_prove_terminal(
        &accepted, outcome, render, oversized, limits, &exec,
    ) {
        Err(command::RecoveryRefusal::ChargedProjection(
            limit @ command::ProofProjectionLimit::ReplayBytes { bound, needed },
        )) => {
            assert_eq!(bound, byte_bound);
            assert_eq!(needed, terminal_bytes);
            limit
        }
        Ok(_) => panic!("the parent admitted {terminal_bytes} bytes under replay bound {byte_bound}"),
        Err(error) => panic!("expected a real replay byte denial at {byte_bound}: {error:?}"),
    };
    let stop = accepted.projection_stop(limit).unwrap();
    let recovered = accepted.settle(stop, &exec).unwrap();
    let [open, _, retained] = recovered.outcome().items() else {
        panic!("byte-limit recovery must retain the complete acknowledged roster");
    };
    assert_eq!(open["record"]["cause"]["setting"], "replay.input_bytes");
    assert_eq!(*retained, checked);
    assert!(recorded.lock().unwrap().is_empty());
}

#[test]
#[trace("FSpec-FR-833-AC-2", "FR-1044-AC-1")]
fn prove_observer_retains_the_component_owners_of_composition_members() {
    let (case, _) = prepare_source_case();
    case.write("part-a.fsl", SOURCE.as_bytes());
    case.write("part-b.fsl", SOURCE.as_bytes());
    let program = SOURCE.replace(
        "model Queue",
        "profile m0 = \"filament.model.complete/v1\";\n\
         import \"test/part-a\" as A;\nimport \"test/part-b\" as B;\nmodel Queue",
    ) + "\ncompose Combined rule interface {
        component PA from A using Queue; component PB from B using Queue;
        guarantee PA::WithinCapacity; guarantee PB::WithinCapacity;
    }\n";
    case.write("workflow.fsl", program.as_bytes());
    let mut request = prove_request(false);
    request["request"]["items"] = json!([{"claim":"Combined", "kind":"composition"}]);
    request["request"]["libraries"] = json!([
        {"identity":"test/part-a", "source":{"file":"part-a.fsl", "authority":"contracts",
            "identity":"part-a", "document":"PartA", "formal_revision":1}},
        {"identity":"test/part-b", "source":{"file":"part-b.fsl", "authority":"contracts",
            "identity":"part-b", "document":"PartB", "formal_revision":1}}
    ]);
    let path = case.json("prove-composition-observed.json", &request);
    let mut observed = false;
    let refused = command::prove_with_admission_observer(
        &path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        command::ProveRunControls {
            require_certified: None,
            cancel: &Cancel::new(),
        },
        &mut |admission| {
            let [composition, first, second] = admission.members else {
                panic!("the composition and both guarantees must be admitted together");
            };
            assert_eq!(composition.claim_name.as_deref(), Some("Combined"));
            assert!(composition.component_package.is_none());
            for (member, identity) in [(first, "test/part-a"), (second, "test/part-b")] {
                assert_eq!(member.claim_name.as_deref(), Some("WithinCapacity"));
                assert_eq!(member.component_package.as_deref(), Some(identity));
                assert_eq!(
                    member.owning_model.as_ref().map(|model| model.as_str()),
                    Some("test/counter")
                );
                assert!(member.occurrence.is_some());
            }
            observed = true;
            false
        },
    );
    assert!(
        observed,
        "the native composition must reach admission: {refused:?}"
    );
    assert!(refused.is_err());
}

#[derive(Debug)]
struct OptionsRecorder(Arc<std::sync::Mutex<Vec<Value>>>);

impl fsl_analyze::provider::ExternalProvider for OptionsRecorder {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        let wire = serde_json::to_value(request).expect("the provider request serializes");
        let mut records = self.0.lock().expect("the options record lock");
        records.extend(
            wire["items"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|item| item["options"].clone()),
        );
        Ok(request
            .items()
            .iter()
            .map(|item| {
                fsl_analyze::provider::ProviderAnswer::new(
                    item.index(),
                    item.kind(),
                    fsl_analyze::provider::ProviderVerdict::Proved,
                )
            })
            .collect::<Result<Vec<_>, _>>()
            .expect("each test answer has a valid request index"))
    }
}

fn proof_backend(
    backend: &str,
    recorded: Arc<std::sync::Mutex<Vec<Value>>>,
) -> fsl_analyze::analyze::Engine {
    use filament_checked::model::capability::Capability;
    use fsl_foundation::bound::DomainKind;
    use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, ProviderParty};
    use std::collections::BTreeSet;
    let descriptor = BackendDescriptor::new(
        Candidate::new(fsl_foundation::BackendId::new(backend)),
        ProviderOrigin::Process,
        ProviderParty::ThirdParty,
        [
            (Capability::ValueValidity, Mode::Bounded),
            (Capability::ValueValidity, Mode::Unbounded),
            (Capability::OperationContract, Mode::Bounded),
        ],
        Some(BTreeSet::from([DomainKind::Integer])),
        None,
    )
    .expect("the proof backend descriptor is valid")
    .with_options(
        (if backend == "no-crate" {
            vec!["toolchain", "memory_bytes", "wall_clock_ms"]
        } else {
            vec!["crate", "toolchain", "memory_bytes", "wall_clock_ms"]
        })
        .into_iter()
        .chain((backend == "kani").then_some("unwind"))
        .map(|name| (name.to_owned(), String::new())),
    );
    fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new(backend, "test").expect("a test tool identity"),
        Box::new(OptionsRecorder(recorded)),
    )
    .expect("the proof backend registers")
}

/// FR-833: source and checked-package prove paths validate authored options,
/// preserve their echoes, and send resolved effective maps to both providers.
#[test]
#[trace(
    "FSpec-FR-833-AC-23",
    "FSpec-FR-833-AC-24",
    "FSpec-FR-833-AC-25",
    "FSpec-FR-833-AC-26",
    "FSpec-FR-833-AC-27",
    "FSpec-FR-833-AC-29",
    "FSpec-FR-833-AC-31"
)]
fn prove_forwards_kani_and_verus_options_on_source_and_package_routes() {
    let (case, _) = prepare_source_case();
    case.write("workflow.fsl", proof_eligible_source().as_bytes());
    let compile = json!({"format":"native-compile/1","request":{
        "models":[model_selection()],
        "program":{"source":source_selection()},
        "output":{"package":"package.json"},
        "handoff":{"directory":"handoff","package_name":"prove-option-forwarding",
            "native_join":{"storage":16777216_u64}}
    }});
    let compile_path = case.json("compile-options.json", &compile);
    command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .expect("source emits the checked package handoff");

    case.write(
        "proof-crate/Cargo.toml",
        b"[package]\nname = \"proof-crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\npath = \"src/lib.rs\"\n",
    );
    case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
    case.write("workspace-only/Cargo.toml", b"[workspace]\nmembers = []\n");
    case.write("malformed-crate/Cargo.toml", b"[package\nname = \"bad\"\n");
    case.write(
        "malformed-crate/src/lib.rs",
        b"pub fn misleading_target() {}\n",
    );
    case.write(
        "non-string-lib-path/Cargo.toml",
        b"[package]\nname = \"bad-lib-path\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\npath = 42\n",
    );
    case.write(
        "non-string-lib-path/src/lib.rs",
        b"pub fn proof_target() {}\n",
    );
    case.write(
        "non-bool-autolib/Cargo.toml",
        b"[package]\nname = \"bad-autolib\"\nversion = \"0.1.0\"\nedition = \"2024\"\nautolib = 1\n",
    );
    case.write("non-bool-autolib/src/lib.rs", b"pub fn proof_target() {}\n");
    case.write(
        "proof-crate-hash/Cargo.toml",
        b"[package]\nname = \"proof-crate-hash\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\npath = \"src/hash # lib.rs\"\n",
    );
    case.write(
        "proof-crate-hash/src/hash # lib.rs",
        b"pub fn proof_target() {}\n",
    );
    let kani_tool = case.write("bin/cargo-kani", b"test tool entry point\n");
    case.write("bin/verus", b"test tool entry point\n");
    let crate_manifest = case
        .path("proof-crate/Cargo.toml")
        .to_string_lossy()
        .into_owned();
    let cases = [
        (
            "kani",
            json!({"crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani", "unwind":"128"}),
        ),
        (
            "verus",
            json!({"crate":"proof-crate-hash/Cargo.toml", "toolchain":"bin/verus", "memory_bytes":"8589934592", "wall_clock_ms":"900000"}),
        ),
    ];
    for route in ["source", "package"] {
        for (backend, options) in &cases {
            let mut request = prove_request(route == "package");
            request["request"]["items"][0]["claim"] = json!("Positive");
            request["request"]["items"][0]["kind"] = json!("value-validity");
            request["request"]["items"][0]["backend"] = json!(backend);
            request["request"]["items"][0]["options"] = options.clone();
            let path = case.json(&format!("prove-{route}-{backend}-options.json"), &request);
            let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
            let result = command::prove_with_providers_and_limits(
                &path,
                RunLimits::default(),
                &CommandLimits::prove(),
                &mut crate::negotiation::Fr290,
                vec![proof_backend(backend, Arc::clone(&recorded))],
                &ProviderOptions::default(),
                &Cancel::new(),
            )
            .unwrap_or_else(|error| panic!("{route}/{backend} prove request: {error:?}"));
            let mut effective = options.clone();
            effective["crate"] = json!(case
                .path(if *backend == "verus" {
                    "proof-crate-hash/Cargo.toml"
                } else {
                    "proof-crate/Cargo.toml"
                })
                .canonicalize()
                .expect("the crate manifest path resolves")
                .to_string_lossy());
            effective["toolchain"] = json!(case
                .path(if *backend == "kani" {
                    "bin/cargo-kani"
                } else {
                    "bin/verus"
                })
                .canonicalize()
                .expect("the toolchain path resolves")
                .to_string_lossy());
            if *backend == "kani" {
                effective["memory_bytes"] = json!("17179869184");
                effective["wall_clock_ms"] = json!("1800000");
            }
            assert_eq!(
                recorded.lock().unwrap().as_slice(),
                &[effective],
                "{route}/{backend} must pass normalized options to its tool request; outcome: {}",
                result.outcome.as_json()
            );
            assert_eq!(result.outcome.items().len(), 1);
            assert_eq!(result.outcome.items()[0]["request"]["options"], *options);
        }
    }

    let opaque_options = json!({"crate":"crate-token", "toolchain":"opaque-token"});
    for route in ["source", "package"] {
        let mut opaque_request = prove_request(route == "package");
        opaque_request["request"]["items"][0]["claim"] = json!("Positive");
        opaque_request["request"]["items"][0]["kind"] = json!("value-validity");
        opaque_request["request"]["items"][0]["backend"] = json!("opaque");
        opaque_request["request"]["items"][0]["options"] = opaque_options.clone();
        let opaque_path = case.json(
            &format!("prove-{route}-opaque-provider-options.json"),
            &opaque_request,
        );
        let opaque_recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
        command::prove_with_providers_and_limits(
            &opaque_path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &mut crate::negotiation::Fr290,
            vec![proof_backend("opaque", Arc::clone(&opaque_recorded))],
            &ProviderOptions::default(),
            &Cancel::new(),
        )
        .expect("a third provider receives its opaque option values");
        assert_eq!(
            opaque_recorded.lock().unwrap().as_slice(),
            &[opaque_options.clone()],
            "{route} provider options remain authored"
        );
    }

    let mut refused = prove_request(false);
    refused["request"]["items"][0]["backend"] = json!("verus");
    refused["request"]["items"][0]["options"] = json!({
        "crate":crate_manifest.clone(), "solver_limit":"10"
    });
    let refused_path = case.json("prove-verus-solver-limit.json", &refused);
    let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
    let result = command::prove_with_providers_and_limits(
        &refused_path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        vec![proof_backend("verus", Arc::clone(&recorded))],
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("the unpublished Verus solver option settles on its item");
    assert!(recorded.lock().unwrap().is_empty());
    assert_eq!(result.outcome.items()[0]["category"], "refusal");
    assert_eq!(
        result.outcome.items()[0]["record"]["diagnostic"]["cause"],
        "unknown-option"
    );
    let detail = &result.outcome.items()[0]["record"]["diagnostic"]["detail"];
    assert_eq!(detail["backend"], "verus");
    assert_eq!(detail["option"], "solver_limit");
    assert_eq!(detail["member"], "solver_limit");
    assert_eq!(detail["value"], "10");
    assert_eq!(detail["pointer"], "/request/items/0/options/solver_limit");

    for route in ["source", "package"] {
        let mut no_crate_request = prove_request(route == "package");
        no_crate_request["request"]["items"][0]["backend"] = json!("no-crate");
        no_crate_request["request"]["items"][0]["options"] = json!({
            "crate":"relative-crate/Cargo.toml", "toolchain":"opaque-toolchain"
        });
        let no_crate_path = case.json(
            &format!("prove-{route}-unknown-relative-crate.json"),
            &no_crate_request,
        );
        let no_crate_recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
        let no_crate_result = command::prove_with_providers_and_limits(
            &no_crate_path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &mut crate::negotiation::Fr290,
            vec![proof_backend("no-crate", Arc::clone(&no_crate_recorded))],
            &ProviderOptions::default(),
            &Cancel::new(),
        )
        .expect("an unpublished authored option refuses before provider dispatch");
        assert!(no_crate_recorded.lock().unwrap().is_empty());
        let no_crate_detail = &no_crate_result.outcome.items()[0]["record"]["diagnostic"]["detail"];
        assert_eq!(no_crate_detail["backend"], "no-crate");
        assert_eq!(no_crate_detail["option"], "crate");
        assert_eq!(no_crate_detail["member"], "crate");
        assert_eq!(no_crate_detail["value"], "relative-crate/Cargo.toml");
        assert_eq!(no_crate_detail["pointer"], "/request/items/0/options/crate");
    }

    let mut verus_unwind = prove_request(false);
    verus_unwind["request"]["items"][0]["backend"] = json!("verus");
    verus_unwind["request"]["items"][0]["options"] = json!({
        "crate":crate_manifest.clone(), "toolchain":case.path("bin/verus").canonicalize()
            .expect("the Verus tool path resolves").to_string_lossy(), "unwind":"128"
    });
    let verus_unwind_path = case.json("prove-verus-unwind.json", &verus_unwind);
    let verus_calls = Arc::new(std::sync::Mutex::new(Vec::new()));
    let result = command::prove_with_providers_and_limits(
        &verus_unwind_path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        vec![proof_backend("verus", Arc::clone(&verus_calls))],
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("the Kani-only unwind option is refused for Verus");
    assert!(verus_calls.lock().unwrap().is_empty());
    assert_eq!(result.outcome.items()[0]["category"], "refusal");
    assert_eq!(
        result.outcome.items()[0]["record"]["diagnostic"]["cause"],
        "unknown-option"
    );

    for route in ["source", "package"] {
        for (case_name, options, expected_cause, expected_member) in [
            (
                "missing-toolchain",
                json!({"crate":crate_manifest.clone()}),
                "missing-member",
                "toolchain",
            ),
            (
                "unpublished-before-missing-member",
                json!({"crate":crate_manifest.clone(), "solver_limit":"10"}),
                "unknown-option",
                "solver_limit",
            ),
            (
                "invalid-memory",
                json!({"crate":crate_manifest.clone(), "toolchain":kani_tool.to_string_lossy(), "memory_bytes":"0"}),
                "invalid-option-value",
                "memory_bytes",
            ),
            (
                "noncanonical-wall-clock",
                json!({"crate":crate_manifest.clone(), "toolchain":kani_tool.to_string_lossy(), "wall_clock_ms":"01"}),
                "invalid-option-value",
                "wall_clock_ms",
            ),
            (
                "excessive-unwind",
                json!({"crate":crate_manifest.clone(), "toolchain":kani_tool.to_string_lossy(), "unwind":"1025"}),
                "invalid-option-value",
                "unwind",
            ),
            (
                "workspace-without-library",
                json!({"crate":"workspace-only/Cargo.toml", "toolchain":kani_tool.to_string_lossy()}),
                "invalid-option-value",
                "crate",
            ),
            (
                "malformed-cargo-manifest",
                json!({"crate":"malformed-crate/Cargo.toml", "toolchain":kani_tool.to_string_lossy()}),
                "invalid-option-value",
                "crate",
            ),
            (
                "non-string-lib-path",
                json!({"crate":"non-string-lib-path/Cargo.toml", "toolchain":kani_tool.to_string_lossy()}),
                "invalid-option-value",
                "crate",
            ),
            (
                "non-bool-autolib",
                json!({"crate":"non-bool-autolib/Cargo.toml", "toolchain":kani_tool.to_string_lossy()}),
                "invalid-option-value",
                "crate",
            ),
            (
                "missing-toolchain-before-invalid-crate",
                json!({"crate":"", "memory_bytes":"0"}),
                "missing-member",
                "toolchain",
            ),
        ] {
            let mut request = prove_request(route == "package");
            request["request"]["items"][0]["claim"] = json!("Positive");
            request["request"]["items"][0]["kind"] = json!("value-validity");
            request["request"]["items"][0]["backend"] = json!("kani");
            let value_member = expected_member;
            let expected_value = options.get(value_member).cloned().unwrap_or(Value::Null);
            request["request"]["items"][0]["options"] = options;
            let path = case.json(&format!("prove-{route}-{case_name}.json"), &request);
            let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
            let result = command::prove_with_providers_and_limits(
                &path,
                RunLimits::default(),
                &CommandLimits::prove(),
                &mut crate::negotiation::Fr290,
                vec![proof_backend("kani", Arc::clone(&recorded))],
                &ProviderOptions::default(),
                &Cancel::new(),
            )
            .expect("invalid prove options settle on their item");
            assert!(recorded.lock().unwrap().is_empty());
            assert_eq!(result.outcome.items()[0]["category"], "refusal");
            assert_eq!(
                result.outcome.items()[0]["record"]["diagnostic"]["cause"],
                expected_cause
            );
            assert_eq!(
                result.outcome.items()[0]["record"]["diagnostic"]["detail"]["member"],
                expected_member
            );
            let detail = &result.outcome.items()[0]["record"]["diagnostic"]["detail"];
            assert_eq!(detail["backend"], "kani");
            assert_eq!(detail["option"], value_member);
            assert_eq!(detail["value"], expected_value);
            assert_eq!(
                detail["pointer"],
                format!("/request/items/0/options/{value_member}")
            );
        }
    }

    for route in ["source", "package"] {
        let mut unnamed = prove_request(route == "package");
        unnamed["request"]["items"][0]["claim"] = json!("Positive");
        unnamed["request"]["items"][0]["kind"] = json!("value-validity");
        unnamed["request"]["items"][0]["options"] = json!({
            "crate":"proof-crate/Cargo.toml"
        });
        let path = case.json(
            &format!("prove-{route}-unnamed-selected-kani.json"),
            &unnamed,
        );
        let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
        let result = command::prove_with_providers_and_limits(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &mut crate::negotiation::Fr290,
            vec![proof_backend("kani", Arc::clone(&recorded))],
            &ProviderOptions {
                engine_set: fsl_analyze::provider::EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &Cancel::new(),
        )
        .expect("the unique Kani target validates required options before unsupported fallback");
        assert_eq!(
            result.outcome.items().len(),
            1,
            "{}",
            result.outcome.as_json()
        );
        assert!(recorded.lock().unwrap().is_empty());
        let item = &result.outcome.items()[0];
        assert_eq!(item["category"], "refusal", "{}", result.outcome.as_json());
        assert_eq!(
            item["record"]["diagnostic"]["cause"],
            "missing-member",
            "{}",
            result.outcome.as_json()
        );
        assert_eq!(item["request"]["candidates"]["backends"], json!(["kani"]));
        assert_eq!(
            item["request"]["options"],
            json!({
                "crate":"proof-crate/Cargo.toml"
            })
        );
        let detail = &item["record"]["diagnostic"]["detail"];
        assert_eq!(detail["backend"], "kani");
        assert_eq!(detail["option"], "toolchain");
        assert_eq!(detail["member"], "toolchain");
        assert_eq!(detail["value"], Value::Null);
        assert_eq!(detail["pointer"], "/request/items/0/options/toolchain");
        assert_eq!(item["request_index"], json!(0));

        let mut inapplicable = prove_request(route == "package");
        inapplicable["request"]["items"][0]["backend"] = json!("kani");
        inapplicable["request"]["items"][0]["kind"] = json!("value-validity");
        inapplicable["request"]["items"][0]["options"] =
            json!({"solver_limit":"10", "crate":"", "memory_bytes":"0"});
        let path = case.json(
            &format!("prove-{route}-inapplicable-before-options.json"),
            &inapplicable,
        );
        let result = command::prove_with_providers_and_limits(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &mut crate::negotiation::Fr290,
            vec![proof_backend(
                "kani",
                Arc::new(std::sync::Mutex::new(Vec::new())),
            )],
            &ProviderOptions::default(),
            &Cancel::new(),
        )
        .expect("inapplicable item kind precedes missing prove options");
        assert_eq!(
            result.outcome.items()[0]["record"]["diagnostic"]["cause"],
            "inapplicable-kind"
        );

        let mut unknown_kind = prove_request(route == "package");
        unknown_kind["request"]["items"][0]["backend"] = json!("kani");
        unknown_kind["request"]["items"][0]["kind"] = json!("future-kind");
        unknown_kind["request"]["items"][0]["options"] =
            json!({"solver_limit":"10", "crate":"", "memory_bytes":"0"});
        let path = case.json(
            &format!("prove-{route}-unknown-kind-before-options.json"),
            &unknown_kind,
        );
        let result = command::prove_with_providers_and_limits(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &mut crate::negotiation::Fr290,
            vec![proof_backend(
                "kani",
                Arc::new(std::sync::Mutex::new(Vec::new())),
            )],
            &ProviderOptions::default(),
            &Cancel::new(),
        )
        .expect("unknown item kind precedes option checks");
        assert_eq!(
            result.outcome.items()[0]["record"]["diagnostic"]["cause"],
            "unknown-kind",
            "{}",
            result.outcome.as_json()
        );
    }

    for route in ["source", "package"] {
        let mut request = prove_request(route == "package");
        request["request"]["items"] = json!([
            {"claim":"Positive", "kind":"value-validity", "backend":"kani",
                "options":{"crate":crate_manifest.clone(), "toolchain":kani_tool.to_string_lossy()}},
            {"claim":"Positive", "kind":"value-validity", "backend":"kani",
                "options":{"crate":crate_manifest.clone()}}
        ]);
        let path = case.json(&format!("prove-{route}-option-sibling.json"), &request);
        let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
        let result = command::prove_with_providers_and_limits(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &mut crate::negotiation::Fr290,
            vec![proof_backend("kani", Arc::clone(&recorded))],
            &ProviderOptions {
                engine_set: fsl_analyze::provider::EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &Cancel::new(),
        )
        .expect("one invalid option item preserves its valid sibling");
        assert_eq!(result.outcome.items().len(), 2);
        assert_eq!(result.outcome.items()[0]["record"]["result"], "proved");
        assert_eq!(
            result.outcome.items()[1]["record"]["diagnostic"]["cause"],
            "missing-member"
        );
        assert_eq!(
            result.outcome.items()[1]["record"]["diagnostic"]["detail"]["pointer"],
            "/request/items/1/options/toolchain"
        );
        assert_eq!(recorded.lock().unwrap().len(), 1);
    }

    let mut unnamed = prove_request(false);
    unnamed["request"]["items"][0]["claim"] = json!("Ref");
    unnamed["request"]["items"][0]["kind"] = json!("operation-contract");
    unnamed["request"]["items"][0]["options"] = json!({
        "crate":crate_manifest.clone(), "toolchain":kani_tool.to_string_lossy(), "unwind":"128"
    });
    let unnamed_path = case.json("prove-unnamed-options.json", &unnamed);
    let kani_calls = Arc::new(std::sync::Mutex::new(Vec::new()));
    let verus_calls = Arc::new(std::sync::Mutex::new(Vec::new()));
    let result = command::prove_with_providers_and_limits(
        &unnamed_path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        vec![
            proof_backend("kani", Arc::clone(&kani_calls)),
            proof_backend("verus", Arc::clone(&verus_calls)),
        ],
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("options alone do not select a proof backend");
    assert!(kani_calls.lock().unwrap().is_empty());
    assert!(verus_calls.lock().unwrap().is_empty());
    assert_eq!(result.outcome.items()[0]["category"], "refusal");
    assert_eq!(
        result.outcome.items()[0]["record"]["diagnostic"]["cause"],
        "ambiguous-backend"
    );
}

/// The authored options travel with the selected item through generated
/// operation-contract occurrences; a sibling retains its own original owner.
#[test]
#[trace("FSpec-FR-833-AC-23", "FSpec-FR-833-AC-24", "FSpec-FR-833-AC-26")]
fn prove_source_expansion_keeps_each_authored_options_owner() {
    let case = Case::new();
    let source = proof_eligible_source();
    case.write("workflow.fsl", source.as_bytes());
    case.write("counter.json", MODEL);
    case.json("start.json", &start());
    let compile = json!({"format":"native-compile/1","request":{
        "models":[model_selection()],
        "program":{"source":source_selection()},
        "output":{"package":"package.json"},
        "handoff":{"directory":"handoff","package_name":"prove-option-expansion",
            "native_join":{"storage":16777216_u64}}
    }});
    let compile_path = case.json("compile-expansion.json", &compile);
    command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .expect("the proof eligible refinement compiles");

    let crate_path = case.path("proof-crate/Cargo.toml");
    case.write(
        "proof-crate/Cargo.toml",
        b"[package]\nname = \"proof-crate\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\npath = \"src/lib.rs\"\n",
    );
    case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
    case.write("bin/cargo-kani", b"test tool entry point\n");
    let first_options = json!({
        "crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani", "unwind":"32"
    });
    let sibling_options = json!({
        "crate":crate_path.to_string_lossy(),
        "toolchain":case.path("bin/cargo-kani").to_string_lossy(),
        "unwind":"64", "memory_bytes":"0"
    });
    let mut request = json!({"format":"native-prove/1","request":{
        "documents":[{"file":"start.json"}],
        "items":[
            {"claim":"Ref","kind":"operation-contract","options":first_options},
            {"claim":"Positive","kind":"value-validity","options":sibling_options}
        ]
    }});
    request["request"]["models"] = json!([model_selection()]);
    request["request"]["program"] = json!({"source":source_selection()});
    let path = case.json("prove-source-expansion.json", &request);
    let recorded = Arc::new(std::sync::Mutex::new(Vec::new()));
    let result = command::prove_with_providers_and_limits(
        &path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        vec![proof_backend("kani", Arc::clone(&recorded))],
        &ProviderOptions {
            engine_set: fsl_analyze::provider::EngineSet::Empty,
            ..ProviderOptions::default()
        },
        &Cancel::new(),
    )
    .unwrap_or_else(|error| panic!("source expansion prove: {error:?}"));
    assert_eq!(
        result.outcome.items().len(),
        3,
        "{}",
        result.outcome.as_json()
    );
    for item in &result.outcome.items()[..2] {
        assert_eq!(item["category"], "unsupported");
        assert_eq!(
            item["record"]["diagnostic"]["cause"],
            "unsupported-requested-capability"
        );
        assert_eq!(item["request"]["options"], first_options);
        assert_eq!(item["request"]["candidates"]["backends"], json!(["kani"]));
    }
    assert_eq!(
        result.outcome.items()[2]["request"]["options"],
        sibling_options
    );
    assert_eq!(
        result.outcome.items()[2]["request"]["candidates"]["backends"],
        json!(["kani"])
    );
    assert_eq!(result.outcome.items()[2]["category"], "refusal");
    assert_eq!(
        result.outcome.items()[2]["record"]["diagnostic"]["cause"],
        "invalid-option-value"
    );
    assert!(recorded.lock().unwrap().is_empty());
    assert_eq!(
        result.outcome.items()[2]["record"]["diagnostic"]["detail"]["pointer"],
        "/request/items/1/options/memory_bytes"
    );
    // Generated operation-contract occurrences follow the existing
    // unrouted fallback, so no provider request observes their effective map.
}

#[test]
#[trace("FSpec-FR-833-AC-1", "FSpec-FR-833-AC-20", "FSpec-FR-520-AC-14")]
fn prove_source_route_writes_the_shared_request_and_terminal_document() {
    let (_case, path) = prepare_source_case();
    let result = command::prove_with_providers_and_limits_and_certification(
        &path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        command::ProveRunControls {
            require_certified: Some(true),
            cancel: &Cancel::new(),
        },
    )
    .expect("native prove reads the FR-520 members and settles the claim");
    assert_prove_result(&result);

    let mut explicit = prove_request(false);
    explicit["request"]["require_certified"] = json!(true);
    let explicit_path = _case.json("prove-source-require-certified.json", &explicit);
    let explicit = command::prove(&explicit_path, &mut crate::negotiation::Fr290, &Cancel::new())
        .expect("the explicit certification request is admitted");
    assert_eq!(result.exit_code, explicit.exit_code);
    assert_eq!(
        result.outcome.to_bytes().unwrap(),
        explicit.outcome.to_bytes().unwrap()
    );
}

#[test]
#[trace("FSpec-FR-833-AC-2", "FSpec-FR-833-AC-20")]
fn authenticated_native_prove_retains_en1_closure_summaries() {
    let (case, _) = prepare_source_case();
    case.write("workflow.fsl", proof_eligible_source().as_bytes());
    let compile = case.json(
        "compile-closure.json",
        &json!({
            "format":"native-compile/1",
            "request":{
                "models":[model_selection()], "program":{"source":source_selection()},
                "output":{"package":"package.json"},
                "handoff":{"directory":"handoff","package_name":"prove-closure",
                    "native_join":{"storage":16777216_u64}}
            }
        }),
    );
    command::compile(&command::CompileRequest::new(&compile)).expect("checked handoff");

    for package in [false, true] {
        let mut request = prove_request(package);
        request["request"]["require_certified"] = true.into();
        let path = case.json(&format!("closure-{package}.json"), &request);
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let exec =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let limits = command::RecoveryLimits {
            bytes: fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES,
            meaning_bytes: 257 * 1024 * 1024,
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            workspace_bytes: filament_eval::StorageLimits::default().builder_bytes,
        };
        let caller = CommandLimits::prove();
        let opened = command::OpenedProve::open(
            &path,
            RunLimits::default(),
            &caller,
            &cancel,
            exec.builder(),
        )
        .unwrap();
        let mut accepted = None;
        let terminal = opened
            .settle_native_terminal(
                &caller,
                &mut crate::negotiation::Fr290,
                Vec::new(),
                &ProviderOptions::default(),
                None,
                &mut |admission| {
                    let request = command::RecoveryRequest::from_retained(
                        admission.opened_request_bytes(),
                        [12; 32],
                        limits,
                        &exec,
                    )
                    .unwrap();
                    let receipt = admission
                        .project_recovery(request.binding(), limits, &exec)
                        .unwrap();
                    let commitment = receipt.commitment();
                    let acknowledged = request
                        .admit(receipt.bytes(), commitment, limits, &exec)
                        .unwrap()
                        .acknowledge(|echo| {
                            assert_eq!(echo, commitment);
                            Ok::<(), ()>(())
                        })
                        .unwrap();
                    accepted = Some((acknowledged, commitment));
                    Some(commitment)
                },
                limits,
                &exec,
            )
            .unwrap_or_else(|error| panic!("package={package}: {error:?}"));
        let (accepted, commitment) = accepted.unwrap();
        let verified = command::verify_native_prove_terminal(
            &accepted,
            terminal.outcome_bytes(),
            terminal.render_bytes(),
            terminal.commitment(),
            limits,
            &exec,
        )
        .unwrap_or_else(|error| panic!("package={package}: {error:?}"));
        let item = &verified.outcome().items()[0];
        assert_eq!(item["record"]["result"], "proved");
        assert_eq!(item["record"]["certification"], "certified");
        assert_eq!(item["certificate"]["checker"], "en-1-closure");
        assert_eq!(item["certificate"]["accepted"], true);
        assert_eq!(item["certificate"]["identity"]["model"], "test/counter");
        let outcome = verified.outcome().as_json();
        assert_eq!(verified.outcome().to_bytes().unwrap(), terminal.outcome_bytes());
        drop(verified);

        // A matching transport digest still requires the admitted closure summary.
        for (pointer, replacement, expected) in [
            ("/identity/model", json!("unrelated"), command::RecoveryRefusal::Association),
            ("/checker", json!("smt-proof"), command::RecoveryRefusal::Unavailable),
            ("/accepted", json!(false), command::RecoveryRefusal::Malformed),
        ] {
            let mut changed = outcome.clone();
            *changed["items"][0]["certificate"].pointer_mut(pointer).unwrap() = replacement;
            let changed = fsl_foundation::canonical_json::encode(&changed).unwrap();
            let render = terminal.render_bytes();
            let changed_commitment =
                command::NativeTerminalCommitment::for_verified_native(commitment, &changed, render);
            let result = command::verify_native_prove_terminal(
                &accepted,
                &changed,
                render,
                changed_commitment,
                limits,
                &exec,
            );
            let error = result.err().expect("a mutated closure summary must be refused");
            assert_eq!(
                std::mem::discriminant(&error),
                std::mem::discriminant(&expected),
                "package={package}, mutated certificate member={pointer}: {error:?}"
            );
        }
    }
}

#[test]
#[trace("FSpec-FR-833-AC-20")]
fn prove_outcome_reread_uses_the_caller_replay_input_bound() {
    let (_case, path) = prepare_source_case();
    let negotiate = &mut crate::negotiation::Fr290;
    let baseline = command::prove(&path, negotiate, &Cancel::new())
        .expect("the fixture settles without counterexample replay");
    let bytes = baseline.outcome.to_bytes().expect("the outcome writes");
    let exact = u64::try_from(bytes.len()).expect("the fixture length fits");
    let mut run_at = |bound| {
        let mut limits = CommandLimits::prove();
        limits
            .set(fsl_foundation::Setting::ReplayInputBytes, bound)
            .expect("Prove accepts its replay input bound");
        command::prove_with_limits(
            &path,
            RunLimits::default(),
            &limits,
            negotiate,
            &Cancel::new(),
        )
    };
    let admitted = run_at(exact).expect("the exact outcome length is admitted");
    assert_eq!(
        admitted.outcome.to_bytes().expect("the outcome writes"),
        bytes
    );
    assert!(run_at(exact - 1).is_err());
}

#[test]
#[trace("FSpec-FR-833-AC-15")]
fn caller_certification_does_not_hide_an_invalid_request_member() {
    let (case, path) = prepare_source_case();
    let bytes = std::fs::read(path).expect("prove request was written");
    let mut request: Value = serde_json::from_slice(&bytes).expect("prove request is JSON");
    request["request"]["require_certified"] = json!("yes");
    let path = case.json("prove-invalid-certification.json", &request);

    let error = command::prove_with_providers_and_limits_and_certification(
        &path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        command::ProveRunControls {
            require_certified: Some(true),
            cancel: &Cancel::new(),
        },
    )
    .expect_err("a non-boolean request member remains a refusal");
    let document: serde_json::Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
            .expect("the refusal document writes"),
    )
    .expect("the refusal document is JSON");
    assert_eq!(document["category"], "refusal");
    assert_eq!(document["diagnostics"][0]["code"], "invalid-request");
    assert!(document["diagnostics"][0]["message"]
        .as_str()
        .is_some_and(|message| message.contains("require_certified")));
}

#[test]
#[trace(
    "FSpec-FR-833-AC-2",
    "FSpec-FR-833-AC-14",
    "FSpec-FR-833-AC-20",
    "FR-850-AC-12"
)]
fn prove_package_route_settles_from_the_admitted_handoff() {
    let (case, source_request) = prepare_source_case();
    let compile = json!({"format":"native-compile/1","request":{
        "models":[model_selection()],
        "program":{"source":source_selection()},
        "output":{"package":"package.json"},
        "handoff":{"directory":"handoff","package_name":"qsl-4099-prove",
            "native_join":{"storage":16777216_u64}}
    }});
    let compile_path = case.json("compile.json", &compile);
    command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("source emits a checked package handoff");

    let prove_path = case.json("prove-package.json", &prove_request(true));
    let result = command::prove_with_providers_and_limits_and_certification(
        &prove_path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        command::ProveRunControls {
            require_certified: Some(true),
            cancel: &Cancel::new(),
        },
    )
    .expect("native prove reads and settles the admitted handoff with caller certification");
    assert_prove_result(&result);
    assert!(
        result.sources.is_empty(),
        "package route has no program source"
    );
    let mut explicit = prove_request(true);
    explicit["request"]["require_certified"] = json!(true);
    let explicit_path = case.json("prove-package-require-certified.json", &explicit);
    let explicit = command::prove_with_providers_and_limits(
        &explicit_path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &mut crate::negotiation::Fr290,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
    )
    .expect("the explicit certification request is admitted");
    assert_eq!(result.exit_code, explicit.exit_code);
    assert_eq!(
        result.outcome.to_bytes().unwrap(),
        explicit.outcome.to_bytes().unwrap()
    );
    assert!(source_request.exists());
}

fn run_authenticated_prove(
    path: &std::path::Path,
    providers: Vec<fsl_analyze::analyze::Engine>,
    cancel: &Cancel,
    limits: command::RecoveryLimits,
    exec: &fsl_analyze::analyze::document::EvalContext<'_>,
) -> (
    command::NativeProofTerminal,
    command::AcknowledgedRecovery,
    command::RecoveryCommitment,
    Value,
) {
    let caller = CommandLimits::prove();
    let opened = command::OpenedProve::open(
        path,
        RunLimits::default(),
        &caller,
        cancel,
        exec.builder(),
    )
    .unwrap();
    let mut accepted = None;
    let terminal = opened
        .settle_native_terminal(
            &caller,
            &mut crate::negotiation::Fr290,
            providers,
            &ProviderOptions::default(),
            None,
            &mut |admission| {
                let request = command::RecoveryRequest::from_retained(
                    admission.opened_request_bytes(),
                    [13; 32],
                    limits,
                    exec,
                )
                .unwrap();
                let receipt = admission
                    .project_recovery(request.binding(), limits, exec)
                    .unwrap();
                let commitment = receipt.commitment();
                let acknowledged = request
                    .admit(receipt.bytes(), commitment, limits, exec)
                    .unwrap()
                    .acknowledge(|echo| {
                        assert_eq!(echo, commitment);
                        Ok::<(), ()>(())
                    })
                    .unwrap();
                let wire = serde_json::from_slice(receipt.bytes()).unwrap();
                accepted = Some((acknowledged, commitment, wire));
                Some(commitment)
            },
            limits,
            exec,
        )
        .expect("the native proof can publish its original terminal");
    let (accepted, commitment, wire) = accepted.unwrap();
    (terminal, accepted, commitment, wire)
}

#[test]
#[trace("FSpec-FR-833-AC-20", "FR-621-AC-50")]
fn authenticated_native_prove_retains_linked_smt_cross_check_accounting() {
    use filament_checked::model::capability::Capability;
    use fsl_analyze::analyze::{BackendTool, Engine};
    use fsl_analyze::provider::{ExternalProvider, ProviderAnswer, ProviderRequest, ProviderVerdict};
    use fsl_foundation::{
        bound::DomainKind,
        budget::{OutputAdmission, OutputAdmissionFailure},
        BackendId,
    };
    use fsl_route::{BackendDescriptor, Candidate, Mode, ObligationForm, ProviderOrigin, ProviderParty};
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[derive(Debug)]
    struct CheckedAlternate(Arc<AtomicUsize>);

    impl ExternalProvider for CheckedAlternate {
        fn settle(
            &self,
            request: &ProviderRequest<'_>,
            _: &Cancel,
            _: &mut OutputAdmission,
        ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
            self.0.fetch_add(1, Ordering::Relaxed);
            let item = &request.items()[0];
            let index = item.index();
            let mut answer =
                ProviderAnswer::new(index, item.kind(), ProviderVerdict::Proved).unwrap();
            request
                .attach_smt_cross_check_tool(
                    index,
                    &mut answer,
                    BackendTool::new("z3", "4.16.0").unwrap(),
                )
                .unwrap();
            Ok(vec![answer])
        }
    }

    let (case, _) = prepare_source_case();
    // The linked scalar route admits the existing checked Set<Integer>
    // universal shape. A finite scalar expression selects a different form.
    let source = format!(
        "{SOURCE}\nfunction SetRule using values(s: Set<Integer>): Boolean pure \
         {{ forall(x in s: x = x) }}\n"
    );
    case.write("workflow.fsl", source.as_bytes());
    let mut request = prove_request(false);
    request["request"]["require_certified"] = false.into();
    request["request"]["items"] =
        json!([{"claim":"SetRule","kind":"value-validity","backend":"smt"}]);
    let path = case.json("cross-check-proof.json", &request);
    let descriptor = BackendDescriptor::new(
        Candidate::new(BackendId::new("smt")),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [
            (Capability::ValueValidity, Mode::Bounded),
            (Capability::ValueValidity, Mode::Unbounded),
            (Capability::TemporalSatisfaction, Mode::Bounded),
            (Capability::TemporalSatisfaction, Mode::Unbounded),
        ],
        Some([DomainKind::Integer, DomainKind::Collection, DomainKind::Population].into()),
        None,
    )
    .unwrap()
    .with_obligation_forms([
        ObligationForm::Quantification,
        ObligationForm::Induction,
        ObligationForm::MathematicalInteger,
    ]);
    let limits = command::RecoveryLimits {
        bytes: fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES,
        meaning_bytes: 257 * 1024 * 1024,
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        workspace_bytes: filament_eval::StorageLimits::default().builder_bytes,
    };
    for granted in [true, false] {
        let calls = Arc::new(AtomicUsize::new(0));
        let provider = Box::new(CheckedAlternate(Arc::clone(&calls)));
        let tool = BackendTool::new("filament-contract-codegen", "test").unwrap();
        let descriptor = descriptor.clone();
        let engine = if granted {
            Engine::trusted_linked_smt(descriptor, tool, provider)
        } else {
            Engine::external(descriptor, tool, provider)
        }
        .unwrap();
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let exec =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let (terminal, accepted, _, receipt) =
            run_authenticated_prove(&path, vec![engine], &cancel, limits, &exec);
        let raw: Value = serde_json::from_slice(terminal.outcome_bytes()).unwrap();
        let item = &raw["items"][0];
        assert_eq!(calls.load(Ordering::Relaxed), 1, "native item: {item}");
        assert_eq!(item["record"]["result"], "proved", "native item: {item}");
        assert_eq!(item["record"]["backend"], "smt", "native item: {item}");
        assert_eq!(item["accounting"]["cross_check_tool"]["name"], "z3", "native item: {item}");
        assert_eq!(receipt["members"][0]["backend"], "smt");
        assert_eq!(receipt["members"][0]["linked_smt_cross_check"], granted);
        assert_eq!(raw["registry"], receipt["registry"]);
        let result = command::verify_native_prove_terminal(
            &accepted,
            terminal.outcome_bytes(),
            terminal.render_bytes(),
            terminal.commitment(),
            limits,
            &exec,
        );
        if granted {
            let verified = result.unwrap_or_else(|error| {
                panic!("the linked native runner must keep alternate accounting: {error:?}; native item: {item}; admitted member: {}", receipt["members"][0]);
            });
            let item = &verified.outcome().items()[0];
            assert_eq!(item["record"]["result"], "proved");
            assert_eq!(item["record"]["backend"], "smt");
            assert_eq!(
                item["accounting"]["cross_check_tool"],
                json!({"name":"z3","version":"4.16.0"})
            );
        } else {
            assert!(matches!(result, Err(command::RecoveryRefusal::Unavailable)));
        }
    }
}

fn assert_authenticated_protocol_counterexample(path: &std::path::Path, ordinary_item: &Value) {
    assert!(ordinary_item["request"]["temporal"]["subject"]["protocol"].is_object());
    let cancel = Cancel::new();
    let bounds = fsl_replay_spine::route::route_bounds(
        fsl_replay_base::limits::default_value_limits(),
        &cancel,
    );
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let limits = command::RecoveryLimits {
        bytes: fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES,
        meaning_bytes: 257 * 1024 * 1024,
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        workspace_bytes: filament_eval::StorageLimits::default().builder_bytes,
    };
    let (terminal, accepted, commitment, _) =
        run_authenticated_prove(path, Vec::new(), &cancel, limits, &exec);
    let render = terminal.render_bytes();
    let verified = command::verify_native_prove_terminal(
        &accepted,
        terminal.outcome_bytes(),
        render,
        terminal.commitment(),
        limits,
        &exec,
    )
    .expect("the supervisor preserves the authenticated native protocol refutation");
    let item = &verified.outcome().items()[0];
    assert_eq!(item["record"]["result"], "refuted");
    assert_eq!(item["counterexample"]["subject"]["type"], "protocol-subject");
    assert_eq!(item["counterexample"], ordinary_item["counterexample"]);
    assert_eq!(item["replay"], ordinary_item["replay"]);
    assert_eq!(render, b"{}");
    let outcome = verified.outcome().as_json();
    drop(verified);

    let mut changed = outcome.clone();
    changed["items"][0]["counterexample"]["subject"]["protocol"] = json!("different-protocol");
    let changed = fsl_foundation::canonical_json::encode(&changed).unwrap();
    assert!(matches!(
        command::verify_native_prove_terminal(
            &accepted,
            &changed,
            render,
            terminal.commitment(),
            limits,
            &exec,
        ),
        Err(command::RecoveryRefusal::Association)
    ));
    let mut changed = outcome;
    changed["items"][0]["replay"]["target"]["state_clause"] = json!("different-clause");
    let changed = fsl_foundation::canonical_json::encode(&changed).unwrap();
    let changed_commitment =
        command::NativeTerminalCommitment::for_verified_native(commitment, &changed, render);
    assert!(matches!(
        command::verify_native_prove_terminal(
            &accepted,
            &changed,
            render,
            changed_commitment,
            limits,
            &exec,
        ),
        Err(command::RecoveryRefusal::Association)
    ));
}

#[test]
#[trace("FSpec-FR-833-AC-2", "FSpec-FR-833-AC-20", "FR-1046-AC-4")]
fn prove_package_normalizes_before_effect_binding_under_the_replay_bound() {
    let original = include_str!("../../../../examples/protocol-recommendation/workflow.native");
    let header = original
        .split_once("protocol Review")
        .expect("the fixture has its protocol")
        .0
        .replacen(
            "profile v =",
            "profile T = \"filament.temporal.infinite-trace/v1\";\nprofile v =",
            1,
        );
    let advice = "recommend Advise by Auditor on M::Counter::inc contracts [SpaceAvailable] \
        as (advice: Boolean) { true };";
    let source = format!(
        r#"{header}
protocol Review using P over (view: M::Counter) on origin {{
  observe role Auditor on M::Counter;
  role Seller on M::Counter;
  run sequence Main {{
    repeat Again by Seller visible () while {{ true }} sequence Body {{ {advice} }}
  }}
  finish Closed as (closed: Boolean) {{ true }};
}}
temporal Live using T over (view: M::Counter) clock "model-steps" on origin {{
  always eventually holds(view.value = 1)
}}
"#
    );
    let model = MODEL;
    let case = Case::new();
    case.write("workflow.native", source.as_bytes());
    case.write("counter.json", model);
    case.write(
        "start.json",
        include_bytes!("../../../../examples/protocol-recommendation/start.json"),
    );
    case.write(
        "source-invocation.json",
        include_bytes!("../../../../examples/protocol-recommendation/source-invocation.json"),
    );
    case.write(
        "source-pre.json",
        include_bytes!("../../../../examples/protocol-recommendation/source-pre.json"),
    );
    case.write(
        "source-post.json",
        include_bytes!("../../../../examples/protocol-recommendation/source-post.json"),
    );

    let mut prove = json!({
        "format":"native-prove/1",
        "request": {
            "invocation":{"authority":"example","identity":"recommendation-invocation",
                "revision_namespace":"example","revision":"1"},
            "source_observation":{"authority":"example","identity":"recommendation-source-pre"},
            "models":[{"format":"semantic-ir/2.0.0","source":{"file":"counter.json",
                "authority":"example","identity":"counter-model","document":"Counter","formal_revision":1}}],
            "documents":[{"file":"start.json"},{"file":"source-pre.json"},{"file":"source-post.json"}],
            "subject": {
                "initial_states":[{"authority":"example","identity":"recommendation-start"}],
                "universes":[{"authority":"example","identity":"recommendation-start"}],
                "protocol":{"protocol":"Review","over":{"reference":{"population":"ix://test/counter/counters","key":"counter"}},
                    "roles":{"Auditor":{"type":"model-binding","selection":"test/counter"},
                        "Seller":{"type":"model-binding","selection":"test/counter"}}}
            },
            "items":[{"claim":"Live","kind":"temporal-satisfaction"}]
        }
    });
    let selection = json!({"file":"workflow.native","authority":"example","identity":"recommendation",
        "document":"Recommendation","formal_revision":1});
    prove["request"]["program"] = json!({"source":selection.clone()});
    let package_request = case.json("compile.json", &json!({"format":"native-compile/1","request":{
        "models":[{"format":"semantic-ir/2.0.0","source":{"file":"counter.json",
            "authority":"example","identity":"counter-model","document":"Counter","formal_revision":1}}],
        "program":{"source":selection},"output":{"package":"package.json"},
        "handoff":{"directory":"handoff","package_name":"qsl-5706-prove-normalization",
            "native_join":{"storage":16777216_u64}}
    }}));
    command::compile(&fsl_command::command::CompileRequest::new(&package_request))
        .expect("protocol source emits a checked package handoff");

    let source_path = case.json("prove-source.json", &prove);
    let mut packaged = prove.clone();
    packaged["request"]
        .as_object_mut()
        .unwrap()
        .remove("program");
    packaged["request"]["package"] = json!({"directory":"handoff"});

    let unbound = command::prove(&source_path, &mut crate::negotiation::Fr290, &Cancel::new())
        .expect("source route produces the protocol counterexample");
    assert_authenticated_protocol_counterexample(&source_path, &unbound.outcome.items()[0]);
    let unbound_bytes = unbound.outcome.to_bytes().expect("source outcome writes");
    let item = &unbound.outcome.items()[0];
    let decision = item["counterexample"]["prefix"]
        .as_array()
        .unwrap()
        .iter()
        .chain(
            item["counterexample"]["loop"]
                .as_array()
                .into_iter()
                .flatten(),
        )
        .map(|step| &step["transition"]["recommendation"])
        .find(|record| record["type"] == "protocol-recommendation")
        .expect("counterexample carries the recommendation")
        .clone();
    let mut wrong_decision = decision;
    wrong_decision["type"] = json!("different-recommendation");
    let receipt = json!({"contract_version":"filament.effect-decision/v1",
        "decision":wrong_decision,"authority_grant":{},"idempotency_key":"caller-key",
        "effect_request":{},"transport_receipt":{},"lineage":{}});
    case.write("wrong-receipt.json", receipt.to_string().as_bytes());
    let reference = json!({"authority":"receipt-authority","identity":"wrong-receipt"});
    prove["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({
            "file":"wrong-receipt.json","identity":reference
        }));
    prove["request"]["items"][0]["effect_decisions"] = json!([reference]);
    let source_bound_path = case.json("prove-source-bound.json", &prove);
    packaged["request"] = prove["request"].clone();
    packaged["request"]
        .as_object_mut()
        .unwrap()
        .remove("program");
    packaged["request"]["package"] = json!({"directory":"handoff"});
    let package_bound_path = case.json("prove-package-bound.json", &packaged);

    let bound_outcome = command::prove(
        &source_bound_path,
        &mut crate::negotiation::Fr290,
        &Cancel::new(),
    )
    .expect("effect binding settles the wrong receipt as a refusal");
    let bound_bytes = bound_outcome
        .outcome
        .to_bytes()
        .expect("bound refusal outcome writes");
    let replay_bound = u64::try_from(bound_bytes.len()).expect("outcome size fits");
    assert!(
        u64::try_from(unbound_bytes.len()).unwrap() > replay_bound,
        "the source counterexample exceeds the post-binding refusal bound"
    );

    let run_bounded = |path: &std::path::Path| {
        let mut limits = CommandLimits::prove();
        limits
            .set(fsl_foundation::Setting::ReplayInputBytes, replay_bound)
            .expect("prove accepts replay.input_bytes");
        command::prove_with_limits(
            path,
            RunLimits::default(),
            &limits,
            &mut crate::negotiation::Fr290,
            &Cancel::new(),
        )
    };
    let source_error = run_bounded(&source_bound_path)
        .expect_err("source normalizes the larger result before binding");
    let package_error = run_bounded(&package_bound_path)
        .expect_err("package normalizes the larger result before binding");
    assert_eq!(source_error.category(), package_error.category());
    assert_eq!(source_error.category().exit_code(), 22);
    let refusals = [("source", source_error), ("package", package_error)];
    let [source_document, package_document] = refusals.map(|(route, error)| {
        let command::RunCause::AnalyzeOutcomeRead(command::AnalyzeReadError::Outcome(
            fsl_replay::OutcomeReadError::Canonical(filament_canonical::ReadError::Limit(limit)),
        )) = &error.cause
        else {
            panic!("{route} retains the outcome reader's byte ceiling: {error:?}");
        };
        assert_eq!(
            limit.kind,
            filament_canonical::LimitKind::InputBytes,
            "{route}"
        );
        assert_eq!(limit.bound, replay_bound, "{route}");
        assert!(limit.required > replay_bound, "{route}");
        let offered = limit.required;
        let bytes = fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
            .expect("bound refusal encodes");
        let mut document: Value = serde_json::from_slice(&bytes).expect("bound refusal is JSON");
        let diagnostic = &mut document["diagnostics"][0];
        assert_eq!(diagnostic["code"], "stage_limit_exceeded", "{route}");
        assert_eq!(
            diagnostic["details"]["actual"],
            offered.to_string(),
            "{route}"
        );
        let message = format!(
            "analyze outcome could not be read: the outcome needs {offered} bytes but \
             replay.input_bytes is {replay_bound}; raise it with --limit \
             replay.input_bytes={offered}"
        );
        assert_eq!(diagnostic["message"], message, "{route}");
        diagnostic["details"]["actual"] = Value::Null;
        diagnostic["message"] = json!(message.replace(&offered.to_string(), "<offered>"));
        document
    });
    assert_eq!(package_document, source_document);
}

#[test]
#[trace("FSpec-FR-833-AC-6", "FSpec-FR-833-AC-20", "FSpec-FR-290-AC-1")]
fn prove_unknown_backend_is_invalid_capability_without_a_result_entry() {
    let (_case, path) = prove_request_for_backend("missing-backend");
    let result = command::prove(&path, &mut crate::negotiation::Fr290, &Cancel::new())
        .expect("an item refusal is a settled prove outcome");
    assert_eq!(result.exit_code, 20);
    let item = &result.outcome.items()[0];
    assert!(item.get("result").is_none());
    assert_eq!(item["request"]["kind"], "temporal-satisfaction");
    assert_eq!(item["request"]["backend"], "missing-backend");
    assert_eq!(item["record"]["settled_by"], "disposition");
    assert_eq!(item["record"]["diagnostic"]["cause"], "unknown-backend");
    assert!(item["request"]["claim"]["node"].is_object());
    assert!(item["request"]["claim"]["occurrence"].is_object());
}

#[test]
#[trace("FSpec-FR-290-AC-7")]
fn prove_refuses_a_negotiator_target_outside_the_candidates() {
    struct Substitute;

    impl fsl_analyze::analyze::document::Negotiate for Substitute {
        fn negotiate(
            &mut self,
            _: &fsl_analyze::analyze::ClaimItem,
            candidates: &fsl_route::CandidateOutcome,
            _: &filament_exact::Bounds,
            _: &filament_exact::StorageBudget,
            _: &Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            let fsl_route::CandidateOutcome::Candidates(candidates) = candidates else {
                panic!("the prove item has one registered candidate");
            };
            let [candidate] = candidates.candidates() else {
                panic!("the prove item has one eligible candidate");
            };
            assert_eq!(candidate.id().as_str(), "intended");
            Ok((
                fsl_route::routing::RouteDisposition::Supported(fsl_route::Candidate::new(
                    fsl_foundation::BackendId::new("substitute"),
                )),
                None,
            ))
        }
    }

    let (case, _) = prepare_source_case();
    case.write("workflow.fsl", proof_eligible_source().as_bytes());
    let compile = json!({"format":"native-compile/1","request":{
        "models":[model_selection()],
        "program":{"source":source_selection()},
        "output":{"package":"package.json"},
        "handoff":{"directory":"handoff","package_name":"prove-negotiation",
            "native_join":{"storage":16777216_u64}}
    }});
    let compile_path = case.json("compile-negotiation.json", &compile);
    command::compile(&command::CompileRequest::new(&compile_path))
        .expect("source emits the checked package handoff");

    for route in ["source", "package"] {
        for (selection, named) in [("explicit", true), ("automatic", false)] {
            let mut request = prove_request(route == "package");
            let mut item = json!({"claim":"Positive", "kind":"value-validity"});
            if named {
                item["backend"] = json!("intended");
            }
            request["request"]["items"][0] = item;
            let path = case.json(&format!("prove-{route}-{selection}.json"), &request);
            let intended = Arc::new(std::sync::Mutex::new(Vec::new()));
            let substitute = Arc::new(std::sync::Mutex::new(Vec::new()));
            let mut providers = vec![proof_backend("intended", Arc::clone(&intended))];
            if named {
                providers.push(proof_backend("substitute", Arc::clone(&substitute)));
            }
            let result = command::prove_with_providers_and_limits(
                &path,
                RunLimits::default(),
                &CommandLimits::prove(),
                &mut Substitute,
                providers,
                &ProviderOptions {
                    engine_set: fsl_analyze::provider::EngineSet::Empty,
                    ..ProviderOptions::default()
                },
                &Cancel::new(),
            );
            assert!(
                intended.lock().unwrap().is_empty() && substitute.lock().unwrap().is_empty(),
                "{route}/{selection}: a substituted target reached a provider"
            );
            let error = result.expect_err("a substituted target is a route invariant failure");
            assert!(matches!(error.cause, command::RunCause::AnalyzeFault));
        }
    }
}

#[test]
#[trace("FSpec-FR-833-AC-7", "FSpec-FR-833-AC-20", "FSpec-FR-290-AC-1")]
fn prove_known_backend_without_a_candidate_is_unsupported() {
    let (_case, path) = prove_request_for_backend("contract-checker");
    let result = command::prove(&path, &mut crate::negotiation::Fr290, &Cancel::new())
        .expect("an unsupported candidate is a settled prove outcome");
    assert_eq!(result.exit_code, 21);
    let item = &result.outcome.items()[0];
    assert_eq!(item["category"], "unsupported");
    assert!(item.get("result").is_none());
    assert_eq!(item["request"]["kind"], "temporal-satisfaction");
    assert_eq!(item["request"]["backend"], "contract-checker");
    assert_eq!(item["request"]["candidates"]["backends"], json!([]));
    assert_eq!(item["record"]["settled_by"], "disposition");
    assert_eq!(item["record"]["result"], "unsupported");
    assert_eq!(
        item["record"]["diagnostic"]["code"],
        "unsupported_projection"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"],
        "unsupported-requested-capability"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["kind"],
        "temporal-satisfaction"
    );
    assert!(item["request"]["claim"]["node"].is_object());
    assert!(item["request"]["claim"]["occurrence"].is_object());
}

fn record_prove_case() -> Case {
    let case = Case::new();
    case.write(
        "brake-at-18.fsl",
        br#"language "ix:native" edition "1-draft";
profile inf = "filament.temporal.infinite-trace/v1";
record Reading { rpm: Int[0, 65535]; brake: Boolean; }
temporal BrakeAt18 using inf over (r: Reading) clock "readings" on origin {
  always holds(r.rpm >= 18 implies r.brake)
}
"#,
    );
    case
}

fn record_prove_request(case: &Case, file: &str, item: Value) -> std::path::PathBuf {
    case.json(
        file,
        &json!({"format":"native-prove/1","request":{
            "models":[],
            "program":{"source":{"file":"brake-at-18.fsl","authority":"a","identity":"b",
                "document":"B","formal_revision":1}},
            "items":[item]
        }}),
    )
}

#[test]
#[trace("FSpec-FR-833-AC-7", "FSpec-FR-833-AC-20")]
fn prove_record_temporal_claim_without_a_model_or_recording_is_unsupported() {
    let case = record_prove_case();
    let path = record_prove_request(&case, "prove.json", json!({"claim":"BrakeAt18"}));

    let result = command::prove(&path, &mut crate::negotiation::Fr290, &Cancel::new())
        .expect("a record claim without model input must settle as unsupported");
    assert_eq!(result.exit_code, 21, "{}", result.outcome.as_json());
    let item = &result.outcome.items()[0];
    assert_eq!(item["category"], "unsupported");
    assert!(item.get("result").is_none());
    assert_eq!(item["request"]["kind"], "temporal-satisfaction");
    assert_eq!(
        item["record"]["diagnostic"]["code"],
        "unsupported_projection"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"],
        "unsupported-requested-capability"
    );
    assert_eq!(item["request"]["candidates"]["backends"], json!([]));
    assert!(item["request"]["claim"]["node"].is_object());
    assert!(item["request"]["claim"]["occurrence"].is_object());
}

#[test]
#[trace("FSpec-FR-833-AC-6", "FSpec-FR-833-AC-20", "FR-967-AC-1")]
fn prove_record_missing_input_keeps_unknown_backend_and_option_refusals() {
    let case = record_prove_case();
    for (file, item, cause, has_claim_locus) in [
        (
            "prove-record-unknown-backend.json",
            json!({"claim":"BrakeAt18", "backend":"missing-backend"}),
            "unknown-backend",
            true,
        ),
        (
            "prove-record-unknown-option.json",
            json!({"claim":"BrakeAt18", "backend":"contract-checker", "options":{"mystery":"x"}}),
            "unknown-option",
            false,
        ),
    ] {
        let path = record_prove_request(&case, file, item);
        let result = command::prove(&path, &mut crate::negotiation::Fr290, &Cancel::new())
            .expect("invalid backend selections settle on the item");
        assert_eq!(result.exit_code, 20, "{}", result.outcome.as_json());
        let item = &result.outcome.items()[0];
        assert_eq!(item["category"], "refusal", "{}", result.outcome.as_json());
        assert_eq!(
            item["record"]["diagnostic"]["cause"],
            cause,
            "{}",
            result.outcome.as_json()
        );
        if has_claim_locus {
            assert!(item["request"]["claim"]["node"].is_object());
            assert!(item["request"]["claim"]["occurrence"].is_object());
        }
    }
}
