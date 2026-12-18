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

fn kani_scope_source() -> String {
    SOURCE.replace(
        "function Positive using values(n: Int[0, 3]): Boolean pure { n >= 0 }",
        "function Sibling using values(n: Int[0, 3], spare: Int[0, 3]): Boolean pure { n >= 0 }\n\
         function Positive using values(n: Int[0, 3], spare: Int[0, 3]): Boolean pure { n >= 0 }\n\
         record Inner { level: Int[0, 3]; spare: Int[0, 7]; }\n\
         record Outer { inner: Inner; }\n\
         function Nested using values(p: Outer): Boolean pure { p.inner.level >= 0 }",
    )
}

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

#[derive(Clone, Copy, Debug)]
enum KaniRange {
    Checked,
    WrongLocus,
    WrongOccurrence,
    WrongBound,
    Extra,
    UnreadParameter,
    Nested { include_unread: bool },
    GenericBasis,
}

#[derive(Debug)]
struct FullKaniStage {
    range: KaniRange,
}

#[derive(Debug)]
struct LinkedResultSequenceStage {
    results: Vec<Value>,
    accounting: Vec<Value>,
}

#[derive(Debug)]
struct LinkedResultDocumentStage(Value);

#[derive(Debug)]
struct SupportedWithoutResultStage;

impl fsl_analyze::analyze::LinkedResultProvider for SupportedWithoutResultStage {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Value, fsl_replay::ToolFailure> {
        let rows = request
            .items()
            .iter()
            .map(|item| item.index().get())
            .collect::<Vec<_>>();
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":rows.iter().map(|index| json!({"request_index":index,"disposition":"supported"})).collect::<Vec<_>>(),
            "artifacts":[], "results":[], "counterexamples":[],
            "accounting":rows.iter().map(|index| json!({"request_index":index,"settled_by":"result"})).collect::<Vec<_>>()
        }))
    }
}

impl fsl_analyze::analyze::LinkedResultProvider for LinkedResultSequenceStage {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Value, fsl_replay::ToolFailure> {
        let row_at = |rows: &[Value], index: usize| {
            let mut row = rows[index].clone();
            row["request_index"] = json!(index);
            row
        };
        let results = request
            .items()
            .iter()
            .map(|item| row_at(&self.results, item.index().get() as usize))
            .collect::<Vec<_>>();
        let accounting = request
            .items()
            .iter()
            .map(|item| row_at(&self.accounting, item.index().get() as usize))
            .collect::<Vec<_>>();
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":request.items().iter().map(|item| json!({
                "request_index":item.index().get(), "disposition":"supported"
            })).collect::<Vec<_>>(),
            "artifacts":[], "results":results, "counterexamples":[],
            "accounting":accounting
        }))
    }
}

impl fsl_analyze::analyze::LinkedResultProvider for LinkedResultDocumentStage {
    fn settle(
        &self,
        _request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Value, fsl_replay::ToolFailure> {
        Ok(self.0.clone())
    }
}

impl fsl_analyze::analyze::LinkedResultProvider for FullKaniStage {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Value, fsl_replay::ToolFailure> {
        let graph = fsl_replay::WireGraph::read_package_bytes(request.package().bytes()).unwrap();
        let results = request
            .items()
            .iter()
            .zip(request.targets())
            .map(|(item, target)| {
                let fsl_analyze::provider::ProviderTarget::Value(target) = target else {
                    panic!("the Kani fixture selects a scalar value target");
                };
                let claim = || json!({"node": graph.wire_value(item.occurrence().node()).unwrap(),
                           "occurrence": {"role": item.occurrence().origin().role().as_str(),
                                          "ordinal": item.occurrence().origin().ordinal()}});
                let parameter_at = |slot: usize, declaration_start: usize| {
                    let node = graph.wire_id(&target.parameters()[slot].node()).unwrap();
                    let document: Value = serde_json::from_slice(request.package().bytes()).unwrap();
                    let node_id = serde_json::to_value(node).unwrap();
                    let ordinal = document["source_map"].as_array().unwrap().iter().find(|row| {
                        row["node_id"] == node_id && row["role"] == "expression"
                            && row["regions"].as_array().unwrap().iter().any(|region| region["start"] == declaration_start)
                    }).unwrap()["ordinal"].clone();
                    json!({"node": graph.wire_value(&target.parameters()[slot].node()).unwrap(),
                           "occurrence": {"role": "expression", "ordinal": ordinal}})
                };
                let source = kani_scope_source();
                let parameter = || parameter_at(0, source.rfind("n: Int[0, 3], spare").unwrap());
                let range = |locus: Value, upper: &str| {
                    json!({"kind":"effective-range", "locus":locus, "lower":"0", "upper":upper})
                };
                let mut scope = match self.range {
                    KaniRange::Checked => vec![range(parameter(), "3")],
                    KaniRange::WrongLocus => vec![range(claim(), "3")],
                    KaniRange::WrongOccurrence => {
                        let locus = parameter_at(0, source.find("n: Int[0, 3], spare").unwrap());
                        assert_ne!(locus["occurrence"], parameter()["occurrence"]);
                        vec![range(locus, "3")]
                    }
                    KaniRange::WrongBound => vec![range(parameter(), "4")],
                    KaniRange::Extra => vec![range(parameter(), "3"), range(claim(), "3")],
                    KaniRange::UnreadParameter => vec![range(parameter(), "3"), range(
                        parameter_at(1, source.rfind("spare: Int[0, 3]").unwrap()), "3"
                    )],
                    KaniRange::Nested { include_unread } => {
                        let member = |name| {
                            let mut root = parameter_at(0, source.find("p: Outer").unwrap());
                            root["members"] = json!(["inner", name]);
                            root
                        };
                        let mut scope = vec![range(member("level"), "3")];
                        if include_unread {
                            scope.push(range(member("spare"), "7"));
                        }
                        scope
                    }
                    KaniRange::GenericBasis => return json!({
                        "request_index": item.index().get(), "backend":"kani", "kind":"value-validity",
                        "result":"proved", "basis":{"type":"exhaustive"}, "certification":"uncertified"
                    }),
                };
                scope.sort_by_cached_key(|entry| entry["locus"].to_string());
                json!({
                    "request_index": item.index().get(),
                    "backend": "kani",
                    "kind": "value-validity",
                    "result": "proved",
                    "basis": {"type":"bounded-proof", "checks":17},
                    "certification": "uncertified",
                    "scope": scope
                })
            })
            .collect::<Vec<_>>();
        let accounting = request
            .items()
            .iter()
            .map(|item| {
                json!({"request_index":item.index().get(), "settled_by":"result",
                    "tool":{"name":"cargo-kani", "version":"0.67.0"}})
            })
            .collect::<Vec<_>>();
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions": request.items().iter().map(|item| json!({
                "request_index":item.index().get(), "disposition":"supported"
            })).collect::<Vec<_>>(), "artifacts":[], "results":results,
            "counterexamples":[], "accounting":accounting
        }))
    }
}

#[derive(Debug)]
enum FullVerusStage {
    Proved,
    ProvedFinalProbeStopped,
    ProvedFinalProbeUnavailable,
    ProvedSelectionProbeStopped,
    ProvedSelectionProbeUnavailable,
    SourceContract {
        wrong_role: bool,
        wrong_premises: bool,
    },
    Unproved,
    EvaluationStopped(Value),
    GenericBasis,
    RequiresBound,
    InvalidRequest,
    Mixed,
    Unsupported,
    ToolUnavailable,
    Both,
    Neither,
}

impl fsl_analyze::analyze::LinkedResultProvider for FullVerusStage {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Value, fsl_replay::ToolFailure> {
        let results = request
            .items()
            .iter()
            .map(|item| {
                if matches!(self, Self::Unproved) {
                    return json!({
                        "request_index": item.index().get(), "backend": "verus",
                        "kind":"operation-contract", "result":"inconclusive",
                        "cause":{"type":"verus-obligation-unproved"}
                    });
                }
                if let Self::EvaluationStopped(cause) = self {
                    return json!({
                        "request_index": item.index().get(), "backend": "verus",
                        "kind":"operation-contract", "result":"inconclusive",
                        "cause": cause
                    });
                }
                if matches!(self, Self::GenericBasis) {
                    return json!({
                        "request_index":item.index().get(), "backend":"verus", "kind":"operation-contract",
                        "result":"proved", "basis":{"type":"exhaustive"}, "certification":"uncertified"
                    });
                }
                if matches!(self, Self::ToolUnavailable) {
                    return json!({
                        "request_index":item.index().get(), "backend":"verus", "kind":"operation-contract",
                        "result":"unsupported", "diagnostic":{
                            "code":"unsupported_projection", "cause":"tool-unavailable",
                            "detail":{"kind":"operation-contract","backend":"verus","absent":"verus"}
                        }
                    });
                }
                if let Self::SourceContract { wrong_role, wrong_premises } = self {
                    let bytes = request.package().bytes();
                    let document: Value = serde_json::from_slice(bytes).unwrap();
                    let graph = fsl_replay::WireGraph::read_package_bytes(bytes).unwrap();
                    let object = document["semantic_graph"]["nodes"].as_array().unwrap().iter()
                        .find(|node| node["declaration"]["qualified_name"] == json!(["Lamp"]))
                        .unwrap();
                    let node = serde_json::from_value(object["node_id"].clone()).unwrap();
                    let key = graph.key(&node).unwrap();
                    let mut occurrence = object["occurrences"].as_array().unwrap().iter()
                        .find(|occurrence| occurrence["role"] == "declaration").unwrap().clone();
                    if *wrong_role {
                        occurrence["role"] = json!("generated");
                    }
                    let range = |field: &str, upper: &str| json!({
                        "kind":"effective-range", "locus":{
                            "node":graph.wire_value(&key).unwrap(), "occurrence":occurrence, "members":[field]
                        }, "lower":"0", "upper":upper
                    });
                    use fsl_replay::contract_check::ContractSubject;
                    let fsl_analyze::provider::ProviderTarget::Contract(claim) = &request.targets()[item.index().get()] else {
                        panic!("this fixture selects operation contracts");
                    };
                    let post = matches!(claim.subject(), ContractSubject::Postcondition { .. });
                    let pre = matches!(claim.subject(), ContractSubject::Precondition { .. });
                    let mut scope = vec![range("level", "3")];
                    if post {
                        scope.push(range("unused", "7"));
                    }
                    scope.sort_by_cached_key(|entry| entry["locus"].to_string());
                    if post || pre && *wrong_premises {
                        let sibling = if post && *wrong_premises { "Unrelated" } else { "Ready" };
                        let mut premises = document["claim_names"].as_array().unwrap().iter()
                            .filter(|row| row["name"] == "Below" || row["name"] == sibling)
                            .map(|row| {
                                let id = serde_json::from_value(row["declaration"].clone()).unwrap();
                                let key = graph.key(&id).unwrap();
                                json!({"kind":"authored-precondition","locus":{
                                    "node":graph.wire_value(&key).unwrap(), "occurrence":row["occurrence"]
                                }})
                            }).collect::<Vec<_>>();
                        assert_eq!(premises.len(), 2);
                        premises.sort_by_cached_key(|entry| entry["locus"].to_string());
                        scope.extend(premises);
                    }
                    return json!({
                        "request_index":item.index().get(), "backend":"kani", "kind":"operation-contract",
                        "result":"proved", "basis":{"type":"bounded-proof","checks":3},
                        "certification":"uncertified", "scope":scope
                    });
                }
                json!({
                    "request_index": item.index().get(),
                    "backend": "verus",
                    "kind": "operation-contract",
                    "result": "proved",
                    "basis": {"type":"verus", "function":["Queue", "Counter", "inc"],
                        "tool":{"name":"verus", "version":"0.2026.12.17", "options":["--rlimit", "400", "--rlimit", "400"]}},
                    "certification": "uncertified",
                    "scope": []
                })
            })
            .collect::<Vec<_>>();
        let disposition = match self {
            Self::RequiresBound => Some(("requires-bound", None)),
            Self::InvalidRequest | Self::Both | Self::Mixed => Some((
                "invalid-request",
                Some(json!({
                    "code":"invalid_capability", "cause":"missing-link",
                    "detail":{"link":"Queue::Counter::inc"}
                })),
            )),
            Self::Unsupported => Some((
                "unsupported",
                Some(json!({
                    "code":"unsupported_projection", "cause":"unsupported-construct",
                    "detail":{"construct":"opaque-operation"}
                })),
            )),
            _ => None,
        };
        let has_disposition =
            |index| disposition.is_some() && (!matches!(self, Self::Mixed) || index == 0);
        let dispositions = request
            .items()
            .iter()
            .rev()
            .filter_map(|item| {
                if matches!(self, Self::ToolUnavailable) {
                    return Some(
                        json!({"request_index":item.index().get(),"disposition":"supported"}),
                    );
                }
                if !has_disposition(item.index().get()) {
                    return None;
                }
                let (disposition, diagnostic) = disposition.as_ref()?;
                let mut entry =
                    json!({"request_index":item.index().get(),"disposition":disposition});
                if let Some(diagnostic) = diagnostic {
                    entry["diagnostic"] = diagnostic.clone();
                }
                Some(entry)
            })
            .collect::<Vec<_>>();
        let accounting = request
            .items()
            .iter()
            .rev()
            .map(|item| {
                if has_disposition(item.index().get()) {
                    return json!({"request_index":item.index().get(), "settled_by":"disposition"});
                }
                if matches!(self, Self::ToolUnavailable) {
                    return json!({"request_index":item.index().get(), "settled_by":"result"});
                }
                let mut row = json!({"request_index":item.index().get(), "settled_by":"result",
                    "tool":{"name":request.backend().as_str(), "version":"0.2026.12.17"}});
                match self {
                    Self::ProvedFinalProbeStopped => {
                        row["failure_detail"] = json!({"type":"stopped", "phase":"final_probe"});
                    }
                    Self::ProvedFinalProbeUnavailable => {
                        row["failure_detail"] =
                            json!({"type":"unavailable", "phase":"final_probe"});
                    }
                    Self::ProvedSelectionProbeStopped => {
                        row["failure_detail"] =
                            json!({"type":"stopped", "phase":"selection_probe"});
                    }
                    Self::ProvedSelectionProbeUnavailable => {
                        row["failure_detail"] =
                            json!({"type":"unavailable", "phase":"selection_probe"});
                    }
                    _ => {}
                }
                row
            })
            .collect::<Vec<_>>();
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":dispositions, "artifacts":[],
            "results": results.into_iter().enumerate().filter_map(|(index, result)| {
                (!matches!(self, Self::Neither) && (matches!(self, Self::Both) || !has_disposition(index))).then_some(result)
            }).collect::<Vec<_>>(),
            "counterexamples":[], "accounting":accounting
        }))
    }
}

#[test]
#[trace("FSpec-FR-331-AC-95")]
fn prove_linked_source_contract_uses_checked_field_and_premise_occurrences() {
    let (case, _) = prepare_source_case();
    case.write(
        "workflow.fsl",
        format!("{SOURCE}\nobject Lamp {{ level: Int[0, 3]; unused: Int[0, 7]; population lamps; operation storeLevel(n: Int[0, 3]) modifies self.level; operation pulse() modifies self.level; }}\n\
            invariant Bounded using values on Lamp at current {{ self.level >= 0 }}\n\
            pre Below using values on Lamp::pulse {{ self.level <= 3 }}\n\
            pre Ready using values on Lamp::pulse {{ self.level >= 0 }}\n\
            pre Unrelated using values on Lamp::storeLevel {{ self.level <= 3 }}\n\
            post Pulsed using values on Lamp::pulse {{ self.level >= pre(self.level) }}\n").as_bytes(),
    );
    case.write(
        "proof-crate/Cargo.toml",
        b"[package]\nname=\"proof-crate\"\n",
    );
    case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
    case.write("bin/cargo-kani", b"tool\n");
    let compile_path = case.json(
        "compile-source-invariant.json",
        &json!({
            "format":"native-compile/1",
            "request":{
                "models":[model_selection()], "program":{"source":source_selection()},
                "output":{"package":"package.json"},
                "handoff":{"directory":"handoff", "package_name":"linked-source-invariant",
                    "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
            }
        }),
    );
    command::compile(&fsl_command::command::CompileRequest::new(&compile_path)).unwrap();
    for package in [false, true] {
        let mut request = prove_request(package);
        request["request"]["items"] = json!(["Bounded", "Below", "Pulsed"].map(|claim| json!({
            "claim":claim, "kind":"operation-contract", "backend":"kani",
            "options":{"crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani"}
        })));
        let path = case.json("prove-source-invariant.json", &request);
        for (wrong_role, wrong_premises) in [(false, false), (true, false), (false, true)] {
            let result = command::prove_with_providers_and_limits(
                &path,
                RunLimits::default(),
                &CommandLimits::prove(),
                &crate::negotiation::Fr290,
                vec![linked_kani_backend_with(Box::new(
                    FullVerusStage::SourceContract {
                        wrong_role,
                        wrong_premises,
                    },
                ))],
                &ProviderOptions {
                    engine_set: fsl_analyze::provider::EngineSet::Empty,
                    ..ProviderOptions::default()
                },
                &Cancel::new(),
            )
            .unwrap();
            assert_eq!(result.outcome.items().len(), 3);
            for (index, item) in result.outcome.items().iter().enumerate() {
                if wrong_role || wrong_premises && index != 0 {
                    assert_eq!(item["result"], "failed", "{item}");
                    assert!(
                        result.outcome.diagnostics().iter().any(|diagnostic| {
                            diagnostic["code"] == "invalid_result"
                                && diagnostic.to_string().contains("/scope/")
                        }),
                        "{:?}",
                        result.outcome.diagnostics()
                    );
                } else {
                    assert_eq!(item["result"], "proved", "{item}");
                    let scope = item["record"]["scope"].as_array().unwrap();
                    assert_eq!(scope.len(), if index == 2 { 4 } else { 1 }, "{scope:?}");
                    assert_eq!(scope[0]["locus"]["members"], json!(["level"]));
                    assert_eq!(scope[0]["locus"]["occurrence"]["role"], "declaration");
                }
            }
        }
    }
}

const PRESERVATION_SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile values = "filament.model.complete/v1";
model Queue = "test/counter";
bound Scope on Queue::counters [1]
body Increment using values on Queue::Counter::inc(n, details) { n >= 0 and details.inner.flag }
body Store using values on Queue::Counter::set(n, details) { n >= 0 and details.inner.flag }
pre IncAllowed using values on Queue::Counter::inc { n >= 0 }
pre SetAllowed using values on Queue::Counter::set { n >= 0 }
pre SkipAllowed using values on Queue::Counter::skip { true }
invariant Held using values on Queue::Counter at current { self.value }
invariant HeldWithSpare using values on Queue::Counter at current { self.value and self.spare >= 0 }
abstraction CounterImpl using values {
  type Queue::Counter to "implementation::Counter" { value to "value"; spare to "spare" means Int[0, 3]; };
  operation Queue::Counter::inc to "implementation::Counter::inc" receiver "self" (n to "n" means Int[0, 3], details to "details") result means Boolean;
  operation Queue::Counter::set to "implementation::Counter::set" receiver "self" (n to "n" means Int[0, 5], details to "details") result means Boolean;
}
"#;

fn preservation_model() -> Value {
    let mut model: Value = serde_json::from_slice(MODEL).unwrap();
    model["constructs"].as_array_mut().unwrap().push(json!({
        "kind":{"module":"test/counter","name":"record_value_type"},
        "moduleVersion":"1.0.0",
        "construct":{"identity":"none","shape":"record","members":{},
            "meaning":"filament.meaning.model.record-value-type/v1"}
    }));
    let origin = |id: &str| {
        json!({"generated":{"generatorIdentity":id,
            "generatorVersion":"1.0.0", "inputIdentities":[id]}})
    };
    let multiplicity = json!({"lower":1,"upper":1,"ordered":false,"unique":true});
    let member = |id: &str, name: &str, ty: &str| {
        json!({"identity":id,"name":name,"typeRef":ty,"presence":"required",
            "nullable":false,"defaultKind":"none","multiplicity":multiplicity,
            "origin":origin(id)})
    };
    let types = model["types"].as_array_mut().unwrap();
    let wide = types[0].to_string().replace("Level", "Wide");
    let mut wide: Value = serde_json::from_str(&wide).unwrap();
    wide["constraints"][1]["operands"]["value"] = json!("5");
    let counter = &mut types[1];
    let boolean = "ix://filament/native/Boolean";
    counter["fields"][0]["typeRef"] = json!(boolean);
    let spare = counter["fields"][0].to_string().replace("value", "spare");
    let mut spare: Value = serde_json::from_str(&spare).unwrap();
    spare["typeRef"] = json!("ix://test/counter/Level");
    counter["fields"].as_array_mut().unwrap().push(spare);
    let invariant = "ix://test/counter/Counter/SpareWithinCapacity";
    counter["clauses"] = json!([{
        "identity":invariant, "language":"filament", "clauseId":"SpareWithinCapacity",
        "text":"self.spare <= 3",
        "origin":origin(invariant)
    }]);
    let operation = |name: &str, domain: &str| {
        let id = format!("ix://test/counter/Counter/{name}");
        let parameter = format!("{id}/n");
        json!({"identity":id,"name":name,"params":[
            member(&parameter, "n", domain),
            member(&format!("{id}/details"), "details", "ix://test/counter/Details")
        ],"pre":[],"post":[],"origin":origin(&id),
          "returns":{"typeRef":boolean,"multiplicity":multiplicity,"nullable":false},
          "frame":{"modifies":["ix://test/counter/Counter/value"],"creates":[],"deletes":[]}})
    };
    counter["operations"] = json!([
        operation("set", "ix://test/counter/Wide"),
        operation("inc", "ix://test/counter/Level"),
        operation("skip", "ix://test/counter/Wide"),
    ]);
    types.push(wide);
    let record = |name: &str, field: Value| {
        let identity = format!("ix://test/counter/{name}");
        json!({"identity":identity,"displayName":name,
            "kind":{"module":"test/counter","name":"record_value_type"},
            "roles":[],"origin":origin(&identity),"constraints":[],"extensions":[],
            "unknownPolicy":"reject","fields":[field],"supertypes":[]})
    };
    types.push(record(
        "Details",
        member(
            "ix://test/counter/Details/inner",
            "inner",
            "ix://test/counter/Inner",
        ),
    ));
    let mut inner = record(
        "Inner",
        member("ix://test/counter/Inner/flag", "flag", boolean),
    );
    let invariant = "ix://test/counter/Inner/FlagHolds";
    inner["clauses"] = json!([{"identity":invariant, "language":"filament",
        "clauseId":"FlagHolds","text":"self.flag","origin":origin(invariant)}]);
    types.push(inner);
    model
}

#[derive(Debug)]
struct PreservationStage {
    omit_premise: bool,
    wrong_field_role: bool,
    omit_field: bool,
    extra_premise: bool,
}

impl fsl_analyze::analyze::LinkedResultProvider for PreservationStage {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Value, fsl_replay::ToolFailure> {
        let [fsl_analyze::provider::ProviderTarget::Contract(claim)] = request.targets() else {
            panic!("one invariant target")
        };
        assert!(matches!(
            claim.subject(),
            fsl_replay::contract_check::ContractSubject::Invariant { .. }
        ));
        use fsl_analyze::provider::ProviderBoundItemView;
        use fsl_package::{
            EntryValueDomain, EntryValueSlot, EntryValues, PremiseTarget, ProviderBoundItem,
        };
        let admitted = request
            .admitted_package()
            .expect("the declaration owner is admitted");
        let values: &EntryValues = request
            .entry_values(0)
            .expect("the routed invariant's entry values");
        let Some(Ok(ProviderBoundItemView::InvariantOperations(
            ProviderBoundItem::InvariantOperations(operations),
        ))) = request.bound_item(0)
        else {
            panic!("the invariant carries its bound operation groups");
        };
        let proof_job = request
            .proof_job(0)
            .expect("the admitted invariant has a prepared proof job")
            .expect("its typed proof inputs were prepared");
        let model_context = request
            .model_context(0)
            .expect("the invariant has its prepared model context")
            .expect("the checked model context was prepared");
        assert!(std::ptr::eq(
            proof_job.initial(),
            model_context.initial_cases()
        ));
        let Some(fsl_package::ProviderBoundItem::InvariantOperations(links)) = proof_job.binding()
        else {
            panic!("the proof job retains invariant operation links")
        };
        let context = &links[0].binding.context;
        let foreign_context = admitted
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| &node.node_id)
            .find(|node| *node != context)
            .cloned()
            .expect("the checked package has a different context identity");
        let foreign_initial = [fsl_package::InitialCase::new(
            admitted,
            &foreign_context,
            None,
            json!({"value": false, "spare": 0}),
        )];
        let dependencies = proof_job.dependencies().collect::<Vec<_>>();
        assert!(matches!(
            fsl_package::ProofJob::new(
                admitted,
                proof_job.claim(),
                proof_job.kind(),
                proof_job.obligation(),
                proof_job.entries(),
                proof_job.binding(),
                proof_job.constraint(),
                proof_job.premises(),
                &dependencies,
                &foreign_initial,
            ),
            Err(fsl_package::ProofJobRefusal::InitialStateMismatch)
        ));
        assert!(std::ptr::eq(proof_job.entries(), values));
        assert_eq!(proof_job.claim(), claim.claim());
        assert!(matches!(
            proof_job.binding(),
            Some(ProviderBoundItem::InvariantOperations(links))
                if std::ptr::eq(links, operations)
        ));
        assert!(!proof_job.initial().is_empty());
        assert!(std::ptr::eq(operations, values.preservation()));
        assert_eq!(
            operations
                .iter()
                .map(|entry| entry.identity())
                .collect::<Vec<_>>(),
            [
                "ix://test/counter/Counter/inc",
                "ix://test/counter/Counter/set"
            ]
        );
        let spare = values
            .values()
            .iter()
            .find(|value| {
                value.read()
                    && matches!(value.slot(), EntryValueSlot::Field { name, .. } if name == "spare")
            })
            .expect("the drawn receiver field");
        let field_declaration = spare
            .declaration(admitted)
            .expect("the checked field declaration");
        assert_eq!(field_declaration.package.name(), admitted.name());
        assert_eq!(field_declaration.source.role.as_wire(), "generated");
        assert_eq!(field_declaration.source.ordinal, 0);
        assert!(
            matches!(spare.slot(), EntryValueSlot::Field { declaring_type, .. }
            if declaring_type == &field_declaration.node.node_id)
        );
        for (operation, upper) in operations.iter().zip([3_i64, 5]) {
            let [parameter, details] = operation.parameters() else {
                panic!("two parameters per operation")
            };
            assert!(parameter.read() && parameter.members().is_empty());
            let EntryValueDomain::Integer {
                bounds: Some(bounds),
            } = parameter.domain()
            else {
                panic!("the original parameter has a checked integer interval");
            };
            assert_eq!(bounds.lower(), &filament_exact::Integer::from(0_i64));
            assert_eq!(bounds.upper(), &filament_exact::Integer::from(upper));
            let declaration = parameter
                .declaration(admitted)
                .expect("the checked parameter declaration");
            assert_eq!(declaration.source.role.as_wire(), "expression");
            assert!(matches!(parameter.slot(), EntryValueSlot::Parameter {
                name, position: 0, anchor: Some(anchor), declaration: node
            } if name == "n" && anchor == &operation.anchor && node == &declaration.node.node_id));
            assert!(matches!(details.slot(), EntryValueSlot::Parameter {
                name, position: 1, anchor: Some(anchor), ..
            } if name == "details" && anchor == &operation.anchor));
            let declared = details
                .declaration(admitted)
                .expect("the checked record parameter");
            assert!(
                matches!(details.domain(), EntryValueDomain::Other { type_node, .. }
                if type_node == &declared.node.semantic_type)
            );
        }
        let bytes = request.package().bytes();
        let document: Value = serde_json::from_slice(bytes).unwrap();
        let graph = fsl_replay::WireGraph::read_package_bytes(bytes).unwrap();
        let rule_premises = request.rule_premises(0).expect("the checked premises");
        assert_eq!(rule_premises.len(), 5);
        for name in ["Held", "HeldWithSpare"] {
            let row = document["claim_names"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["name"] == name)
                .unwrap();
            assert!(
                rule_premises.iter().any(|premise| {
                    premise.target == PremiseTarget::Context
                        && premise.occurrence.node()
                            == &graph.key_of_value(&row["declaration"]).unwrap()
                        && Some(premise.occurrence.origin().ordinal())
                            == row["occurrence"]["ordinal"].as_u64()
                }),
                "{name} missing from {rule_premises:?}"
            );
        }
        let invariant = |name: &str| {
            document["type_invariant_forms"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["clause"] == name)
                .unwrap()
        };
        assert!(
            rule_premises.iter().any(|premise| {
                premise.target == PremiseTarget::Receiver
                    && premise.occurrence.node()
                        == &graph
                            .key_of_value(&invariant("SpareWithinCapacity")["body"])
                            .unwrap()
            }),
            "receiver type invariant missing from {rule_premises:?}"
        );
        for operation in operations {
            assert!(
                rule_premises.iter().any(|premise| {
                    premise.target
                        == PremiseTarget::Argument {
                            anchor: operation.anchor.clone(),
                            position: 1,
                            members: vec!["inner".into()],
                        }
                        && premise.occurrence.node()
                            == &graph.key_of_value(&invariant("FlagHolds")["body"]).unwrap()
                }),
                "record member type invariant missing from {rule_premises:?}"
            );
        }
        let wire = |id: &Value| {
            let id = serde_json::from_value(id.clone()).unwrap();
            graph.wire_value(&graph.key(&id).unwrap()).unwrap()
        };
        let range = |operation: &str, upper| {
            let header = format!("::{operation}(n, details)");
            let start = PRESERVATION_SOURCE.find(&header).unwrap() + header.find('(').unwrap() + 1;
            let binder =
                document["source_map"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|row| {
                        row["role"] == "expression"
                            && row["node_id"]["path"].get(1) == Some(&json!("parameter"))
                            && row["regions"].as_array().unwrap().iter().any(|region| {
                                region["start"] == start && region["end"] == start + 1
                            })
                    })
                    .unwrap_or_else(|| panic!("no {operation} parameter declaration at {start}"));
            json!({"kind":"effective-range","locus":{"node":wire(&binder["node_id"]),
                "occurrence":{"role":"expression","ordinal":binder["ordinal"]}},
                "lower":"0","upper":upper})
        };
        let mut scope = vec![range("inc", "3"), range("set", "5")];
        assert_ne!(scope[0]["locus"], scope[1]["locus"]);
        if !self.omit_field {
            let owner = document["semantic_graph"]["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .find(|node| {
                    node["owner"]["identity"] == "test/counter"
                        && node["owner"]["node"] == "ix://test/counter/Counter"
                })
                .unwrap();
            assert_eq!(
                owner["occurrences"],
                json!([{"role":"generated","ordinal":0}])
            );
            let mut occurrence = owner["occurrences"][0].clone();
            if self.wrong_field_role {
                occurrence["role"] = json!("declaration");
            }
            scope.push(
                json!({"kind":"effective-range","locus":{"node":wire(&owner["node_id"]),
                "occurrence":occurrence, "members":["spare"]}, "lower":"0", "upper":"3"}),
            );
        }
        let sort =
            |entries: &mut [Value]| entries.sort_by_cached_key(|row| row["locus"].to_string());
        sort(&mut scope);
        let premise = |name| {
            let row = document["claim_names"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["name"] == name)
                .unwrap();
            json!({"kind":"authored-precondition","locus":{
                "node":wire(&row["declaration"]),"occurrence":row["occurrence"]}})
        };
        let mut premises = vec![premise("IncAllowed"), premise("SetAllowed")];
        sort(&mut premises);
        if self.omit_premise {
            premises.pop();
        }
        if self.extra_premise {
            premises.push(premise("Held"));
            sort(&mut premises);
        }
        scope.extend(premises);
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":[], "artifacts":[], "counterexamples":[],
            "results":[{"request_index":0,"backend":"kani","kind":"operation-contract",
                "result":"proved","basis":{"type":"bounded-proof","checks":3},
                "certification":"uncertified","scope":scope}],
            "accounting":[{"request_index":0,"settled_by":"result",
                "tool":{"name":"cargo-kani","version":"1"}}]
        }))
    }
}

#[test]
#[trace("FSpec-FR-331-AC-95", "FSpec-FR-196-AC-7", "FSpec-FR-485-AC-2")]
fn prove_linked_invariant_preservation_covers_every_bound_operation() {
    {
        let (case, _) = prepare_source_case();
        case.json("counter.json", &preservation_model());
        case.write("workflow.fsl", PRESERVATION_SOURCE.as_bytes());
        case.write(
            "proof-crate/Cargo.toml",
            b"[package]\nname=\"proof-crate\"\n",
        );
        case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
        case.write("bin/cargo-kani", b"tool\n");
        let compile = case.json("compile-preservation.json", &json!({
            "format":"native-compile/1","request":{
                "models":[model_selection()], "program":{"source":source_selection()},
                "output":{"package":"package.json"},"handoff":{"directory":"handoff",
                    "package_name":"linked-preservation", "native_join":{"work_units":1099511627776_u64,
                        "storage":16777216_u64}}
            }}));
        command::compile(&fsl_command::command::CompileRequest::new(&compile)).unwrap();
        let mut preservation_start = start();
        preservation_start["populations"][0]["objects"][0]["fields"] = json!({
            "value": {"boolean": false},
            "spare": {"integer": "0"}
        });
        case.json("start.json", &preservation_start);
        for (package, claim) in [
            (false, "Held"),
            (true, "Held"),
            (false, "HeldWithSpare"),
            (true, "HeldWithSpare"),
        ] {
            let mut request = prove_request(package);
            request["request"]["items"] = json!([{"claim":claim, "kind":"operation-contract",
                "backend":"kani", "options":{"crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani"}}]);
            let path = case.json("prove-preservation.json", &request);
            for (omit_premise, wrong_field_role, omit_field, extra_premise) in [
                (false, false, false, false),
                (true, false, false, false),
                (false, true, false, false),
                (false, false, true, false),
                (false, false, false, true),
            ] {
                let result = command::prove_with_providers_and_limits(
                    &path,
                    RunLimits::default(),
                    &CommandLimits::prove(),
                    &crate::negotiation::Fr290,
                    vec![linked_kani_backend_with(Box::new(PreservationStage {
                        omit_premise,
                        wrong_field_role,
                        omit_field,
                        extra_premise,
                    }))],
                    &ProviderOptions {
                        engine_set: fsl_analyze::provider::EngineSet::Empty,
                        ..ProviderOptions::default()
                    },
                    &Cancel::new(),
                )
                .unwrap();
                let item = &result.outcome.items()[0];
                if omit_premise || wrong_field_role || omit_field || extra_premise {
                    assert_eq!(item["result"], "failed", "package={package}: {item}");
                    let expected = if omit_premise {
                        "/scope/4/locus"
                    } else {
                        "/scope/"
                    };
                    assert!(
                        result.outcome.diagnostics().iter().any(|diagnostic| {
                            diagnostic["code"] == "invalid_result"
                                && diagnostic.to_string().contains(expected)
                        }),
                        "package={package}: {:?}",
                        result.outcome.diagnostics()
                    );
                } else {
                    assert_eq!(item["result"], "proved", "package={package}: {item}");
                    let scope = item["record"]["scope"].as_array().unwrap();
                    assert_eq!(scope.len(), 5, "{scope:?}");
                    assert!(scope[..3].iter().any(|range| range["locus"]["members"]
                        == json!(["spare"])
                        && range["locus"]["occurrence"]
                            == json!({"role":"generated","ordinal":0})
                        && range["lower"] == "0"
                        && range["upper"] == "3"));
                    assert_eq!(
                        scope[..3]
                            .iter()
                            .map(|range| range["upper"].as_str().unwrap())
                            .collect::<std::collections::BTreeSet<_>>(),
                        std::collections::BTreeSet::from(["3", "5"])
                    );
                    assert!(scope[3..]
                        .iter()
                        .all(|premise| premise["kind"] == "authored-precondition"));
                }
            }
        }
    }
}

fn linked_verus_backend(stage: FullVerusStage) -> fsl_analyze::analyze::Engine {
    use filament_checked::model::capability::Capability;
    use fsl_foundation::bound::DomainKind;
    use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, ProviderParty};
    let descriptor = BackendDescriptor::new(
        Candidate::new(fsl_foundation::BackendId::new("verus")),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [
            (Capability::OperationContract, Mode::Bounded),
            (Capability::OperationContract, Mode::Unbounded),
        ],
        Some(std::collections::BTreeSet::from([
            DomainKind::Population,
            DomainKind::Integer,
        ])),
        None,
    )
    .expect("the linked Verus descriptor is valid")
    .with_options(
        ["crate", "toolchain", "rlimit"]
            .into_iter()
            .map(|member| (member.to_owned(), String::new())),
    );
    fsl_analyze::analyze::Engine::linked_results(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("verus-driver", "test-build")
            .expect("the linked Verus tool identity is valid"),
        Box::new(stage),
    )
    .expect("a linked first-party Verus result route registers")
}

fn linked_kani_backend() -> fsl_analyze::analyze::Engine {
    linked_kani_backend_with(Box::new(FullKaniStage {
        range: KaniRange::Checked,
    }))
}

fn linked_kani_backend_with(
    provider: Box<dyn fsl_analyze::analyze::LinkedResultProvider>,
) -> fsl_analyze::analyze::Engine {
    use filament_checked::model::capability::Capability;
    use fsl_foundation::bound::DomainKind;
    use fsl_route::{BackendDescriptor, Candidate, Mode, ProviderOrigin, ProviderParty};
    use std::collections::BTreeSet;
    let descriptor = BackendDescriptor::new(
        Candidate::new(fsl_foundation::BackendId::new("kani")),
        ProviderOrigin::Linked,
        ProviderParty::FirstParty,
        [
            (Capability::ValueValidity, Mode::Bounded),
            (Capability::OperationContract, Mode::Bounded),
            (Capability::OperationContract, Mode::Unbounded),
        ],
        Some(BTreeSet::from([
            DomainKind::Integer,
            DomainKind::Population,
        ])),
        None,
    )
    .expect("bounded-only linked Kani descriptor registers")
    .with_options(
        [
            "crate",
            "toolchain",
            "unwind",
            "memory_bytes",
            "wall_clock_ms",
        ]
        .into_iter()
        .map(|member| (member.to_owned(), String::new())),
    );
    fsl_analyze::analyze::Engine::linked_results(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("kani-driver", "test-build")
            .expect("the driver tool identity is valid"),
        provider,
    )
    .expect("a linked first-party Kani result route registers")
}

#[derive(Debug)]
struct RefutedKaniStage {
    replay_mismatch: bool,
}

impl fsl_analyze::analyze::LinkedResultProvider for RefutedKaniStage {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &Cancel,
        _output: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<Value, fsl_replay::ToolFailure> {
        let results = request
            .items()
            .iter()
            .map(|item| {
                if self.replay_mismatch {
                    json!({"request_index":item.index().get(), "backend":"kani",
                        "kind":"value-validity", "result":"inconclusive",
                        "cause":{"type":"replay-parity"}})
                } else {
                    json!({"request_index":item.index().get(), "backend":"kani",
                        "kind":"value-validity", "result":"refuted",
                        "counterexample":item.index().get()})
                }
            })
            .collect::<Vec<_>>();
        let counterexamples = request
            .items()
            .iter()
            .filter(|_| !self.replay_mismatch)
            .map(|item| {
                json!({"request_index":item.index().get(), "backend":"kani",
                    "counterexample":{"type":"assignments","values":[]}})
            })
            .collect::<Vec<_>>();
        let accounting = request
            .items()
            .iter()
            .map(|item| {
                json!({"request_index":item.index().get(), "settled_by":"result",
                    "tool":{"name":"cargo-kani", "version":"0.67.0"}})
            })
            .collect::<Vec<_>>();
        Ok(json!({
            "contract_version":"filament.backend-provider/v1",
            "capability_vocabulary":"filament.capability-kind/v1",
            "dispositions":[], "artifacts":[], "results":results,
            "counterexamples":counterexamples, "accounting":accounting
        }))
    }
}

#[test]
#[trace("FSpec-FR-331-AC-95", "FSpec-FR-331-AC-99")]
fn prove_linked_kani_complete_entries_survive_source_and_package() {
    let (case, _) = prepare_source_case();
    let source = format!(
        "{}post AppendOne using values on Queue::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
         post AppendNonnegative using values on Queue::Counter::inc {{ self.value >= pre(self.value) }}\n",
        kani_scope_source()
    );
    case.write("workflow.fsl", source.as_bytes());
    let compile = json!({"format":"native-compile/1","request":{
        "models":[model_selection()], "program":{"source":source_selection()},
        "output":{"package":"package.json"},
        "handoff":{"directory":"handoff", "package_name":"linked-kani-result",
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
    }});
    let compile_path = case.json("compile-linked-kani.json", &compile);
    command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .expect("source emits the package consumed by the package route");
    case.write("proof-crate/Cargo.toml", b"[package]\nname=\"proof-crate\"\nversion=\"0.1.0\"\nedition=\"2024\"\n[lib]\npath=\"src/lib.rs\"\n");
    case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
    case.write("bin/cargo-kani", b"tool\n");
    for route in ["source", "package"] {
        let mut request = prove_request(route == "package");
        request["request"]["items"][0] = json!({
            "claim":"Positive", "kind":"value-validity", "backend":"kani",
            "options":{"crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani", "unwind":"16"}
        });
        let path = case.json(&format!("linked-kani-{route}.json"), &request);
        let result = command::prove_with_providers_and_limits(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &crate::negotiation::Fr290,
            vec![linked_kani_backend()],
            &ProviderOptions {
                engine_set: fsl_analyze::provider::EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &Cancel::new(),
        )
        .unwrap_or_else(|error| panic!("{route} complete Kani result: {error:?}"));
        let item = &result.outcome.as_json()["items"][0];
        assert_eq!(item["result"], "proved", "{route}: {item}");
        assert_eq!(
            item["record"]["basis"],
            json!({"type":"bounded-proof", "checks":17})
        );
        assert_eq!(item["record"]["certification"], "uncertified");
        assert_eq!(item["record"]["scope"][0]["lower"], "0");
        assert_eq!(item["record"]["scope"][0]["upper"], "3");
        assert_eq!(item["record"]["scope"].as_array().unwrap().len(), 1);
        assert_eq!(item["accounting"]["tool"]["version"], "0.67.0");

        let vectors: Value = serde_json::from_slice(
            filament_specification::published_file("proposals/backend-provider-v1/vectors.json")
                .expect("the pinned FSpec publishes BP-98 vectors"),
        )
        .expect("provider vectors are JSON");
        let bp98 = vectors["kani_member_settlement"]
            .as_array()
            .unwrap()
            .iter()
            .find(|vector| vector["id"] == "vacuous-first-later-evaluation-stop")
            .expect("BP-98 sequence vector");
        assert_eq!(bp98["members"][0]["outcome"], "vacuous");
        assert_eq!(bp98["members"][1]["outcome"], "evaluation-stopped");
        let positive = |name: &str| {
            vectors["positive"]
                .as_array()
                .unwrap()
                .iter()
                .find(|vector| vector["name"] == name)
                .unwrap_or_else(|| panic!("missing linked vector {name}"))["document"]
                .clone()
        };
        let vacuous = positive("linked-kani-vacuous-member");
        let stopped = positive("linked-kani-evaluation-accounting-stop");
        let mut sequence_request = request.clone();
        let operation = |claim: &str| {
            json!({
                "claim":claim, "kind":"operation-contract", "backend":"kani",
                "options":{"crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani", "unwind":"16"}
            })
        };
        sequence_request["request"]["items"] =
            json!([operation("AppendOne"), operation("AppendNonnegative")]);
        let sequence_path = case.json(&format!("linked-kani-{route}-bp98.json"), &sequence_request);
        let mut vacuous_accounting = vacuous["accounting"][0].clone();
        vacuous_accounting
            .as_object_mut()
            .unwrap()
            .remove("failure_detail");
        let stage = LinkedResultSequenceStage {
            results: vec![vacuous["results"][0].clone(), stopped["results"][0].clone()],
            accounting: vec![vacuous_accounting, stopped["accounting"][0].clone()],
        };
        let sequence = command::prove_with_providers_and_limits(
            &sequence_path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &crate::negotiation::Fr290,
            vec![linked_kani_backend_with(Box::new(stage))],
            &ProviderOptions {
                engine_set: fsl_analyze::provider::EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &Cancel::new(),
        )
        .unwrap_or_else(|error| panic!("{route} BP-98 linked settlement: {error:?}"));
        let [first, second] = sequence.outcome.items() else {
            panic!("BP-98 settles both operation-contract members in request order");
        };
        assert_eq!(
            first["record"]["cause"]["kind"], "kani-vacuous-proof",
            "BP-98 first item: {first}"
        );
        assert_eq!(second["record"]["cause"]["kind"], "evaluation-stopped");
        assert_eq!(
            second["record"]["cause"]["stop"],
            stopped["results"][0]["cause"]["stop"]
        );

        for range in [
            KaniRange::WrongLocus,
            KaniRange::WrongOccurrence,
            KaniRange::WrongBound,
            KaniRange::Extra,
            KaniRange::UnreadParameter,
            KaniRange::GenericBasis,
        ] {
            let wrong = command::prove_with_providers_and_limits(
                &path,
                RunLimits::default(),
                &CommandLimits::prove(),
                &crate::negotiation::Fr290,
                vec![linked_kani_backend_with(Box::new(FullKaniStage { range }))],
                &ProviderOptions {
                    engine_set: fsl_analyze::provider::EngineSet::Empty,
                    ..ProviderOptions::default()
                },
                &Cancel::new(),
            )
            .unwrap();
            let wrong_item = &wrong.outcome.items()[0];
            assert_eq!(
                wrong_item["result"], "failed",
                "{route} {range:?}: {wrong_item}"
            );
            assert!(
                wrong.outcome.diagnostics().iter().any(|diagnostic| {
                    diagnostic["code"] == "invalid_result"
                        && diagnostic["cause"] == "invalid-value"
                        && diagnostic.to_string().contains(match range {
                            KaniRange::Extra | KaniRange::UnreadParameter => "/scope/",
                            KaniRange::GenericBasis => "/basis/type",
                            _ => "/scope/0",
                        })
                }),
                "{route} {range:?}: {:?}",
                wrong.outcome.diagnostics()
            );
        }

        request["request"]["require_certified"] = json!(true);
        let guarded_path = case.json(&format!("linked-kani-{route}-guarded.json"), &request);
        let guarded = command::prove_with_providers_and_limits(
            &guarded_path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &crate::negotiation::Fr290,
            vec![linked_kani_backend()],
            &ProviderOptions {
                engine_set: fsl_analyze::provider::EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &Cancel::new(),
        )
        .unwrap_or_else(|error| panic!("{route} guarded Kani result: {error:?}"));
        let guarded_item = &guarded.outcome.as_json()["items"][0];
        assert_eq!(
            guarded_item["result"], "inconclusive",
            "{route}: {guarded_item}"
        );
        assert_eq!(
            guarded_item["record"]["cause"]["kind"],
            "proof-not-certified"
        );
        assert_eq!(
            guarded_item["record"]["cause"]["basis"],
            json!({"type":"bounded-proof", "checks":17})
        );
        assert_eq!(
            guarded_item["record"]["cause"]["certification"],
            "uncertified"
        );
        assert_eq!(guarded_item["record"]["scope"], item["record"]["scope"]);
        assert_eq!(guarded_item["accounting"]["tool"]["version"], "0.67.0");

        request["request"]["require_certified"] = json!(false);
        request["request"]["items"][0]["claim"] = json!("Nested");
        let nested_path = case.json(&format!("linked-kani-{route}-nested.json"), &request);
        for include_unread in [false, true] {
            let result = command::prove_with_providers_and_limits(
                &nested_path,
                RunLimits::default(),
                &CommandLimits::prove(),
                &crate::negotiation::Fr290,
                vec![linked_kani_backend_with(Box::new(FullKaniStage {
                    range: KaniRange::Nested { include_unread },
                }))],
                &ProviderOptions {
                    engine_set: fsl_analyze::provider::EngineSet::Empty,
                    ..ProviderOptions::default()
                },
                &Cancel::new(),
            )
            .unwrap();
            let nested = &result.outcome.items()[0];
            if include_unread {
                assert_eq!(nested["result"], "failed", "{route}: {nested}");
                assert!(
                    result.outcome.diagnostics().iter().any(|diagnostic| {
                        diagnostic["code"] == "invalid_result"
                            && diagnostic.to_string().contains("/scope/1/locus")
                    }),
                    "{route}: {:?}",
                    result.outcome.diagnostics()
                );
            } else {
                assert_eq!(nested["result"], "proved", "{route}: {nested}");
                assert_eq!(
                    nested["record"]["scope"][0]["locus"]["members"],
                    json!(["inner", "level"])
                );
            }
        }
    }
}

#[test]
#[trace("FSpec-FR-331-AC-99", "FSpec-FR-485-AC-13")]
fn linked_unbound_precondition_checks_without_a_provider_result() {
    let (case, _) = prepare_source_case();
    case.write(
        "workflow.fsl",
        format!(
            "{SOURCE}pre EntrySafe using values on Queue::Counter::inc {{ self.value >= 0 }}\n"
        )
        .as_bytes(),
    );
    let mut request = prove_request(false);
    request["request"]["items"] = json!([{
        "claim":"EntrySafe", "kind":"operation-contract", "backend":"kani",
        "options":{"crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani", "unwind":"16"}
    }]);
    case.write(
        "proof-crate/Cargo.toml",
        b"[package]\nname=\"proof-crate\"\n",
    );
    case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
    case.write("bin/cargo-kani", b"tool\n");
    let path = case.json("prove-no-result-precondition.json", &request);
    let result = command::prove_with_providers_and_limits(
        &path,
        RunLimits::default(),
        &CommandLimits::prove(),
        &crate::negotiation::Fr290,
        vec![linked_kani_backend_with(Box::new(
            SupportedWithoutResultStage,
        ))],
        &ProviderOptions {
            engine_set: fsl_analyze::provider::EngineSet::Empty,
            ..ProviderOptions::default()
        },
        &Cancel::new(),
    )
    .expect("FSL checks an unbound precondition without a provider result row");
    let item = &result.outcome.items()[0];
    assert_eq!(item["result"], "proved", "{item}");
    assert_eq!(item["accounting"]["settled_by"], "result");
    assert!(item["accounting"].get("tool").is_none(), "{item}");
}

#[test]
#[trace("FSpec-FR-331-AC-99")]
fn linked_replay_accounting_vectors_retain_attempt_and_trust_rules() {
    let vectors: Value = serde_json::from_slice(
        filament_specification::published_file("proposals/backend-provider-v1/vectors.json")
            .expect("the pinned FSpec publishes linked accounting vectors"),
    )
    .expect("provider vectors are JSON");
    let positive = |name: &str| {
        vectors["positive"]
            .as_array()
            .unwrap()
            .iter()
            .find(|vector| vector["name"] == name)
            .unwrap_or_else(|| panic!("missing linked accounting vector {name}"))["document"]
            .clone()
    };
    let refusal_vector = |id: &str| {
        let refusal = vectors["reader_refusals"]
            .as_array()
            .unwrap()
            .iter()
            .find(|vector| vector["id"] == id)
            .unwrap_or_else(|| panic!("missing linked accounting refusal {id}"));
        let mut document = positive(refusal["base"].as_str().unwrap());
        for mutation in refusal["mutation"].as_array().unwrap() {
            match mutation["op"].as_str().unwrap() {
                "remove" => {
                    let path = mutation["path"].as_str().unwrap();
                    let parts = path.trim_start_matches('/').split('/').collect::<Vec<_>>();
                    let mut cursor = &mut document;
                    for part in &parts[..parts.len() - 1] {
                        cursor = if let Ok(index) = part.parse::<usize>() {
                            &mut cursor[index]
                        } else {
                            &mut cursor[*part]
                        };
                    }
                    let part = parts.last().unwrap();
                    if let Ok(index) = part.parse::<usize>() {
                        cursor.as_array_mut().unwrap().remove(index);
                    } else {
                        cursor.as_object_mut().unwrap().remove(*part);
                    }
                }
                "add" => {
                    let path = mutation["path"].as_str().unwrap();
                    let (parent_path, member) = path.rsplit_once('/').unwrap();
                    let mut parent_value = &mut document;
                    for part in parent_path.trim_start_matches('/').split('/') {
                        parent_value = if let Ok(index) = part.parse::<usize>() {
                            &mut parent_value[index]
                        } else {
                            &mut parent_value[part]
                        };
                    }
                    if let Ok(index) = member.parse::<usize>() {
                        parent_value
                            .as_array_mut()
                            .unwrap()
                            .insert(index, mutation["value"].clone());
                    } else {
                        parent_value[member] = mutation["value"].clone();
                    }
                }
                operation => panic!("unsupported authored mutation {operation}"),
            }
        }
        (document, refusal["expected"].clone())
    };
    let run = |claim: &str, source: &str, document: Value| {
        let (case, _) = prepare_source_case();
        case.write("workflow.fsl", format!("{SOURCE}{source}\n").as_bytes());
        case.write(
            "proof-crate/Cargo.toml",
            b"[package]\nname=\"proof-crate\"\n",
        );
        case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
        case.write("bin/cargo-kani", b"tool\n");
        let mut request = prove_request(false);
        request["request"]["items"] = json!([{
            "claim":claim, "kind":"operation-contract", "backend":"kani",
            "options":{"crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani", "unwind":"16"}
        }]);
        let path = case.json("linked-accounting-vector.json", &request);
        command::prove_with_providers_and_limits(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &crate::negotiation::Fr290,
            vec![linked_kani_backend_with(Box::new(
                LinkedResultDocumentStage(document),
            ))],
            &ProviderOptions {
                engine_set: fsl_analyze::provider::EngineSet::Empty,
                ..ProviderOptions::default()
            },
            &Cancel::new(),
        )
        .expect("the FSL linked-result reader settles the vector")
    };
    let post =
        "post AppendOne using values on Queue::Counter::inc { self.value - pre(self.value) = 1 }";
    let pre = "pre EntrySafe using values on Queue::Counter::inc { self.value >= 0 }";

    for name in [
        "linked-kani-replay-source-capture-refused",
        "linked-kani-replay-exited-without-record",
    ] {
        let document = positive(name);
        let result = run("AppendOne", post, document.clone());
        let item = &result.outcome.items()[0];
        assert_eq!(item["result"], "inconclusive", "{name}: {item}");
        assert_eq!(
            item["accounting"]["failure_detail"], document["accounting"][0]["failure_detail"],
            "{name}: {item}"
        );
        assert_eq!(
            item["accounting"].get("trust_assumption"),
            document["accounting"][0].get("trust_assumption"),
            "{name}: {item}"
        );
    }

    for (id, claim, source) in [
        (
            "FR331-R24-refutation-without-attempted-call-trust",
            "AppendOne",
            post,
        ),
        ("FR331-R25-trust-on-proof", "EntrySafe", pre),
        ("FR331-R26-trust-on-no-call-witness", "EntrySafe", pre),
    ] {
        let (document, expected) = refusal_vector(id);
        let result = run(claim, source, document);
        let pointer = expected["pointer"].as_str().unwrap();
        let code = expected["code"].as_str().unwrap();
        let cause = expected["cause"].as_str().unwrap();
        assert!(
            result.outcome.diagnostics().iter().any(|diagnostic| {
                diagnostic["code"] == code
                    && diagnostic["cause"] == cause
                    && diagnostic.to_string().contains(pointer)
            }),
            "{id}: {:?}",
            result.outcome.diagnostics()
        );
    }

    let mut malformed_occurrence = positive("linked-kani-observed-replay-parity");
    malformed_occurrence["accounting"][0]["failure_detail"]["where"]["locus"]["occurrence"]
        ["role"] = json!("not-a-checked-occurrence-role");
    let result = run("AppendOne", post, malformed_occurrence);
    assert!(
        result.outcome.diagnostics().iter().any(|diagnostic| {
            diagnostic["code"] == "invalid_result"
                && diagnostic["cause"] == "invalid-value"
                && diagnostic.to_string().contains("/accounting/0")
        }),
        "malformed occurrence role: {:?}",
        result.outcome.diagnostics()
    );

    let mut malformed = positive("linked-kani-replay-exited-without-record");
    malformed["accounting"][0]["trust_assumption"] = json!("unrecognized-runner-trust");
    let result = run("AppendOne", post, malformed);
    assert!(
        result.outcome.diagnostics().iter().any(|diagnostic| {
            diagnostic["code"] == "invalid_result"
                && diagnostic["cause"] == "invalid-value"
                && diagnostic
                    .to_string()
                    .contains("/accounting/0/trust_assumption")
        }),
        "malformed trust: {:?}",
        result.outcome.diagnostics()
    );
}

#[test]
#[trace(
    "FSpec-FR-331-AC-2",
    "FSpec-FR-331-AC-91",
    "FSpec-FR-331-AC-92",
    "FSpec-FR-331-AC-99",
    "FR-621-AC-37"
)]
fn prove_linked_verus_complete_entries_survive_source_and_package() {
    let (case, _) = prepare_source_case();
    let unbounded_model = std::str::from_utf8(MODEL).unwrap().replace(
        "\"typeRef\": \"ix://test/counter/Level\"",
        "\"typeRef\": \"ix://filament/native/Integer\"",
    );
    case.write("counter.json", unbounded_model.as_bytes());
    let source = format!(
        "{SOURCE}post AppendOne using values on Queue::Counter::inc {{ self.value - pre(self.value) = 1 }}\n\
         post AppendNonnegative using values on Queue::Counter::inc {{ self.value >= pre(self.value) }}\n\
         object Gauge {{ reading: Integer; backup: Integer; population gauges; operation tune() modifies self.reading; }}\n\
         post Tuned using values on Gauge::tune {{ self.reading >= pre(self.reading) }}\n"
    );
    case.write("workflow.fsl", source.as_bytes());
    case.write(
        "proof-crate/Cargo.toml",
        b"[package]\nname=\"proof-crate\"\n",
    );
    case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
    case.write("bin/verus", b"tool\n");
    let compile = json!({"format":"native-compile/1","request":{
        "models":[model_selection()], "program":{"source":source_selection()},
        "output":{"package":"package.json"},
        "handoff":{"directory":"handoff", "package_name":"linked-verus-result",
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
    }});
    let compile_path = case.json("compile-linked-verus.json", &compile);
    command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .expect("source emits the package consumed by the package route");

    for route in ["source", "package"] {
        let mut request = prove_request(route == "package");
        request["request"]["items"][0] = json!({
            "claim":"AppendOne", "kind":"operation-contract", "backend":"verus",
            "options":{"crate":"proof-crate/Cargo.toml", "toolchain":"bin/verus", "rlimit":"400"}
        });
        request["request"]["subject"] = json!({
            "initial_states":[{"authority":"contracts","identity":"queue-start"}],
            "universes":[{"authority":"contracts","identity":"queue-start"}]
        });
        let path = case.json(&format!("linked-verus-{route}.json"), &request);
        let prove = |path: &std::path::Path, stage| {
            command::prove_with_providers_and_limits(
                path,
                RunLimits::default(),
                &CommandLimits::prove(),
                &crate::negotiation::Fr290,
                vec![linked_verus_backend(stage)],
                &ProviderOptions {
                    engine_set: fsl_analyze::provider::EngineSet::Empty,
                    ..ProviderOptions::default()
                },
                &Cancel::new(),
            )
        };
        let result = prove(&path, FullVerusStage::Proved)
            .unwrap_or_else(|error| panic!("{route} complete Verus result: {error:?}"));
        let item = &result.outcome.as_json()["items"][0];
        assert_eq!(item["result"], "proved", "{route}: {item}");
        assert_eq!(
            item["record"]["basis"],
            json!({"type":"verus", "function":["Queue", "Counter", "inc"],
                "tool":{"name":"verus", "version":"0.2026.12.17",
                        "options":["--rlimit", "400", "--rlimit", "400"]}})
        );
        assert_eq!(item["record"]["certification"], "uncertified");
        assert_eq!(item["record"]["scope"], json!([]));
        assert_eq!(item["accounting"]["tool"]["version"], "0.2026.12.17");
        for stage in [
            FullVerusStage::ProvedSelectionProbeStopped,
            FullVerusStage::ProvedSelectionProbeUnavailable,
        ] {
            let selection_probe = prove(&path, stage)
                .unwrap_or_else(|error| panic!("{route} selection-probe result: {error:?}"));
            assert_eq!(
                selection_probe.outcome.items()[0]["result"],
                "proved",
                "{route}: {:?}",
                selection_probe.outcome.items()[0]
            );
        }
        for (stage, kind) in [
            (FullVerusStage::ProvedFinalProbeStopped, "stopped"),
            (FullVerusStage::ProvedFinalProbeUnavailable, "unavailable"),
        ] {
            let invalid = prove(&path, stage)
                .unwrap_or_else(|error| panic!("{route} final-probe {kind}: {error:?}"));
            assert_eq!(
                invalid.outcome.items()[0]["result"],
                "failed",
                "{route} final-probe {kind}: {:?}",
                invalid.outcome.items()[0]
            );
            assert!(
                invalid.outcome.diagnostics().iter().any(|diagnostic| {
                    diagnostic["code"] == "invalid_result"
                        && diagnostic
                            .to_string()
                            .contains("/accounting/0/failure_detail")
                }),
                "{route} final-probe {kind}: {:?}",
                invalid.outcome.diagnostics()
            );
        }
        let vectors: Value = serde_json::from_slice(
            filament_specification::published_file("proposals/backend-provider-v1/vectors.json")
                .expect("the pinned FSpec publishes the linked evaluation-stop vectors"),
        )
        .expect("provider vectors are JSON");
        let stop_vector = vectors["positive"]
            .as_array()
            .unwrap()
            .iter()
            .find(|vector| vector["name"] == "linked-kani-evaluation-accounting-stop")
            .expect("linked operation-contract evaluation-stop vector");
        let supplied_cause = stop_vector["document"]["results"][0]["cause"].clone();
        let stopped = prove(
            &path,
            FullVerusStage::EvaluationStopped(supplied_cause.clone()),
        )
        .unwrap_or_else(|error| panic!("{route} evaluation-stopped Verus result: {error:?}"));
        let stopped_item = &stopped.outcome.as_json()["items"][0];
        assert_eq!(
            stopped_item["result"], "inconclusive",
            "{route}: {stopped_item}"
        );
        assert_eq!(
            stopped_item["record"]["cause"]["kind"],
            "evaluation-stopped"
        );
        assert_eq!(
            stopped_item["record"]["cause"]["where"],
            supplied_cause["where"]
        );
        assert_eq!(
            stopped_item["record"]["cause"]["stop"],
            supplied_cause["stop"]
        );
        request["request"]["require_certified"] = json!(true);
        let guarded_path = case.json(&format!("linked-verus-{route}-guarded.json"), &request);
        let guarded = prove(&guarded_path, FullVerusStage::Proved).unwrap();
        let guarded_item = &guarded.outcome.items()[0];
        assert_eq!(
            guarded_item["record"]["cause"]["kind"],
            "proof-not-certified"
        );
        assert_eq!(
            guarded_item["record"]["cause"]["basis"],
            item["record"]["basis"]
        );
        assert_eq!(
            guarded_item["record"]["cause"]["certification"],
            "uncertified"
        );
        assert_eq!(guarded_item["record"]["scope"], item["record"]["scope"]);
        assert_eq!(
            guarded_item["accounting"]["tool"]["version"],
            "0.2026.12.17"
        );
        let result = prove(&path, FullVerusStage::Unproved)
            .unwrap_or_else(|error| panic!("{route} unproved Verus result: {error:?}"));
        let item = &result.outcome.items()[0];
        assert_eq!(item["result"], "inconclusive", "{route}: {item}");
        assert_eq!(
            item["record"]["cause"],
            json!({"kind":"verus-obligation-unproved"})
        );
        assert!(item["record"].get("basis").is_none() && item.get("counterexample").is_none());
        let tool_absent = prove(&path, FullVerusStage::ToolUnavailable).unwrap();
        let item = &tool_absent.outcome.items()[0];
        assert_eq!(item["result"], "unsupported", "{item}");
        assert!(item["record"].get("cause").is_none(), "{item}");
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "tool-unavailable",
            "{item}"
        );
        assert_eq!(
            item["accounting"],
            json!({"request_index":0,"settled_by":"result"}),
            "{item}"
        );
        for (stage, pointer) in [
            (FullVerusStage::GenericBasis, "/basis/type"),
            (FullVerusStage::Both, "/dispositions/0/disposition"),
            (FullVerusStage::Neither, "/results"),
        ] {
            let result = prove(&path, stage).unwrap();
            assert_eq!(result.outcome.items()[0]["result"], "failed");
            assert!(
                result.outcome.diagnostics().iter().any(|diagnostic| {
                    diagnostic["code"] == "invalid_result"
                        && diagnostic.to_string().contains(pointer)
                }),
                "{route}: {:?}",
                result.outcome.diagnostics()
            );
        }
        for (stage, code, cause, field, value) in [
            (
                FullVerusStage::RequiresBound,
                "requires_bound",
                "requires-bound",
                "name",
                "value",
            ),
            (
                FullVerusStage::InvalidRequest,
                "invalid_capability",
                "missing-link",
                "link",
                "Queue::Counter::inc",
            ),
            (
                FullVerusStage::Unsupported,
                "unsupported_projection",
                "unsupported-construct",
                "construct",
                "opaque-operation",
            ),
        ] {
            let result = prove(&path, stage).unwrap();
            let item = &result.outcome.items()[0];
            assert_eq!(
                item["record"]["settled_by"], "disposition",
                "{route}: {item}"
            );
            assert_eq!(
                item["accounting"],
                json!({"request_index":0,"settled_by":"disposition"}),
                "{route}: {item}"
            );
            let diagnostic = item
                .get("diagnostic")
                .unwrap_or(&item["record"]["diagnostic"]);
            assert_eq!(diagnostic["code"], code, "{route}: {item}");
            assert_eq!(diagnostic["cause"], cause, "{route}: {item}");
            assert_eq!(diagnostic["detail"][field], value, "{route}: {item}");
            if cause == "missing-link" {
                assert!(item.get("result").is_none(), "{route}: {item}");
            }
        }
        request["request"]
            .as_object_mut()
            .unwrap()
            .remove("require_certified");
        let mut ambiguous_request = request.clone();
        ambiguous_request["request"]["items"][0]["claim"] = json!("Tuned");
        let ambiguous_path = case.json("linked-verus-two-unbounded.json", &ambiguous_request);
        let result = prove(&ambiguous_path, FullVerusStage::RequiresBound).unwrap();
        let item = &result.outcome.items()[0];
        assert_eq!(
            item["accounting"],
            json!({"request_index":0,"settled_by":"disposition"}),
            "{route}: {item}"
        );
        let diagnostic = &item["record"]["diagnostic"];
        assert_eq!(diagnostic["code"], "requires_bound", "{route}: {item}");
        assert_eq!(diagnostic["cause"], "requires-bound", "{route}: {item}");
        assert!(
            diagnostic["detail"].get("name").is_none(),
            "{route}: {item}"
        );
        let mut other = request["request"]["items"][0].clone();
        other["claim"] = json!("AppendNonnegative");
        request["request"]["items"]
            .as_array_mut()
            .unwrap()
            .push(other);
        let path = case.json(&format!("linked-verus-{route}-mixed.json"), &request);
        let mixed = prove(&path, FullVerusStage::Mixed).unwrap();
        let [invalid, proved] = mixed.outcome.items() else {
            panic!("two independently accounted items");
        };
        assert_eq!(
            invalid["accounting"],
            json!({"request_index":0,"settled_by":"disposition"}),
            "{invalid}"
        );
        assert_eq!(
            invalid["record"]["diagnostic"]["cause"], "missing-link",
            "{invalid}"
        );
        assert_eq!(proved["accounting"]["request_index"], 1, "{proved}");
        assert_eq!(proved["accounting"]["settled_by"], "result", "{proved}");
        assert_eq!(proved["result"], "proved", "{proved}");
    }
}

#[test]
#[trace("FR-289-AC-3")]
fn prove_linked_refutation_is_admitted_without_a_second_replay() {
    let (case, _) = prepare_source_case();
    let mut request = prove_request(false);
    request["request"]["items"] = json!([
        {"claim":"Positive", "kind":"value-validity", "backend":"value-checker"},
        {"claim":"Positive", "kind":"value-validity", "backend":"kani",
            "options":{"crate":"proof-crate/Cargo.toml", "toolchain":"bin/cargo-kani", "unwind":"16"}}
    ]);
    case.write("proof-crate/Cargo.toml", b"[package]\nname=\"proof-crate\"\nversion=\"0.1.0\"\nedition=\"2024\"\n[lib]\npath=\"src/lib.rs\"\n");
    case.write("proof-crate/src/lib.rs", b"pub fn proof_target() {}\n");
    case.write("bin/cargo-kani", b"tool\n");
    let path = case.json("linked-kani-refuted.json", &request);
    let prove = |replay_mismatch| {
        command::prove_with_providers_and_limits(
            &path,
            RunLimits::default(),
            &CommandLimits::prove(),
            &crate::negotiation::Fr290,
            vec![linked_kani_backend_with(Box::new(RefutedKaniStage {
                replay_mismatch,
            }))],
            &ProviderOptions::default(),
            &Cancel::new(),
        )
    };
    let result = prove(false).expect("the full linked refutation is read and settled directly");
    assert_eq!(result.outcome.items()[0]["result"], "proved");
    let linked = &result.outcome.items()[1];
    assert_eq!(linked["request_index"], 1);
    assert_eq!(linked["accounting"]["request_index"], 1);
    assert_eq!(linked["result"], "refuted");
    assert_eq!(
        linked["counterexample"],
        json!({"type":"assignments","values":[]})
    );
    assert!(linked.get("replay").is_none());
    assert_eq!(result.exit_code, 10);
    assert_eq!(result.outcome.category(), "violation");
    assert_eq!(linked["accounting"]["tool"]["version"], "0.67.0");

    let result = prove(true).expect("the replay mismatch is retained as a typed cause");
    let linked = &result.outcome.items()[1];
    assert_eq!(linked["result"], "inconclusive");
    assert_eq!(linked["record"]["cause"], json!({"kind":"replay-parity"}));
    assert!(linked.get("counterexample").is_none());
    assert_eq!(result.exit_code, 22);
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
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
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
                &crate::negotiation::Fr290,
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
            &crate::negotiation::Fr290,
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
        &crate::negotiation::Fr290,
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
            &crate::negotiation::Fr290,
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
        &crate::negotiation::Fr290,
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
                &crate::negotiation::Fr290,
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
            &crate::negotiation::Fr290,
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
            &crate::negotiation::Fr290,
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
            &crate::negotiation::Fr290,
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
            &crate::negotiation::Fr290,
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
        &crate::negotiation::Fr290,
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
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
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
        &crate::negotiation::Fr290,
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
        &crate::negotiation::Fr290,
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
    let explicit = command::prove(&explicit_path, &crate::negotiation::Fr290, &Cancel::new())
        .expect("the explicit certification request is admitted");
    assert_eq!(result.exit_code, explicit.exit_code);
    assert_eq!(
        result.outcome.to_bytes().unwrap(),
        explicit.outcome.to_bytes().unwrap()
    );
}

#[test]
#[trace("FSpec-FR-833-AC-20")]
fn prove_outcome_reread_uses_the_caller_replay_input_bound() {
    let (_case, path) = prepare_source_case();
    let negotiate = &crate::negotiation::Fr290;
    let baseline = command::prove(&path, negotiate, &Cancel::new())
        .expect("the fixture settles without counterexample replay");
    let bytes = baseline.outcome.to_bytes().expect("the outcome writes");
    let exact = u64::try_from(bytes.len()).expect("the fixture length fits");
    let run_at = |bound| {
        let mut limits = CommandLimits::prove();
        limits
            .set(
                fsl_foundation::SettingName::Stage(fsl_foundation::Setting::ReplayInputBytes),
                bound,
            )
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
        &crate::negotiation::Fr290,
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
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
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
        &crate::negotiation::Fr290,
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
        &crate::negotiation::Fr290,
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
            "native_join":{"work_units":1099511627776_u64,"storage":16777216_u64}}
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

    let unbound = command::prove(&source_path, &crate::negotiation::Fr290, &Cancel::new())
        .expect("source route produces the protocol counterexample");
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
        &crate::negotiation::Fr290,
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
            .set(
                fsl_foundation::SettingName::Stage(fsl_foundation::Setting::ReplayInputBytes),
                replay_bound,
            )
            .expect("prove accepts replay.input_bytes");
        command::prove_with_limits(
            path,
            RunLimits::default(),
            &limits,
            &crate::negotiation::Fr290,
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
            "analyze outcome could not be read: invalid outcome JSON: input bytes limit exceeded: \
             required {offered}, bound {replay_bound}"
        );
        assert_eq!(diagnostic["message"], message, "{route}");
        diagnostic["details"]["actual"] = Value::Null;
        diagnostic["message"] =
            json!(message.replace(&format!("required {offered},"), "required <offered>,"));
        document
    });
    assert_eq!(package_document, source_document);
}

#[test]
#[trace("FSpec-FR-833-AC-6", "FSpec-FR-833-AC-20", "FSpec-FR-290-AC-1")]
fn prove_unknown_backend_is_invalid_capability_without_a_result_entry() {
    let (_case, path) = prove_request_for_backend("missing-backend");
    let result = command::prove(&path, &crate::negotiation::Fr290, &Cancel::new())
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
#[trace("FSpec-FR-833-AC-7", "FSpec-FR-833-AC-20", "FSpec-FR-290-AC-1")]
fn prove_known_backend_without_a_candidate_is_unsupported() {
    let (_case, path) = prove_request_for_backend("contract-checker");
    let result = command::prove(&path, &crate::negotiation::Fr290, &Cancel::new())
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
