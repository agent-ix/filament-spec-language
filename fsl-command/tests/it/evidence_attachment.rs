// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public attachment API through genuine native recording outcomes.

use std::fs;
use std::sync::{Arc, Mutex};

use filament_contract_model::NativeJoinBudget;
use filament_exact::{Cancel, CancelCause};
use fsl_analyze::analyze::{document::Negotiate, ClaimItem, DispositionDiagnostic};
use fsl_command::{
    command::{
        with_analyze_execution, AnalyzeReadContext, AnalyzeReadError, CommandLimits, RunLimits,
        RunResult,
    },
    evidence_attachment::{
        attach_evidence, AttachmentBindingCause, AttachmentBudget, AttachmentShapeCause,
        ClaimAttachment, EvidenceAttachmentCause, EvidenceAttachmentError,
        EvidenceAttachmentResult, RecordingAttachment, RecordingAttachmentError, UnresolvedReason,
    },
};
use fsl_foundation::{
    budget::{OutputAdmission, OutputAdmissionLimits},
    canonical_json::encode,
    diagnostic::Locus,
    source::provenance::RawSourceRef,
    RequestIndex, Setting, SettingLimits,
};
use fsl_route::{routing::RouteDisposition, CandidateOutcome};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

const ITEM: usize = 0;
const NATIVE_BOUND: u64 = 1_000_000_000;

struct NativeOnly;

impl Negotiate for NativeOnly {
    fn negotiate(
        &self,
        _: &ClaimItem,
        candidates: &CandidateOutcome,
    ) -> (RouteDisposition, Option<DispositionDiagnostic>) {
        let CandidateOutcome::Candidates(set) = candidates else {
            panic!("original recording must have a candidate");
        };
        let [candidate] = set.candidates() else {
            panic!("one native recording candidate");
        };
        (RouteDisposition::Supported(candidate.clone()), None)
    }
}

fn recording<R>(
    alternate: bool,
    invocation: Option<&str>,
    cancel: &Cancel,
    visit: impl FnOnce(&AnalyzeReadContext<'_>, &RunResult) -> R,
) -> R {
    let directory = tempfile::tempdir().unwrap();
    macro_rules! fixture {
        ($file:literal) => {
            (
                $file,
                include_bytes!(concat!(
                    "../../src/command/analyze/persisted/fixtures/source/",
                    $file
                ))
                .as_slice(),
            )
        };
    }
    for (file, bytes) in [
        fixture!("analyze.json"),
        fixture!("model.json"),
        fixture!("program.fsl"),
        fixture!("recording.json"),
        fixture!("snapshot-0.json"),
    ] {
        let output = directory.path().join(file);
        if file == "analyze.json" {
            let mut request: Value = serde_json::from_slice(bytes).unwrap();
            if let Some(invocation) = invocation {
                request["request"]["invocation"]["identity"] = json!(invocation);
            }
            if alternate {
                request["request"]["documents"][1]["identity"]["identity"] =
                    json!("recording-other");
                request["request"]["items"][0]["recording"]["identity"] = json!("recording-other");
            }
            fs::write(output, encode(&request).unwrap()).unwrap();
        } else if file == "recording.json" && alternate {
            let mut original_recording: Value = serde_json::from_slice(bytes).unwrap();
            original_recording["identity"]["identity"] = json!("recording-other");
            fs::write(output, encode(&original_recording).unwrap()).unwrap();
        } else {
            fs::write(output, bytes).unwrap();
        }
    }
    let mut caller = CommandLimits::analyze();
    for setting in [
        Setting::I2WorkUnits,
        Setting::I2NativeJoinStorage,
        Setting::I2ReadStorageBytes,
    ] {
        assert!(caller.set_bound(setting, NATIVE_BOUND));
    }
    with_analyze_execution(
        &directory.path().join("analyze.json"),
        RunLimits::default(),
        &caller,
        &NativeOnly,
        Vec::new(),
        &Default::default(),
        cancel,
        |execution| {
            let (context, compute) = execution.into_parts();
            let result = compute.execute().expect("genuine recording completed");
            assert_eq!(
                result.value.as_value()["items"][0]["instance_recovery"][0]["outcome"],
                "recovered",
                "original recording disposition: {}",
                result.value.as_value()["items"][0]["record"],
            );
            assert_eq!(
                result.value.as_value()["items"][0]["recording"]["identity"],
                if alternate {
                    "recording-other"
                } else {
                    "recording"
                }
            );
            visit(&context, &result)
        },
    )
    .expect("genuine source recording admitted")
}

fn bind<'r>(context: &AnalyzeReadContext<'_>, result: &'r RunResult) -> RecordingAttachment<'r> {
    context
        .recording_attachment(result, RequestIndex::new(ITEM))
        .expect("original binding")
}

fn id(kind: &str, name: &str) -> Value {
    json!({"kind": kind, "name": name})
}

fn edge(relation: &str, from: &Value, to: &Value) -> Value {
    json!({"from": from, "provenance":"recording", "relation":relation, "scope":"requirement", "to":to})
}

fn original_graph(binding: &RecordingAttachment<'_>) -> Value {
    let source = id("source-document", binding.source());
    let package = id("package", binding.package());
    let subject = id("semantic-subject", binding.subject());
    let method = id("method-provider", binding.method_provider());
    let run = id("run", binding.run());
    let artifact = id("artifact", binding.artifact());
    let claim = id("claim", "shared");
    let assumption = id("assumption", "assumption");
    let evidence = id("evidence", "shared");
    let decision = id("decision", "shared");
    json!({
        "format":"evidence-attachment/1",
        "nodes":[source, package, subject, method, run, artifact, claim, assumption, evidence, decision],
        "edges":[
            edge("derived-from", &package, &source),
            edge("evaluates", &run, &subject),
            edge("generated-by", &run, &method),
            edge("generated-by", &artifact, &run),
            edge("generated-by", &evidence, &run),
            edge("derived-from", &evidence, &artifact),
            edge("derived-from", &claim, &assumption),
            edge("supports", &evidence, &claim),
            edge("decides", &decision, &claim)
        ]
    })
}

fn document() -> RawSourceRef {
    RawSourceRef::new("test", "attachment").unwrap()
}

fn attach(
    graph: &Value,
    originals: &[RecordingAttachment<'_>],
) -> Result<EvidenceAttachmentResult, EvidenceAttachmentError> {
    check(&encode(graph).unwrap(), originals)
}

fn check(
    bytes: &[u8],
    originals: &[RecordingAttachment<'_>],
) -> Result<EvidenceAttachmentResult, EvidenceAttachmentError> {
    attach_evidence(
        bytes,
        document(),
        originals,
        AttachmentBudget {
            graph: &mut NativeJoinBudget::new(1 << 24, 1 << 24),
            output: &mut OutputAdmission::new(OutputAdmissionLimits {
                work_units: 1 << 24,
                output_bytes: 1 << 24,
            }),
            max_input_bytes: 1 << 20,
            cancel: &Cancel::new(),
        },
    )
}

fn graph_refusal(error: EvidenceAttachmentError, cause: EvidenceAttachmentCause, member: &str) {
    let EvidenceAttachmentError::Refused(refusal) = error else {
        panic!("{error:?}")
    };
    assert_eq!(refusal.cause(), cause);
    assert_eq!(refusal.member().as_str(), member);
    assert!(matches!(refusal.locus(), Locus::Artifact { identity, .. } if *identity == document()));
}

fn binding_refusal(error: EvidenceAttachmentError, expected: AttachmentBindingCause, member: &str) {
    assert!(matches!(error, EvidenceAttachmentError::Unbound {
        cause, locus: Locus::Artifact { identity, pointer },
    } if cause == expected && identity == document() && pointer.as_str() == member));
}

#[test]
#[trace("FSpec-FR-310-AC-1", "FSpec-FR-310-AC-4", "FR-621-AC-45")]
fn attaches_original_recording_and_keeps_identity_kinds() {
    recording(false, None, &Cancel::new(), |context, result| {
        let original_bytes = result.value.to_bytes().unwrap();
        let binding = bind(context, result);
        let selection = context.selection();
        let request = &selection.requests()[ITEM];
        let emission = selection.source_emission().unwrap();
        let source = result
            .sources()
            .as_slice()
            .iter()
            .find(|source| source.reference() == emission.artifact_identity())
            .unwrap();
        let provider = selection
            .indexed_providers()
            .find(|(index, _)| index.get() == ITEM)
            .unwrap()
            .1;
        let text = |value: Value| String::from_utf8(encode(&value).unwrap()).unwrap();
        assert_eq!(
            binding.source(),
            text(serde_json::to_value(source.reference()).unwrap())
        );
        assert_eq!(
            binding.package(),
            text(serde_json::to_value(emission.package().identity()).unwrap())
        );
        assert_eq!(binding.claim(), text(request["claim"].clone()));
        assert_eq!(
            binding.subject(),
            text(json!({"assessed_root":request["assessed_root"], "claim":request["claim"]}))
        );
        assert_eq!(
            binding.method_provider(),
            text(json!({"backend":provider.id().as_str(), "kind":request["kind"]}))
        );
        assert_eq!(
            binding.run(),
            text(
                json!({"invocation":["agent-ix","ix://test/analyze-invocation","git","0123456789abcdef0123456789abcdef01234567"],"request_index":"0"})
            )
        );
        assert_eq!(
            binding.artifact(),
            format!("sha256:{:x}", Sha256::digest(&original_bytes))
        );
        let graph = original_graph(&binding);
        let edges = graph["edges"].as_array().unwrap();
        let nodes = graph["nodes"].as_array().unwrap();
        assert_eq!(edges[0], edge("derived-from", &nodes[1], &nodes[0]));
        assert_eq!(edges[1], edge("evaluates", &nodes[4], &nodes[2]));
        assert_eq!(edges[2], edge("generated-by", &nodes[4], &nodes[3]));
        assert_eq!(edges[3], edge("generated-by", &nodes[5], &nodes[4]));
        assert_eq!(edges[4], edge("generated-by", &nodes[8], &nodes[4]));
        assert_eq!(edges[5], edge("derived-from", &nodes[8], &nodes[5]));
        assert_eq!(edges[6], edge("derived-from", &nodes[6], &nodes[7]));
        assert_eq!(edges[7], edge("supports", &nodes[8], &nodes[6]));
        assert_eq!(edges[8], edge("decides", &nodes[9], &nodes[6]));
        let attached = attach(&graph, &[binding]).unwrap();
        let [ClaimAttachment::Discharged {
            claim,
            decision,
            evidence,
        }] = attached.claims()
        else {
            panic!("{attached:?}");
        };
        assert_eq!(claim.name(), "shared");
        assert_eq!(decision.name(), "shared");
        assert_eq!(evidence[0].name(), "shared");
        assert_eq!(attached.canonical_bytes(), br#"{"claims":[{"claim":{"kind":"claim","name":"shared"},"decision":{"kind":"decision","name":"shared"},"evidence":[{"kind":"evidence","name":"shared"}],"state":"discharged"}],"format":"evidence-attachment-result/1"}"#);
        assert_eq!(original_bytes, result.value.to_bytes().unwrap());
    });
}

#[test]
#[trace(
    "FR-621-AC-44",
    "FR-621-AC-46",
    "FSpec-FR-310-AC-5",
    "FSpec-FR-310-AC-6"
)]
fn genuine_originals_refuse_crossing_and_preserve_graph_precedence() {
    recording(
        false,
        Some("first-run"),
        &Cancel::new(),
        |first, original| {
            recording(true, Some("second-run"), &Cancel::new(), |second, other| {
                let a = bind(first, original);
                let b = bind(second, other);
                let mut graph = original_graph(&a);
                let other_graph = original_graph(&b);
                for node in other_graph["nodes"].as_array().unwrap() {
                    let nodes = graph["nodes"].as_array_mut().unwrap();
                    if !nodes.contains(node) {
                        nodes.push(node.clone());
                    }
                }
                graph["edges"]
                    .as_array_mut()
                    .unwrap()
                    .extend(other_graph["edges"].as_array().unwrap().iter().cloned());
                let originals = [a, b];
                assert!(attach(&graph, &originals).is_ok());
                graph["edges"][3]["to"]["name"] = json!(originals[1].run());
                binding_refusal(
                    attach(&graph, &originals).unwrap_err(),
                    AttachmentBindingCause::UnboundRelation,
                    "/edges/3/to",
                );
                graph["edges"][4]["relation"] = json!("unknown");
                let duplicate = graph["nodes"][0].clone();
                graph["nodes"].as_array_mut().unwrap().push(duplicate);
                graph_refusal(
                    attach(&graph, &originals).unwrap_err(),
                    EvidenceAttachmentCause::UnsupportedRelation,
                    "/edges/4/relation",
                );
            });
        },
    );
}

#[test]
#[trace("FR-621-AC-44")]
fn refuses_foreign_result_and_conflicting_logical_run() {
    recording(false, None, &Cancel::new(), |first, original| {
        recording(false, None, &Cancel::new(), |second, other| {
            assert_eq!(
                original.value.to_bytes().unwrap(),
                other.value.to_bytes().unwrap()
            );
            assert!(
                matches!(first.recording_attachment(other, RequestIndex::new(ITEM)),
                Err(RecordingAttachmentError::WrongSession { item }) if item.get() == ITEM)
            );
            assert!(second
                .recording_attachment(other, RequestIndex::new(ITEM))
                .is_ok());
        });
        recording(true, None, &Cancel::new(), |second, other| {
            let a = bind(first, original);
            let b = bind(second, other);
            assert_eq!(a.run(), b.run());
            assert_ne!(a.artifact(), b.artifact());
            assert_ne!(
                original.value.to_bytes().unwrap(),
                other.value.to_bytes().unwrap()
            );
            let graph = original_graph(&a);
            assert!(matches!(
                attach(&graph, &[a, b]),
                Err(EvidenceAttachmentError::ConflictingOriginals {
                    first: 0,
                    second: 1
                })
            ));
            let a = bind(first, original);
            let duplicate = bind(first, original);
            assert!(attach(&graph, &[a, duplicate]).is_ok());
        });
    });
}

#[test]
#[trace(
    "FSpec-FR-310-AC-2",
    "FSpec-FR-310-AC-5",
    "FSpec-FR-310-AC-6",
    "FR-621-AC-46"
)]
fn refuses_kind_unknown_duplicate_and_unbound_identity() {
    recording(false, None, &Cancel::new(), |context, result| {
        let original = bind(context, result);
        let base = original_graph(&original);
        let owners = [original];
        let mut altered = base.clone();
        altered["edges"][1]["relation"] = json!("");
        graph_refusal(
            attach(&altered, &owners).unwrap_err(),
            EvidenceAttachmentCause::UnsupportedRelation,
            "/edges/1/relation",
        );
        let mut altered = base.clone();
        altered["edges"][1]["to"] = base["nodes"][4].clone();
        graph_refusal(
            attach(&altered, &owners).unwrap_err(),
            EvidenceAttachmentCause::KindMismatch,
            "/edges/1/to",
        );
        let mut altered = base.clone();
        altered["edges"][1]["from"] = base["nodes"][5].clone();
        graph_refusal(
            attach(&altered, &owners).unwrap_err(),
            EvidenceAttachmentCause::KindMismatch,
            "/edges/1/from",
        );
        let mut altered = base.clone();
        altered["edges"][1]["to"]["name"] = json!("absent");
        graph_refusal(
            attach(&altered, &owners).unwrap_err(),
            EvidenceAttachmentCause::UnknownIdentity,
            "/edges/1/to",
        );
        let mut altered = base.clone();
        altered["nodes"]
            .as_array_mut()
            .unwrap()
            .push(base["nodes"][0].clone());
        graph_refusal(
            attach(&altered, &owners).unwrap_err(),
            EvidenceAttachmentCause::DuplicateIdentity,
            "/nodes/10",
        );
        for index in 0..6 {
            let mut altered = base.clone();
            let old = altered["nodes"][index].clone();
            altered["nodes"][index]["name"] = json!("different");
            let substituted = altered["nodes"][index].clone();
            for edge in altered["edges"].as_array_mut().unwrap() {
                for field in ["from", "to"] {
                    if edge[field] == old {
                        edge[field] = substituted.clone();
                    }
                }
            }
            binding_refusal(
                attach(&altered, &owners).unwrap_err(),
                AttachmentBindingCause::UnboundIdentity,
                &format!("/nodes/{index}/name"),
            );
        }
    });
}

#[test]
#[trace("FSpec-FR-310-AC-4", "FR-621-AC-46")]
fn graph_denial_moves_caller_sized_document_identity() {
    let document = RawSourceRef::new("a".repeat(1 << 18), "b".repeat(1 << 18)).unwrap();
    let authority = document.authority().as_ptr();
    let name = document.identity().as_ptr();
    let budget = &mut NativeJoinBudget::new(0, 0);
    let result = attach_evidence(
        br#"{"edges":[],"format":"evidence-attachment/1","nodes":[]}"#,
        document,
        &[],
        AttachmentBudget {
            graph: budget,
            max_input_bytes: 1024,
            output: &mut OutputAdmission::new(OutputAdmissionLimits {
                work_units: 0,
                output_bytes: 0,
            }),
            cancel: &Cancel::new(),
        },
    );
    let Err(EvidenceAttachmentError::GraphLimit {
        denial,
        locus: Locus::Artifact { identity, pointer },
    }) = result
    else {
        panic!("expected the first graph denial: {result:?}");
    };
    assert_eq!(Some(denial), budget.first_unpaid());
    assert_eq!(
        denial.kind,
        filament_contract_model::NativeJoinChargeKind::Work
    );
    assert_eq!(pointer.as_str(), "");
    assert_eq!(identity.authority().as_ptr(), authority);
    assert_eq!(identity.identity().as_ptr(), name);
    println!("attachment graph denial: {denial:?}, member {pointer:?}");
}

#[test]
#[trace("FSpec-FR-310-AC-4", "FR-621-AC-46")]
fn graph_funds_dynamic_refusal_pointer_before_materialization() {
    use filament_contract_model::NativeJoinChargeKind;
    let key = "/~".repeat(1024);
    let pointer_text = format!("/{}", "~1~0".repeat(1024));
    let mut graph = json!({"edges": [], "format": "evidence-attachment/1", "nodes": []});
    graph[&key] = json!(0);
    let bytes = encode(&graph).unwrap();
    let run = |budget: &mut NativeJoinBudget| {
        attach_evidence(
            &bytes,
            document(),
            &[],
            AttachmentBudget {
                graph: budget,
                max_input_bytes: 1 << 16,
                output: &mut OutputAdmission::new(OutputAdmissionLimits {
                    work_units: 0,
                    output_bytes: 0,
                }),
                cancel: &Cancel::new(),
            },
        )
    };
    let mut ample = NativeJoinBudget::new(1 << 24, 1 << 24);
    assert!(
        matches!(run(&mut ample), Err(EvidenceAttachmentError::Shape {
        cause: AttachmentShapeCause::UnknownMember, locus: Locus::Artifact { pointer, .. }
    }) if pointer.as_str() == pointer_text)
    );
    let used = ample.consumed().storage;
    let mut tight = NativeJoinBudget::new(1 << 24, used - 1);
    assert!(
        matches!(run(&mut tight), Err(EvidenceAttachmentError::GraphLimit {
        denial, locus: Locus::Artifact { identity, pointer }
    }) if denial.kind == NativeJoinChargeKind::Storage && denial.amount == pointer_text.len() as u128
        && identity == document() && pointer.as_str().is_empty())
    );
    assert_eq!(
        tight.consumed().storage,
        used - u64::try_from(pointer_text.len()).unwrap()
    );
    println!("dynamic pointer storage denial: {:?}", tight.first_unpaid());
}

#[test]
#[trace("FSpec-FR-310-AC-3", "FSpec-FR-310-AC-4")]
fn cycle_leaves_unaffected_claim_and_no_decision_visible() {
    recording(false, None, &Cancel::new(), |context, result| {
        let original = bind(context, result);
        let mut graph = original_graph(&original);
        let base = graph["nodes"].as_array().unwrap().clone();
        let downstream = id("evidence", "cycle-link");
        let sibling = id("claim", "a-sibling");
        let awaiting = id("claim", "z-awaiting");
        graph["nodes"].as_array_mut().unwrap().extend([
            downstream.clone(),
            sibling.clone(),
            awaiting.clone(),
        ]);
        graph["edges"].as_array_mut().unwrap().extend([
            edge("derived-from", &base[8], &downstream),
            edge("derived-from", &downstream, &base[8]),
            edge("derived-from", &downstream, &base[6]),
            edge("supports", &base[8], &sibling),
            edge("decides", &base[9], &sibling),
            edge("supports", &base[8], &awaiting),
        ]);
        let originals = [original];
        let output = attach(&graph, &originals).unwrap();
        let [ClaimAttachment::Discharged { claim: a, .. }, ClaimAttachment::Unresolved {
            claim: b,
            reason: UnresolvedReason::NoIndependentEvidence,
        }, ClaimAttachment::Unresolved {
            claim: c,
            reason: UnresolvedReason::NoDecision,
        }] = output.claims()
        else {
            panic!("{output:?}");
        };
        assert_eq!(
            [a.name(), b.name(), c.name()],
            ["a-sibling", "shared", "z-awaiting"]
        );
        assert_eq!(
            attach(&graph, &originals).unwrap().canonical_bytes(),
            output.canonical_bytes()
        );
    });
}

#[test]
#[trace("FSpec-FR-310-AC-4")]
fn strict_document_admission_and_effective_graph_budgets() {
    let payload = br#"{"edges":[],"format":"evidence-attachment/1","nodes":[]}"#;
    let duplicate = br#"{"edges":[],"format":"evidence-attachment/1","format":"evidence-attachment/1","nodes":[]}"#;
    assert!(matches!(
        check(duplicate, &[]),
        Err(EvidenceAttachmentError::Json { .. })
    ));
    assert!(matches!(
        check(
            br#"{"format":"evidence-attachment/1","edges":[],"nodes":[]}"#,
            &[]
        ),
        Err(EvidenceAttachmentError::NotCanonical { .. })
    ));
    for (bytes, expected) in [
        (br#"{"edges":[],"format":"evidence-attachment/1","nodes":[],"x":0}"#.as_slice(), AttachmentShapeCause::UnknownMember),
        (br#"{"edges":[],"format":"evidence-attachment/1"}"#.as_slice(), AttachmentShapeCause::MissingMember),
        (br#"{"edges":[],"format":"evidence-attachment/1","nodes":[{"kind":"unknown","name":"a"}]}"#.as_slice(), AttachmentShapeCause::UnknownKind),
    ] {
        assert!(matches!(check(bytes, &[]), Err(EvidenceAttachmentError::Shape { cause, .. }) if cause == expected));
    }
    let mut graph = NativeJoinBudget::new(8, 1 << 20);
    graph
        .accounted_charge(
            filament_contract_model::NativeJoinChargeKind::Work,
            8,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::AuthorityRow,
                form: "pre-spent",
            },
        )
        .unwrap();
    let mut output = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 1 << 20,
        output_bytes: 0,
    });
    let cancel = Cancel::new();
    for fail in ["graph", "output", "cancel"] {
        if fail == "output" {
            graph = NativeJoinBudget::new(1 << 20, 1 << 20);
        } else if fail == "cancel" {
            cancel.cancel(CancelCause::Requested);
        }
        let result = attach_evidence(
            payload,
            document(),
            &[],
            AttachmentBudget {
                max_input_bytes: 1 << 20,
                graph: &mut graph,
                output: &mut output,
                cancel: &cancel,
            },
        );
        match fail {
            "graph" => assert!(matches!(
                result,
                Err(EvidenceAttachmentError::GraphLimit { .. })
            )),
            "output" => assert!(matches!(
                result,
                Err(EvidenceAttachmentError::OutputLimit { .. })
            )),
            _ => assert!(matches!(
                result,
                Err(EvidenceAttachmentError::Cancelled(CancelCause::Requested))
            )),
        }
    }
}

#[test]
#[trace("FR-621-AC-45")]
fn recording_binding_preserves_projection_deadline() {
    let state = Arc::new(Mutex::new(None::<(usize, Cancel)>));
    let watched = Arc::clone(&state);
    let cancel = Cancel::observing(move || {
        let mut state = watched.lock().unwrap();
        if let Some((remaining, _)) = &mut *state {
            *remaining -= 1;
            if *remaining == 0 {
                let (_, cancel) = state.take().unwrap();
                cancel.cancel(CancelCause::Deadline);
            }
        }
    });
    recording(false, None, &cancel, |context, result| {
        *state.lock().unwrap() = Some((5, cancel.clone()));
        let binding = context.recording_attachment(result, RequestIndex::new(ITEM));
        assert!(matches!(
            binding,
            Err(RecordingAttachmentError::Admission(
                AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Cancelled(
                    CancelCause::Deadline
                ))
            ))
        ));
        assert!(state.lock().unwrap().is_none());
    });
}
