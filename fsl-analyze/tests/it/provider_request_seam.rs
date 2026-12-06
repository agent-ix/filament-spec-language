// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-950 (TC-2660): analyze builds the complete FSpec FR-331 provider
//! request after routing and negotiation, and the provider only receives it.

use std::sync::{Arc, Mutex};

use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{counter_request, label, Workspace};

const PROVIDER: &str = "fsl.test-recording-provider";

#[derive(Debug)]
struct TemporalRecording {
    seen: Arc<Mutex<Vec<serde_json::Value>>>,
    verdict: fsl_analyze::provider::ProviderVerdict,
}

impl fsl_analyze::provider::ExternalProvider for TemporalRecording {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
    ) -> Vec<fsl_analyze::provider::ProviderAnswer> {
        assert_eq!(request.backend().as_str(), PROVIDER);
        assert!(request
            .manifest()
            .iter()
            .any(|entry| entry.id().as_str() == "en-1"));
        assert!(request
            .manifest()
            .iter()
            .any(|entry| entry.id().as_str() == PROVIDER));
        assert_eq!(request.deadline_ms(), 123_456);
        for (item, target) in request.items().iter().zip(request.targets()) {
            assert_eq!(
                target.claim(),
                item.occurrence(),
                "the common target projection retains the original occurrence"
            );
            let fsl_analyze::provider::ProviderTarget::Temporal(target) = target else {
                panic!("a temporal request retains its actual typed temporal target");
            };
            assert_eq!(item.occurrence(), &target.item().claim);
            let original = target.subject().model_subject();
            assert_eq!(original.simulation.initial.len(), 1);
            assert_eq!(original.simulation.initial[0].authority, "test");
            assert_eq!(original.simulation.initial[0].identity, "start");
            assert_eq!(target.selection().universes[0].authority, "universe-owner");
            assert_eq!(target.selection().universes[0].identity, "start");
        }
        self.seen.lock().expect("request log").push(
            serde_json::to_value(request).expect("the actual shared FR-331 request serializes"),
        );
        crate::provider_test_support::answers(
            request,
            vec![self.verdict.clone(); request.items().len()],
        )
    }
}

fn temporal_provider_run(
    name: &str,
    verdict: fsl_analyze::provider::ProviderVerdict,
) -> (crate::analyze_cli_support::Run, Vec<serde_json::Value>) {
    temporal_provider_run_with_selection(name, verdict, json!({}))
}

fn temporal_provider_run_with_selection(
    name: &str,
    verdict: fsl_analyze::provider::ProviderVerdict,
    overrides: serde_json::Value,
) -> (crate::analyze_cli_support::Run, Vec<serde_json::Value>) {
    let ws = Workspace::new(name);
    let request = counter_request(
        &ws,
        &crate::analyze_cli_support::bounded(),
        json!([
            {"claim":"NotAClaim"},
            {"claim":"Bounded","backend":PROVIDER,"temporal":{
                "subject":{"initial_states":[{"authority":"test","identity":"start"}],
                    "universes":[{"authority":"universe-owner","identity":"start"}],
                    "proof_bounds":[]},
                "max_depth":3,
                "limits":{"max_states":37,"max_transitions":73,"max_automaton_states":19,
                    "max_walk_steps":127,"max_witness_set":31,"max_relation_tuples":67}
            }}
        ]),
    );
    let mut universe: serde_json::Value = serde_json::from_slice(
        &std::fs::read(ws.path("start.json")).expect("the supplied initial snapshot"),
    )
    .expect("snapshot JSON");
    universe["identity"]["authority"] = json!("universe-owner");
    ws.write(
        "universe.json",
        &serde_json::to_vec(&universe).expect("universe bytes"),
    );
    let mut native: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&request).expect("the actual native request"))
            .expect("native request JSON");
    for (key, value) in overrides.as_object().expect("item overrides") {
        native["request"]["items"][1][key] = value.clone();
    }
    native["request"]["documents"]
        .as_array_mut()
        .expect("documents")
        .push(json!({"file":"universe.json"}));
    ws.write(
        "analyze.json",
        &serde_json::to_vec(&native).expect("native request bytes"),
    );
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(PROVIDER)),
        fsl_route::ProviderOrigin::Process,
        [(Some("temporal-satisfaction"), Some("unbounded"))],
        fsl_route::ManifestMembers {
            fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
            ..fsl_route::ManifestMembers::default()
        },
    )
    .expect("the unbounded temporal descriptor")
    .with_option_values("method", ["external-only".to_owned()])
    .with_reductions([fsl_foundation::ReductionKind::PartialOrder]);
    let seen = Arc::new(Mutex::new(Vec::new()));
    let engine = fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("temporal-port-fixture", "1").expect("tool"),
        Box::new(TemporalRecording {
            seen: Arc::clone(&seen),
            verdict,
        }),
    )
    .expect("the ordinary external engine");
    let options = fsl_analyze::provider::ProviderOptions {
        provider_limits: fsl_analyze::provider::ProviderLimits {
            deadline_ms: 123_456,
            ..fsl_analyze::provider::ProviderLimits::default()
        },
        ..fsl_analyze::provider::ProviderOptions::default()
    };
    let run =
        crate::analyze_cli_support::analyze_with_providers_under(&request, vec![engine], &options);
    let sent = seen.lock().expect("request log").clone();
    (run, sent)
}

#[test]
#[trace("FR-968-AC-5")]
fn temporal_provider_host_stop_preserves_the_original_subject_and_limits() {
    let (run, sent) = temporal_provider_run(
        "temporal-provider-stop",
        fsl_analyze::provider::ProviderVerdict::ProcessFailed {
            cause: fsl_replay::ToolFailure::NonzeroExit,
        },
    );
    assert_eq!(
        sent.len(),
        1,
        "the selected provider is actually called: {}",
        run.document()
    );
    let item = run.item(1);
    assert_eq!(item["record"]["result"], "failed", "{item}");
    assert_eq!(item["record"]["backend"], PROVIDER);
    assert_eq!(
        item["record"]["cause"],
        json!({"kind":"tool-failure","defect":"nonzero-exit"})
    );
    assert_eq!(
        item["accounting"],
        json!({"request_index":1,"settled_by":"result"})
    );
    assert_eq!(run.exit, 30);
    let sent_item = &sent[0]["items"][0];
    crate::provider_schema_support::assert_valid(
        &crate::provider_schema_support::provider_definition("RequestItem"),
        sent_item,
        "the temporal provider item produced by the shared request writer",
    );
    assert_eq!(sent_item["request_index"], 0, "provider-local indexing");
    assert_eq!(sent_item["extent"]["classification"], "unbounded");
    assert_eq!(
        sent_item["temporal"],
        json!({
            "subject":{"initial_states":[{"authority":"test","identity":"start"}],
                "universes":[{"authority":"universe-owner","identity":"start"}],"proof_bounds":[]},
            "item_kind":"formula","fairness":[],"max_depth":3,
            "limits":{"max_states":37,"max_transitions":73,"max_automaton_states":19,
                "max_walk_steps":127,"max_witness_set":31,"max_relation_tuples":67}
        })
    );
    assert!(!sent[0]["package"]
        .as_str()
        .expect("admitted package bytes")
        .is_empty());
    assert_eq!(sent[0]["deadline_ms"], 123_456);
}

#[test]
#[trace("FR-968-AC-5")]
fn temporal_provider_keeps_declared_trust_and_never_accepts_an_unreplayed_assignment() {
    use fsl_analyze::provider::ProviderVerdict;
    for (verdict, expected) in [
        (ProviderVerdict::Proved, "proved"),
        (ProviderVerdict::Unknown, "inconclusive"),
        (
            ProviderVerdict::Refuted {
                counterexample: Vec::new(),
            },
            "inconclusive",
        ),
    ] {
        let (run, sent) = temporal_provider_run("temporal-provider-terminal", verdict);
        assert_eq!(sent.len(), 1, "actual dispatch: {}", run.document());
        let item = run.item(1);
        assert_eq!(item["record"]["result"], expected, "{item}");
        if expected == "proved" {
            assert_eq!(item["record"]["certification"], "trusted", "{item}");
        } else {
            assert!(item.get("counterexample").is_none(), "{item}");
        }
    }
}

#[test]
#[trace("FR-968-AC-5")]
fn temporal_provider_retains_the_native_option_filtered_candidates() {
    let (run, sent) = temporal_provider_run_with_selection(
        "temporal-provider-options",
        fsl_analyze::provider::ProviderVerdict::Unknown,
        json!({"backend":null,"options":{"method":"external-only"}}),
    );
    assert_eq!(
        sent.len(),
        1,
        "actual option-selected dispatch: {}",
        run.document()
    );
    let sent_item = &sent[0]["items"][0];
    assert_eq!(
        sent_item["candidates"],
        json!({"type":"set","backends":[PROVIDER]})
    );
    assert_eq!(sent_item["options"], json!({"method":"external-only"}));
    assert!(
        sent_item.get("backend").is_none(),
        "the request was unnamed"
    );
    assert_eq!(run.item(1)["record"]["backend"], PROVIDER);
}

#[test]
#[trace("FR-968-AC-5")]
fn temporal_provider_refuses_reductions_before_dispatch_instead_of_erasing_them() {
    let (run, sent) = temporal_provider_run_with_selection(
        "temporal-provider-reductions",
        fsl_analyze::provider::ProviderVerdict::Proved,
        json!({"reductions":{"partial_order":true}}),
    );
    assert!(
        sent.is_empty(),
        "no reduced obligation reaches the unreduced provider settlement"
    );
    let item = run.item(1);
    assert_eq!(item["record"]["result"], "unsupported", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "unsupported_construct",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "not-yet-implemented",
        "{item}"
    );
    assert_eq!(
        item["request"]["reductions"]["partial_order"], true,
        "the original admitted selection remains visible: {item}"
    );
    assert!(item.get("counterexample").is_none());
}

/// What the recording provider saw of the request it was given.
#[derive(Debug, Default)]
struct Seen {
    calls: usize,
    complete: Vec<Option<CompleteRequest>>,
}

/// The FR-331 members FR-950 requires the request to carry.
#[derive(Debug)]
struct CompleteRequest {
    package: Vec<u8>,
    request_indexes: Vec<u64>,
    manifest_backend: String,
    deadline_ms: u64,
}

/// The FR-331 members of `request`: the admitted package bytes, the routed
/// items' request indexes, the negotiated manifest entry and the deadline.
fn complete(request: &fsl_analyze::provider::ProviderRequest<'_>) -> Option<CompleteRequest> {
    Some(CompleteRequest {
        package: request.package().bytes().to_vec(),
        request_indexes: request
            .items()
            .iter()
            .map(|item| u64::try_from(item.index().get()).expect("an index fits"))
            .collect(),
        manifest_backend: request.backend().as_str().to_owned(),
        deadline_ms: request.deadline_ms(),
    })
}

#[derive(Debug)]
struct Recording(Arc<Mutex<Seen>>);

impl fsl_analyze::provider::ExternalProvider for Recording {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
    ) -> Vec<fsl_analyze::provider::ProviderAnswer> {
        let mut seen = self.0.lock().expect("the record lock");
        seen.calls += 1;
        seen.complete.push(complete(request));
        crate::provider_test_support::answers(
            request,
            vec![fsl_analyze::provider::ProviderVerdict::Proved; request.items().len()],
        )
    }
}

fn recording_provider(seen: Arc<Mutex<Seen>>) -> fsl_analyze::analyze::Engine {
    provider_engine(Box::new(Recording(seen)))
}

fn provider_engine(
    provider: Box<dyn fsl_analyze::provider::ExternalProvider>,
) -> fsl_analyze::analyze::Engine {
    use fsl_semantics::check::Capability;
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(PROVIDER)),
        fsl_route::ProviderOrigin::Process,
        vec![(
            Some(Capability::ValueValidity.to_wire()),
            Some(fsl_route::Mode::Unbounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor advertises the external value arm");
    fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        provider,
    )
    .expect("the descriptor is unbounded")
}

/// FR-950-AC-1: the provider is called once with a complete request whose
/// package, items, manifest entry and deadline come from analyze.
#[trace("TC-2660", "FR-950-AC-1")]
#[test]
fn the_provider_receives_the_complete_request_analyze_built() {
    let seen = Arc::new(Mutex::new(Seen::default()));
    let body = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n".to_owned()
        + &crate::analyze_cli_support::bounded();
    let ws = Workspace::new("provider-request-seam");
    let request = counter_request(
        &ws,
        &body,
        json!([{"claim": "Even", "kind": "value-validity", "backend": PROVIDER},
            {"claim": "Bounded"}]),
    );
    let run = crate::analyze_cli_support::analyze_with_providers(
        &request,
        vec![recording_provider(Arc::clone(&seen))],
    );
    assert_eq!(label(&run.item(0)), "proved", "{}", run.item(0));
    let seen = seen.lock().expect("the record lock");
    assert_eq!(seen.calls, 1, "one request for the one provider backend");
    let complete = seen.complete[0]
        .as_ref()
        .expect("the request carries the FR-331 package, items, manifest and limits");
    assert!(!complete.package.is_empty(), "the admitted package bytes");
    assert_eq!(complete.request_indexes, vec![0], "only the routed item");
    assert_eq!(complete.manifest_backend, PROVIDER);
    assert_eq!(complete.deadline_ms, 600_000, "FR-287's default deadline");
}

#[derive(Debug)]
struct AccountedProvider;

impl fsl_analyze::provider::ExternalProvider for AccountedProvider {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
    ) -> Vec<fsl_analyze::provider::ProviderAnswer> {
        request
            .items()
            .iter()
            .map(|item| {
                let core = fsl_replay::outcome::accounting::ItemAccounting::read_provider(json!({
                    "request_index": item.index().get(), "settled_by":"result",
                    "limits":{"max_cases":7},
                    "tool":{"name":"accounting-provider","version":"2",
                        "target":"native-test-target","solver":"test-solver",
                        "bounds":{"max_solver_steps":7},"options":{"mode":"exact"}}
                }))
                .expect("typed provider-owned metadata");
                fsl_analyze::provider::ProviderAnswer::new(
                    item.index(),
                    fsl_analyze::provider::ProviderVerdict::Proved,
                )
                .expect("the actual local request index")
                .with_accounting(core)
            })
            .collect()
    }
}

#[trace("FR-621-AC-37", "FR-621-AC-38", "FR-950-AC-1")]
#[test]
fn provider_accounting_reaches_the_nonzero_native_item_without_losing_tool_fields() {
    let body = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n".to_owned()
        + &crate::analyze_cli_support::bounded();
    let ws = Workspace::new("provider-native-accounting");
    let request = counter_request(
        &ws,
        &body,
        json!([
            {"claim":"Bounded"},
            {"claim":"Even","kind":"value-validity","backend":PROVIDER}
        ]),
    );
    let run = crate::analyze_cli_support::analyze_with_providers(
        &request,
        vec![provider_engine(Box::new(AccountedProvider))],
    );
    let item = run.item(1);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["accounting"], json!({
        "request_index":1,"settled_by":"result","limits":{"max_cases":7},
        "tool":{"name":"accounting-provider","version":"2",
            "target":"native-test-target","solver":"test-solver",
            "bounds":{"max_solver_steps":7},"options":{"mode":"exact"}}
    }), "one canonical provider core reaches the native writer unchanged except the owner rebinding");
    let native =
        fsl_replay::outcome::accounting::ItemAccounting::read_native(item["accounting"].clone())
            .expect("strict native admission preserves all provider-owned members");
    assert_eq!(native.request_index(), 1);
}
