// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-850 "Equality with the source route", FR-940-AC-13, FR-644-AC-8
//! (QSL-2767, second slice): a `value-validity` item that an external
//! provider decides settles over a checked package's admitted bytes exactly
//! as it settles over the source, and the provider receives the same
//! request on both routes.

use fsl_semantics::check::capability_wire;
use std::sync::{Arc, Mutex};

use filament_exact::Value;
use fsl_analyze::analyze::{BackendTool, Engine};
use fsl_analyze::provider::{
    ExternalProvider, ProviderPluginInput, ProviderRequest, ProviderVerdict,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_integer_value, fixture_storage};
use fsl_route::Mode;
use ix_trace_rs::trace;
use serde_json::{json, Value as Json};

use crate::analyze_cli_support::{
    analyze_with_providers, bounded, counter_request, counter_snapshot, label, package_selection,
    request_members, request_over, Run, Workspace,
};
use crate::provider_test_support::{answers, copy_verdict};

const SMT: &str = "fsl.test-smt";

/// A value clause over the mathematical `Integer`, which no bounded
/// candidate decides.
const EVEN: &str = "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n";
/// An unbounded clause that fails at every `n` but 3.
const THREE: &str = "function Three using v(n: Integer): Boolean pure { n = 3 }\n";

/// A provider that answers `verdict` for every item and keeps each request
/// it was sent, serialized as the wire member FR-331 `request`.
#[derive(Debug)]
struct Spy {
    verdict: ProviderVerdict,
    diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
    seen: Arc<Mutex<Vec<Json>>>,
}

impl ExternalProvider for Spy {
    fn settle(
        &self,
        request: &ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            self.seen
                .lock()
                .expect("the spy's log")
                .push(serde_json::to_value(request).expect("the request serializes"));
            let answers = answers(
                request,
                request.items().iter().map(|_| copy_verdict(&self.verdict)),
            );
            match self.diagnostic.as_ref() {
                Some(diagnostic) => answers
                    .into_iter()
                    .map(|answer| {
                        answer.with_plugin_input(ProviderPluginInput::Diagnostic(Box::new(
                            diagnostic.clone(),
                        )))
                    })
                    .collect(),
                None => answers,
            }
        })
    }
}

fn spy(verdict: ProviderVerdict) -> (Engine, Arc<Mutex<Vec<Json>>>) {
    spy_for(
        verdict,
        filament_checked::model::capability::Capability::ValueValidity,
    )
}

fn spy_for(
    verdict: ProviderVerdict,
    kind: filament_checked::model::capability::Capability,
) -> (Engine, Arc<Mutex<Vec<Json>>>) {
    spy_for_with_diagnostic(verdict, kind, None)
}

fn spy_for_with_diagnostic(
    verdict: ProviderVerdict,
    kind: filament_checked::model::capability::Capability,
    diagnostic: Option<fsl_replay::OutcomeDiagnostic>,
) -> (Engine, Arc<Mutex<Vec<Json>>>) {
    let seen = Arc::new(Mutex::new(Vec::new()));
    let members = fsl_route::ManifestMembers {
        domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
        fairness_kinds: None,
        evidence_kinds: None,
        memory_models: None,
        reductions: None,
    };
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(SMT)),
        fsl_route::ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Some(capability_wire(kind)), Some(Mode::Unbounded.to_wire()))],
        members,
    )
    .expect("a well-formed descriptor");
    let engine = Engine::external(
        descriptor,
        BackendTool::new("test-provider", "1").expect("a tool"),
        Box::new(Spy {
            verdict,
            diagnostic,
            seen: Arc::clone(&seen),
        }),
    )
    .expect("the descriptor is unbounded");
    (engine, seen)
}

/// What one route settled and what its provider was sent.
struct Outcome {
    run: Run,
    requests: Vec<Json>,
}

/// The source route and the package route of `items` over `declarations`,
/// each with its own provider answering `verdict`.
fn both(
    name: &str,
    declarations: &str,
    items: &Json,
    verdict: &ProviderVerdict,
) -> (Outcome, Outcome) {
    let body = format!("{declarations}{}", bounded());
    let ws = Workspace::new(name);
    let (engine, seen) = spy(copy_verdict(verdict));
    let source = analyze_with_providers(&counter_request(&ws, &body, items.clone()), vec![engine]);
    let source = Outcome {
        run: source,
        requests: seen.lock().expect("the log").clone(),
    };
    let (members, _) = package_selection(&ws, &request_members(Some(items.clone())));
    let document = json!({"format": "native-analyze/1", "request": members});
    let (engine, seen) = spy(copy_verdict(verdict));
    let package = analyze_with_providers(
        &ws.write("analyze-package.json", document.to_string().as_bytes()),
        vec![engine],
    );
    let package = Outcome {
        run: package,
        requests: seen.lock().expect("the log").clone(),
    };
    (source, package)
}

/// [`both`] with providers that advertise the operation-contract capability.
fn both_contract(name: &str, items: &Json, verdict: &ProviderVerdict) -> (Outcome, Outcome) {
    let body = bounded();
    let ws = Workspace::new(name);
    let capability = filament_checked::model::capability::Capability::OperationContract;
    let (engine, seen) = spy_for(copy_verdict(verdict), capability);
    let source = analyze_with_providers(&counter_request(&ws, &body, items.clone()), vec![engine]);
    let source = Outcome {
        run: source,
        requests: seen.lock().expect("the log").clone(),
    };
    let (members, _) = package_selection(&ws, &request_members(Some(items.clone())));
    let document = json!({"format": "native-analyze/1", "request": members});
    let (engine, seen) = spy_for(copy_verdict(verdict), capability);
    let package = analyze_with_providers(
        &ws.write("analyze-package.json", document.to_string().as_bytes()),
        vec![engine],
    );
    let package = Outcome {
        run: package,
        requests: seen.lock().expect("the log").clone(),
    };
    (source, package)
}

/// Whole-result equality (items, aggregate, registry, exit) and the same
/// provider request; returns the package route's first item.
fn assert_parity(name: &str, declarations: &str, items: &Json, verdict: &ProviderVerdict) -> Json {
    let (source, package) = both(name, declarations, items, verdict);
    let (left, right) = (source.run.document(), package.run.document());
    for member in ["items", "aggregate", "registry", "diagnostics"] {
        assert_eq!(right[member], left[member], "{member}: {right}");
    }
    assert_eq!(package.run.exit, source.run.exit, "{right}");
    assert_eq!(
        package.requests, source.requests,
        "the provider is sent the same request on both routes"
    );
    right["items"][0].clone()
}

fn integer(n: i128) -> Value {
    Value::Integer(fixture_integer_value(n))
}

fn item(claim: &str) -> Json {
    json!([{"claim": claim, "kind": "value-validity", "backend": SMT}])
}

/// FR-644-AC-8, FR-940-AC-13: an unbounded `Integer` item a provider proves
/// settles `proved` over the package as over the source, and the provider is
/// sent one request, the same on both routes.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_provider_proved_value_item_over_a_package_equals_the_source() {
    let item = assert_parity(
        "pkg-provider-proved",
        EVEN,
        &item("Even"),
        &ProviderVerdict::Proved,
    );
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["record"]["backend"], SMT, "{item}");
}

/// FR-281-AC-14: a provider's counterexample is replayed at the package's
/// own function and settles `refuted` with the source route's replay.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_provider_refuted_value_item_over_a_package_equals_the_source() {
    let verdict = ProviderVerdict::Refuted {
        counterexample: vec![integer(4)],
    };
    let item = assert_parity("pkg-provider-refuted", THREE, &item("Three"), &verdict);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

/// FR-281: a counterexample that does not violate the clause is refused the
/// same way on both routes.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_provider_counterexample_that_replays_clean_settles_alike() {
    let verdict = ProviderVerdict::Refuted {
        counterexample: vec![integer(3)],
    };
    assert_parity("pkg-provider-bad-cex", THREE, &item("Three"), &verdict);
}

/// FR-331: a provider that answers `unknown` settles the same on both
/// routes.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn a_provider_unknown_value_item_over_a_package_equals_the_source() {
    assert_parity(
        "pkg-provider-unknown",
        EVEN,
        &item("Even"),
        &ProviderVerdict::Unknown,
    );
}

/// FR-621 keeps an external provider's separate diagnostic on the package
/// route's outcome document, matching the source route's diagnostic owner.
#[trace("FR-281-AC-27", "FR-621-AC-18")]
#[test]
fn package_run_preserves_provider_diagnostic_once_at_document_level() {
    let ws = Workspace::new("pkg-provider-diagnostic");
    let requested = item("Even");
    let _ = counter_request(&ws, EVEN, requested.clone());
    let (members, _) = package_selection(&ws, &request_members(Some(requested)));
    let package = json!({"format": "native-analyze/1", "request": members});
    let diagnostic = fsl_replay::OutcomeDiagnostic::new(
        Some("invalid-value"),
        "invalid_runtime_input",
        None,
        "provider diagnostic",
    );
    let (engine, seen) = spy_for_with_diagnostic(
        ProviderVerdict::Unknown,
        filament_checked::model::capability::Capability::ValueValidity,
        Some(diagnostic.clone()),
    );
    let run = analyze_with_providers(
        &ws.write("analyze-package.json", package.to_string().as_bytes()),
        vec![engine],
    );
    let document = run.document();
    assert_eq!(
        document["diagnostics"],
        json!([serde_json::to_value(diagnostic).expect("diagnostic serializes")]),
        "the provider diagnostic appears exactly once at document level: {document}"
    );
    assert!(
        document["items"][0].get("diagnostics").is_none(),
        "{document}"
    );
    assert_eq!(seen.lock().expect("provider request log").len(), 1);
}

/// FR-290: an item naming a backend nobody registered settles the same
/// typed outcome on both routes and no request is sent.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn an_absent_provider_settles_alike_over_a_package() {
    let items = json!([{"claim": "Even", "kind": "value-validity", "backend": "fsl.absent"}]);
    let (source, package) = both(
        "pkg-provider-absent",
        EVEN,
        &items,
        &ProviderVerdict::Proved,
    );
    assert_eq!(
        package.run.document()["items"],
        source.run.document()["items"]
    );
    assert_eq!(package.run.exit, source.run.exit);
    assert!(package.requests.is_empty() && source.requests.is_empty());
}

/// Emit an authentic package, then remove the source before the strict package
/// intake and analysis. The selected claim and its occurrence come from the
/// emitted name table rather than a test-authored requirement row.
fn contract_package(name: &str, body: &str, items: Json, engines: Vec<Engine>) -> Run {
    let ws = Workspace::new(name);
    let _ = counter_request(&ws, body, items.clone());
    let (members, _) = package_selection(&ws, &request_members(Some(items)));
    std::fs::remove_file(ws.path("program.fsl")).expect("the source is removed");
    let document = json!({"format": "native-analyze/1", "request": members});
    analyze_with_providers(
        &ws.write(
            "analyze-contract-package.json",
            document.to_string().as_bytes(),
        ),
        engines,
    )
}

/// Both routes of one `operation-contract` item naming the claim `name`, with
/// a provider that advertises the capability. The package route resolves the
/// claim from its admitted requirement record and writes the one item.
fn contract_item_on_both_routes(name: &str, backend: Option<&str>) -> (Outcome, Outcome) {
    let mut selection = json!({"claim": name, "kind": "operation-contract"});
    if let Some(backend) = backend {
        selection["backend"] = json!(backend);
    }
    let (source, package) = both_contract(
        &format!("pkg-contract-{name}-{}", backend.unwrap_or("default")),
        &json!([selection]),
        &ProviderVerdict::Proved,
    );
    let right = package.run.document();
    assert_eq!(right["items"].as_array().map(Vec::len), Some(1), "{right}");
    let item = &right["items"][0];
    assert_eq!(item["claim_name"], name, "{item}");
    assert!(
        !right
            .to_string()
            .contains("operation-contract requirement record"),
        "{right}"
    );
    (source, package)
}

/// FR-968-AC-2, FSpec FR-290-AC-14: over a package, an unnamed `pre` or `post`
/// item with a contract provider registered settles `ambiguous-backend`
/// between `contract-checker` and the provider, and one naming
/// `contract-checker` over the unbounded Counter population settles
/// `requires-bound`. Each record and exit equals the source route's.
#[trace("TC-2725", "FR-968-AC-2")]
#[trace("FSpec-TC-950", "FSpec-FR-290-AC-14")]
#[trace("FR-940-AC-28", "FSpec-FR-825-AC-3")]
#[test]
fn contract_package_reads_operation_contract_requirement_records() {
    for name in ["CanInc", "Inc"] {
        for (backend, cause) in [
            (None, "ambiguous-backend"),
            (Some("contract-checker"), "requires-bound"),
        ] {
            let (source, package) = contract_item_on_both_routes(name, backend);
            let (left, right) = (source.run.document(), package.run.document());
            let item = &right["items"][0];
            if backend.is_none() {
                assert_eq!(
                    item["request"]["candidates"]["backends"],
                    json!(["contract-checker", SMT]),
                    "{item}"
                );
            }
            assert_eq!(item["record"]["diagnostic"]["cause"], cause, "{item}");
            assert_eq!(item["record"], left["items"][0]["record"], "{item}");
            assert_eq!(package.run.exit, source.run.exit, "{right}");
            assert!(package.requests.is_empty(), "{right}");
        }
    }
}

/// A known gap (QSL-2934), so it carries no criterion tag: over a package, an
/// item naming a contract provider settles `unsupported-requested-capability`
/// and the provider is sent nothing, while the source route settles it
/// `proved`. FR-940-AC-37 asks for parity.
#[test]
fn contract_package_does_not_yet_send_a_named_item_to_its_provider() {
    for name in ["CanInc", "Inc"] {
        let (source, package) = contract_item_on_both_routes(name, Some(SMT));
        let (left, right) = (source.run.document(), package.run.document());
        let item = &right["items"][0];
        let diagnostic = &item["record"]["diagnostic"];
        assert_eq!(
            diagnostic["cause"], "unsupported-requested-capability",
            "{item}"
        );
        assert_eq!(diagnostic["detail"]["kind"], "operation-contract", "{item}");
        assert_eq!(left["items"][0]["record"]["result"], "proved", "{left}");
        assert!(package.requests.is_empty(), "{right}");
    }
}

/// Trace: FR-962-AC-1, FR-950-AC-1.
/// A matching external contract provider leaves two candidates after EN-1 is
/// excluded. Negotiation must report the ambiguity before requesting a form.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn contract_package_keeps_ambiguous_contract_candidates() {
    let (engine, seen) = spy_for(
        ProviderVerdict::Proved,
        filament_checked::model::capability::Capability::OperationContract,
    );
    let run = contract_package(
        "pkg-contract-ambiguous",
        &bounded(),
        json!([{"claim": "Inc", "kind": "operation-contract"}]),
        vec![engine],
    );
    let item = run.item(0);
    assert_eq!(
        item["request"]["candidates"]["backends"],
        json!(["contract-checker", SMT]),
        "{item}"
    );
    assert!(item.to_string().contains("ambiguous-backend"), "{item}");
    assert!(!run
        .document()
        .to_string()
        .contains("operation-contract requirement record"));
    assert!(seen.lock().expect("the provider log").is_empty());
}

/// Trace: FR-621-AC-1, FR-950-AC-2, FR-968-AC-3.
/// A value item and an operation-contract item can both be settled after their
/// records have been read from the same admitted package.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn contract_package_mixed_request_reads_records_before_provider_runs() {
    let (engine, seen) = spy(ProviderVerdict::Proved);
    let run = contract_package(
        "pkg-contract-mixed",
        &format!("{EVEN}{}", bounded()),
        json!([
            {"claim": "Even", "kind": "value-validity", "backend": SMT},
            {"claim": "Inc", "kind": "operation-contract"}
        ]),
        vec![engine],
    );
    assert_eq!(run.document()["items"].as_array().map(Vec::len), Some(2));
    assert!(!seen.lock().expect("the provider log").is_empty());
}

/// Trace: FR-962-AC-1, FR-940-AC-13.
/// EN-1's invariant/model tie reads the package's invariant form and keeps its
/// existing result, while a named external candidate proceeds through the
/// admitted operation-contract record.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn contract_package_keeps_the_native_invariant_tie() {
    let body = "invariant Safe using v on M::Counter at current { self.value <= 3 }\n";
    for backend in [None, Some("en-1"), Some("contract-checker")] {
        let mut item = json!({"claim": "Safe", "kind": "operation-contract"});
        if let Some(backend) = backend {
            item["backend"] = json!(backend);
        }
        let run = contract_package(
            &format!("pkg-contract-invariant-{}", backend.unwrap_or("default")),
            body,
            json!([item]),
            vec![],
        );
        if backend == Some("contract-checker") {
            assert_eq!(run.document()["items"].as_array().map(Vec::len), Some(1));
            assert!(!run
                .document()
                .to_string()
                .contains("operation-contract requirement record"));
        } else {
            assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
            assert_eq!(run.item(0)["record"]["backend"], "en-1");
        }
    }
}

/// Trace: FR-950-AC-1, FR-968-AC-2.
/// Name lookup and candidate failures keep their ordinary dispositions before
/// any operation-contract form is requested.
#[trace("TC-2410", "FR-940-AC-13")]
#[test]
fn contract_package_keeps_unknown_names_and_candidate_refusals() {
    for (name, backend, expected) in [
        ("Missing", SMT, "unknown-claim"),
        ("Inc", "fsl.absent", "unknown-backend"),
        ("Inc", SMT, "unsupported-requested-capability"),
    ] {
        // This provider advertises only value-validity: the named contract's
        // candidate set is empty, rather than a request for a missing record.
        let (engine, seen) = spy(ProviderVerdict::Proved);
        let run = contract_package(
            &format!("pkg-contract-precedence-{name}-{backend}"),
            &bounded(),
            json!([{"claim": name, "kind": "operation-contract", "backend": backend}]),
            vec![engine],
        );
        let document = run.document();
        assert_eq!(
            document["items"].as_array().map(Vec::len),
            Some(1),
            "{document}"
        );
        assert!(document.to_string().contains(expected), "{document}");
        assert!(
            !document
                .to_string()
                .contains("operation-contract requirement record"),
            "{document}"
        );
        assert!(seen.lock().expect("the provider log").is_empty());
    }
}

/// FSpec FR-290-AC-14 (TC-950), FR-335-AC-2: the package-route twin preserves
/// the source route's recorded unbounded extent and `requires_bound` result.
#[trace(
    "FSpec-TC-950",
    "FSpec-FR-290-AC-14",
    "TC-845",
    "FR-335-AC-2",
    "FR-281-AC-11"
)]
#[test]
fn unbounded_operation_contract_item_is_written_requires_bound() {
    use crate::analyze_cli_support::Fr290;
    use fsl_command::command::{self, AnalyzeRouteStage, CommandLimits, RunLimits};

    let run = |path: &std::path::Path, expect_runner: bool| {
        let mut stages = Vec::new();
        let result = command::with_analyze_execution(
            path,
            RunLimits::default(),
            &CommandLimits::analyze(),
            &mut Fr290,
            Vec::new(),
            &fsl_analyze::provider::ProviderOptions::default(),
            &filament_exact::Cancel::new(),
            |execution| {
                assert_eq!(
                    execution
                        .selection()
                        .providers()
                        .next()
                        .unwrap()
                        .id()
                        .as_str(),
                    "contract-checker"
                );
                execution.execute_observing_routes_and_phases(
                    &mut |receipt| stages.push(receipt.stage),
                    &|_| {},
                )
            },
        )
        .expect("admit selected unbounded operation contract");
        if expect_runner {
            assert_eq!(stages, [AnalyzeRouteStage::Attempted]);
        } else {
            assert!(stages
                .iter()
                .all(|stage| *stage == AnalyzeRouteStage::Attempted));
        }
        Run::from_analyze_result(result)
    };
    let ws = Workspace::new("contract-requires-bound-wire");
    let path = crate::analyze_cli_support::staying_counter_request(
        &ws,
        "",
        json!([{"claim": "Keeps", "kind": "operation-contract"}]),
    );
    let source = run(&path, true);
    // The package request is the source request with its program selected as a
    // package, so both name the same model, snapshot and items.
    let document: Json =
        serde_json::from_slice(&std::fs::read(&path).expect("the request")).expect("request JSON");
    let (members, _) = package_selection(&ws, &document["request"]);
    let package = run(
        &ws.write(
            "analyze-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
        false,
    );
    let item = source.item(0);
    let package_item = package.item(0);
    assert_eq!(package_item["request"]["extent"], item["request"]["extent"]);
    assert_eq!(package_item["category"], item["category"]);
    assert_eq!(package_item["record"], item["record"]);
    assert_eq!(
        item["request"]["extent"],
        json!({"classification": "unbounded", "finite_bound_available": true}),
        "{item}"
    );
    assert_eq!(item["category"], "unsupported", "{item}");
    let record = &item["record"];
    assert_eq!(record["backend"], "contract-checker", "{item}");
    assert_eq!(record["settled_by"], "disposition", "{item}");
    assert_eq!(record["result"], "unsupported", "{item}");
    assert_eq!(
        record["diagnostic"],
        json!({
            "code": "requires_bound",
            "cause": "requires-bound",
            "detail": {}
        }),
        "{item}"
    );
    let mut members: Vec<&str> = record
        .as_object()
        .expect("a record object")
        .keys()
        .map(String::as_str)
        .collect();
    members.sort_unstable();
    assert_eq!(
        members,
        ["backend", "diagnostic", "result", "settled_by"],
        "the checker's disposition keeps its backend without basis or certification: {item}"
    );
}

/// Both package-read routes retain exact source names for unbounded integer
/// parameters and fields.
#[trace("FR-104-AC-20", "FR-940-AC-28")]
#[test]
fn unbounded_operation_contract_names_match_package_parameter_and_field_domains() {
    for (
        claim,
        operation,
        condition,
        expected_name,
        unbounded_field,
        open_population,
        bound_population,
    ) in [
        (
            "BoundParam",
            "setTo",
            "0 <= n and n <= 10 and self.value <= 2",
            Some("n"),
            false,
            false,
            false,
        ),
        ("PopulationOnly", "inc", "true", None, false, true, false),
        (
            "PopulationAndField",
            "inc",
            "self.value >= 0",
            Some("M::Counter.value"),
            true,
            true,
            false,
        ),
        (
            "FieldOnly",
            "inc",
            "self.value >= 0",
            Some("M::Counter.value"),
            true,
            false,
            true,
        ),
        ("UnreadField", "inc", "true", None, true, true, false),
    ] {
        let ws = Workspace::new("contract-requires-bound-source-names");
        let mut model: Json =
            serde_json::from_slice(&crate::counter::document(true)).expect("counter model");
        if open_population {
            model["populations"][0]["extent"] = json!("open");
        }
        if unbounded_field {
            model["types"][1]["fields"][0]["typeRef"] = json!("ix://filament/native/Integer");
        }
        let bound = if bound_population {
            "bound CountersBound on M::counters [1]\n"
        } else {
            ""
        };
        let body =
            format!("{bound}pre {claim} using v on M::Counter::{operation} {{ {condition} }}\n");
        let model = serde_json::to_vec(&model).expect("counter model JSON");
        let path = request_over(
            &ws,
            &crate::counter::unit_text(&body),
            &model,
            &[counter_snapshot(&[("a", 0)])],
            json!({"items": [{"claim": claim, "kind": "operation-contract", "backend": "contract-checker"}]}),
        );
        let document: Json = serde_json::from_slice(&std::fs::read(&path).expect("request file"))
            .expect("request JSON");
        let source = analyze_with_providers(&path, vec![]);
        let (members, _) = package_selection(&ws, &document["request"]);
        let package = analyze_with_providers(
            &ws.write(
                "analyze-package.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
            vec![],
        );
        for run in [&source, &package] {
            let diagnostic = &run.item(0)["record"]["diagnostic"];
            if diagnostic["cause"] == "unbounded-extent" {
                assert_eq!(
                    diagnostic["detail"]["kind"],
                    "operation-contract",
                    "{}",
                    run.document()
                );
                if let Some(name) = expected_name {
                    assert_eq!(
                        diagnostic["detail"]["integer_bound"],
                        json!({"name": name, "suggested_type": "Int[lo, hi]"}),
                        "{}",
                        run.document()
                    );
                } else {
                    assert!(diagnostic["detail"].get("integer_bound").is_none());
                }
            } else {
                assert_eq!(diagnostic["cause"], "requires-bound", "{}", run.document());
                if let Some(name) = expected_name {
                    assert_eq!(
                        diagnostic["detail"],
                        json!({"name": name, "suggested_type": "Int[lo, hi]"}),
                        "{}",
                        run.document()
                    );
                } else {
                    assert_eq!(diagnostic["detail"], json!({}), "{}", run.document());
                }
            }
        }
        assert_eq!(
            package.item(0)["record"],
            source.item(0)["record"],
            "package keeps the source's named refusal"
        );
    }
}

/// FR-290-AC-20, FR-281-AC-24, FR-621-AC-18: a refuted
/// provider verdict carrying each closed unusable-counterexample reason in
/// turn settles `inconclusive`/`replay-parity` with no `counterexample` or
/// `replay`, exactly one item `diagnostics` entry spelling the reason, and
/// the document-level `diagnostics` unchanged; it validates against the
/// published schema.
#[trace("TC-774", "FR-290-AC-20")]
#[trace("TC-774", "FR-281-AC-24")]
#[trace("TC-774", "FR-621-AC-18")]
#[test]
fn each_unusable_provider_counterexample_reason_settles_replay_parity_with_one_item_diagnostic() {
    use fsl_analyze::provider::UnusableCounterexample as Reason;
    let schema: Json = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
    let compiled = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("the schema compiles");
    for (reason, spelling) in [
        (Reason::PackageGraphUnreadable, "package-graph-unreadable"),
        (Reason::NodeIdUnresolved, "node-id-unresolved"),
        (
            Reason::AssignmentNotClaimParameter,
            "assignment-not-claim-parameter",
        ),
        (
            Reason::ClaimParameterUnassigned,
            "claim-parameter-unassigned",
        ),
        (
            Reason::ParameterValueKindMismatch,
            "parameter-value-kind-mismatch",
        ),
    ] {
        let verdict = ProviderVerdict::RefutedUnusable { reason };
        let (source, package) = both("unusable-reason", THREE, &item("Three"), &verdict);
        let (left, right) = (source.run.document(), package.run.document());
        assert_eq!(right["items"], left["items"], "{spelling}: {right}");
        for outcome in [&source, &package] {
            let document = outcome.run.document();
            let item = &document["items"][0];
            assert_eq!(label(item), "inconclusive", "{spelling}: {item}");
            assert_eq!(item["record"]["cause"]["kind"], "replay-parity", "{item}");
            assert!(item.get("counterexample").is_none(), "{item}");
            assert!(item.get("replay").is_none(), "{item}");
            assert!(item["record"].get("diagnostic").is_none(), "{item}");
            assert_eq!(
                item["diagnostics"],
                json!([{"code": "invalid_result", "cause": "invalid-value", "reason": spelling}]),
                "{item}"
            );
            assert_eq!(document["diagnostics"], json!([]), "{document}");
            assert_eq!(outcome.requests.len(), 1, "the provider is asked once");
            assert!(compiled.is_valid(&document), "{spelling}: {document}");
            // The published schema declares the member and closes its entry:
            // an unknown reason, an extra member, a missing member, or a
            // second entry is rejected.
            let mutate = |edit: &dyn Fn(&mut Json)| {
                let mut mutated = document.clone();
                edit(&mut mutated["items"][0]["diagnostics"]);
                mutated
            };
            for (what, mutated) in [
                (
                    "unknown reason",
                    mutate(&|d| d[0]["reason"] = json!("provider said so")),
                ),
                ("extra member", mutate(&|d| d[0]["message"] = json!("text"))),
                (
                    "missing reason",
                    mutate(&|d| {
                        d[0].as_object_mut().unwrap().remove("reason");
                    }),
                ),
                ("wrong cause", mutate(&|d| d[0]["cause"] = json!("other"))),
                ("empty array", mutate(&|d| *d = json!([]))),
            ] {
                assert!(
                    !compiled.is_valid(&mutated),
                    "{spelling}: {what}: {mutated}"
                );
            }
        }
        assert_eq!(reason.as_str(), spelling);
        assert_eq!(Reason::from_spelling(spelling), Some(reason));
    }
}

/// FR-290-AC-20: mapped assignments still replay, and carry no item
/// `diagnostics` entry; a reproduced violation settles `refuted`.
#[trace("TC-774", "FR-290-AC-20")]
#[trace("TC-774", "FR-621-AC-18")]
#[test]
fn mapped_provider_assignments_keep_the_replay_path_and_write_no_item_diagnostic() {
    let verdict = ProviderVerdict::Refuted {
        counterexample: vec![integer(4)],
    };
    let item = assert_parity("unusable-control", THREE, &item("Three"), &verdict);
    assert_eq!(label(&item), "refuted", "{item}");
    assert!(item.get("diagnostics").is_none(), "{item}");
    let unreplayed = ProviderVerdict::Refuted {
        counterexample: vec![integer(3)],
    };
    let item = assert_parity("unusable-mapped", THREE, &self::item("Three"), &unreplayed);
    assert_eq!(label(&item), "inconclusive", "{item}");
    assert!(item.get("diagnostics").is_none(), "{item}");
}

/// FR-290-AC-20: several coexisting defects select the first reason in the
/// declared order, whatever order they are found in; a spelling outside the
/// closed set (a provider's own text) names no reason.
#[trace("TC-774", "FR-290-AC-20")]
#[test]
fn coexisting_defects_select_the_declared_priority_and_unknown_spellings_name_no_reason() {
    use fsl_analyze::provider::UnusableCounterexample as Reason;
    let pairs = [
        (
            Reason::PackageGraphUnreadable,
            Reason::NodeIdUnresolved,
            Reason::PackageGraphUnreadable,
        ),
        (
            Reason::NodeIdUnresolved,
            Reason::AssignmentNotClaimParameter,
            Reason::NodeIdUnresolved,
        ),
        (
            Reason::AssignmentNotClaimParameter,
            Reason::ClaimParameterUnassigned,
            Reason::AssignmentNotClaimParameter,
        ),
        (
            Reason::ClaimParameterUnassigned,
            Reason::ParameterValueKindMismatch,
            Reason::ClaimParameterUnassigned,
        ),
    ];
    for (high, low, expected) in pairs {
        assert_eq!(Reason::select([high, low]), Some(expected));
        assert_eq!(Reason::select([low, high]), Some(expected));
    }
    assert_eq!(Reason::select([]), None);
    for text in [
        "",
        "node-id-unresolved ",
        "Node-Id-Unresolved",
        "boom",
        "other",
    ] {
        assert_eq!(Reason::from_spelling(text), None, "{text:?}");
    }
}

// W holds this Codegen-dependent integration; restore with QSL-4148.
#[cfg(any())]
mod admitted_real_cg {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};

    use filament_contract_codegen as cg;
    use fsl_analyze::analyze::document::Negotiate;
    use fsl_analyze::provider::ProviderTarget;
    use fsl_command::command::{self, AnalyzeReadLimits, CommandLimits, RunLimits};

    const BACKEND: &str = "fsl.cg-counted-native";

    struct ValueCg {
        manifest: Vec<cg::BackendDescriptor>,
        calls: AtomicUsize,
    }

    impl Negotiate for ValueCg {
        fn negotiate(
            &mut self,
            item: &fsl_analyze::analyze::ClaimItem,
            candidates: &fsl_route::CandidateOutcome,
            _bounds: &filament_exact::Bounds,
            _storage: &filament_exact::StorageBudget,
            _cancel: &filament_exact::Cancel,
        ) -> Result<
            (
                fsl_route::routing::RouteDisposition,
                Option<fsl_analyze::analyze::DispositionDiagnostic>,
            ),
            filament_exact::Stop,
        > {
            assert_eq!(
                item.kind,
                filament_checked::model::capability::Capability::ValueValidity
            );
            assert!(
                item.form.is_none(),
                "this bridge covers the fixture's ordinary value form"
            );
            let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
                panic!("the declared fixture backend is registered")
            };
            let (extent, finite_bound_available) = match item.extent {
                fsl_route::request::ExtentClassification::Bounded => (cg::Mode::Bounded, false),
                fsl_route::request::ExtentClassification::Unbounded {
                    finite_bound_available,
                } => (cg::Mode::Unbounded, finite_bound_available),
            };
            let request = cg::RequestItem {
                kind: cg::RequestedKind::Known(cg::CapabilityKind::ValueValidity),
                extent: Some(cg::ExtentClassification {
                    extent,
                    finite_bound_available,
                    domains: Vec::new(),
                    bounds: Vec::new(),
                }),
                named_backend: set.requested_backend().map(|id| id.as_str().to_owned()),
                candidates: cg::Candidates::Set(
                    set.candidates()
                        .iter()
                        .map(|candidate| cg::Candidate {
                            identity: candidate.id().as_str().to_owned(),
                        })
                        .collect(),
                ),
                kani_form: None,
                requirements: cg::ItemRequirements::default(),
            };
            self.calls.fetch_add(1, Ordering::SeqCst);
            let chosen =
                cg::negotiate_item(&self.manifest, &request).expect("actual CG negotiation");
            let cg::RouteDisposition::Supported { backend } = chosen else {
                panic!("CG must support this admitted native value fixture: {chosen:?}")
            };
            let candidate = set
                .candidates()
                .iter()
                .find(|candidate| candidate.id().as_str() == backend)
                .expect("CG's chosen backend belongs to the actual native candidate set");
            (
                fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                None,
            )
        }
    }

    #[derive(Debug)]
    struct CountNative(Arc<AtomicUsize>);

    impl ExternalProvider for CountNative {
        fn settle(
            &self,
            request: &ProviderRequest<'_>,
            cancel: &filament_exact::Cancel,
            _output_admission: &mut fsl_foundation::budget::OutputAdmission,
        ) -> Result<
            Vec<fsl_analyze::provider::ProviderAnswer>,
            fsl_foundation::budget::OutputAdmissionFailure,
        > {
            Ok({
                use fsl_analyze::value_check::check_value_target;
                use fsl_analyze::value_check::ValueOutcome;
                self.0.fetch_add(1, Ordering::SeqCst);
                crate::provider_test_support::answers(
                    request,
                    request.targets().iter().map(|target| {
                        let ProviderTarget::Value(target) = target else {
                            panic!("native value target")
                        };
                        match check_value_target(
                            target,
                            std::num::NonZeroU64::new(1000).unwrap(),
                            &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                        )
                        .expect("the fixture has finite native parameter domains")
                        {
                            ValueOutcome::Proved { .. } => ProviderVerdict::Proved,
                            ValueOutcome::Refuted(found) => ProviderVerdict::Refuted {
                                counterexample: found
                                    .assignment()
                                    .iter()
                                    .map(|value| {
                                        value
                                            .checked_copy(fixture_bounds(), fixture_storage())
                                            .expect("the native assignment fits the fixture")
                                    })
                                    .collect(),
                            },
                            other => panic!(
                            "the real native checker must decide the bounded fixture: {other:?}"
                        ),
                        }
                    }),
                )
            })
        }
    }

    fn descriptor() -> fsl_route::BackendDescriptor {
        fsl_route::descriptor_from_manifest(
            fsl_route::Candidate::new(fsl_foundation::BackendId::new(BACKEND)),
            fsl_route::ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
            [
                (Some("value-validity"), Some("bounded")),
                (Some("value-validity"), Some("unbounded")),
            ],
            fsl_route::ManifestMembers {
                domains: Some(&["integer"]),
                fairness_kinds: None,
                evidence_kinds: None,
                memory_models: None,
                reductions: None,
            },
        )
        .expect("native linked value descriptor")
    }

    fn engine(descriptor: &fsl_route::BackendDescriptor, calls: &Arc<AtomicUsize>) -> Engine {
        Engine::external(
            descriptor.clone(),
            BackendTool::new("native-value-check", "1").unwrap(),
            Box::new(CountNative(Arc::clone(calls))),
        )
        .expect("actual linked provider registration")
    }

    fn cg_manifest(descriptor: &fsl_route::BackendDescriptor) -> cg::BackendDescriptor {
        assert_eq!(descriptor.origin(), fsl_route::ProviderOrigin::Linked);
        cg::BackendDescriptor {
            identity: descriptor.id().as_str().to_owned(),
            advertised: descriptor
                .advertises()
                .map(|(kind, mode)| {
                    assert_eq!(
                        kind,
                        filament_checked::model::capability::Capability::ValueValidity
                    );
                    (
                        cg::CapabilityKind::ValueValidity,
                        match mode {
                            Mode::Bounded => cg::Mode::Bounded,
                            Mode::Unbounded => cg::Mode::Unbounded,
                        },
                    )
                })
                .collect(),
            origin: cg::ProviderOrigin::Linked,
            domains: descriptor.domains().cloned(),
            bounds: descriptor.max_cases().map(|bound| {
                std::collections::BTreeMap::from([("max_cases".to_owned(), bound.get())])
            }),
            profile: cg::BackendProfile::default(),
        }
    }

    #[test]
    #[trace(
        "FR-620-AC-18",
        "FR-620-AC-19",
        "FR-620-AC-20",
        "FR-621-AC-33",
        "FR-621-AC-34",
        "FR-621-AC-36"
    )]
    fn actual_cg_negotiation_and_native_provider_preserve_source_and_package_typed_hits() {
        let ws = Workspace::new("admitted-real-cg");
        let items = json!([{"claim":"CgRefuted", "kind":"value-validity", "backend":BACKEND}]);
        let source = counter_request(
            &ws,
            "function CgRefuted using v(n: Int[0,3]): Boolean pure { n = 3 }\n",
            items.clone(),
        );
        let (packaged, _) = package_selection(&ws, &request_members(Some(items)));
        let package = ws.write(
            "cg-package.json",
            json!({"format":"native-analyze/1","request":packaged})
                .to_string()
                .as_bytes(),
        );
        let limits = AnalyzeReadLimits {
            bytes: 16_777_216,
            items: 4,
            replay_cases: 1000,
        };
        for path in [source, package] {
            let descriptor = descriptor();
            let negotiate = ValueCg {
                manifest: vec![cg_manifest(&descriptor)],
                calls: AtomicUsize::new(0),
            };
            let calls = Arc::new(AtomicUsize::new(0));
            let (fresh, bytes) = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &negotiate,
                vec![engine(&descriptor, &calls)],
                &fsl_analyze::provider::ProviderOptions::default(),
                &filament_exact::Cancel::new(),
                |execution| {
                    let selected = execution
                        .selection()
                        .providers()
                        .next()
                        .expect("one actual admitted provider");
                    assert!(std::ptr::eq(
                        selected,
                        execution
                            .selection()
                            .registry()
                            .descriptor(selected.id())
                            .unwrap()
                    ));
                    assert_eq!(selected.id().as_str(), BACKEND);
                    assert!(!execution
                        .canonical_request(limits.bytes)
                        .expect("actual admitted content")
                        .is_empty());
                    let (reader, compute) = execution.into_parts();
                    let (fresh, facts) =
                        compute.execute_with_facts().expect("real native dispatch");
                    assert_eq!(facts.origins, [Some(fsl_route::ProviderOrigin::Linked)]);
                    assert!(matches!(
                        facts.records[0].value(),
                        fsl_replay::TerminalValue::Refuted
                    ));
                    let bytes = reader
                        .encode(&fresh, limits)
                        .expect("authoritative persisted writer");
                    (fresh, bytes)
                },
            )
            .expect("ordinary source/package admission");
            assert_eq!(negotiate.calls.load(Ordering::SeqCst), 1);
            assert_eq!(calls.load(Ordering::SeqCst), 1);
            let stored = ws.write("cg-saved-result.json", &bytes);
            let bytes = std::fs::read(stored).expect("persisted bytes");
            let hit = command::with_analyze_execution(
                &path,
                RunLimits::default(),
                &CommandLimits::analyze(),
                &negotiate,
                vec![engine(&descriptor, &calls)],
                &fsl_analyze::provider::ProviderOptions::default(),
                &filament_exact::Cancel::new(),
                |execution| {
                    let (reader, compute) = execution.into_parts();
                    let value = reader
                        .read(&bytes, limits)
                        .expect("same native fresh-result authority");
                    compute
                        .finish(&reader, value)
                        .expect("original owner completes typed hit")
                },
            )
            .expect("hit repeats actual admission and CG selection");
            assert_eq!(
                negotiate.calls.load(Ordering::SeqCst),
                2,
                "one real negotiation per admitted invocation"
            );
            assert_eq!(
                calls.load(Ordering::SeqCst),
                1,
                "typed hit never invokes the provider"
            );
            assert_eq!(hit.value.as_value(), fresh.value.as_value());
            assert_eq!(hit.exit_code, fresh.exit_code);
            assert_eq!(hit.sources().len(), fresh.sources().len());
        }
    }
}
