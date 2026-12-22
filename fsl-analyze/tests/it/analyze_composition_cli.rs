// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1044 (and FSpec FR-348-AC-3, FR-348-AC-4): a `native-analyze/1` item
//! naming a checked `compose` declaration selects its composition, and the
//! composition's component-guarantee premises settle in the same request,
//! each over its own component's checked package.
//!
//! The components are the checked packages `test/part-a` and `test/part-b`,
//! supplied as request libraries, and the unit `test/system` imports them
//! over the Counter domain package. The registry is `Engines::fsl()`, which
//! registers no composition backend, so a composition under a routed rule
//! settles `unsupported` (FSpec FR-348-AC-4); a registered provider that
//! advertises `composition` is sent the item with its derived premises (FSpec
//! FR-348-AC-3). An `assume-guarantee` composition is settled by FSL's native
//! `fsl-composition` backend from its premise items and is never sent to a
//! provider. FSpec FR-348-AC-1 and AC-2 are not delivered here.
//!
//! The outcome document names a stage for the document only (`last_stage`),
//! so a per-item stage is asserted only through a request whose sole item
//! settles at it. Text mode is the external driver's rendering and is not
//! exercised here (FR-1044 "Current system behavior").

use fsl_semantics::check::capability_wire;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use std::path::PathBuf;

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, analyze_with_providers, assert_no_nested_node_ids, counter_snapshot, decoded_state,
    label, package_selection, package_selection_named, request_members, Workspace,
};
use crate::counter::{clause_text, document};

/// The clause `test/part-a` and, with `name` `Capped`, `test/part-b` declare.
const BOUNDED: &str = "always holds(c.value <= 3)";

/// The `rely` of `SysRely` and `SysAGRely`: `Capped` relies on `Bounded`.
const RELY: &str = "rely PB::Capped on PA::Bounded;";

const COMPONENTS: &str = "component PA from A using M; component PB from B using M; \
     guarantee PA::Bounded; guarantee PB::Capped; ";

/// `Fenced` and `Pings`, the extra clauses of `test/part-a`: a safety clause
/// conditional on fairness the compositions never supply, and a liveness
/// clause no composition declares a guarantee for.
const PART_A_EXTRA: &str = "temporal Fenced using t0 over (c: M::Counter) clock \"model-steps\" \
     on origin { fair weak each M::Counter::inc; always holds(c.value <= 3) }\n\
     temporal Pings using t0 over (c: M::Counter) clock \"model-steps\" \
     on origin { always eventually holds(c.value = 3) }\n";

/// `Done`, the extra liveness clause of `test/part-b`.
const PART_B_EXTRA: &str = "temporal Done using t0 over (c: M::Counter) clock \"model-steps\" \
     on origin { fair weak each M::Counter::inc; eventually holds(c.value = 3) }\n";

fn library(formula: &str, name: &str) -> String {
    let extra = if name == "Bounded" {
        PART_A_EXTRA
    } else {
        PART_B_EXTRA
    };
    crate::counter::unit_text(&format!("{}{extra}", clause_text(name, "", formula)))
}

fn program(body: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile m0 = \"filament.model.complete/v1\";\n\
         profile t0 = \"filament.temporal.infinite-trace/v1\";\n\
         import \"test/part-a\" as A;\n\
         import \"test/part-b\" as B;\n\
         model M = \"test/counter\";\n\
         function Noop using v(): Boolean pure {{ true }}\n{body}"
    )
}

fn compose(name: &str, rule: &str, members: &str) -> String {
    format!("compose {name} rule {rule} {{ {COMPONENTS}{members}}}\n")
}

/// The peers of a cycle: `RELY` and the reverse `rely`.
const MUTUAL: &str = "rely PB::Capped on PA::Bounded; rely PA::Bounded on PB::Capped;";

/// The declarations of `test/system`.
fn system() -> String {
    format!(
        "{}{}{}{}{}{}{}{}{}{}{}{}{}{}{}",
        clause_text("Local", "", BOUNDED),
        compose("Sys", "interface", ""),
        compose("SysPR", "protocol-refinement", ""),
        compose("SysRT", "refinement-transfer", ""),
        compose("SysAG", "assume-guarantee", ""),
        compose("SysRely", "interface", RELY),
        compose("SysAGRely", "assume-guarantee", RELY),
        compose("SysCycle", "interface", MUTUAL),
        compose("SysCyclePR", "protocol-refinement", MUTUAL),
        compose("SysCycleRT", "refinement-transfer", MUTUAL),
        compose("SysCycleAG", "assume-guarantee", MUTUAL),
        // `PA::Bounded` is no declared guarantee, so the peer interface is
        // absent.
        "compose SysAbsent rule assume-guarantee { component PA from A using M; \
         component PB from B using M; guarantee PB::Capped; rely PB::Capped on PA::Bounded; }\n",
        // `SysAbsent`'s body under `interface`, a provider's to settle.
        "compose SysAbsentIf rule interface { component PA from A using M; \
         component PB from B using M; guarantee PB::Capped; rely PB::Capped on PA::Bounded; }\n",
        // `Fenced` (slot 3) needs fairness nothing supplies, so it is `weaker`;
        // `Pings` (slot 4) is no declared guarantee, so it is `absent`, and
        // the reason-major order names it though it is the higher slot.
        "compose SysMixed rule interface { component PA from A using M; \
         component PB from B using M; guarantee PB::Done; guarantee PA::Bounded; \
         guarantee PA::Fenced; rely PB::Done on PA::Fenced; depends PB::Done on PA::Pings; }\n",
        // The peer interfaces of `SysMixed`, as premises whose keys name them.
        "compose SysPeers rule interface { component PA from A using M; \
         component PB from B using M; guarantee PA::Fenced; guarantee PA::Pings; }\n",
    )
}

/// A request over `body` with the component `Capped` clause `capped`, and
/// `items` (none for the default items).
fn request_for(ws: &Workspace, body: &str, capped: &str, items: Option<Value>) -> PathBuf {
    ws.write("part-a.fsl", library(BOUNDED, "Bounded").as_bytes());
    ws.write("part-b.fsl", library(capped, "Capped").as_bytes());
    ws.write("program.fsl", program(body).as_bytes());
    ws.write("model.json", &document(false));
    ws.write("start.json", &counter_snapshot(&[("a", 0)]));
    let mut request = request_members(items);
    request["invocation"] = caller_invocation();
    let member = |identity: &str, file: &str| {
        json!({"identity": identity, "source": {"file": file, "authority": "test",
            "identity": file, "document": "Component", "formal_revision": 1}})
    };
    request["libraries"] = json!([
        member("test/part-a", "part-a.fsl"),
        member("test/part-b", "part-b.fsl")
    ]);
    let document = json!({"format": "native-analyze/1", "request": request});
    ws.write("analyze.json", document.to_string().as_bytes())
}

/// A valid source and product invocation identity for requests that can emit
/// a function-target replay (FR-620-AC-17).
fn caller_invocation() -> Value {
    json!({
        "authority": "test",
        "identity": "analyze",
        "revision_namespace": "test",
        "revision": "1"
    })
}

fn request(ws: &Workspace, body: &str, items: Value) -> PathBuf {
    request_for(ws, body, BOUNDED, Some(items))
}

fn composition(name: &str) -> Value {
    json!({"claim": name, "kind": "composition"})
}

/// The item's `record` diagnostic `cause`.
fn cause(item: &Value) -> &str {
    item["record"]["diagnostic"]["cause"]
        .as_str()
        .unwrap_or_else(|| panic!("a diagnostic cause in {item}"))
}

/// Asserts `item` is a composition settled `unsupported` by disposition,
/// naming kind `composition`, and returns its `request` member, when it has
/// one.
fn assert_unsupported_composition(item: &Value) {
    assert_eq!(label(item), "unsupported", "{item}");
    assert_eq!(item["record"]["settled_by"], "disposition", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "unsupported_projection",
        "{item}"
    );
    assert_eq!(cause(item), "unsupported-requested-capability", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["kind"], "composition",
        "{item}"
    );
    assert!(item["record"]["backend"].is_null(), "{item}");
}

/// The roles of an item's `request.premises`.
fn roles(item: &Value) -> Vec<&str> {
    item["request"]["premises"]
        .as_array()
        .unwrap_or_else(|| panic!("premises in {item}"))
        .iter()
        .map(|premise| premise["role"].as_str().expect("a role"))
        .collect()
}

/// A routed composition item: the derived slot list, no candidates, and an
/// `unsupported` disposition.
fn assert_routed(item: &Value) {
    assert_unsupported_composition(item);
    assert_eq!(roles(item), ["component-guarantee"; 2], "{item}");
    assert_eq!(
        item["request"]["candidates"],
        json!({"type": "set", "backends": []}),
        "{item}"
    );
}

/// FR-1044-AC-1: a routed composition settles `unsupported`, its premise
/// items `proved` by EN-1, each over its own component, and the composition
/// is not `proved`.
#[trace("FR-1044-AC-1")]
#[trace("FSpec-FR-348-AC-4")]
#[test]
fn a_routed_composition_is_unsupported_beside_its_proved_premises() {
    let ws = Workspace::new("compose-ac1");
    let run = analyze(&request(&ws, &system(), json!([composition("Sys")])));
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 3, "{document}");
    assert_routed(&items[0]);
    assert_eq!(items[0]["request"]["kind"], "composition", "{document}");
    assert_eq!(
        items[0]["request"]["assumptions"],
        json!([[], []]),
        "{document}"
    );
    for (slot, (premise, name)) in [(1, "Bounded"), (2, "Capped")].into_iter().enumerate() {
        let item = &items[premise];
        assert_eq!(item["claim_name"], name, "{document}");
        assert_eq!(label(item), "proved", "{document}");
        assert_eq!(item["record"]["backend"], "en-1", "{document}");
        // The composition names the premise by the slot key of the clause
        // the premise item checks.
        let key = &items[0]["request"]["premises"][slot]["key"];
        assert_eq!(key["kind"], "temporal-satisfaction", "{document}");
        // The composition holds its premise node in the component graph while
        // the item request carries the expanded structural node key. Compare
        // their structural identities, which are the same claim even though
        // the two wire encodings differ.
        let component_package = key["claim"]["node"]["package"]
            .as_str()
            .expect("the held premise names its component package");
        let component_file = match component_package {
            "test/part-a" => "part-a.fsl",
            "test/part-b" => "part-b.fsl",
            other => panic!("unexpected premise component package {other}"),
        };
        let mut component_request = request_members(None);
        component_request["program"]["source"] = json!({
            "file": component_file,
            "authority": "test",
            "identity": component_file,
            "document": "Component",
            "formal_revision": 1
        });
        // The package helper writes to the workspace's fixed `handoff`
        // directory, and compile correctly refuses to overwrite it. The
        // previous iteration's bytes and graph have already been consumed.
        if ws.path("handoff").exists() {
            std::fs::remove_dir_all(ws.path("handoff"))
                .expect("the previous component handoff is removed");
        }
        let (_, component_bytes) =
            package_selection_named(&ws, &component_request, component_package);
        let graph = fsl_package::wire_id::WireGraph::read_package_bytes_bounded(
            &component_bytes,
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the component package graph is valid");
        let held_identity = graph
            .structural_value_bounded(
                &key["claim"]["node"],
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("the held premise node resolves in its component graph");
        assert_eq!(
            held_identity, item["request"]["claim"]["node"],
            "the held key and premise request name the same structural claim: {document}"
        );
    }
    assert_eq!(run.exit, 21, "{document}");
}

/// FSpec FR-348-AC-4: the production registry advertises no composition
/// backend, so the item's candidates are empty before any negotiation.
#[trace("FSpec-FR-348-AC-4")]
#[test]
fn the_production_registry_has_no_composition_candidate() {
    let mut registry = fsl_route::Registry::new();
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the FSL engines register");
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a descriptor registers");
    }
    assert!(matches!(
        registry.candidates(filament_checked::model::capability::Capability::Composition, None),
        fsl_route::CandidateOutcome::Candidates(set) if set.candidates().is_empty()
    ));
}

const PROVIDER: &str = "fsl.test-composition-provider";

type Seen = std::sync::Arc<std::sync::Mutex<Vec<Value>>>;

use fsl_analyze::provider::{ProviderRequest, ProviderTarget, ProviderVerdict};
use fsl_replay::planner::{InterfaceMismatch, MismatchReason};

/// How a recording provider answers the items of one request.
type AnswerProvider =
    dyn Fn(&ProviderRequest<'_>) -> Vec<fsl_analyze::provider::ProviderAnswer> + Send + Sync;

struct Answer(Box<AnswerProvider>);

impl std::fmt::Debug for Answer {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("Answer")
    }
}

/// Every item answered with `verdict`.
fn fixed(verdict: ProviderVerdict) -> Answer {
    Answer(Box::new(move |request| {
        request
            .items()
            .iter()
            .map(|item| {
                fsl_analyze::provider::ProviderAnswer::new(
                    item.index(),
                    item.kind(),
                    crate::provider_test_support::copy_verdict(&verdict),
                )
                .expect("a test request index is an FR-331-safe count")
            })
            .collect()
    }))
}

/// A registered composition provider outside FSL that records every request
/// it is sent as serialized and answers it as `Answer` says. It proves
/// nothing of its own: the verdict is the external provider's claim.
#[derive(Debug)]
struct Recording(Seen, Answer);

impl fsl_analyze::provider::ExternalProvider for Recording {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            self.0
                .lock()
                .expect("the record lock")
                .push(serde_json::to_value(request).expect("the request serializes"));
            (self.1 .0)(request)
        })
    }
}

/// The provider process that advertises `composition` and publishes the
/// option `profile`, which an item sends only to a backend it names
/// (FR-967).
fn composition_provider(seen: &Seen, answer: Answer) -> fsl_analyze::analyze::Engine {
    composition_provider_of(
        seen,
        answer,
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
    )
}

/// [`composition_provider`] registered with `origin`.
fn composition_provider_of(
    seen: &Seen,
    answer: Answer,
    origin: fsl_route::ProviderOrigin,
    party: fsl_route::ProviderParty,
) -> fsl_analyze::analyze::Engine {
    use filament_checked::model::capability::Capability;
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(PROVIDER)),
        origin,
        party,
        vec![(
            Some(capability_wire(Capability::Composition)),
            Some(fsl_route::Mode::Unbounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: None,
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor advertises composition")
    .with_options([("profile".to_owned(), "p0".to_owned())]);
    fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("test-composition", "1").expect("a tool"),
        Box::new(Recording(std::sync::Arc::clone(seen), answer)),
    )
    .expect("a composition process provider registers (FR-635)")
}

/// The composition `name` selected by the provider backend, with the
/// provider's option.
fn provided(name: &str) -> Value {
    json!({"claim": name, "kind": "composition", "backend": PROVIDER,
        "options": {"profile": "p1"}})
}

/// The document of `items` over `Capped` clause `capped`, the provider
/// answering `verdict` to each composition, and every request it was sent.
fn through_provider(
    dir: &str,
    capped: &str,
    items: Value,
    verdict: fsl_analyze::provider::ProviderVerdict,
) -> (crate::analyze_cli_support::Run, Vec<Value>) {
    through_answer(dir, capped, items, fixed(verdict))
}

/// [`through_provider`] with the provider answering as `answer` says.
fn through_answer(
    dir: &str,
    capped: &str,
    items: Value,
    answer: Answer,
) -> (crate::analyze_cli_support::Run, Vec<Value>) {
    let ws = Workspace::new(dir);
    let path = request_for(&ws, &system(), capped, Some(items));
    let seen = Seen::default();
    let run = analyze_with_providers(&path, vec![composition_provider(&seen, answer)]);
    let sent = seen.lock().expect("the record lock").clone();
    (run, sent)
}

/// FSpec FR-348-AC-3: a registered composition-capable provider is
/// negotiated the routed item and receives it with its derived premise slot
/// keys and its options; its `unknown` verdict settles `inconclusive`
/// `solver-inconclusive`, never `proved`, and the components still settle by
/// their own engine.
#[trace("FSpec-FR-348-AC-3")]
#[test]
fn a_registered_provider_receives_the_composition_with_its_premises() {
    let (run, sent) = through_provider(
        "compose-provider",
        BOUNDED,
        json!([provided("Sys")]),
        fsl_analyze::provider::ProviderVerdict::Unknown,
    );
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(label(&items[0]), "inconclusive", "{document}");
    assert_eq!(
        items[0]["record"]["cause"]["kind"], "solver-inconclusive",
        "{document}"
    );
    assert_eq!(items[0]["record"]["backend"], PROVIDER, "{document}");
    assert_eq!(
        items[0]["request"]["candidates"],
        json!({"type": "set", "backends": [PROVIDER]}),
        "{document}"
    );
    assert_eq!(label(&items[1]), "proved", "{document}");
    assert_eq!(label(&items[2]), "proved", "{document}");
    assert_eq!(sent.len(), 1, "one request to the one provider");
    let sent_items = sent[0]["items"].as_array().expect("sent items");
    assert_eq!(sent_items.len(), 1, "only the composition is sent");
    assert_eq!(sent_items[0]["kind"], "composition");
    assert_eq!(sent_items[0]["request_index"], 0);
    assert_eq!(
        sent_items[0]["premises"], items[0]["request"]["premises"],
        "the derived slot keys reach the provider"
    );
    assert_eq!(sent_items[0]["options"], json!({"profile": "p1"}));
    assert_eq!(items[0]["request"]["options"], json!({"profile": "p1"}));
    assert_eq!(sent_items[0]["candidates"]["backends"], json!([PROVIDER]));
}

/// FR-1044 "Behavior": a provider's `proved` stands, with FR-635's
/// certification of a plugin, when every component guarantee of the
/// composition settled `proved` in the same request.
#[trace("FSpec-FR-348-AC-3")]
#[test]
fn a_provider_proof_stands_when_every_component_guarantee_is_proved() {
    let (run, _) = through_provider(
        "compose-provider-proved",
        BOUNDED,
        json!([provided("Sys")]),
        fsl_analyze::provider::ProviderVerdict::Proved,
    );
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(label(&items[0]), "proved", "{document}");
    assert_eq!(items[0]["record"]["backend"], PROVIDER, "{document}");
    assert_eq!(items[0]["record"]["certification"], "trusted", "{document}");
    assert_eq!(label(&items[1]), "proved", "{document}");
    assert_eq!(label(&items[2]), "proved", "{document}");
    assert_eq!(run.exit, 0, "{document}");
}

/// Asserts `item` is a composition the provider proved, which FSL did not
/// confirm: `inconclusive` `provider-answer-unconfirmed` naming `premise`,
/// and the provider as the backend, with no certification.
fn assert_proof_not_accepted(item: &Value, premise: u64) {
    assert_eq!(label(item), "inconclusive", "{item}");
    assert_eq!(
        item["record"]["cause"]["kind"], "provider-answer-unconfirmed",
        "{item}"
    );
    assert_eq!(item["record"]["cause"]["premise"], premise, "{item}");
    assert_eq!(item["record"]["backend"], PROVIDER, "{item}");
    assert!(item["record"]["certification"].is_null(), "{item}");
}

/// FR-1044 "Behavior" (the provider proof gate): a provider's `proved` for a composition whose component
/// guarantee `refuted` is not accepted.
#[test]
fn a_provider_proof_is_refused_over_a_refuted_component_guarantee() {
    let (run, sent) = through_provider(
        "compose-provider-refuted",
        "always holds(c.value <= 2)",
        json!([provided("Sys")]),
        fsl_analyze::provider::ProviderVerdict::Proved,
    );
    let document = run.document();
    assert_eq!(sent.len(), 1, "the provider answered: {document}");
    assert_proof_not_accepted(&document["items"][0], 1);
    assert_eq!(label(&document["items"][1]), "proved", "{document}");
    assert_eq!(label(&document["items"][2]), "refuted", "{document}");
}

/// FR-1044-AC-8, FR-621-AC-17: `Sys` through the provider and the native
/// `SysAGRely` share one `Capped` item, run under the empty assumption set;
/// `SysAGRely`'s assumed slot is filled by it with no assumption used, and
/// the provider is sent `Sys` alone.
#[trace("TC-3154", "FR-621-AC-17", "FR-1044-AC-8", "TC-3307")]
#[test]
fn an_unassumed_proof_does_not_discharge_an_assumed_guarantee() {
    let (run, sent) = through_provider(
        "compose-provider-peers",
        BOUNDED,
        json!([provided("Sys"), composition("SysAGRely")]),
        ProviderVerdict::Proved,
    );
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 4, "one shared premise item each: {document}");
    assert_eq!(
        sent_items(&sent).len(),
        1,
        "only `Sys` reaches the provider"
    );
    assert_eq!(label(&items[0]), "proved", "{document}");
    assert_eq!(items[0]["record"]["backend"], PROVIDER, "{document}");
    assert_native_proved(&items[1]);
    assert_eq!(items[3]["claim_name"], "Capped", "{document}");
    assert_eq!(label(&items[3]), "proved", "{document}");
    let capped = discharge_entry(&items[1], 1);
    assert_eq!(capped["premise"]["request_index"], 3, "{document}");
    assert_eq!(capped["assumptions"], json!([0]), "{document}");
    assert_eq!(capped["assumptions_used"], json!([]), "{document}");
    // FR-621-AC-17: a premise item over a dependency names it in `package`
    // and holds its node ids against that dependency's graph; the composition
    // items over the request's own package carry no such member.
    assert!(items[2]["package"].is_string(), "{document}");
    assert!(items[3]["package"].is_string(), "{document}");
    assert_no_nested_node_ids(&items[2]);
    assert_no_nested_node_ids(&items[3]);
    assert!(items[0].get("package").is_none(), "{document}");
    assert!(items[1].get("package").is_none(), "{document}");
    assert_eq!(run.exit, 0, "{document}");
}

/// FSpec FR-290 "Replay context": a provider's `refuted` for a composition,
/// which has no replay, settles `inconclusive` `replay-refused`.
#[test]
fn a_provider_refutation_of_a_composition_is_not_replayable() {
    let (run, _) = through_provider(
        "compose-provider-refutes",
        BOUNDED,
        json!([provided("Sys")]),
        fsl_analyze::provider::ProviderVerdict::Refuted {
            counterexample: Vec::new(),
        },
    );
    let item = &run.document()["items"][0];
    assert_eq!(label(item), "inconclusive", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "replay-refused", "{item}");
    assert_eq!(
        item["record"]["cause"]["code"], "unknown_required_feature",
        "{item}"
    );
}

/// The discharge entry of `item` for `slot`.
fn discharge_entry(item: &Value, slot: usize) -> &Value {
    item["discharge"]["discharges"]
        .as_array()
        .unwrap_or_else(|| panic!("a discharge in {item}"))
        .iter()
        .find(|entry| entry["slot"] == slot)
        .unwrap_or_else(|| panic!("a discharge entry for slot {slot} in {item}"))
}

/// Asserts `item` is a composition the native backend proved: `settled_by`
/// `result`, backend `fsl-composition`, `uncertified`, no proof basis and
/// no candidates, with a `discharge` member.
fn assert_native_proved(item: &Value) {
    assert_eq!(label(item), "proved", "{item}");
    assert_eq!(item["record"]["settled_by"], "result", "{item}");
    assert_eq!(item["record"]["backend"], "fsl-composition", "{item}");
    assert_eq!(item["record"]["certification"], "uncertified", "{item}");
    assert!(item["record"].get("basis").is_none(), "{item}");
    assert!(item["record"].get("discharge").is_none(), "{item}");
    assert!(item["request"].get("candidates").is_none(), "{item}");
    assert_eq!(item["discharge"]["rule"], "assume-guarantee", "{item}");
    assert!(item.get("conditional_on").is_none(), "{item}");
}

/// FR-1044-AC-2: `SysPR` and `SysRT` write AC-1's routed items; `SysAG` is
/// settled by the native backend `proved` after both premise items, each run
/// by EN-1.
#[trace("FR-1044-AC-2", "TC-3307")]
#[test]
fn every_rule_settles_as_one_routed_item() {
    let ws = Workspace::new("compose-ac2");
    for name in ["SysPR", "SysRT", "SysAG"] {
        let run = analyze(&request(&ws, &system(), json!([composition(name)])));
        let document = run.document();
        let items = document["items"].as_array().expect("items");
        assert_eq!(items.len(), 3, "{document}");
        assert_eq!(items[0]["claim_name"], name, "{document}");
        assert_eq!(items[0]["request"]["kind"], "composition");
        assert_eq!(
            items[0]["request"]["assumptions"],
            json!([[], []]),
            "{document}"
        );
        for (index, premise) in [(1, "Bounded"), (2, "Capped")] {
            assert_eq!(items[index]["claim_name"], premise, "{document}");
            assert_eq!(label(&items[index]), "proved", "{document}");
            assert_eq!(items[index]["record"]["backend"], "en-1", "{document}");
        }
        if name == "SysAG" {
            assert_native_proved(&items[0]);
            assert_eq!(document["last_stage"], "S6c", "{document}");
            assert_eq!(run.exit, 0, "{document}");
        } else {
            assert_routed(&items[0]);
            assert_eq!(run.exit, 21, "{document}");
        }
    }
}

/// `items` without each native item's `discharge.run`, the digest of the
/// request document a run read, which differs between two requests that
/// state the same items differently.
fn without_run(items: &Value) -> Value {
    let mut items = items.clone();
    for item in items.as_array_mut().expect("items") {
        if let Some(discharge) = item.get_mut("discharge").and_then(Value::as_object_mut) {
            assert!(discharge.remove("run").is_some(), "a run digest");
        }
    }
    items
}

/// FR-1044-AC-3: each selector settles by its own rule, and the request's
/// other items still run.
#[trace("FR-1044-AC-3")]
#[test]
fn each_selector_settles_by_its_own_rule() {
    let ws = Workspace::new("compose-ac3");
    let run = analyze(&request(
        &ws,
        &system(),
        json!([
            composition("Sys"),
            composition("Missing"),
            composition("Local"),
            {"claim": "Sys", "kind": "temporal-satisfaction"},
            {"claim": "Sys"},
            {"claim": "SysAG", "kind": "temporal-satisfaction"},
        ]),
    ));
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_unsupported_composition(&items[0]);
    assert_eq!(cause(&items[1]), "unknown-claim", "{document}");
    assert_eq!(
        items[1]["record"]["diagnostic"]["detail"]["name"],
        "Missing"
    );
    let inapplicable = |item: &Value, index: u64, capability: &str, family: Option<&str>| {
        assert_eq!(cause(item), "inapplicable-kind", "{item}");
        let detail = &item["record"]["diagnostic"]["detail"];
        assert_eq!(detail["request_index"], index, "{item}");
        assert_eq!(detail["capability"], capability, "{item}");
        match family {
            Some(family) => assert_eq!(detail["family"], family, "{item}"),
            None => assert!(detail["family"].is_null(), "{item}"),
        }
    };
    inapplicable(&items[2], 2, "composition", Some("temporal-trace"));
    inapplicable(&items[3], 3, "temporal-satisfaction", Some("protocol"));
    assert_eq!(cause(&items[4]), "absent-kind", "{document}");
    inapplicable(&items[5], 5, "temporal-satisfaction", Some("protocol"));
    assert_eq!(run.exit, 20, "{document}");
}

/// The members of every object of `value`, written in reverse of the order
/// serde_json writes them: the raw text of a caller that permutes members.
fn permuted(value: &Value) -> String {
    match value {
        Value::Object(members) => {
            let members: Vec<String> = members
                .iter()
                .rev()
                .map(|(name, member)| {
                    format!("{}:{}", Value::from(name.as_str()), permuted(member))
                })
                .collect();
            format!("{{{}}}", members.join(","))
        }
        Value::Array(entries) => {
            let entries: Vec<String> = entries.iter().map(permuted).collect();
            format!("[{}]", entries.join(","))
        }
        other => other.to_string(),
    }
}

/// The request of `items` where each item's `premises` member holds the raw
/// text `premises` in place of the placeholder string.
fn request_with_raw_premises(ws: &Workspace, name: &str, premises: &str) -> PathBuf {
    let items = json!([{"claim": name, "kind": "composition", "premises": "@premises@"}]);
    let path = request(ws, &system(), items);
    let text = std::fs::read_to_string(&path).expect("the request reads");
    assert!(
        text.contains("\"@premises@\""),
        "the placeholder is written"
    );
    std::fs::write(&path, text.replace("\"@premises@\"", premises))
        .expect("the request is rewritten");
    path
}

fn with_premises(name: &str, premises: &Value) -> Value {
    json!({"claim": name, "kind": "composition", "premises": premises})
}

/// The refusal document of a whole-request refusal: its category, its code
/// and the member its message names, as `member: reason`.
fn assert_request_refusal(run: &crate::analyze_cli_support::Run, pointer: &str) {
    let document = run.document();
    assert_eq!(run.exit, 20, "{document}");
    assert_eq!(document["category"], "refusal", "{document}");
    assert_eq!(document["items"], json!([]), "{document}");
    assert_eq!(
        document["diagnostics"][0]["code"], "invalid-request",
        "{document}"
    );
    let message = document["diagnostics"][0]["message"]
        .as_str()
        .expect("a diagnostic message");
    assert!(
        message.starts_with(&format!("invalid analyze request member {pointer}:")),
        "the member is exactly {pointer}: {message}"
    );
}

/// FR-1044-AC-4: a caller may only restate the derived slot list; a
/// mistyped member refuses the request at its exact pointer, a different
/// list refuses the item, and unrelated claim lookup retains its own refusal.
#[trace("FR-1044-AC-4", "FR-636-AC-11")]
#[test]
fn a_caller_may_only_restate_the_derived_premise_keys() {
    let ws = Workspace::new("compose-ac4");
    let derived = analyze(&request(&ws, &system(), json!([composition("Sys")]))).item(0);
    let listed = derived["request"]["premises"].clone();
    // (a) the derived list, every object's members written in reverse order
    // in the raw request, is the item without it.
    let raw = permuted(&listed);
    assert!(
        raw.starts_with("[{\"role\":"),
        "the members are permuted in the raw text: {raw}"
    );
    for name in ["Sys", "SysAG"] {
        let plain = analyze(&request(&ws, &system(), json!([composition(name)])));
        let path = request_with_raw_premises(&ws, name, &raw);
        assert!(std::fs::read_to_string(&path)
            .expect("reads")
            .contains(&raw));
        let run = analyze(&path);
        let (plain, run) = (plain.document(), run.document());
        assert_eq!(
            without_run(&plain["items"]),
            without_run(&run["items"]),
            "{name}"
        );
    }
    // (b) a slot removed, two swapped or one relabelled refuses that item,
    // before any premise item, and the sibling still runs.
    let slots = listed.as_array().expect("the list").clone();
    let mut relabelled = slots.clone();
    relabelled[1]["role"] = json!("rely");
    // A swapped list puts a key of another component's package at slot 0, which
    // FSpec FR-322 "Scope" refuses at that key.
    let variants = [
        (json!([slots[0]]), "/items/0/premises"),
        (json!([slots[1], slots[0]]), "/items/0/premises/0/key"),
        (Value::Array(relabelled), "/items/0/premises"),
    ];
    for name in ["Sys", "SysAG"] {
        for (premises, pointer) in &variants {
            let run = analyze(&request(
                &ws,
                &system(),
                json!([with_premises(name, premises), {"claim": "Local"}]),
            ));
            let document = run.document();
            let items = document["items"].as_array().expect("items");
            assert_eq!(items.len(), 2, "no premise item: {document}");
            assert_eq!(items[0]["category"], "refusal", "{document}");
            assert_eq!(
                items[0]["record"]["diagnostic"]["code"], "invalid_runtime_input",
                "{document}"
            );
            assert_eq!(cause(&items[0]), "invalid-value", "{document}");
            assert_eq!(
                items[0]["record"]["diagnostic"]["detail"]["pointer"], *pointer,
                "{document}"
            );
            assert_eq!(
                items[0]["record"]["settled_by"], "disposition",
                "{document}"
            );
            assert_eq!(label(&items[1]), "proved", "{document}");
            assert_eq!(run.exit, 20, "{document}");
            // Alone, the refused item is the only one settled, at `S4`.
            let alone = analyze(&request(
                &ws,
                &system(),
                json!([with_premises(name, premises)]),
            ));
            assert_eq!(alone.document()["last_stage"], "S4", "{name}: {premises}");
        }
    }
    // (c) a mistyped member refuses the whole request at its exact pointer.
    for (premises, pointer) in [
        (json!({}), "/items/0/premises"),
        (json!([1]), "/items/0/premises/0"),
        (
            json!([{"role": "nope", "key": {}}]),
            "/items/0/premises/0/role",
        ),
    ] {
        let run = analyze(&request(
            &ws,
            &system(),
            json!([with_premises("Sys", &premises)]),
        ));
        assert_request_refusal(&run, pointer);
    }
    // (f) a caller's `assumptions` is an unknown member of the closed item.
    for name in ["Sys", "SysAG"] {
        let run = analyze(&request(
            &ws,
            &system(),
            json!([{"claim": name, "kind": "composition", "assumptions": [[], []]}]),
        ));
        let document = run.document();
        assert_eq!(run.exit, 20, "{document}");
        assert_eq!(document["items"], json!([]), "{document}");
        assert_eq!(
            document["diagnostics"][0]["code"], "invalid-request",
            "{document}"
        );
        assert!(
            document["diagnostics"][0]["message"]
                .as_str()
                .is_some_and(|message| message.contains("assumptions")),
            "{document}"
        );
    }
    // (d) a name that is no composition keeps its own refusal, with no
    // premise item.
    let run = analyze(&request(
        &ws,
        &system(),
        json!([
            with_premises("Missing", &json!([])),
            with_premises("Local", &json!([]))
        ]),
    ));
    let document = run.document();
    assert_eq!(cause(&document["items"][0]), "unknown-claim", "{document}");
    assert_eq!(
        cause(&document["items"][1]),
        "inapplicable-kind",
        "{document}"
    );
    assert_eq!(document["items"].as_array().map(Vec::len), Some(2));
}

/// Realizability's string options remain independent of composition arrays.
#[trace("FR-636-AC-11")]
#[test]
fn a_realizability_item_uses_string_options() {
    let item = crate::protocol_item_bounds::realizability(
        json!({"profile": "bounded-static", "max_depth": 16, "max_history": 16}),
    );
    assert!(item.get("premises").is_none(), "{item}");
    assert_eq!(
        item["options"],
        json!({"role_knowledge": "[]", "environment": "[]"})
    );
    let run = crate::protocol_item_bounds::run_items("compose-ac4e", vec![item]);
    assert_eq!(run.exit, 0, "{}", run.document());
    assert_eq!(label(&run.item(0)), "proved", "{}", run.item(0));
}

/// FR-1044-AC-5: `interface` derives no assumption set, so its `rely` slot
/// writes no item and both guarantees run as the clauses they are.
#[trace("FR-1044-AC-5", "FR-530-AC-10")]
#[test]
fn an_interface_composition_derives_no_assumption_set() {
    let ws = Workspace::new("compose-ac5-interface");
    let run = analyze(&request(&ws, &system(), json!([composition("SysRely")])));
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 3, "no item for the rely slot: {document}");
    assert_eq!(roles(&items[0]).len(), 3, "{document}");
    assert_eq!(
        items[0]["request"]["assumptions"],
        json!([[], []]),
        "{document}"
    );
    assert_eq!(label(&items[1]), "proved", "{document}");
    assert_eq!(label(&items[2]), "proved", "{document}");
    assert_eq!(items[2]["record"]["backend"], "en-1", "{document}");
    assert_unsupported_composition(&items[0]);
    assert_eq!(run.exit, 21, "{document}");
}

/// FR-1044-AC-5: under `assume-guarantee`, a guarantee checked under peer
/// guarantees is run under the empty assumption set as the clause alone, and
/// AG-1 fills its slot by weakening: no assumption is used.
#[trace("FR-1044-AC-5", "TC-3307")]
#[test]
fn a_premise_under_assumptions_is_not_run_as_the_clause_alone() {
    let ws = Workspace::new("compose-ac5");
    let run = analyze(&request(&ws, &system(), json!([composition("SysAGRely")])));
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 3, "no item for the rely slot: {document}");
    assert_eq!(roles(&items[0]).len(), 3, "{document}");
    assert_eq!(
        items[0]["request"]["assumptions"],
        json!([[], [0]]),
        "{document}"
    );
    assert_eq!(label(&items[1]), "proved", "{document}");
    let assumed = &items[2];
    assert_eq!(assumed["claim_name"], "Capped", "{document}");
    assert_eq!(label(assumed), "proved", "{document}");
    assert_eq!(assumed["record"]["backend"], "en-1", "{document}");
    assert_native_proved(&items[0]);
    let capped = discharge_entry(&items[0], 1);
    assert_eq!(capped["assumptions"], json!([0]), "{document}");
    assert_eq!(capped["assumptions_used"], json!([]), "{document}");
    assert_eq!(capped["premise"]["request_index"], 2, "{document}");
    assert_eq!(discharge_entry(&items[0], 2)["by"]["slot"], 0, "{document}");
    assert_eq!(run.exit, 0, "{document}");
    // Its request is the clause as `test/part-b` declares it: the item the
    // clause settles to alone.
    let alone = analyze(&request(&ws, &system(), json!([composition("Sys")])));
    assert_eq!(assumed["request"], alone.item(2)["request"], "{document}");
}

/// The record every cyclic composition settles with, under any rule: no
/// `request` member and no candidates, `unsupported` by disposition at `S4`
/// with no proof basis, naming kind `composition`, form `fixed-point` and the cycle's guarantees in
/// edge order.
fn assert_cycle_answer(item: &Value, name: &str) {
    assert_eq!(item["claim_name"], name, "{item}");
    assert!(item["request"].is_null(), "no request member: {item}");
    assert_eq!(label(item), "unsupported", "{item}");
    assert_eq!(item["record"]["settled_by"], "disposition", "{item}");
    assert!(item["record"]["backend"].is_null(), "{item}");
    // The record carries no proof basis; FSpec FR-243's `unavailable` is a
    // settlement basis no terminal record writes.
    assert!(item["record"]["basis"].is_null(), "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "unsupported_projection",
        "{item}"
    );
    assert_eq!(cause(item), "unsupported-requested-capability", "{item}");
    let detail = &item["record"]["diagnostic"]["detail"];
    assert_eq!(detail["kind"], "composition", "{item}");
    assert_eq!(detail["form"], "fixed-point", "{item}");
    assert_eq!(
        detail["cycles"],
        json!([["PB::Capped", "PA::Bounded"]]),
        "{item}"
    );
}

/// FR-1044-AC-6: a dependency cycle settles `unsupported` under every rule,
/// with no provider registered, and derives no premise item.
#[trace("FR-1044-AC-6")]
#[test]
fn a_cycle_settles_unsupported_under_every_rule_before_any_premise() {
    let ws = Workspace::new("compose-ac6");
    for name in ["SysCycle", "SysCyclePR", "SysCycleRT", "SysCycleAG"] {
        let run = analyze(&request(
            &ws,
            &system(),
            json!([composition(name), {"claim": "Local"}]),
        ));
        let document = run.document();
        let items = document["items"].as_array().expect("items");
        assert_eq!(items.len(), 2, "no premise item for {name}: {document}");
        assert_cycle_answer(&items[0], name);
        assert_eq!(label(&items[1]), "proved", "{document}");
        assert_eq!(run.exit, 21, "{document}");
        // Alone, the cycle answer is the only item settled, at `S4`.
        let alone = analyze(&request(&ws, &system(), json!([composition(name)])));
        assert_eq!(alone.document()["last_stage"], "S4", "{name}");
    }
}

/// FR-1044-AC-6: a `rely` of a component on itself is not this answer; it
/// refuses the unit `invalid_model_binding`/`malformed-declaration`, exit 20.
#[trace("FR-1044-AC-6")]
#[test]
fn a_self_rely_refuses_the_unit_as_a_malformed_declaration() {
    let ws = Workspace::new("compose-ac6-self");
    let body = format!(
        "{}{}",
        clause_text("Local", "", BOUNDED),
        compose("SysSelf", "interface", "rely PA::Bounded on PA::Bounded;")
    );
    let run = analyze(&request(&ws, &body, json!([composition("SysSelf")])));
    let document = run.document();
    assert_eq!(run.exit, 20, "{document}");
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_model_binding", "{document}");
    assert_eq!(diagnostic["cause"], "malformed-declaration", "{document}");
}

/// FR-1044-AC-6: a registered provider that answers `proved` receives no
/// request for a cyclic composition and cannot make it `proved`, and no
/// component item runs for it.
#[trace("FR-1044-AC-6")]
#[test]
fn a_cycle_is_never_sent_to_a_registered_provider() {
    for name in ["SysCycle", "SysCyclePR", "SysCycleRT", "SysCycleAG"] {
        let (run, sent) = through_provider(
            &format!("compose-ac6-{name}"),
            BOUNDED,
            json!([provided(name)]),
            ProviderVerdict::Proved,
        );
        let document = run.document();
        assert!(
            sent.is_empty(),
            "no request reaches the provider: {document}"
        );
        let items = document["items"].as_array().expect("items");
        assert_eq!(items.len(), 1, "no component item runs: {document}");
        assert_cycle_answer(&items[0], name);
        assert_eq!(run.exit, 21, "{document}");
    }
}

/// FR-1044-AC-8: premise items are written once however many selections
/// derive them; `SysAGRely`'s assumed `Capped` slot is filled by the shared
/// `Capped` item, run under the empty assumption set, with no assumption
/// used.
#[trace("FR-1044-AC-8", "TC-3307")]
#[test]
fn a_shared_premise_is_written_once() {
    let ws = Workspace::new("compose-ac8");
    let run = analyze(&request(
        &ws,
        &system(),
        json!([composition("Sys"), composition("Sys")]),
    ));
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 4, "{document}");
    assert_eq!(items[2]["claim_name"], "Bounded", "{document}");
    assert_eq!(items[3]["claim_name"], "Capped", "{document}");
    let run = analyze(&request(
        &ws,
        &system(),
        json!([
            composition("Sys"),
            composition("Sys"),
            composition("SysAGRely")
        ]),
    ));
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 5, "{document}");
    for item in &items[..2] {
        assert_unsupported_composition(item);
    }
    assert_native_proved(&items[2]);
    assert_eq!(items[3]["claim_name"], "Bounded", "{document}");
    assert_eq!(items[4]["claim_name"], "Capped", "{document}");
    assert_eq!(label(&items[4]), "proved", "{document}");
    let capped = discharge_entry(&items[2], 1);
    assert_eq!(capped["premise"]["request_index"], 4, "{document}");
    assert_eq!(capped["assumptions"], json!([0]), "{document}");
    assert_eq!(capped["assumptions_used"], json!([]), "{document}");
}

/// FR-1044-AC-9: a refuted component guarantee keeps its own record, and the
/// routed composition is neither `proved` nor `refuted`; `SysAG` is
/// refuted by the native backend on the real counterexample.
#[trace("FR-1044-AC-9", "TC-3307")]
#[test]
fn a_refuted_premise_keeps_its_own_record() {
    let ws = Workspace::new("compose-ac9");
    let run = analyze(&request_for(
        &ws,
        &system(),
        "always holds(c.value <= 2)",
        Some(json!([composition("Sys")])),
    ));
    let document = run.document();
    assert_unsupported_composition(&document["items"][0]);
    let (bounded, capped) = (&document["items"][1], &document["items"][2]);
    assert_eq!(label(bounded), "proved", "{document}");
    assert_eq!(
        bounded["record"]["certification"], "certified",
        "{document}"
    );
    assert_eq!(label(capped), "refuted", "{document}");
    assert_eq!(capped["record"]["backend"], "en-1", "{document}");
    assert!(capped["record"]["certification"].is_null(), "{document}");
    // Each premise keeps the extent of its own clause, which is the extent
    // its slot key in the composition's request names.
    for (slot, premise) in [bounded, capped].into_iter().enumerate() {
        let key = &document["items"][0]["request"]["premises"][slot]["key"];
        assert_eq!(key["extent"]["classification"], "unbounded", "{document}");
        assert_eq!(
            premise["request"]["extent"]["classification"], key["extent"]["classification"],
            "{document}"
        );
    }
    // The counterexample ends in a state with `value = 3`.
    let value =
        |state: &str| format!(r#""name":"value","value":{{"type":"integer","value":"{state}"}}"#);
    let steps = |part: &str| {
        capped["counterexample"][part]
            .as_array()
            .into_iter()
            .flatten()
    };
    let last = steps("prefix")
        .chain(steps("loop"))
        .last()
        .expect("a last step");
    assert!(
        decoded_state(&last["post_state"])
            .to_string()
            .contains(&value("3")),
        "the final state holds value = 3: {capped}"
    );
    assert_eq!(run.exit, 21, "{document}");
    // `SysAG` over the same unit is refuted by the native backend with
    // `Capped`'s counterexample, a reachable state of the shared subject.
    let run = analyze(&request_for(
        &ws,
        &system(),
        "always holds(c.value <= 2)",
        Some(json!([composition("SysAG")])),
    ));
    let document = run.document();
    let item = &document["items"][0];
    assert_eq!(label(item), "refuted", "{document}");
    assert_eq!(item["record"]["backend"], "fsl-composition", "{document}");
    assert_eq!(
        item["replay"]["target"]["state_clause"], "Capped",
        "{document}"
    );
    assert_eq!(item["replay"]["reproduced"], true, "{document}");
    for member in ["prefix", "loop"] {
        assert_eq!(
            item["counterexample"][member], document["items"][2]["counterexample"][member],
            "{document}"
        );
    }
    assert!(item["counterexample"]["loop"].is_array(), "{document}");
    assert!(item.get("mismatch").is_none(), "{document}");
    assert!(item["discharge"].is_object(), "{document}");
    assert_eq!(document["last_stage"], "S8", "{document}");
    assert_eq!(run.exit, 10, "{document}");
}

/// FR-1044-AC-10: with no `items`, the composition is a default item in
/// source order, then the subject's derived item, then the premise items.
#[test]
fn a_composition_is_a_default_item() {
    let ws = Workspace::new("compose-ac10");
    let body = format!(
        "{}{}",
        clause_text("Local", "", BOUNDED),
        compose("Sys", "interface", "")
    );
    let run = analyze(&request_for(&ws, &body, BOUNDED, None));
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 5, "{document}");
    assert_eq!(items[0]["claim_name"], "Local", "{document}");
    assert_eq!(label(&items[0]), "proved", "{document}");
    assert_eq!(items[1]["claim_name"], "Sys", "{document}");
    assert_unsupported_composition(&items[1]);
    assert_eq!(
        items[2]["request"]["temporal"]["item_kind"], "deadlock-freedom",
        "{document}"
    );
    assert_eq!(items[3]["claim_name"], "Bounded", "{document}");
    assert_eq!(items[4]["claim_name"], "Capped", "{document}");
    assert_eq!(run.exit, 21, "{document}");
}

/// The sum of the items the provider was sent over every request.
fn sent_items(sent: &[Value]) -> Vec<&Value> {
    sent.iter()
        .flat_map(|request| request["items"].as_array().into_iter().flatten())
        .collect()
}

/// FR-1044-AC-11: `Sys` and `SysRely` each reach the provider as one
/// `composition` item with the derived `premises` and `assumptions`, no
/// premise result and no component proof; `SysAG` and `SysAGRely` never
/// reach it and settle by the native backend, and their `request` members,
/// equal but in `assumptions`, are different requests.
#[trace("FR-1044-AC-11", "TC-3307")]
#[test]
fn a_provider_is_sent_the_derived_premises_and_assumptions() {
    let (run, sent) = through_provider(
        "compose-ac11",
        BOUNDED,
        json!([
            provided("Sys"),
            provided("SysRely"),
            composition("SysAG"),
            composition("SysAGRely")
        ]),
        ProviderVerdict::Unknown,
    );
    let document = run.document();
    let items = sent_items(&sent);
    assert_eq!(items.len(), 2, "only the routed rules: {document}");
    for (index, item) in items.iter().enumerate() {
        assert_eq!(item["kind"], "composition", "{item}");
        assert_eq!(item["request_index"], index, "{item}");
        assert_eq!(item["assumptions"], json!([[], []]), "{item}");
        assert!(item["premises"].is_array(), "{item}");
        for premise in item["premises"].as_array().expect("premises") {
            assert!(premise.get("result").is_none(), "no premise result: {item}");
        }
        assert_eq!(item["options"], json!({"profile": "p1"}), "{item}");
        // The echo carries the same derived members the provider read.
        let echoed = &document["items"][index]["request"];
        assert_eq!(echoed["assumptions"], item["assumptions"], "{document}");
        assert_eq!(echoed["premises"], item["premises"], "{document}");
    }
    let (ag, rely) = (&document["items"][2], &document["items"][3]);
    assert_native_proved(ag);
    assert_native_proved(rely);
    assert_eq!(ag["request"]["assumptions"], json!([[], []]), "{document}");
    assert_eq!(
        rely["request"]["assumptions"],
        json!([[], [0]]),
        "{document}"
    );
    assert_ne!(ag["request"]["assumptions"], rely["request"]["assumptions"]);
}

/// FR-1044-AC-12: a provider's `proved` for `Sys` stands over proved
/// components with the certification of the provider's origin, and is
/// unconfirmed, naming premise 1, over a refuted `Capped`.
#[trace("FR-1044-AC-12", "TC-3307")]
#[test]
fn an_assume_guarantee_proof_stands_only_over_proved_components() {
    let (run, _) = through_provider(
        "compose-ac12-stands",
        BOUNDED,
        json!([provided("Sys")]),
        ProviderVerdict::Proved,
    );
    let document = run.document();
    assert_eq!(label(&document["items"][0]), "proved", "{document}");
    assert_eq!(
        document["items"][0]["record"]["certification"], "trusted",
        "{document}"
    );
    assert_eq!(run.exit, 0, "{document}");
    // A linked provider's proof stands `uncertified`, never `trusted`.
    let ws = Workspace::new("compose-ac12-linked");
    let path = request_for(&ws, &system(), BOUNDED, Some(json!([provided("Sys")])));
    let seen = Seen::default();
    let run = analyze_with_providers(
        &path,
        vec![composition_provider_of(
            &seen,
            fixed(ProviderVerdict::Proved),
            fsl_route::ProviderOrigin::Linked,
            fsl_route::ProviderParty::FirstParty,
        )],
    );
    let document = run.document();
    assert_eq!(label(&document["items"][0]), "proved", "{document}");
    assert_eq!(
        document["items"][0]["record"]["certification"], "uncertified",
        "{document}"
    );
    let (run, _) = through_provider(
        "compose-ac12-refuted",
        "always holds(c.value <= 2)",
        json!([provided("Sys")]),
        ProviderVerdict::Proved,
    );
    let document = run.document();
    assert_proof_not_accepted(&document["items"][0], 1);
    assert_eq!(label(&document["items"][2]), "refuted", "{document}");
}

/// FR-1044-AC-12 (AC-8's request): the two `Sys` compositions stand over the
/// shared premise items, and `SysAGRely` never reaches the provider.
#[trace("FR-1044-AC-12")]
#[test]
fn an_equal_wire_guarantee_under_another_context_does_not_confirm_a_proof() {
    let (run, sent) = through_provider(
        "compose-ac12-context",
        BOUNDED,
        json!([provided("Sys"), provided("Sys"), composition("SysAGRely")]),
        ProviderVerdict::Proved,
    );
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 5, "{document}");
    assert_eq!(sent_items(&sent).len(), 2, "{document}");
    assert_eq!(label(&items[0]), "proved", "{document}");
    assert_eq!(label(&items[1]), "proved", "{document}");
    assert_native_proved(&items[2]);
    assert_eq!(label(&items[4]), "proved", "{document}");
}

/// The mismatch `SysAbsentIf` declares, built from the node `Sys`'s first
/// premise names (`PA::Bounded`), which is the peer interface no guarantee of
/// `SysAbsentIf` declares; `change` rewrites it.
fn mismatch_answer(change: fn(InterfaceMismatch) -> InterfaceMismatch) -> Answer {
    Answer(Box::new(move |request| {
        let node = |item: usize| {
            let ProviderTarget::Composition(target) = &request.targets()[item] else {
                panic!("a composition target");
            };
            let wire = &target.premises()[0]["key"]["claim"]["node"];
            fsl_foundation::node_wire::node_key_from_json(wire, fixture_bounds(), fixture_storage())
                .expect("a node key")
        };
        let found = InterfaceMismatch {
            component: "PA".to_owned(),
            interface: node(1),
            premise: 1,
            reason: MismatchReason::Absent,
        };
        crate::provider_test_support::answers(
            request,
            [
                ProviderVerdict::Mismatch(change(found)),
                ProviderVerdict::Proved,
            ],
        )
    }))
}

/// FR-1044-AC-14: a provider's `interface-mismatch` equal to the first
/// mismatch the declaration gives settles the composition `refuted` by a
/// decisive counterexample, built and not replayed, with no certification.
#[trace("FR-1044-AC-14")]
#[test]
fn a_declared_interface_mismatch_the_provider_names_refutes_the_composition() {
    let (run, _) = through_answer(
        "compose-ac14",
        BOUNDED,
        json!([provided("SysAbsentIf"), provided("Sys")]),
        mismatch_answer(|found| found),
    );
    let document = run.document();
    let item = &document["items"][0];
    assert_eq!(label(item), "refuted", "{document}");
    assert_eq!(item["record"]["backend"], PROVIDER, "{document}");
    assert!(item["record"]["certification"].is_null(), "{document}");
    assert!(item.get("replay").is_none(), "{document}");
    let counterexample = &item["counterexample"]["counterexample"];
    assert_eq!(counterexample["type"], "interface-mismatch", "{document}");
    assert_eq!(counterexample["component"], "PA", "{document}");
    assert_eq!(counterexample["premise"], 1, "{document}");
    assert_eq!(counterexample["reason"], "absent", "{document}");
    assert_eq!(item["category"], "violation", "{document}");
    // `SysAbsentIf`'s one premise is `Capped` with no assumption (the absent
    // `Bounded` has no index), so it runs as its clause and proves; `Sys`'s
    // premises prove beside it.
    let items = document["items"].as_array().expect("items");
    assert_eq!(label(&items[1]), "proved", "{document}");
    assert_eq!(label(&items[2]), "proved", "{document}");
    assert_eq!(label(&items[3]), "proved", "{document}");
    assert_eq!(run.exit, 10, "{document}");
}

/// FR-1044-AC-14, FR-940-AC-64: the package route independently recomputes
/// the declared interface mismatch and admits the same provider witness as
/// the source route, using only the byte-read handoff after source removal.
#[trace("FR-1044-AC-14", "FR-940-AC-64")]
#[test]
fn a_package_provider_mismatch_matches_the_source_route() {
    let ws = Workspace::new("compose-ac14-package-parity");
    let path = request_for(
        &ws,
        &system(),
        BOUNDED,
        Some(json!([provided("SysAbsentIf"), provided("Sys")])),
    );
    let handoff = package_handoff(&ws, &path);

    let source_seen = Seen::default();
    let by_source = analyze_with_providers(
        &path,
        vec![composition_provider(
            &source_seen,
            mismatch_answer(|found| found),
        )],
    );
    let package_seen = Seen::default();
    std::fs::remove_file(ws.path("program.fsl")).expect("the unit source is removed");
    let by_package = analyze_with_providers(
        &handoff,
        vec![composition_provider(
            &package_seen,
            mismatch_answer(|found| found),
        )],
    );

    let source_document = by_source.document();
    let package_document = by_package.document();
    assert_eq!(package_document["items"], source_document["items"]);
    assert_eq!(by_package.exit, by_source.exit);
    assert_eq!(
        label(&package_document["items"][0]),
        "refuted",
        "{package_document}"
    );
    assert_eq!(
        package_document["items"][0]["counterexample"]["counterexample"]["type"],
        "interface-mismatch",
        "{package_document}"
    );
    assert_eq!(
        package_seen.lock().expect("provider calls").as_slice(),
        source_seen.lock().expect("provider calls").as_slice(),
        "both routes send the same provider request"
    );
}

/// FR-1044-AC-14, the recomputation seam: `SysMixed` has `weaker` at slot 3
/// and `absent` at slot 4, and FSpec FR-492's reason-major order names the
/// `absent` one. A provider's `weaker` witness at slot 3 is refused, and its
/// `absent` witness at slot 4 refutes the composition.
#[trace("FR-1044-AC-14")]
#[test]
fn the_provider_witness_is_admitted_in_reason_major_order() {
    // The peer interfaces `SysPeers` names in its premises: `Fenced`, then
    // `Pings`.
    let witness = |premise: usize, reason: MismatchReason| {
        Answer(Box::new(move |request| {
            let ProviderTarget::Composition(target) = &request.targets()[1] else {
                panic!("a composition target");
            };
            let wire = &target.premises()[premise - 3]["key"]["claim"]["node"];
            let interface =
                fsl_foundation::node_wire::node_key_from_json(wire, fixture_bounds(), fixture_storage())
                    .expect("a node key");
            crate::provider_test_support::answers(
                request,
                [
                    ProviderVerdict::Mismatch(InterfaceMismatch {
                        component: "PA".to_owned(),
                        interface,
                        premise,
                        reason,
                    }),
                    ProviderVerdict::Proved,
                ],
            )
        }))
    };
    let items = || json!([provided("SysMixed"), provided("SysPeers")]);
    let (run, _) = through_answer(
        "compose-ac14-weaker",
        BOUNDED,
        items(),
        witness(3, MismatchReason::Weaker),
    );
    let document = run.document();
    let item = &document["items"][0];
    assert_eq!(label(item), "failed", "{document}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_result",
        "{document}"
    );
    assert_eq!(cause(item), "invalid-value", "{document}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["pointer"], "/counterexample",
        "{document}"
    );
    let (run, _) = through_answer(
        "compose-ac14-absent",
        BOUNDED,
        items(),
        witness(4, MismatchReason::Absent),
    );
    let document = run.document();
    let item = &document["items"][0];
    assert_eq!(label(item), "refuted", "{document}");
    let counterexample = &item["counterexample"]["counterexample"];
    assert_eq!(counterexample["premise"], 4, "{document}");
    assert_eq!(counterexample["reason"], "absent", "{document}");
    assert_eq!(counterexample["component"], "PA", "{document}");
}

/// FR-1044-AC-14: a well-formed witness that differs from the recomputation
/// in `component`, `interface`, `premise` or `reason` is the reader's
/// `invalid_result`/`invalid-value` at `/counterexample`, never `refuted`.
#[trace("FR-1044-AC-14")]
#[test]
fn a_well_formed_mismatch_that_differs_from_the_declaration_is_refused() {
    // The peer interface is the node `Sys`'s first premise names; the
    // `interface` variant names its second premise's node instead, a clause
    // that is no peer interface of `SysAbsentIf`.
    let wrong_interface = |slot: usize| {
        Answer(Box::new(move |request| {
            let ProviderTarget::Composition(target) = &request.targets()[1] else {
                panic!("a composition target");
            };
            let wire = &target.premises()[slot]["key"]["claim"]["node"];
            let interface =
                fsl_foundation::node_wire::node_key_from_json(wire, fixture_bounds(), fixture_storage())
                    .expect("a node key");
            crate::provider_test_support::answers(
                request,
                [
                    ProviderVerdict::Mismatch(InterfaceMismatch {
                        component: "PA".to_owned(),
                        interface,
                        premise: 1,
                        reason: MismatchReason::Absent,
                    }),
                    ProviderVerdict::Proved,
                ],
            )
        }))
    };
    let answers: [(&str, Answer); 4] = [
        (
            "component",
            mismatch_answer(|found| InterfaceMismatch {
                component: "PB".to_owned(),
                ..found
            }),
        ),
        ("interface", wrong_interface(1)),
        (
            "premise",
            mismatch_answer(|found| InterfaceMismatch {
                premise: 0,
                ..found
            }),
        ),
        (
            "reason",
            mismatch_answer(|found| InterfaceMismatch {
                reason: MismatchReason::Weaker,
                ..found
            }),
        ),
    ];
    for (name, answer) in answers {
        let (run, _) = through_answer(
            &format!("compose-ac14-{name}"),
            BOUNDED,
            json!([provided("SysAbsentIf"), provided("Sys")]),
            answer,
        );
        let document = run.document();
        let item = &document["items"][0];
        assert_ne!(label(item), "refuted", "{name}: {document}");
        assert_eq!(label(item), "failed", "{name}: {document}");
        assert_eq!(
            item["record"]["diagnostic"]["code"], "invalid_result",
            "{name}: {document}"
        );
        assert_eq!(cause(item), "invalid-value", "{name}: {document}");
        assert_eq!(
            item["record"]["diagnostic"]["detail"]["pointer"], "/counterexample",
            "{name}: {document}"
        );
    }
}

/// FR-1044-AC-14: a witness answered for a declaration that holds no mismatch
/// (`Sys`), and a `proved` answer over a refuted `Capped`, are never
/// `refuted`; with no provider registered `SysAbsentIf` is `unsupported`.
#[trace("FR-1044-AC-14")]
#[test]
fn a_mismatch_without_a_declared_mismatch_is_never_a_refutation() {
    let (run, _) = through_answer(
        "compose-ac14-none",
        BOUNDED,
        json!([provided("Sys"), provided("SysAbsentIf")]),
        Answer(Box::new(|request| {
            let ProviderTarget::Composition(target) = &request.targets()[0] else {
                panic!("a composition target");
            };
            let wire = &target.premises()[0]["key"]["claim"]["node"];
            let interface =
                fsl_foundation::node_wire::node_key_from_json(wire, fixture_bounds(), fixture_storage())
                    .expect("a node key");
            crate::provider_test_support::answers(
                request,
                [
                    ProviderVerdict::Mismatch(InterfaceMismatch {
                        component: "PA".to_owned(),
                        interface,
                        premise: 0,
                        reason: MismatchReason::Absent,
                    }),
                    ProviderVerdict::Proved,
                ],
            )
        })),
    );
    let document = run.document();
    assert_eq!(label(&document["items"][0]), "failed", "{document}");
    assert_eq!(
        document["items"][0]["record"]["diagnostic"]["detail"]["pointer"], "/counterexample",
        "{document}"
    );
    let (run, _) = through_provider(
        "compose-ac14-unproved",
        "always holds(c.value <= 2)",
        json!([provided("Sys")]),
        ProviderVerdict::Proved,
    );
    let document = run.document();
    assert_proof_not_accepted(&document["items"][0], 1);
    let ws = Workspace::new("compose-ac14-unregistered");
    let run = analyze(&request(
        &ws,
        &system(),
        json!([composition("SysAbsentIf")]),
    ));
    let document = run.document();
    assert_unsupported_composition(&document["items"][0]);
}

/// FR-1044-AC-14: `SysAbsent` (`assume-guarantee`), with or without the
/// provider fixture, is refuted by the native backend with the `absent`
/// witness built at `S7`, and the fixture receives no request for it.
#[trace("FR-1044-AC-14", "TC-3307")]
#[test]
fn an_assume_guarantee_mismatch_is_refuted_natively() {
    let ws = Workspace::new("compose-ac14-native");
    let alone = analyze(&request(&ws, &system(), json!([composition("SysAbsent")])));
    let (with_provider, sent) = through_provider(
        "compose-ac14-native-provider",
        BOUNDED,
        json!([provided("SysAbsent")]),
        ProviderVerdict::Proved,
    );
    assert!(sent.is_empty(), "the provider is sent nothing");
    for run in [alone, with_provider] {
        let document = run.document();
        let item = &document["items"][0];
        assert_eq!(label(item), "refuted", "{document}");
        assert_eq!(item["record"]["backend"], "fsl-composition", "{document}");
        assert!(item["record"].get("basis").is_none(), "{document}");
        assert!(item["record"]["certification"].is_null(), "{document}");
        assert!(item.get("replay").is_none(), "{document}");
        assert!(item.get("discharge").is_none(), "{document}");
        let counterexample = &item["counterexample"]["counterexample"];
        assert_eq!(counterexample["type"], "interface-mismatch", "{document}");
        assert_eq!(counterexample["component"], "PA", "{document}");
        assert_eq!(counterexample["premise"], 1, "{document}");
        assert_eq!(counterexample["reason"], "absent", "{document}");
        assert_eq!(document["last_stage"], "S7", "{document}");
        assert_eq!(run.exit, 10, "{document}");
    }
}

/// The package handoff of the source request at `path`.
fn package_handoff(ws: &Workspace, path: &std::path::Path) -> PathBuf {
    let source: Value =
        serde_json::from_slice(&std::fs::read(path).expect("the request reads")).expect("JSON");
    let (selected, _) = package_selection(ws, &source["request"]);
    ws.write(
        "analyze-package.json",
        json!({"format": "native-analyze/1", "request": selected})
            .to_string()
            .as_bytes(),
    )
}

/// FR-1044-AC-10, FR-940: a `package` handoff of a unit with composition
/// declarations, requested with no `items`, writes the source request's
/// items, records and exit: every composition not under `assume-guarantee`
/// (the cyclic ones settled by their cycle), each derived premise item once
/// and the subject's derived item.
#[trace("TC-3220", "FR-1044-AC-10", "FR-1044-AC-16", "FR-940-AC-6")]
#[test]
fn the_package_default_items_settle_every_composition_as_the_source_does() {
    let ws = Workspace::new("compose-package-default");
    let path = request_for(&ws, &system(), BOUNDED, None);
    let by_source = analyze(&path);
    let by_package = analyze(&package_handoff(&ws, &path));
    let source_document = by_source.document();
    let package_document = by_package.document();
    for document in [&source_document, &package_document] {
        let items = document["items"].as_array().expect("composition items");
        assert_eq!(items.len(), 17);
        assert!(items.iter().any(|item| item["request"]["kind"] == "composition"));
        for (index, name, owner) in [(14, "Done", "test/part-b"), (16, "Pings", "test/part-a")] {
            let item = &items[index];
            assert_eq!(item["request_index"], index, "{item}");
            assert_eq!(item["claim_name"], name, "{item}");
            assert_eq!(item["package"], owner, "{item}");
            assert_eq!(label(item), "refuted", "{item}");
            assert!(item["counterexample"].is_object(), "{item}");
            assert_eq!(item["replay"], json!({"reproduced":true,"target":{"state_clause":name}}));
        }
    }
    assert_eq!(package_document["items"], source_document["items"]);
    assert_eq!(by_source.exit, 21);
    assert_eq!(by_package.exit, by_source.exit);
}

/// FR-940-AC-64: an explicit package item naming a composition has the same
/// ordered outcomes as the source route and is independent of retained source
/// bytes.
#[trace("FR-940-AC-64", "FR-1044-AC-1")]
#[test]
fn an_explicit_package_composition_matches_the_source_after_source_removal() {
    let ws = Workspace::new("compose-package-named");
    let path = request_for(
        &ws,
        &system(),
        BOUNDED,
        Some(json!([composition("Sys"), {"claim": "Local"}])),
    );
    let handoff = package_handoff(&ws, &path);
    let by_source = analyze(&path);
    assert_eq!(label(&by_source.document()["items"][0]), "unsupported");
    assert_eq!(
        by_source.document()["items"][0]["request"]["kind"],
        "composition"
    );
    assert_eq!(
        roles(&by_source.document()["items"][0]),
        ["component-guarantee"; 2]
    );
    assert_eq!(
        by_source.document()["items"][0]["request"]["assumptions"],
        json!([[], []])
    );
    assert_eq!(by_source.document()["items"][1]["claim_name"], "Local");
    assert_eq!(by_source.document()["items"][2]["claim_name"], "Bounded");
    assert_eq!(by_source.document()["items"][3]["claim_name"], "Capped");

    std::fs::remove_file(ws.path("program.fsl")).expect("the unit source is removed");
    std::fs::remove_dir_all(ws.path("handoff/sources"))
        .expect("the handoff source directory is removed");
    let by_package = analyze(&handoff);
    assert_eq!(
        by_package.document()["items"],
        by_source.document()["items"]
    );
    assert_eq!(by_package.exit, by_source.exit);
}

/// FR-940-AC-64: the package route preserves the source route's distinct
/// unknown-name and inapplicable-kind results while settling its sibling.
#[trace("FR-940-AC-64", "FR-1044-AC-3")]
#[test]
fn package_composition_name_refusals_match_the_source() {
    let ws = Workspace::new("compose-package-name-refusals");
    let path = request_for(
        &ws,
        &system(),
        BOUNDED,
        Some(json!([
            composition("Typo"),
            {"claim": "Local", "kind": "composition"},
            composition("Sys")
        ])),
    );
    let handoff = package_handoff(&ws, &path);
    let by_source = analyze(&path);
    let by_package = analyze(&handoff);
    assert_eq!(
        by_package.document()["items"],
        by_source.document()["items"]
    );
    assert_eq!(by_package.exit, by_source.exit);
    let package_document = by_package.document();
    let items = package_document["items"].as_array().expect("items");
    assert_eq!(cause(&items[0]), "unknown-claim", "{}", items[0]);
    assert_eq!(cause(&items[1]), "inapplicable-kind", "{}", items[1]);
    assert_eq!(label(&items[2]), "unsupported", "{}", items[2]);
    assert!(items.iter().any(|item| item["claim_name"] == "Bounded"));
    assert!(items.iter().any(|item| item["claim_name"] == "Capped"));
}

/// FR-940-AC-64: both routes negotiate the same typed composition request
/// with a registered provider and settle its validated unknown answer.
#[trace("FR-940-AC-64", "FR-1044-AC-3")]
#[test]
fn a_package_named_composition_uses_the_same_provider_request() {
    let ws = Workspace::new("compose-package-named-provider");
    let path = request_for(&ws, &system(), BOUNDED, Some(json!([provided("Sys")])));
    let handoff = package_handoff(&ws, &path);
    let by_source_seen = Seen::default();
    let by_source = analyze_with_providers(
        &path,
        vec![composition_provider(
            &by_source_seen,
            fixed(ProviderVerdict::Unknown),
        )],
    );
    let by_package_seen = Seen::default();
    let by_package = analyze_with_providers(
        &handoff,
        vec![composition_provider(
            &by_package_seen,
            fixed(ProviderVerdict::Unknown),
        )],
    );
    let source_calls = by_source_seen.lock().expect("provider calls").clone();
    let package_calls = by_package_seen.lock().expect("provider calls").clone();
    assert_eq!(source_calls.len(), 1, "the source route dispatches once");
    assert_eq!(package_calls.len(), 1, "the package route dispatches once");
    assert_eq!(
        package_calls, source_calls,
        "both routes send the same request"
    );
    assert_eq!(
        by_package.document()["items"],
        by_source.document()["items"]
    );
    assert_eq!(by_package.exit, by_source.exit);
    assert_eq!(label(&by_package.document()["items"][0]), "inconclusive");
}

/// FR-940: a name the package carries a row for still resolves beside a composition; only the unresolved names are
/// refused.
#[test]
fn a_package_item_naming_a_local_clause_beside_a_composition_settles() {
    let ws = Workspace::new("compose-package-local");
    let path = request_for(&ws, &system(), BOUNDED, Some(json!([{"claim": "Local"}])));
    let run = analyze(&package_handoff(&ws, &path));
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 1, "{document}");
    assert_eq!(items[0]["claim_name"], "Local", "{document}");
    assert_eq!(label(&items[0]), "proved", "{document}");
    assert_eq!(run.exit, 0, "{document}");
}

/// FR-1044-AC-10, second half: over the unit's `package` handoff the same
/// items, records and exit code as the source request.
#[trace("FR-1044-AC-10")]
#[test]
fn the_package_route_settles_the_same_items() {
    let ws = Workspace::new("compose-ac10-package-equal");
    let body = format!(
        "{}{}",
        clause_text("Local", "", BOUNDED),
        compose("Sys", "interface", "")
    );
    let path = request_for(&ws, &body, BOUNDED, None);
    let handoff = package_handoff(&ws, &path);
    let by_source = analyze(&path);
    let by_package = analyze(&handoff);
    assert_eq!(by_package.exit, by_source.exit);
    assert_eq!(
        by_package.document()["items"],
        by_source.document()["items"]
    );
}

/// The default request over `test/system-default` with `Capped`'s formula
/// `capped`, run from source and over its `package` handoff.
fn default_runs(
    name: &str,
    capped: &str,
) -> (
    crate::analyze_cli_support::Run,
    crate::analyze_cli_support::Run,
) {
    let ws = Workspace::new(name);
    let body = format!(
        "{}{}",
        clause_text("Local", "", BOUNDED),
        compose("Sys", "interface", "")
    );
    let path = request_for(&ws, &body, capped, None);
    let handoff = package_handoff(&ws, &path);
    (analyze(&path), analyze(&handoff))
}

/// Asserts the item at `index` is written the same on both routes, request,
/// record and every other member, and that both runs exit the same.
fn assert_same_item(
    (by_source, by_package): &(
        crate::analyze_cli_support::Run,
        crate::analyze_cli_support::Run,
    ),
    index: usize,
) -> Value {
    let source = by_source.document()["items"][index].clone();
    assert!(source.is_object(), "{}", by_source.document());
    assert_eq!(by_package.document()["items"][index], source);
    assert_eq!(by_package.exit, by_source.exit);
    source
}

/// FR-1044-AC-10, FR-940: the authored clause `Local` (index 0) is written
/// the same over the `package` handoff.
#[trace("FR-1044-AC-10")]
#[test]
fn the_package_default_clause_item_matches_the_source() {
    let item = assert_same_item(&default_runs("compose-ac10-clause", BOUNDED), 0);
    assert_eq!(item["claim_name"], "Local", "{item}");
    assert_eq!(label(&item), "proved", "{item}");
}

/// FR-1044-AC-10: the composition `Sys` (index 1), with its derived
/// `premises` and `assumptions`, is written the same over the `package`
/// handoff: `unsupported` at negotiation, naming `composition`.
#[trace("FR-1044-AC-10")]
#[test]
fn the_package_default_composition_item_matches_the_source() {
    let item = assert_same_item(&default_runs("compose-ac10-composition", BOUNDED), 1);
    assert_eq!(item["claim_name"], "Sys", "{item}");
    assert_unsupported_composition(&item);
    assert_eq!(item["request"]["assumptions"], json!([[], []]), "{item}");
}

/// FR-1044-AC-10, FR-620-AC-5: the subject's derived deadlock-freedom item
/// (index 2) is written the same over the `package` handoff.
#[trace("FR-1044-AC-10")]
#[test]
fn the_package_default_derived_item_matches_the_source() {
    let item = assert_same_item(&default_runs("compose-ac10-derived", BOUNDED), 2);
    assert_eq!(
        item["request"]["temporal"]["item_kind"], "deadlock-freedom",
        "{item}"
    );
}

/// FR-1044-AC-10: the premise items `Bounded` and `Capped` (indices 3 and 4),
/// each run over its own component package, are written the same over the
/// `package` handoff, naming that package.
#[trace("FR-1044-AC-10")]
#[test]
fn the_package_default_premise_items_match_the_source() {
    let runs = default_runs("compose-ac10-premises", BOUNDED);
    for (index, name, package) in [(3, "Bounded", "test/part-a"), (4, "Capped", "test/part-b")] {
        let item = assert_same_item(&runs, index);
        assert_eq!(item["claim_name"], name, "{item}");
        assert_eq!(item["package"], package, "{item}");
        assert_eq!(label(&item), "proved", "{item}");
    }
}

/// FR-1044-AC-10 with AC-9's refuted `Capped`: the premise's counterexample,
/// replayed over its component package, and every other item are written
/// the same over the `package` handoff.
#[trace("FR-1044-AC-10")]
#[test]
fn the_package_default_refuted_premise_matches_the_source() {
    let runs = default_runs("compose-ac10-refuted", "always holds(c.value <= 2)");
    let capped = assert_same_item(&runs, 4);
    assert_eq!(label(&capped), "refuted", "{capped}");
    assert!(capped["counterexample"].is_object(), "{capped}");
    assert_eq!(runs.1.document()["items"], runs.0.document()["items"]);
}

/// FR-1044-AC-10, FR-940: a composition over four component packages, each
/// a dependency artifact of the handoff, writes the same items, records and
/// exit over the `package` handoff as from source, under the handoff's
/// default native budget: the component views the handoff's own join
/// authenticated are reused, so no component is joined again.
#[trace("FR-1044-AC-10")]
#[test]
fn the_package_default_items_over_four_component_packages_match_the_source() {
    let ws = Workspace::new("compose-ac10-wide");
    let parts = [
        ("a", "A", "Bounded"),
        ("b", "B", "Capped"),
        ("c", "C", "Held"),
        ("d", "D", "Kept"),
    ];
    let mut imports = String::new();
    let mut components = String::new();
    let mut guarantees = String::new();
    let mut libraries = Vec::new();
    for (file, alias, clause) in parts {
        ws.write(
            &format!("part-{file}.fsl"),
            crate::counter::unit_text(&clause_text(clause, "", BOUNDED)).as_bytes(),
        );
        imports.push_str(&format!("import \"test/part-{file}\" as {alias};\n"));
        components.push_str(&format!("component P{alias} from {alias} using M; "));
        guarantees.push_str(&format!("guarantee P{alias}::{clause}; "));
        libraries.push(json!({"identity": format!("test/part-{file}"),
            "source": {"file": format!("part-{file}.fsl"), "authority": "test",
                "identity": format!("part-{file}.fsl"), "document": "Component",
                "formal_revision": 1}}));
    }
    let program = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile m0 = \"filament.model.complete/v1\";\n\
         profile t0 = \"filament.temporal.infinite-trace/v1\";\n\
         {imports}model M = \"test/counter\";\n\
         function Noop using v(): Boolean pure {{ true }}\n{}\
         compose Wide rule interface {{ {components}{guarantees}}}\n",
        clause_text("Local", "", BOUNDED)
    );
    ws.write("program.fsl", program.as_bytes());
    ws.write("model.json", &document(false));
    ws.write("start.json", &counter_snapshot(&[("a", 0)]));
    let mut request = request_members(None);
    request["invocation"] = caller_invocation();
    request["libraries"] = json!(libraries);
    let path = ws.write(
        "analyze.json",
        json!({"format": "native-analyze/1", "request": request})
            .to_string()
            .as_bytes(),
    );
    let by_source = analyze(&path);
    let by_package = analyze(&package_handoff(&ws, &path));
    let items = by_source.document()["items"].clone();
    let packages: Vec<&Value> = items
        .as_array()
        .expect("items")
        .iter()
        .filter_map(|item| item.get("package"))
        .collect();
    assert_eq!(
        packages,
        ["test/part-a", "test/part-b", "test/part-c", "test/part-d"],
        "{items}"
    );
    assert_eq!(by_package.document()["items"], items);
    assert_eq!(by_package.exit, by_source.exit);
}

fn dependency_directory(ws: &Workspace, identity: &str) -> PathBuf {
    let manifest: Value = serde_json::from_slice(
        &std::fs::read(ws.path("handoff/dependencies.json")).expect("the manifest"),
    )
    .expect("JSON");
    let directory = manifest["dependencies"]
        .as_array()
        .expect("dependency rows")
        .iter()
        .find(|row| row["identity"] == identity)
        .and_then(|row| row["directory"].as_str())
        .expect("the dependency row");
    ws.path(&format!("handoff/{directory}"))
}

#[path = "analyze_composition_cli/dependency_replay.rs"]
mod dependency_replay;

/// FR-850, FR-1044: a handoff whose dependency artifact for `test/part-b`
/// is replaced by another compile's artifact of the same name and different
/// content (its `Capped` is `always holds(c.value <= 2)`) is refused by the
/// handoff admission before any composition is read, as `invalid_package`
/// `missing-name` at the root's guarantee reference, and settles no item.
#[trace("FR-1044-AC-10")]
#[test]
fn a_dependency_artifact_of_the_same_name_and_other_content_is_refused() {
    let body = format!(
        "{}{}",
        clause_text("Local", "", BOUNDED),
        compose("Sys", "interface", "")
    );
    let other = Workspace::new("compose-ac10-foreign-other");
    let other_path = request_for(&other, &body, "always holds(c.value <= 2)", None);
    package_handoff(&other, &other_path);
    let ws = Workspace::new("compose-ac10-foreign");
    let path = request_for(&ws, &body, BOUNDED, None);
    let handoff = package_handoff(&ws, &path);
    let (from, to) = (
        dependency_directory(&other, "test/part-b"),
        dependency_directory(&ws, "test/part-b"),
    );
    let original = std::fs::read(to.join("checked-package.json")).expect("the artifact");
    for file in ["checked-package.json", "identities.json", "equality.json"] {
        std::fs::copy(from.join(file), to.join(file)).expect("the foreign artifact");
    }
    assert_ne!(
        std::fs::read(to.join("checked-package.json")).expect("the artifact"),
        original,
        "the replaced artifact has other content"
    );
    let run = analyze(&handoff);
    let document = run.document();
    assert_eq!(run.exit, 20, "{document}");
    assert_eq!(document["items"], json!([]), "{document}");
    // The root's reference to the guarantee clause names no node of the
    // replaced artifact: the admission refuses the root package there.
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_package", "{document}");
    assert_eq!(diagnostic["cause"], "missing-name", "{document}");
    assert!(
        diagnostic["details"]["path"]
            .as_str()
            .is_some_and(|path| path.contains("/guarantees/")),
        "{document}"
    );
}

/// FSpec FR-322-AC-520 (NI-25, NI-27, NI-28) through `analyze`: the held
/// premise keys a result wrote are restated as written and resolve in the
/// component's graph; an index the component graph does not hold is refused
/// `malformed_wire` at its `node` member, and a key of another package
/// `invalid_runtime_input`/`invalid-value` at the key, before the range
/// check.
#[trace("FSpec-FR-322-AC-520")]
#[test]
fn a_held_premise_key_resolves_in_its_components_graph() {
    let ws = Workspace::new("compose-held");
    let plain = analyze(&request(&ws, &system(), json!([composition("Sys")])));
    let listed = plain.item(0)["request"]["premises"].clone();
    let operand = |premises: &Value| {
        premises[0]["key"]["claim"]["node"]["path"]
            .as_array()
            .expect("a path")
            .iter()
            .position(Value::is_object)
            .expect("an operand segment")
    };
    let at = operand(&listed);
    // The written list, restated, is the item itself.
    let restated = analyze(&request(
        &ws,
        &system(),
        json!([with_premises("Sys", &listed)]),
    ));
    assert_eq!(plain.document()["items"], restated.document()["items"]);
    // An index outside the component graph names its `node` member.
    let mut beyond = listed.clone();
    beyond[0]["key"]["claim"]["node"]["path"][at] = json!({"node": 100_000});
    let run = analyze(&request(
        &ws,
        &system(),
        json!([with_premises("Sys", &beyond)]),
    ));
    let item = run.item(0);
    assert_eq!(
        item["record"]["diagnostic"]["code"], "malformed_wire",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["pointer"],
        format!("/items/0/premises/0/key/claim/node/path/{at}/node"),
        "{item}"
    );
    // FSpec FR-272: `malformed_wire` carries no cause.
    assert!(
        item["record"]["diagnostic"].get("cause").is_none(),
        "{item}"
    );
    // A subject identity of another package is refused at the key, even with
    // an index beyond the graph.
    let mut foreign = beyond.clone();
    foreign[0]["key"]["temporal"]["subject"]["identity"] = json!("other/package using m");
    let run = analyze(&request(
        &ws,
        &system(),
        json!([with_premises("Sys", &foreign)]),
    ));
    let item = run.item(0);
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(cause(&item), "invalid-value", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["pointer"], "/items/0/premises/0/key",
        "{item}"
    );
    // The subject package is checked on every `component-guarantee` key, with
    // or without an index segment (NI-28).
    let mut bare = listed.clone();
    bare[0]["key"]["claim"]["node"]["path"][at] = json!("plain");
    bare[0]["key"]["temporal"]["subject"]["identity"] = json!("other/package using m");
    let run = analyze(&request(
        &ws,
        &system(),
        json!([with_premises("Sys", &bare)]),
    ));
    let item = run.item(0);
    assert_eq!(cause(&item), "invalid-value", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["pointer"], "/items/0/premises/0/key",
        "{item}"
    );
}

/// Restating an assumed guarantee preserves its declaration-owned slot
/// vector; malformed vectors and another guarantee's slot are refused.
#[trace("FR-1044-AC-15", "FR-530-AC-8", "FR-530-AC-10")]
#[test]
fn assumed_premise_slots_round_trip_and_reject_forged_vectors() {
    let ws = Workspace::new("compose-held-assumptions");
    let plain = analyze(&request(&ws, &system(), json!([composition("SysAGRely")])));
    let listed = plain.item(0)["request"]["premises"].clone();
    assert_eq!(listed[1]["key"]["assumptions"], json!([0]));
    assert!(listed[1]["key"]["temporal"]["subject"]
        .get("assumptions")
        .is_none());
    let restated = analyze(&request(
        &ws,
        &system(),
        json!([with_premises("SysAGRely", &listed)]),
    ));
    assert_eq!(
        without_run(&restated.document()["items"]),
        without_run(&plain.document()["items"])
    );
    for forged in [
        json!([1]),
        json!([100_000]),
        json!([0, 0]),
        json!([1, 0]),
        json!([-1]),
        json!([0.5]),
        json!(["0"]),
        json!([true]),
        json!([{"package": "test/part-a", "path": ["Bounded"], "ordinal": 0}]),
        json!({"slot": 0}),
        json!(null),
        json!([]),
    ] {
        let mut changed = listed.clone();
        changed[1]["key"]["assumptions"] = forged.clone();
        let run = analyze(&request(
            &ws,
            &system(),
            json!([with_premises("SysAGRely", &changed)]),
        ));
        let document = run.document();
        assert_eq!(
            document["items"].as_array().expect("items").len(),
            1,
            "{forged}: {document}"
        );
        assert_eq!(
            document["items"][0]["category"], "refusal",
            "{forged}: {document}"
        );
        assert_eq!(
            document["items"][0]["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{forged}: {document}"
        );
    }
    for member in ["assumptions", "unknown"] {
        let mut extra = listed.clone();
        extra[1]["key"]["temporal"]["subject"][member] = json!([0]);
        let run = analyze(&request(
            &ws,
            &system(),
            json!([with_premises("SysAGRely", &extra)]),
        ));
        let document = run.document();
        assert_eq!(
            document["items"].as_array().expect("items").len(),
            1,
            "{member}: {document}"
        );
        assert_eq!(
            document["items"][0]["category"], "refusal",
            "{member}: {document}"
        );
    }
}

/// A step relation, a hyperproperty and a schedulability claim beside the
/// system, one per non-composition claim family the Counter fixture can hold
/// (probabilistic, state-graph and refinement claims need other models).
const FAMILIES: &str =
    "relation Det using v over (x: M::Counter::inc, y: M::Counter::inc) { true }\n\
     hyper Hy using t0 over behaviours (c: M::Counter) \
     forall trace a of M { always holds(c.value @ a = c.value @ a) }\n\
     dimension Time;\nunit ms : Time = rational(1, 1);\n\
     taskset Ts {\ntask a periodic 10 ms deadline 10 ms wcet 5 ms priority 1 lo;\n}\n\
     schedulable Sch on Ts under edf;\n";

/// FR-940-AC-64: a `composition` selection over a state clause, a temporal clause,
/// a step relation, a hyperproperty and a schedulability claim settles `inapplicable-kind` on both routes,
/// equal to the source route's ordered items and exit.
#[trace("FR-940-AC-64")]
#[test]
fn package_composition_over_non_composition_routes_matches_the_source() {
    let ws = Workspace::new("compose-package-inapplicable-routes");
    let body = format!("{}{}{FAMILIES}", system(), crate::counter::CONTRACT);
    let path = request_for(
        &ws,
        &body,
        BOUNDED,
        Some(json!([
            composition("CanInc"),
            composition("Inc"),
            composition("Local"),
            composition("Det"),
            composition("Hy"),
            composition("Sch")
        ])),
    );
    // A taskset needs the temporal-complete profile, declared in the header.
    let program = String::from_utf8(std::fs::read(ws.path("program.fsl")).expect("program"))
        .expect("utf8")
        .replace(
            "import \"test/part-a\"",
            "profile tc = \"filament.temporal.complete/v1\";\nimport \"test/part-a\"",
        );
    ws.write("program.fsl", program.as_bytes());
    let handoff = package_handoff(&ws, &path);
    let by_source = analyze(&path);
    let by_package = analyze(&handoff);
    let source_document = by_source.document();
    let package_document = by_package.document();
    assert_eq!(package_document["items"], source_document["items"]);
    assert_eq!(by_package.exit, by_source.exit);
    let items = package_document["items"].as_array().expect("items");
    assert_eq!(items.len(), 6, "{package_document}");
    for item in items {
        assert_eq!(cause(item), "inapplicable-kind", "{item}");
    }
}

/// The `test/system-scope` unit: `SysAGSubj` over components whose subjects
/// have other effective contracts, `SysAGWindow` over a guarantee of another
/// item kind, and `SysAGLive` over a liveness guarantee with no fairness.
const SYSTEM_SCOPE: &str = "compose SysAGSubj rule assume-guarantee { \
     component PA from A using M; component PC from C using M; \
     guarantee PA::Bounded; guarantee PC::Capped; rely PC::Capped on PA::Bounded; }\n\
     compose SysAGWindow rule assume-guarantee { \
     component PA from A using M; component PW from W using M; \
     guarantee PA::Bounded; guarantee PW::Window; }\n\
     compose SysAGLive rule assume-guarantee { \
     component PA from A using M; component PG from G using M; \
     guarantee PA::Bounded; guarantee PG::Grows; }\n";

/// A request over `test/system-scope` selecting `items`.
fn scope_request(ws: &Workspace, items: Value) -> PathBuf {
    ws.write("part-a.fsl", library(BOUNDED, "Bounded").as_bytes());
    ws.write(
        "part-c.fsl",
        crate::counter::unit_text(&format!(
            "{}pre CanInc using v on M::Counter::inc {{ self.value < 3 }}\n",
            clause_text("Capped", "", BOUNDED)
        ))
        .as_bytes(),
    );
    ws.write(
        "part-w.fsl",
        crate::counter::unit_text_with_profiles(
            crate::counter::PACKAGE,
            "profile w0 = \"filament.temporal.event-position.false-extension/v1\";\n",
            "temporal Window using w0 over (c: M::Counter) clock \"model-steps\" \
             on origin { always[0,4] holds(c.value <= 3) }\n",
        )
        .as_bytes(),
    );
    ws.write(
        "part-g.fsl",
        crate::counter::unit_text(
            "temporal Grows using t0 over (c: M::Counter) clock \"model-steps\" \
             on origin { eventually holds(c.value = 3) }\n",
        )
        .as_bytes(),
    );
    let body = format!("{}{SYSTEM_SCOPE}", clause_text("Local", "", BOUNDED));
    let program = program(&body).replace(
        "import \"test/part-b\" as B;\n",
        "import \"test/part-c\" as C;\nimport \"test/part-w\" as W;\nimport \"test/part-g\" as G;\n",
    );
    ws.write("program.fsl", program.as_bytes());
    ws.write("model.json", &document(false));
    ws.write("start.json", &counter_snapshot(&[("a", 0)]));
    let mut request = request_members(Some(items));
    request["invocation"] = caller_invocation();
    let member = |identity: &str, file: &str| {
        json!({"identity": identity, "source": {"file": file, "authority": "test",
            "identity": file, "document": "Component", "formal_revision": 1}})
    };
    request["libraries"] = json!([
        member("test/part-a", "part-a.fsl"),
        member("test/part-c", "part-c.fsl"),
        member("test/part-w", "part-w.fsl"),
        member("test/part-g", "part-g.fsl"),
    ]);
    let document = json!({"format": "native-analyze/1", "request": request});
    ws.write("analyze.json", document.to_string().as_bytes())
}

/// Asserts `item` is AG-1's scope answer for `reason`: `unsupported` by
/// disposition, no backend, naming kind `composition` and form
/// `assume-guarantee`.
fn assert_scope_answer(item: &Value, reason: &str) {
    assert_unsupported_composition(item);
    let detail = &item["record"]["diagnostic"]["detail"];
    assert_eq!(detail["form"], "assume-guarantee", "{item}");
    assert_eq!(detail["reason"], reason, "{item}");
}

/// FR-1044-AC-17: a shared-subject edge between subjects of other effective
/// contracts, and a guarantee of another item kind, are outside AG-1's
/// scope: each settles `unsupported` at `S4` with no premise item. The
/// `package` handoff of each request settles the same item.
#[trace("FR-1044-AC-17", "TC-3307")]
#[test]
fn a_composition_outside_the_rule_scope_settles_unsupported_before_its_premises() {
    for (name, reason) in [("SysAGSubj", "subject"), ("SysAGWindow", "item-kind")] {
        let ws = Workspace::new(&format!("compose-ac17-{reason}"));
        let path = scope_request(&ws, json!([composition(name)]));
        let run = analyze(&path);
        let document = run.document();
        let items = document["items"].as_array().expect("items");
        assert_eq!(items.len(), 1, "no premise item: {document}");
        assert_scope_answer(&items[0], reason);
        let detail = &items[0]["record"]["diagnostic"]["detail"];
        if name == "SysAGSubj" {
            assert_eq!(
                detail["edge"],
                json!(["PC::Capped", "PA::Bounded"]),
                "{document}"
            );
        } else {
            assert_eq!(detail["guarantee"], "PW::Window", "{document}");
        }
        assert_eq!(document["last_stage"], "S4", "{document}");
        assert_eq!(run.exit, 21, "{document}");
        let by_package = analyze(&package_handoff(&ws, &path));
        assert_eq!(by_package.document()["items"], document["items"]);
        assert_eq!(by_package.exit, run.exit);
    }
}

/// FR-1044-AC-19: EN-1 refutes `Grows` by a lasso that repeats `inc` at
/// `value = 0`, which has no closure stutter step and misses no conclusion
/// fairness, so it is real and `SysAGLive` is refuted with it. The
/// refutation is certified by replay, not by its producer: analyze settles
/// EN-1's `Grows` refuted only after the certificate-check replay
/// reproduces the lasso it wrote, and the native item carries that
/// reproduced lasso and replay, with no certification of its own.
#[trace("FR-1044-AC-19", "TC-3307", "FR-289-AC-3", "FR-940-AC-64")]
#[test]
fn a_real_liveness_refutation_refutes_the_composition() {
    let ws = Workspace::new("compose-ac19-live");
    let path = scope_request(&ws, json!([composition("SysAGLive")]));
    let source = analyze(&path);
    let package = analyze(&package_handoff(&ws, &path));
    assert_eq!(
        without_run(&source.document()["items"]),
        without_run(&package.document()["items"]),
        "source: {}; package: {}",
        source.document(),
        package.document()
    );
    for run in [source, package] {
        let document = run.document();
        let items = document["items"].as_array().expect("items");
        assert_eq!(items.len(), 3, "{document}");
        assert_eq!(items[2]["claim_name"], "Grows", "{document}");
        assert_eq!(label(&items[2]), "refuted", "{document}");
        assert_eq!(items[2]["record"]["backend"], "en-1", "{document}");
        let replayed = json!({"target": {"state_clause": "Grows"}, "reproduced": true});
        assert_eq!(items[2]["replay"], replayed, "{document}");
        let item = &items[0];
        assert_eq!(label(item), "refuted", "{document}");
        assert_eq!(item["record"]["backend"], "fsl-composition", "{document}");
        assert_eq!(item["replay"], replayed, "{document}");
        assert!(item["record"].get("certification").is_none(), "{document}");
        assert!(item["certificate"].is_null(), "{document}");
        assert_eq!(
            item["counterexample"], items[2]["counterexample"],
            "{document}"
        );
        let lasso = item["counterexample"]["loop"].as_array().expect("a lasso");
        assert!(
            lasso
                .iter()
                .all(|step| step["transition"]["type"] != "closure-stutter"),
            "{document}"
        );
        assert!(item["discharge"].is_object(), "{document}");
        assert_eq!(run.exit, 10, "{document}");
    }
}

/// FR-1044-AC-18: the native item's `discharge` carries the run's request
/// member, AG-1's order, empty fairness and environment, and per component
/// entry its premise item, subject documents and certificate.
#[trace("FR-1044-AC-18", "FR-1044-AC-19", "TC-3307")]
#[test]
fn the_discharge_names_the_run_premises_and_documents() {
    let ws = Workspace::new("compose-ac18");
    let run = analyze(&request(&ws, &system(), json!([composition("SysAGRely")])));
    let document = run.document();
    let item = &document["items"][0];
    assert_native_proved(item);
    let discharge = &item["discharge"];
    assert_eq!(discharge["order"], json!([0, 1]), "{document}");
    assert_eq!(discharge["fairness"], json!([]), "{document}");
    assert_eq!(discharge["environment"], json!([]), "{document}");
    let start = std::fs::read(ws.path("start.json")).expect("the snapshot reads");
    for (slot, premise) in [(0, 1), (1, 2)] {
        let entry = discharge_entry(item, slot);
        assert_eq!(entry["premise"]["request_index"], premise, "{document}");
        assert_eq!(
            entry["premise"]["key"], item["request"]["premises"][slot]["key"],
            "{document}"
        );
        let documents = entry["documents"].as_array().expect("documents");
        assert_eq!(documents.len(), 1, "{document}");
        assert_eq!(
            documents[0]["digest"],
            fsl_replay::planner::content_digest(&start),
            "{document}"
        );
        // The digest of the certificate EN-1's proved premise item carries,
        // where the planner's FR-492 entry is `null`: that route's premise
        // result carries no certificate bytes.
        let certificate = &document["items"][premise]["certificate"];
        assert!(certificate.is_object(), "{document}");
        assert_eq!(
            entry["certificate"],
            json!(fsl_replay::planner::canonical_digest(certificate)
                .expect("a canonical certificate")),
            "{document}"
        );
    }
}

/// The content digest of the canonical RFC 8785 bytes of the request
/// document at `path`.
fn request_digest(path: &std::path::Path) -> String {
    let document: Value =
        serde_json::from_slice(&std::fs::read(path).expect("the request reads")).expect("JSON");
    fsl_replay::planner::canonical_digest(&document).expect("a canonical request")
}

/// FR-1044-AC-18: through the CLI, on the source route and on the `package`
/// handoff, the native item's `discharge.run` is the content digest of the
/// canonical bytes of the request document that run read.
#[trace("FR-1044-AC-18", "TC-3307")]
#[test]
fn the_discharge_run_is_the_digest_of_the_request_read() {
    let ws = Workspace::new("compose-ac18-run");
    let path = request(&ws, &system(), json!([composition("SysAGRely")]));
    let handoff = package_handoff(&ws, &path);
    for (route, request) in [("source", &path), ("package", &handoff)] {
        let run = analyze(request);
        let document = run.document();
        let item = &document["items"][0];
        assert_native_proved(item);
        assert_eq!(
            item["discharge"]["run"],
            json!({"digest": request_digest(request)}),
            "{route}: {document}"
        );
    }
    assert_ne!(request_digest(&path), request_digest(&handoff));
}

/// FR-1044-AC-14: a `package` handoff of `SysAGRely` settles its native
/// composition under the request's selected certification policy, as the
/// source route does, and each discharge entry names the subject documents
/// its premise ran over.
#[trace("FR-1044-AC-14", "FR-1052-AC-12", "TC-3307")]
#[test]
fn the_package_route_settles_under_the_selected_certification_policy() {
    let ws = Workspace::new("compose-ac14-policy");
    let path = request(&ws, &system(), json!([composition("SysAGRely")]));
    let mut source: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request reads")).expect("JSON");
    source["request"]["require_certified"] = json!(true);
    let path = ws.write("analyze.json", source.to_string().as_bytes());
    let handoff = package_handoff(&ws, &path);
    let mut package: Value =
        serde_json::from_slice(&std::fs::read(&handoff).expect("the handoff reads")).expect("JSON");
    assert_eq!(package["request"]["require_certified"], true, "{package}");
    package["request"]["require_certified"] = json!(false);
    let admitting = ws.write("analyze-package-admit.json", package.to_string().as_bytes());
    let by_source = analyze(&path);
    let by_package = analyze(&handoff);
    let source_item = &by_source.document()["items"][0];
    let package_item = &by_package.document()["items"][0];
    assert_eq!(label(package_item), "inconclusive", "{package_item}");
    assert_eq!(
        package_item["record"]["cause"]["kind"], "proof-not-certified",
        "{package_item}"
    );
    assert_eq!(
        package_item["record"], source_item["record"],
        "{package_item}"
    );
    assert_eq!(by_package.exit, by_source.exit);
    let start = std::fs::read(ws.path("start.json")).expect("the snapshot reads");
    for slot in [0, 1] {
        let documents = discharge_entry(package_item, slot)["documents"]
            .as_array()
            .expect("documents");
        assert_eq!(documents.len(), 1, "{package_item}");
        assert_eq!(
            documents[0]["digest"],
            fsl_replay::planner::content_digest(&start),
            "{package_item}"
        );
    }
    // The same handoff that does not require certification proves it.
    assert_native_proved(&analyze(&admitting).document()["items"][0]);
}

/// FR-1044-AC-20: `SysCycleAG` with the guarantee-powerset profile selected
/// and held settles as AC-6 states: the cycle's answer, no premise item and
/// no provider request.
#[trace("FR-1044-AC-20", "TC-3307")]
#[test]
fn a_cycle_under_a_selected_composition_profile_settles_as_any_cycle() {
    let ws = Workspace::new("compose-ac20");
    let body = format!(
        "{}compose SysCycleAGP rule assume-guarantee using P {{ {COMPONENTS}{MUTUAL} }}\n",
        clause_text("Local", "", BOUNDED)
    );
    let path = request_for(&ws, &body, BOUNDED, Some(json!([provided("SysCycleAGP")])));
    let program = std::fs::read_to_string(ws.path("program.fsl")).expect("the unit reads");
    ws.write(
        "program.fsl",
        program
            .replace(
                "profile t0 = \"filament.temporal.infinite-trace/v1\";\n",
                "profile t0 = \"filament.temporal.infinite-trace/v1\";\n\
                 profile P = \"filament.composition.guarantee-powerset/v1\";\n",
            )
            .as_bytes(),
    );
    let seen = Seen::default();
    let run = analyze_with_providers(
        &path,
        vec![composition_provider(&seen, fixed(ProviderVerdict::Proved))],
    );
    let document = run.document();
    let items = document["items"].as_array().expect("items");
    assert_eq!(items.len(), 1, "no premise item: {document}");
    assert_cycle_answer(&items[0], "SysCycleAGP");
    assert!(
        seen.lock().expect("the record lock").is_empty(),
        "{document}"
    );
    assert_eq!(run.exit, 21, "{document}");
}

/// The FSpec FR-521 `axes` object: `activation`, `execution`, `truth` and
/// `settlement`, `None` written as `null`.
fn axes(activation: &str, execution: Option<&str>, truth: Option<&str>, settlement: &str) -> Value {
    json!({
        "activation": activation,
        "execution": execution,
        "truth": truth,
        "settlement": settlement,
    })
}

/// FSpec FR-521-AC-2: a composition item has an activation scope, so the
/// `unsupported` cycle answer carries the disposition row's axes
/// `unavailable`/`null`/`null`/`unavailable`, which FSpec FR-489's cycle row
/// (basis `unavailable`) and FR-520 (`axes.settlement` is the basis) agree on.
#[trace("FR-622-AC-3", "FSpec-FR-521-AC-2")]
#[test]
fn a_cycle_composition_item_carries_unavailable_axes() {
    let ws = Workspace::new("compose-axes-cycle");
    let run = analyze(&request(&ws, &system(), json!([composition("SysCycleAG")])));
    let item = &run.document()["items"][0];
    assert_cycle_answer(item, "SysCycleAG");
    assert_eq!(
        item["axes"],
        axes("unavailable", None, None, "unavailable"),
        "{item}"
    );
}

/// FSpec FR-176-AC-8 and FR-489's `Settlement` table: a composition proved
/// by rule AG-1 settles by `decisive-witness`, its premise discharge record,
/// not by a closed scope of its own.
#[trace("FSpec-FR-176-AC-8", "FSpec-FR-489-AC-3")]
#[test]
fn a_proved_composition_settles_by_decisive_witness() {
    let ws = Workspace::new("compose-axes-proved");
    let run = analyze(&request(&ws, &system(), json!([composition("SysAGRely")])));
    let item = &run.document()["items"][0];
    assert_native_proved(item);
    assert_eq!(item["axes"]["settlement"], "decisive-witness", "{item}");
}

/// `SysAGFenced`: `PA::Fenced` is conditional on weak fairness of
/// `M::Counter::inc`, which the composition never supplies, so its fairness
/// premise stays undischarged.
const AG_FENCED: &str = "compose SysAGFenced rule assume-guarantee { \
     component PA from A using M; component PB from B using M; \
     guarantee PA::Fenced; guarantee PB::Capped; }\n";

/// The document of `items` over `test/system` with `SysAGFenced`, its
/// request's `require_certified` set to `certified`.
fn axes_run(ws: &Workspace, items: Value, certified: bool) -> Value {
    let body = format!("{}{AG_FENCED}", system());
    let path = request(ws, &body, items);
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("the request reads")).expect("JSON");
    document["request"]["require_certified"] = json!(certified);
    let path = ws.write("analyze.json", document.to_string().as_bytes());
    analyze(&path).document()
}

/// FR-622-AC-5 over every outcome a composition item settles with: each
/// carries `axes`, the FSpec FR-521 row of its label, with a natively
/// settled composition's `settlement` the FSpec FR-489 basis of its label.
/// Each expected value is derived from those tables, not from a run.
#[trace("FR-622-AC-5", "FR-622-AC-3", "FSpec-FR-521-AC-2", "FSpec-FR-176-AC-8")]
#[trace("FSpec-FR-489-AC-3", "FSpec-FR-489-AC-4", "FSpec-FR-489-AC-12")]
#[test]
fn every_composition_outcome_carries_its_axes() {
    let proved = axes(
        "active",
        Some("completed"),
        Some("true"),
        "decisive-witness",
    );
    let refuted = axes(
        "active",
        Some("completed"),
        Some("false"),
        "decisive-counterexample",
    );
    let inconclusive = axes("active", Some("completed"), None, "unsettled");
    let unavailable = axes("unavailable", None, None, "unavailable");
    let ws = Workspace::new("compose-axes-table");
    let rows: [(&str, Value, &str, Option<&str>, &Value); 9] = [
        // FR-489 "Every premise discharged": `proved`, `decisive-witness`;
        // the FR-622 composition exception to FR-521's `closed-scope`.
        (
            "SysAGRely",
            axes_run(&ws, json!([composition("SysAGRely")]), false),
            "proved",
            None,
            &proved,
        ),
        // FR-489 "real counterexample": `refuted`, `decisive-counterexample`;
        // FR-521's `refuted` row.
        (
            "SysAGLive",
            analyze(&scope_request(&ws, json!([composition("SysAGLive")]))).document(),
            "refuted",
            None,
            &refuted,
        ),
        // FR-489 "Interface mismatch": `refuted`, `decisive-counterexample`.
        (
            "SysAbsent",
            axes_run(&ws, json!([composition("SysAbsent")]), false),
            "refuted",
            None,
            &refuted,
        ),
        // FR-489 "no supplied guarantee discharges": `inconclusive`,
        // `unsettled`, `premise-unproved`; FR-521's `inconclusive` row.
        (
            "SysAGFenced",
            axes_run(&ws, json!([composition("SysAGFenced")]), false),
            "inconclusive",
            Some("premise-unproved"),
            &inconclusive,
        ),
        // FR-520 `require_certified`: an uncertified proof settles
        // `inconclusive` `proof-not-certified`; FR-521's `inconclusive` row,
        // and FR-489's `unsettled` basis of that label.
        (
            "SysAGRely",
            axes_run(&ws, json!([composition("SysAGRely")]), true),
            "inconclusive",
            Some("proof-not-certified"),
            &inconclusive,
        ),
        // FR-489 cycle row: `unsupported`, `unavailable`; FR-521's
        // disposition row.
        (
            "SysCycleAG",
            axes_run(&ws, json!([composition("SysCycleAG")]), false),
            "unsupported",
            None,
            &unavailable,
        ),
        // FR-489 "outside rule AG-1's scope": `unsupported`, `unavailable`.
        (
            "SysAGSubj",
            analyze(&scope_request(&ws, json!([composition("SysAGSubj")]))).document(),
            "unsupported",
            None,
            &unavailable,
        ),
        (
            "SysAGWindow",
            analyze(&scope_request(&ws, json!([composition("SysAGWindow")]))).document(),
            "unsupported",
            None,
            &unavailable,
        ),
        // FR-489 "unsupported composition rule": `unsupported`,
        // `unavailable`.
        (
            "Sys",
            axes_run(&ws, json!([composition("Sys")]), false),
            "unsupported",
            None,
            &unavailable,
        ),
    ];
    for (name, document, expected, cause, expected_axes) in rows {
        let item = &document["items"][0];
        assert_eq!(item["claim_name"], name, "{document}");
        assert_eq!(label(item), expected, "{name}: {document}");
        if let Some(cause) = cause {
            assert_eq!(item["record"]["cause"]["kind"], cause, "{name}: {item}");
        }
        assert_eq!(&item["axes"], expected_axes, "{name}: {item}");
    }
}
