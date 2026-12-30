// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-750 and FR-751 (TC-2100, TC-2101), FSpec FR-652 (TC-1605) and FSpec
//! FR-193-AC-23 (TC-373): hybrid items requested through `native-analyze/1`
//! documents (FR-620) and settled through the command adapter's analyze
//! entry, `fsl_command::command::analyze_with_providers` (FR-635), with
//! fixture hybrid providers registered as the caller's providers. The outcome
//! is FR-621's document: each item's `record` (`result`, `basis` or `cause`,
//! `certification`, `backend`), its `counterexample` and `replay`, and its
//! `certificate` (`accepted`, `rule`, `at`, `form`).
//!
//! The in-process fixture providers are made by `Engine::hybrid` (FR-750).
//! The process providers (`Engine::hybrid_process`) run as a real child process
//! and are tested in `tools/fsl-hybrid-test-provider`.

use fsl_semantics::check::capability_wire;
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use filament_exact::{Bounds, Origin, Rational, Role, StorageBudget};
use fsl_analyze::analyze::Engine;
use fsl_analyze::provider::{HybridAnswer, HybridProvider, HybridSolveRequest, HybridVerdict};
use fsl_foundation::{identity_text::WireLimits, SourceIdentity};
use fsl_replay::settle::replay_result_function_json;
use fsl_replay::{ExactReplay, HybridReplayBounds};
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_identifier, fixture_storage, prelude::*,
};
use fsl_semantics::check::ModeIndex;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze_with_providers, Run, Workspace};

fn copied_hybrid_occurrence(
    identity: &filament_exact::NodeKey,
    claim: &filament_exact::Origin,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> filament_semantic_value::provenance::OccurrenceKey {
    let role = Role::construct(claim.role().as_str().to_owned(), bounds, storage)
        .expect("fixture hybrid role copies within bounds");
    let origin = Origin::construct(role, claim.ordinal(), bounds, storage)
        .expect("fixture hybrid origin copies within bounds");
    filament_semantic_value::provenance::OccurrenceKey::new(
        fsl_foundation::node_wire::node_key_from_view(identity.view(), bounds, storage)
            .expect("fixture hybrid identity copies within bounds"),
        origin,
    )
}

fn replay(
    wire: fsl_replay::ReplayRequestWire,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let fixture = FixtureContext::new();
    let packages = fsl_model_intake::package_input_from_documents(
        wire.documents.iter().map(Vec::as_slice),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the replay fixture's model documents admit");
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    fsl_replay::replay(fsl_replay::ReplayJob::new(
        fsl_replay::decode_replay_request(wire, limits),
        &packages,
        limits,
        &mut exec,
        &mut output_owner,
        fixture.storage(),
    ))
}

/// FR-447's `Braking` without `t`; `claims` follow the declaration.
pub(crate) fn braking(claims: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Braking using p {{\n\
           mode Moving invariant {{ v >= 0 and v <= 20 and a >= 1 and a <= 2 }}\n\
             flow {{ v' = -a; a' = 0; }}\n\
             transition to Stopped when {{ v = 0 }} reset {{ v = 0 }};\n\
           mode Stopped invariant {{ v = 0 }}\n\
             flow {{ v' = 0; a' = 0; }}\n\
         }}\n{claims}"
    )
}

/// A `model-time` temporal claim `name` over `Braking` with `formula`.
pub(crate) fn claim(name: &str, formula: &str) -> String {
    format!(
        "temporal {name} using p over (h: Braking) clock \"model-time\" \
         on origin {{ {formula} }}\n"
    )
}

/// `SlowEnough` (holds within horizon 10) and `TooSlow` (violated).
pub(crate) fn braking_pair() -> String {
    braking(&format!(
        "{}{}",
        claim("SlowEnough", "always [0, 10] holds(h.v < 30)"),
        claim("TooSlow", "always [0, 10] holds(h.v > 5)")
    ))
}

/// Write `unit` and a `native-analyze/1` document over it with `items` and
/// the extra request members `extra`; returns the document's path.
pub(crate) fn request(ws: &Workspace, unit: &str, items: Value, extra: Value) -> PathBuf {
    ws.write("unit.fsl", unit.as_bytes());
    let mut request = json!({
        "program": {"source": {"file": "unit.fsl", "authority": "test",
            "identity": "hybrid-unit", "document": "HybridUnit", "formal_revision": 1}},
        "items": items,
    });
    for (key, value) in extra.as_object().into_iter().flatten() {
        request[key] = value.clone();
    }
    let document = json!({"format": "native-analyze/1", "request": request});
    ws.write("analyze.json", document.to_string().as_bytes())
}

/// Analyze `unit`'s `items` with `providers` beside the command adapter's
/// engine set and return the first outcome item.
pub(crate) fn first_item(
    name: &str,
    unit: &str,
    items: Value,
    extra: Value,
    providers: Vec<Engine>,
) -> (Run, Value) {
    let ws = Workspace::new(name);
    let run = analyze_with_providers(&request(&ws, unit, items, extra), providers);
    let item = run.item(0);
    (run, item)
}

/// Analyze a hybrid item with the request's opt-in certificate checking and
/// export enabled, preserving any other request members in `extra`.
fn first_checked_item(
    name: &str,
    unit: &str,
    items: Value,
    mut extra: Value,
    providers: Vec<Engine>,
) -> (Run, Value) {
    extra
        .as_object_mut()
        .expect("extra request members are an object")
        .insert("evidence".to_owned(), json!("checked"));
    first_item(name, unit, items, extra, providers)
}

/// The first value under `key` anywhere in `value`, depth first.
pub(crate) fn find<'v>(value: &'v Value, key: &str) -> Option<&'v Value> {
    match value {
        Value::Object(map) => map
            .get(key)
            .or_else(|| map.values().find_map(|inner| find(inner, key))),
        Value::Array(items) => items.iter().find_map(|inner| find(inner, key)),
        _ => None,
    }
}

/// What an [`answering`] provider was asked: how often, and the options and
/// deadline of each request.
type Asked = (BTreeMap<String, String>, Option<u64>);

#[derive(Debug, Default)]
pub(crate) struct Seen {
    pub(crate) calls: AtomicUsize,
    pub(crate) requests: Mutex<Vec<Asked>>,
}

impl Seen {
    pub(crate) fn calls(&self) -> usize {
        self.calls.load(Ordering::SeqCst)
    }

    /// The options and deadline of every request, in order.
    pub(crate) fn requests(&self) -> Vec<Asked> {
        self.requests
            .lock()
            .expect("the log is not poisoned")
            .clone()
    }
}

type Answer = Box<dyn Fn(&HybridSolveRequest<'_>) -> HybridAnswer + Send + Sync>;

/// A hybrid provider that answers by `answer` and records what it was asked.
struct AnsweringProvider {
    seen: Arc<Seen>,
    answer: Answer,
}

impl std::fmt::Debug for AnsweringProvider {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("AnsweringProvider")
    }
}

impl HybridProvider for AnsweringProvider {
    fn solve(
        &self,
        request: &HybridSolveRequest<'_>,
        _cancel: &filament_exact::Cancel,
    ) -> HybridAnswer {
        self.seen.calls.fetch_add(1, Ordering::SeqCst);
        self.seen
            .requests
            .lock()
            .expect("the log is not poisoned")
            .push((request.options.clone(), request.deadline_ms));
        (self.answer)(request)
    }
}

/// The in-process hybrid fixture `id` whose provider answers every item with
/// the FSpec FR-331 result entry `entry`: `Engine::hybrid` over a descriptor
/// with `dynamics` `["hybrid"]`.
pub(crate) fn hybrid_fixture(id: &str, entry: &Value) -> Engine {
    answering(id, entry_answer(entry.clone())).0
}

/// The answer that reads `entry` against its own `counterexamples`.
pub(crate) fn entry_answer(entry: Value) -> impl Fn(&HybridSolveRequest<'_>) -> HybridAnswer {
    move |request| {
        let counterexamples = entry["counterexamples"]
            .as_array()
            .map_or(&[][..], Vec::as_slice);
        HybridAnswer::read_entry(
            &entry,
            counterexamples,
            request.input.source_graph().unwrap(),
            request.input.claim(),
            request.wire,
        )
        .unwrap_or_else(|refusal| panic!("the fixture entry is read: {refusal}"))
    }
}

/// The in-process hybrid fixture `id` answering by `answer`, with the log of
/// what it was asked.
pub(crate) fn answering(
    id: &str,
    answer: impl Fn(&HybridSolveRequest<'_>) -> HybridAnswer + Send + Sync + 'static,
) -> (Engine, Arc<Seen>) {
    answering_party(id, answer, fsl_route::ProviderParty::FirstParty)
}

fn answering_party(
    id: &str,
    answer: impl Fn(&HybridSolveRequest<'_>) -> HybridAnswer + Send + Sync + 'static,
    party: fsl_route::ProviderParty,
) -> (Engine, Arc<Seen>) {
    let seen = Arc::new(Seen::default());
    let engine = build_hybrid_party(
        id,
        Box::new(AnsweringProvider {
            seen: Arc::clone(&seen),
            answer: Box::new(answer),
        }),
        party,
    )
    .unwrap_or_else(|error| panic!("the fixture engine is made: {error}"));
    (engine, seen)
}

fn build_hybrid(id: &str, provider: Box<dyn HybridProvider>) -> Result<Engine, String> {
    build_hybrid_party(id, provider, fsl_route::ProviderParty::FirstParty)
}

fn build_hybrid_party(
    id: &str,
    provider: Box<dyn HybridProvider>,
    party: fsl_route::ProviderParty,
) -> Result<Engine, String> {
    let descriptor = descriptor_of_party(
        &json!({"backend": id, "dynamics": ["hybrid"],
        "advertises": [{"kind": "temporal-satisfaction", "mode": "bounded"},
            {"kind": "temporal-satisfaction", "mode": "unbounded"}],
        "options": ["step"],
        "bounds": {"max_solver_steps": 1000, "max_solver_time": 1}}),
        party,
    )?;
    Engine::hybrid(descriptor, provider).map_err(|error| error.to_string())
}

/// The routed descriptor of the FSpec FR-331 descriptor `descriptor`.
pub(crate) fn descriptor_of(descriptor: &Value) -> Result<fsl_route::BackendDescriptor, String> {
    descriptor_of_party(descriptor, fsl_route::ProviderParty::FirstParty)
}

fn descriptor_of_party(
    descriptor: &Value,
    party: fsl_route::ProviderParty,
) -> Result<fsl_route::BackendDescriptor, String> {
    let id = descriptor["backend"].as_str().unwrap_or("hybrid-fixture");
    let pairs: Vec<(String, String)> = descriptor["advertises"]
        .as_array()
        .into_iter()
        .flatten()
        .map(|pair| {
            (
                pair["kind"].as_str().unwrap_or_default().to_owned(),
                pair["mode"].as_str().unwrap_or_default().to_owned(),
            )
        })
        .collect();
    let labels: Vec<&str> = descriptor["dynamics"]
        .as_array()
        .into_iter()
        .flatten()
        .filter_map(Value::as_str)
        .collect();
    let bound = |name: &str| descriptor["bounds"][name].as_u64();
    fsl_route::descriptor_from_manifest_with_dynamics(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(id)),
        fsl_route::ProviderOrigin::Linked,
        party,
        pairs
            .iter()
            .map(|(kind, mode)| (Some(kind.as_str()), Some(mode.as_str()))),
        fsl_route::ManifestMembers {
            domains: Some(&["integer"]),
            fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
            ..fsl_route::ManifestMembers::default()
        },
        Some(fsl_route::DynamicsMember::List(&labels)),
        Some(fsl_route::SolverBounds {
            max_solver_steps: bound("max_solver_steps"),
            max_solver_time: bound("max_solver_time"),
        }),
    )
    .map(|routed| {
        routed.with_options(
            descriptor["options"]
                .as_array()
                .into_iter()
                .flatten()
                .filter_map(|name| name.as_str().map(|name| (name.to_owned(), String::new()))),
        )
    })
    .map_err(|refusal| format!("{refusal:?}"))
}

/// `Engine::hybrid` over the FSpec FR-331 descriptor `descriptor`, its error
/// rendered as text (FR-750).
pub(crate) fn hybrid_engine(descriptor: &Value) -> Result<Engine, String> {
    Engine::hybrid(
        descriptor_of(descriptor)?,
        Box::new(AnsweringProvider {
            seen: Arc::default(),
            answer: Box::new(|_| panic!("the engine is only built, never asked")),
        }),
    )
    .map_err(|error| error.to_string())
}

/// The exact rational `text` (`n` or `n/d`) as FSpec FR-193's
/// `{numerator, denominator}` object.
pub(crate) fn rational(text: &str) -> Value {
    let (numerator, denominator) = text.split_once('/').unwrap_or((text, "1"));
    json!({"numerator": numerator, "denominator": denominator})
}

pub(crate) fn interval(lower: &str, upper: &str) -> Value {
    json!({"lower": rational(lower), "upper": rational(upper)})
}

fn inductive_entry(moving_v_upper: &str) -> Value {
    json!({"request_index": 0, "result": "proved", "certification": "uncertified",
        "basis": {"type": "inductive-solver", "method": "inductive-enclosure"},
        "certificate": {"type": "inductive-enclosure", "boxes": {
            "Moving": {"v": interval("0", moving_v_upper), "a": interval("1", "2")},
            "Stopped": {"v": interval("0", "0"), "a": interval("1", "2")}}}})
}

fn named(claim: &str, backend: &str) -> Value {
    json!([{"claim": claim, "backend": backend}])
}

fn from_source_and_package(
    workspace: &str,
    unit: &str,
    items: Value,
    extra: Value,
    providers: impl Fn() -> Vec<Engine>,
) -> (Run, Run) {
    use crate::analyze_cli_support::{package_selection_named, HANDOFF};
    let ws = Workspace::new(workspace);
    let source_path = request(&ws, unit, items, extra);
    let document: Value = serde_json::from_slice(&std::fs::read(&source_path).unwrap()).unwrap();
    let mut members = document["request"].clone();
    members["models"] = json!([]);
    let (package, _) = package_selection_named(&ws, &members, "hybrid-unit");
    let source = analyze_with_providers(&source_path, providers());
    std::fs::remove_file(ws.path("unit.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": package})
            .to_string()
            .as_bytes(),
    );
    let package = analyze_with_providers(&path, providers());
    (source, package)
}

#[test]
#[trace("FR-447-AC-4", "FR-447-AC-20", "FR-751-AC-1")]
fn inventory_hybrid_model_compares_the_certified_source_result() {
    let unit = braking(&format!(
        "{}{}",
        claim("Bounded", "always holds(h.v < 30)"),
        claim("TooSlow", "always [0, 10] holds(h.v > 5)"),
    ));
    let providers = || vec![Engine::hybrid_reference().unwrap()];
    for (name, result, exit) in [("Bounded", "proved", 0), ("TooSlow", "refuted", 10)] {
        let (source, package) = from_source_and_package(
            &format!("package-hybrid-{name}"),
            &unit,
            named(name, "fsl-hybrid-reference"),
            json!({"evidence": "checked"}),
            providers,
        );
        assert_eq!(source.exit, exit, "{}", source.document());
        assert_eq!(package.exit, exit, "{}", package.document());
        assert_eq!(source.item(0)["record"]["result"], result);
        assert_eq!(package.item(0), source.item(0));
        if result == "proved" {
            assert_eq!(package.item(0)["certificate"]["accepted"], true);
        } else {
            assert_eq!(package.item(0)["replay"]["reproduced"], true);
            assert!(package.item(0)["counterexample"].is_object());
        }
    }
}

#[test]
#[trace("FR-447-AC-20", "FR-751-AC-1", "FR-751-AC-8")]
fn package_hybrid_rechecks_enclosure() {
    let unit = braking(&claim("Bounded", "always holds(h.v < 30)"));
    for (upper, extra, rule, exit) in [("19", json!({"evidence": "checked"}), "a", 22)] {
        let providers = || {
            let certificate = inductive_entry(upper)["certificate"].clone();
            vec![
                answering("hybrid-fixture", move |_| HybridAnswer {
                    verdict: HybridVerdict::Solved(fsl_replay::SolverResult {
                        method: fsl_replay::SolverMethod::InductiveEnclosure,
                        outcome: fsl_replay::SolverOutcome::EnclosureDisjoint,
                        coverage: fsl_replay::SolverCoverage::Inductive,
                    }),
                    certificate: Some(certificate.clone()),
                })
                .0,
            ]
        };
        let (source, package) = from_source_and_package(
            &format!("package-hybrid-{rule}"),
            &unit,
            named("Bounded", "hybrid-fixture"),
            extra,
            providers,
        );
        assert_eq!(source.exit, exit, "{}", source.document());
        assert_eq!(package.exit, exit, "{}", package.document());
        let item = package.item(0);
        assert_eq!(item, source.item(0));
        assert_eq!(item["certificate"]["accepted"], false);
        assert_eq!(item["certificate"]["rule"], rule);
        assert_eq!(item["certificate"]["at"], "/certificate/boxes/Moving");
        assert!(item["record"].get("certification").is_none());
        assert_eq!(item["record"]["result"], "inconclusive");
    }
}

#[test]
#[trace("FR-447-AC-20", "FR-940-AC-67")]
fn package_hybrid_preserves_original_preparation_denial_and_cancellation() {
    use crate::analyze_cli_support::{package_selection_named, Fr290, HANDOFF};
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass};
    use fsl_analyze::analyze::document::{settle_package_run, PackageRun, PackageRunError};
    use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply, Engines, SubjectBinding};
    use fsl_eval::simulation::model::PendingPackageForm;
    use fsl_package::input_preparation::{InputPreparation, InputPreparationStop};
    use fsl_package::{BarePackage, SelectedHybridReadError};
    let ws = Workspace::new("hybrid-original-preparation");
    let path = request(
        &ws,
        &braking(&claim("Bounded", "always holds(h.v < 30)")),
        named("Bounded", "hybrid-fixture"),
        json!({}),
    );
    let document: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut members = document["request"].clone();
    members["models"] = json!([]);
    let (_, bytes) = package_selection_named(&ws, &members, "hybrid-unit");
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).unwrap();
    let bare = BarePackage::new(compiled.admitted());
    let identity = std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).unwrap();
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json"))).unwrap();
    let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    let selections = [fsl_analyze::analyze::document::ItemSelection {
        claim: Some("Bounded".to_owned()),
        backend: Some("hybrid-fixture".to_owned()),
        ..Default::default()
    }];
    let (engine, seen) = answering("hybrid-fixture", |_| panic!("preparation must stop"));
    let mut engines = Engines::fsl().unwrap();
    engines.with(engine).unwrap();
    let run = |cancel: &Cancel| {
        let result = settle_package_run(
            PackageRun {
                package: &bare,
                package_bytes: &bytes,
                supply: fsl_replay::HandoffSupply {
                    dependencies: &[],
                    identities: &identity,
                    equality: Some(&equality),
                    definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(
                    ),
                },
                subject: Default::default(),
                binding: SubjectBinding {
                    universe_selectors: Vec::new(),
                    packages: compiled.packages(),
                    snapshots: &snapshots,
                    initial: Vec::new(),
                    universes: Vec::new(),
                },
                items: Some(&selections),
                engines: &engines,
                limits: AnalyzeLimits::published(DeadlineSupply::Unbounded),
                certification: Default::default(),
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                invocation: None,
                source_observation: None,
            },
            &mut Fr290,
            cancel,
        );
        let original = match result {
            Err(PackageRunError::Input(PendingPackageForm::Preparation(original))) => original,
            Err(PackageRunError::Input(other)) => {
                panic!("expected the original preparation stop, got input refusal {other:?}")
            }
            Err(error) => panic!("expected the original preparation stop, got {error:?}"),
            Ok(_) => panic!("expected the original preparation stop, but the package run settled"),
        };
        assert_eq!(seen.calls(), 0);
        original
            .stop()
            .expect("preparation retained its stop")
            .clone()
    };
    let fixture = FixtureContext::new();
    let mut context = InputPreparation::new(
        fixture.bounds(),
        fixture.storage(),
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "hybrid-claim-selection",
        },
    );
    assert!(bare
        .hybrid_reader()
        .select("Bounded", &mut context)
        .unwrap()
        .is_some());
    let storage = StorageBudget::new(StorageClass::Builder, 0);
    let mut context = InputPreparation::new(
        fixture.bounds(),
        &storage,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "hybrid-claim-selection",
        },
    );
    let refusal = bare
        .hybrid_reader()
        .select("Bounded", &mut context)
        .expect_err("hybrid selection needs live storage");
    let SelectedHybridReadError::Preparation(refusal) = refusal else {
        panic!("the original preparation stop is retained: {refusal:?}");
    };
    assert!(matches!(
        refusal.stop(),
        Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
            bound: 0,
            ..
        }))
    ));
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancelled);
    assert!(matches!(
        run(fixture.bounds().cancel()),
        InputPreparationStop::Cancelled {
            cause: CancelCause::Requested
        }
    ));
}

#[test]
#[trace("FR-447-AC-20")]
fn hybrid_source_and_package_observe_cancellation_at_the_provider_return() {
    use crate::analyze_cli_support::{package_selection_named, Fr290, HANDOFF};
    use filament_exact::{Cancel, CancelCause};
    let ws = Workspace::new("hybrid-cancel-independent-check");
    let source = request(
        &ws,
        &braking(&claim("Bounded", "always holds(h.v < 30)")),
        named("Bounded", "hybrid-fixture"),
        json!({}),
    );
    let document: Value = serde_json::from_slice(&std::fs::read(&source).unwrap()).unwrap();
    let mut members = document["request"].clone();
    members["models"] = json!([]);
    let (package, _) = package_selection_named(&ws, &members, "hybrid-unit");
    let package = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": package})
            .to_string()
            .as_bytes(),
    );
    for path in [source, package] {
        if path.file_name().unwrap() == "package-analyze.json" {
            std::fs::remove_file(ws.path("unit.fsl")).unwrap();
            std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
        }
        let fixture = FixtureContext::new().with_cancel(Cancel::new());
        let cancel = fixture.bounds().cancel();
        let provider_cancel = cancel.clone();
        let (engine, seen) = answering("hybrid-fixture", move |_| {
            let certificate = inductive_entry("20")["certificate"].clone();
            provider_cancel.cancel(CancelCause::Requested);
            HybridAnswer {
                verdict: HybridVerdict::Solved(fsl_replay::SolverResult {
                    method: fsl_replay::SolverMethod::InductiveEnclosure,
                    outcome: fsl_replay::SolverOutcome::EnclosureDisjoint,
                    coverage: fsl_replay::SolverCoverage::Inductive,
                }),
                certificate: Some(certificate),
            }
        });
        let run = Run::from_analyze_result(fsl_command::command::analyze_with_providers(
            &path,
            &mut Fr290,
            vec![engine],
            &Default::default(),
            cancel,
        ));
        assert_eq!(seen.calls(), 1, "{}", run.document());
        assert_eq!(cancel.cause(), Some(CancelCause::Requested));
        assert_eq!(run.exit, 22, "{}", run.document());
        assert!(
            find(&run.document(), "certification").is_none(),
            "{}",
            run.document()
        );
    }
}

#[test]
#[trace("FR-447-AC-20")]
fn package_hybrid_ignores_unselected_capture_and_runs_an_ordinary_sibling() {
    let unit = braking(&format!(
        r#"{}
         function Ordinary using v(b: Boolean): Boolean pure {{ b or not b }}
         temporal Unread using p over (h: Braking) clock "model-time"
         on each (q: Braking) {{ capture unused: Rational[0, 20; 1, 1] = q.v; always holds(h.v < 30) }}"#,
        claim("Bounded", "always holds(h.v < 30)"),
    )).replace("hybrid Braking", "profile v = \"filament.value.complete/v1\";\nhybrid Braking");
    let items = json!([
        {"claim": "Bounded", "backend": "fsl-hybrid-reference"},
        {"claim": "Ordinary", "kind": "value-validity"},
    ]);
    let (source, package) = from_source_and_package(
        "hybrid-with-ordinary-sibling",
        &unit,
        items,
        json!({}),
        || vec![Engine::hybrid_reference().unwrap()],
    );
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(package.exit, 0, "{}", package.document());
    for index in 0..2 {
        assert_eq!(package.item(index), source.item(index));
        assert_eq!(package.item(index)["record"]["result"], "proved");
    }
}

#[test]
fn whole_package_simulation_still_refuses_a_hybrid_model() {
    use crate::analyze_cli_support::{package_selection_named, HANDOFF};
    use fsl_eval::simulation::model::{PackageModelInput, PendingPackageForm};
    use fsl_package::{BarePackage, UnreadModelForm};

    let ws = Workspace::new("hybrid-whole-model-input");
    let path = request(
        &ws,
        &braking(&claim("Bounded", "always holds(h.v < 30)")),
        named("Bounded", "fsl-hybrid-reference"),
        json!({}),
    );
    let document: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut members = document["request"].clone();
    members["models"] = json!([]);
    package_selection_named(&ws, &members, "hybrid-unit");
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).unwrap();
    let bare = BarePackage::new(compiled.admitted());
    assert!(matches!(
        PackageModelInput::of_bounded(
            &bare,
            compiled.packages(),
            Default::default(),
            fixture_bounds(),
            fixture_storage(),
        ),
        Err(PendingPackageForm::Form {
            form: UnreadModelForm::Hybrid,
            ..
        })
    ));
}

#[test]
fn claimless_package_analyze_simulation_retains_the_hybrid_refusal() {
    use crate::analyze_cli_support::{package_selection_named, Fr290};
    use fsl_command::command::{analyze_with_providers, RunCause};

    let ws = Workspace::new("hybrid-claimless-simulation");
    let path = request(
        &ws,
        &braking(&claim("Bounded", "always holds(h.v < 30)")),
        json!([{"kind": "simulation", "simulation": {"mode": "enumerate"}}]),
        json!({}),
    );
    let source: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut members = source["request"].clone();
    members["models"] = json!([]);
    let (package, _) = package_selection_named(&ws, &members, "hybrid-unit");
    let path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": package})
            .to_string()
            .as_bytes(),
    );
    let failure = analyze_with_providers(
        &path,
        &mut Fr290,
        Vec::new(),
        &Default::default(),
        &filament_exact::Cancel::new(),
    )
    .unwrap_err();
    assert!(
        matches!(failure.cause, RunCause::AnalyzeNotYetImplemented {
        member: "package", ref detail, ..
    } if detail.starts_with(": the package's hybrid form has no package form in the model-check input yet")),
        "{failure}"
    );
}

#[test]
fn callable_hybrid_with_an_unknown_request_kind_keeps_the_command_error() {
    let unit = format!(
        "{}\nfunction accepts using vals(): Boolean pure {{ true }}\n",
        braking(&claim("Bounded", "always holds(h.v < 30 or accepts())")).replace(
            "profile p =",
            "profile vals = \"filament.value.complete/v1\";\nprofile p ="
        ),
    );
    let mut items = named("Bounded", "hybrid-fixture");
    items[0]["kind"] = json!("unknown-hybrid-kind");
    let (source, package) =
        from_source_and_package("hybrid-unknown-kind", &unit, items, json!({}), || {
            vec![
                answering("hybrid-fixture", |_| {
                    panic!("the invalid kind cannot dispatch")
                })
                .0,
            ]
        });
    assert_eq!(source.exit, package.exit);
    let source = source.item(0);
    let package = package.item(0);
    assert_eq!(source, package);
    assert_eq!(
        package["record"]["diagnostic"]["code"],
        "invalid_capability"
    );
    assert_eq!(package["record"]["diagnostic"]["cause"], "unknown-kind");
}

#[test]
#[trace("FR-447-AC-4", "FR-447-AC-20", "FR-751-AC-1")]
fn package_hybrid_process_transport_projects_only_the_request_item() {
    use fsl_analyze::analyze::{BackendTool, HybridExchangeError, HybridProcessExchange};
    const BACKEND: &str = "selected-hybrid-process";
    #[derive(Debug)]
    struct Exchange;
    impl HybridProcessExchange for Exchange {
        fn exchange(
            &self,
            request: &[u8],
            _: &filament_exact::Cancel,
        ) -> Result<Vec<u8>, HybridExchangeError> {
            let mut context = fsl_replay::HybridProcessPackageContext::new();
            context.support_feature("filament.value.complete/v1");
            let request = fsl_replay::HybridProcessRequest::read(request, &context)
                .expect("the provider admits only the named transport selection");
            assert_eq!(request.items().len(), 1);
            assert_eq!(request.hybrids().claims.len(), 1);
            assert_eq!(request.hybrids().models.len(), 1);
            assert_eq!(request.hybrids().models[0].model.name.as_str(), "Braking");
            assert!(request.items()[0].claim().claim.captures.is_empty());
            let mut entry = inductive_entry("20");
            entry["backend"] = json!(BACKEND);
            entry["kind"] = json!("temporal-satisfaction");
            Ok(json!({
                "contract_version": "filament.backend-provider/v1",
                "capability_vocabulary": "filament.capability-kind/v1",
                "dispositions": [],
                "artifacts": [],
                "results": [entry],
                "counterexamples": [],
                "accounting": [],
            })
            .to_string()
            .into_bytes())
        }
    }
    let unit = braking(&format!(
        r#"{}
        temporal Unread using p over (h: Braking) clock "model-time"
        on each (q: Braking) {{ capture unused: Rational[0, 20; 1, 1] = q.v; always holds(h.v < 30) }}"#,
        claim("Bounded", "always holds(h.v < 30)"),
    ));
    let providers = || {
        vec![Engine::hybrid_process(
            descriptor_of(
                &json!({"backend": BACKEND, "dynamics": ["hybrid"], "advertises": [
            {"kind": "temporal-satisfaction", "mode": "bounded"},
            {"kind": "temporal-satisfaction", "mode": "unbounded"}
        ], "bounds": {"max_solver_steps": 1000, "max_solver_time": 1}}),
            )
            .unwrap(),
            BackendTool::new("selected-hybrid-process", "1").unwrap(),
            Box::new(Exchange),
        )
        .unwrap()]
    };
    let (source, package) = from_source_and_package(
        "hybrid-process-selected",
        &unit,
        named("Bounded", BACKEND),
        json!({"evidence": "checked"}),
        providers,
    );
    assert_eq!(source.exit, 0, "{}", source.document());
    assert_eq!(package.exit, 0, "{}", package.document());
    assert_eq!(package.item(0), source.item(0));
    assert_eq!(package.item(0)["certificate"]["accepted"], true);
}

#[test]
#[trace("FR-447-AC-20", "FR-940-AC-67")]
fn package_hybrid_process_validation_preserves_its_original_stops() {
    use crate::analyze_cli_support::{package_selection_named, Fr290, HANDOFF};
    use filament_contract_model::{
        read_checked_package_bounded, CheckedPackageDispatchResult, CheckedPackageEvidence,
        CheckedPackageReadLimits,
    };
    use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop, StorageBudget, StorageClass};
    use fsl_analyze::analyze::document::{settle_package_run, PackageRun, PackageRunError};
    use fsl_analyze::analyze::{
        AnalyzeLimits, BackendTool, DeadlineSupply, Engines, HybridExchangeError,
        HybridProcessExchange, SubjectBinding,
    };
    use fsl_package::{
        AdmittedDependencyPackage, BarePackage, DependencyArtifact, ReadEqualityRows,
        ReadIdentityRows,
    };
    const BACKEND: &str = "hybrid-transport-stop";
    #[derive(Debug, Default)]
    struct Transport {
        captured: std::sync::Mutex<Option<(usize, Value)>>,
    }
    #[derive(Debug)]
    struct Exchange(Arc<Transport>);
    impl HybridProcessExchange for Exchange {
        fn exchange(&self, request: &[u8], _: &Cancel) -> Result<Vec<u8>, HybridExchangeError> {
            use base64::Engine as _;
            let frame: Value = serde_json::from_slice(request).unwrap();
            let dependencies = frame["request"]["dependencies"].as_array().unwrap();
            let [dependency] = dependencies.as_slice() else {
                panic!("{dependencies:?}")
            };
            assert_eq!(dependency["identity"], "transport-lib");
            let bytes = base64::engine::general_purpose::URL_SAFE_NO_PAD
                .decode(dependency["package"].as_str().unwrap())
                .unwrap();
            assert!(std::str::from_utf8(&bytes)
                .unwrap()
                .contains("transport-lib"));
            *self.0.captured.lock().unwrap() = Some((request.len(), frame));
            Err(HybridExchangeError::TimedOut)
        }
    }
    let ws = Workspace::new("hybrid-native-transport-stop");
    ws.write(
        "library.fsl",
        b"language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function Ready using v(): Boolean pure { true }\n",
    );
    let unit = braking(&claim("Bounded", "always holds(h.v < 30)")).replace(
        "hybrid Braking",
        "profile vals = \"filament.value.complete/v1\";\n\
            import \"transport-lib\" as transport;\n\
            function UsesLibrary using vals(): Boolean pure { transport::Ready() }\n\
            hybrid Braking",
    );
    let path = request(
        &ws,
        &unit,
        named("Bounded", BACKEND),
        json!({"libraries": [{"identity": "transport-lib", "source": {"file": "library.fsl",
            "authority": "test", "identity": "transport-lib", "document": "TransportLibrary",
            "formal_revision": 1}}]}),
    );
    let document: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut members = document["request"].clone();
    members["models"] = json!([]);
    let (_, bytes) = package_selection_named(&ws, &members, "hybrid-unit");
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).unwrap();
    let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let dep_file =
        |name| std::fs::read(ws.path(&format!("{HANDOFF}/dependencies/0/{name}"))).unwrap();
    let setup_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, setup_storage) =
        fsl_package_base::V2ReadLimits::fixture().execution_resources(setup_bounds.cancel());
    let mut evidence = CheckedPackageEvidence::new();
    evidence.support_feature("filament.value.complete/v1");
    let dependency = AdmittedDependencyPackage::read(
        dep_file("checked-package.json"),
        &evidence,
        &catalog,
        fsl_package_base::V2ReadLimits::bounded(1 << 24),
        setup_bounds,
        &setup_storage,
    )
    .unwrap();
    let identity_bytes = dep_file("identities.json");
    let equality_bytes = dep_file("equality.json");
    let identity_rows = ReadIdentityRows::read(
        &identity_bytes,
        dependency.package(),
        setup_bounds,
        &setup_storage,
    )
    .unwrap();
    let equality_rows = ReadEqualityRows::read(
        &equality_bytes,
        dependency.package(),
        setup_bounds,
        &setup_storage,
    )
    .expect("dependency equality rows admit");
    let dependencies = [DependencyArtifact::from_admission(
        dependency,
        (identity_bytes.into(), identity_rows),
        (equality_bytes.into(), equality_rows),
    )];
    let bare = BarePackage::new(compiled.admitted())
        .with_dependency_artifacts(&dependencies, setup_bounds, &setup_storage)
        .unwrap();
    let identities = std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).unwrap();
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json"))).unwrap();
    let snapshots = fsl_semantics::model::observation::DocumentProvision::new();
    let selections = [fsl_analyze::analyze::document::ItemSelection {
        claim: Some("Bounded".to_owned()),
        backend: Some(BACKEND.to_owned()),
        ..Default::default()
    }];
    let run = |cancelled| {
        let tracked = Arc::new(Transport::default());
        let cancel = Cancel::new();
        if cancelled {
            cancel.cancel(CancelCause::Requested);
        }
        let fixture = FixtureContext::new().with_cancel(cancel);
        let cancel = fixture.bounds().cancel();
        let descriptor = descriptor_of(&json!({
            "backend": BACKEND, "dynamics": ["hybrid"],
            "advertises": [
                {"kind": "temporal-satisfaction", "mode": "bounded"},
                {"kind": "temporal-satisfaction", "mode": "unbounded"}
            ],
            "bounds": {"max_solver_steps": 1000, "max_solver_time": 1}
        }))
        .unwrap();
        let mut engines = Engines::fsl().unwrap();
        engines
            .with(
                Engine::hybrid_process(
                    descriptor,
                    BackendTool::new(BACKEND, "1").unwrap(),
                    Box::new(Exchange(Arc::clone(&tracked))),
                )
                .unwrap(),
            )
            .unwrap();
        let result = settle_package_run(
            PackageRun {
                package: &bare,
                package_bytes: &bytes,
                supply: fsl_replay::HandoffSupply {
                    dependencies: &dependencies,
                    identities: &identities,
                    equality: Some(&equality),
                    definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(
                    ),
                },
                subject: Default::default(),
                binding: SubjectBinding {
                    universe_selectors: Vec::new(),
                    packages: compiled.packages(),
                    snapshots: &snapshots,
                    initial: Vec::new(),
                    universes: Vec::new(),
                },
                items: Some(&selections),
                engines: &engines,
                limits: AnalyzeLimits::published(DeadlineSupply::Unbounded),
                certification: Default::default(),
                evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
                invocation: None,
                source_observation: None,
            },
            &mut Fr290,
            cancel,
        );
        let captured = tracked.captured.lock().unwrap().take();
        (result, captured)
    };
    let (healthy, captured) = run(false);
    let (frame_bytes, frame) = captured.expect("the healthy route exchanges its request");
    let healthy = healthy.expect("a healthy transport storage owner admits");
    assert!(
        frame_bytes > bytes.len(),
        "frame bytes {frame_bytes}: {}",
        healthy.document,
    );
    let fixture = FixtureContext::new();
    let storage = StorageBudget::new(StorageClass::Builder, 0);
    let expected = match read_checked_package_bounded(
        &dependencies[0].bytes,
        CheckedPackageReadLimits::bounded(),
        &evidence,
        fixture.bounds(),
        &storage,
    ) {
        CheckedPackageDispatchResult::Stopped(original) => original,
        other => panic!("expected the dependency's live-storage stop: {other:?}"),
    };
    assert!(matches!(
        &expected,
        Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 0, .. })
    ));
    let mut preparation = fsl_package::input_preparation::InputPreparation::new(
        setup_bounds,
        &setup_storage,
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "hybrid-process-validation",
        },
    );
    let selected = bare
        .hybrid_reader()
        .select("Bounded", &mut preparation)
        .expect("select the original hybrid claim")
        .expect("the emitted request item has a claim");
    let request = &frame["request"];
    let [item] = request["items"].as_array().unwrap().as_slice() else {
        panic!("the emitted frame has one request item");
    };
    let budget = item
        .get("hybrid")
        .map(fsl_replay::SolverBudget::read_hybrid)
        .transpose()
        .expect("the emitted solver budget admits")
        .unwrap_or_default();
    let item = fsl_replay::HybridProcessItem::new(
        fsl_foundation::RequestIndex::new(0),
        item["claim"].clone(),
        item["extent"].clone(),
        item["candidates"].clone(),
        budget,
    );
    let mut context = fsl_replay::HybridProcessPackageContext::new();
    context.support_feature("filament.value.complete/v1");
    let refusal = fsl_replay::HybridProcessRequest::compose_selected(
        &bytes,
        &mut context,
        request["deadline_ms"].as_u64().unwrap(),
        &item,
        frame["manifest"].as_array().unwrap(),
        &dependencies,
        &selected,
        fixture.bounds(),
        &storage,
    )
    .expect_err("the real dependency frame cannot admit with zero builder storage");
    match refusal {
        fsl_replay::HybridProcessRequestRefusal::Stopped(original) => {
            assert_eq!(*original, expected);
        }
        fsl_replay::HybridProcessRequestRefusal::Preparation(original) => {
            assert_eq!(original.stop(), Some(&expected));
        }
        other => panic!("the transport must preserve the original storage stop: {other:?}"),
    }
    let (cancelled, captured) = run(true);
    assert!(captured.is_none());
    let Err(PackageRunError::Input(fsl_eval::simulation::model::PendingPackageForm::Preparation(
        original,
    ))) = cancelled
    else {
        panic!("the selected hybrid preparation must preserve the original cancellation");
    };
    assert_eq!(
        original.stop(),
        Some(&Stop::Cancelled {
            cause: CancelCause::Requested,
        })
    );
}

#[test]
#[trace("FR-447-AC-20", "FR-447-AC-21")]
fn package_hybrid_rejects_calls_in_every_selected_slot_before_dispatch() {
    let each = |guard: &str, capture: &str| {
        format!(
            "temporal Bounded using p over (h: Braking) clock \"model-time\" \
         on each (q: Braking) when ({guard}) {{ \
         capture v0: Rational[-100, 100; 1, 1] = {capture}; always holds(h.v <= v0) }}"
        )
    };
    let base = braking(&claim("Bounded", "always holds(h.v < 30)"));
    for (slot, text) in [
        (
            "initial",
            base.replace(
                "mode Moving invariant",
                "initial { mode Moving when { v >= 0 and accepts() }; } mode Moving invariant",
            ),
        ),
        (
            "invariant",
            base.replacen("v >= 0", "v >= 0 and accepts()", 1),
        ),
        (
            "rate",
            base.replacen("a' = 0;", "a' = if a >= 1 then 0 else kept();", 1),
        ),
        (
            "guard",
            base.replace("when { v = 0 }", "when { v = 0 or accepts() }"),
        ),
        (
            "reset",
            base.replace("reset { v = 0 }", "reset { v = kept() }"),
        ),
        ("activation", braking(&each("q.v > 0 and accepts()", "q.v"))),
        ("capture", braking(&each("q.v > 0", "kept()"))),
        (
            "holds",
            braking(&claim("Bounded", "always holds(h.v < 30 or accepts())")),
        ),
    ] {
        let unit = format!(
            "{}\nfunction kept using vals(): Rational[0, 0; 1, 1] pure {{ rational(0, 1) }}\n\
             function accepts using vals(): Boolean pure {{ true }}\n",
            text.replace(
                "profile p =",
                "profile vals = \"filament.value.complete/v1\";\nprofile p ="
            ),
        );
        let seen = Mutex::new(Vec::new());
        let (source, package) = from_source_and_package(
            &format!("package-hybrid-call-{slot}"),
            &unit,
            named("Bounded", "hybrid-fixture"),
            json!({}),
            || {
                let (engine, log) = answering("hybrid-fixture", |request| {
                    assert!(request.input.source_graph().is_some());
                    HybridAnswer {
                        verdict: HybridVerdict::Solved(fsl_replay::SolverResult {
                            method: fsl_replay::SolverMethod::InductiveEnclosure,
                            outcome: fsl_replay::SolverOutcome::Unknown(None),
                            coverage: fsl_replay::SolverCoverage::Inductive,
                        }),
                        certificate: None,
                    }
                });
                seen.lock().unwrap().push(log);
                vec![engine]
            },
        );
        let seen = seen.into_inner().unwrap();
        assert_eq!(seen[0].calls(), 1, "{slot}: {}", source.document());
        assert_eq!(seen[1].calls(), 0, "{slot}: {}", package.document());
        let item = package.item(0);
        assert_eq!(item["record"]["result"], "unsupported", "{slot}: {item}");
        assert_eq!(
            find(&item, "form"),
            Some(&json!("hybrid-call")),
            "{slot}: {item}"
        );
    }
}

#[test]
#[trace("FR-447-AC-18", "FR-447-AC-21")]
fn package_hybrid_keeps_authored_use_occurrences_of_equal_named_claims_separate() {
    use crate::analyze_cli_support::{package_selection_named, HANDOFF};
    use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
    use fsl_package::{
        input_preparation::InputPreparation, BarePackage, HybridExpressionOccurrence,
    };
    use fsl_semantics::check::HybridTermHome::{Activation, Capture, ClaimAtom};

    let each = |name: &str, model: &str| {
        format!(
            "temporal {name} using p over (h: {model}) clock \"model-time\" \
         on each (q: {model}) when (q.v > 0) {{ \
         capture v0: Rational[0, 21; 1, 1] = q.v + 1; \
         capture bare: Rational[0, 20; 1, 1] = q.v; \
         holds(h.v <= v0) and holds(h.v <= v0) and holds(h.v <= bare) }}\n"
        )
    };
    let model = braking("");
    let other = model.split_once("hybrid Braking").unwrap().1;
    let unit = format!(
        "{model}\nhybrid Other{other}{}{}{}",
        each("First", "Braking"),
        each("Second", "Braking"),
        each("Unrelated", "Other"),
    );
    let ws = Workspace::new("hybrid-equal-names");
    let path = request(&ws, &unit, named("Second", "hybrid-fixture"), json!({}));
    let document: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut members = document["request"].clone();
    members["models"] = json!([]);
    package_selection_named(&ws, &members, "hybrid-unit");
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).unwrap();
    let bare = BarePackage::new(compiled.admitted());
    let reader = bare.hybrid_reader();
    let fixture = FixtureContext::new();
    let mut preparation = InputPreparation::new(
        fixture.bounds(),
        fixture.storage(),
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "hybrid-claim-selection",
        },
    );
    let first = reader.select("First", &mut preparation).unwrap().unwrap();
    let second = reader.select("Second", &mut preparation).unwrap().unwrap();
    let other = reader
        .select("Unrelated", &mut preparation)
        .unwrap()
        .unwrap();
    assert_eq!(first.occurrence().node(), second.occurrence().node());
    assert_ne!(first.occurrence(), second.occurrence());
    assert_eq!(second.model().model.name.as_str(), "Braking");
    assert_eq!(other.model().model.name.as_str(), "Other");
    for home in [
        Activation { claim: 0 },
        Capture {
            claim: 0,
            capture: 0,
        },
        ClaimAtom { claim: 0, atom: 0 },
        ClaimAtom { claim: 0, atom: 1 },
    ] {
        let first_use = first.expression_location(home, &[]).unwrap();
        let second_use = second.expression_location(home, &[]).unwrap();
        let HybridExpressionOccurrence::Recorded(first_ordinal) = first_use.occurrence else {
            panic!("the first claim carries an authored use: {first_use:?}");
        };
        let HybridExpressionOccurrence::Recorded(second_ordinal) = second_use.occurrence else {
            panic!("the selected claim carries an authored use: {second_use:?}");
        };
        assert_eq!(first_use.node, second_use.node);
        assert_ne!(first_ordinal, second_ordinal);
        assert_eq!(
            second.expression_path(&second_use.node, second_ordinal),
            Some((home, &[][..]))
        );
        assert_eq!(second.expression_path(&first_use.node, first_ordinal), None);
    }
    assert_eq!(
        second
            .expression_location(
                Capture {
                    claim: 0,
                    capture: 1
                },
                &[]
            )
            .unwrap()
            .occurrence,
        HybridExpressionOccurrence::Parameter,
    );
}

#[test]
#[trace(
    "FSpec-FR-322-AC-679",
    "FSpec-FR-322-AC-680",
    "FSpec-FR-322-AC-681",
    "FR-447-AC-21"
)]
fn braking_hybrid_occurrences_follow_construct_slot_order() {
    use crate::analyze_cli_support::{package_selection_named, HANDOFF};
    use filament_contract_model::{
        read_checked_package_bounded, CheckedPackageDispatchResult, CheckedPackageEvidence,
        CheckedPackageReadLimits, CheckedPackageV2, NativeJoinLocus, NativeJoinLocusSource,
    };
    use fsl_package::{
        input_preparation::InputPreparation, BarePackage, HybridExpressionOccurrence,
        HybridReadError, SelectedHybridReadError,
    };
    use fsl_semantics::check::HybridTermHome::*;

    let ws = Workspace::new("hybrid-braking-model-occurrences");
    let path = request(
        &ws,
        &braking(&claim("Bounded", "always holds(h.v < 30)")),
        named("Bounded", "fsl-hybrid-reference"),
        json!({}),
    );
    let document: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    let mut members = document["request"].clone();
    members["models"] = json!([]);
    let (_, bytes) = package_selection_named(&ws, &members, "hybrid-unit");
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).unwrap();
    let graph = compiled.checked().checker_record();
    let fixture = FixtureContext::new();
    let select = |admitted: &CheckedPackageV2| {
        let bare = BarePackage::new(admitted);
        bare.hybrid_reader().select(
            "Bounded",
            &mut InputPreparation::new(
                fixture.bounds(),
                fixture.storage(),
                NativeJoinLocus {
                    source: NativeJoinLocusSource::Package,
                    form: "hybrid-claim-selection",
                },
            ),
        )
    };
    let admitted = select(compiled.admitted()).unwrap().unwrap();
    let sites = [
        (Invariant { model: 0, mode: 0 }, &[0, 0, 0, 1][..]),
        (
            Rate {
                model: 0,
                mode: 0,
                variable: 1,
            },
            &[],
        ),
        (
            Guard {
                model: 0,
                mode: 0,
                transition: 0,
            },
            &[1],
        ),
        (
            Reset {
                model: 0,
                mode: 0,
                transition: 0,
                constraint: 0,
            },
            &[],
        ),
        (Invariant { model: 0, mode: 1 }, &[1]),
        (
            Rate {
                model: 0,
                mode: 1,
                variable: 0,
            },
            &[],
        ),
        (
            Rate {
                model: 0,
                mode: 1,
                variable: 1,
            },
            &[],
        ),
    ];
    let mut uses = Vec::new();
    for (home, path) in sites {
        let source = graph.hybrid_term_node(home, path).unwrap();
        let package = admitted.expression_location(home, path).unwrap();
        assert_eq!(source.node, package.node);
        assert_eq!(
            package.occurrence,
            HybridExpressionOccurrence::Recorded(source.origin.ordinal()),
        );
        let source_region = graph
            .occurrence_region_ref(&source.node, &source.origin)
            .unwrap();
        let package_region = package.region.as_ref().unwrap();
        assert_eq!(
            source_region.source().authority(),
            package_region.source.authority.as_ref()
        );
        assert_eq!(
            source_region.source().identity(),
            package_region.source.identity.as_ref()
        );
        assert_eq!(
            (source_region.start(), source_region.end()),
            (package_region.start, package_region.end)
        );
        assert_eq!(
            admitted.expression_path(&source.node, source.origin.ordinal()),
            Some((home, path))
        );
        assert_eq!(
            graph
                .hybrid_term_path_at_occurrence(home, &source.node, source.origin.ordinal())
                .as_deref(),
            Some(path)
        );
        uses.push(source);
    }
    assert!(uses.iter().all(|term| term.node == uses[0].node));
    let ordinals: std::collections::BTreeSet<_> =
        uses.iter().map(|term| term.origin.ordinal()).collect();
    assert_eq!(ordinals.len(), sites.len());
    assert!(admitted
        .expression_location(Initial { model: 0, entry: 0 }, &[])
        .is_none());
    assert_eq!(
        admitted.expression_path(&uses[0].node, uses[1].origin.ordinal()),
        Some(sites[1])
    );
    assert_eq!(
        graph.hybrid_term_path_at_occurrence(sites[0].0, &uses[0].node, uses[1].origin.ordinal()),
        None
    );

    let fixture = FixtureContext::new();
    let wire = fsl_package_base::wire_id::WireGraph::read_package_bytes_bounded(
        &bytes,
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the fixture package has wire identities");
    let key = wire.wire_value(&uses[0].node).unwrap();
    let unsupported = |ordinal| {
        json!({
            "result": "unsupported",
            "diagnostic": {"code": "unsupported_construct", "cause": "expression-form", "detail": {
                "form": "literal", "mode": "Moving", "locus": {
                    "node": key, "occurrence": {"role": "expression", "ordinal": ordinal}
                }
            }}
        })
    };
    for input in [
        fsl_replay::HybridInput::source(graph, &graph.hybrid_claims()[0]).unwrap(),
        fsl_replay::HybridInput::package(&admitted),
    ] {
        assert!(matches!(
            HybridAnswer::read_entry_for(&unsupported(uses[0].origin.ordinal()), &[], input, &wire),
            Ok(HybridAnswer {
                verdict: HybridVerdict::Unsupported(_),
                ..
            }),
        ));
        let forged =
            HybridAnswer::read_entry_for(&unsupported(uses[1].origin.ordinal()), &[], input, &wire)
                .unwrap_err();
        assert!(format!("{forged:?}").contains("/diagnostic/detail/locus"));
    }
    let is_expression = |entry: &Value, ordinal| {
        entry["role"] == "expression" && entry["ordinal"].as_u64() == Some(ordinal)
    };
    let read = |document: &Value| {
        let mut evidence = CheckedPackageEvidence::new();
        for feature in document["lock"]["required_features"]
            .as_array()
            .into_iter()
            .flatten()
        {
            evidence.support_feature(feature.as_str().unwrap());
        }
        match read_checked_package_bounded(
            &serde_json::to_vec(document).unwrap(),
            CheckedPackageReadLimits::bounded(),
            &evidence,
            fixture_bounds(),
            fixture_storage(),
        ) {
            CheckedPackageDispatchResult::AdmittedV2(package) => package,
            other => panic!("the base reader admits the altered occurrence inventory: {other:?}"),
        }
    };
    let wire_value: Value = serde_json::from_slice(&bytes).unwrap();
    let mut missing = wire_value.clone();
    let last = *ordinals.last().unwrap();
    let position = usize::try_from(wire.index_of(&uses[0].node).unwrap()).unwrap();
    let node = &mut missing["semantic_graph"]["nodes"][position];
    node["occurrences"]
        .as_array_mut()
        .unwrap()
        .retain(|entry| !is_expression(entry, last));
    missing["source_map"]
        .as_array_mut()
        .unwrap()
        .retain(|entry| !(entry["node_id"] == key && is_expression(entry, last)));
    let missing = read(&missing);
    let Err(SelectedHybridReadError::Read(HybridReadError::OccurrenceCount(failure))) =
        select(&missing)
    else {
        panic!("the selected walk must detect the missing term occurrence");
    };
    assert_eq!(failure.node, uses[0].node);
    assert_eq!((failure.expected, failure.observed), (3, 2));
    assert_eq!(
        Some(&failure.region),
        admitted
            .expression_location(sites[6].0, sites[6].1)
            .unwrap()
            .region
            .as_ref()
    );

    let mut swapped = wire_value;
    let rows = swapped["source_map"].as_array_mut().unwrap();
    let at = |ordinal| {
        rows.iter()
            .position(|entry| entry["node_id"] == key && is_expression(entry, ordinal))
            .unwrap()
    };
    let moving = at(uses[0].origin.ordinal());
    let stopped = at(last);
    let moving_region = rows[moving]["regions"].clone();
    rows[moving]["regions"] = rows[stopped]["regions"].clone();
    rows[stopped]["regions"] = moving_region;
    let swapped = read(&swapped);
    let selected = select(&swapped).unwrap().unwrap();
    let changed = selected
        .expression_location(sites[0].0, sites[0].1)
        .unwrap();
    assert_eq!(changed.node, uses[0].node);
    assert_eq!(
        changed.occurrence,
        HybridExpressionOccurrence::Recorded(uses[1].origin.ordinal())
    );
    assert_ne!(
        changed.occurrence,
        admitted
            .expression_location(sites[0].0, sites[0].1)
            .unwrap()
            .occurrence
    );
    assert_eq!(
        selected.expression_path(&changed.node, uses[0].origin.ordinal()),
        Some(sites[4])
    );
}

#[test]
#[trace("FR-447-AC-21", "FSpec-FR-322-AC-679")]
fn package_hybrid_keeps_the_cause_when_a_transition_occurrence_is_ambiguous() {
    let transition = "transition to Stopped when { v = 0 } reset { v = 0 };";
    let unit = braking(&claim("Bounded", "always holds(h.v < 30)"))
        .replace(transition, &format!("{transition}\n{transition}"));
    let providers = || {
        vec![
            answering("hybrid-fixture", |_| HybridAnswer {
                verdict: HybridVerdict::Unsupported(fsl_replay::UnsupportedConstruct {
                    form: "literal".to_owned(),
                    site: fsl_replay::ExpressionSite::Guard {
                        mode: 0,
                        transition: 1,
                    },
                    term: fsl_replay::TermLocus {
                        term: vec![1],
                        body: Vec::new(),
                    },
                    mode: ModeIndex::new(0),
                    variable: None,
                }),
                certificate: None,
            })
            .0,
        ]
    };
    let (source, package) = from_source_and_package(
        "hybrid-ambiguous-transition",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        providers,
    );
    let source = source.item(0);
    let package = package.item(0);
    assert_eq!(source["record"]["result"], "unsupported", "{source}");
    assert_eq!(package["record"]["result"], "unsupported", "{package}");
    assert_eq!(find(&source, "cause"), find(&package, "cause"));
    let source_locus = find(&source, "locus").unwrap();
    let package_locus = find(&package, "locus").unwrap();
    assert_eq!(source_locus["node"], package_locus["node"]);
    assert!(source_locus["occurrence"].is_object());
    assert_eq!(package_locus["occurrence"], "ambiguous");
}

#[test]
#[trace("FR-447-AC-20", "FR-750-AC-25")]
fn package_hybrid_reproduces_undefined_evaluation_at_an_ambiguous_transition() {
    use crate::analyze_cli_support::{package_selection_named, HANDOFF};
    use fsl_replay::{ExpressionSite, HybridCounterexampleKind, UndefinedCause};

    let ordinary = "transition to Stopped when { v = 0 } reset { v = 0 };";
    let undefined = "transition to Stopped when { 1 / v >= 0 } reset { v = 0 };";
    let unit = braking(&claim("Bounded", "always holds(h.v < 30)"))
        .replace(ordinary, &format!("{undefined}\n{undefined}"));
    let source_locus = Arc::new(Mutex::new(None));
    let providers = |published: Option<Value>| {
        let source_locus = Arc::clone(&source_locus);
        vec![
            answering("hybrid-fixture", move |request| {
                let mut trace = point_counterexample().trace;
                trace.jumps[0].transition = 1;
                let fixture = FixtureContext::new();
                let bounds = HybridReplayBounds::new(1_000_000, fixture.bounds().cancel().clone());
                let ExactReplay::Reproduced(found) =
                    fsl_replay::exact_replay_for(request.input, &trace, &bounds)
                        .expect("replay runs through the second transition")
                else {
                    panic!("the guard divides by zero at the jump")
                };
                let HybridCounterexampleKind::UndefinedEvaluation {
                    at,
                    cause: UndefinedCause::DivisionByZero,
                } = &found.kind
                else {
                    panic!("an undefined guard: {:?}", found.kind)
                };
                assert_eq!(
                    at.locus.site,
                    ExpressionSite::Guard {
                        mode: 0,
                        transition: 1
                    }
                );
                if let Some(graph) = request.input.source_graph() {
                    let locus =
                        fsl_replay::hybrid_locus_wire(graph, request.wire, 0, &at.locus).unwrap();
                    *source_locus.lock().unwrap() = Some(locus);
                } else {
                    let exact = source_locus.lock().unwrap().clone().unwrap();
                    let ambiguous = json!({"node": exact["node"], "occurrence": "ambiguous"});
                    let entry =
                        json!({"request_index": 0, "result": "refuted", "counterexample": 0});
                    let refuses_locus = |wire| {
                        let refusal = HybridAnswer::read_entry_for(
                            &entry,
                            &[wire],
                            request.input,
                            request.wire,
                        )
                        .unwrap_err();
                        assert!(
                            format!("{refusal:?}").contains("/kind/where/locus"),
                            "{refusal:?}"
                        );
                    };
                    for locus in [exact, ambiguous] {
                        refuses_locus(
                            found
                                .to_wire(
                                    request.input.model(),
                                    &|_| locus.clone(),
                                    &WireLimits::new(fixture.bounds(), fixture.storage()),
                                )
                                .expect("the fixture counterexample spells"),
                        );
                    }
                    if let Some(wire) = &published {
                        refuses_locus(wire.clone());
                    }
                }
                HybridAnswer {
                    verdict: HybridVerdict::Refuted(found),
                    certificate: None,
                }
            })
            .0,
        ]
    };
    let ws = Workspace::new("hybrid-ambiguous-refutation");
    let source_path = request(&ws, &unit, named("Bounded", "hybrid-fixture"), json!({}));
    let mut members = serde_json::from_slice::<Value>(&std::fs::read(&source_path).unwrap())
        .unwrap()["request"]
        .clone();
    members["models"] = json!([]);
    let (members, bytes) = package_selection_named(&ws, &members, "hybrid-unit");
    let source = analyze_with_providers(&source_path, providers(None));
    std::fs::remove_file(ws.path("unit.fsl")).unwrap();
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources"))).unwrap();
    let package_path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    let package = analyze_with_providers(&package_path, providers(None));
    assert_eq!(source.exit, package.exit);
    let source = source.item(0);
    let package = package.item(0);
    let counterexample = |item: &Value| {
        assert_eq!(item["record"]["result"], "refuted", "{item}");
        let counterexample = &item["counterexample"];
        assert_eq!(
            counterexample["kind"]["cause"], "division-by-zero",
            "{item}"
        );
        counterexample.clone()
    };
    let source = counterexample(&source);
    let source_locus = &source["kind"]["where"]["locus"];
    assert!(source_locus["occurrence"].is_object());
    let unknown = counterexample(&package);
    assert_eq!(
        unknown["kind"]["where"]["locus"],
        json!({
            "node": source_locus["node"], "occurrence": "ambiguous",
        })
    );

    // Keep the emitted graph and both authored transition rows. Co-locate
    // the rows at one of their admitted regions to exercise known ambiguity.
    let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
    let transitions: Vec<_> = wire["semantic_graph"]["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|node| node["semantic_form"] == "hybrid_transition")
        .map(|node| (&node["node_id"], &node["occurrences"]))
        .collect();
    let transition = transitions
        .iter()
        .find(|(_, occurrences)| {
            occurrences
                .as_array()
                .is_some_and(|occurrences| occurrences.len() == 2)
        })
        .unwrap_or_else(|| {
            panic!("expected an interned transition with two authored uses: {transitions:?}")
        })
        .0
        .clone();
    let graph = fsl_package_base::wire_id::WireGraph::of_package_value(
        &wire,
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the package graph admits");
    let transition = graph
        .key_of_value(&transition, fixture_bounds(), fixture_storage())
        .expect("the transition identity admits");
    let rows: Vec<_> = wire["source_map"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .filter(|row| {
            row["role"] == "expression"
                && graph
                    .key_of_value(&row["node_id"], fixture_bounds(), fixture_storage())
                    .is_ok_and(|key| key == transition)
        })
        .collect();
    let [first, second] = rows
        .try_into()
        .unwrap_or_else(|rows: Vec<_>| panic!("expected two authored transition rows: {rows:?}"));
    let region = first["regions"][0].clone();
    assert_ne!(second["regions"][0], region);
    second["regions"] = first["regions"].clone();
    ws.write(
        &format!("{HANDOFF}/checked-package.json"),
        &fsl_foundation::canonical_json::encode(&wire).unwrap(),
    );
    let known = analyze_with_providers(&package_path, providers(Some(unknown))).item(0);
    let known = counterexample(&known);
    assert_eq!(
        known["kind"]["where"]["locus"],
        json!({
            "node": source_locus["node"], "occurrence": "ambiguous", "region": region,
        })
    );
    assert_eq!(
        counterexample(
            &analyze_with_providers(&package_path, providers(Some(known.clone()))).item(0)
        ),
        known
    );
}

/// FR-750-AC-1: a fixture's covering `delta-complete` `unsat` settles
/// `proved`, `bounded-solver`, `uncertified`, naming the fixture.
#[test]
#[trace("TC-2100", "FR-750-AC-1")]
#[trace("TC-1187", "FR-447-AC-4")]
fn a_covering_delta_complete_proof_settles_proved_bounded_solver() {
    let entry = json!({"request_index": 0, "result": "proved", "certification": "uncertified",
        "basis": {"type": "bounded-solver", "method": "delta-complete",
            "horizon": {"numerator": "10", "denominator": "1"}, "jumps": 1,
            "exhaustive": ["time"]}});
    let (engine, seen) = answering("hybrid-fixture", entry_answer(entry));
    let (_, item) = first_item(
        "hybrid-750-1",
        &braking_pair(),
        named("SlowEnough", "hybrid-fixture"),
        json!({}),
        vec![engine],
    );
    let record = &item["record"];
    assert_eq!(record["result"], "proved", "{item}");
    assert_eq!(record["basis"]["type"], "bounded-solver", "{item}");
    assert_eq!(record["certification"], "uncertified", "{item}");
    assert_eq!(record["backend"], "hybrid-fixture", "{item}");
    assert_eq!(seen.calls(), 1, "the provider is dispatched once");
}

/// The original native hybrid issuer preserves registered-party proof labels,
/// rejected certificates and nonreproducing traces on both party routes.
#[test]
#[trace("FR-289-AC-3", "FR-290-AC-22", "FR-250-AC-2")]
fn hybrid_native_issuance_preserves_registered_party_and_evidence() {
    for (party, certification, suffix) in [
        (fsl_route::ProviderParty::FirstParty, "uncertified", "first"),
        (fsl_route::ProviderParty::ThirdParty, "trusted", "third"),
    ] {
        let proof = json!({"request_index": 0, "result": "proved", "certification": "uncertified",
            "basis": {"type": "bounded-solver", "method": "delta-complete",
                "horizon": {"numerator": "10", "denominator": "1"}, "jumps": 1,
                "exhaustive": ["time"]}});
        let (engine, seen) = answering_party("hybrid-fixture", entry_answer(proof), party);
        let (_, item) = first_item(
            &format!("hybrid-sealed-proof-{suffix}"),
            &braking_pair(),
            named("SlowEnough", "hybrid-fixture"),
            json!({}),
            vec![engine],
        );
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["certification"], certification, "{item}");
        assert_eq!(item["record"]["basis"]["type"], "bounded-solver", "{item}");
        assert_eq!(seen.calls(), 1);

        let (engine, seen) = answering_party(
            "hybrid-fixture",
            entry_answer(picard_violating_entry("delta-complete", 3)),
            party,
        );
        let (_, rejected) = first_item(
            &format!("hybrid-sealed-rejected-{suffix}"),
            &braking_pair(),
            named("SlowEnough", "hybrid-fixture"),
            json!({}),
            vec![engine],
        );
        assert_eq!(rejected["record"]["result"], "inconclusive", "{rejected}");
        assert!(
            rejected["record"].get("certification").is_none(),
            "{rejected}"
        );
        assert_eq!(
            rejected["record"]["cause"],
            json!({"kind": "certificate-rejected", "rule": "picard", "at": "/certificate/steps/0"}),
            "{rejected}"
        );
        assert_eq!(seen.calls(), 1);

        let (engine, seen) = answering_party(
            "hybrid-fixture",
            |_| HybridAnswer {
                verdict: HybridVerdict::Refuted(Box::new(point_counterexample_with_acceleration(
                    1, 20,
                ))),
                certificate: None,
            },
            party,
        );
        let (_, disagreement) = first_item(
            &format!("hybrid-sealed-parity-{suffix}"),
            &braking_pair(),
            named("TooSlow", "hybrid-fixture"),
            json!({}),
            vec![engine],
        );
        assert_eq!(
            disagreement["record"]["result"], "inconclusive",
            "{disagreement}"
        );
        assert_eq!(
            disagreement["record"]["cause"]["kind"], "replay-parity",
            "{disagreement}"
        );
        assert!(
            disagreement.get("counterexample").is_none(),
            "{disagreement}"
        );
        assert_eq!(seen.calls(), 1);
    }
}

/// Native hybrid context keeps the actual checked occurrence and a pre-existing
/// native stop through bounded settlement.
#[test]
#[trace("FR-289-AC-3", "FR-1051-AC-43")]
fn hybrid_native_issuance_retains_original_claim_and_native_stop() {
    use fsl_replay::settle::hybrid::{settle_hybrid_answer, HybridTerminalRefusal};
    use fsl_replay::{HybridBounds, HybridCheckBounds, HybridCheckLimits};
    use fsl_replay_base::proof_result::transfer_context::TransferOwner;

    let package =
        crate::counter::package_from_text(&crate::counter::document(false), &braking_pair());
    let occurrence = |name: &str| {
        let site = package
            .checker_record()
            .hybrid_claim_sites()
            .iter()
            .find(|site| site.name == name)
            .expect("actual checked hybrid occurrence");
        let fixture = FixtureContext::new();
        copied_hybrid_occurrence(
            &site.identity,
            &site.claim,
            fixture.bounds(),
            fixture.storage(),
        )
    };
    let proof = || {
        HybridVerdict::Solved(fsl_replay::SolverResult {
            method: fsl_replay::SolverMethod::DeltaComplete,
            outcome: fsl_replay::SolverOutcome::Unsat,
            coverage: fsl_replay::SolverCoverage::Bounded {
                horizon: fsl_replay::SolverHorizon::new(
                    exact(10),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("positive horizon"),
                jumps: 1,
                exhaustive: std::collections::BTreeSet::from([fsl_replay::BoundDimension::Time]),
            },
        })
    };
    let index = fsl_foundation::RequestIndex::new(7);
    let backend = fsl_foundation::BackendId::new("hybrid-original-owner");
    let selected = occurrence("SlowEnough");
    let fixture = FixtureContext::new();
    let replay = HybridReplayBounds::new(10_000, fixture.bounds().cancel().clone());
    let check = HybridCheckBounds::new(
        HybridCheckLimits {
            max_boxes: 10_000,
            max_constraints: 10_000,
            max_witnesses: 10_000,
            max_coefficient_bits: fixture.bounds().limits().integer_bits,
        },
        fixture.bounds().cancel().clone(),
    );
    let bounds = HybridBounds {
        replay: &replay,
        check: &check,
    };
    let (terminal, counterexample, certificate) = settle_hybrid_answer(
        index,
        backend.clone(),
        fsl_replay::settle::hybrid::HybridTerminalSubject::Source(&package),
        &selected,
        proof(),
        None,
        fsl_route::ProviderParty::FirstParty,
        bounds,
        &crate::route::TestRoot::new().exec(),
    )
    .expect("funded native provider holding");
    assert_eq!(
        terminal.value().certification(),
        Some(fsl_replay::Certification::Uncertified)
    );
    assert!(counterexample.is_none() && certificate.is_none());
    let context = terminal
        .transfer_context()
        .expect("native original claim custody");
    assert_eq!(context.claim(), &selected);
    assert!(
        matches!(context.owner(), TransferOwner::Source(original) if Arc::ptr_eq(original, &package.shared_graph()))
    );
    // An earlier real native stop remains the result. The bounded execution
    // context carries the route limits while the hybrid replay bounds retain
    // their own zero-step stop.
    let stopped_replay = HybridReplayBounds::new(0, fixture.bounds().cancel().clone());
    let stopped_bounds = HybridBounds {
        replay: &stopped_replay,
        check: &check,
    };
    let (stopped, counterexample, _) = settle_hybrid_answer(
        index,
        backend.clone(),
        fsl_replay::settle::hybrid::HybridTerminalSubject::Source(&package),
        &occurrence("TooSlow"),
        HybridVerdict::Refuted(Box::new(point_counterexample())),
        None,
        fsl_route::ProviderParty::FirstParty,
        stopped_bounds,
        &crate::route::TestRoot::new().exec(),
    )
    .expect("original native visit stop remains nondecisive");
    assert!(matches!(
        stopped.value().incomplete_cause(),
        Some(fsl_replay::IncompleteCause::Stopped { stop })
            if stop.setting == Some("hybrid.max_replay_steps") && stop.bound == Some(0)
    ));
    assert!(counterexample.is_none() && stopped.transfer_context().is_none());

    let foreign = crate::counter::package_from_text(
        &crate::counter::document(false),
        &braking(&claim("Foreign", "always [0, 17] holds(h.v > 1)")),
    );
    let site = &foreign.checker_record().hybrid_claim_sites()[0];
    let fixture = FixtureContext::new();
    let foreign_occurrence = copied_hybrid_occurrence(
        &site.identity,
        &site.claim,
        fixture.bounds(),
        fixture.storage(),
    );
    assert!(matches!(
        settle_hybrid_answer(
            index,
            backend,
            fsl_replay::settle::hybrid::HybridTerminalSubject::Source(&package),
            &foreign_occurrence,
            proof(),
            None,
            fsl_route::ProviderParty::FirstParty,
            stopped_bounds,
            &crate::route::TestRoot::new().exec()
        ),
        Err(HybridTerminalRefusal::ForeignClaim(_))
    ));
}

/// FR-750-AC-6: an item's `options` reach the provider as the strings the
/// request wrote, and its exact numbers are read only as FSpec FR-193
/// `{numerator, denominator}` objects.
#[test]
#[trace("TC-3035", "FR-750-AC-6")]
fn item_options_reach_the_provider_as_strings() {
    let entry = json!({"request_index": 0, "result": "proved", "certification": "uncertified",
        "basis": {"type": "bounded-solver", "method": "delta-complete",
            "horizon": rational("10"), "jumps": 1, "exhaustive": ["time"]}});
    let (engine, seen) = answering("hybrid-fixture", entry_answer(entry));
    let (_, item) = first_item(
        "hybrid-750-6",
        &braking_pair(),
        json!([{"claim": "SlowEnough", "backend": "hybrid-fixture",
            "options": {"step": "1/16"}}]),
        json!({}),
        vec![engine],
    );
    assert_eq!(item["record"]["result"], "proved", "{item}");
    let requests = seen.requests();
    assert_eq!(requests.len(), 1);
    assert_eq!(
        requests[0].0,
        BTreeMap::from([("step".to_owned(), "1/16".to_owned())])
    );
}

/// FR-750-AC-2: `Engine::hybrid` refuses a descriptor whose `dynamics` lacks
/// `hybrid`, naming the backend and `invalid-dynamics`.
#[test]
#[trace("TC-2100", "FR-750-AC-2")]
fn a_hybrid_provider_without_hybrid_dynamics_is_refused() {
    let refused = hybrid_engine(
        &json!({"backend": "discrete-only", "dynamics": ["discrete"],
        "advertises": [{"kind": "temporal-satisfaction", "mode": "bounded"}],
        "bounds": {"max_solver_steps": 1000, "max_solver_time": 1}}),
    );
    let error = refused.expect_err("no engine is made");
    assert!(error.contains("discrete-only"), "{error}");
    assert!(error.contains("invalid-dynamics"), "{error}");
}

pub(crate) fn point_trace(before_v: &str) -> Value {
    let state = |mode: &str, time: &str, v: &str| {
        json!({"mode": mode, "time": interval(time, time),
            "enclosure": {"v": interval(v, v), "a": interval("2", "2")}})
    };
    json!({"start": state("Moving", "0", "20"), "jumps": [{"transition": 0,
        "before": {"time": interval("10", "10"),
            "enclosure": {"v": interval(before_v, before_v), "a": interval("2", "2")}},
        "state": state("Stopped", "10", "0")}]})
}

pub(crate) fn refuted_entry(trace: Value) -> Value {
    json!({"request_index": 0, "result": "refuted", "counterexample": 0,
        "counterexamples": [{"type": "hybrid-counterexample", "kind": "formula",
            "trace": trace}]})
}

fn exact(value: i64) -> Rational {
    fixture_rational(value, 1)
}

fn point_counterexample() -> fsl_replay::HybridCounterexample {
    point_counterexample_with_acceleration(2, 10)
}

fn point_counterexample_with_acceleration(
    acceleration: i64,
    transition_time: i64,
) -> fsl_replay::HybridCounterexample {
    use fsl_replay::{
        ExactInterval, HybridCounterexample, HybridCounterexampleKind, HybridTrace, TraceBefore,
        TraceJump, TraceState,
    };
    let interval = |value| {
        ExactInterval::point(exact(value), fixture_bounds(), fixture_storage())
            .expect("the fixture point fits")
    };
    let state = |mode, time, v| TraceState {
        mode: ModeIndex::new(mode),
        time: interval(time),
        enclosure: vec![interval(v), interval(acceleration)],
    };
    HybridCounterexample {
        kind: HybridCounterexampleKind::Formula,
        trace: HybridTrace {
            start: state(0, 0, 20),
            jumps: vec![TraceJump {
                transition: 0,
                before: Some(TraceBefore {
                    time: interval(transition_time),
                    enclosure: vec![interval(0), interval(acceleration)],
                }),
                state: state(1, transition_time, 0),
            }],
            delta: None,
            loop_to: None,
            end: None,
        },
    }
}

fn hybrid_replay_request(
    unit: &str,
    counterexample: fsl_replay::HybridCounterexample,
) -> fsl_replay::ReplayRequestWire {
    hybrid_replay_request_for(unit, "TooSlow", counterexample)
}

/// The replay request of the claim `claim` of `unit` carrying
/// `counterexample`.
fn hybrid_replay_request_for(
    unit: &str,
    claim: &str,
    counterexample: fsl_replay::HybridCounterexample,
) -> fsl_replay::ReplayRequestWire {
    let source = SourceIdentity::new("agent-ix", "hybrid-replay");
    let fixture = FixtureContext::new();
    let compiled = fsl_replay::compile_package(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: source.clone(),
                package_name: "hybrid-package".to_owned(),
                path: "hybrid.native",
                bytes: unit.as_bytes(),
            },
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            &fsl_replay::DependencyInput::default(),
            fsl_replay::StageLimits::default(),
            fsl_replay::ReplayLimits::default(),
        ),
        &fixture.exec(),
    )
    .expect("the hybrid unit compiles");
    fsl_replay::ReplayRequestWire {
        certificate: None,
        package: fsl_replay::ReplayPackage::read(
            compiled.package().bytes(),
            fsl_replay::ReplayLimits::default().input_bytes,
        )
        .expect("the emitted package is a replay package"),
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: fsl_replay::RequestTargetWire::state_clause(
            fsl_replay::QualifiedName::new(vec![fixture_identifier(claim)])
                .expect("the claim name is qualified"),
        ),
        source: Arc::new(fsl_replay::ReplaySource::Hybrid(Box::new(counterexample))),
        invocation: None,
        observation: None,
        source_invocation: None,
        obligation_identity: crate::fixture_ids::obligation_identity(),
        backend: "hybrid-fixture".to_owned(),
        state_environment: fsl_replay::StateEnvironment::new(Vec::new()),
        value_limits: crate::route::value_limits(),
        stage_limits: std::collections::BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(source.authority, source.identity, unit.as_bytes().to_vec())],
        documents: Vec::new(),
    }
}

/// FR-751-AC-1 and FSpec FR-652-AC-1: an accepted `inductive-enclosure`
/// settles `certified`; one excluding the initial `v = 20` is rejected at
/// rule (a) at the `Moving` box and settles `inconclusive`,
/// `certificate-rejected`.
#[test]
#[trace("TC-2101", "FR-751-AC-1")]
#[trace("FSpec-TC-2049", "FSpec-FR-652-AC-6")]
#[trace("FSpec-TC-1605", "FSpec-FR-652-AC-1")]
fn an_inductive_enclosure_certificate_is_checked_in_the_core() {
    let unit = braking(&claim("Bounded", "always holds(h.v < 30)"));
    let (_, accepted) = first_checked_item(
        "hybrid-751-1a",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &inductive_entry("20"))],
    );
    assert_eq!(accepted["record"]["result"], "proved", "{accepted}");
    assert_eq!(
        accepted["record"]["certification"], "certified",
        "{accepted}"
    );
    assert_eq!(accepted["certificate"]["accepted"], true, "{accepted}");
    let (_, rejected) = first_checked_item(
        "hybrid-751-1b",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &inductive_entry("19"))],
    );
    assert_eq!(rejected["record"]["result"], "inconclusive", "{rejected}");
    assert!(
        rejected["record"].get("certification").is_none(),
        "{rejected}"
    );
    assert_eq!(
        rejected["record"]["cause"],
        json!({"kind": "certificate-rejected", "rule": "a", "at": "/certificate/boxes/Moving"}),
        "{rejected}"
    );
    assert_eq!(rejected["certificate"]["accepted"], false, "{rejected}");
    assert_eq!(rejected["certificate"]["rule"], "a", "{rejected}");
    assert_eq!(
        rejected["certificate"]["at"], "/certificate/boxes/Moving",
        "{rejected}"
    );
    let mut bare = inductive_entry("20");
    bare.as_object_mut().expect("object").remove("certificate");
    let (_, unchecked) = first_checked_item(
        "hybrid-751-1c",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &bare)],
    );
    assert_eq!(unchecked["record"]["result"], "proved", "{unchecked}");
    assert_eq!(
        unchecked["record"]["certification"], "uncertified",
        "{unchecked}"
    );
}

/// Ordinary hybrid settlement preserves validation that establishes the
/// verdict but writes its portable certificate only on request.
#[test]
#[trace("FR-750-AC-26", "FR-751-AC-11")]
fn hybrid_certificate_checking_is_opt_in_and_checked_mutations_still_refuse() {
    let unit = braking(&claim("Bounded", "always holds(h.v < 30)"));
    let accepted_entry = inductive_entry("20");
    let mutated_entry = inductive_entry("19");

    let (_, ordinary) = first_item(
        "hybrid-evidence-off-valid",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &accepted_entry)],
    );
    assert_eq!(ordinary["checking"], "not-checked", "{ordinary}");
    assert_eq!(ordinary["record"]["result"], "proved", "{ordinary}");
    assert_eq!(
        ordinary["record"]["certification"], "uncertified",
        "{ordinary}"
    );
    assert!(ordinary.get("certificate").is_none(), "{ordinary}");

    let (_, checked) = first_checked_item(
        "hybrid-evidence-checked-valid",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &accepted_entry)],
    );
    assert_eq!(checked["checking"], "checked", "{checked}");
    assert_eq!(checked["record"]["result"], "proved", "{checked}");
    assert_eq!(checked["record"]["certification"], "certified", "{checked}");
    assert_eq!(checked["certificate"]["accepted"], true, "{checked}");

    let (_, ordinary_mutation) = first_item(
        "hybrid-evidence-off-mutated",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &mutated_entry)],
    );
    assert_eq!(
        ordinary_mutation["checking"], "not-checked",
        "{ordinary_mutation}"
    );
    assert_eq!(
        ordinary_mutation["record"]["result"], "inconclusive",
        "{ordinary_mutation}"
    );
    assert_eq!(
        ordinary_mutation["record"]["cause"],
        json!({"kind": "certificate-rejected", "rule": "a", "at": "/certificate/boxes/Moving"}),
        "{ordinary_mutation}"
    );
    assert!(
        ordinary_mutation.get("certificate").is_none(),
        "{ordinary_mutation}"
    );

    let (_, checked_mutation) = first_checked_item(
        "hybrid-evidence-checked-mutated",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &mutated_entry)],
    );
    assert_eq!(
        checked_mutation["checking"], "checked",
        "{checked_mutation}"
    );
    assert_eq!(
        checked_mutation["record"]["result"], "inconclusive",
        "{checked_mutation}"
    );
    assert_eq!(
        checked_mutation["certificate"]["accepted"], false,
        "{checked_mutation}"
    );
    assert_eq!(
        checked_mutation["certificate"]["rule"], "a",
        "{checked_mutation}"
    );
}

/// A `bounded-solver` proof by `method` covering horizon 10 whose one-step
/// `flowpipe` certificate violates the Picard condition.
fn picard_violating_entry(method: &str, jumps: u32) -> Value {
    json!({"request_index": 0, "result": "proved", "certification": "uncertified",
        "basis": {"type": "bounded-solver", "method": method,
            "horizon": rational("10"), "jumps": jumps, "exhaustive": ["time"]},
        "certificate": {"type": "flowpipe", "steps": [{"mode": "Moving",
            "time": interval("0", "10"), "step": rational("10"),
            "box": {"v": interval("0", "20"), "a": interval("1", "2")},
            "apriori": {"v": interval("19", "20"), "a": interval("1", "2")}}]}})
}

/// The first item of `SlowEnough` answered with `entry`, whose certificate
/// is rejected `picard`: `inconclusive`, with no certification.
fn assert_rejected_picard(name: &str, entry: &Value) {
    let (_, item) = first_checked_item(
        name,
        &braking_pair(),
        named("SlowEnough", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", entry)],
    );
    assert_eq!(item["record"]["result"], "inconclusive", "{item}");
    assert!(item["record"].get("certification").is_none(), "{item}");
    assert_eq!(
        item["record"]["cause"],
        json!({"kind": "certificate-rejected", "rule": "picard", "at": "/certificate/steps/0"}),
        "{item}"
    );
    assert_eq!(item["certificate"]["accepted"], false, "{item}");
    assert_eq!(item["certificate"]["at"], "/certificate/steps/0", "{item}");
}

/// FR-751-AC-2 and FSpec FR-652-AC-2: a `flowpipe` step violating the Picard
/// condition is rejected at that step and the item settles `inconclusive`.
#[test]
#[trace("TC-2101", "FR-751-AC-2")]
#[trace("FSpec-TC-1605", "FSpec-FR-652-AC-2")]
fn a_flowpipe_step_violating_picard_is_rejected() {
    assert_rejected_picard(
        "hybrid-751-2",
        &picard_violating_entry("flowpipe-outward-rounded", 1),
    );
}

/// FR-250-AC-2: a δ-complete proof whose FSpec FR-652 certificate FR-751
/// rejects settles `inconclusive`, `certificate-rejected`, with no
/// certification.
#[test]
#[trace("TC-705", "FR-250-AC-2")]
fn a_delta_complete_proof_with_a_rejected_certificate_is_not_proved() {
    assert_rejected_picard("hybrid-250-2", &picard_violating_entry("delta-complete", 3));
}

/// FSpec FR-652-AC-4: a `flowpipe` certificate on an `inductive-solver`
/// entry refuses `invalid_result`/`invalid-value` at `/certificate`.
#[test]
#[trace("FSpec-TC-1605", "FSpec-FR-652-AC-4")]
fn a_mismatched_certificate_form_refuses_at_certificate() {
    let mut entry = inductive_entry("20");
    entry["certificate"] = json!({"type": "flowpipe", "steps": []});
    let unit = braking(&claim("Bounded", "always holds(h.v < 30)"));
    let (fixture, _) = answering("hybrid-fixture", move |request| {
        let read = HybridAnswer::read_entry(
            &entry,
            &[],
            request.input.source_graph().unwrap(),
            request.input.claim(),
            request.wire,
        );
        assert!(
            matches!(
                &read,
                Err(fsl_replay::HybridEntryRefusal::Entry(
                    fsl_replay::PluginResultRefusal::Malformed { pointer, .. }
                )) if pointer == "/certificate"
            ),
            "{read:?}"
        );
        let mut base = entry.clone();
        base.as_object_mut().expect("object").remove("certificate");
        let mut answer = entry_answer(base)(request);
        answer.certificate = entry.get("certificate").cloned();
        answer
    });
    let (_, item) = first_checked_item(
        "hybrid-652-4",
        &unit,
        named("Bounded", "hybrid-fixture"),
        json!({}),
        vec![fixture],
    );
    let text = item.to_string();
    assert!(text.contains("invalid_result"), "{item}");
    assert!(text.contains("/certificate"), "{item}");
}

/// FSpec FR-652-AC-3's `Grow`: `v' = 1 - 1 / (1 + v * v)` is not a
/// polynomial flow, and its interval value over `[a, b]` with `a >= 1` is
/// exactly `[f(a), f(b)]`, so narrow boxes stay narrow.
const GROW: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile p = \"filament.temporal.infinite-trace/v1\";\n\
     hybrid Grow using p {\n\
       initial { mode Up when { v = 1 }; }\n\
       mode Up invariant { v >= 1 and v <= 100 } flow { v' = 1 - 1 / (1 + v * v); }\n\
     }\n\
     temporal Below using p over (h: Grow) clock \"model-time\" \
     on origin { always [0, 40] holds(h.v < 30) }\n";

/// The nine-step `validated-witness` of FSpec FR-652-AC-3, cut to its
/// first `steps` steps: step `k` spans `[4k, 4k + 4]` with `box`
/// `v [l_k, 1 + 4k]` and a-priori box `v [l_k, 5 + 4k]`. Each `l_{k+1}` is
/// at most `l_k + 4 * f(l_k)`, `f(v) = 1 - 1 / (1 + v * v)` being increasing
/// and below 1, so every step satisfies the Picard condition and its
/// successor lies in the next box; step 8's `box` `v [30, 33]` at time 32 is
/// the decisive box.
fn grow_witness(steps: usize) -> Value {
    const LOWER: [&str; 9] = [
        "1", "3", "33/5", "21/2", "72/5", "183/10", "111/5", "261/10", "30",
    ];
    let dwell: Vec<Value> = LOWER
        .iter()
        .take(steps)
        .enumerate()
        .map(|(k, lower)| {
            let k = u32::try_from(k).expect("nine steps");
            json!({"mode": "Up",
                "time": interval(&(4 * k).to_string(), &(4 * k + 4).to_string()),
                "step": rational("4"),
                "box": {"v": interval(lower, &(1 + 4 * k).to_string())},
                "apriori": {"v": interval(lower, &(5 + 4 * k).to_string())}})
        })
        .collect();
    json!({"type": "validated-witness", "dwells": [dwell]})
}

/// FSpec FR-652-AC-3 and FR-193-AC-22: a point trace through a mode whose
/// flow is not polynomial refutes with an accepted `validated-witness` whose
/// decisive box makes the claim definitely false, and stays `inconclusive`
/// without one or with a witness whose boxes only straddle `v = 30`.
#[test]
#[trace("FSpec-TC-1605", "FSpec-FR-652-AC-3")]
#[trace("FSpec-TC-1605", "FSpec-FR-193-AC-22")]
fn a_validated_witness_refutes_through_a_non_polynomial_flow() {
    let trace = json!({"start": {"mode": "Up", "time": interval("0", "0"),
        "enclosure": {"v": interval("1", "1")}}, "jumps": []});
    let witness = grow_witness(9);
    let entry = |certificate: Option<&Value>| {
        let mut entry = json!({"request_index": 0, "result": "inconclusive",
            "cause": {"type": "solver-inconclusive", "trace": trace.clone()}});
        if let Some(certificate) = certificate {
            entry["certificate"] = certificate.clone();
        }
        entry
    };
    let (_, with) = first_checked_item(
        "hybrid-652-3a",
        GROW,
        named("Below", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &entry(Some(&witness)))],
    );
    assert_eq!(with["record"]["result"], "refuted", "{with}");
    assert_eq!(with["certificate"]["accepted"], true, "{with}");
    let (_, without) = first_checked_item(
        "hybrid-652-3b",
        GROW,
        named("Below", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &entry(None))],
    );
    assert_eq!(without["record"]["result"], "inconclusive", "{without}");
    // Cut after the step at [28, 32]: its `B` `v [261/10, 33]` straddles 30.
    let cut = grow_witness(8);
    // One step at [0, 40]: `B` `v [1, 41]` satisfies Picard but straddles 30.
    let single = json!({"type": "validated-witness", "dwells": [[{"mode": "Up",
        "time": interval("0", "40"), "step": rational("40"),
        "box": {"v": interval("1", "1")}, "apriori": {"v": interval("1", "41")}}]]});
    for (name, straddling, at) in [
        ("hybrid-652-3c", &cut, "/certificate/dwells/0/7"),
        ("hybrid-652-3d", &single, "/certificate/dwells/0/0"),
    ] {
        let (_, item) = first_checked_item(
            name,
            GROW,
            named("Below", "hybrid-fixture"),
            json!({}),
            vec![hybrid_fixture("hybrid-fixture", &entry(Some(straddling)))],
        );
        assert_eq!(item["record"]["result"], "inconclusive", "{item}");
        assert_eq!(item["certificate"]["accepted"], false, "{item}");
        assert_eq!(item["certificate"]["rule"], "witness-violation", "{item}");
        assert_eq!(item["certificate"]["at"], at, "{item}");
    }
}

/// FR-450-AC-11: a provider's `refuted` entry whose trace exact replay
/// cannot decide settles `refuted` when its `validated-witness` is accepted,
/// and `inconclusive`, `replay-parity` `not-exact`, when it is rejected.
#[test]
#[trace("TC-1221", "FR-450-AC-11")]
fn an_accepted_witness_settles_a_not_exact_provider_refutation() {
    let trace = json!({"start": {"mode": "Up", "time": interval("0", "0"),
        "enclosure": {"v": interval("1", "1")}}, "jumps": []});
    let entry = |witness: Value| {
        let mut entry = refuted_entry(trace.clone());
        entry["certificate"] = witness;
        entry
    };
    let (_, accepted) = first_checked_item(
        "hybrid-450-11a",
        GROW,
        named("Below", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &entry(grow_witness(9)))],
    );
    assert_eq!(accepted["record"]["result"], "refuted", "{accepted}");
    assert_eq!(accepted["certificate"]["accepted"], true, "{accepted}");
    assert!(
        accepted["counterexample"]
            .to_string()
            .contains("hybrid-counterexample"),
        "{accepted}"
    );
    let (_, rejected) = first_checked_item(
        "hybrid-450-11b",
        GROW,
        named("Below", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &entry(grow_witness(8)))],
    );
    assert_eq!(rejected["record"]["result"], "inconclusive", "{rejected}");
    assert_eq!(
        rejected["certificate"]["rule"], "witness-violation",
        "{rejected}"
    );
    let text = rejected.to_string();
    assert!(text.contains("replay-parity"), "{rejected}");
    assert!(text.contains("hybrid-trace"), "{rejected}");
    assert!(text.contains("not-exact"), "{rejected}");
    assert_eq!(
        rejected["record"]["cause"]["parity"]["disagreement"]["type"], "not-exact",
        "{rejected}"
    );
    // FR-450-AC-3: the disagreement retains the complete counterexample.
    assert_eq!(
        rejected["record"]["cause"]["parity"]["disagreement"]["counterexample"]["type"],
        "hybrid-counterexample",
        "{rejected}"
    );
    assert!(rejected.get("counterexample").is_none(), "{rejected}");
}

/// `Braking`'s flowpipe: 160 `Moving` steps of 1/16 s contracted to
/// `v >= 0`, then one `Stopped` jump step whose time is `jump_time`.
fn braking_flowpipe(jump_time: (&str, &str)) -> Value {
    let mut steps = Vec::new();
    for k in 0..160_u32 {
        let start = format!("{k}/16");
        let end = format!("{}/16", k + 1);
        let upper = format!("{}/16", 320 - k);
        steps.push(
            json!({"mode": "Moving", "time": interval(&start, &end), "step": rational("1/16"),
            "box": {"v": interval("0", &upper), "a": interval("1", "2")},
            "apriori": {"v": interval("0", &upper), "a": interval("1", "2")}}),
        );
    }
    steps.push(
        json!({"mode": "Stopped", "from": {"dwell": 0, "transition": 0},
        "time": interval(jump_time.0, jump_time.1), "step": rational("10"), "box": {"v": interval("0", "0"), "a": interval("1", "2")},
        "apriori": {"v": interval("0", "0"), "a": interval("1", "2")}}),
    );
    json!({"request_index": 0, "result": "proved", "certification": "uncertified",
        "basis": {"type": "bounded-solver", "method": "flowpipe-outward-rounded",
            "horizon": rational("10"), "jumps": 1, "exhaustive": ["time"]},
        "certificate": {"type": "flowpipe", "steps": steps}})
}

/// FSpec FR-652-AC-5: a flowpipe whose `Moving` boxes stop at the boundary
/// invariant and whose one jump step carries the narrowed jump time
/// `[0, 10]` is accepted; a jump step omitting time 0 is rejected with rule
/// `jump`; one with time `[0, 20]` contains the narrowed jump time and is
/// accepted; against a violated claim it is rejected with rule `claim`.
#[test]
#[trace("FSpec-TC-1605", "FSpec-FR-652-AC-5")]
fn a_flowpipe_jump_step_carries_the_guarded_part_and_its_jump_times() {
    let unit = braking_pair();
    let check = |name: &str, claim: &str, jump_time: (&str, &str)| {
        first_checked_item(
            name,
            &unit,
            named(claim, "hybrid-fixture"),
            json!({}),
            vec![hybrid_fixture(
                "hybrid-fixture",
                &braking_flowpipe(jump_time),
            )],
        )
        .1
    };
    let accepted = check("hybrid-652-5a", "SlowEnough", ("0", "10"));
    assert_eq!(
        accepted["record"]["certification"], "certified",
        "{accepted}"
    );
    let late = check("hybrid-652-5b", "SlowEnough", ("1", "10"));
    assert_eq!(late["record"]["result"], "inconclusive", "{late}");
    assert_eq!(late["certificate"]["accepted"], false, "{late}");
    assert_eq!(
        late["certificate"]["at"], "/certificate/steps/160",
        "{late}"
    );
    assert_eq!(late["certificate"]["rule"], "jump", "{late}");
    let wide = check("hybrid-652-5d", "SlowEnough", ("0", "20"));
    assert_eq!(wide["record"]["certification"], "certified", "{wide}");
    let violated = check("hybrid-652-5c", "TooSlow", ("0", "10"));
    assert_eq!(violated["record"]["result"], "inconclusive", "{violated}");
    assert_eq!(violated["certificate"]["accepted"], false, "{violated}");
    assert_eq!(violated["certificate"]["rule"], "claim", "{violated}");
}

/// FSpec FR-193-AC-23: a trace cut by `end` inside its last dwell replays
/// exactly to the bad prefix; a wrong `end` does not reproduce at `/end`; an
/// `end` outside the invariant fails static check 6; `end` with `loop`
/// refuses at `/end` (FR-450-AC-10).
#[test]
#[trace("FSpec-TC-373", "FSpec-FR-193-AC-23")]
#[trace("TC-1221", "FR-450-AC-10")]
fn a_trace_cut_by_end_replays_to_its_bad_prefix() {
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Braking using p {\n\
           mode Moving invariant { v >= 0 and v <= 20 and a >= 1 and a <= 2 }\n\
             flow { v' = -a; a' = 0; t' = 1; }\n\
             transition to Stopped when { v = 0 } reset { v = 0 };\n\
           mode Stopped invariant { v = 0 }\n\
             flow { v' = 0; a' = 0; t' = 1; }\n\
         }\n\
         temporal TooSlow using p over (h: Braking) clock \"model-time\" on origin {\n\
           always [0, 10] holds(h.v > 5)\n\
         }\n";
    let trace = |end_v: &str| {
        json!({"start": {"mode": "Moving", "time": interval("0", "0"),
            "enclosure": {"v": interval("20", "20"), "a": interval("2", "2"),
                "t": interval("0", "0")}},
            "jumps": [], "end": {"time": interval("8", "8"),
            "enclosure": {"v": interval(end_v, end_v), "a": interval("2", "2"),
                "t": interval("8", "8")}}})
    };
    let run = |name: &str, trace: Value| {
        let entry = refuted_entry(trace);
        let (fixture, _) = answering("hybrid-fixture", move |request| {
            let answer = entry_answer(entry.clone())(request);
            if let fsl_analyze::provider::HybridAnswer {
                verdict: HybridVerdict::Refuted(counterexample),
                ..
            } = &answer
            {
                assert!(
                    counterexample.trace.end.is_some(),
                    "end survives wire read-back"
                );
                let fixture = FixtureContext::new();
                let bounds = HybridReplayBounds::new(1_000_000, fixture.bounds().cancel().clone());
                let replay = fsl_replay::exact_replay(
                    request.input.source_graph().unwrap(),
                    request.input.claim(),
                    &counterexample.trace,
                    &bounds,
                );
                let bad_prefix = counterexample
                    .trace
                    .end
                    .as_ref()
                    .is_some_and(|end| end.enclosure[0].lower == exact(4));
                match (bad_prefix, replay) {
                    (true, Ok(ExactReplay::Reproduced(_))) => {}
                    (false, Ok(ExactReplay::NotReproduced { at, .. })) => {
                        assert_eq!(at.to_string(), "/end");
                    }
                    (expected, actual) => {
                        panic!("expected bad-prefix={expected}, got {actual:?}")
                    }
                }
            }
            answer
        });
        first_item(
            name,
            unit,
            named("TooSlow", "hybrid-fixture"),
            json!({}),
            vec![fixture],
        )
        .1
    };
    let reproduced = run("hybrid-193-23a", trace("4"));
    assert_eq!(reproduced["record"]["result"], "refuted", "{reproduced}");
    let wrong = run("hybrid-193-23b", trace("5"));
    assert_eq!(wrong["record"]["result"], "inconclusive", "{wrong}");
}

/// FR-750-AC-9 (reader and irrational instant): the plugin reader reads a
/// written undefined-evaluation counterexample back to a `Refuted` answer
/// FR-450 reproduces, and an irrational instant is written as a rational
/// interval that contains it.
#[test]
#[trace("TC-3035", "FR-750-AC-9")]
fn an_undefined_evaluation_counterexample_reads_back() {
    use fsl_replay::{ExactInterval, ExactReplay, HybridTrace, TraceBefore, TraceState};

    let unit = "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Rising using p {\n\
           initial { mode Up when { v = 0 and a = 0 }; }\n\
           mode Up invariant { v >= 0 and v <= 2 and a = 0 } flow { v' = 1; a' = 0; }\n\
         }\n\
         temporal Undefined using p over (h: Rising) clock \"model-time\" on origin {\n\
           always [0, 2] holds(1 / (h.v * h.v - 2) != 0)\n\
         }\n";
    let point = |value| {
        ExactInterval::point(exact(value), fixture_bounds(), fixture_storage())
            .expect("the fixture point fits")
    };
    let (engine, _) = answering("hybrid-undefined-readback", move |request| {
        let claim_index = request
            .input
            .source_graph()
            .unwrap()
            .hybrid_claims()
            .iter()
            .position(|candidate| std::ptr::eq(candidate, request.input.claim()))
            .expect("the request claim belongs to its graph");
        let trace = HybridTrace {
            start: TraceState {
                mode: ModeIndex::new(0),
                time: point(0),
                enclosure: vec![point(0), point(0)],
            },
            jumps: Vec::new(),
            delta: None,
            loop_to: None,
            end: Some(TraceBefore {
                time: point(2),
                enclosure: vec![point(2), point(0)],
            }),
        };
        let ExactReplay::Reproduced(found) = fsl_replay::exact_replay(
            request.input.source_graph().unwrap(),
            request.input.claim(),
            &trace,
            &HybridReplayBounds::new(1_000_000, FixtureContext::new().bounds().cancel().clone()),
        )
        .expect("the point trace replays exactly") else {
            panic!("the trace reaches the irrational undefined instant");
        };
        let fsl_replay::HybridCounterexampleKind::UndefinedEvaluation { at, .. } = &found.kind
        else {
            panic!("the exact replay finds an undefined evaluation");
        };
        assert!(matches!(at.time, fsl_replay::ExactReal::Root(_)));
        let locus = fsl_replay::hybrid_locus_wire(
            request.input.source_graph().unwrap(),
            request.wire,
            claim_index,
            &at.locus,
        )
        .expect("the division has an emitted term locus");
        let wire = found
            .to_wire(
                request.input.model(),
                &|_| locus.clone(),
                &WireLimits::new(fixture_bounds(), fixture_storage()),
            )
            .expect("the counterexample spells");
        let entry = json!({"request_index": 0, "result": "refuted", "counterexample": 0,
            "counterexamples": [wire]});
        let counterexamples = entry["counterexamples"]
            .as_array()
            .expect("the entry has a counterexample array");
        HybridAnswer::read_entry(
            &entry,
            counterexamples,
            request.input.source_graph().unwrap(),
            request.input.claim(),
            request.wire,
        )
        .unwrap_or_else(|refusal| panic!("the irrational counterexample reads back: {refusal}"))
    });
    let (run, item) = first_item(
        "hybrid-undefined-readback",
        unit,
        named("Undefined", "hybrid-undefined-readback"),
        json!({}),
        vec![engine],
    );
    assert_eq!(item["record"]["result"], "refuted", "{}", run.document());
    assert_eq!(item["replay"]["reproduced"], true, "{}", run.document());
    let counterexample = item["counterexample"].to_string();
    assert!(counterexample.contains("undefined-evaluation"), "{item}");
    assert!(counterexample.contains("division-by-zero"), "{item}");
}

fn grow_counterexample() -> fsl_replay::HybridCounterexample {
    use fsl_replay::{
        ExactInterval, HybridCounterexample, HybridCounterexampleKind, HybridTrace, TraceState,
    };
    let point = |value| {
        ExactInterval::point(exact(value), fixture_bounds(), fixture_storage())
            .expect("the fixture point fits")
    };
    HybridCounterexample {
        kind: HybridCounterexampleKind::Formula,
        trace: HybridTrace {
            start: TraceState {
                mode: ModeIndex::new(0),
                time: point(0),
                enclosure: vec![point(1)],
            },
            jumps: Vec::new(),
            delta: None,
            loop_to: None,
            end: None,
        },
    }
}

fn grow_replay(certificate: Option<Value>) -> fsl_replay::ReplayRequestWire {
    let mut wire = hybrid_replay_request_for(GROW, "Below", grow_counterexample());
    wire.certificate = certificate;
    wire
}

/// FR-750-AC-15: a `Below` replay request carrying FSpec FR-652-AC-3's
/// witness at `/replay/certificate` writes the `hybrid` row
/// `reproduced-with-validated-witness`; the cut witness or none writes
/// `inconclusive` `not-exact`; the witness on a `function` request refuses
/// `unknown-member` at `/replay/certificate`.
#[test]
#[trace("TC-3035", "FR-750-AC-15")]
#[trace("FSpec-TC-2049", "FSpec-FR-323-AC-48")]
fn a_witness_refuted_hybrid_item_replays_with_validated_witness() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let mut row = |certificate: Option<Value>| -> Value {
        let result = replay(
            grow_replay(certificate),
            fsl_replay::ReplayLimits::default(),
        )
        .expect("the Grow counterexample settles as a row");
        serde_json::from_str(
            &replay_result_function_json(
                &result,
                Some(&mut output_owner),
                &WireLimits::new(fixture_bounds(), fixture_storage()),
            )
            .expect("the row serializes"),
        )
        .expect("the row is JSON")
    };
    let accepted = row(Some(grow_witness(9)));
    assert_eq!(
        accepted["settlement"], "reproduced-with-validated-witness",
        "{accepted}"
    );
    assert_eq!(accepted["category"], "success", "{accepted}");
    assert_eq!(
        accepted["replay"]["exact"]["outcome"], "not-exact",
        "{accepted}"
    );
    assert_eq!(accepted["counterexample"]["kind"], "formula", "{accepted}");
    for certificate in [Some(grow_witness(8)), None] {
        let inconclusive = row(certificate);
        assert_eq!(inconclusive["settlement"], "inconclusive", "{inconclusive}");
        assert_eq!(
            inconclusive["replay"]["exact"]["outcome"], "not-exact",
            "{inconclusive}"
        );
        assert_eq!(
            inconclusive["disagreement"]["disagreement"]["type"], "not-exact",
            "{inconclusive}"
        );
    }
    let mut foreign = grow_replay(Some(grow_witness(9)));
    foreign.source = Arc::new(fsl_replay::ReplaySource::Input(Vec::new()));
    let error = replay(foreign, fsl_replay::ReplayLimits::default())
        .expect_err("a certificate on a non-hybrid source is refused");
    assert_eq!(error.code(), fsl_foundation::Code::InvalidRuntimeInput);
    assert_eq!(error.cause(), Some("unknown-member"));
    assert_eq!(error.pointer().as_deref(), Some("/replay/certificate"));
    let wrong_form = replay(
        grow_replay(Some(json!({"type": "flowpipe", "steps": []}))),
        fsl_replay::ReplayLimits::default(),
    )
    .expect_err("a certificate that is not a validated-witness is refused");
    assert_eq!(wrong_form.cause(), Some("invalid-value"));
    assert_eq!(
        wrong_form.pointer().as_deref(),
        Some("/replay/certificate/type")
    );
    let mut malformed = grow_witness(9);
    malformed["dwells"][0][0]["from"] = json!({"dwell": 0, "transition": 0});
    let error = replay(
        grow_replay(Some(malformed)),
        fsl_replay::ReplayLimits::default(),
    )
    .expect_err("a structurally invalid witness is refused");
    assert_eq!(error.code(), fsl_foundation::Code::InvalidRuntimeInput);
    assert_eq!(
        error.pointer().as_deref(),
        Some("/replay/certificate/dwells/0/0/from")
    );
}

/// FR-750-AC-10: the refuted `TooSlow` item's `replay` resolves to the
/// hybrid claim and FR-098 writes the FSpec FR-323 `hybrid` row
/// `reproduced-with-evaluated-witness`; a non-reproducing trace writes
/// `inconclusive` with the `hybrid-trace` disagreement.
#[test]
#[trace("TC-3035", "FR-750-AC-10")]
fn a_refuted_hybrid_item_replays_through_fr_098() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let request = hybrid_replay_request(&braking_pair(), point_counterexample());
    let result = replay(request, fsl_replay::ReplayLimits::default())
        .expect("the hybrid counterexample replays");
    let fsl_replay::ReplayResult::Hybrid(row) = &result else {
        panic!("FR-323 dispatches the hybrid source to the hybrid arm: {result:?}");
    };
    assert_eq!(
        result.category(),
        filament_semantic_value::catalog::Category::Success
    );
    let wire: Value = serde_json::from_str(
        &replay_result_function_json(
            &result,
            Some(&mut output_owner),
            &WireLimits::new(fixture_bounds(), fixture_storage()),
        )
        .expect("the hybrid result serializes"),
    )
    .expect("the result row is JSON");
    assert_eq!(wire["arm"], "hybrid");
    assert_eq!(wire["settlement"], "reproduced-with-evaluated-witness");
    assert_eq!(wire["category"], "success");
    assert_eq!(wire["replay"]["exact"]["outcome"], "reproduced");
    assert_eq!(wire["counterexample"]["kind"], "formula");
    assert!(matches!(
        row.settlement,
        fsl_replay::HybridReplaySettlement::Reproduced { .. }
    ));

    // With acceleration 1, the same path reaches Stopped only at t=20.
    // `TooSlow` holds throughout [0, 10], so exact replay must report that
    // the provider's refuted trace does not reproduce the claim violation.
    let non_reproducing = replay(
        hybrid_replay_request(
            &braking_pair(),
            point_counterexample_with_acceleration(1, 20),
        ),
        fsl_replay::ReplayLimits::default(),
    )
    .expect("a valid trace that does not violate TooSlow settles as a row");
    let non_reproducing_wire: Value = serde_json::from_str(
        &replay_result_function_json(
            &non_reproducing,
            Some(&mut output_owner),
            &WireLimits::new(fixture_bounds(), fixture_storage()),
        )
        .expect("the inconclusive hybrid result serializes"),
    )
    .expect("the result row is JSON");
    assert_eq!(
        non_reproducing.category(),
        filament_semantic_value::catalog::Category::Inconclusive
    );
    assert_eq!(non_reproducing_wire["settlement"], "inconclusive");
    assert_eq!(
        non_reproducing_wire["replay"]["exact"]["outcome"],
        "not-reproduced"
    );
    assert_eq!(
        non_reproducing_wire["disagreement"]["cause"],
        "hybrid-trace"
    );
    assert_eq!(
        non_reproducing_wire["disagreement"]["disagreement"]["type"],
        "not-reproduced"
    );
}

/// FR-1021-AC-1 and FR-1021-AC-3: the provider receives the candidate with its
/// exact Rational schedule, and its enclosure proves the jump at the horizon.
#[test]
#[trace("TC-3035", "FR-1021-AC-1", "FR-1021-AC-3")]
fn a_plan_validation_item_uses_the_exact_rational_guard_crossing() {
    let workspace = Workspace::new("tc-3035-hybrid-plan");
    let unit = r#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
hybrid Tank using p {
  initial { mode Fill when { h = 0 }; }
  mode Fill invariant { h <= 10 } flow { h' = 1; }
    transition to Drain when { h >= 8 } reset { h = h };
  mode Drain invariant { h >= 0 } flow { h' = -2; }
}
type Lengths = Int[0, 1];
synthesis Reach using p grammar Tank domain Lengths
  satisfies { Reach.final.mode = Tank::Mode::Drain };
"#;
    let program = workspace.write("unit.native", unit.as_bytes());
    let request = workspace.write(
        "request.json",
        json!({"format": "native-run/1", "request": {
            "models": [],
            "program": {"source": {"file": "unit.native", "authority": "test",
                "identity": "tc-3035-hybrid-plan", "document": "HybridPlan", "formal_revision": 1}},
            "synthesis": {"declaration": "Reach", "dwell_grid": {
                "type": "rational", "numerator": "1", "denominator": "1"}}
        }})
        .to_string()
        .as_bytes(),
    );

    assert_eq!(program, workspace.path("unit.native"));
    let observed = Arc::new(Mutex::new(None));
    let engine = recording_hybrid_engine(
        Arc::clone(&observed),
        false,
        Arc::new(AtomicBool::new(false)),
    );
    let result = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![engine],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&request, &mut crate::analyze_cli_support::Fr290)
    })
    .expect("the hybrid plan runs through its registered provider");
    let outcome: Value =
        serde_json::from_str(&result.value.to_string()).expect("the native-run result is JSON");
    assert_eq!(result.exit_code, 0, "{outcome}");
    assert_eq!(outcome["synthesis"]["status"], "feasible", "{outcome}");
    assert_eq!(
        outcome["synthesis"]["certification"], "certified",
        "{outcome}"
    );
    assert_eq!(
        outcome["synthesis"]["certificate"]["accepted"], true,
        "{outcome}"
    );
    assert_eq!(outcome["synthesis"]["plan"]["length"], 1, "{outcome}");
    assert_eq!(
        outcome["synthesis"]["plan"]["steps"][0]["delay"],
        json!({"type": "rational", "numerator": "8", "denominator": "1"}),
        "the selected dwell preserves exact rational wire values: {outcome}"
    );
    assert_eq!(outcome["synthesis"]["plan"]["states"][0]["mode"], "Fill");
    assert_eq!(outcome["synthesis"]["plan"]["states"][1]["mode"], "Drain");
    assert_eq!(
        outcome["synthesis"]["objective"]["value"],
        json!({"type": "rational", "numerator": "8", "denominator": "1"})
    );
    let provider_schedule = observed
        .lock()
        .expect("provider observation is readable")
        .clone()
        .expect("the provider received the checked candidate schedule");
    assert_eq!(
        provider_schedule["steps"][0]["delay"],
        json!({"numerator": "8", "denominator": "1"})
    );
    assert_eq!(
        provider_schedule["elapsed"],
        json!({"numerator": "8", "denominator": "1"})
    );
    assert!(
        provider_schedule["steps"][0]["operation"]
            .as_u64()
            .is_some(),
        "the provider operation is an index in the candidate model"
    );

    let malformed_engine = recording_hybrid_engine(
        Arc::new(Mutex::new(None)),
        true,
        Arc::new(AtomicBool::new(false)),
    );
    let error = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![malformed_engine],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&request, &mut crate::analyze_cli_support::Fr290)
    })
    .expect_err("a malformed provider trace bound is refused before certificate validation");
    assert!(matches!(
        error.cause,
        fsl_command::command::RunCause::SynthesisRequest {
            ref path,
            code: fsl_foundation::Code::InvalidRuntimeInput,
            cause: "invalid-result",
            ..
        } if path == "/trace/start/time/lower"
    ));

    let mut grid_request: Value =
        serde_json::from_slice(&std::fs::read(&request).expect("the original request is readable"))
            .expect("the original request is JSON");
    grid_request["request"]["synthesis"]["dwell_grid"] =
        json!({"type": "rational", "numerator": "3", "denominator": "1"});
    let grid_request = workspace.write("grid-request.json", grid_request.to_string().as_bytes());
    let coarse_grid_result = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![Engine::hybrid_reference().expect("the reference provider registers")],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(
            &grid_request,
            &mut crate::analyze_cli_support::Fr290,
        )
    })
    .expect("a missed exact dwell grid is an incomplete plan outcome");
    let coarse_grid_outcome: Value = serde_json::from_str(&coarse_grid_result.value.to_string())
        .expect("the coarse-grid result is JSON");
    assert_eq!(coarse_grid_result.exit_code, 0, "{coarse_grid_outcome}");
    assert_eq!(coarse_grid_outcome["synthesis"]["status"], "feasible");
    assert_eq!(
        coarse_grid_outcome["synthesis"]["plan"]["steps"][0]["delay"],
        json!({"type": "rational", "numerator": "9", "denominator": "1"}),
        "the next admissible dwell-grid point after the guard threshold is feasible"
    );
}

/// FR-1021-AC-4: a cancellation of either cause that reaches the plan after
/// input admission settles it incomplete with that same cause, exit 22, and
/// accepts no schedule or certificate.
#[test]
#[trace("FR-1021-AC-4")]
fn a_cancelled_hybrid_plan_settles_incomplete_with_its_own_cause() {
    use filament_exact::CancelCause;
    let unit = r#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
hybrid Tank using p {
  initial { mode Fill when { h = 0 }; }
  mode Fill invariant { h <= 10 } flow { h' = 1; }
    transition to Drain when { h >= 8 } reset { h = h };
  mode Drain invariant { h >= 0 } flow { h' = -2; }
}
type Lengths = Int[0, 1];
synthesis Reach using p grammar Tank domain Lengths
  satisfies { Reach.final.mode = Tank::Mode::Drain };
"#;
    for (cause, source) in [
        (CancelCause::Requested, "requested"),
        (CancelCause::Deadline, "deadline"),
    ] {
        let workspace = Workspace::new(&format!("fr-1021-ac-4-cancelled-plan-{source}"));
        workspace.write("unit.native", unit.as_bytes());
        let request = workspace.write(
            "request.json",
            json!({"format": "native-run/1", "request": {
                "models": [],
                "program": {"source": {"file": "unit.native", "authority": "test",
                    "identity": "fr-1021-ac-4-hybrid-plan", "document": "HybridPlan",
                    "formal_revision": 1}},
                "synthesis": {"declaration": "Reach", "dwell_grid": {
                    "type": "rational", "numerator": "1", "denominator": "1"}}
            }})
            .to_string()
            .as_bytes(),
        );
        let cancel_seen = Arc::new(AtomicBool::new(false));
        let engine = plan_hybrid_engine(
            Arc::new(Mutex::new(None)),
            false,
            Arc::clone(&cancel_seen),
            Some(cause),
        );
        let fixture = FixtureContext::new();
        let result = fsl_command::command::run(&mut fsl_command::command::RunRequest {
            providers: vec![engine],
            options: fsl_analyze::provider::ProviderOptions::default(),
            cancel: Some(fixture.bounds().cancel()),
            ..fsl_command::command::RunRequest::new(
                &request,
                &mut crate::analyze_cli_support::Fr290,
            )
        })
        .expect("caller cancellation becomes an incomplete plan outcome");
        let outcome: Value = serde_json::from_str(&result.value.to_string())
            .expect("the cancelled plan outcome is JSON");
        assert!(cancel_seen.load(Ordering::SeqCst));
        assert_eq!(result.exit_code, 22, "{outcome}");
        assert_eq!(outcome["synthesis"]["status"], "incomplete", "{outcome}");
        assert_eq!(
            outcome["synthesis"]["cause"],
            json!({"type": "cancelled", "source": source}),
            "{outcome}"
        );
        assert!(outcome["synthesis"]["plan"].is_null(), "{outcome}");
        assert!(outcome["synthesis"]["certificate"].is_null(), "{outcome}");
    }
}

/// FR-1021-AC-1: the plan feasibility check uses the exact guard crossing
/// for a distinct bound, rather than accepting the first dwell-grid point.
#[test]
#[trace("FR-1021-AC-1")]
fn a_hybrid_plan_uses_the_guard_crossing_for_a_distinct_bound() {
    let workspace = Workspace::new("fr-1021-ac-1-hybrid-plan-bound-five");
    let unit = r#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
hybrid Tank using p {
  initial { mode Fill when { h = 0 }; }
  mode Fill invariant { h <= 10 } flow { h' = 1; }
    transition to Drain when { h >= 5 } reset { h = h };
  mode Drain invariant { h >= 0 } flow { h' = -2; }
}
type Lengths = Int[0, 1];
synthesis Reach using p grammar Tank domain Lengths
  satisfies { Reach.final.mode = Tank::Mode::Drain };
"#;
    workspace.write("unit.native", unit.as_bytes());
    let request = workspace.write(
        "request.json",
        json!({"format": "native-run/1", "request": {
            "models": [],
            "program": {"source": {"file": "unit.native", "authority": "test",
                "identity": "fr-1021-ac-1-hybrid-plan-bound-five", "document": "HybridPlan", "formal_revision": 1}},
            "synthesis": {"declaration": "Reach", "dwell_grid": {
                "type": "rational", "numerator": "1", "denominator": "1"}}
        }})
        .to_string()
        .as_bytes(),
    );

    let observed = Arc::new(Mutex::new(None));
    let engine = recording_hybrid_engine(
        Arc::clone(&observed),
        false,
        Arc::new(AtomicBool::new(false)),
    );
    let result = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![engine],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&request, &mut crate::analyze_cli_support::Fr290)
    })
    .expect("the hybrid plan runs through its registered provider");
    let outcome: Value =
        serde_json::from_str(&result.value.to_string()).expect("the native-run result is JSON");
    assert_eq!(result.exit_code, 0, "{outcome}");
    assert_eq!(outcome["synthesis"]["status"], "feasible", "{outcome}");
    assert_eq!(
        outcome["synthesis"]["plan"]["steps"][0]["delay"],
        json!({"type": "rational", "numerator": "5", "denominator": "1"}),
        "the selected dwell reaches the authored h >= 5 guard: {outcome}"
    );
    assert_eq!(
        outcome["synthesis"]["objective"]["value"],
        json!({"type": "rational", "numerator": "5", "denominator": "1"})
    );
}

fn registered_exact_plan_answer(
    initial: &str,
    rate: &str,
    guard: &str,
    dwell: i64,
) -> fsl_replay::HybridPlanAnswer {
    use crate::shared_world::{self, ModelDocuments, OperationClauses, UnitSource};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};

    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Tank using p {{\n\
           initial {{ mode Fill when {{ {initial} and done = 0 }}; }}\n\
           mode Fill invariant {{ h <= 10 and done = 0 }} flow {{ h' = {rate}; done' = 0; }}\n\
             transition to Drain when {{ {guard} }} reset {{ h = h and done = 1 }};\n\
           mode Drain invariant {{ h >= 0 and done = 1 }} flow {{ h' = 0; done' = 0; }}\n\
         }}\n\
         temporal PlanGoal using p over (h: Tank) clock \"model-time\" on origin {{\n\
           eventually [0, {dwell}] holds(h.done = 1) }}\n\
         type Lengths = Int[1, 1];\n\
         synthesis Reach using p grammar Tank domain Lengths\n\
           satisfies {{ Reach.final.mode = Tank::Mode::Drain }};\n"
    );
    let documents = ModelDocuments::without_models();
    let graph = shared_world::declarations(
        &source,
        &UnitSource {
            authority: "test",
            identity: "registered-exact-plan",
            path: "plan.native",
        },
        "registered-exact-plan",
        &documents.packages,
        OperationClauses::Unparsed,
        Vec::new(),
    )
    .expect("the authored plan assembles")
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the authored model and synthesis check");
    let package = fsl_package::CheckedPackage::link(graph);
    let emission = fsl_package::emit(
        &package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the checked plan emits");
    let fixture = FixtureContext::new();
    let wire = fsl_package::wire_id::WireGraph::read_package_bytes_bounded(
        emission.package().bytes(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("the checked package has wire identities");
    let graph = package.checker_record();
    let synthesis = &graph.hybrid_syntheses()[0];
    let fsl_semantics::check::HybridPlanGoal::FinalMode { mode, equal: true } = synthesis.goal()
    else {
        panic!("the authored goal names its final mode");
    };
    let schedule = fsl_replay::HybridPlanSchedule {
        dwells: vec![fixture_rational(dwell, 1)],
        target_modes: vec![*mode],
    };
    let request = fsl_replay::HybridPlanSolveRequest {
        graph,
        wire: &wire,
        model: &graph.hybrid_models()[synthesis.model().get()],
        synthesis: &graph
            .hybrid_claim_sites()
            .first()
            .expect("the completion clause has a checked identity")
            .identity,
        schedule: &schedule,
        goal_mode: *mode,
        budget: fsl_replay::SolverBudget::default(),
        options: BTreeMap::new(),
        deadline_ms: None,
    };
    fsl_analyze::analyze::Engines::fsl_with_reference_hybrid()
        .expect("the real reference provider registers")
        .solve_hybrid_plan(&request, &filament_exact::Cancel::new())
        .expect("the registered provider answers the exact candidate request")
}

/// Observe the exact answer before the command's independent enclosure path.
#[test]
#[trace("FR-1021-AC-5", "FR-1021-AC-6")]
fn registered_reference_plan_answers_require_whole_dwell_and_initial_scope() {
    for (initial, rate, guard, dwell) in [
        ("h = 1", "2 - h", "h >= 2", 1),
        ("h >= 0 and h <= 1", "1", "h = 8", 8),
    ] {
        let answer = registered_exact_plan_answer(initial, rate, guard, dwell);
        assert_eq!(
            answer.verdict,
            fsl_replay::HybridPlanVerdict::Inconclusive,
            "initial {initial}, rate {rate}, guard {guard}, dwell {dwell}"
        );
        assert!(answer.exact_certificate.is_none(), "{answer:?}");
    }
    let constant = registered_exact_plan_answer("h = 0", "1", "h = 8", 8);
    assert_eq!(constant.verdict, fsl_replay::HybridPlanVerdict::Validated);
    assert_eq!(
        constant.exact_certificate,
        Some(fsl_replay::HybridPlanCertificate {
            initial_entry: 0,
            transitions: vec![0],
        })
    );
}

/// A one-step plan over `Tank`, whose dwell is bounded by the clock `t <=
/// horizon`. `h' = rate` is declared before `t' = 1`, so the dwell horizon
/// derivation meets the variable without a bound first.
fn dwell_scope_request(
    name: &str,
    initial: &str,
    rate: &str,
    guard: &str,
    horizon: u32,
) -> (Workspace, std::path::PathBuf) {
    let workspace = Workspace::new(&format!("hybrid-plan-scope-{name}"));
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Tank using p {{\n\
           initial {{ mode Fill when {{ {initial} and t = 0 }}; }}\n\
           mode Fill invariant {{ h <= 10 and t <= {horizon} }}\n\
             flow {{ h' = {rate}; t' = 1; }}\n\
             transition to Drain when {{ {guard} }} reset {{ h = h and t = t }};\n\
           mode Drain invariant {{ h >= 0 }} flow {{ h' = 0; t' = 0; }}\n\
         }}\n\
         type Lengths = Int[1, 1];\n\
         synthesis Reach using p grammar Tank domain Lengths\n\
           satisfies {{ Reach.final.mode = Tank::Mode::Drain }};\n"
    );
    workspace.write("unit.native", source.as_bytes());
    let request = workspace.write(
        "request.json",
        json!({"format": "native-run/1", "request": {
            "models": [],
            "program": {"source": {"file": "unit.native", "authority": "test",
                "identity": format!("hybrid-plan-scope-{name}"),
                "document": "HybridPlan", "formal_revision": 1}},
            "synthesis": {"declaration": "Reach", "limits": {"max_states": 16}, "dwell_grid": {
                "type": "rational", "numerator": "1", "denominator": "1"}}
        }})
        .to_string()
        .as_bytes(),
    );
    (workspace, request)
}

/// FR-1021-AC-4: the request deadline elapsing mid-search settles the plan
/// incomplete with the deadline cause, exit 22, and no schedule or
/// certificate. The interval-initial candidate takes far longer than the
/// deadline in any profile.
#[test]
#[trace("FR-1021-AC-4")]
fn a_hybrid_plan_past_its_request_deadline_settles_incomplete_with_that_cause() {
    let (_workspace, request) =
        dwell_scope_request("request-deadline", "h >= 0 and h <= 1", "1", "h = 1", 2);
    let result = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![Engine::hybrid_reference().expect("the reference provider registers")],
        cancel: Some(&filament_exact::Cancel::new()),
        limits: fsl_command::command::RunLimits {
            deadline_ms: Some(8_000),
            ..fsl_command::command::RunLimits::default()
        },
        ..fsl_command::command::RunRequest::new(&request, &mut crate::analyze_cli_support::Fr290)
    })
    .expect("an elapsed request deadline is an incomplete plan outcome");
    let outcome: Value = serde_json::from_str(&result.value.to_string()).unwrap();
    assert_eq!(result.exit_code, 22, "{outcome}");
    assert_eq!(outcome["synthesis"]["status"], "incomplete", "{outcome}");
    assert_eq!(
        outcome["synthesis"]["cause"],
        json!({"type": "cancelled", "source": "deadline"}),
        "{outcome}"
    );
    assert!(outcome["synthesis"]["plan"].is_null(), "{outcome}");
    assert!(outcome["synthesis"]["certificate"].is_null(), "{outcome}");
}

/// Far longer than the dwell-bounded cases need: a search that reaches it was
/// not bounded by its dwell horizon.
const DWELL_HORIZON_DEADLINE_MS: u64 = 120_000;

#[test]
#[trace("FR-1021-AC-5", "FR-1021-AC-6")]
fn a_hybrid_plan_requires_whole_dwell_and_initial_scope() {
    for (name, initial, rate, guard, feasible) in [
        ("state-dependent", "h = 1", "2 - h", "h >= 2", false),
        ("interval-initial", "h >= 0 and h <= 1", "1", "h = 1", false),
        (
            "interval-enclosure",
            "h >= 0 and h <= 1",
            "1",
            "h >= 1",
            true,
        ),
    ] {
        let horizon = if name == "interval-initial" { 0 } else { 1 };
        let (_workspace, request) = dwell_scope_request(name, initial, rate, guard, horizon);
        let result = fsl_command::command::run(&mut fsl_command::command::RunRequest {
            providers: vec![Engine::hybrid_reference().expect("the reference provider registers")],
            cancel: Some(&filament_exact::Cancel::new()),
            limits: fsl_command::command::RunLimits {
                deadline_ms: Some(DWELL_HORIZON_DEADLINE_MS),
                ..fsl_command::command::RunLimits::default()
            },
            ..fsl_command::command::RunRequest::new(
                &request,
                &mut crate::analyze_cli_support::Fr290,
            )
        })
        .expect("the supported request returns its plan outcome");
        let outcome: Value = serde_json::from_str(&result.value.to_string()).unwrap();
        if feasible {
            assert_eq!(result.exit_code, 0, "{name}: {outcome}");
            assert_eq!(
                outcome["synthesis"]["status"], "feasible",
                "{name}: {outcome}"
            );
            assert_eq!(
                outcome["synthesis"]["certificate"]["accepted"], true,
                "{name}: {outcome}"
            );
        } else {
            assert_eq!(result.exit_code, 22, "{name}: {outcome}");
            // The dwell horizon `t <= horizon` bounds the candidates, so the
            // search ends by exhausting them, never by the caller deadline.
            assert_ne!(
                outcome["synthesis"]["cause"],
                json!({"type": "cancelled", "source": "deadline"}),
                "{name}: {outcome}"
            );
            assert_ne!(
                outcome["synthesis"]["status"], "feasible",
                "{name}: {outcome}"
            );
            assert!(outcome["synthesis"]["plan"].is_null(), "{name}: {outcome}");
            assert!(
                outcome["synthesis"]["certificate"].is_null(),
                "{name}: {outcome}"
            );
        }
    }
}

/// FR-1021-AC-1: a scheduled dwell is accepted only when its whole nonlinear
/// flow enclosure reaches the guard; a point/Euler endpoint is insufficient.
#[test]
#[trace("FR-1021-AC-1", "FSpec-FR-819-AC-1")]
fn a_hybrid_plan_rejects_an_euler_only_nonlinear_guard_crossing() {
    let workspace = Workspace::new("fr-1021-ac-1-hybrid-plan-nonlinear-boundary");
    let unit = r#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.timed/v1";
dimension Time;
unit s : Time = rational(1, 1);
hybrid Decay using p {
  initial { mode Fill when { x = 10 and t = 0 }; }
  mode Fill invariant { x >= 0 and t <= 1 } flow { x' = -x; t' = 1; }
    transition to Drain when { x <= 5 } reset { x = x and t = t };
  mode Drain invariant { x >= 0 } flow { x' = 0; t' = 0; }
}
type Lengths = Int[1, 1];
synthesis Reach using p grammar Decay domain Lengths
  satisfies { Reach.final.mode = Decay::Mode::Drain };
"#;
    workspace.write("unit.native", unit.as_bytes());
    let request = workspace.write(
        "request.json",
        json!({"format": "native-run/1", "request": {
            "models": [],
            "program": {"source": {"file": "unit.native", "authority": "test",
                "identity": "fr-1021-ac-1-hybrid-plan-nonlinear-boundary", "document": "HybridPlan", "formal_revision": 1}},
            "synthesis": {"declaration": "Reach", "dwell_grid": {
                "type": "rational", "numerator": "1", "denominator": "2"}}
        }})
        .to_string()
        .as_bytes(),
    );

    let result = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![Engine::hybrid_reference().expect("the reference provider registers")],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&request, &mut crate::analyze_cli_support::Fr290)
    })
    .expect("the nonlinear hybrid plan is evaluated by the reference provider");
    let outcome: Value =
        serde_json::from_str(&result.value.to_string()).expect("the result is JSON");
    assert_eq!(result.exit_code, 0, "{outcome}");
    assert_eq!(outcome["synthesis"]["status"], "feasible", "{outcome}");
    assert_eq!(
        outcome["synthesis"]["plan"]["steps"][0]["delay"],
        json!({"type": "rational", "numerator": "1", "denominator": "1"}),
        "the 1/2 Euler estimate is not a guard proof; the sound enclosure reaches x <= 5 only at dwell 1: {outcome}"
    );
}

/// FR-1021-AC-1: an already-satisfied final-mode goal remains feasible for
/// the empty schedule after adding the terminal-layer witness interval.
#[test]
#[trace("FR-1021-AC-1")]
fn a_hybrid_plan_keeps_an_empty_final_mode_schedule_feasible() {
    let workspace = Workspace::new("fr-1021-ac-1-hybrid-plan-empty");
    let unit = r#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
hybrid Tank using p {
  initial { mode Fill when { h = 0 }; }
  mode Fill invariant { h <= 10 } flow { h' = 1; }
    transition to Drain when { h >= 5 } reset { h = h };
  mode Drain invariant { h >= 0 } flow { h' = -2; }
}
type Lengths = Int[0, 0];
synthesis Reach using p grammar Tank domain Lengths
  satisfies { Reach.final.mode = Tank::Mode::Fill };
"#;
    workspace.write("unit.native", unit.as_bytes());
    let request = workspace.write(
        "request.json",
        json!({"format": "native-run/1", "request": {
            "models": [],
            "program": {"source": {"file": "unit.native", "authority": "test",
                "identity": "fr-1021-ac-1-hybrid-plan-empty", "document": "HybridPlan", "formal_revision": 1}},
            "synthesis": {"declaration": "Reach", "dwell_grid": {
                "type": "rational", "numerator": "1", "denominator": "1"}}
        }})
        .to_string()
        .as_bytes(),
    );

    let observed = Arc::new(Mutex::new(None));
    let engine = recording_hybrid_engine(
        Arc::clone(&observed),
        false,
        Arc::new(AtomicBool::new(false)),
    );
    let result = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![engine],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&request, &mut crate::analyze_cli_support::Fr290)
    })
    .expect("the empty hybrid plan runs through its registered provider");
    let outcome: Value =
        serde_json::from_str(&result.value.to_string()).expect("the native-run result is JSON");
    assert_eq!(result.exit_code, 0, "{outcome}");
    assert_eq!(outcome["synthesis"]["status"], "feasible", "{outcome}");
    assert_eq!(outcome["synthesis"]["plan"]["length"], 0, "{outcome}");
    assert_eq!(
        outcome["synthesis"]["plan"]["steps"],
        json!([]),
        "{outcome}"
    );
    assert_eq!(
        outcome["synthesis"]["objective"]["value"],
        json!({"type": "rational", "numerator": "0", "denominator": "1"})
    );
}

/// FR-1021-AC-1: the h >= 12 goal is certified infeasible, a run without a
/// hybrid provider is unsupported, and a request without dwell_grid is refused.
#[test]
#[trace("FR-1021-AC-1")]
fn a_hybrid_plan_preserves_infeasible_unsupported_and_missing_grid_outcomes() {
    let workspace = Workspace::new("fr-1021-ac-1-hybrid-plan-controls");
    let write_request = |identity: &str, goal: &str, grid: bool| {
        let unit = format!(
            r#"language "ix:native" edition "1-draft";
profile p = "filament.temporal.infinite-trace/v1";
hybrid Tank using p {{
  initial {{ mode Fill when {{ h = 0 }}; }}
  mode Fill invariant {{ h <= 10 }} flow {{ h' = 1; }}
    transition to Drain when {{ h >= 8 }} reset {{ h = h }};
  mode Drain invariant {{ h >= 0 }} flow {{ h' = -2; }}
}}
type Lengths = Int[0, 1];
synthesis Reach using p grammar Tank domain Lengths
  satisfies {{ {goal} }};
"#
        );
        workspace.write(&format!("{identity}.native"), unit.as_bytes());
        let mut synthesis = json!({"declaration": "Reach"});
        if grid {
            synthesis["dwell_grid"] = json!({
                "type": "rational", "numerator": "1", "denominator": "1"
            });
        }
        workspace.write(
            &format!("{identity}.json"),
            json!({"format": "native-run/1", "request": {
                "models": [],
                "program": {"source": {"file": format!("{identity}.native"),
                    "authority": "test", "identity": identity,
                    "document": "HybridPlan", "formal_revision": 1}},
                "synthesis": synthesis
            }})
            .to_string()
            .as_bytes(),
        )
    };

    let infeasible_request = write_request("h12-infeasible", "Reach.final.h >= 12", true);
    let infeasible = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![Engine::hybrid_reference().expect("the reference provider registers")],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(
            &infeasible_request,
            &mut crate::analyze_cli_support::Fr290,
        )
    })
    .expect("the h >= 12 plan is evaluated");
    let infeasible_outcome: Value =
        serde_json::from_str(&infeasible.value.to_string()).expect("the result is JSON");
    assert_eq!(infeasible.exit_code, 10, "{infeasible_outcome}");
    assert_eq!(infeasible_outcome["synthesis"]["status"], "infeasible");
    assert_eq!(
        infeasible_outcome["synthesis"]["certification"],
        "certified"
    );
    assert_eq!(
        infeasible_outcome["synthesis"]["certificate"]["accepted"], true,
        "the infeasibility is backed by the ordinary FR-193 enclosure: {infeasible_outcome}"
    );

    let unsupported_request =
        write_request("no-provider", "Reach.final.mode = Tank::Mode::Drain", true);
    let unsupported = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &unsupported_request,
        &mut crate::analyze_cli_support::Fr290,
    ))
    .expect("missing hybrid provider produces the specified unsupported result");
    let unsupported_outcome: Value =
        serde_json::from_str(&unsupported.value.to_string()).expect("the result is JSON");
    assert_eq!(unsupported.exit_code, 21, "{unsupported_outcome}");
    assert_eq!(unsupported_outcome["synthesis"]["status"], "unsupported");
    assert_eq!(
        unsupported_outcome["synthesis"]["cause"]["dynamics"],
        "hybrid-dynamics"
    );

    let missing_grid_request = write_request(
        "missing-grid",
        "Reach.final.mode = Tank::Mode::Drain",
        false,
    );
    let refusal = fsl_command::command::run(&mut fsl_command::command::RunRequest {
        providers: vec![Engine::hybrid_reference().expect("the reference provider registers")],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(
            &missing_grid_request,
            &mut crate::analyze_cli_support::Fr290,
        )
    })
    .expect_err("missing dwell_grid is refused before provider execution");
    assert!(matches!(
        refusal.cause,
        fsl_command::command::RunCause::SynthesisRequest {
            ref path,
            code: fsl_foundation::Code::InvalidRuntimeInput,
            cause: "missing-member",
            ..
        } if path == "/request/synthesis/dwell_grid"
    ));
}

#[derive(Debug)]
struct RecordingHybridPlanProvider {
    observed: Arc<Mutex<Option<Value>>>,
    malformed_trace: bool,
    cancel_seen: Arc<AtomicBool>,
    /// Request cancellation as the provider is first called, the way a caller
    /// cancels a run already past input admission.
    cancel_on_solve: Option<filament_exact::CancelCause>,
}

impl fsl_replay::HybridProvider for RecordingHybridPlanProvider {
    fn solve(
        &self,
        request: &fsl_replay::HybridSolveRequest<'_>,
        cancel: &filament_exact::Cancel,
    ) -> fsl_replay::HybridAnswer {
        fsl_hybrid_reference::ReferenceProvider.solve(request, cancel)
    }

    fn solve_plan(
        &self,
        request: &fsl_replay::HybridPlanSolveRequest<'_>,
        cancel: &filament_exact::Cancel,
    ) -> fsl_replay::HybridPlanAnswer {
        if let Some(cause) = self.cancel_on_solve {
            cancel.cancel(cause);
        }
        self.cancel_seen
            .store(cancel.cause().is_some(), Ordering::SeqCst);
        *self
            .observed
            .lock()
            .expect("provider observation lock is available") = request
            .schedule
            .to_wire()
            .expect("the fixture schedule spells within the wire bounds");
        if self.malformed_trace {
            return fsl_replay::HybridPlanAnswer {
                verdict: fsl_replay::HybridPlanVerdict::Validated,
                trace: Some(json!({
                    "start": {"time": {
                        "lower": "8",
                        "upper": {"numerator": "8", "denominator": "1"}
                    }},
                    "jumps": []
                })),
                exact_certificate: None,
            };
        }
        fsl_hybrid_reference::ReferenceProvider.solve_plan(request, cancel)
    }

    fn check_options(
        &self,
        options: &BTreeMap<String, String>,
    ) -> Result<(), fsl_replay::OptionRefusal> {
        fsl_hybrid_reference::ReferenceProvider.check_options(options)
    }
}

fn recording_hybrid_engine(
    observed: Arc<Mutex<Option<Value>>>,
    malformed_trace: bool,
    cancel_seen: Arc<AtomicBool>,
) -> Engine {
    plan_hybrid_engine(observed, malformed_trace, cancel_seen, None)
}

fn plan_hybrid_engine(
    observed: Arc<Mutex<Option<Value>>>,
    malformed_trace: bool,
    cancel_seen: Arc<AtomicBool>,
    cancel_on_solve: Option<filament_exact::CancelCause>,
) -> Engine {
    let descriptor = fsl_route::descriptor_from_manifest_with_dynamics(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new("tc-3035-provider")),
        fsl_route::ProviderOrigin::Linked,
        fsl_route::ProviderParty::FirstParty,
        [(Some("temporal-satisfaction"), Some("bounded"))],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: Some(fsl_route::FairnessKindsMember::List(&[])),
            ..fsl_route::ManifestMembers::default()
        },
        Some(fsl_route::DynamicsMember::List(&["hybrid"])),
        Some(fsl_route::SolverBounds {
            max_solver_steps: Some(1_000_000),
            max_solver_time: Some(60),
        }),
    )
    .expect("the fixture provider descriptor is valid");
    Engine::hybrid(
        descriptor,
        Box::new(RecordingHybridPlanProvider {
            observed,
            malformed_trace,
            cancel_seen,
            cancel_on_solve,
        }),
    )
    .expect("the fixture descriptor advertises the hybrid capability")
}

/// `Shuttle` of FR-750-AC-12, its `Moving -> Stopped` reset `reset`, with
/// the claims `Whole` (`fair Moving;`) and `Named` (`fair Moving::Stopped;`),
/// each over `eventually [0, *] holds(h.v > 1)`.
fn shuttle(reset: &str) -> String {
    shuttle_with(reset, true)
}

/// `Shuttle` with the claims of [`shuttle`] (`standard`), or with the one
/// claim `Zrange` alone: capture `tau + 3/2` of type `[0, 2]` is out of range
/// for `tau` in `(1/2, 1)`.
fn shuttle_with(reset: &str, standard: bool) -> String {
    let claim = |name: &str, fairness: &str| {
        format!(
            "temporal {name} using p over (h: Shuttle) clock \"model-time\" \
             on origin {{ fair {fairness}; eventually [0, *] holds(h.v > 1) }}\n"
        )
    };
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Shuttle using p {{\n\
           initial {{ mode Moving when {{ v = 0 }}; }}\n\
           mode Moving invariant {{ v >= 0 and v <= 1 }} flow {{ v' = 1; }}\n\
             transition to Moving when {{ v = 1 }} reset {{ v = 0 }};\n\
             transition to Stopped when {{ v >= 0 }} reset {{ {reset} }};\n\
           mode Stopped invariant {{ v >= 1 and v <= 2 }} flow {{ v' = 0; }}\n\
         }}\n{}{}",
        if standard {
            claim("Whole", "Moving")
        } else {
            String::new()
        },
        if standard {
            claim("Named", "Moving::Stopped")
        } else {
            String::new()
        },
    ) + if standard {
        SHUTTLE_CAPTURES
    } else {
        SHUTTLE_RANGE
    }
}

const SHUTTLE_RANGE: &str = "temporal Zrange using p over (h: Shuttle) clock \"model-time\" \
         on each (q: Shuttle) when (q.v > 0) { capture v0: Rational[0, 2; 1, 2] = q.v + 3 / 2; \
         eventually [0, 1] holds(h.v + 3 / 2 >= v0) }\n";

const SHUTTLE_CAPTURES: &str = "temporal Capture using p over (h: Shuttle) clock \"model-time\" \
         on each (q: Shuttle) when (q.v > 0) { capture v0: Rational[0, 2; 1, 2] = q.v; \
         eventually [0, 1] holds(h.v >= v0 + 1 / 2) }\n\
         temporal CaptureHeld using p over (h: Shuttle) clock \"model-time\" \
         on each (q: Shuttle) when (q.v > 0) { capture v0: Rational[0, 2; 1, 2] = q.v; \
         eventually [0, 1] holds(h.v >= v0) }\n";

/// The point lasso `L` of `Shuttle` as a provider's `refuted` entry: from
/// `(Moving, v = 0)` at time 0 by transition 0 (`before` `(time 1, v = 1)`)
/// to `(Moving, v = 0)` at time 1, `loop_to` 0.
fn shuttle_lasso_entry() -> Value {
    let state = |time: &str, v: &str| {
        json!({"mode": "Moving", "time": interval(time, time),
            "enclosure": {"v": interval(v, v)}})
    };
    let mut entry = refuted_entry(json!({"start": state("0", "0"),
        "jumps": [{"transition": 0,
            "before": {"time": interval("1", "1"), "enclosure": {"v": interval("1", "1")}},
            "state": state("1", "0")}],
        "loop": 0}));
    entry["counterexamples"][0]["trace"]["loop"] = json!(0);
    entry
}

/// FR-750-AC-12 (exact-replay half, fairness): over `Shuttle` and its point
/// lasso `L`, `fair Moving;` over `eventually [0, *] holds(h.v > 1)` reproduces
/// by exact replay with kind `formula` and the item settles `refuted`:
/// `Moving -> Stopped` is enabled at every instant, its reset `v >= 0`
/// admitting a post-jump `v` in `[1, 2]`, and the whole constraint is taken
/// every period by the self-loop. `fair Moving::Stopped;` is enabled at every
/// instant and never taken, so `L` is unfair, the replay is `NotReproduced`
/// at check 5 and the item settles `inconclusive`, `replay-parity` with the `hybrid-trace` reason; with the
/// reset `v <= 1/2`, which no state under `Stopped`'s invariant meets, the
/// enabled set is empty and the item settles `refuted`.
#[test]
#[trace("TC-3037", "FR-750-AC-12")]
fn exact_replay_decides_nondeterministic_reset_fairness_claims() {
    let run = |name: &str, reset: &str, claim: &str| {
        let entry = shuttle_lasso_entry();
        let (fixture, _) = answering("hybrid-fixture", entry_answer(entry));
        first_item(
            name,
            &shuttle(reset),
            named(claim, "hybrid-fixture"),
            json!({}),
            vec![fixture],
        )
        .1
    };
    let fair = run("hybrid-750-12-fair", "v >= 0", "Whole");
    assert_eq!(fair["record"]["result"], "refuted", "{fair}");
    assert_eq!(fair["replay"]["reproduced"], true, "{fair}");
    let unfair = run("hybrid-750-12-unfair", "v >= 0", "Named");
    assert_eq!(unfair["record"]["result"], "inconclusive", "{unfair}");
    assert_eq!(
        unfair["record"]["cause"]["kind"], "replay-parity",
        "{unfair}"
    );
    assert_eq!(
        unfair["record"]["cause"]["parity"]["reason"], "hybrid-trace",
        "{unfair}"
    );
    assert_eq!(
        unfair["record"]["cause"]["parity"]["disagreement"]["type"], "not-reproduced",
        "{unfair}"
    );
    let never_enabled = run("hybrid-750-12-never", "v <= 1/2", "Named");
    assert_eq!(
        never_enabled["record"]["result"], "refuted",
        "{never_enabled}"
    );
}

/// FR-750-AC-12 (exact-replay half, activation state): over `Shuttle` and
/// its point lasso `L`, the capture claim whose obligation at `tau` needs
/// `h.v >= tau + 1/2` within `[tau, tau + 1]` is false for `tau` in
/// `(1/2, 1)`: it reproduces with kind `formula`, the item settles
/// `refuted` with one counterexample and the replay row is
/// `reproduced-with-evaluated-witness`; with body `h.v >= v0`, true for
/// every `tau`, the replay is `NotReproduced` at check 5 and the item
/// settles `inconclusive`. (The checker requires a range on a capture's
/// `Rational` type, so the fixture writes `Rational[0, 2; 1, 2]`.)
#[test]
#[trace("TC-3037", "FR-750-AC-12")]
fn exact_replay_decides_activation_state_claims() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let run = |name: &str, claim: &str| {
        let (fixture, _) = answering("hybrid-fixture", entry_answer(shuttle_lasso_entry()));
        first_item(
            name,
            &shuttle("v >= 0"),
            named(claim, "hybrid-fixture"),
            json!({}),
            vec![fixture],
        )
        .1
    };
    let refuted = run("hybrid-750-12-capture", "Capture");
    assert_eq!(refuted["record"]["result"], "refuted", "{refuted}");
    assert_eq!(refuted["replay"]["reproduced"], true, "{refuted}");
    assert_eq!(refuted["counterexample"]["kind"], "formula", "{refuted}");
    assert!(refuted["counterexample"].is_object(), "{refuted}");
    let held = run("hybrid-750-12-capture-held", "CaptureHeld");
    assert_eq!(held["record"]["result"], "inconclusive", "{held}");
    assert_eq!(held["record"]["cause"]["kind"], "replay-parity", "{held}");
    assert_eq!(
        held["record"]["cause"]["parity"]["reason"], "hybrid-trace",
        "{held}"
    );
    // The replay request path writes `reproduced-with-evaluated-witness`.
    let counterexample = fsl_replay::HybridCounterexample {
        kind: fsl_replay::HybridCounterexampleKind::Formula,
        trace: shuttle_lasso_trace(),
    };
    let result = replay(
        hybrid_replay_request_for(&shuttle("v >= 0"), "Capture", counterexample),
        fsl_replay::ReplayLimits::default(),
    )
    .expect("the hybrid counterexample replays");
    let wire: Value = serde_json::from_str(
        &replay_result_function_json(
            &result,
            Some(&mut output_owner),
            &WireLimits::new(fixture_bounds(), fixture_storage()),
        )
        .expect("the hybrid result serializes"),
    )
    .expect("the result row is JSON");
    assert_eq!(wire["settlement"], "reproduced-with-evaluated-witness");
}

/// `Shuttle`'s point lasso `L` as a trace.
fn shuttle_lasso_trace() -> fsl_replay::HybridTrace {
    use fsl_replay::{ExactInterval, HybridTrace, TraceBefore, TraceJump, TraceState};
    let point = |value| {
        ExactInterval::point(exact(value), fixture_bounds(), fixture_storage())
            .expect("the fixture point fits")
    };
    let state = |time, v| TraceState {
        mode: ModeIndex::new(0),
        time: point(time),
        enclosure: vec![point(v)],
    };
    HybridTrace {
        start: state(0, 0),
        jumps: vec![TraceJump {
            transition: 0,
            before: Some(TraceBefore {
                time: point(1),
                enclosure: vec![point(1)],
            }),
            state: state(1, 0),
        }],
        delta: None,
        loop_to: Some(0),
        end: None,
    }
}

/// FR-450-AC-12 (a), provider half: over `Shuttle` and `L`, a provider's
/// `refuted` entry of kind `undefined-evaluation` for the capture
/// `tau + 1/2` of type `[0, 1]` (out of range on `(1/2, 1)`) with
/// `where.time` `[1/2, 1/2]`, the reproduced infimum, settles `refuted`;
/// with `where.time` `[3/4, 3/4]`, which does not hold the instant, the
/// replay is `NotReproduced` at check 5 and the item settles `inconclusive`.
#[test]
#[trace("TC-1221", "FR-450-AC-12")]
fn a_provider_entry_is_settled_by_the_reproduced_infimum() {
    let run = |name: &str, time: &'static str| {
        let (fixture, _) = answering("hybrid-fixture", move |request| {
            let claim_index = request
                .input
                .source_graph()
                .unwrap()
                .hybrid_claims()
                .iter()
                .position(|candidate| std::ptr::eq(candidate, request.input.claim()))
                .expect("the request claim belongs to its graph");
            let ExactReplay::Reproduced(found) = fsl_replay::exact_replay(
                request.input.source_graph().unwrap(),
                request.input.claim(),
                &shuttle_lasso_trace(),
                &HybridReplayBounds::new(
                    1_000_000,
                    FixtureContext::new().bounds().cancel().clone(),
                ),
            )
            .expect("the point lasso replays exactly") else {
                panic!("the capture is out of range for some activation instant");
            };
            let fsl_replay::HybridCounterexampleKind::UndefinedEvaluation { at, .. } = &found.kind
            else {
                panic!("the exact replay finds an undefined evaluation");
            };
            let locus = fsl_replay::hybrid_locus_wire(
                request.input.source_graph().unwrap(),
                request.wire,
                claim_index,
                &at.locus,
            )
            .expect("the capture has an emitted locus");
            let mut wire = found
                .to_wire(
                    request.input.model(),
                    &|_| locus.clone(),
                    &WireLimits::new(fixture_bounds(), fixture_storage()),
                )
                .expect("the counterexample spells");
            wire["kind"]["where"]["time"] = interval(time, time);
            let entry = json!({"request_index": 0, "result": "refuted", "counterexample": 0,
                "counterexamples": [wire]});
            let counterexamples = entry["counterexamples"]
                .as_array()
                .expect("the entry has a counterexample array");
            HybridAnswer::read_entry(
                &entry,
                counterexamples,
                request.input.source_graph().unwrap(),
                request.input.claim(),
                request.wire,
            )
            .unwrap_or_else(|refusal| panic!("the counterexample reads back: {refusal}"))
        });
        first_item(
            name,
            &shuttle_with("v >= 0", false),
            named("Zrange", "hybrid-fixture"),
            json!({}),
            vec![fixture],
        )
        .1
    };
    let at_infimum = run("hybrid-450-12-infimum", "1/2");
    assert_eq!(at_infimum["record"]["result"], "refuted", "{at_infimum}");
    let elsewhere = run("hybrid-450-12-elsewhere", "3/4");
    assert_eq!(elsewhere["record"]["result"], "inconclusive", "{elsewhere}");
    assert_eq!(
        elsewhere["record"]["cause"]["kind"], "replay-parity",
        "{elsewhere}"
    );
}

/// FR-450-AC-12 (d), provider half: over `Phase` and its point lasso
/// (`loop_to` 1), a provider's `refuted` trace for `on each (q: Phase)
/// { once [0, 1] once [0, 1] holds(h.w = 1) }` reproduces with kind
/// `formula` (past reach 2, three periods decided) and settles `refuted`.
#[test]
#[trace("TC-1221", "FR-450-AC-12")]
fn a_past_reach_of_two_periods_settles_refuted() {
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
         profile p = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Phase using p {\n\
           initial { mode Warm when { x = 0 and w = 1 }; }\n\
           mode Warm invariant { x >= 0 and x <= 1 } flow { x' = 1; w' = 0; }\n\
             transition to Cold when { x = 1 } reset { x = 0 and w = 0 };\n\
           mode Cold invariant { x >= 0 and x <= 1 } flow { x' = 1; w' = 0; }\n\
             transition to Cold when { x = 1 } reset { x = 0 and w = 0 };\n\
         }\n\
         temporal Twice using p over (h: Phase) clock \"model-time\" \
           on each (q: Phase) { once [0, 1] once [0, 1] holds(h.w = 1) }\n";
    let state = |mode: &str, time: &str, w: &str| {
        json!({"mode": mode, "time": interval(time, time),
            "enclosure": {"x": interval("0", "0"), "w": interval(w, w)}})
    };
    let before = |time: &str, w: &str| {
        json!({"time": interval(time, time),
            "enclosure": {"x": interval("1", "1"), "w": interval(w, w)}})
    };
    let entry = refuted_entry(json!({"start": state("Warm", "0", "1"),
        "jumps": [
            {"transition": 0, "before": before("1", "1"), "state": state("Cold", "1", "0")},
            {"transition": 0, "before": before("2", "0"), "state": state("Cold", "2", "0")}],
        "loop": 1}));
    let (fixture, _) = answering("hybrid-fixture", entry_answer(entry));
    let item = first_item(
        "hybrid-450-12-phase",
        unit,
        named("Twice", "hybrid-fixture"),
        json!({}),
        vec![fixture],
    )
    .1;
    assert_eq!(item["record"]["result"], "refuted", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

/// FR-750-AC-12 (replay-request half): the same refusals on FR-098's replay
/// path: `ReplayRefusal::HybridTrace` at `/loop` and exit 30 with no row for
/// the three package faults.
#[test]
#[trace("TC-3037", "FR-750-AC-12")]
fn a_replay_request_settles_each_hybrid_refusal_by_its_row() {
    let unit = braking_pair();
    let mut invalid = point_counterexample();
    invalid.trace.loop_to = Some(1);
    let error = replay(
        hybrid_replay_request(&unit, invalid),
        fsl_replay::ReplayLimits::default(),
    )
    .expect_err("a malformed caller trace refuses before a result row");
    assert_eq!(error.code(), fsl_foundation::Code::InvalidRuntimeInput);
    assert_eq!(error.cause(), Some("invalid-value"));
    assert_eq!(error.pointer().as_deref(), Some("/loop"));
    let fsl_replay::ReplayRefusal::HybridTrace(trace) = error else {
        panic!("the FR-193 trace refusal has its typed FR-098 mapping: {error}");
    };
    assert_eq!(trace.pointer.to_string(), "/loop");
    assert_eq!(trace.code(), "invalid_result");
    assert_eq!(trace.cause(), "invalid-value");
}

/// A structurally valid `Braking` `validated-witness` for [`point_counterexample`]
/// whose first `box` misses the trace's start `v = 20`.
fn braking_witness_missing_start() -> Value {
    let moving = json!({"v": interval("0", "1"), "a": interval("1", "2")});
    let stopped = json!({"v": interval("0", "0"), "a": interval("1", "2")});
    json!({"type": "validated-witness", "dwells": [
        [{"mode": "Moving", "time": interval("0", "1"), "step": rational("1"),
            "box": moving.clone(), "apriori": moving}],
        [{"mode": "Stopped", "time": interval("10", "11"), "step": rational("1"),
            "box": stopped.clone(), "apriori": stopped}]]})
}

/// FR-750-AC-16: exact replay settles before any witness; a malformed
/// witness refuses at its `/replay/certificate/...` pointer; and the analyze
/// path records a certificate it does not rest on unchecked.
#[test]
#[trace("TC-3035", "FR-750-AC-16")]
fn exact_replay_settles_before_any_witness_and_a_bad_witness_refuses() {
    let parent_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_owner = crate::analyze_cli_support::output_admission_for_limits(&parent_limits);

    let mut row = |wire: fsl_replay::ReplayRequestWire| -> Value {
        let result = replay(wire, fsl_replay::ReplayLimits::default())
            .expect("the request settles as a row");
        serde_json::from_str(
            &replay_result_function_json(
                &result,
                Some(&mut output_owner),
                &WireLimits::new(fixture_bounds(), fixture_storage()),
            )
            .expect("the row serializes"),
        )
        .expect("the row is JSON")
    };
    let mut reproduced = hybrid_replay_request(&braking_pair(), point_counterexample());
    reproduced.certificate = Some(braking_witness_missing_start());
    let wire = row(reproduced);
    assert_eq!(
        wire["settlement"], "reproduced-with-evaluated-witness",
        "{wire}"
    );
    let mut off = hybrid_replay_request(
        &braking_pair(),
        point_counterexample_with_acceleration(1, 20),
    );
    off.certificate = Some(braking_witness_missing_start());
    let wire = row(off);
    assert_eq!(wire["settlement"], "inconclusive", "{wire}");
    assert_eq!(
        wire["replay"]["exact"]["outcome"], "not-reproduced",
        "{wire}"
    );

    let refuse = |certificate: Value| {
        replay(
            grow_replay(Some(certificate)),
            fsl_replay::ReplayLimits::default(),
        )
        .expect_err("the witness is refused before any row")
    };
    let mut step = grow_witness(9);
    step["dwells"][0][0]["step"] = json!("4");
    let error = refuse(step);
    assert_eq!(error.code(), fsl_foundation::Code::InvalidRuntimeInput);
    assert_eq!(error.cause(), Some("wrong-value-kind"));
    assert_eq!(
        error.pointer().as_deref(),
        Some("/replay/certificate/dwells/0/0/step")
    );
    let mut second = grow_witness(9);
    second["dwells"] = json!([second["dwells"][0].clone(), second["dwells"][0].clone()]);
    let error = refuse(second);
    assert_eq!(error.cause(), Some("invalid-value"));
    assert_eq!(
        error.pointer().as_deref(),
        Some("/replay/certificate/dwells")
    );

    // A `bounded-solver` proof FR-193 settles `insufficient-horizon` records
    // its flowpipe unchecked: `form` and `identity`, no `accepted`.
    let mut entry = braking_flowpipe(("0", "10"));
    entry["basis"]["horizon"] = rational("1");
    let (_, item) = first_checked_item(
        "hybrid-750-16",
        &braking_pair(),
        named("SlowEnough", "hybrid-fixture"),
        json!({}),
        vec![hybrid_fixture("hybrid-fixture", &entry)],
    );
    assert_ne!(item["record"]["certification"], "certified", "{item}");
    let certificate = item["certificate"]
        .as_object()
        .unwrap_or_else(|| panic!("the certificate is carried: {item}"));
    assert!(certificate.contains_key("form"), "{item}");
    assert!(certificate.contains_key("identity"), "{item}");
    assert!(!certificate.contains_key("accepted"), "{item}");
}

/// The run and first item of FR-751-AC-1's `Braking` claim proved by `entry`,
/// under the extra request members `extra`.
fn braking_run(name: &str, entry: &Value, extra: Value) -> (Run, Value) {
    let unit = braking(&claim("Bounded", "always holds(h.v < 30)"));
    first_item(
        name,
        &unit,
        named("Bounded", "hybrid-fixture"),
        extra,
        vec![hybrid_fixture("hybrid-fixture", entry)],
    )
}

fn bare_inductive_entry() -> Value {
    let mut entry = inductive_entry("20");
    entry.as_object_mut().expect("object").remove("certificate");
    entry
}

#[test]
#[trace("TC-3240", "FR-1052-AC-1")]
fn an_uncertified_hybrid_proof_is_inconclusive_only_when_certification_is_required() {
    for (name, extra) in [
        ("require-1052-1-absent", json!({})),
        ("require-1052-1-false", json!({"require_certified": false})),
    ] {
        let (_, item) = braking_run(name, &bare_inductive_entry(), extra);
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["certification"], "uncertified", "{item}");
    }
    let required = json!({"require_certified": true});
    let (_, item) = braking_run(
        "require-1052-1-true",
        &bare_inductive_entry(),
        required.clone(),
    );
    assert_eq!(item["record"]["result"], "inconclusive", "{item}");
    assert_eq!(item["category"], "inconclusive", "{item}");
    assert!(item["record"].get("certification").is_none(), "{item}");
    assert_eq!(
        item["record"]["cause"],
        json!({"kind": "proof-not-certified",
            "basis": {"type": "inductive-solver", "method": "inductive-enclosure"},
            "certification": "uncertified"}),
        "{item}"
    );
    for (name, extra) in [
        (
            "require-1052-1-certified-default",
            json!({"evidence": "checked"}),
        ),
        (
            "require-1052-1-certified-required",
            json!({"evidence": "checked", "require_certified": true}),
        ),
    ] {
        let (_, item) = braking_run(name, &inductive_entry("20"), extra);
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["certification"], "certified", "{item}");
    }
    let (_, not_opted_in) = braking_run(
        "require-1052-1-certified-but-off",
        &inductive_entry("20"),
        required,
    );
    assert_eq!(
        not_opted_in["record"]["result"], "inconclusive",
        "{not_opted_in}"
    );
    assert_eq!(
        not_opted_in["record"]["cause"]["kind"], "proof-not-certified",
        "{not_opted_in}"
    );
}

#[test]
#[trace("TC-3240", "FR-1052-AC-6")]
fn a_required_item_without_a_certified_proof_is_a_not_proved_gap() {
    let entry = bare_inductive_entry();
    let (default, _) = braking_run("require-1052-6-default", &entry, json!({}));
    assert_eq!(
        default.document()["aggregate"],
        json!({"status": "complete", "gaps": []})
    );
    let (required, _) = braking_run(
        "require-1052-6-required",
        &entry,
        json!({"require_certified": true}),
    );
    assert_eq!(
        required.document()["aggregate"],
        json!({"status": "incomplete",
            "gaps": [{"request_index": 0, "reason": "not-proved", "result": "inconclusive"}]})
    );
}
