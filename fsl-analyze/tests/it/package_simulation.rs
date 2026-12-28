// SPDX-License-Identifier: AGPL-3.0-or-later
//! Simulation uses the same engine, results and accounting from package bytes.

use fsl_foundation::source::SourceLabel;
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, bounded, counter_request_with, label, package_selection_named, request_members,
    Workspace, HANDOFF,
};

fn assert_traces_equal_with_owner(
    actual: &[fsl_eval::simulation::Trace<
        filament_semantic_value::model_transition::ModelTransition,
        fsl_eval::simulation::model::ModelFinding,
    >],
    expected: &[fsl_eval::simulation::Trace<
        filament_semantic_value::model_transition::ModelTransition,
        fsl_eval::simulation::model::ModelFinding,
    >],
    owner: &fsl_eval::simulation::model::ModelSystem<'_>,
) {
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(expected) {
        assert_eq!(actual.initial, expected.initial);
        assert_eq!(actual.steps, expected.steps);
        assert_eq!(actual.provenance, expected.provenance);
        assert_eq!(actual.findings.len(), expected.findings.len());
        for (actual, expected) in actual.findings.iter().zip(&expected.findings) {
            assert_eq!(actual.state, expected.state);
            assert_eq!(actual.depth, expected.depth);
            assert!(owner
                .findings_equal(
                    &actual.findings,
                    &expected.findings,
                    root.bounds(),
                    exec.builder()
                )
                .expect("the request-owned output allowance admits full finding comparison"));
        }
    }
}

fn assert_enumerations_equal_with_owner(
    actual: &fsl_eval::simulation::Enumeration<
        filament_semantic_value::model_transition::ModelTransition,
        fsl_eval::simulation::model::ModelFinding,
    >,
    expected: &fsl_eval::simulation::Enumeration<
        filament_semantic_value::model_transition::ModelTransition,
        fsl_eval::simulation::model::ModelFinding,
    >,
    owner: &fsl_eval::simulation::model::ModelSystem<'_>,
) {
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    assert_eq!(actual.end, expected.end);
    assert_eq!(actual.frontier, expected.frontier);
    assert_eq!(actual.coverage, expected.coverage);
    assert_eq!(actual.states.len(), expected.states.len());
    for (actual, expected) in actual.states.iter().zip(&expected.states) {
        assert_eq!(actual.key, expected.key);
        assert_eq!(actual.oversized, expected.oversized);
        assert_eq!(actual.parent, expected.parent);
        assert_eq!(actual.depth, expected.depth);
        assert_eq!(actual.has_child, expected.has_child);
        assert!(owner
            .findings_equal(
                &actual.findings,
                &expected.findings,
                root.bounds(),
                exec.builder()
            )
            .expect("the request-owned output allowance admits full finding comparison"));
    }
}

#[trace("TC-1594", "FR-634-AC-1", "FR-850-AC-2", "FR-940-AC-6", "FR-940-AC-61")]
#[trace("FSpec-FR-181-AC-21")]
#[test]
fn simulation_package_preserves_whole_source_result_and_exit() {
    for (case, settings, limits, expected) in [
        (
            "enumerate",
            json!({"mode": "enumerate"}),
            json!({}),
            "success",
        ),
        (
            "sample",
            json!({"mode": "sample", "seed": 5, "samples": 3}),
            json!({}),
            "success",
        ),
        (
            "states",
            json!({"mode": "enumerate", "max_states": 2}),
            json!({}),
            "incomplete",
        ),
        (
            "steps",
            json!({"mode": "enumerate", "max_steps": 2}),
            json!({}),
            "incomplete",
        ),
    ] {
        let ws = Workspace::new(&format!("package-simulation-parity-{case}"));
        let simulation = json!({"kind": "simulation", "simulation": settings});
        let (items, index) = (json!([{"claim": "Bounded"}, simulation]), 1);
        let mut members = request_members(Some(items));
        members["limits"] = limits;
        let path = counter_request_with(&ws, &bounded(), members);
        let source = analyze(&path);
        if case == "sample" {
            let uncached =
                fsl_eval::simulation::with_uncached_sampled_model_runs(|| analyze(&path));
            assert_eq!(source.exit, uncached.exit, "memoized and uncached exit");
            assert_eq!(
                serde_json::to_vec(source.document()).expect("memoized document serializes"),
                serde_json::to_vec(uncached.document()).expect("uncached document serializes"),
                "memoized and uncached Analyze document bytes"
            );
        }
        if index == 1 {
            assert_eq!(
                label(&source.item(0)),
                "proved",
                "{case}: {}",
                source.document()
            );
        }
        let item = source.item(index);
        assert_eq!(item["category"], expected, "{case}: {item}");
        if case == "enumerate" {
            assert_eq!(item["coverage"]["states"], "4", "{item}");
            assert_eq!(item["coverage"]["transitions"], "3", "{item}");
            assert_eq!(item["traces"].as_array().map(Vec::len), Some(1), "{item}");
            assert_eq!(
                item["traces"][0]["steps"][0]["transition"]["receiver"]["object_type"],
                json!({"owner_effective_type": null, "original": {
                    "package": "test/counter", "node": "ix://test/counter/Counter"}}),
                "{item}"
            );
        }
        assert!(item.get("record").is_none(), "{item}");
        let input = fsl_command::command::prepare_analyze(
            &path,
            fsl_command::command::RunLimits::default(),
        )
        .expect("source request admits")
        .into_input();
        let request: Value =
            serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
        let (members, bytes) = package_selection_named(
            &ws,
            &request["request"],
            input
                .source
                .source()
                .identity()
                .label(SourceLabel::Identity),
        );
        assert_exploration_parity(&ws, &input, &bytes);
        drop(input);
        std::fs::remove_file(ws.path("program.fsl")).expect("delete source program");
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
            .expect("delete retained source copies");
        assert!(!ws.path("program.fsl").exists());
        assert!(!ws.path(&format!("{HANDOFF}/sources")).exists());
        let package = analyze(
            &ws.write(
                "package-analyze.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        assert_eq!(package.exit, source.exit, "{case}: {}", package.document());
        assert_eq!(
            package.stdout, source.stdout,
            "{case}: whole serialized result"
        );
    }
}

/// Compare the results of the actual exploration/sampling seam on both routes.
/// Document emission is exercised by the whole command cases above.
fn assert_exploration_parity(
    ws: &Workspace,
    input: &fsl_command::command::AnalyzeInput,
    bytes: &[u8],
) {
    use crate::route::TestRoot;
    use fsl_eval::simulation::model::{
        enumerate_model, sample_model_runs, ExpansionLimits, ModelCheckInput,
        ModelSimulationRequest, ModelSystem, PackageModelInput, SampledRuns,
    };
    use fsl_eval::simulation::{EnumerationBounds, BOUND_POSITIONS};
    use fsl_package::{BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};

    let compiled =
        fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).expect("actual handoff compiles");
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(bytes, compiled.packages(), limits)
        .expect("actual producer bytes admit through the strict reader");
    let (witness_bounds, witness_storage) =
        limits.execution_resources(fsl_replay_base::test_support::fixture_bounds().cancel());
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identities"),
        &admitted,
        &witness_bounds,
        &witness_storage,
    )
    .expect("identity rows admit");
    let equality = ReadEqualityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/equality.json"))).expect("equality"),
        &admitted,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("equality rows admit");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("actual supply joins");
    let package_input = PackageModelInput::of_bounded(
        &bare,
        compiled.packages(),
        input.limits.subject.normalization,
        &witness_bounds,
        &witness_storage,
    )
    .expect("package model input");
    let binding = input.subject.binding(compiled.packages(), &input.documents);
    let request = |model| ModelSimulationRequest {
        input: model,
        packages: binding.packages,
        snapshots: binding.snapshots,
        initial: binding.initial.clone(),
        universes: binding.universes.clone(),
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: input.limits.subject.normalization,
            observation: input.limits.subject.observation,
            expansion: ExpansionLimits {
                max_candidates: u64::MAX,
            },
            emit: input.limits.subject.emit,
        },
    };
    let source = ModelSystem::new(
        request(ModelCheckInput::source(compiled.checked())),
        &mut TestRoot::new().exec(),
    )
    .expect("source system");
    let package = ModelSystem::new(
        request(package_input.input().clone()),
        &mut TestRoot::new().exec(),
    )
    .expect("package system");
    for sample in [false, true] {
        let source_root = TestRoot::new();
        let package_root = TestRoot::new();
        if sample {
            let sampler = filament_semantic_value::selection::DefinitionRef::new(
                "filament",
                "filament.simulation.sampler/v1",
            )
            .expect("sampler identity");
            let runs = SampledRuns {
                seed: 5,
                samples: 3,
                max_steps: 8,
            };
            let expected = sample_model_runs(
                &source,
                BOUND_POSITIONS,
                &sampler,
                runs,
                || false,
                &mut source_root.exec(),
            )
            .expect("source sampling");
            let actual = sample_model_runs(
                &package,
                BOUND_POSITIONS,
                &sampler,
                runs,
                || false,
                &mut package_root.exec(),
            )
            .expect("package sampling");
            assert_traces_equal_with_owner(&actual.traces, &expected.traces, &source);
            assert_eq!(actual.coverage, expected.coverage);
            assert_eq!(actual.stopped, expected.stopped);
        } else {
            let bounds = EnumerationBounds {
                max_states: 16,
                max_steps: 8,
                max_state_key_bytes: 1 << 20,
            };
            let expected = enumerate_model(
                &source,
                BOUND_POSITIONS,
                bounds,
                || false,
                &mut source_root.exec(),
            )
            .expect("source enumeration");
            let actual = enumerate_model(
                &package,
                BOUND_POSITIONS,
                bounds,
                || false,
                &mut package_root.exec(),
            )
            .expect("package enumeration");
            assert_enumerations_equal_with_owner(&actual, &expected, &source);
        }
    }
}

/// FR-255-AC-24 (TC-721): `simulation.max_steps` is accepted by `analyze` and
/// bounds a simulation item on the source route and on the package route
/// alike, naming the setting; a request that also states the bound in the item
/// is refused `invalid-request` naming the setting; the other operations
/// refuse it as unavailable and a zero or malformed value is a usage refusal.
#[trace("TC-721", "FR-255-AC-24", "FR-255-AC-25")]
#[test]
fn caller_simulation_max_steps_bounds_the_item_on_both_routes() {
    use fsl_foundation::Setting;

    let ws = Workspace::new("caller-simulation-max-steps");
    let items = json!([{"kind": "simulation", "simulation": {"mode": "enumerate"}}]);
    let path = counter_request_with(&ws, &bounded(), request_members(Some(items)));
    assert_eq!(analyze(&path).item(0)["category"], "success");
    let input =
        fsl_command::command::prepare_analyze(&path, fsl_command::command::RunLimits::default())
            .expect("source request admits")
            .into_input();
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("request JSON");
    let (members, _bytes) = package_selection_named(
        &ws,
        &request["request"],
        input
            .source
            .source()
            .identity()
            .label(SourceLabel::Identity),
    );
    drop(input);
    let package_path = ws.write(
        "package-analyze.json",
        json!({"format": "native-analyze/1", "request": members})
            .to_string()
            .as_bytes(),
    );
    for (route, request) in [("source", &path), ("package", &package_path)] {
        let run =
            crate::analyze_cli_support::analyze_under(request, &[(Setting::SimulationMaxSteps, 2)]);
        let item = run.item(0);
        assert_eq!(item["category"], "incomplete", "{route}: {item}");
        assert_eq!(item["cause"]["limit"], "max_steps", "{route}: {item}");
        assert_eq!(item["cause"]["value"], 2, "{route}: {item}");
        assert_eq!(
            item["cause"]["setting"], "simulation.max_steps",
            "{route}: {item}"
        );
        assert_eq!(run.exit, 22, "{route}");
    }

    // The item states the bound too: refused, whichever bound is larger.
    let stated =
        json!([{"kind": "simulation", "simulation": {"mode": "enumerate", "max_steps": 5}}]);
    let stated_path = counter_request_with(
        &Workspace::new("caller-simulation-max-steps-stated"),
        &bounded(),
        request_members(Some(stated)),
    );
    let refused = crate::analyze_cli_support::analyze_under(
        &stated_path,
        &[(Setting::SimulationMaxSteps, 2)],
    );
    assert_eq!(refused.exit, 20, "{}", refused.document());
    let text = refused.document().to_string();
    assert!(text.contains("simulation.max_steps"), "{text}");

    // Unavailable elsewhere, malformed at the operand.
    let mut replay = fsl_command::command::CommandLimits::replay();
    assert!(replay.set(Setting::SimulationMaxSteps, 2).is_err());
    let mut monitor = fsl_command::command::CommandLimits::monitor(
        fsl_command::command::MonitorPreparationLimits {
            work: 1,
            storage: 1,
        },
    );
    monitor
        .set(Setting::SimulationMaxSteps, 2)
        .expect("monitor accepts it beside routed items");
    assert!(monitor.require_no_routed_only().is_err());
    for operand in [
        "simulation.max_steps=0",
        "simulation.max_steps=-1",
        "simulation.max_steps=x",
    ] {
        let refusal = fsl_foundation::setting::parse_operands([operand]).unwrap_err();
        assert_eq!(
            refusal.cause,
            fsl_foundation::UsageCause::NotAnInteger,
            "{operand}"
        );
        assert_eq!(refusal.operand, operand);
    }
}

#[test]
#[trace("FR-634-AC-1", "FR-1072-AC-3")]
fn supplied_sample_paths_use_the_ordinary_analyze_writer() {
    use std::convert::Infallible;
    use std::num::NonZeroU64;

    use crate::analyze_cli_support::{with_admitted_analyze_for_test, Fr290};
    use crate::counter::{document, package, unit_text, universe, CounterStarts as _, CONTRACT};
    use crate::shared_world::ModelDocuments;
    use filament_exact::Cancel;
    use fsl_analyze::analyze::document::{
        resolve_items, AnalyzeRun, ItemSelection, SubjectSelection,
    };
    use fsl_analyze::analyze::{
        AnalyzeLimits, DeadlineSupply, Engines, SimulationMode, SimulationSelection,
        SourceProvision, SubjectBinding,
    };
    use fsl_eval::execution::walk::{SampledWalkBackend, WalkChunk};

    #[derive(Default)]
    struct ObservedBackend(usize);
    impl SampledWalkBackend for ObservedBackend {
        type Error = Infallible;

        fn execute(
            &mut self,
            chunk: WalkChunk<'_>,
            _: &Cancel,
        ) -> Result<Option<Vec<u32>>, Infallible> {
            self.0 += 1;
            Ok(Some(
                chunk
                    .input()
                    .iter()
                    .map(|&word| chunk.cpu_word(word))
                    .collect(),
            ))
        }
    }

    let source = document(false);
    let body =
        format!("{CONTRACT}invariant Low using v on M::Counter at current {{ self.value <= 1 }}");
    let package = package(&source, &body);
    let unit = unit_text(&body);
    let mut documents = ModelDocuments::new(source);
    let initial = vec![documents.start("s0", &[("c", 0)])];
    let registry = fsl_route::Registry::new();
    let engines = Engines::fsl().unwrap();
    let cancel = Cancel::new();
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let selections = [ItemSelection {
        kind: Some("simulation".to_owned()),
        simulation: Some(SimulationSelection {
            mode: SimulationMode::Sample,
            seed: Some(9),
            samples: NonZeroU64::new(3),
            max_steps: NonZeroU64::new(17),
            max_states: None,
            max_state_key_bytes: None,
        }),
        ..ItemSelection::default()
    }];
    let run = || {
        let binding = SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &documents.packages,
            snapshots: &documents.snapshots,
            initial: initial.clone(),
            universes: universe(&["c"]),
        };
        let items = resolve_items(
            &package,
            &SubjectSelection::default(),
            Some(&selections),
            &registry,
            &[package.checker_record().source().clone()],
            &binding,
            &limits,
            &mut crate::route::TestRoot::new().exec(),
        );
        AnalyzeRun {
            package: &package,
            binding,
            provision: SourceProvision::single(package.checker_record().source(), unit.as_bytes()),
            items,
            engines: &engines,
            limits,
            certification: Default::default(),
            invocation: None,
            source_observation: None,
            selections: &selections,
        }
    };
    let execute = |backend: Option<&mut ObservedBackend>| {
        with_admitted_analyze_for_test(run(), &registry, &mut Fr290, &cancel, |admitted| {
            match backend {
                Some(backend) => admitted.execute_with_sampled_walk(backend),
                None => admitted.execute(),
            }
            .map(|(_, settled)| settled)
        })
        .unwrap()
        .unwrap()
    };

    let native = execute(None);
    let mut backend = ObservedBackend::default();
    let supplied = execute(Some(&mut backend));
    assert!(
        backend.0 > 0,
        "ordinary simulation reaches the supplied backend"
    );
    assert_eq!(native.exit_code, 0);
    assert_eq!(native.document, supplied.document);
    assert!(!native.items[0]["findings"].as_array().unwrap().is_empty());
}
