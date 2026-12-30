// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact refutations retain their negative witness, replay and predicate evaluation from bytes.

use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ReachTarget;
use filament_exact::Value;
use fsl_eval::simulation::model::{ModelEvaluator, ProbabilityPredicateInput};
use fsl_forms::cst;
use fsl_package::{BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{
    admit_trace_snapshot, document_reference, DocumentProvision, ObservationLimits,
};
use ix_trace_rs::trace;
use serde_json::json;

use super::package_probabilistic_parity::{assert_predicate_parity, read_package_claim};
use crate::analyze_cli_support::{
    analyze, label, package_selection, request_over, Workspace, HANDOFF,
};

const LINK_UNIT: &str =
    include_str!("../../../tools/fsl-probability-check/tests/fixtures/link.native");
const LINK_MODEL: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
const LINK_START: &[u8] =
    include_bytes!("../../../tools/fsl-probability-check/tests/fixtures/link.snapshot.json");
const TOO_LIKELY: &str =
    "probabilistic TooLikely using inf on M over (m: M::Msg) under Even on origin \
     { probability >= rational(99, 100) [ eventually holds(m.delivered) ] }";

fn copy_reference(reference: &filament_exact::ObjectReference) -> filament_exact::ObjectReference {
    let bounds = fixture_bounds();
    let storage = fixture_storage();
    let universe = filament_exact::UniverseId::construct(
        reference.universe().root_type().clone(),
        bounds,
        storage,
    )
    .expect("the fixture universe fits route bounds");
    let object_type = reference
        .object_type()
        .checked_copy(bounds, storage)
        .expect("the fixture object type fits route bounds");
    let object = filament_exact::ObjectId::construct(
        reference.object().as_str().to_owned(),
        bounds,
        storage,
    )
    .expect("the fixture object identity fits route bounds");
    filament_exact::ObjectReference::construct(universe, object_type, object, bounds, storage)
        .expect("the fixture object reference fits route bounds")
}

/// EN-5 refutes 99/100 because the exact probability is 391/400. Its
/// independent negative-witness replay must reproduce without source files.
#[trace("FR-940-AC-6", "FR-741-AC-3", "FR-203-AC-8")]
#[test]
fn a_package_refutation_preserves_the_negative_witness_and_replay() {
    refutation_parity(
        "probabilistic-package-refutation-parity",
        LINK_UNIT,
        LINK_MODEL,
        TOO_LIKELY,
    );
}

fn enum_fixture() -> (String, Vec<u8>) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let mut model: serde_json::Value = serde_json::from_slice(LINK_MODEL).expect("Link model JSON");
    let enum_source = b"language \"ix:native\" edition \"1-draft\";\n\
                        domain \"test/link\";\n\
                        enum Loss { Lost, Delivered }\n";
    let parsed = cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "link/spec"),
        "spec.fspec",
        enum_source,
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("the enum model source parses");
    let compiled = fsl_model_intake::compile_model_unit(
        &parsed,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the enum model unit compiles");
    let enum_document: serde_json::Value =
        serde_json::from_slice(compiled.bytes()).expect("compiled enum model JSON");
    let enum_declaration = enum_document["types"]
        .as_array()
        .expect("compiled types")
        .iter()
        .find(|declaration| declaration["displayName"] == "Loss")
        .expect("the actual enum declaration")
        .clone();
    let enum_type = enum_declaration["identity"]
        .as_str()
        .expect("the compiled enum identity")
        .to_owned();
    let enum_construct = enum_document["constructs"]
        .as_array()
        .expect("compiled constructs")
        .iter()
        .find(|construct| construct["kind"]["name"] == "variant_type")
        .expect("the actual enum construct")
        .clone();
    model["constructs"]
        .as_array_mut()
        .expect("constructs")
        .push(enum_construct);
    model["types"]
        .as_array_mut()
        .expect("types")
        .push(enum_declaration);
    let origin = |identity: &str| {
        json!({"generated": {
            "generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]
        }})
    };
    for operation in model["types"][1]["operations"]
        .as_array_mut()
        .expect("message operations")
    {
        operation["params"][0]["typeRef"] = json!(enum_type);
        let mut argument = operation["params"][0].clone();
        let identity = format!(
            "{}/tag",
            operation["identity"].as_str().expect("operation identity")
        );
        argument["identity"] = json!(identity);
        argument["name"] = json!("tag");
        argument["origin"] = origin(&identity);
        operation["params"]
            .as_array_mut()
            .expect("parameters")
            .push(argument);
    }
    let unit = LINK_UNIT
        .replace(
            "(not lost)",
            "(lost = M::Loss::Delivered) and tag = M::Loss::Delivered",
        )
        .replace(
            "true: 1, false: 9",
            "M::Loss::Lost: 1, M::Loss::Delivered: 9",
        )
        .replace(
            "true: 1, false: 4",
            "M::Loss::Lost: 1, M::Loss::Delivered: 4",
        );
    (unit, serde_json::to_vec(&model).expect("enum model JSON"))
}

/// Every-scheduler evidence retains enum-valued draws and non-random
/// arguments after the source files have been removed.
#[trace("FR-940-AC-6", "FR-741-AC-3", "FR-203-AC-8")]
#[test]
fn enum_draws_and_arguments_preserve_package_refutation_witness_parity() {
    let (unit, model) = enum_fixture();
    let item = refutation_parity(
        "probabilistic-package-enum-refutation-parity",
        &unit,
        &model,
        &TOO_LIKELY.replace("under Even", "under every scheduler"),
    );
    let witness = &item["counterexample"];
    let paths = witness["evidence"]["paths"].as_array().expect("path set");
    assert!(
        paths
            .iter()
            .any(|path| path.as_array().is_some_and(|steps| {
                steps.iter().any(|step| {
                    step["random"]
                        .as_array()
                        .is_some_and(|draw| draw.iter().any(|value| value["type"] == "enum"))
                })
            })),
        "{witness}"
    );
    let entries = witness["scheduler"]["entries"]
        .as_array()
        .expect("scheduler entries");
    assert!(
        entries.iter().any(|entry| entry["choice"]["arguments"]
            .as_array()
            .is_some_and(|arguments| arguments.iter().any(|value| value["type"] == "enum"))),
        "{witness}"
    );
}

/// A fairness-bearing Every claim settles identically from source and package.
#[trace(
    "TC-2958",
    "FR-200-AC-8",
    "FR-200-AC-9",
    "FR-200-AC-10",
    "FR-940-AC-40",
    "FR-940-AC-41",
    "FR-940-AC-42",
    "FR-940-AC-43"
)]
#[test]
fn every_fairness_preserves_source_package_refutation_parity() {
    for fairness in [
        "fair weak M::Msg::send_a",
        "fair strong M::Msg::send_a",
        "fair weak each M::Msg::send_a",
        "fair strong each M::Msg::send_a",
    ] {
        let claim = TOO_LIKELY.replace("under Even", &format!("under every scheduler {fairness}"));
        fairness_source_package_equality(&claim);
    }
}

fn fairness_source_package_equality(claim: &str) {
    let ws = Workspace::new("probabilistic-package-every-fairness-parity");
    let source_path = request_over(
        &ws,
        &format!("{LINK_UNIT}\n{claim}\n"),
        LINK_MODEL,
        &[LINK_START.to_vec()],
        json!({"items": [{"claim": "TooLikely", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "exact"}}]}),
    );
    let source = analyze(&source_path);
    let request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("request JSON");
    let (members, _) = package_selection(&ws, &request["request"]);
    let package = analyze(
        &ws.write(
            "fairness-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    // Source and package both refute the item and write the same document.
    assert_eq!(source.exit, 10, "{}", source.document());
    assert_eq!(label(&source.item(0)), "refuted", "{}", source.document());
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(package.document(), source.document());
    assert_ne!(
        package.item(0)["record"]["diagnostic"]["cause"],
        "probabilistic-exact-eventual-form",
        "the package did not fall back to the old pending fact"
    );
}

/// A fair every-scheduler eventual claim is refuted by a randomized fair
/// witness whose evidence replays with source and package parity (
/// FR-413). The fair maximum is 99/100 (two `send_a` attempts), so the
/// refuted bound is 98/100.
#[trace("TC-2958", "FR-741-AC-3", "FR-203-AC-8", "FR-940-AC-44")]
#[test]
fn a_fair_every_scheduler_refutation_replays_with_source_package_parity() {
    let claim = TOO_LIKELY
        .replace(
            "under Even",
            "under every scheduler fair weak M::Msg::send_a",
        )
        .replace(
            "probability >= rational(99, 100)",
            "probability <= rational(98, 100)",
        );
    refutation_parity("fair-every-positive-parity", LINK_UNIT, LINK_MODEL, &claim);
}

/// Workload evidence spells enum draws through the admitted package index
/// and retains the full source-deletion and predicate-evaluation parity oracle.
#[trace("FR-940-AC-6", "FR-741-AC-3", "FR-203-AC-8")]
#[test]
fn enum_draws_preserve_workload_package_refutation_parity() {
    let (unit, model) = enum_fixture();
    let mut model: serde_json::Value = serde_json::from_slice(&model).expect("enum model JSON");
    for operation in model["types"][1]["operations"]
        .as_array_mut()
        .expect("operations")
    {
        operation["params"]
            .as_array_mut()
            .expect("parameters")
            .retain(|parameter| parameter["name"] != "tag");
    }
    let unit = unit.replace(" and tag = M::Loss::Delivered", "");
    let item = refutation_parity(
        "probabilistic-package-enum-workload-refutation-parity",
        &unit,
        &serde_json::to_vec(&model).expect("Markov enum model JSON"),
        TOO_LIKELY,
    );
    let witness = &item["counterexample"];
    let paths = witness["evidence"]["paths"].as_array().expect("path set");
    assert!(
        paths
            .iter()
            .any(|path| path.as_array().is_some_and(|steps| {
                steps.iter().any(|step| {
                    step["random"]
                        .as_array()
                        .is_some_and(|draw| draw.iter().any(|value| value["type"] == "enum"))
                })
            })),
        "{witness}"
    );
}

/// Real source scheduler evidence uses the package's authenticated enum
/// index to spell its actual non-random arguments and random draws.
#[trace("FR-940-AC-6", "FR-741-AC-3", "FR-203-AC-8")]
#[test]
fn source_enum_scheduler_evidence_encodes_with_the_package_member_index(
) -> Result<(), fsl_foundation::stop_record::StopRecord> {
    use fsl_analyze::analyze::document::{
        resolve_items, settle_run, AnalyzeRun, ItemSelection, SubjectSelection,
    };
    use fsl_analyze::analyze::DeadlineSupply;
    use fsl_analyze::analyze::{AnalyzeLimits, Counterexample, Engines, SubjectBinding};
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimulationRequest, ModelSystem, PopulationUniverse,
    };
    use fsl_replay::{ProductAction, Schedule, TerminalValue};

    let (unit, model) = enum_fixture();
    let ws = Workspace::new("probabilistic-enum-source-scheduler-encoding");
    let source_path = request_over(
        &ws,
        &format!(
            "{unit}\n{}\n",
            TOO_LIKELY.replace("under Even", "under every scheduler")
        ),
        &model,
        &[LINK_START.to_vec()],
        json!({"items": [{"claim": "TooLikely", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "exact"}}]}),
    );
    let source = analyze(&source_path);
    assert_eq!(source.exit, 10, "{}", source.document());
    let request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("request JSON");
    let (_, bytes) = package_selection(&ws, &request["request"]);
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("the actual source handoff compiles");
    let checked = compiled.checked();
    let reference = document_reference(LINK_START).expect("initial snapshot identity");
    let snapshots = DocumentProvision::from([(reference.clone(), LINK_START.to_vec())]);
    let snapshot: serde_json::Value = serde_json::from_slice(LINK_START).expect("snapshot JSON");
    let population = &snapshot["populations"][0];
    let simulation = ModelSimulationRequest {
        input: ModelCheckInput::source(checked),
        packages: compiled.packages(),
        snapshots: &snapshots,
        initial: vec![reference],
        universes: vec![PopulationUniverse {
            population: filament_checked::key::DeclarationKey {
                package: snapshot["model"]["identity"]
                    .as_str()
                    .expect("snapshot model")
                    .to_owned(),
                node: population["population"]
                    .as_str()
                    .expect("snapshot population")
                    .to_owned(),
            },
            keys: population["objects"]
                .as_array()
                .expect("snapshot objects")
                .iter()
                .map(|object| object["key"].as_str().expect("object key").to_owned())
                .collect(),
        }],
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            emit: compiled.emit_limits(),
        },
    };
    let root = crate::route::TestRoot::new();
    let system =
        ModelSystem::new(simulation.clone(), &mut root.exec()).expect("the source system admits");
    let claim = crate::claims::claim_ref(checked.checker_record(), "TooLikely");
    let engines = Engines::fsl().expect("linked engines");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("registered backend");
    }
    let selections = vec![ItemSelection {
        claim: Some("TooLikely".to_owned()),
        kind: Some("probabilistic-satisfaction".to_owned()),
        probabilistic: Some(json!({"evidence": "exact"})),
        probabilistic_input: Some(
            fsl_analyze::analyze::document::ProbabilisticSelectionInput {
                selection: Ok(fsl_analyze::analyze::document::ProbabilisticSelection {
                    evidence: Some("exact".to_owned()),
                    ..Default::default()
                }),
                stated_limits: Vec::new(),
            },
        ),
        ..ItemSelection::default()
    }];
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: compiled.packages(),
        snapshots: &snapshots,
        initial: simulation.initial.clone(),
        universes: simulation.universes.clone(),
    };
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    limits.subject.emit = compiled.emit_limits();
    let items = resolve_items(
        checked,
        &SubjectSelection::default_over(&snapshots),
        Some(&selections),
        &registry,
        &[checked.checker_record().source().clone()],
        &binding,
        &limits,
        &mut root.exec(),
    );
    let settled = crate::analyze_cli_support::settle_run_for_test(
        AnalyzeRun {
            source_observation: None,
            selections: &[],
            package: checked,
            binding,
            provision: compiled.sources().clone(),
            items,
            engines: &engines,
            limits,
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
        },
        &mut crate::analyze_cli_support::Fr290,
        root.bounds().cancel(),
    )
    .expect("the actual source request settles");
    assert_eq!(settled.exit_code, 10, "{}", settled.document);
    assert!(matches!(
        &(settled.records[0].value()),
        TerminalValue::Refuted
    ));
    let Counterexample::Probabilistic(reproduced) = &settled.counterexamples[0].counterexample
    else {
        panic!("the actual source request retains a reproduced probabilistic witness");
    };
    let witness = reproduced.evidence();
    assert!(!witness.paths.is_empty());
    let mut scheduler = Vec::new();
    for (key, action) in &witness.scheduler {
        let fsl_replay::ProbabilisticSchedulerChoice::Deterministic(ProductAction::Identity(
            schedule,
        )) = action
        else {
            continue;
        };
        let identity = std::iter::once(&witness.initial)
            .chain(
                witness
                    .paths
                    .iter()
                    .flat_map(|path| path.steps.iter().map(|step| &step.post)),
            )
            .find_map(|state| {
                system
                    .actions(state, &mut root.exec())
                    .expect("actual source actions expand")
                    .expect("actual source actions decide")
                    .into_iter()
                    .find(|action| Schedule::of(&system, &action.identity).as_ref() == Ok(schedule))
                    .map(|action| action.identity)
            })
            .expect("each actual scheduler choice resolves in its source system");
        scheduler.push((
            fsl_eval::simulation::StateKey::from_canonical_bytes(key.as_bytes().to_vec()),
            identity,
        ));
    }
    assert!(!scheduler.is_empty());
    assert!(scheduler.iter().any(|(_, identity)| {
        identity
            .arguments
            .iter()
            .any(|value| matches!(value, Value::Enum(_)))
    }));
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(&bytes, compiled.packages(), limits)
        .expect("the actual package admits");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identity rows"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identity rows join");
    let equality = ReadEqualityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/equality.json"))).expect("equality rows"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("equality rows join");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("the actual supply joins");
    let world = bare
        .world(fixture_bounds(), fixture_storage())
        .expect("the authenticated enum world reads");
    assert!(matches!(claim.form(), ProbForm::Reach { .. }));
    let bound = fsl_replay::shared_wire::ProbabilisticBound::of_claim(
        claim.form(),
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("bounded probability claim")
    .expect("an eventuality has a claim bound");
    let state_key_stop = std::cell::RefCell::new(None);
    let state_key = |state: &fsl_eval::simulation::model::ModelSimState| match system.state_key(
        state,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &root.exec(),
    ) {
        Ok((_, key)) => Some(key),
        Err(fsl_eval::simulation::StateKeyError::Encoding(_)) => None,
        Err(failure @ fsl_eval::simulation::StateKeyError::NotAStop(_)) => {
            std::panic::panic_any(failure)
        }
        Err(fsl_eval::simulation::StateKeyError::Stopped(stop)) => {
            let mut saved = state_key_stop.borrow_mut();
            if saved.is_none() {
                *saved = Some(stop);
            }
            None
        }
    };
    let scope = checked.checked().scope();
    let expected = fsl_replay::probabilistic_wire(
        witness,
        &bound,
        &fsl_replay::ProbabilisticValueSchema::new(
            scope.types(),
            scope.variant_types(),
            scope.enums(),
        ),
        &state_key,
        &scheduler,
    );
    if let Some(stop) = state_key_stop.borrow_mut().take() {
        return Err(stop);
    }
    let expected = expected.expect("source declarations spell the actual evidence");
    let actual = fsl_replay::probabilistic_wire(
        witness,
        &bound,
        &fsl_replay::ProbabilisticValueSchema::new(world.types(), &[], &[])
            .with_enum_members(world.enum_members()),
        &state_key,
        &scheduler,
    );
    if let Some(stop) = state_key_stop.borrow_mut().take() {
        return Err(stop);
    }
    let actual = actual.expect("authenticated package declarations spell the same evidence");
    assert_eq!(actual, expected);
    assert_eq!(
        actual,
        *settled.counterexamples[0]
            .wire
            .as_ref()
            .expect("actual raw source wire")
    );
    // FR-621 adds decoded states beside FR-286's keys in the document.
    // Compare that production spelling from the same reproduced witness.
    assert_eq!(
        settled.document["items"][0]["counterexample"],
        source.item(0)["counterexample"]
    );
    assert!(actual["scheduler"]["entries"]
        .as_array()
        .expect("written scheduler")
        .iter()
        .any(|entry| entry["choice"]["arguments"]
            .as_array()
            .is_some_and(|arguments| arguments.iter().any(|value| value["type"] == "enum"))));
    Ok(())
}

fn refutation_parity(name: &str, unit: &str, model: &[u8], claim: &str) -> serde_json::Value {
    let ws = Workspace::new(name);
    let source_path = request_over(
        &ws,
        &format!("{unit}\n{claim}\n"),
        model,
        &[LINK_START.to_vec()],
        json!({"items": [{"claim": "TooLikely", "kind": "probabilistic-satisfaction",
            "probabilistic": {"evidence": "exact"}}]}),
    );
    let source = analyze(&source_path);
    let source_item = source.item(0);
    assert_eq!(source.exit, 10, "{}", source.document());
    assert_eq!(label(&source_item), "refuted", "{source_item}");
    assert_eq!(source_item["record"]["backend"], "en-5");
    assert!(source_item["counterexample"].get("type").is_none());
    assert_eq!(
        source_item["counterexample"]["evidence"]["type"],
        "path-set"
    );
    let paths = source_item["counterexample"]["evidence"]["paths"]
        .as_array()
        .expect("a path set");
    assert!(!paths.is_empty(), "{source_item}");
    let steps: Vec<&serde_json::Value> = paths
        .iter()
        .flat_map(|path| path.as_array().expect("a path of steps"))
        .collect();
    assert!(!steps.is_empty(), "{source_item}");
    for step in steps {
        crate::analyze_cli_support::decoded_state(&step["post_state"]);
    }
    assert_eq!(source_item["replay"]["reproduced"], true, "{source_item}");
    assert!(
        source_item
            .get("certificate")
            .is_none_or(|value| value.is_null()),
        "{source_item}"
    );

    let request: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("source request"))
            .expect("request JSON");
    let (members, bytes) = package_selection(&ws, &request["request"]);
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("source handoff compiles for evaluator comparison");
    let packages = fsl_model_intake::package_input([model], fixture_bounds(), fixture_storage())
        .expect("the Link model admits");
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(&bytes, &packages, limits)
        .expect("the actual producer package admits");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("handoff identities"),
        &admitted,
        witness_bounds,
        &witness_storage,
    )
    .expect("identity rows admit");
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| {
            ReadEqualityRows::read(&bytes, &admitted, witness_bounds, &witness_storage)
                .expect("equality admits")
        });
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("the handoff supply joins");
    let package_form = {
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            witness_bounds,
            &witness_storage,
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "timed-model-input",
            },
        );
        read_package_claim(&bare, "TooLikely", &mut preparation)
    };
    let ProbForm::Reach {
        target: ReachTarget::Eventually(package_predicate),
        ..
    } = package_form.form()
    else {
        panic!("the fixture is a package eventuality");
    };
    assert!(package_predicate.body().is_none());
    assert_eq!(package_predicate.package_claim(), package_form.occurrence());
    let package_predicate = package_predicate
        .package_node()
        .expect("package predicate node");
    if claim.contains("under every scheduler") {
        assert_eq!(
            package_form.scheduler(),
            &filament_checked::model::probabilistic::ProbScheduler::Every
        );
    }

    std::fs::remove_file(ws.path("program.fsl")).expect("delete the source program");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("delete retained source copies");
    assert!(!ws.path("program.fsl").exists());
    assert!(!ws.path(&format!("{HANDOFF}/sources")).exists());

    let checked = compiled.checked();
    let claim = crate::claims::claim_ref(checked.checker_record(), "TooLikely");
    let ProbForm::Reach {
        target: ReachTarget::Eventually(predicate),
        ..
    } = claim.form()
    else {
        panic!("the fixture is an exact eventuality");
    };
    let selected = document_reference(LINK_START).expect("snapshot identity");
    let provision = DocumentProvision::from([(selected.clone(), LINK_START.to_vec())]);
    let (objects, _) = admit_trace_snapshot(
        checked.checked().model_selections(),
        checked.checked().scope().types(),
        compiled.packages(),
        ModelNormalizationLimits::default(),
        &provision,
        &selected,
        ObservationLimits::default(),
        &[],
        fixture_bounds(),
        fixture_storage(),
    )
    .expect("the Link snapshot admits");
    let over = objects
        .references()
        .iter()
        .find(|reference| reference.object().as_str() == "m")
        .expect("the message is present");
    let root = crate::route::TestRoot::new();
    let (mut source_exec, mut package_exec) = (root.exec(), root.exec());
    let expected = checked
        .evaluate_state_predicate(
            predicate,
            checked.checked().scope().types(),
            &objects,
            Some(copy_reference(over)),
            Vec::new(),
            &mut source_exec,
        )
        .expect("the source probability predicate evaluates");
    let actual = bare
        .evaluate_probability_predicate(ProbabilityPredicateInput {
            claim: package_form.occurrence().unwrap(),
            predicate: package_predicate,
            types: bare
                .world(fixture_bounds(), fixture_storage())
                .expect("the package world")
                .types(),
            objects: &objects,
            over: Some(copy_reference(over)),
            further: Vec::new(),
            ctx: &mut package_exec,
        })
        .expect("the package probability predicate evaluates");
    assert_predicate_parity(&expected, &actual);

    let package = analyze(
        &ws.write(
            "refutation-package.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(package.exit, source.exit, "{}", package.document());
    assert_eq!(
        package.item(0)["counterexample"],
        source_item["counterexample"]
    );
    assert_eq!(package.item(0)["replay"], source_item["replay"]);
    assert_eq!(package.item(0)["replay"]["reproduced"], true);
    assert_eq!(package.stdout, source.stdout, "whole serialized result");
    source_item
}

/// Replaying the real negative witness requires its actual bare execution
/// owner. Equal package bytes do not authorize mixed tables or another owner.
#[trace("FR-940-AC-6", "FR-202-AC-10", "FR-203-AC-8")]
#[test]
fn package_negative_replay_authenticates_the_owner_and_complete_claim_occurrence() {
    package_replay_authenticates_owner_ordinal_model_and_slice(TOO_LIKELY);
}

#[trace("FR-940-AC-6", "FR-202-AC-10", "FR-203-AC-8")]
#[test]
fn every_scheduler_package_replay_authenticates_owner_ordinal_model_and_slice() {
    let claim = TOO_LIKELY.replace("under Even", "under every scheduler");
    package_replay_authenticates_owner_ordinal_model_and_slice(&claim);
}

fn package_replay_authenticates_owner_ordinal_model_and_slice(claim: &str) {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    use fsl_eval::simulation::model::{ModelCheckInput, PackageModelInput};
    use fsl_foundation::RequestIndex;
    use fsl_replay::{
        ModelCheckLimits, ProbabilityWitnessError, ProbabilityWitnessReplay, TerminalValue,
    };

    let world = crate::prob_world::World::new(&crate::prob_world::link(claim));
    let analysis_request = world.request("TooLikely", ModelCheckLimits::default());
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let root = crate::route::TestRoot::new();
    let record = analyze_items(
        &Engines::fsl().expect("linked engines"),
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            crate::route::value_limits(),
        )],
        root.bounds().cancel(),
        &root.exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output_admission,
    )
    .expect("the explicit analysis request admits its output")
    .remove(0);
    assert!(matches!(
        &(record
            .terminal()
            .expect("the negative source settles")
            .value()),
        TerminalValue::Refuted
    ));
    let found = record
        .probabilistic_counterexample
        .expect("the negative source carries independently replayed evidence");
    let witness = found.evidence();
    assert!(!witness.paths.is_empty());
    let simulation = world.subject().simulation;
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
            .through_original_operation(),
    )
    .expect("the same checked owner emits");
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let admitted =
        fsl_package::admit_checked_package(emission.package().bytes(), simulation.packages, limits)
            .expect("the real bytes admit");
    let identities =
        fsl_package::identity_rows(&emission, &admitted, fixture_bounds(), fixture_storage())
            .expect("the actual identity rows join");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, fixture_bounds(), fixture_storage())
            .expect("the actual equality rows join");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("the real supply joins");
    let owner = PackageModelInput::of_bounded(
        &bare,
        simulation.packages,
        simulation.limits.normalization,
        witness_bounds,
        &witness_storage,
    )
    .expect("the real owner reads all eventuality facts");
    let subject = fsl_replay::ProbabilityCheckSubject::from_package(
        &owner,
        world.subject_input(),
        &mut root.exec(),
    )
    .expect("the package subject admits");
    let replay_limits = fsl_analyze::exact_probabilistic::ExactProbLimits::default();
    let replay = |item, witness| {
        subject.replay_witness(item, witness, &replay_limits, root.bounds().cancel())
    };
    let ProbabilityWitnessReplay::Reproduced(reproduced) =
        replay(&witness.item, witness).expect("the actual bare owner replays")
    else {
        panic!("the same negative evidence must reproduce");
    };
    assert_eq!(
        reproduced.mass().expect("replayed path-set mass"),
        found.mass().expect("replayed path-set mass")
    );
    // The other-owner, mixed-selection and foreign-package pairings are the
    // subject's own (FR-1051): a subject holds the one owner its system was
    // built from, so no caller can pair a system with another owner.
    let mut wrong_ordinal = crate::state_probabilistic_replay::copy_witness(&world, witness);
    wrong_ordinal.item = fsl_package::ObligationIdentity::new(
        witness.item.node().clone(),
        witness.item.model().cloned(),
        witness
            .item
            .ordinal()
            .checked_add(1)
            .expect("fixture ordinal"),
    );
    assert!(matches!(
        replay(&wrong_ordinal.item, &wrong_ordinal),
        Err(ProbabilityWitnessError::Refused)
    ));
    let mut wrong_model = crate::state_probabilistic_replay::copy_witness(&world, witness);
    wrong_model.item = fsl_package::ObligationIdentity::new(
        witness.item.node().clone(),
        Some(fsl_package::ModelIdentity::new("foreign/model")),
        witness.item.ordinal(),
    );
    assert!(matches!(
        replay(&wrong_model.item, &wrong_model),
        Err(ProbabilityWitnessError::Refused)
    ));

    let source = ModelCheckInput::source(&world.package);
    for tamper in 0..10 {
        let mut mixed = owner.input();
        match tamper {
            0 => mixed.probabilistic = source.probabilistic,
            1 => mixed.types = source.types,
            2 => mixed.operations = source.operations,
            3 => mixed.model_selections = source.model_selections,
            4 => mixed.read_rewards = None,
            5 => mixed.evaluator = source.evaluator,
            6 => mixed.admitted = None,
            7 => mixed.source = Some(&world.package),
            8 => mixed.enum_members = None,
            9 => mixed.terminals = Ok(Vec::new()),
            _ => unreachable!("the controls are exhaustive"),
        }
        assert!(
            mixed.package_owner().is_none(),
            "mixed execution input {tamper} must have no authenticated owner"
        );
    }
    assert!(std::ptr::eq(
        owner.input().package_owner().expect("intact owner"),
        &owner
    ));
}
