// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: per-model subjects in universal package hyper analysis.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, package_selection, request_members, request_over, Workspace, HANDOFF,
};

fn two_model_parity(equal: bool) {
    let (expected, exit, operator) = if equal {
        ("proved", 0, "=")
    } else {
        ("refuted", 10, "!=")
    };
    let declaration = format!(
        "hyper Same using inf over behaviours (v: V::Vault, w: N::Vault) \
        forall trace a of V forall trace b of N \
        {{ always holds(v.h @ a {operator} w.h @ b) }}"
    );
    let (unit, model, other, snapshot) =
        crate::hyper_world::two_model_request_files((1, 0), &declaration);
    let ws = Workspace::new(&format!("package-hyper-two-model-{expected}"));
    ws.write("other.json", &other);
    let mut models = request_members(None)["models"].clone();
    models.as_array_mut().expect("models").push(json!({
        "format": "semantic-ir/2.0.0", "source": {"file": "other.json",
            "authority": "test", "identity": "vault-other-model", "document": "VaultOther",
            "formal_revision": 1}
    }));
    let source_path = request_over(
        &ws,
        &unit,
        &model,
        &[snapshot],
        json!({"models": models, "items": [{"claim": "Same"}]}),
    );
    let source = analyze(&source_path);
    assert_eq!(source.exit, exit, "{}", source.document());
    assert_eq!(label(&source.item(0)), expected, "{}", source.document());
    let request: Value =
        serde_json::from_slice(&std::fs::read(&source_path).expect("request bytes"))
            .expect("request JSON");
    let (members, bytes) = package_selection(&ws, &request["request"]);
    check_two_model_atoms_and_certificate(&ws, &bytes, equal);
    ws.write("program.fsl", b"not a native unit");
    std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
        .expect("remove retained sources");
    let package = analyze(
        &ws.write(
            "package-analyze.json",
            json!({"format": "native-analyze/1", "request": members})
                .to_string()
                .as_bytes(),
        ),
    );
    assert_eq!(package.exit, exit, "{}", package.document());
    assert!(
        source.item(0)["exploration"].is_object(),
        "source exploration is reported"
    );
    for member in [
        "record",
        "certificate",
        "counterexample",
        "replay",
        "exploration",
    ] {
        assert_eq!(
            package.item(0)[member],
            source.item(0)[member],
            "{member}: {}",
            package.document()
        );
    }
    if equal {
        // QSL-2785 shared CLI identity gap: document::negotiate_items builds
        // certificate identity only from owning_model, which is absent for
        // this multi-model claim; item_document therefore emits no envelope
        // on either route. Its ordered multi-model identity needs a contract
        // in a separate PR. Do not invent a single-model identity here.
        // Complete document parity above, a certified record, and the direct
        // authenticated accept/tamper checks below qualify this bounded step.
        assert_eq!(package.item(0)["record"]["certification"], "certified");
    } else {
        assert_eq!(package.item(0)["replay"]["reproduced"], true);
    }
}

fn check_two_model_atoms_and_certificate(ws: &Workspace, bytes: &[u8], holds: bool) {
    use filament_exact::{EffectiveId, ValueType};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_analyze::model_check::{check_hyper, HyperCheckRequest};
    use fsl_eval::hyper::{CheckedHyperLetters, CheckedStepMatch, HyperLetters, ParameterBinding};
    use fsl_eval::model_subject::ModelSubject;
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelCheckInput, ModelSimState, ModelSimulationRequest, ModelSystem,
        PackageModelInput,
    };
    use fsl_eval::simulation::{StateKeySet, SubjectSystem, TransitionSystem};
    use fsl_package::{AnalysisView, BarePackage, BareSupply, ReadEqualityRows, ReadIdentityRows};
    use fsl_replay::{
        check_package_hyper_closure, HyperOutcome, ModelCheckLimits, PackageHyperClosureRequest,
        ProductClosure, ProductClosureCheck,
    };
    use fsl_replay_base::test_support::{fixture_origin, FixtureCheckedCopy};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::observation::ObservationLimits;

    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let compiled = fsl_command::checked_handoff::compile(&ws.path(HANDOFF))
        .expect("source oracle before deletion");
    let source = compiled.checked();
    let source_clause = &source.checked().hyper_clauses()[0];
    let source_evaluator_clause = source_clause;
    let models = [
        std::fs::read(ws.path("model.json")).expect("model"),
        std::fs::read(ws.path("other.json")).expect("other model"),
    ];
    let packages = fsl_model_intake::package_input(
        models.iter().map(Vec::as_slice),
        root.bounds(),
        exec.builder(),
    )
    .expect("models admit");
    let snapshot = std::fs::read(ws.path("snapshot-0.json")).expect("initial snapshot");
    let snapshots = [(
        fsl_semantics::model::observation::document_reference(&snapshot)
            .expect("snapshot identity"),
        snapshot,
    )]
    .into_iter()
    .collect();
    let limits = fsl_package::V2ReadLimits::bounded(1 << 24);
    let admitted = fsl_package::admit_checked_package(bytes, &packages, limits).expect("package");
    let witness_bounds =
        filament_exact::Bounds::new(limits.value_limits(), filament_exact::Cancel::new());
    let witness_storage =
        filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, limits.storage);
    let identities = ReadIdentityRows::read(
        &std::fs::read(ws.path(&format!("{HANDOFF}/identities.json"))).expect("identity rows"),
        &admitted,
        &witness_bounds,
        &witness_storage,
    )
    .expect("identity join");
    let equality = std::fs::read(ws.path(&format!("{HANDOFF}/equality.json")))
        .ok()
        .map(|bytes| {
            ReadEqualityRows::read(&bytes, &admitted, root.bounds(), exec.builder())
                .expect("equality join")
        });
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: equality.as_ref(),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("supply joins");
    let row = bare.claim_name("Same").expect("claim name");
    let occurrence = OccurrenceKey::new(
        bare.node_key(&row.declaration, root.bounds(), exec.builder())
            .expect("bounded claim key")
            .expect("claim key"),
        fixture_origin("claim", row.occurrence.ordinal),
    );
    let selection = fsl_analyze::analyze::document::SubjectSelection::default_over(&snapshots);
    let binding = selection.binding(&packages, &snapshots);
    let input = PackageModelInput::of_bounded(
        &bare,
        &packages,
        ModelNormalizationLimits::default(),
        root.bounds(),
        exec.builder(),
    )
    .expect("package input");
    let (package_source_clause, package_metadata) = input
        .hyper_clause_with_source(&occurrence, 10_000, root.bounds(), exec.builder())
        .expect("checked package form");
    let clause = &package_source_clause;
    let simulation = ModelSimulationRequest {
        input: input.input(),
        packages: &packages,
        snapshots: &snapshots,
        initial: binding.initial,
        universes: binding.universes,
        limits: fsl_eval::simulation::model::SubjectRunLimits {
            normalization: ModelNormalizationLimits::default(),
            observation: ObservationLimits::default(),
            expansion: ExpansionLimits {
                max_candidates: 1_000_000,
            },
            emit: fsl_package::EmitLimits::fixture(),
        },
    };
    let mut source_simulation = simulation.clone();
    source_simulation.input = ModelCheckInput::source(source);
    let package_systems: Vec<_> = clause
        .identity()
        .aliases()
        .iter()
        .map(|alias| {
            ModelSystem::for_hyper_alias_with_package_models(
                simulation.clone(),
                clause,
                alias.as_str(),
                package_metadata
                    .subject_models()
                    .expect("package hyper clause has authenticated subject models"),
                &mut exec,
            )
            .expect("package scoped model")
        })
        .collect();
    let source_systems: Vec<_> = source_clause
        .identity()
        .aliases()
        .iter()
        .map(|alias| {
            ModelSystem::for_hyper_alias(
                source_simulation.clone(),
                source_evaluator_clause,
                alias.as_str(),
                &mut exec,
            )
            .expect("source scoped model")
        })
        .collect();
    assert_eq!(package_systems.len(), 2);
    assert_eq!(package_systems[0].model(), Some("test/vault"));
    assert_eq!(package_systems[1].model(), Some("test/vault-other"));
    for (actual, expected) in package_systems.iter().zip(&source_systems) {
        assert_eq!(
            actual.model(),
            expected.model(),
            "every alias has its own model"
        );
    }
    // Every route builds a model that already stores the population domains it
    // reads: the package input, the package system over it, and the source
    // system over the checked graph's own types or over a copy of them. A
    // model built without them would read none.
    let copied_types = source
        .checked()
        .scope()
        .types()
        .checked_copy(root.bounds(), exec.builder())
        .expect("bounded type environment copy");
    let mut copied_simulation = source_simulation.clone();
    copied_simulation.input.types = &copied_types;
    let copied_system =
        ModelSystem::new(copied_simulation, &mut exec).expect("source system over copied types");
    for parameter in package_source_clause.parameters() {
        let object = parameter.object();
        let stored = input
            .refinement_model()
            .overlapping_populations(object, root.bounds(), exec.builder())
            .expect("bounded population overlap");
        assert_eq!(stored.len(), 1, "{}", parameter.name());
        let covering = Ok(Some(stored[0].clone()));
        for (route, models) in [
            (
                "package",
                package_systems
                    .iter()
                    .map(ModelSystem::reference_model)
                    .collect::<Vec<_>>(),
            ),
            (
                "source",
                source_systems
                    .iter()
                    .map(ModelSystem::reference_model)
                    .collect(),
            ),
            ("source-copied-types", vec![copied_system.reference_model()]),
        ] {
            let mut reading = 0;
            for model in models {
                // A system over one of the two models holds no domain of the
                // other model's types.
                let domains = model
                    .overlapping_populations(object, root.bounds(), exec.builder())
                    .expect("bounded population overlap");
                if domains.is_empty() {
                    continue;
                }
                assert_eq!(domains, stored, "{route} {}", parameter.name());
                assert_eq!(
                    model
                        .covering_population(object, root.bounds(), exec.builder())
                        .expect("bounded population coverage"),
                    covering,
                    "{route} {}",
                    parameter.name()
                );
                reading += 1;
            }
            assert!(reading >= 1, "{route} {}", parameter.name());
        }
    }
    let mut instance = Vec::new();
    for parameter in package_source_clause.parameters() {
        let slot = clause
            .identity()
            .aliases()
            .iter()
            .position(|alias| alias == parameter.alias())
            .expect("parameter alias");
        let object = parameter.object();
        let owner = object
            .checked_owner_effective_type(root.bounds(), exec.builder())
            .expect("bounded parameter owner");
        let object = EffectiveId::construct(
            owner.as_ref(),
            object.original().clone(),
            root.bounds(),
            exec.builder(),
        )
        .expect("bounded parameter identity");
        let binding = package_systems[slot]
            .instances(&ValueType::Reference(object), root.bounds(), exec.builder())
            .expect("parameter universe")
            .into_iter()
            .next()
            .expect("one Vault");
        instance.push(ParameterBinding {
            parameter: parameter.name().to_owned(),
            instance: binding,
        });
    }
    let letters =
        CheckedHyperLetters::for_evaluator(&bare, clause, package_systems.iter().collect(), &exec)
            .expect("package letters");
    let source_letters = CheckedHyperLetters::new(
        source,
        source_evaluator_clause,
        source_systems.iter().collect(),
        &exec,
    )
    .expect("source letters");
    let mut reachable: Vec<Vec<ModelSimState>> = Vec::new();
    for system in &package_systems {
        let initial = system
            .try_initial(&mut exec)
            .expect("the fixture native initial domain constructs")
            .into_iter()
            .next()
            .expect("initial Vault");
        let initial_key = system
            .canonical_state_key(&initial, &exec)
            .expect("initial key");
        let mut seen = StateKeySet::default();
        seen.insert(initial_key);
        let mut states = vec![initial];
        let mut cursor = 0;
        while let Some(state) = states.get(cursor).cloned() {
            for (_, next) in system
                .relation_successors(&state, &mut exec)
                .expect("reachable successors")
                .successors
            {
                if seen.insert(system.canonical_state_key(&next, &exec).expect("state key")) {
                    assert!(
                        states.len() < 2,
                        "the fixture has two reachable public values"
                    );
                    states.push(next);
                }
            }
            cursor += 1;
        }
        assert_eq!(states.len(), 2);
        reachable.push(states);
    }
    let mut readings = 0;
    for left in &reachable[0] {
        for right in &reachable[1] {
            for (index, formula) in package_source_clause.formula().nodes().iter().enumerate() {
                if !matches!(
                    formula,
                    filament_checked::model::temporal::FormulaNode::Holds
                ) {
                    continue;
                }
                let atom =
                    filament_checked::model::temporal::FormulaNodeId::from_arena_index(index);
                assert_eq!(
                    letters
                        .atom(atom, &instance, &[left, right], &mut exec)
                        .expect("package atom"),
                    source_letters
                        .atom(atom, &instance, &[left, right], &mut exec)
                        .expect("source atom")
                );
                readings += 1;
            }
        }
    }
    assert!(readings >= 4);
    if !holds {
        return;
    }
    let subjects: Vec<_> = clause
        .identity()
        .aliases()
        .iter()
        .map(|_| ModelSubject {
            simulation: simulation.clone(),
            proof_bounds: Vec::new(),
        })
        .collect();
    let originals = PackageHyperClosureRequest {
        subject: fsl_replay::CheckedProductSubject {
            subjects: subjects
                .iter()
                .map(|subject| {
                    fsl_replay::checked_subject(
                        &subject.simulation,
                        subject
                            .proof_bounds
                            .iter()
                            .map(FixtureCheckedCopy::fixture_copy)
                            .collect(),
                    )
                    .expect("native package subject")
                })
                .collect(),
            claim: occurrence.clone(),
            position_limit: 10_000,
        },
    };
    let (independently_read, _) = input
        .hyper_clause_with_source(&occurrence, 10_000, root.bounds(), exec.builder())
        .expect("independently rebuilt model roots");
    // The independent rebuild holds the same parameters, and the model it
    // binds from stores the one population of each parameter's own model that
    // overlaps its type.
    assert_eq!(
        independently_read.parameters(),
        package_source_clause.parameters()
    );
    for parameter in independently_read.parameters() {
        assert_eq!(
            input
                .refinement_model()
                .overlapping_populations(parameter.object(), root.bounds(), exec.builder())
                .expect("bounded population overlap")
                .len(),
            1,
            "{}",
            parameter.name()
        );
    }
    let matcher = CheckedStepMatch::for_evaluator(&bare, clause);
    let outcome = check_hyper(
        HyperCheckRequest {
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            clause: &package_source_clause,
            evaluator_clause: clause,
            subjects: subjects
                .iter()
                .map(|subject| ModelSubject {
                    simulation: subject.simulation.clone(),
                    proof_bounds: subject
                        .proof_bounds
                        .iter()
                        .map(FixtureCheckedCopy::fixture_copy)
                        .collect(),
                })
                .collect(),
            letters: &letters,
            matcher: &matcher,
            limits: ModelCheckLimits::default(),
            max_depth: None,
            reductions: fsl_route::reductions::Reductions::default(),
            retained: None,
        },
        &mut exec,
    )
    .expect("two-model product");
    let certificates = match outcome {
        HyperOutcome::Holds { certificates, .. }
        | HyperOutcome::HoldsReduced { certificates, .. } => certificates,
        outcome => panic!("holding two-model product: {outcome:?}"),
    };
    assert!(!certificates.is_empty());
    for certificate in certificates {
        assert!(matches!(
            check_package_hyper_closure(
                &originals,
                &certificate,
                &ModelCheckLimits::default(),
                &mut exec
            )
            .expect("independent certificate check"),
            ProductClosureCheck::Accepted
        ));
        let mut tampered = certificate;
        let ProductClosure::Product(states) = &mut tampered.closure else {
            panic!("product closure");
        };
        assert!(!states.is_empty());
        states.remove(0);
        assert!(matches!(
            check_package_hyper_closure(
                &originals,
                &tampered,
                &ModelCheckLimits::default(),
                &mut exec
            ),
            Ok(ProductClosureCheck::Rejected(_))
        ));
    }
}

#[trace(
    "FR-940-AC-17",
    "FR-940-AC-18",
    "FR-176-AC-1",
    "FR-163-AC-1",
    "FR-172-AC-10",
    "FR-173-AC-6"
)]
#[test]
fn two_model_package_hyper_proof_matches_source_without_source() {
    two_model_parity(true);
}

#[trace(
    "FR-940-AC-17",
    "FR-940-AC-18",
    "FR-176-AC-2",
    "FR-183-AC-1",
    "FR-173-AC-6"
)]
#[test]
fn two_model_package_hyper_refutation_replays_without_source() {
    two_model_parity(false);
}

/// A population belonging to neither selected model cannot disappear while
/// projecting a hyper subject. The universe stays clean so snapshot admission
/// must inspect the foreign population in the original initial bytes.
#[trace("FR-940-AC-17", "FR-179-AC-1", "FR-106-AC-3")]
#[test]
fn two_model_hyper_foreign_population_is_refused() {
    for foreign in ["ix://outside/vaults", "ix://test/vault/not-declared"] {
        let declaration = "hyper Same using inf over behaviours (v: V::Vault, w: N::Vault) \
            forall trace a of V forall trace b of N { always holds(v.h @ a = w.h @ b) }";
        let (unit, model, other, snapshot) =
            crate::hyper_world::two_model_request_files((1, 0), declaration);
        let ws = Workspace::new("package-hyper-two-model-foreign");
        ws.write("other.json", &other);
        let mut models = request_members(None)["models"].clone();
        models.as_array_mut().expect("models").push(json!({
            "format": "semantic-ir/2.0.0", "source": {"file": "other.json",
                "authority": "test", "identity": "vault-other-model", "document": "VaultOther",
                "formal_revision": 1}
        }));
        let path = request_over(
            &ws,
            &unit,
            &model,
            std::slice::from_ref(&snapshot),
            json!({"models": models, "items": [{"claim": "Same"}]}),
        );
        let mut request: Value =
            serde_json::from_slice(&std::fs::read(path).expect("request bytes"))
                .expect("request JSON");
        let mut initial: Value = serde_json::from_slice(&snapshot).expect("snapshot JSON");
        let mut universe = initial.clone();
        universe["identity"]["identity"] = json!("scope-universe");
        ws.write("scope-universe.json", universe.to_string().as_bytes());
        let mut extra = initial["populations"][0].clone();
        extra["population"] = json!(foreign);
        initial["populations"]
            .as_array_mut()
            .expect("populations")
            .push(extra);
        ws.write("snapshot-0.json", initial.to_string().as_bytes());
        request["request"]["documents"]
            .as_array_mut()
            .expect("documents")
            .push(json!({"file": "scope-universe.json"}));
        request["request"]["subject"] = json!({
            "initial_states": [{"authority": "test", "identity": "s0"}],
            "universes": [{"authority": "test", "identity": "scope-universe"}],
            "proof_bounds": []
        });
        let (members, _) = package_selection(&ws, &request["request"]);
        let source = analyze(&ws.write("foreign-source.json", request.to_string().as_bytes()));
        ws.write("program.fsl", b"not a native unit");
        std::fs::remove_dir_all(ws.path(&format!("{HANDOFF}/sources")))
            .expect("remove retained sources");
        let package = analyze(
            &ws.write(
                "foreign-package.json",
                json!({"format": "native-analyze/1", "request": members})
                    .to_string()
                    .as_bytes(),
            ),
        );
        for run in [&source, &package] {
            let document = run.document();
            assert_eq!(document["category"], "refusal", "{document}");
            let diagnostics: Vec<_> = document["diagnostics"]
                .as_array()
                .expect("diagnostics")
                .iter()
                .chain(
                    document["items"]
                        .as_array()
                        .expect("items")
                        .iter()
                        .filter_map(|item| item["record"].get("diagnostic")),
                )
                .collect();
            assert_eq!(diagnostics.len(), 1, "{document}");
            assert_eq!(
                diagnostics[0]["code"], "invalid_runtime_input",
                "{document}"
            );
            assert_eq!(diagnostics[0]["cause"], "wrong-role-mapping", "{document}");
            let detail = diagnostics[0]
                .get("detail")
                .or_else(|| diagnostics[0].get("details"))
                .expect("native refusal details");
            assert_eq!(detail["population"], foreign, "{document}");
        }
    }
}
