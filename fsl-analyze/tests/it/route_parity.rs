// SPDX-License-Identifier: AGPL-3.0-or-later
//! The two intakes of one compiled unit feed the same model engine.

use crate::counter::{self, CounterStarts, CONTRACT, UNLIMITED};
use crate::shared_world::ModelDocuments;
use fsl_eval::simulation::model::{ModelCheckInput, ModelSystem, PackageModelInput};
use fsl_eval::simulation::TransitionSystem;
use fsl_package::{
    AnalysisView, BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits,
};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use serde_json::json;

fn with_package(
    source: &CheckedPackage,
    documents: &ModelDocuments,
    run: impl FnOnce(&BarePackage<'_>),
) {
    let emission = fsl_package::emit(
        source,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("the one compiled source emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &documents.packages,
        V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits its bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("original identity rows");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        &mut V2ReadLimits::fixture().native_join_budget(),
    )
    .expect("original equality witness");
    let package = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("the original supply admits");
    run(&package);
}

#[trace("FR-940-AC-6", "FR-940-AC-68")]
#[test]
fn both_builders_reach_the_same_operation_identity_and_location() {
    let document = counter::document(false);
    let (source, _) = counter::package_with_clauses(&document, CONTRACT, &[]);
    let mut documents = ModelDocuments::new(document);
    let start = documents.start("start", &[("c", 0)]);
    let subject = counter::subject(&source, &documents, vec![start], &["c"], UNLIMITED);
    with_package(&source, &documents, |package| {
        let owned = PackageModelInput::of(
            package,
            &documents.packages,
            ModelNormalizationLimits::default(),
        )
        .expect("the package builder reads the same unit");
        let source_input = ModelCheckInput::source(&source);
        let package_input = owned.input();
        assert_eq!(source_input.operations, package_input.operations);
        assert_eq!(source_input.state_clauses, package_input.state_clauses);
        let location = source_input.evaluator.state_clause_location("Inc");
        assert!(
            location.is_some(),
            "the source operation has a real location"
        );
        assert_eq!(
            location,
            package_input.evaluator.state_clause_location("Inc")
        );
        let mut request = subject.simulation.clone();
        request.input = package_input;
        let systems = [
            ModelSystem::new(subject.simulation.clone()).expect("source model"),
            ModelSystem::new(request).expect("package model"),
        ];
        let steps = systems.map(|system| {
            let initial = system.try_initial().expect("initial domain");
            assert_eq!(initial.len(), 1);
            let expansion = system.successors(&initial[0]).expect("same engine expands");
            assert_eq!(expansion.successors.len(), 1, "inc moves 0 to 1");
            expansion
                .successors
                .into_iter()
                .map(|(operation, state)| {
                    let key = system
                        .state_key(&state, Default::default())
                        .expect("canonical successor identity")
                        .0;
                    (operation, key)
                })
                .collect::<Vec<_>>()
        });
        assert_eq!(steps[0], steps[1]);
    });
}

#[trace("FR-940-AC-6", "FR-173-AC-6", "FR-940-AC-61")]
#[test]
fn selected_alias_scopes_both_routes_to_one_model_and_rejects_unknown_identity() {
    use crate::hyper_world::{Vault, World};
    use fsl_analyze::model_check::alias_provisions;

    let world = World::with_second_vaults(
        Vault::Secure,
        &[("first", (1, 0))],
        &[("second", (1, 0))],
        "hyper Equal using ep over behaviours (v: V::Vault, w: N::Vault) \
         forall trace a of V forall trace b of N { \
         always [0, 3] holds(v.h @ a = w.h @ b) }",
    );
    let subject = world.subject();
    with_package(&world.package, &world.documents, |package| {
        let owned = PackageModelInput::of(
            package,
            &world.documents.packages,
            ModelNormalizationLimits::default(),
        )
        .expect("both selected model tables read");
        let selected = package.claim_name("Equal").expect("the original claim");
        let occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            package
                .node_key(&selected.declaration)
                .expect("the original claim identity"),
            filament_exact::Origin::new(
                filament_exact::Role::new(selected.occurrence.role.as_wire()),
                selected.occurrence.ordinal,
            ),
        );
        let clause = owned
            .hyper_clause(&occurrence, 100_000)
            .expect("existing hyper view");
        let mut request = subject.simulation.clone();
        request.input = owned.input();
        let source_provisions = alias_provisions(&subject.simulation, &world.extra.clause);
        let package_provisions = alias_provisions(&request, &clause);
        assert_eq!(source_provisions, package_provisions);
        assert_eq!(world.extra.clause.identity().aliases().len(), 2);
        for (index, alias) in world.extra.clause.identity().aliases().iter().enumerate() {
            let identity = match alias.as_str() {
                "V" => "test/vault",
                "N" => "test/vault-other",
                other => panic!("unexpected model alias {other}"),
            };
            let mut source_request = subject.simulation.clone();
            source_request.snapshots = source_provisions[index]
                .as_ref()
                .expect("the alias has its own snapshot provision");
            let mut package_request = request.clone();
            package_request.snapshots = package_provisions[index]
                .as_ref()
                .expect("the package alias has its own snapshot provision");
            let source = ModelSystem::for_alias(source_request, identity)
                .expect("source canonical identity scopes");
            let package = ModelSystem::for_alias(package_request, identity)
                .expect("package canonical identity scopes");
            assert_eq!(source.populations().len(), 1);
            assert_eq!(source.populations()[0].key, package.populations()[0].key);
            assert_eq!(source.populations()[0].key.package, identity);
            assert_eq!(source.input().operations, package.input().operations);
        }
        for request in [subject.simulation.clone(), request] {
            let failure = match ModelSystem::for_alias(request, "test/absent") {
                Ok(_) => panic!("an unselected identity must not broaden to all models"),
                Err(failure) => failure,
            };
            let fsl_semantics::model::observation::AdmissionFailure::Refused(record) = failure
            else {
                panic!("unknown identity must refuse: {failure:?}");
            };
            assert_eq!(record.catalog.cause(), "wrong-role-mapping");
        }
    });
}

fn imported_contract(kind: &str) {
    let mut document: serde_json::Value =
        serde_json::from_slice(&counter::document(false)).expect("Counter model");
    let counter = document["types"]
        .as_array_mut()
        .expect("model types")
        .iter_mut()
        .find(|item| item["identity"] == "ix://test/counter/Counter")
        .expect("Counter owner");
    counter["operations"][0][kind] = json!(["Never"]);
    counter["clauses"] = json!([{
        "identity": "ix://test/counter/Counter/Never", "clauseId": "Never",
        "language": "filament", "text": "false",
        "origin": {"source": {"sourceIdentity": "ix://test/counter/spec",
            "path": "counter.fspec", "startLine": 3, "startColumn": 1}}
    }]);
    let document = serde_json::to_vec(&document).expect("model bytes");
    let (source, _) = counter::package_with_clauses(&document, CONTRACT, &[]);
    assert_eq!(source.checked().operation_clauses().len(), 1);
    let mut documents = ModelDocuments::new(document);
    let start = documents.start("start", &[("c", 0)]);
    let subject = counter::subject(&source, &documents, vec![start], &["c"], UNLIMITED);
    with_package(&source, &documents, |package| {
        let owned = PackageModelInput::of(
            package,
            &documents.packages,
            ModelNormalizationLimits::default(),
        )
        .expect("the package admits the imported contract model");
        let mut request = subject.simulation.clone();
        request.input = owned.input();
        let source = ModelSystem::new(subject.simulation.clone()).expect("source model");
        let package = ModelSystem::new(request).expect("package model");
        let successors = |system: &ModelSystem<'_>| {
            let initial = system.try_initial().expect("initial domain");
            assert_eq!(initial.len(), 1);
            system
                .successors(&initial[0])
                .expect("engine expands")
                .successors
                .len()
        };
        let expected = successors(&source);
        assert_eq!(expected, 0, "the actual imported {kind} is false");
        assert_eq!(
            successors(&package),
            expected,
            "imported {kind} is preserved"
        );
    });
}

#[trace("FR-940-AC-6")]
#[test]
#[ignore = "QSL-4473: imported checked contract bodies need package emission"]
fn imported_requires_are_not_silently_dropped_by_the_package_route() {
    imported_contract("pre");
}

#[trace("FR-940-AC-6")]
#[test]
#[ignore = "QSL-4473: imported checked contract bodies need package emission"]
fn imported_ensures_are_not_silently_dropped_by_the_package_route() {
    imported_contract("post");
}
