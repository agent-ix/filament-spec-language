// SPDX-License-Identifier: AGPL-3.0-or-later
//! A genuine native Text admission during the original finite FIRST product.

use super::*;
use crate::simulation::model::{ModelCheckInput, PackageModelInput};
use filament_exact::{LimitKind, StorageBudget, StorageClass};
use fsl_package::{BarePackage, BareSupply, V2ReadLimits};

fn with_text_product(mut run: impl FnMut(&str, ModelSystem<'_>)) {
    let mut document: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../../examples/config-version/model.semantic-ir.json"
    ))
    .expect("original config-version model");
    let text_model: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../../../../examples/checked-handoff/model.semantic-ir.json"
    ))
    .expect("original bounded Text declaration recipe");
    let text = text_model["types"]
        .as_array()
        .expect("types")
        .iter()
        .find(|row| row["identity"] == "ix://agent-ix/checked-handoff/ObjectId")
        .expect("original scalar Text type");
    let mut text: serde_json::Value = serde_json::from_str(
        &serde_json::to_string(text)
            .expect("fixture declaration")
            .replace(
                "ix://agent-ix/checked-handoff/ObjectId",
                "ix://example/config-version/Label",
            ),
    )
    .expect("authored declaration with independent fixture identity");
    for constraint in text["constraints"]
        .as_array_mut()
        .expect("native constraints")
    {
        match constraint["keyword"].as_str().expect("keyword") {
            "minLength" | "maxLength" => constraint["operands"]["value"] = serde_json::json!(1),
            "format" => {
                constraint["operands"]["name"] = serde_json::json!("text-profile:unicode-scalars")
            }
            _ => panic!("the original bounded Text recipe has only its native constraints"),
        }
    }
    let types = document["types"]
        .as_array_mut()
        .expect("actual model declarations");
    let object = types
        .iter_mut()
        .find(|row| row["identity"] == "ix://example/config-version/ConfigVersion")
        .expect("actual object");
    object["fields"].as_array_mut().expect("native fields").push(serde_json::json!({
        "identity":"ix://example/config-version/ConfigVersion/label", "name":"label",
        "typeRef":"ix://example/config-version/Label", "presence":"required", "nullable":false,
        "defaultKind":"none", "multiplicity":{"lower":1,"upper":1,"ordered":false,"unique":false},
        "origin":{"generated":{"generatorIdentity":"ix://example/config-version/ConfigVersion/label",
            "generatorVersion":"1.0.0", "inputIdentities":["ix://example/config-version/ConfigVersion/label"]}}
    }));
    let construct = text_model["constructs"]
        .as_array()
        .expect("original construct recipes")
        .iter()
        .find(|row| row["kind"] == text["kind"])
        .expect("the copied Text type's authentic construct recipe")
        .clone();
    types.push(text);
    let constructs = document["constructs"]
        .as_array_mut()
        .expect("actual construct declarations");
    if !constructs.iter().any(|row| row == &construct) {
        constructs.push(construct);
    }
    let bytes = serde_json::to_vec(&document).expect("authored native model document");
    let packages =
        crate::simulation::protocol::history::test_kit::package_input([bytes.as_slice()])
            .expect("native model intake");
    super::super::source_tests::with_source(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
protocol Flow using p over (input: Boolean) on origin {
 role Observer on M::ConfigVersion;
 run sequence Main { check Ready using v { true }; }
 finish End as (finished: Boolean) { true };
}
"#,
        &packages,
        |source, _| {
            let snapshots = BTreeMap::new();
            let request = ModelSimulationRequest {
                input: ModelCheckInput::source(source),
                packages: &packages,
                snapshots: &snapshots,
                initial: Vec::new(),
                universes: vec![PopulationUniverse {
                    population: filament_checked::key::DeclarationKey {
                        package: "example/config-version".to_owned(),
                        node: "ix://example/config-version/config_history".to_owned(),
                    },
                    keys: vec!["c1".to_owned()],
                }],
                limits: crate::simulation::model::SubjectRunLimits {
                    normalization: ModelNormalizationLimits::default(),
                    observation: ObservationLimits::default(),
                    expansion: ExpansionLimits {
                        max_candidates: 10_000,
                    },
                    emit: fsl_package::EmitLimits::fixture(),
                },
            };
            run(
                "source",
                ModelSystem::new_for_initial_domain(
                    request.clone(),
                    &mut crate::simulation::test_route::root(
                        &crate::simulation::test_route::bounds(),
                    ),
                )
                .expect("original finite product"),
            );
            let read = fsl_package::read_evaluation_package(
                source,
                fsl_semantics::library::LibraryName::new(source.checked().package_name())
                    .expect("library"),
                &packages,
                V2ReadLimits::fixture(),
                fsl_package::EmitLimits::fixture(),
            )
            .expect("checked package emits and strictly reads");
            let input_bounds = crate::simulation::test_route::bounds();
            let input_storage = StorageBudget::new(
                StorageClass::Builder,
                crate::simulation::test_route::storage().builder_bytes,
            );
            let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
                .execution_resources(&filament_exact::Cancel::new());
            let identities = fsl_package::identity_rows(
                read.emission(),
                read.admitted(),
                &witness_bounds,
                &witness_storage,
            )
            .expect("original identities");
            let equality = fsl_package::equality_witness(
                read.emission(),
                read.admitted(),
                &witness_bounds,
                &witness_storage,
            )
            .expect("original equality witness");
            let bare = BarePackage::new(read.admitted())
                .with_supply(
                    BareSupply {
                        identities: &identities,
                        equality: Some(&equality),
                    },
                    &witness_bounds,
                    &witness_storage,
                )
                .expect("strict Bare supply");
            let input = PackageModelInput::of_bounded(
                &bare,
                &packages,
                ModelNormalizationLimits::default(),
                &input_bounds,
                &input_storage,
            )
            .expect("original Bare model context");
            let mut request = request;
            request.input = input.input();
            run(
                "bare",
                ModelSystem::new_for_initial_domain(
                    request,
                    &mut crate::simulation::test_route::root(
                        &crate::simulation::test_route::bounds(),
                    ),
                )
                .expect("original Bare finite product"),
            );
        },
    );
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_first_text_scalar_stop_moves_before_the_model_is_dropped() {
    with_text_product(|route, model| {
        // Native minLength1 forces the first ordinary product to admit a
        // nonempty Text. No private stage/domain/value or error is installed.
        let ordinary = model
            .generated_initial()
            .pull(&crate::simulation::test_route::root(
                &crate::simulation::test_route::bounds(),
            ))
            .expect("original nonempty finite product")
            .expect("fixture native state generation succeeds");
        assert!(ordinary.state().populations.values().flat_map(|rows| rows.values())
            .flat_map(|object| object.fields.values()).any(|value| matches!(&**value, filament_exact::Value::Text(text) if !text.payload().as_str().is_empty())));
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(
            100_000_000,
            filament_exact::ValueLimits {
                text_input_bytes: 0,
                ..LIMITS
            },
            &request,
        );
        let mut model = model.for_diagnostics(
            &owner,
            ExpansionLimits {
                max_candidates: 10_000,
            },
        );
        let mut producers = Producers::new(&owner);
        let result =
            super::super::native::prepare_precheck_observation(&mut model, &mut producers, SESSION);
        let prefix = owner.usage();
        assert!(
            model.prepared_precheck_state().is_none(),
            "a native failed FIRST is not published as exhaustion"
        );
        assert!(
            model.take_diagnostic_stop().is_none(),
            "the actual model-owned cause was moved before its owner can drop"
        );
        drop(model);
        owner.cancel(CancelCause::Deadline);
        assert_eq!(owner.usage(), prefix);
        // The stop is the diagnostic owner's own, moved unchanged out of the
        // failed construction rather than wrapped in an evaluation.
        let Err(super::super::native::Stop::Projection(
            super::super::admission::ProjectionStop::Owned(
                fsl_foundation::budget::BudgetStop::Kernel(filament_exact::Stop::ValueLimit {
                    limit,
                    bound,
                    ..
                }),
            ),
        )) = result
        else {
            panic!("{route}: the owner's Text limit stop is preserved: {result:?}");
        };
        assert_eq!(limit, LimitKind::TextInputBytes);
        assert_eq!(bound, 0);
        assert_eq!(request.tripped(), None);
    });
}
