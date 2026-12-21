// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native identity joins for synthesis and selected model types.

use std::collections::BTreeMap;
use std::path::Path;

use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass};
use fsl_command::command::{self, RequestOverrides, RunRequest};
use fsl_foundation::{Setting, SourceIdentity};
use fsl_package::{BarePackage, BareSupply, Emission, NativeJoinFailure, V2ReadLimits};
use fsl_replay_base::test_support::FixtureContext;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const NAME: &str = "test:route-limits";
const PICK: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    type Digit = Int[0, 9];\n\
    synthesis Pick using v grammar Digit domain Digit satisfies { Pick * Pick = 49 };\n";

#[path = "../../../fsl-semantics/tests/support/variant_fields.rs"]
mod variant_model_fixture;

fn run_under(request: &Path, bound: u64) -> Result<command::RunResult, Box<command::RunError>> {
    let limits = BTreeMap::from([(Setting::I2NativeJoinStorage, bound)]);
    command::run(&RunRequest {
        overrides: RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..RunRequest::new(request, &crate::negotiation::Fr290)
    })
}

/// Fund the strict read and source witness construction separately so a
/// storage stop comes from the final supply join.
fn supply(emission: &Emission, limits: V2ReadLimits, bound: u64) -> Result<(), NativeJoinFailure> {
    let context = FixtureContext::new();
    let mut budget = limits
        .native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        .with_execution(context.bounds(), context.storage());
    let evidence = fsl_package::checked_package_evidence(&Default::default(), &BTreeMap::new())
        .expect("no dependencies");
    let bytes = emission.package().bytes();
    let admitted = fsl_package::admit_checked_package_with_catalog(
        bytes,
        &evidence,
        &Default::default(),
        limits,
        &mut budget,
    )
    .expect("the checked package admits");
    let identities =
        fsl_package::identity_rows(emission, &admitted, context.bounds(), context.storage())
            .expect("identity rows");
    let equality =
        fsl_package::equality_witness(emission, &admitted, context.bounds(), context.storage())
            .expect("equality rows");
    let storage = StorageBudget::new(StorageClass::Workspace, bound);
    let mut supply = limits
        .native_join_budget(fsl_replay_base::test_support::fixture_bounds())
        .with_execution(context.bounds(), &storage);
    BarePackage::new(&admitted)
        .with_canonical_bytes(bytes)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut supply,
        )
        .map(|_| ())
}

#[trace("FR-255-AC-66")]
#[test]
fn synthesis_runs_when_its_native_supply_fits_live_storage() {
    let directory = tempfile::tempdir().unwrap();
    let unit = directory.path().join("unit.native");
    std::fs::write(&unit, PICK).unwrap();
    let request = directory.path().join("run.json");
    let source = json!({"file": "unit.native", "authority": "agent-ix", "identity": NAME,
        "document": "RouteLimits", "formal_revision": 1});
    let body = json!({"format": "native-run/1", "request": {
        "models": [], "program": {"source": source}, "synthesis": {"declaration": "Pick"}
    }});
    std::fs::write(&request, body.to_string()).unwrap();

    let context = FixtureContext::new();
    let compiled = fsl_replay::compile_package(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new("agent-ix", NAME),
                package_name: NAME.to_owned(),
                path: unit.to_str().unwrap(),
                bytes: PICK.as_bytes(),
            },
            &Default::default(),
            &Default::default(),
            Default::default(),
            Default::default(),
        ),
        &context.exec(),
    )
    .expect("Pick compiles");
    let limits = fsl_replay::spine::SpineLimits::default().imports;
    let emission = compiled.emission();
    supply(emission, limits, limits.storage).expect("the bounded supply joins");
    let short = supply(emission, limits, 0).expect_err("storage is required to join the supply");
    assert!(
        matches!(
            short.stop(),
            Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                bound: 0,
                ..
            }))
        ),
        "{short:?}"
    );

    let result = run_under(&request, limits.storage).expect("the bounded synthesis runs");
    assert_eq!(result.exit_code, 0);
    assert_eq!(result.value.as_value()["synthesis"]["status"], "candidate");
}

#[test]
fn tuple_and_union_member_types_project_under_bounded_storage() {
    use fsl_semantics::model::intake::meaning;

    fn model_document() -> Vec<u8> {
        let mut shape = variant_model_fixture::variant_type("Shape", &["Empty", "Count"]);
        assert_eq!(variant_model_fixture::PACKAGE, "test/orders");
        shape["variants"][1]["payloadType"] = json!("ix://filament/native/Integer");
        let package = variant_model_fixture::package(vec![shape], false);
        let pair = json!({
            "identity": variant_model_fixture::id("Pair"),
            "displayName": "Pair",
            "kind": {"module": "test/business", "name": "tuple"},
            "roles": [],
            "origin": {"generated": {
                "generatorIdentity": variant_model_fixture::id("Pair"),
                "generatorVersion": "1.0.0",
                "inputIdentities": [variant_model_fixture::id("Pair")]
            }},
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "positions": [
                {
                    "identity": variant_model_fixture::id("Pair/p0"),
                    "typeRef": "ix://filament/native/Boolean",
                    "origin": {"generated": {
                        "generatorIdentity": variant_model_fixture::id("Pair/p0"),
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [variant_model_fixture::id("Pair/p0")]
                    }}
                },
                {
                    "identity": variant_model_fixture::id("Pair/p1"),
                    "typeRef": "ix://filament/native/Integer",
                    "origin": {"generated": {
                        "generatorIdentity": variant_model_fixture::id("Pair/p1"),
                        "generatorVersion": "1.0.0",
                        "inputIdentities": [variant_model_fixture::id("Pair/p1")]
                    }}
                }
            ]
        });
        let mut package = package;
        package["types"].as_array_mut().unwrap().push(pair);
        package["constructs"].as_array_mut().unwrap().push(json!({
            "kind": {"module": "test/business", "name": "tuple"},
            "moduleVersion": "1.0.0",
            "construct": {
                "identity": "none", "shape": "tuple",
                "members": {"positions": "required"},
                "meaning": meaning::TUPLE_VALUE_TYPE
            }
        }));
        serde_json::to_vec(&package).expect("the model fixture serializes")
    }

    fn joined(
        emission: &Emission,
        model: &[u8],
        limits: V2ReadLimits,
    ) -> Result<(), NativeJoinFailure> {
        let context = FixtureContext::new();
        let mut budget = limits
            .native_join_budget(fsl_replay_base::test_support::fixture_bounds())
            .with_execution(context.bounds(), context.storage());
        let mut evidence = emission.evidence().clone();
        evidence
            .insert_domain_package_document("test/orders", model)
            .expect("the selected domain model is reader evidence");
        let bytes = emission.package().bytes();
        let admitted = fsl_package::admit_checked_package_with_catalog(
            bytes,
            &evidence,
            &Default::default(),
            limits,
            &mut budget,
        )
        .expect("the checked package admits");
        let identities =
            fsl_package::identity_rows(emission, &admitted, context.bounds(), context.storage())
                .expect("tuple and union identity rows");
        assert_eq!(identities.model_tuples().len(), 1);
        assert_eq!(identities.model_unions().len(), 1);
        assert_eq!(identities.model_unions()[0].cases.len(), 2);
        let equality =
            fsl_package::equality_witness(emission, &admitted, context.bounds(), context.storage())
                .expect("equality rows");
        let bare = BarePackage::new(&admitted)
            .with_canonical_bytes(bytes)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut budget,
            )?;
        let union_node = identities.model_unions()[0].structural_node.clone();
        assert!(
            bare.exact_type_projections()
                .values()
                .any(|projection| match projection {
                    Ok(projection) => projection.type_node() == &union_node,
                    Err(refusal) => {
                        assert!(
                            refusal.stop.is_none(),
                            "type projection stopped: {refusal:?}"
                        );
                        false
                    }
                }),
            "the selected Shape node resolves through project_exact_type"
        );
        let selected = identities
            .selected(&admitted, &mut budget)
            .expect("model tuple and union identities join");
        let declarations = admitted
            .project_selected_type_declarations(
                &selected,
                identities.model_tuples(),
                &[],
                &mut budget,
            )
            .expect("the selected model tuple and union members project");
        let [pair] = declarations.tuples() else {
            panic!("one selected model tuple projects");
        };
        assert_eq!(pair.original_identity(), "ix://test/orders/Pair");
        assert_eq!(
            pair.positions(),
            [
                filament_exact::ValueType::Boolean,
                filament_exact::ValueType::Integer
            ]
        );
        let [shape] = declarations.unions() else {
            panic!("one selected model union projects");
        };
        let count = shape
            .cases
            .iter()
            .find(|case| case.name.as_ref() == "Count")
            .expect("the selected Shape retains its payload case");
        assert!(matches!(
            &count.payload,
            filament_contract_model::SelectedModelUnionPayload::Data { original_type, .. }
                if original_type.as_ref() == &filament_exact::ValueType::Integer
        ));
        let empty = StorageBudget::new(StorageClass::Workspace, 0);
        let mut short = limits
            .native_join_budget(fsl_replay_base::test_support::fixture_bounds())
            .with_execution(context.bounds(), &empty);
        let refusal = admitted
            .project_selected_type_declarations(
                &selected,
                identities.model_tuples(),
                &[],
                &mut short,
            )
            .expect_err("selected member projection cannot allocate with no storage");
        assert!(
            matches!(
                refusal.stop.as_ref(),
                Some(Stop::Physical(PhysicalStop::WorkspaceLimit {
                    bound: 0,
                    ..
                }))
            ),
            "{refusal:?}"
        );
        Ok(())
    }

    let model = model_document();
    let packages = crate::fixture_package_input([model.as_slice()])
        .expect("tuple and union domain declarations are admitted");
    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        model M = \"test/orders\";\n\
        function keepPair using v(x: M::Pair): M::Pair pure { x }\n\
        function keepShape using v(x: M::Shape): M::Shape pure { x }\n";
    let context = FixtureContext::new();
    let compiled = fsl_replay::compile_package(
        fsl_replay::CompileRequest::new(
            fsl_replay::CompileUnit {
                source: SourceIdentity::new("agent-ix", "test:member-types"),
                package_name: "test:member-types".to_owned(),
                path: "member-types.native",
                bytes: UNIT.as_bytes(),
            },
            &packages,
            &Default::default(),
            Default::default(),
            Default::default(),
        ),
        &context.exec(),
    )
    .expect("source selecting the model tuple and union compiles");
    let emission = compiled.emission();
    let limits = fsl_replay::spine::SpineLimits::default().imports;
    joined(emission, &model, limits).expect("member types project under the retained storage");
}
