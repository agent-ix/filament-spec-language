// SPDX-License-Identifier: AGPL-3.0-or-later
//! A value synthesis uses the same native budget from checked-package
//! admission through the final supply join.

use std::collections::BTreeMap;
use std::path::Path;

use fsl_command::command::{self, RequestOverrides, RunRequest};
use fsl_foundation::{Setting, SourceIdentity};
use fsl_package::{BarePackage, BareSupply, Emission, NativeJoinFailure, V2ReadLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const NAME: &str = "test:route-limits";
const PICK: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    type Digit = Int[0, 9];\n\
    synthesis Pick using v grammar Digit domain Digit satisfies { Pick * Pick = 49 };\n";

#[path = "../../../fsl-semantics/tests/support/variant_fields.rs"]
mod variant_model_fixture;

fn run_under(
    request: &Path,
    setting: Setting,
    bound: u64,
) -> Result<command::RunResult, Box<command::RunError>> {
    let limits = BTreeMap::from([(setting, bound)]);
    command::run(&RunRequest {
        overrides: RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..RunRequest::new(request, &crate::negotiation::Fr290)
    })
}

/// Mirror the synthesis pass up to the point where the command converts
/// the typed supply denial to a clause request error. An earlier refusal
/// must fail the test, even if it names the same setting.
fn supply(emission: &Emission, limits: V2ReadLimits) -> Result<(u64, u64), NativeJoinFailure> {
    let mut budget = limits.native_join_budget();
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
        fsl_package::identity_rows(emission, &admitted, &mut budget).expect("identity rows");
    let equality =
        fsl_package::equality_witness(emission, &admitted, &mut budget).expect("equality rows");
    BarePackage::new(&admitted)
        .with_canonical_bytes(bytes)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )?;
    Ok((budget.consumed().work, budget.consumed().storage))
}

#[trace("FR-255-AC-66")]
#[test]
fn the_callers_i2_limits_bound_the_native_join_budget_of_synthesis() {
    let directory = tempfile::tempdir().unwrap();
    let unit = directory.path().join("unit.native");
    std::fs::write(&unit, PICK).unwrap();
    let request = directory.path().join("run.json");
    let source = json!({"file": "unit.native", "authority": "agent-ix", "identity": NAME,
        "document": "RouteLimits", "formal_revision": 1});
    let body = json!({"format": "native-run/2", "accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [], "program": {"source": source}, "synthesis": {"declaration": "Pick"}
    }});
    std::fs::write(&request, body.to_string()).unwrap();

    let compiled = fsl_replay::compile_package(fsl_replay::CompileRequest::new(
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
    ))
    .expect("Pick compiles");
    let limits = fsl_replay::spine::SpineLimits::default().imports;
    let emission = compiled.emission();
    let (work, storage) = supply(emission, limits).expect("the supply joins");
    for (setting, need) in [
        (Setting::I2WorkUnits, work),
        (Setting::I2NativeJoinStorage, storage),
    ] {
        assert!(need > 0, "{setting:?} must be charged");
        let at = |bound| {
            let mut adjusted = limits;
            if setting == Setting::I2WorkUnits {
                adjusted.work = bound;
            } else {
                adjusted.storage = bound;
            }
            supply(emission, adjusted)
        };
        assert_eq!(at(need).unwrap(), (work, storage));
        let denial = at(need - 1).expect_err("the supply join must refuse");
        let limit = denial.limit().expect("a typed native denial");
        assert_eq!(limit.setting(), setting);
        assert_eq!(limit.configured_bound(), need - 1);
        assert_eq!(limit.actual(), u128::from(need));

        let result = run_under(&request, setting, need).expect("the measured allowance suffices");
        assert_eq!(result.exit_code, 0);
        let document: Value = serde_json::from_str(&result.value.to_string()).unwrap();
        assert_eq!(document["synthesis"]["status"], "candidate");
        let short = run_under(&request, setting, need - 1).expect_err("one below the supply need");
        let command::RunCause::ClauseRequest { member, reason } = &short.cause else {
            panic!("{setting:?}: {:?}", short.cause);
        };
        assert_eq!(member, "synthesis");
        assert!(
            reason.starts_with("/request/synthesis: package admission:"),
            "{reason}"
        );
        let envelope = short.value().expect("a refusal envelope");
        assert_eq!(envelope["code"], "invalid-request", "{envelope}");
        assert_eq!(envelope["stage"], "request", "{envelope}");
    }
}

#[test]
fn tuple_and_union_member_types_project_under_the_retained_native_budget() {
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
    ) -> Result<(u64, u64), NativeJoinFailure> {
        let mut budget = limits.native_join_budget();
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
        let identities = fsl_package::identity_rows(emission, &admitted, &mut budget)
            .expect("tuple and union identity rows");
        assert_eq!(identities.model_tuples().len(), 1);
        assert_eq!(identities.model_unions().len(), 1);
        assert_eq!(identities.model_unions()[0].cases.len(), 2);
        let equality =
            fsl_package::equality_witness(emission, &admitted, &mut budget).expect("equality rows");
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
            bare.exact_type_projections().values().any(|projection| {
                projection
                    .as_ref()
                    .is_ok_and(|projection| projection.type_node() == &union_node)
            }),
            "the selected Shape node resolves through project_exact_type"
        );
        let mut selection_budget =
            filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX);
        let selected = identities
            .selected(&admitted, &mut selection_budget)
            .expect("model tuple and union identities join");
        let mut declarations_budget =
            filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX);
        let declarations = admitted
            .project_selected_type_declarations(
                &selected,
                identities.model_tuples(),
                &[],
                &mut declarations_budget,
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
                if *original_type == filament_exact::ValueType::Integer
        ));
        let needed = declarations_budget.consumed().work;
        assert!(needed > 0, "selected member projection charges native work");
        let mut one_short = filament_contract_model::NativeJoinBudget::new(needed - 1, u64::MAX);
        let refusal = admitted
            .project_selected_type_declarations(
                &selected,
                identities.model_tuples(),
                &[],
                &mut one_short,
            )
            .expect_err("the selected member projection stops at its one-short budget");
        assert_eq!(
            refusal.code,
            filament_contract_model::ExactTypeProjectionErrorCode::ExhaustedWork
        );
        let denied = refusal.denied.expect("typed unpaid projection charge");
        assert_eq!(
            denied.kind,
            filament_contract_model::NativeJoinChargeKind::Work
        );
        assert_eq!(
            u128::from(refusal.work) + denied.amount,
            u128::from(needed),
            "one-short configured work {} attempts cumulative work {needed}",
            needed - 1
        );
        Ok((budget.consumed().work, budget.consumed().storage))
    }

    let model = model_document();
    let packages = fsl_model_intake::package_input([model.as_slice()])
        .expect("tuple and union domain declarations are admitted");
    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        model M = \"test/orders\";\n\
        function keepPair using v(x: M::Pair): M::Pair pure { x }\n\
        function keepShape using v(x: M::Shape): M::Shape pure { x }\n";
    let compiled = fsl_replay::compile_package(fsl_replay::CompileRequest::new(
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
    ))
    .expect("source selecting the model tuple and union compiles");
    let emission = compiled.emission();
    let limits = fsl_replay::spine::SpineLimits::default().imports;
    let (work, storage) = joined(emission, &model, limits).expect("member types project");
    assert!(
        work > 0,
        "the shared package route retains native work charges"
    );
    assert!(
        storage > 0,
        "the baseline also retained native storage charges"
    );
}
