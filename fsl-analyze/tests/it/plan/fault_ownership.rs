// SPDX-License-Identifier: AGPL-3.0-or-later
//! A stopped preparation retains its original bound, then the plan can recover.

use super::*;
use fsl_analyze::plan::PackagePlanInput;
use fsl_eval::simulation::model::{
    ModelBasedTestError, ModelBasedTestRequest, PackageModelInput, PendingPackageForm,
};
use std::sync::Arc;

#[trace("FR-753-AC-11", "FR-752-AC-25")]
#[test]
fn a_bounded_tester_preparation_stop_allows_clean_plan_recovery() {
    let world = World::with_kernel_functions(
        crate::model_world::counter(),
        "",
        "function Subject using v(): Boolean pure { 1 = 1 }\n",
        crate::model_world::INFINITE,
        &[],
        &[("c", json!({"value": {"integer": "0"}}))],
    );
    let graph = world.package.checker_record();
    let function = graph.checked().functions().callable("Subject").unwrap();
    let body = graph
        .semantic_graph()
        .node(function.identity().clone())
        .unwrap()
        .function_body()
        .unwrap();
    let (body_key, body_origin, _) = graph
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("the fixture occurrences fit")
        .find(|(key, origin, _)| *key == body && origin.role().as_str() == "declaration")
        .unwrap();
    let nodes = [
        ("alpha", "value_check"),
        ("beta", "value_check"),
        ("tested", "model_based_test"),
        ("independent", "value_check"),
        ("dependent", "value_check"),
    ]
    .map(|(name, method)| {
        json!({
            "name": name,
            "claim": {"node": fsl_package::wire_id::structural_id(&body_key),
                "occurrence": {"role": "declaration", "ordinal": body_origin.ordinal()}},
            "method": fsl_package::VerificationPlanMethod::named(method, true).unwrap(),
            "domain": {"package": "test/counter", "node": "ix://test/counter/Counter"},
            "bound": "5",
        })
    });
    let document: VerificationPlan = serde_json::from_value(json!({
        "format": "filament.verification-plan/v1",
        "package": world.package.checked().package_name(),
        "plan": {"name": "FaultOwnership", "qualified_name": ["FaultOwnership"],
            "source_location": {"source": {"authority": "test", "identity": "plan"}, "start": 0, "end": 1}},
        "profile": "v", "nodes": nodes,
        "edges": [{"from": "dependent", "to": "tested", "type": "requires"}],
    })).unwrap();
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::original(fsl_package::EmitLimits::fixture()),
    )
    .unwrap();
    let read_limits = fsl_package::V2ReadLimits::fixture();
    let fixture = FixtureContext::new();
    let evidence =
        fsl_package::checked_package_evidence(&world.documents.packages, &BTreeMap::new())
            .expect("the selected package evidence admits");
    let admitted = fsl_package::admit_checked_package_with_evidence_bounded(
        emission.package().bytes(),
        &evidence,
        read_limits,
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let identities =
        fsl_package::identity_rows(&emission, &admitted, fixture.bounds(), fixture.storage())
            .unwrap();
    let equality =
        fsl_package::equality_witness(&emission, &admitted, fixture.bounds(), fixture.storage())
            .unwrap();
    let identity_bytes = identities
        .to_bytes(&admitted, fixture.bounds(), fixture.storage())
        .unwrap();
    let equality_bytes = equality
        .to_bytes(&admitted, fixture.bounds(), fixture.storage())
        .unwrap();
    let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap();
    let model = PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        &world.documents.packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let original = Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
        fixture.bounds(),
        fixture.storage(),
    ));
    let model = model.with_reference_budget(
        original.clone(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let request = ModelBasedTestRequest {
        clause: Some(function.identity().clone()),
        profile: filament_semantic_value::selection::DefinitionRef::new(
            "agent-ix",
            "filament.simulation.sampler/v1",
        )
        .unwrap(),
        seed: 7,
        max_cases: 5,
        max_trace_length: None,
        max_steps: limits.simulation.max_steps,
        max_value_bits: None,
        subject: None,
        expansion: limits.subject.expansion,
        normalization: limits.subject.normalization,
        observation: limits.subject.observation,
        emit: limits.subject.emit,
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        position_limit: limits.position_limit,
    };
    model
        .prepare_model_based_target(&request, fixture.bounds(), fixture.storage())
        .unwrap();
    let resolved = ResolvedPlan::admit(
        PlanPackage::Package(PackagePlanInput {
            model: &model,
            bytes: emission.package().bytes(),
            supply: fsl_replay::HandoffSupply {
                dependencies: &[],
                identities: &identity_bytes,
                equality: Some(&equality_bytes),
                definition_catalog: &catalog,
            },
        }),
        &document,
        &limits,
        fixture.bounds().cancel(),
    )
    .unwrap();
    let short = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 0);
    let failure = model
        .prepare_model_based_target(&request, fixture.bounds(), &short)
        .expect_err("preparation must stop before obtaining new storage");
    let stop = match failure {
        ModelBasedTestError::Stopped(stop) => *stop,
        ModelBasedTestError::PackageValueInput { failure, .. } => {
            let PendingPackageForm::Preparation(original) = *failure else {
                panic!("the native preparation owner survives: {failure:?}");
            };
            original
                .stop()
                .cloned()
                .expect("the original preparation stop")
        }
        other => panic!("the bounded preparation must report its stop: {other:?}"),
    };
    assert!(matches!(
        stop,
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit {
            bound: 0,
            ..
        })
    ));
    let mut negotiate = Recording::default();
    let outcome = execute_resolved_plan(
        &resolved,
        &inputs(&world, &document),
        &Engines::fsl().expect("the actual value-validity engine is registered"),
        &mut negotiate,
        &limits,
        fixture.bounds().cancel(),
    )
    .unwrap()
    .into_value();
    assert_eq!(outcome.dispositions.len(), 5);
    assert_eq!(*negotiate.calls.borrow(), [0, 1, 3, 4]);
    for item in negotiate.items.borrow().iter() {
        assert_eq!(item.claim.node(), &body_key);
        assert_eq!(item.claim.origin(), &body_origin);
    }
    let tested = &outcome.dispositions[2];
    assert_eq!(tested.0, "tested");
    assert_eq!(tested.1.status, PlanStatus::Tested);
    assert!(matches!(
        tested.1.result,
        Some(PlanResult::ModelBasedTest(_))
    ));
    assert_eq!(outcome.dispositions[3].0, "independent");
    let Some(PlanResult::Analysis(sibling)) = &outcome.dispositions[3].1.result else {
        panic!("the independent sibling must retain an actual engine result");
    };
    assert_eq!(
        outcome.dispositions[3].1.status,
        PlanStatus::Proved,
        "independent engine diagnostic {:?}, incomplete cause {:?}",
        sibling.diagnostic(),
        sibling
            .value()
            .incomplete_cause()
            .map(|cause| cause.as_str()),
    );
    assert!(matches!(
        outcome.dispositions[3].1.result,
        Some(PlanResult::Analysis(_))
    ));
    let dependent = &outcome.dispositions[4];
    assert_eq!(dependent.1.status, PlanStatus::Proved);
    assert!(dependent.1.blocked_by.is_none());
    assert!(matches!(dependent.1.result, Some(PlanResult::Analysis(_))));
    assert!(Arc::ptr_eq(
        model.input().reference_budget().unwrap().0,
        &original
    ));
}
