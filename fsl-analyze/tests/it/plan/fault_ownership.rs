// SPDX-License-Identifier: AGPL-3.0-or-later
//! A real cache fault stays in its indexed step while the coordinator continues.

use super::*;
use fsl_analyze::plan::PackagePlanInput;
use fsl_eval::simulation::model::{ModelBasedTestError, ModelBasedTestRequest, PackageModelInput};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};

#[trace("FR-753-AC-11", "FR-752-AC-25")]
#[test]
fn an_actual_tester_fault_keeps_index_two_and_continues_independent_steps() {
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
        .occurrences()
        .find(|(key, origin, _)| *key == body && origin.role().as_str() == "declaration")
        .unwrap();
    let nodes = [
        ("alpha", "value_check"),
        ("beta", "value_check"),
        ("broken", "model_based_test"),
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
        "edges": [{"from": "dependent", "to": "broken", "type": "requires"}],
    })).unwrap();
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::original(fsl_package::EmitLimits::fixture()),
    )
    .unwrap();
    let read_limits = fsl_package::V2ReadLimits::fixture();
    let mut budget = read_limits.native_join_budget();
    let admitted = fsl_package::admit_checked_package_with_budget(
        emission.package().bytes(),
        &world.documents.packages,
        &BTreeMap::new(),
        read_limits,
        &mut budget,
    )
    .unwrap();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut budget).unwrap();
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut budget).unwrap();
    let identity_bytes = identities.to_bytes(&admitted).unwrap();
    let equality_bytes = equality.to_bytes(&admitted).unwrap();
    let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap();
    let armed = Arc::new(AtomicBool::new(false));
    let observer_armed = armed.clone();
    let cancel = Cancel::observing(move || {
        assert!(
            !observer_armed.swap(false, Ordering::SeqCst),
            "test-induced observer unwind while the real target cache is borrowed"
        );
    });
    let model = PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        &world.documents.packages,
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
        &cancel,
        &mut budget,
    )
    .unwrap();
    let original = Arc::new(Mutex::new(budget));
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
        accounting: limits.subject.meter,
        normalization: limits.subject.normalization,
        observation: limits.subject.observation,
        emit: limits.subject.emit,
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        position_limit: limits.position_limit,
    };
    model.prepare_model_based_target(&request).unwrap();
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
        &cancel,
    )
    .unwrap();
    let paid = original.lock().unwrap().consumed();
    armed.store(true, Ordering::SeqCst);
    assert!(catch_unwind(AssertUnwindSafe(
        || model.prepare_model_based_target(&request)
    ))
    .is_err());
    let poison_cause = match original.lock() {
        Ok(_) => panic!("the original observer unwind must poison its borrowed ledger"),
        Err(poisoned) => {
            assert_eq!(poisoned.get_ref().consumed(), paid);
            assert!(poisoned.get_ref().first_unpaid().is_none());
            poisoned.to_string()
        }
    };
    // The test caller repairs only its own ledger's poison bookkeeping after
    // proving no charge ran. The SAME ledger/paid state remains; the real
    // target cache stays poisoned. This isolates a step cache fault from a
    // whole-plan unusable ledger. Production performs no such recovery.
    original.clear_poison();
    assert_eq!(original.lock().unwrap().consumed(), paid);
    let negotiate = Recording::default();
    let outcome = execute_resolved_plan(
        &resolved,
        &inputs(&world, &document),
        &Engines::fsl().expect("the actual value-validity engine is registered"),
        &negotiate,
        &limits,
        &cancel,
    )
    .unwrap()
    .into_value();
    assert_eq!(outcome.dispositions.len(), 5);
    assert_eq!(*negotiate.calls.borrow(), [0, 1, 3]);
    for item in negotiate.items.borrow().iter() {
        assert_eq!(item.claim.node(), &body_key);
        assert_eq!(item.claim.origin(), &body_origin);
    }
    let broken = &outcome.dispositions[2];
    assert_eq!(broken.0, "broken");
    assert_eq!(broken.1.status, PlanStatus::Failed);
    assert!(broken.1.evidence.is_none());
    let Some(PlanResult::PackageRefused {
        request_index,
        failure: Some(failure),
    }) = &broken.1.result
    else {
        panic!("a selected fault stays in its owned indexed error, not an accepted test record");
    };
    assert_eq!(request_index.get(), 2);
    let fsl_analyze::analyze::document::PackageRunError::ModelTestPreparation(original_fault) =
        failure.as_ref()
    else {
        panic!("the original tester owns the failure");
    };
    let ModelBasedTestError::Fault(fault) = original_fault.as_ref() else {
        panic!("a genuine poisoned cache is not an ordinary preparation miss");
    };
    assert_eq!(fault.stage(), "model-input");
    assert_eq!(fault.invariant(), "original-input-lock-is-available");
    assert!(fault
        .named()
        .iter()
        .any(|(name, value)| *name == "lock" && value == "model-based-targets"));
    assert!(fault
        .named()
        .iter()
        .any(|(name, value)| *name == "source" && value == &poison_cause));
    assert_eq!(
        fault.catalog_code(),
        CatalogCode::new("runtime_invariant", "established-invariant-broken")
    );
    let outward = fsl_replay::spine::RunRefusal::Fault(fault.clone());
    assert_eq!(outward.code(), fsl_foundation::Code::RuntimeInvariant);
    assert_eq!(
        outward.category(),
        filament_semantic_value::catalog::Category::InternalFailure
    );
    assert_eq!(outward.category().exit_code(), 30);
    assert_eq!(outward.stage(), Some("call"));
    assert_eq!(
        serde_json::to_value(outward.details().unwrap()).unwrap(),
        json!({
            "stage": "model-input", "invariant": "original-input-lock-is-available",
        })
    );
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
    assert_eq!(dependent.1.status, PlanStatus::Blocked);
    assert_eq!(dependent.1.blocked_by.as_deref(), Some("broken"));
    assert!(dependent.1.result.is_none());
    assert!(dependent.1.evidence.is_none());
    assert!(Arc::ptr_eq(
        model.input().reference_budget().unwrap().0,
        &original
    ));
}
