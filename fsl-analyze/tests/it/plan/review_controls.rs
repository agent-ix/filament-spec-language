// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source/package controls for the reviewed plan dispatch boundary.

use super::*;
use fsl_analyze::plan::PackagePlanInput;
use fsl_eval::simulation::model::PackageModelInput;
use std::sync::{Arc, Mutex};

fn with_package<T>(
    world: &World,
    work: u64,
    run: impl FnOnce(PackagePlanInput<'_>, Arc<Mutex<filament_contract_model::NativeJoinBudget>>) -> T,
) -> T {
    let emit = fsl_package::EmitLimits::fixture();
    let emission =
        fsl_package::emit(&world.package, &fsl_package::EmitRequest::original(emit)).unwrap();
    let mut budget = filament_contract_model::NativeJoinBudget::new(work, u64::MAX)
        .with_read_storage_limit(u64::MAX);
    let admitted = fsl_package::admit_checked_package_with_budget(
        emission.package().bytes(),
        &world.documents.packages,
        &BTreeMap::new(),
        fsl_package::V2ReadLimits::fixture(),
        &mut budget,
    )
    .unwrap();
    let identities = fsl_package::identity_rows(&emission, &admitted, &mut budget).unwrap();
    let equality = fsl_package::equality_witness(&emission, &admitted, &mut budget).unwrap();
    let identity_bytes = identities.to_bytes(&admitted).unwrap();
    let equality_bytes = equality.to_bytes(&admitted).unwrap();
    let bare = fsl_package::BarePackage::new(&admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &mut budget,
        )
        .unwrap();
    let cancel = Cancel::new();
    let model = PackageModelInput::of_item_inputs_cancellable(
        &bare,
        None,
        &[],
        &world.documents.packages,
        Default::default(),
        &cancel,
        &mut budget,
    )
    .unwrap();
    let original = Arc::new(Mutex::new(budget));
    let model = model.with_reference_budget(
        original.clone(),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    run(
        PackagePlanInput {
            model: &model,
            bytes: emission.package().bytes(),
            supply: fsl_replay::HandoffSupply {
                dependencies: &[],
                identities: &identity_bytes,
                equality: Some(&equality_bytes),
                definition_catalog: &catalog,
            },
        },
        original,
    )
}

fn selected_plan(
    world: &World,
    steps: &[(&str, &str)],
    edges: &[(&str, &str)],
) -> VerificationPlan {
    let mut document = plan(world, steps, edges);
    for node in &mut document.nodes {
        select_value_claim(world, node);
    }
    document
}

fn execute_owner(
    owner: PlanPackage<'_>,
    world: &World,
    document: &VerificationPlan,
    inputs: &PlanInputs<'_>,
    engines: &Engines,
    negotiate: &Recording,
) -> PlanOutcome {
    let _ = world;
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let cancel = Cancel::new();
    let resolved = ResolvedPlan::admit(owner, document, &limits, &cancel).unwrap();
    execute_resolved_plan(&resolved, inputs, engines, negotiate, &limits, &cancel)
        .unwrap()
        .into_value()
}

#[test]
#[trace("FR-753-AC-8", "FR-753-AC-9", "FR-1039-AC-20")]
fn an_inapplicable_named_kind_never_negotiates_or_changes_the_selected_proof() {
    let world = value_world("Int[0,1]");
    let document = selected_plan(
        &world,
        &[
            ("wrong", "schedulability"),
            ("independent", "value_check"),
            ("dependent", "value_check"),
        ],
        &[("dependent", "wrong")],
    );
    fn run(owner: PlanPackage<'_>, world: &World, document: &VerificationPlan) {
        let recording = Recording::default();
        let outcome = execute_owner(
            owner,
            &world,
            &document,
            &inputs(&world, &document),
            &Engines::fsl().unwrap(),
            &recording,
        );
        assert_eq!(*recording.calls.borrow(), [1]);
        assert_eq!(outcome.dispositions[0].1.status, PlanStatus::Unsupported);
        assert!(matches!(&outcome.dispositions[0].1.result,
            Some(PlanResult::NotRun { code, cause, member, .. })
            if *code == "invalid_capability" && *cause == "inapplicable-kind" && *member == "method"));
        assert_eq!(outcome.dispositions[1].1.status, PlanStatus::Proved);
        assert_eq!(outcome.dispositions[2].1.status, PlanStatus::Blocked);
        assert_eq!(
            outcome.dispositions[2].1.blocked_by.as_deref(),
            Some("wrong")
        );
        for item in recording.items.borrow().iter() {
            assert_eq!(item.claim, document_claim(&world, &document.nodes[1]));
        }
    }
    run(PlanPackage::Source(&world.package), &world, &document);
    with_package(&world, u64::MAX, |owner, _| {
        run(PlanPackage::Package(owner), &world, &document)
    });
}

fn document_claim(
    world: &World,
    node: &fsl_package::verification_plan::VerificationPlanNode,
) -> filament_semantic_value::provenance::OccurrenceKey {
    world
        .package
        .checker_record()
        .occurrences()
        .find_map(|(key, origin, _)| {
            (node
                .claim
                .node
                .matches_structural(&fsl_package::wire_id::structural_id(&key))
                && origin.role().as_str() == node.claim.occurrence.role.as_wire()
                && origin.ordinal() == node.claim.occurrence.ordinal)
                .then(|| filament_semantic_value::provenance::OccurrenceKey::new(key, origin))
        })
        .unwrap()
}

#[test]
#[trace("FR-753-AC-9", "FR-1039-AC-20")]
fn certification_changes_both_plan_routes_and_blocks_only_the_dependent() {
    use crate::provider_external_contract::{engines, EXTERNAL};
    let world = value_world("Integer");
    let document = selected_plan(
        &world,
        &[("proof", "value_check"), ("dependent", "value_check")],
        &[("dependent", "proof")],
    );
    let (engines, _) = engines(
        fsl_analyze::provider::ProviderVerdict::Proved,
        true,
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        false,
    );
    for (policy, expected, calls) in [
        (
            fsl_replay::CertificationPolicy::AdmitAny,
            PlanStatus::Proved,
            vec![0, 1],
        ),
        (
            fsl_replay::CertificationPolicy::RequireCertified,
            PlanStatus::Inconclusive,
            vec![0],
        ),
    ] {
        let mut requested = inputs(&world, &document);
        requested.backend = Some(fsl_foundation::BackendId::new(EXTERNAL));
        requested.certification = policy;
        let check = |outcome: PlanOutcome, observed: Vec<usize>| {
            assert_eq!(observed, calls);
            assert_eq!(outcome.dispositions[0].1.status, expected);
            assert_eq!(outcome.dispositions[0].1.method, "value_check");
            assert!(outcome.dispositions[0].1.blocked_by.is_none());
            let Some(PlanResult::Analysis(record)) = &outcome.dispositions[0].1.result else {
                panic!("the actual provider result must retain its typed terminal record");
            };
            assert_eq!(
                record.backend().map(fsl_foundation::BackendId::as_str),
                Some(EXTERNAL)
            );
            if expected == PlanStatus::Proved {
                assert_eq!(outcome.dispositions[0].1.evidence.as_deref(), Some("proof"));
                assert_eq!(
                    record.value().certification(),
                    Some(fsl_replay::proof_result::Certification::Trusted)
                );
                assert!(record.value().inconclusive_cause().is_none());
            } else {
                assert_eq!(record.value().certification(), None);
                assert_eq!(
                    record.value().inconclusive_cause().unwrap().as_str(),
                    "proof-not-certified"
                );
                use fsl_replay::proof_result::{
                    Certification, InconclusiveCause, ReportedInconclusiveCause,
                };
                match record.value().inconclusive_cause().unwrap() {
                    ReportedInconclusiveCause::Cause(InconclusiveCause::ProofNotCertified {
                        certification,
                        ..
                    }) => assert_eq!(*certification, Certification::Trusted),
                    ReportedInconclusiveCause::Cause(
                        InconclusiveCause::RetainedProofNotCertified(original),
                    ) => assert_eq!(original.certification(), Certification::Trusted),
                    original => panic!(
                        "the original trusted proof must be the withheld cause: {original:?}"
                    ),
                }
            }
            assert_eq!(
                outcome.dispositions[1].1.status,
                if expected == PlanStatus::Proved {
                    PlanStatus::Proved
                } else {
                    PlanStatus::Blocked
                }
            );
            if expected == PlanStatus::Inconclusive {
                assert_eq!(
                    outcome.dispositions[1].1.blocked_by.as_deref(),
                    Some("proof")
                );
                assert!(outcome.dispositions[0].1.evidence.is_none());
            }
        };
        let recording = Recording::default();
        let outcome = execute_owner(
            PlanPackage::Source(&world.package),
            &world,
            &document,
            &requested,
            &engines,
            &recording,
        );
        check(outcome, recording.calls.into_inner());
        with_package(&world, u64::MAX, |owner, _| {
            let recording = Recording::default();
            let outcome = execute_owner(
                PlanPackage::Package(owner),
                &world,
                &document,
                &requested,
                &engines,
                &recording,
            );
            check(outcome, recording.calls.into_inner());
        });
    }
}

#[test]
#[trace("FR-753-AC-10", "FR-753-AC-11")]
fn the_second_step_retains_the_original_typed_cumulative_denial() {
    use filament_contract_model::{CheckedTraversalBudgetError, NativeJoinChargeKind};
    use fsl_eval::simulation::model::{ModelBasedTestError, PendingPackageForm};
    use fsl_package::input_preparation::InputPreparationStop;
    // Retain the original scalar prerequisite's actual disposition rather
    // than presenting the isolated zero-argument control as scalar coverage.
    let scalar = value_world("Int[0,1]");
    let mut scalar_document = selected_plan(&scalar, &[("scalar", "model_based_test")], &[]);
    scalar_document.nodes[0].bound = Some("1".to_owned());
    with_package(&scalar, u64::MAX, |owner, original| {
        let outcome = execute_owner(
            PlanPackage::Package(owner),
            &scalar,
            &scalar_document,
            &inputs(&scalar, &scalar_document),
            &Engines::fsl().unwrap(),
            &Recording::default(),
        );
        let Some(PlanResult::ModelBasedTest(record)) = &outcome.dispositions[0].1.result else {
            panic!("the retained scalar prerequisite must keep its actual tester record");
        };
        let budget = original.lock().unwrap();
        eprintln!("scalar prerequisite: max_cases={}, result={:?}, cause={:?}, counts={:?}, discarded={:?}, native_bound={}, first_unpaid={:?}",
            record.max_cases, record.result, record.cause, record.counts, record.discarded_by,
            budget.work_limit(), budget.first_unpaid());
        assert_eq!(record.max_cases, 1);
        assert!(budget.first_unpaid().is_none());
    });
    let world = value_world_with("function Subject using v(): Boolean pure { 1 = 1 }\n");
    let mut document = selected_plan(
        &world,
        &[
            ("first_step", "model_based_test"),
            ("second", "model_based_test"),
        ],
        &[],
    );
    for node in &mut document.nodes {
        node.bound = Some("1".to_owned());
    }
    let run = |document: &VerificationPlan, work| {
        with_package(&world, work, |owner, original| {
            let outcome = execute_owner(
                PlanPackage::Package(owner),
                &world,
                document,
                &inputs(&world, document),
                &Engines::fsl().unwrap(),
                &Recording::default(),
            );
            let budget = original.lock().unwrap();
            (
                outcome,
                budget.consumed(),
                budget.first_unpaid(),
                budget.first_unpaid_locus(),
            )
        })
    };
    let (complete, measured, _, _) = run(&document, u64::MAX);
    assert!(
        complete
            .dispositions
            .iter()
            .all(|(_, disposition)| disposition.status == PlanStatus::Tested),
        "{:?}",
        complete
            .dispositions
            .iter()
            .map(|(name, disposition)| (
                name,
                disposition.status,
                match &disposition.result {
                    Some(PlanResult::NotRun {
                        code,
                        cause,
                        member,
                        ..
                    }) => format!("{code}/{cause}/{member}"),
                    Some(PlanResult::PackageRefused {
                        failure: Some(failure),
                        ..
                    }) => failure.to_string(),
                    Some(PlanResult::ModelBasedTest(record)) => format!(
                        "{:?}, cause {:?}, counts {:?}, discarded {:?}",
                        record.evidence, record.cause, record.counts, record.discarded_by
                    ),
                    _ => "other result".to_owned(),
                }
            ))
            .collect::<Vec<_>>()
    );
    let allowance = measured.work - 1;
    for removed in [0, 1] {
        let mut single = document.clone();
        single.nodes.remove(removed);
        let (outcome, paid, denied, _) = run(&single, allowance);
        assert_eq!(outcome.dispositions[0].1.status, PlanStatus::Tested);
        assert!(paid.work < allowance);
        assert!(denied.is_none());
    }
    let (outcome, retained_paid, retained_denied, retained_locus) = run(&document, allowance);
    assert_eq!(outcome.dispositions[0].1.status, PlanStatus::Tested);
    assert_eq!(outcome.dispositions[1].1.status, PlanStatus::Incomplete);
    let Some(PlanResult::PackageRefused {
        request_index,
        failure: Some(original),
    }) = &outcome.dispositions[1].1.result
    else {
        panic!("the second step retains its typed preparation owner");
    };
    assert_eq!(request_index.get(), 1);
    let fsl_analyze::analyze::document::PackageRunError::ModelTestPreparation(original) =
        original.as_ref()
    else {
        panic!("the original tester preparation owns the stop: {original:?}");
    };
    let ModelBasedTestError::PackageValueInput { failure, .. } = original.as_ref() else {
        panic!("the value target retains its actual native stop: {original:?}");
    };
    let PendingPackageForm::Preparation(original) = failure.as_ref() else {
        panic!("no native denial may become an authority miss: {failure:?}");
    };
    let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
        bound,
        paid,
        denied,
        locus,
    })) = original.stop()
    else {
        panic!("the typed exhausted record survives unchanged");
    };
    assert_eq!(bound, allowance);
    assert_eq!(paid, retained_paid);
    assert_eq!(Some(denied), retained_denied);
    assert_eq!(Some(locus), retained_locus);
    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
    assert_eq!(paid.work, allowance);
    assert_eq!(denied.amount, 1);
    assert_eq!(paid.work + 1, measured.work);
    assert!(u128::from(paid.work) + denied.amount > u128::from(allowance));
    assert_eq!(
        locus.source,
        filament_contract_model::NativeJoinLocusSource::Package
    );
    assert_eq!(locus.form, "prepared-model-target");
}
