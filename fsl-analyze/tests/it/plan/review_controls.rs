// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source/package controls for the reviewed plan dispatch boundary.

use super::*;
use fsl_analyze::plan::PackagePlanInput;
use fsl_eval::simulation::model::PackageModelInput;
use std::sync::Arc;

fn with_package<T>(world: &World, run: impl FnOnce(PackagePlanInput<'_>) -> T) -> T {
    let emit = fsl_package::EmitLimits::fixture();
    let emission =
        fsl_package::emit(&world.package, &fsl_package::EmitRequest::original(emit)).unwrap();
    let fixture = FixtureContext::new();
    let evidence =
        fsl_package::checked_package_evidence(&world.documents.packages, &BTreeMap::new())
            .expect("the selected package evidence admits");
    let admitted = fsl_package::admit_checked_package_with_evidence_bounded(
        emission.package().bytes(),
        &evidence,
        fsl_package::V2ReadLimits::fixture(),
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
        Default::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .unwrap();
    let original = Arc::new(fsl_eval::simulation::model::ReferenceExecution::new(
        fixture.bounds(),
        fixture.storage(),
    ));
    let model = model.with_reference_budget(
        original,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    );
    let catalog = fsl_semantics::library::bundle::DefinitionCatalog::default();
    run(PackagePlanInput {
        model: &model,
        bytes: emission.package().bytes(),
        supply: fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: &identity_bytes,
            equality: Some(&equality_bytes),
            definition_catalog: &catalog,
        },
    })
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
    negotiate: &mut Recording,
) -> PlanOutcome {
    let _ = world;
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let cancel = match &owner {
        PlanPackage::Source(_) => Cancel::new(),
        PlanPackage::Package(package) => package
            .model
            .input()
            .reference_budget()
            .expect("the original package execution")
            .0
            .bounds()
            .cancel()
            .clone(),
    };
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
        let mut recording = Recording::default();
        let outcome = execute_owner(
            owner,
            &world,
            &document,
            &inputs(&world, &document),
            &Engines::fsl().unwrap(),
            &mut recording,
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
    with_package(&world, |owner| {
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
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("the fixture occurrences fit")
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
                    Some(fsl_replay::Certification::Trusted)
                );
                assert!(record.value().inconclusive_cause().is_none());
            } else {
                assert_eq!(record.value().certification(), None);
                assert_eq!(
                    record.value().inconclusive_cause().unwrap().as_str(),
                    "proof-not-certified"
                );
                use fsl_replay::{Certification, InconclusiveCause, ReportedInconclusiveCause};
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
        let mut recording = Recording::default();
        let outcome = execute_owner(
            PlanPackage::Source(&world.package),
            &world,
            &document,
            &requested,
            &engines,
            &mut recording,
        );
        check(outcome, recording.calls.into_inner());
        with_package(&world, |owner| {
            let mut recording = Recording::default();
            let outcome = execute_owner(
                PlanPackage::Package(owner),
                &world,
                &document,
                &requested,
                &engines,
                &mut recording,
            );
            check(outcome, recording.calls.into_inner());
        });
    }
}
