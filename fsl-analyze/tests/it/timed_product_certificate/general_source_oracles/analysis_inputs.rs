// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native General certification over carried package probability inputs.

use super::*;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};

/// The given-delay persistent-offset General graph keeps its original native
/// caller allowance on both intakes and reaches the independent package checker.
#[trace("FR-940-AC-39")]
#[test]
fn native_general_analysis_input_certifies_the_carried_package_claim() {
    let world = given_persistent_offset(">= rational(1, 2)", "<= rational(1, 2)");
    let expected = ratio(1, 2);
    let source_proof = general_proof(&world, "Lower", &expected);
    assert_general_metadata(&source_proof);
    assert_eq!(source_proof["objective"]["timed"]["scale"], "2");
    let caller_cancel = filament_exact::Cancel::new();
    let root = crate::route::TestRoot::with_cancel(&caller_cancel);
    let mut exec = root.exec();
    let original = world.request();
    let emission = fsl_package::emit(
        &world.package,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()).through_original_operation(),
    )
    .expect("the actual persistent-offset source emits");
    let read_limits = V2ReadLimits::fixture();
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        original.packages,
        read_limits,
    )
    .expect("the original emitter's complete package strictly admits");
    let native_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, native_storage) = read_limits.execution_resources(native_bounds.cancel());
    let identities =
        fsl_package::identity_rows(&emission, &admitted, native_bounds, &native_storage)
            .expect("the original identity rows admit");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, native_bounds, &native_storage)
            .expect("the original equality witness admits");
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            native_bounds,
            &native_storage,
        )
        .expect("the actual package supply joins");
    let owner = PackageModelInput::of_bounded(
        &bare,
        original.packages,
        original.limits.normalization,
        exec.bounds(),
        exec.builder(),
    )
    .expect("the original package tables prepare once");
    let input = owner.input();
    assert!(
        input.source_package().is_none(),
        "the byte route retains no source checked package"
    );
    let claims = input
        .source_probabilistic
        .expect("carried probability claims")
        .claims();
    let claim = claims
        .iter()
        .find(|claim| claim.name() == "Lower")
        .expect("the carried Lower claim");
    let occurrence = claim.occurrence().expect("the carried claim occurrence");
    let facts = fsl_semantics::check::package_claim(
        {
            let mut preparation = fsl_package::input_preparation::InputPreparation::new(
                root.bounds(),
                exec.builder(),
                filament_contract_model::NativeJoinLocus {
                    source: filament_contract_model::NativeJoinLocusSource::Package,
                    form: "timed-model-input",
                },
            );
            bare.probability_claim_form(
                occurrence,
                owner.timed_model_nodes(),
                owner.timed_model_keys(),
                &mut preparation,
            )
        }
        .expect("the carried General form"),
    )
    .1;
    let claim = fsl_replay::ClaimRef::new(claim, &facts);
    let identity = claim_identity(claim).expect("the carried obligation identity");
    let limits = ExactProbLimits::default();
    let mut simulation = world.request();
    simulation.input = input;
    let request = ProductRequest {
        subject: ModelSubject {
            simulation,
            proof_bounds: Vec::new(),
        },
        claim,
        limits,
    };
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output = crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = analyze_items(
        &Engines::fsl().expect("the original native engines"),
        vec![exact_probabilistic_item(
            RequestIndex::new(0),
            request,
            crate::route::value_limits(),
        )],
        &Cancel::new(),
        &crate::route::TestRoot::new().exec(),
        fsl_replay::CertificationPolicy::AdmitAny,
        &mut output,
    )
    .expect("the package-backed original native invocation settles")
    .remove(0);
    assert_eq!(proved_value(&record), expected);
    let proof = document(&record);
    assert_general_metadata(&proof);
    assert_eq!(proof["objective"]["timed"]["scale"], "2");
    let checker =
        fsl_replay::ProbabilityCheckSubject::from_package(&owner, world.subject_input(), &mut exec)
            .expect("the independent checker builds from the same admitted package owner");
    let checked = checker.check_document(
        claims,
        &identity,
        &serde_json::to_vec(&proof).expect("the producer's candidate bytes"),
        fsl_replay::ProbabilityDocumentLimits::for_exact(&limits),
        root.bounds().cancel(),
    );
    assert!(
        matches!(checked, Ok(ExactProbabilityCertificateCheck::Accepted(_))),
        "independent package General checking: {checked:?}"
    );
}
