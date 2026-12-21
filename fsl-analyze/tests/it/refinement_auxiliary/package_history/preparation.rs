// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded preparation of a history refinement by the producer, checker and replay.

use std::sync::{Arc, Mutex};

use filament_contract_model::NativeJoinBudget;
use filament_exact::{CancelCause, PhysicalStop, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimulationRequest, PackageModelInput, PendingPackageForm};
use fsl_package::input_preparation::InputPreparationFailure;
use fsl_package::{AnalysisView, BarePackage, RefinementView};
use fsl_replay::{
    check_simulation_certificate, replay_refinement_trace, IncompleteCause, ModelCheckLimits,
    OpenArgumentRows, PackageRefinement, PackageRefinementRefusal, ProtocolSystemsRefusal,
    RefinementReplayRequest, RefinementTraceSettlement, ReplayRefusal, SafetyOutcome,
    TemporalCertificateCheck,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use ix_trace_rs::trace;

use super::{
    broken_last, certified, register_history, run, violated, with_admitted_package, Unit, World,
    LAST,
};

fn view<'a>(package: &'a BarePackage<'a>) -> RefinementView<'a> {
    let node = package
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| node.semantic_form.as_ref() == "refinement")
        .expect("the emitted RegisterHistory declaration");
    package
        .refinement_with_fairness(&node.node_id)
        .expect("the admitted RegisterHistory view")
}

fn with_input<'a, T>(
    package: &'a BarePackage<'a>,
    world: &World<'_>,
    read: impl FnOnce(&PackageModelInput<'_>) -> T,
) -> T {
    let simulation = world.concrete_request();
    let fixture = FixtureContext::new();
    let mut budget = NativeJoinBudget::new(1_000_000_000, crate::route::STORAGE_BYTES)
        .with_execution(fixture.bounds(), fixture.storage());
    let input = PackageModelInput::of_protocol_refinements_cancellable(
        package,
        &[],
        simulation.packages,
        simulation.limits.normalization,
        &mut budget,
    )
    .expect("the original model input fits before history preparation");
    let budget = Arc::new(Mutex::new(budget));
    let input = input.with_reference_budget(Arc::clone(&budget), IdentityLimits::default());
    read(&input)
}

fn route(fixture: &FixtureContext, builder_bytes: u64) -> EvalContext<'_> {
    fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits {
            pending_bytes: crate::route::STORAGE_BYTES,
            builder_bytes,
        },
    )
}

fn prepare<'a>(
    input: &'a PackageModelInput<'a>,
    exec: &EvalContext<'_>,
) -> Result<PackageRefinement<'a>, PackageRefinementRefusal> {
    let package = input.package();
    fsl_analyze::read_package_refinement(
        view(package),
        package,
        input,
        OpenArgumentRows::Refuse,
        exec.bounds(),
        exec.builder(),
    )
}

fn producer_refusal(
    input: &PackageModelInput<'_>,
    exec: &EvalContext<'_>,
) -> Box<InputPreparationFailure> {
    match prepare(input, exec) {
        Err(PackageRefinementRefusal::Preparation(failure)) => failure,
        Err(other) => panic!("preparation lost the original stop: {other:?}"),
        Ok(_) => panic!("the bounded preparation completed"),
    }
}

fn assert_storage_denial(failure: &InputPreparationFailure, storage_bound: u64) -> Stop {
    let Some(original @ Stop::Physical(PhysicalStop::WorkspaceLimit { bound, .. })) =
        failure.stop()
    else {
        panic!("expected a live storage denial: {failure:?}");
    };
    assert_eq!(*bound, storage_bound);
    assert_eq!(
        failure.limit().expect("the original limit").setting(),
        fsl_foundation::Setting::I2NativeJoinStorage
    );
    original.clone()
}

#[trace("FR-940-AC-67")]
#[test]
fn funded_package_history_receiver_preserves_the_first_denial_in_producer_and_checker() {
    let unit = Unit::register();
    let world = unit.world(&register_history(LAST));
    let SafetyOutcome::Holds { certificate, .. } = run(&world) else {
        panic!("the genuine source refinement holds");
    };
    let limits = ModelCheckLimits::default();
    let simulation = world.concrete_request();
    with_admitted_package(world.package(), simulation.packages, |package| {
        let check = |input: &PackageModelInput<'_>, exec: &mut EvalContext<'_>| {
            let simulation = ModelSimulationRequest {
                input: input.input(),
                ..world.concrete_request()
            };
            check_simulation_certificate(
                &certified(&world, &simulation),
                &certificate,
                &limits,
                exec,
            )
        };
        with_input(package, &world, |input| {
            let live = FixtureContext::new();
            prepare(input, &route(&live, crate::route::STORAGE_BYTES))
                .expect("the producer prepares the history and its receiver");
            let checked = check(input, &mut route(&live, crate::route::STORAGE_BYTES))
                .expect("the bounded package certificate checks");
            assert!(
                matches!(checked, TemporalCertificateCheck::Accepted),
                "{checked:?}"
            );

            let mut denied = route(&live, 0);
            let original = assert_storage_denial(&producer_refusal(input, &denied), 0);
            let expected = denied
                .route()
                .stop_record(original)
                .expect("a storage stop has a portable record");
            let checked =
                check(input, &mut denied).expect("the checker reports its preparation stop");
            let TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop }) = checked
            else {
                panic!("expected the checker to retain the original preparation stop: {checked:?}");
            };
            assert_eq!(stop, expected);

            let deadline = FixtureContext::new().with_deadline();
            let mut expired = route(&deadline, crate::route::STORAGE_BYTES);
            let original = Stop::Cancelled {
                cause: CancelCause::Deadline,
            };
            assert_eq!(producer_refusal(input, &expired).stop(), Some(&original));
            let expected = expired
                .route()
                .stop_record(original)
                .expect("a deadline has a portable record");
            let checked =
                check(input, &mut expired).expect("the original deadline stops the checker");
            let TemporalCertificateCheck::Stopped(IncompleteCause::Stopped { stop }) = checked
            else {
                panic!("expected a deadline stop: {checked:?}");
            };
            assert_eq!(stop, expected);
        });
    });
}

#[trace("FR-940-AC-67", "FR-145-AC-9")]
#[test]
fn funded_package_history_replay_preserves_input_denial_and_cancellation() {
    let unit = Unit::register();
    let world = unit.world(&broken_last());
    let counterexample = violated(run(&world));
    let simulation = world.concrete_request();
    with_admitted_package(world.package(), simulation.packages, |package| {
        let replay = |input: &PackageModelInput<'_>, exec: &mut EvalContext<'_>| {
            let simulation = ModelSimulationRequest {
                input: input.input(),
                ..world.concrete_request()
            };
            replay_refinement_trace(
                &RefinementReplayRequest {
                    subject: certified(&world, &simulation),
                    limits: ModelCheckLimits::default(),
                    retained: None,
                },
                &counterexample,
                exec,
            )
        };
        with_input(package, &world, |input| {
            let live = FixtureContext::new();
            prepare(input, &route(&live, crate::route::STORAGE_BYTES))
                .expect("the history preparation completes");
            let result = replay(input, &mut route(&live, crate::route::STORAGE_BYTES))
                .expect("the bounded package replays");
            assert!(
                matches!(result, RefinementTraceSettlement::Reproduced { .. }),
                "{result:?}"
            );

            let mut denied = route(&live, 0);
            let producer = assert_storage_denial(&producer_refusal(input, &denied), 0);
            let refused = replay(input, &mut denied);
            let Err(ReplayRefusal::RefinementSubject(subject)) = refused else {
                panic!("expected replay to retain the original preparation stop: {refused:?}");
            };
            let ProtocolSystemsRefusal::Package(package) = *subject else {
                panic!("the denial belongs to package preparation: {subject:?}");
            };
            let PendingPackageForm::Preparation(failure) = *package else {
                panic!("replay failed in another phase: {package:?}");
            };
            assert_eq!(assert_storage_denial(&failure, 0), producer);

            let deadline = FixtureContext::new().with_deadline();
            let mut expired = route(&deadline, crate::route::STORAGE_BYTES);
            let original = Stop::Cancelled {
                cause: CancelCause::Deadline,
            };
            assert_eq!(producer_refusal(input, &expired).stop(), Some(&original));
            let expected = expired
                .route()
                .stop_record(original)
                .expect("a deadline has a portable record");
            let refused = replay(input, &mut expired);
            let Err(ReplayRefusal::Stopped(stop)) = refused else {
                panic!("the deadline stops replay: {refused:?}");
            };
            assert_eq!(stop, expected);
        });
    });
}
