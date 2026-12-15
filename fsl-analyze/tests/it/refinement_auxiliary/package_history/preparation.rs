// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native preparation funding for a history refinement's step receiver.

use std::sync::{Arc, Mutex};

use filament_contract_model::{
    CheckedTraversalBudgetError, NativeJoinBudget, NativeJoinCharge, NativeJoinChargeKind,
    NativeJoinLocus, NativeJoinLocusSource,
};
use filament_exact::{Cancel, CancelCause};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelSimulationRequest, PackageModelInput, PendingPackageForm};
use fsl_package::input_preparation::{InputPreparationFailure, InputPreparationStop};
use fsl_package::{AnalysisView, BarePackage, RefinementView};
use fsl_replay::{
    check_simulation_certificate, replay_refinement_trace, ClosureRefusal, IncompleteCause,
    ModelCheckLimits, OpenArgumentRows, PackageRefinement, PackageRefinementRefusal,
    ProtocolSystemsRefusal, RefinementReplayRequest, RefinementTraceSettlement, ReplayRefusal,
    SafetyOutcome, SimulationRefusal, TemporalCertificateCheck,
};
use ix_trace_rs::trace;

use super::{
    broken_last, certified, register_history, run, violated, with_admitted_package, Unit, World,
    LAST, UNLIMITED,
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

fn with_funded_input<'a, T>(
    package: &'a BarePackage<'a>,
    world: &World<'_>,
    work: u64,
    cancel: &Cancel,
    read: impl FnOnce(&PackageModelInput<'_>, &Mutex<NativeJoinBudget>, NativeJoinCharge) -> T,
) -> T {
    let simulation = world.concrete_request(UNLIMITED);
    let mut budget = NativeJoinBudget::new(work, u64::MAX);
    let input = PackageModelInput::of_protocol_refinements_cancellable(
        package,
        &[],
        simulation.packages,
        simulation.limits.normalization,
        cancel,
        &mut budget,
    )
    .expect("the original model input fits before history preparation");
    let prefix = budget.consumed();
    assert!(prefix.work > 0, "model input pays real native work");
    let budget = Arc::new(Mutex::new(budget));
    let input = input.with_reference_budget(Arc::clone(&budget), IdentityLimits::default());
    read(&input, &budget, prefix)
}

fn prepare<'a>(
    input: &'a PackageModelInput<'a>,
) -> Result<PackageRefinement<'a>, PackageRefinementRefusal> {
    let package = input.package();
    fsl_analyze::read_package_refinement(view(package), package, input, OpenArgumentRows::Refuse)
}

fn fitting_work(package: &BarePackage<'_>, world: &World<'_>) -> u64 {
    with_funded_input(
        package,
        world,
        u64::MAX,
        &Cancel::new(),
        |input, budget, prefix| {
            prepare(input).expect("funding reaches and projects the step receiver");
            let work = budget.lock().unwrap().consumed().work;
            assert!(work > prefix.work);
            work
        },
    )
}

fn producer_refusal(input: &PackageModelInput<'_>) -> Box<InputPreparationFailure> {
    match prepare(input) {
        Err(PackageRefinementRefusal::Preparation(failure)) => failure,
        Err(other) => panic!("preparation lost the original stop: {other:?}"),
        Ok(_) => panic!("the unfunded preparation completed"),
    }
}

fn assert_first_receiver_denial(
    failure: &InputPreparationFailure,
    budget: &Mutex<NativeJoinBudget>,
    prefix: NativeJoinCharge,
    complete_work: u64,
) -> CheckedTraversalBudgetError {
    let Some(InputPreparationStop::Native(
        original @ CheckedTraversalBudgetError::Exhausted {
            locus,
            denied,
            bound,
            paid,
        },
    )) = failure.stop()
    else {
        panic!("expected the first unpaid native charge: {failure:?}");
    };
    assert_eq!(
        locus,
        NativeJoinLocus {
            source: NativeJoinLocusSource::ReachedRow(0),
            form: "refinement-history-step-receiver",
        }
    );
    assert_eq!(denied.kind, NativeJoinChargeKind::Work);
    assert_eq!(bound, complete_work - 1);
    assert_eq!(paid, budget.lock().unwrap().consumed());
    assert!(
        paid.work > prefix.work,
        "the retained model prefix was continued"
    );
    assert_eq!(
        u128::from(paid.work) + denied.amount,
        u128::from(complete_work)
    );
    assert_eq!(
        failure.limit().expect("the original limit").setting(),
        fsl_foundation::Setting::I2WorkUnits
    );
    original
}

#[trace("FR-940-AC-67", "FR-149-AC-11")]
#[test]
fn funded_package_history_receiver_preserves_the_first_denial_in_producer_and_checker() {
    let unit = Unit::register();
    let world = unit.world(&register_history(LAST));
    let SafetyOutcome::Holds { certificate, .. } = run(&world) else {
        panic!("the genuine source refinement holds");
    };
    let limits = ModelCheckLimits::default();
    let simulation = world.concrete_request(UNLIMITED);
    with_admitted_package(world.package(), simulation.packages, |package| {
        let work = fitting_work(package, &world);
        let cancel = Cancel::new();
        let check = |input: &PackageModelInput<'_>, cancel: &Cancel| {
            let simulation = ModelSimulationRequest {
                input: input.input(),
                ..world.concrete_request(UNLIMITED)
            };
            check_simulation_certificate(
                &certified(&world, &simulation),
                &certificate,
                &limits,
                cancel,
            )
        };
        with_funded_input(package, &world, u64::MAX, &cancel, |input, _, _| {
            let checked = check(input, &cancel).expect("the funded package certificate checks");
            assert!(
                matches!(checked, TemporalCertificateCheck::Accepted),
                "{checked:?}"
            );
        });
        let producer = with_funded_input(
            package,
            &world,
            work - 1,
            &cancel,
            |input, budget, prefix| {
                assert_first_receiver_denial(&producer_refusal(input), budget, prefix, work)
            },
        );
        with_funded_input(
            package,
            &world,
            work - 1,
            &cancel,
            |input, budget, prefix| {
                let stopped = check(input, &cancel);
                let Err(SimulationRefusal::Subject(ClosureRefusal::RefinementPreparation(failure))) =
                    stopped
                else {
                    panic!("expected the independent checker to retain the original preparation stop: {stopped:?}");
                };
                assert_eq!(
                    assert_first_receiver_denial(&failure, budget, prefix, work),
                    producer
                );
            },
        );
        with_funded_input(
            package,
            &world,
            u64::MAX,
            &cancel,
            |input, budget, prefix| {
                cancel.cancel(CancelCause::Deadline);
                let failure = producer_refusal(input);
                assert!(
                    matches!(failure.stop(), Some(InputPreparationStop::Native(
                CheckedTraversalBudgetError::Cancelled { cause: CancelCause::Deadline, paid, .. }
            )) if paid == prefix),
                    "{failure:?}"
                );
                assert_eq!(budget.lock().unwrap().consumed(), prefix);
                let checked =
                    check(input, &cancel).expect("the original cancellation stops the checker");
                assert!(
                    matches!(
                        checked,
                        TemporalCertificateCheck::Stopped(IncompleteCause::Cancelled {
                            source: CancelCause::Deadline
                        })
                    ),
                    "{checked:?}"
                );
            },
        );
    });
}

#[trace("FR-940-AC-67", "FR-145-AC-9")]
#[test]
fn funded_package_history_replay_preserves_input_denial_and_cancellation() {
    let unit = Unit::register();
    let world = unit.world(&broken_last());
    let counterexample = violated(run(&world));
    let simulation = world.concrete_request(UNLIMITED);
    with_admitted_package(world.package(), simulation.packages, |package| {
        let replay = |input: &PackageModelInput<'_>| {
            let simulation = ModelSimulationRequest {
                input: input.input(),
                ..world.concrete_request(UNLIMITED)
            };
            let cancel = Cancel::new();
            replay_refinement_trace(
                &RefinementReplayRequest {
                    subject: certified(&world, &simulation),
                    limits: ModelCheckLimits::default(),
                    cancel: &cancel,
                    retained: None,
                },
                &counterexample,
            )
        };
        let work = fitting_work(package, &world);
        let cancel = Cancel::new();
        with_funded_input(package, &world, u64::MAX, &cancel, |input, _, _| {
            let result = replay(input).expect("the funded package replays");
            assert!(
                matches!(result, RefinementTraceSettlement::Reproduced { .. }),
                "{result:?}"
            );
        });
        with_funded_input(
            package,
            &world,
            work - 1,
            &cancel,
            |input, budget, prefix| {
                let refused = replay(input);
                let Err(ReplayRefusal::RefinementSubject(subject)) = refused else {
                    panic!("expected replay to retain the original preparation stop: {refused:?}");
                };
                let ProtocolSystemsRefusal::Package(package) = *subject else {
                    panic!("the denial belongs to package preparation: {subject:?}");
                };
                let PendingPackageForm::Preparation(failure) = *package else {
                    panic!("replay failed in another phase: {package:?}");
                };
                assert_first_receiver_denial(&failure, budget, prefix, work);
            },
        );
        with_funded_input(
            package,
            &world,
            u64::MAX,
            &cancel,
            |input, budget, prefix| {
                cancel.cancel(CancelCause::Deadline);
                let refused = replay(input);
                assert!(
                    matches!(
                        refused,
                        Err(ReplayRefusal::Cancelled(CancelCause::Deadline))
                    ),
                    "{refused:?}"
                );
                assert_eq!(budget.lock().unwrap().consumed(), prefix);
            },
        );
    });
}
