// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole-refinement safety and certificate checks over admitted history rows.

mod allocation;
mod preparation;

use filament_exact::{Cancel, CancelCause, Integer, LimitKind, ScalarLimits, Value};
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSimulationRequest, PackageModelInput};
use fsl_eval::simulation::ExplorationLimits;
use fsl_package::AnalysisView;
use fsl_replay::{
    check_simulation_certificate, replay_refinement_trace, CertificateRule, EvalFailure,
    IncompleteCause, ModelCheckLimit, ModelCheckLimits, OpenArgumentRows, PackageRefinement,
    ReachedLimit, RefinementFailure, RefinementRead, RefinementReplayRequest,
    RefinementTraceSettlement, RefinementWorld, SafetyOutcome, SafetyUndecided,
    SimulationCertificateRequest, StepRejection, TemporalCertificateCheck, Undetermined,
};
use ix_trace_rs::trace;

use super::{broken_last, history_row, register_key, run, violated};
use crate::refinement_aux::{
    int, register_history, Unit, World, INV, LAST, PARITY, UNLIMITED, WRITES,
};
use crate::refinement_package_route::with_admitted_package;

fn with_package_history<T>(
    world: &World<'_>,
    body: impl FnOnce(&PackageModelInput<'_>, &PackageRefinement<'_>) -> T,
) -> T {
    let simulation = world.concrete_request(UNLIMITED);
    with_admitted_package(world.package(), simulation.packages, |bare| {
        let declaration = bare
            .package()
            .resolved_graph()
            .nodes
            .iter()
            .find(|node| node.semantic_form.as_ref() == "refinement")
            .expect("the emitted RegisterHistory declaration");
        let view = bare
            .refinement_with_fairness(&declaration.node_id)
            .expect("the admitted RegisterHistory view");
        let input =
            PackageModelInput::of(bare, simulation.packages, simulation.limits.normalization)
                .expect("the admitted RegisterHistory model input");
        let refinement =
            fsl_analyze::read_package_refinement(view, bare, &input, OpenArgumentRows::Refuse)
                .expect("the admitted RegisterHistory refinement");
        body(&input, &refinement)
    })
}

fn run_package(
    world: &World<'_>,
    input: &PackageModelInput<'_>,
    refinement: &PackageRefinement<'_>,
) -> SafetyOutcome {
    run_over(
        world,
        Some((input, refinement)),
        ModelCheckLimits::default(),
        UNLIMITED,
        &Cancel::new(),
    )
}

fn run_over(
    world: &World<'_>,
    package: Option<(&PackageModelInput<'_>, &PackageRefinement<'_>)>,
    limits: ModelCheckLimits,
    meter: ScalarLimits,
    cancel: &Cancel,
) -> SafetyOutcome {
    let source = world.refinement();
    let mut simulation = world.concrete_request(meter);
    let (owner, refinement): (&dyn RefinementWorld, &dyn RefinementRead) = match package {
        Some((input, refinement)) => {
            simulation.input = input.input();
            (input, refinement)
        }
        None => (world.package(), &source),
    };
    check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement,
            concrete: ModelSubject {
                simulation,
                proof_bounds: Vec::new(),
            },
            abstract_package: owner,
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth: None,
            limits,
            retained: None,
        },
        cancel,
    )
    .expect("the package refinement runs")
    .safety
}

fn certified<'a>(
    world: &World<'_>,
    simulation: &ModelSimulationRequest<'a>,
) -> SimulationCertificateRequest<'a> {
    SimulationCertificateRequest {
        concrete_protocol_binding: None,
        abstract_protocol_binding: None,
        concrete: fsl_analyze::analyze::checked_subject(simulation, Vec::new())
            .expect("the concrete input names its checked package"),
        refinement: "RegisterHistory".to_owned(),
        abstract_initial: vec![world.abstract_initial()].into(),
    }
}

#[trace("TC-547", "FR-142-AC-4")]
#[test]
fn register_history_holds_over_four_product_states_on_both_routes() {
    let unit = Unit::register();
    let world = unit.world(&register_history(LAST));
    let SafetyOutcome::Holds { certificate, stats } = run(&world) else {
        panic!("RegisterHistory holds from source");
    };
    assert_eq!(stats.product_states, 4);

    with_package_history(&world, |input, refinement| {
        let package = run_package(&world, input, refinement);
        let SafetyOutcome::Holds {
            certificate: package_certificate,
            stats: package_stats,
        } = package
        else {
            panic!("RegisterHistory holds from the package: {package:?}");
        };
        assert_eq!(package_stats, stats);
        assert_eq!(package_certificate, certificate);
    });
}

#[trace("TC-547", "FR-142-AC-4")]
#[trace("TC-554", "FR-142-AC-8")]
#[test]
fn register_history_failing_update_names_its_row_on_both_routes() {
    let unit = Unit::register();
    let undefined = unit.world(&register_history(&format!("{LAST}\n{INV}")));
    let counterexample = violated(run(&undefined));
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::Undefined {
            position: 1,
            row: history_row(&unit, "inv"),
        })
    );

    let world = unit.world(&register_history(&format!("{LAST}\n{WRITES}")));
    let assert_writes = |outcome| {
        let SafetyOutcome::Undecided {
            cause: SafetyUndecided::Undetermined(Undetermined::Mapping(undetermined)),
            stats,
        } = outcome
        else {
            panic!("the second write leaves writes outside its type: {outcome:?}");
        };
        let fsl_replay::MappingUndetermined { row, object, cause } = *undetermined;
        assert_eq!(row, history_row(&unit, "writes"));
        assert_eq!(object, Some(register_key(&unit)));
        assert!(matches!(cause, EvalFailure::OutOfType), "{cause:?}");
        stats
    };
    let stats = assert_writes(run(&world));
    with_package_history(&world, |input, refinement| {
        assert_eq!(assert_writes(run_package(&world, input, refinement)), stats);
    });
    with_package_history(&undefined, |input, refinement| {
        assert_eq!(
            violated(run_package(&undefined, input, refinement)),
            counterexample
        );
    });
}

#[trace("TC-556", "FR-149-AC-11")]
#[test]
fn register_history_certifies_positions_that_differ_only_by_history_on_both_routes() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{PARITY}")));
    let SafetyOutcome::Holds { certificate, stats } = run(&world) else {
        panic!("RegisterHistory with parity holds from source");
    };
    assert_eq!(stats.product_states, 8);
    let positions = &certificate.positions;
    let (first, second) = positions
        .iter()
        .enumerate()
        .find_map(|(first, left)| {
            positions
                .iter()
                .enumerate()
                .skip(first + 1)
                .find_map(|(second, right)| {
                    (left.concrete == right.concrete
                        && left.abstract_states == right.abstract_states
                        && left.history != right.history)
                        .then_some((first, second))
                })
        })
        .expect("two positions differ only in history");
    let mut missing_history = (*certificate).clone();
    missing_history.positions[second].history = positions[first].history.clone();
    assert_certificate_check(
        certified(&world, &world.concrete_request(UNLIMITED)),
        &certificate,
        &missing_history,
    );

    with_package_history(&world, |input, refinement| {
        let package = run_package(&world, input, refinement);
        let SafetyOutcome::Holds {
            certificate: package_certificate,
            stats: package_stats,
        } = package
        else {
            panic!("RegisterHistory with parity holds from the package: {package:?}");
        };
        assert_eq!(package_stats, stats);
        assert_eq!(package_certificate, certificate);
        let simulation = ModelSimulationRequest {
            input: input.input(),
            ..world.concrete_request(UNLIMITED)
        };
        assert_certificate_check(
            certified(&world, &simulation),
            &package_certificate,
            &missing_history,
        );
    });
}

fn assert_certificate_check(
    request: SimulationCertificateRequest<'_>,
    certificate: &fsl_replay::SimulationCertificate,
    missing_history: &fsl_replay::SimulationCertificate,
) {
    let limits = ModelCheckLimits::default();
    let cancel = Cancel::new();
    let accepted = check_simulation_certificate(&request, certificate, &limits, &cancel)
        .expect("the certificate checks");
    assert!(
        matches!(accepted, TemporalCertificateCheck::Accepted),
        "{accepted:?}"
    );
    let rejected = check_simulation_certificate(&request, missing_history, &limits, &cancel)
        .expect("the certificate with a changed history key checks");
    let TemporalCertificateCheck::Rejected(rejection) = rejected else {
        panic!("the changed history key is rejected: {rejected:?}");
    };
    assert_eq!(rejection.rule, CertificateRule::PostDiffers);
}

#[trace("TC-547", "FR-142-AC-4")]
#[trace("TC-550", "FR-145-AC-1")]
#[test]
fn register_history_replay_recomputes_the_bad_update_on_both_routes() {
    let unit = Unit::register();
    let world = unit.world(&broken_last());
    let SafetyOutcome::Violated {
        counterexample,
        stats,
    } = run(&world)
    else {
        panic!("the wrong history update is refuted from source");
    };
    assert_eq!(counterexample.prefix.len(), 1);
    assert!(matches!(
        counterexample.refinement,
        Some(RefinementFailure::AbstractStepRejected {
            position: 1,
            cause: StepRejection::Postcondition,
            ..
        })
    ));
    assert_replayed(
        &unit,
        certified(&world, &world.concrete_request(UNLIMITED)),
        &counterexample,
    );
    with_package_history(&world, |input, refinement| {
        let SafetyOutcome::Violated {
            counterexample: package_counterexample,
            stats: package_stats,
        } = run_package(&world, input, refinement)
        else {
            panic!("the wrong history update is refuted from the package");
        };
        assert_eq!(package_counterexample, counterexample);
        assert_eq!(package_stats, stats);
        let simulation = ModelSimulationRequest {
            input: input.input(),
            ..world.concrete_request(UNLIMITED)
        };
        assert_replayed(&unit, certified(&world, &simulation), &counterexample);
    });
}

fn assert_replayed(
    unit: &Unit,
    subject: SimulationCertificateRequest<'_>,
    counterexample: &fsl_replay::TemporalCounterexample<fsl_replay::ConcreteTransition>,
) {
    let result = replay_refinement_trace(
        &RefinementReplayRequest {
            subject,
            limits: ModelCheckLimits::default(),
            cancel: &Cancel::new(),
            retained: None,
        },
        counterexample,
    )
    .expect("the counterexample replays");
    let RefinementTraceSettlement::Reproduced { failure, mapped } = result else {
        panic!("the wrong history update reproduces: {result:?}");
    };
    assert_eq!(Some(&failure), counterexample.refinement.as_ref());
    let fields = |state: &fsl_semantics::model::state::ModelState| {
        let object = &state.populations[&unit.abstract_key("regs")]["r"];
        ["Register/value", "Register/prev"].map(|field| {
            let Value::Integer(value) = &object.fields[&unit.abstract_key(field)] else {
                panic!("mapped Register field {field} is an integer");
            };
            value.clone()
        })
    };
    assert_eq!(
        mapped.iter().map(fields).collect::<Vec<_>>(),
        [
            [Integer::from(0_i64), Integer::from(0_i64)],
            [Integer::from(1_i64), Integer::from(1_i64)]
        ]
    );
}

#[trace("TC-547", "FR-142-AC-7")]
#[test]
fn register_history_retains_the_first_limit_and_cancellation_on_both_routes() {
    let unit = Unit::register();
    let world = unit.world(&register_history(LAST));
    let limits = ModelCheckLimits {
        limits: ExplorationLimits {
            max_states: 2,
            max_transitions: 1,
        },
        ..ModelCheckLimits::default()
    };
    let live = Cancel::new();
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    let stopped = |safety| {
        let SafetyOutcome::Stopped {
            cause,
            limit,
            stats,
        } = safety
        else {
            panic!("the refinement stops: {safety:?}");
        };
        (cause, limit, stats)
    };
    with_package_history(&world, |input, refinement| {
        for cancel in [&live, &cancelled] {
            let (source_cause, source_limit, source_stats) =
                stopped(run_over(&world, None, limits, UNLIMITED, cancel));
            let (package_cause, package_limit, package_stats) = stopped(run_over(
                &world,
                Some((input, refinement)),
                limits,
                UNLIMITED,
                cancel,
            ));
            if cancel.cause().is_some() {
                assert!(matches!(
                    source_cause,
                    IncompleteCause::Cancelled {
                        source: CancelCause::Requested
                    }
                ));
                assert!(matches!(
                    package_cause,
                    IncompleteCause::Cancelled {
                        source: CancelCause::Requested
                    }
                ));
                assert_eq!(source_limit, None);
            } else {
                assert!(matches!(source_cause, IncompleteCause::ResourceExhausted));
                assert!(matches!(package_cause, IncompleteCause::ResourceExhausted));
                assert_eq!(
                    source_limit,
                    Some(ReachedLimit {
                        limit: ModelCheckLimit::MaxTransitions,
                        value: 1
                    })
                );
            }
            assert_eq!(package_limit, source_limit);
            assert_eq!(package_stats, source_stats);
        }
    });
}

#[trace("FR-138-AC-10")]
#[test]
fn register_history_reports_the_first_undefined_update_in_canonical_order() {
    let unit = Unit::register();
    let alpha = INV.replace(".inv", ".alpha");
    let omega = INV.replace(".inv", ".omega");
    for (first, second) in [(&alpha, &omega), (&omega, &alpha)] {
        let world = unit.world(&register_history(&format!("{LAST}\n{first}\n{second}")));
        let source = violated(run(&world));
        assert_eq!(
            source.refinement,
            Some(RefinementFailure::Undefined {
                position: 1,
                row: history_row(&unit, "alpha"),
            })
        );
        with_package_history(&world, |input, refinement| {
            assert_eq!(violated(run_package(&world, input, refinement)), source);
        });
    }
}

#[trace("FR-138-AC-12")]
#[test]
fn register_history_retains_the_exact_denied_charge_in_either_authored_order() {
    const WORK: u64 = 32;
    let unit = Unit::register();
    let cheap = "history Impl::Register.alpha : Int[0, 1] = 0 { on Impl::Register::write : pre(self.value); }";
    let heavy = format!("history Impl::Register.omega : Int[0, 1] = 0 {{ on Impl::Register::write : pre(self.value){}; }}", " + 0".repeat(48));
    let meter = ScalarLimits {
        work_units: WORK,
        ..UNLIMITED
    };
    let limits = ModelCheckLimits::default();
    let cancel = Cancel::new();
    let denied = |safety| {
        let SafetyOutcome::Undecided {
            cause: SafetyUndecided::Undetermined(Undetermined::Mapping(undetermined)),
            stats,
        } = safety
        else {
            panic!("the long history update exhausts its meter: {safety:?}");
        };
        let fsl_replay::MappingUndetermined { row, object, cause } = *undetermined;
        assert_eq!(row, history_row(&unit, "omega"));
        assert_eq!(object, Some(register_key(&unit)));
        let EvalFailure::Evaluation(outcome) = cause else {
            panic!("the history update reached an evaluator limit: {cause:?}");
        };
        let ClauseOutcome::Incomplete(denial) = *outcome else {
            panic!("the evaluator reports the original denied charge: {outcome:?}");
        };
        assert_eq!(denial.limit_kind, LimitKind::WorkUnits);
        assert_eq!(denial.limit, WORK);
        assert!(denial.consumed <= WORK);
        assert!(denial.next_charge > Integer::from(WORK - denial.consumed));
        (denial, stats)
    };
    let mut canonical_denial = None;
    for (first, second) in [(cheap, heavy.as_str()), (heavy.as_str(), cheap)] {
        let world = unit.world(&register_history(&format!("{LAST}\n{first}\n{second}")));
        let source = denied(run_over(&world, None, limits, meter, &cancel));
        with_package_history(&world, |input, refinement| {
            let package = denied(run_over(
                &world,
                Some((input, refinement)),
                limits,
                meter,
                &cancel,
            ));
            assert_eq!(package, source);
        });
        assert_eq!(
            canonical_denial.get_or_insert_with(|| source.clone()),
            &source
        );
    }
}

#[trace("FR-138-AC-13")]
#[test]
fn register_history_shared_expression_retains_each_operation_identity() {
    use fsl_replay::refinement::{initial_history, open_systems, step_history};
    use fsl_replay::MappingFailure;

    let unit = Unit::registers(&["r"], &["r"], crate::refinement_aux::Shape::Peeker);
    let body = register_history(&format!(
        "{LAST}\nhistory Impl::Register.shared : Int[0, 1] = 0 {{\n\
         on Impl::Register::write : 1 mod pre(self.value);\n\
         on Impl::Register::peek : 1 mod pre(self.value);\n\
         }}"
    ))
    .replace(
        "step Impl::Register::write",
        "step Impl::Register::peek -> stutter;\nstep Impl::Register::write",
    );
    let world = unit.world(&body);
    fn assert_updates(
        unit: &Unit,
        world: &World<'_>,
        owner: &dyn RefinementWorld,
        refinement: &dyn RefinementRead,
        simulation: ModelSimulationRequest<'_>,
    ) {
        let systems = open_systems(
            refinement,
            &simulation,
            owner,
            vec![world.abstract_initial()],
        )
        .expect("the refinement systems open");
        let pre = world.concrete_state(&[("value", int(0))]);
        let history = initial_history(refinement, &systems.concrete, &pre);
        let expansion = systems
            .concrete
            .expand_state(&pre)
            .expect("the register expands");
        for operation in ["Register/write", "Register/peek"] {
            let key = unit.concrete_key(operation);
            let operation = fsl_eval::simulation::model::operation_identity_text(&key)
                .expect("the operation has a transition identity");
            let (transition, post) = expansion
                .successors
                .iter()
                .find(|(transition, _)| transition.operation() == operation)
                .expect("the operation has a concrete successor");
            let result = step_history(
                refinement,
                &systems.concrete,
                &history,
                &pre,
                transition,
                post,
            );
            let Err(MappingFailure::Undefined { row, object, cause }) = result else {
                panic!("the shared update is undefined for {operation}: {result:?}");
            };
            assert_eq!(
                row,
                fsl_replay::MappingRowRef::History {
                    object_type: unit.concrete_key("Register"),
                    field: "shared".to_owned(),
                    operation: key,
                }
            );
            assert_eq!(object, Some(register_key(unit)));
            assert_eq!(
                *cause,
                fsl_eval::temporal::UndefinedCause::Kernel(
                    filament_exact::Undefined::DivisionByZero
                )
            );
        }
    }
    assert_updates(
        &unit,
        &world,
        world.package(),
        &world.refinement(),
        world.concrete_request(UNLIMITED),
    );
    with_package_history(&world, |input, refinement| {
        let simulation = ModelSimulationRequest {
            input: input.input(),
            ..world.concrete_request(UNLIMITED)
        };
        assert_updates(&unit, &world, input, refinement, simulation);
    });
}
