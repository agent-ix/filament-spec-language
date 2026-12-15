// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whole-refinement safety and certificate checks over admitted history rows.

use filament_exact::Cancel;
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::{ModelSimulationRequest, PackageModelInput};
use fsl_package::AnalysisView;
use fsl_replay::{
    EvalFailure, ModelCheckLimits, OpenArgumentRows, PackageRefinement, RefinementFailure,
    SafetyOutcome, SafetyUndecided, Undetermined,
};
use ix_trace_rs::trace;

use super::{history_row, register_key, run, violated};
use crate::refinement_aux::{register_history, Unit, World, INV, LAST, PARITY, UNLIMITED, WRITES};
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
    check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement,
            concrete: ModelSubject {
                simulation: ModelSimulationRequest {
                    input: input.input(),
                    ..world.concrete_request(UNLIMITED)
                },
                proof_bounds: Vec::new(),
            },
            abstract_package: input,
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &Cancel::new(),
    )
    .expect("the package refinement runs")
    .safety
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
    assert!(certificate.positions.iter().any(|left| {
        certificate.positions.iter().any(|right| {
            left.concrete == right.concrete
                && left.abstract_states == right.abstract_states
                && left.history != right.history
        })
    }));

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
    });
}
