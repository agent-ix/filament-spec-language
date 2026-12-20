// SPDX-License-Identifier: AGPL-3.0-or-later
//! State, terminal and claim entries over the same admitted counter states.

use crate::support::route;
use super::*;
use filament_checked::model::terminal::TerminalDeclaration;
use filament_eval::FamilyOutcome;
use filament_exact::Outcome as ValueOutcome;
use fsl_eval::value::{
    evaluate_state_predicate, evaluate_terminal_predicate, CheckedPackageEvaluation,
};
use fsl_foundation::QualifiedName;
use fsl_semantics::model::observation::{AdmittedObservations, SelfKind};

#[test]
fn clause_terminal_and_claim_entries_read_the_actual_current_state() {
    let mut world = world(
        vec![increment()],
        "\
        terminal Done using v on M when { self.value = 1 };\n\
        possible One using v over (c: M::Counter) { c.value = 1 }\n\
        invariant OneNow using v on M::Counter at current { self.value = 1 }\n",
    );
    for value in [0, 1] {
        let snapshot = world.start(&format!("value-{value}"), &[Obj("c1", value, 0, None)]);
        let system = system(&world, vec![snapshot], &["c1"]);
        let initial = system
            .try_initial(&mut route::root(&route::bounds()))
            .expect("the fixture native initial domain constructs");
        let [initial] = initial.as_slice() else {
            panic!("one admitted initial state");
        };
        let current = world
            .model()
            .observation(
                initial.state(),
                DocumentRef {
                    authority: "test".to_owned(),
                    identity: format!("current-{value}"),
                },
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("the actual checked model admits the current observation");
        let reference = world.reference("c1");
        let TerminalDeclaration::When(terminal) = world
            .package
            .checker_record()
            .terminal("M")
            .expect("the selected model has its terminal declaration")
            .declaration()
        else {
            panic!("the authored terminal predicate is retained");
        };
        let (_, target) = fsl_semantics::source::node_predicates(
            world
                .package
                .checked()
                .state_graph_claims()
                .iter()
                .find(|claim| claim.name() == "One")
                .expect("the authored claim checks")
                .form(),
        );
        let predicate = target
            .predicate_body()
            .expect("the target has a checked body");
        let terminal_meter_bounds = route::bounds();
        let mut terminal_meter = route::root(&terminal_meter_bounds);
        let terminal = evaluate_terminal_predicate(
            &world.package,
            terminal,
            &current.environment,
            Some(reference.clone()),
            &mut terminal_meter,
        )
        .expect("the real terminal entry runs");
        let claim_meter_bounds = route::bounds();
        let mut claim_meter = route::root(&claim_meter_bounds);
        let claim = evaluate_state_predicate(
            &world.package,
            predicate,
            &current.environment,
            Some(reference.clone()),
            &mut claim_meter,
        )
        .expect("the real state-predicate entry runs");
        let observations = AdmittedObservations {
            usage: Default::default(),
            clause: world
                .package
                .checked()
                .state_clause("OneNow")
                .unwrap()
                .identity()
                .clone(),
            current: Some(current),
            pre: None,
            post: None,
            self_object: reference,
            self_population: None,
            value_origins: Default::default(),
            invocation: None,
            self_kind: SelfKind::Object,
            receiver_pre: None,
            receiver_post: None,
            parameters: Vec::new(),
            result: None,
            created: Vec::new(),
            deleted: Vec::new(),
        };
        let clause_meter_bounds = route::bounds();
        let mut clause_meter = route::root(&clause_meter_bounds);
        let clause = world
            .package
            .evaluate_clause(
                &QualifiedName::unqualified("OneNow", &route::bounds(), &route::builder(route::STORAGE_BYTES)).unwrap(),
                &observations,
                &mut clause_meter,
            )
            .expect("the actual state-clause entry runs");
        assert_eq!(
            clause.reads().len(),
            1,
            "the single field read has one trail entry"
        );
        let path = clause.reads()[0]
            .path
            .as_ref()
            .expect("the field has its actual object path");
        assert_eq!(path.observation.authority, "test");
        assert_eq!(path.observation.identity, format!("current-{value}"));
        assert_eq!(
            path.subject,
            filament_semantic_value::value_path::ValuePathSubject::Object(world.reference("c1"))
        );
        assert!(
            matches!(path.steps.as_slice(), [filament_semantic_value::value_path::ValuePathStep::Member(name)] if name == "value")
        );
        for result in [terminal, claim, clause.evaluation] {
            let FamilyOutcome::Evaluated(ValueOutcome::Completed(Value::Boolean(actual))) =
                result.outcome
            else {
                panic!("the predicate must complete: {:?}", result.outcome);
            };
            assert_eq!(actual, value == 1, "current counter value {value}");
        }
        for meter in [&terminal_meter, &claim_meter, &clause_meter] {
            assert!(!meter.charge_log_truncated());
            assert!(
                meter
                    .admitted_charges()
                    .iter()
                    .any(|c| c.point == ChargePoint::ModelNavigate),
                "the actual field read must be metered"
            );
        }
        // Route parity is distinct from independent-evaluator comparison.
        assert_eq!(
            terminal_meter.admitted_charges(),
            claim_meter.admitted_charges()
        );
        assert_eq!(
            terminal_meter.admitted_charges(),
            clause_meter.admitted_charges()
        );
    }
}

#[test]
fn rewards_run_the_checked_arithmetic_and_charge_the_kernel_operations() {
    let world = world(
        vec![increment()],
        "reward cost on M::Counter::increment = 2 + 3;",
    );
    let [reward] = world.package.checked().probabilistic_model().rewards() else {
        panic!("one actual checked reward");
    };
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    let evaluation =
        fsl_eval::value::evaluate_reward(&world.package, reward, Vec::new(), &mut meter)
            .expect("the real checked reward runs");
    let FamilyOutcome::Evaluated(ValueOutcome::Completed(Value::Integer(actual))) =
        evaluation.outcome
    else {
        panic!("the reward must complete: {:?}", evaluation.outcome);
    };
    assert_eq!(actual, filament_exact::Integer::from(5_i64));
    let kernel_meter_bounds = route::bounds();
    let mut kernel_meter = route::root(&kernel_meter_bounds);
    let two = filament_exact::Integer::from(2_i64);
    let three = filament_exact::Integer::from(3_i64);
    let expected = filament_exact::evaluate_integer_arithmetic(
        filament_exact::IntegerArithmetic::Add(&two, &three),
        None,
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    );
    let ValueOutcome::Completed(expected) = expected else {
        panic!("the direct kernel add completes");
    };
    assert_eq!(actual, expected);
    assert!(!meter.charge_log_truncated());
    assert!(!kernel_meter.admitted_charges().is_empty());
    assert_eq!(meter.admitted_charges(), kernel_meter.admitted_charges());
}
