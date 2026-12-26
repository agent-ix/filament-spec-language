// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-487 (TC-1264): the `holds` atoms and `match` conjuncts of a hyper
//! clause are checked nodes, evaluated through the one clause evaluator over
//! ADR-023 section 8's vault (`crate::hyper_world`).

use crate::route::TestRoot;
use filament_checked::model::hyper::StepRead as EvaluatorStepRead;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId;
use filament_exact::{Refusal, Undefined};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::context::EvalContext;
use fsl_eval::hyper::{
    CheckedHyperLetters, CheckedStepMatch, HyperLetters, HyperSlot, MatchReading, StepLabel,
    StepMatch,
};
use fsl_eval::model_subject::AtomStop;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::{AtomReading, UndefinedCause};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::operation::operation_text;
use ix_trace_rs::trace;

use crate::hyper_witness::KERNEL_MOD_FUNCTION;
use crate::hyper_world::{
    assert_hyper_division_refused, input_of, instance, non_interference, Vault, World, EQUAL_INPUTS,
};

/// The one `holds` atom of the world's clause that is the `index`th.
fn atom(world: &World, index: usize) -> FormulaNodeId {
    let position = world
        .extra
        .clause
        .formula()
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, node)| matches!(node, FormulaNode::Holds))
        .nth(index)
        .expect("the atom exists")
        .0;
    FormulaNodeId::from_arena_index(position)
}

fn system(world: &World) -> ModelSystem<'_> {
    ModelSystem::new(world.subject().simulation, &mut TestRoot::new().exec())
        .expect("the subject admits")
}

/// The atom `atom` over the component states `states`, one per trace.
fn read(
    world: &World,
    atom: FormulaNodeId,
    states: &[&ModelSimState],
    exec: &mut EvalContext<'_>,
) -> Result<AtomReading, AtomStop> {
    let system = system(world);
    let evaluator_clause = &world.extra.evaluator_clause;
    let systems = vec![&system; evaluator_clause.quantifiers().len()];
    CheckedHyperLetters::new(&world.package, evaluator_clause, systems, exec)
        .expect("the letters admit")
        .atom(atom, &instance(), states, exec)
}

/// FR-487-AC-3: an atom is evaluated over the slots of its traces' components.
#[trace("TC-1264", "FR-487-AC-3")]
#[test]
fn an_atom_is_evaluated_over_its_components_and_is_deterministic() {
    let world = World::new(
        Vault::Secure,
        false,
        &[(0, 0), (0, 1)],
        &non_interference(EQUAL_INPUTS),
    );
    let system = system(&world);
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    let [low_zero, low_one] = &initial[..] else {
        panic!("two initial states");
    };
    let at = atom(&world, 0);
    let root = TestRoot::new();
    let mut exec = root.exec();
    assert_eq!(
        read(&world, at, &[low_zero, low_zero], &mut exec).expect("reads"),
        AtomReading::True
    );
    assert_eq!(
        read(&world, at, &[low_zero, low_one], &mut exec).expect("reads"),
        AtomReading::False
    );
    // Two equal calls give equal readings.
    assert_eq!(
        read(&world, at, &[low_zero, low_one], &mut exec).expect("reads"),
        read(&world, at, &[low_zero, low_one], &mut exec).expect("reads")
    );
    // A slot vector of the wrong length is a fault, with one observed
    // component for each trace so that only the slots are wrong.
    let environments = [ObjectEnvironment::default(), ObjectEnvironment::default()];
    let fault = world.package.evaluate_hyper_holds(
        &world.extra.clause,
        at,
        vec![HyperSlot::Bound(filament_exact::Value::Boolean(true))],
        &[&environments[0], &environments[1]],
        &mut exec,
    );
    assert!(
        matches!(&fault, Err(failure) if format!("{failure:?}").contains("hyper-atom-binds-one-value-per-slot")),
        "{fault:?}"
    );
}

/// FR-487-AC-12: an exact square root that is not representable refuses at
/// the checked hyper atom and reaches the letters boundary as the kernel
/// outcome.
#[trace("TC-1264", "FR-487-AC-12", "FR-397-AC-20")]
#[test]
fn an_exact_sqrt_refusal_reaches_the_hyper_atom_boundary() {
    let declaration = "hyper Root using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V \
         { always (holds(v.l @ a = v.l @ b) and \
         holds(filament::value::ieee::sqrt(float64(bits: 0x4000000000000000)) = \
         float64(bits: 0x3ff6a09e667f3bcd))) }";
    let world = World::new(Vault::Secure, false, &[(0, 0)], declaration);
    let system = system(&world);
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    let [state] = &initial[..] else {
        panic!("one initial state");
    };
    let root = TestRoot::new();
    let outcome = read(&world, atom(&world, 1), &[state, state], &mut root.exec());
    assert!(
        matches!(
            &outcome,
            Err(AtomStop::Refused(refusal))
                if matches!(refusal.as_ref(), ClauseOutcome::KernelRefused(
                    Refusal::IeeeNotExact { .. }
                ))
        ),
        "{outcome:?}"
    );
}

/// FR-487-AC-3: an atom whose Kernel-checked function divides by zero in one
/// component is undefined there.
#[trace("TC-1264", "FR-487-AC-3")]
#[test]
fn an_atom_dividing_by_zero_in_one_component_is_undefined() {
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &[(1, 0), (0, 0)],
        "hyper Divided using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V \
         { always holds(q(1 - v.h @ a) = q(1 - v.h @ b)) }",
        KERNEL_MOD_FUNCTION,
    );
    let system = system(&world);
    let initial = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs");
    let [high, low] = &initial[..] else {
        panic!("two initial states");
    };
    let root = TestRoot::new();
    assert_eq!(
        read(&world, atom(&world, 0), &[high, low], &mut root.exec()).expect("reads"),
        AtomReading::Undefined(UndefinedCause::Kernel(Undefined::DivisionByZero))
    );
}

/// a possibly-zero divisor in a declared hyper atom is refused by S3.
#[test]
fn an_unproved_hyper_atom_divisor_is_refused_at_s3() {
    assert_hyper_division_refused(
        "hyper Divided using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V \
         { always holds(1 mod (1 - v.h @ a) = 1 mod (1 - v.h @ b)) }",
        "1 - v.h @ a",
    );
}

/// QSL-2331: when an expression has two divisors, the refusal names
/// the later divisor whose nonzero proof failed, not the earlier proven one.
#[test]
fn a_later_unproved_divisor_gets_its_own_source_span() {
    assert_hyper_division_refused(
        "function positive using v(): Int[1, 1] pure { 1 }\n\
         hyper Divided using inf over behaviours (v: V::Vault) \
         forall trace a of V forall trace b of V \
         match { 1 mod positive() = 1 mod (if present(b.step.Vault::step.i) then \
         value(b.step.Vault::step.i) else 0) } \
         { holds(v.h @ a != v.h @ b) and always holds(v.l @ a = v.l @ b) }",
        "if present(b.step.Vault::step.i) then value(b.step.Vault::step.i) else 0",
    );
}

/// The `step(0)` and `step(1)` transitions out of the first initial state of
/// `world`.
fn steps(world: &World) -> (ModelTransition, ModelTransition) {
    let system = system(world);
    let state = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let mut found = [None, None];
    for (transition, _) in system
        .successors(&state, &mut TestRoot::new().exec())
        .expect("expands")
        .successors
    {
        match input_of(&StepLabel::Operation(&transition)) {
            Some(0) => found[0] = Some(transition),
            Some(1) => found[1] = Some(transition),
            _ => {}
        }
    }
    let [Some(zero), Some(one)] = found else {
        panic!("step(0) and step(1) are enabled");
    };
    (zero, one)
}

fn universal(
    world: &World,
    labels: &[StepLabel<'_>],
    exec: &mut EvalContext<'_>,
) -> Result<MatchReading, fsl_eval::hyper::MatchIncomplete> {
    CheckedStepMatch::new(&world.package, &world.extra.clause).universal(&instance(), labels, exec)
}

/// FR-487-AC-4: the `match` conjuncts read the labels of a joint step in
/// order and stop at the first that does not hold.
#[trace("TC-1264", "FR-487-AC-4")]
#[test]
fn the_match_conjuncts_are_evaluated_in_order_and_short_circuit() {
    let world = World::new(
        Vault::Secure,
        false,
        &[(0, 0)],
        &non_interference(EQUAL_INPUTS),
    );
    let (zero, one) = steps(&world);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let mut both = |a: StepLabel<'_>, b: StepLabel<'_>| {
        universal(&world, &[a, b], &mut exec).expect("complete")
    };
    assert!(matches!(
        both(StepLabel::Operation(&zero), StepLabel::Operation(&zero)),
        MatchReading::Holds
    ));
    assert!(matches!(
        both(StepLabel::Stutter, StepLabel::Stutter),
        MatchReading::Holds
    ));
    assert!(matches!(
        both(StepLabel::Operation(&zero), StepLabel::Operation(&one)),
        MatchReading::Fails
    ));
    assert!(matches!(
        both(StepLabel::Operation(&zero), StepLabel::Stutter),
        MatchReading::Fails
    ));
}

/// FR-487 "Evaluating a match conjunct": a conjunct without a value ends the
/// reading at that conjunct.
#[trace("TC-1264")]
#[test]
fn a_conjunct_without_a_value_ends_the_reading_there() {
    let divided = "match { a.step.op = b.step.op and \
         a.step.Vault::step.i = b.step.Vault::step.i and \
         (if present(a.step.Vault::step.i) then q(value(a.step.Vault::step.i)) else 0) = 0 }";
    let world = World::new_with_kernel_function(
        Vault::Secure,
        false,
        &[(0, 0)],
        &non_interference(divided),
        KERNEL_MOD_FUNCTION,
    );
    let (zero, one) = steps(&world);
    let root = TestRoot::new();
    assert!(matches!(
        universal(
            &world,
            &[StepLabel::Operation(&zero), StepLabel::Operation(&zero)],
            &mut root.exec()
        )
        .expect("complete"),
        MatchReading::Undefined {
            conjunct: 2,
            cause: UndefinedCause::Kernel(Undefined::DivisionByZero)
        }
    ));
    // Over `(step(0), step(1))` the second conjunct fails first, so the
    // third is never read.
    let labels = [StepLabel::Operation(&zero), StepLabel::Operation(&one)];
    assert!(matches!(
        universal(&world, &labels, &mut root.exec()).expect("complete"),
        MatchReading::Fails
    ));
}

/// a possibly-zero divisor in a declared match conjunct is refused by
/// S3 at the divisor expression.
#[trace("TC-1264")]
#[test]
fn an_unproved_match_divisor_is_refused_at_s3() {
    let divided = "match { a.step.op = b.step.op and \
         a.step.Vault::step.i = b.step.Vault::step.i and \
         (if present(a.step.Vault::step.i) then 1 mod value(a.step.Vault::step.i) else 0) = 0 }";
    assert_hyper_division_refused(&non_interference(divided), "value(a.step.Vault::step.i)");
}

/// FR-487-AC-11: a call in a conjunct receives the step's argument as an
/// option, present for a `step` and absent for a stutter.
#[trace("TC-1264", "FR-487-AC-11")]
#[test]
fn a_call_in_a_conjunct_receives_the_argument_as_an_option() {
    let contracts = "post Step using v on V::Vault::step { self.l = i }\n\
         function hasInput using v(x: Option<Int[0, 1]>): Boolean pure { present(x) }\n";
    let world = World::new(
        Vault::Custom(contracts),
        false,
        &[(0, 0)],
        &non_interference("match { hasInput(a.step.Vault::step.i) }"),
    );
    let (_, one) = steps(&world);
    let [conjunct] = world.extra.clause.mu_universal() else {
        panic!("one conjunct");
    };
    assert_eq!(conjunct.slots().len(), 1);
    let root = TestRoot::new();
    let mut exec = root.exec();
    assert!(matches!(
        universal(
            &world,
            &[StepLabel::Operation(&one), StepLabel::Operation(&one)],
            &mut exec
        )
        .expect("complete"),
        MatchReading::Holds
    ));
    assert!(matches!(
        universal(&world, &[StepLabel::Stutter, StepLabel::Stutter], &mut exec).expect("complete"),
        MatchReading::Fails
    ));
}

/// The `Vault` operations out of the first initial state of a vault with
/// `reset`: the transition of each of `step(0)` and `reset`.
fn reset_step(world: &World) -> ModelTransition {
    let system = system(world);
    let state = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    system
        .successors(&state, &mut TestRoot::new().exec())
        .expect("expands")
        .successors
        .into_iter()
        .map(|(transition, _)| transition)
        .find(|transition| transition.operation().contains("/Vault/reset\""))
        .expect("reset is enabled")
}

/// FR-487 "Lowered form" and FR-172 "Match": a label constant compares equal to exactly the
/// steps of its operation, and `V::Vault::step != a.step.op` holds at the
/// joint steps at which `a.step.op != V::Vault::step` does.
#[trace("TC-1264")]
#[test]
fn a_label_constant_equals_the_operation_text_of_its_steps() {
    let clause = |conjunct: &str| {
        World::new(
            Vault::Secure,
            true,
            &[(0, 0)],
            &non_interference(&format!("match {{ {conjunct} }}")),
        )
    };
    let equal = clause("a.step.op = V::Vault::step and b.step.op = stutter");
    let unequal = clause("a.step.op != V::Vault::step");
    let mirrored = clause("V::Vault::step != a.step.op");
    let (zero, _) = steps(&equal);
    let reset = reset_step(&equal);
    let reading = |world: &World, a: StepLabel<'_>, b: StepLabel<'_>| {
        universal(world, &[a, b], &mut TestRoot::new().exec()).expect("complete")
    };
    for (a, expected_equal) in [
        (StepLabel::Operation(&zero), true),
        (StepLabel::Operation(&reset), false),
        (StepLabel::Stutter, false),
    ] {
        let holds = |reading: MatchReading| matches!(reading, MatchReading::Holds);
        assert_eq!(
            holds(reading(&equal, a, StepLabel::Stutter)),
            expected_equal
        );
        let unequal_reading = holds(reading(&unequal, a, StepLabel::Stutter));
        assert_eq!(unequal_reading, !expected_equal);
        assert_eq!(
            holds(reading(&mirrored, a, StepLabel::Stutter)),
            unequal_reading
        );
    }
}

/// FR-487 "Lowered form": the operation text a label constant lowers to is
/// the text the model's system gives the operation.
#[trace("TC-1264")]
#[test]
fn the_lowered_operation_text_is_the_text_of_the_model_s_transitions() {
    let world = World::new(
        Vault::Secure,
        true,
        &[(0, 0)],
        &non_interference(EQUAL_INPUTS),
    );
    let system = system(&world);
    let state = system
        .try_initial(&mut TestRoot::new().exec())
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let successors = system
        .successors(&state, &mut TestRoot::new().exec())
        .expect("expands")
        .successors;
    assert!(!successors.is_empty());
    let Some(EvaluatorStepRead::Argument(read)) =
        world.extra.clause.mu_universal()[1].slots().first()
    else {
        panic!("an argument read");
    };
    let text = system
        .operation_text_of(read.operation())
        .expect("the model declares the operation");
    assert_eq!(
        operation_text(read.operation()).expect("the checked operation identity encodes"),
        text
    );
    assert!(successors
        .iter()
        .any(|(transition, _)| transition.operation() == text));
}
