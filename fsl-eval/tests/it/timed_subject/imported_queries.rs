// SPDX-License-Identifier: AGPL-3.0-or-later
//! Query the native snapshots through source and strictly admitted model inputs.

use super::{
    model_request, option_bits, option_sequence_world, system, with_bare, ModelSystem, TimedSystem,
    World,
};
use ix_trace_rs::trace;

pub(super) fn with_timed_system(
    world: &World,
    check: impl FnOnce(&fsl_package::BarePackage<'_>, &ModelSystem<'_>),
) {
    with_bare(world, |bare| {
        // A supplied trace authenticates stamps separately. Executing a guard
        // requires the dense tables and their original model data.
        let context = crate::ctx();
        let input = fsl_eval::simulation::model::PackageModelInput::of_bounded(
            &bare,
            &world.packages,
            super::ModelNormalizationLimits::default(),
            context.bounds(),
            context.builder(),
        )
        .expect("dense model input");
        let mut request = model_request(world, &["c"], 1_000_000);
        request.input = input.input();
        let model = ModelSystem::new(request, &mut crate::ctx()).expect("admitted package");
        check(&bare, &model);
    });
}

fn enabled(held: &ModelSystem<'_>, bits: &[bool]) -> bool {
    let [only] = held.input().timed_models else {
        panic!("the fixture has a single dense model")
    };
    let timed = TimedSystem::new(held, only.model(), &crate::ctx()).expect("a timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("native initial domain")
        .into_iter()
        .find(|state| option_bits(state) == bits)
        .expect("requested slot presence pattern");
    timed
        .steps(&initial, &mut crate::ctx())
        .unwrap_or_else(|stop| panic!("{} steps for {bits:?}: {stop:?}", only.model()))
        .iter()
        .any(|(step, _)| step.operation().contains("Call/work\""))
}

fn check(
    guard: &str,
    cases: &[(&[bool], bool)],
    inspect: impl FnOnce(&fsl_package::BarePackage<'_>, &ModelSystem<'_>),
) {
    let world = option_sequence_world(
        &[],
        &format!("pre Query using v on M::Call::work {{ {guard} }}\n"),
    );
    let source = system(&world);
    with_timed_system(&world, |bare, package| {
        inspect(bare, package);
        for &(bits, expected) in cases {
            assert_eq!(enabled(&source, bits), expected, "source {guard} {bits:?}");
            assert_eq!(enabled(package, bits), expected, "package {guard} {bits:?}");
        }
    });
}

/// TC-3311 exercises the admitted selector set of a presence quantifier.
/// Standalone clock collection size has a separate admission boundary (QSL-4833).
#[trace("FR-940-AC-86", "FR-953-AC-2", "TC-2663", "TC-3311")]
#[test]
fn checked_slot_quantifiers_test_actual_presence_on_both_routes() {
    // A presence-only expression is data. Pair it with an initially true
    // clock bound so the writer emits a clock_guard with a data predicate
    // (FR-930-AC-1), independently of each tested presence pattern.
    check(
        "self.x <= 1 ms and forall(e in self.q: present(e))",
        &[(&[], true), (&[true, false], false)],
        |bare, model| assert_domain(bare, model, true),
    );
    check(
        "self.x <= 1 ms and exists(e in self.q: present(e))",
        &[(&[], false), (&[true, false], true)],
        |bare, model| assert_domain(bare, model, false),
    );
}

#[trace("FR-940-AC-86")]
#[test]
fn checked_only_reads_the_selected_population_member_on_both_routes() {
    check(
        "only(c in M::calls: c.phase) = 0",
        &[(&[], true)],
        |_, _| {},
    );
    check(
        "only(c in M::calls: c.phase) = 1",
        &[(&[], false)],
        |_, _| {},
    );
}

fn work_guard(
    bare: &fsl_package::BarePackage<'_>,
    model: &ModelSystem<'_>,
) -> fsl_package::BareStatePredicate {
    // The state-clause node supplies the declaration. The timed guard owns
    // the checked data predicate that runs when the transition is considered.
    let [timed] = model.input().timed_models else {
        panic!(
            "expected one model, got {:?}",
            model
                .input()
                .timed_models
                .iter()
                .map(|m| m.model())
                .collect::<Vec<_>>()
        )
    };
    let guards = timed.guards();
    let guard = guards
        .iter()
        .find(|guard| guard.operation().declaration().name() == "work")
        .unwrap_or_else(|| {
            panic!(
                "{} missing work guard, got {:?}",
                timed.model(),
                guards
                    .iter()
                    .map(|g| (g.clause(), g.operation().declaration().name()))
                    .collect::<Vec<_>>()
            )
        });
    assert_eq!(guard.clause(), "Query", "{guard:?}");
    let [part] = guard.parts() else {
        panic!("expected one guard part in {guard:?}")
    };
    let predicate = part
        .data()
        .unwrap_or_else(|| panic!("missing presence predicate in {part:?}"))
        .package_expression()
        .unwrap_or_else(|| panic!("missing package expression in {part:?}"));
    assert_eq!(predicate.binders().len(), 1, "only self is free");
    bare.project_timed_predicate(predicate, crate::shared_bounds(), &crate::builder())
        .expect("timed guard")
}

fn assert_domain(bare: &fsl_package::BarePackage<'_>, model: &ModelSystem<'_>, expected_all: bool) {
    use filament_checked::node::NodeKind;
    use filament_contract_model::CheckedTerm;
    use filament_exact::{CardinalityBound, CollectionKind, ValueType};
    let projected = work_guard(bare, model);
    let expression = projected.projection();
    assert_eq!(
        expression.frame_slots(),
        1,
        "only the receiver needs a runtime slot"
    );
    let Some(NodeKind::SlotPresence { all, field, .. }) = expression.kind(expression.root()) else {
        panic!(
            "expected quantified presence at {}, projected nodes {:#?}",
            expression.root(),
            expression
                .nodes
                .iter()
                .map(|node| &node.kind)
                .collect::<Vec<_>>()
        )
    };
    assert_eq!(*all, expected_all);
    assert_eq!(field.name, "q");
    let (index, node) = expression
        .nodes
        .iter()
        .enumerate()
        .find(|(index, node)| {
            matches!(node.kind, NodeKind::PlaceReference { .. })
                && matches!(
                    expression.value_type(*index),
                    Some(ValueType::Collection(_))
                )
        })
        .unwrap_or_else(|| {
            panic!(
                "missing selector set, got {:?}",
                expression
                    .nodes
                    .iter()
                    .enumerate()
                    .map(|(i, node)| (&node.kind, expression.value_type(i)))
                    .collect::<Vec<_>>()
            )
        });
    let NodeKind::PlaceReference {
        reference,
        place,
        slots,
    } = &node.kind
    else {
        unreachable!()
    };
    assert!(slots.is_empty(), "direct slot domain had indices {slots:?}");
    assert!(
        matches!(expression.kind(*reference), Some(NodeKind::Local(slot)) if *slot == projected.parameters()[0].1),
        "domain receiver {:?}, parameters {:?}",
        expression.kind(*reference),
        projected.parameters()
    );
    let Some(ValueType::Collection(set)) = expression.value_type(index) else {
        unreachable!()
    };
    assert_eq!(set.kind(), CollectionKind::Set);
    assert_eq!(set.element(), &ValueType::Integer);
    assert_eq!(set.bound(), Some(CardinalityBound::at_most(2)));
    let application = bare
        .package()
        .resolved_graph()
        .nodes
        .iter()
        .find(|term| Some(&term.node_id) == node.term.as_ref())
        .unwrap_or_else(|| panic!("missing slot term at {index}, id {:?}", node.term));
    let CheckedTerm::Application {
        operation,
        arguments,
        ..
    } = &application.body
    else {
        panic!("expected slot application, got {:?}", application.body)
    };
    assert_eq!(operation.identity(), Some("filament.op.option.slots"));
    let [CheckedTerm::Reference { target }, _] = arguments.as_slice() else {
        panic!("expected place and owner, got {arguments:?}")
    };
    assert_eq!(
        bare.node_key(target, crate::shared_bounds(), &crate::builder())
            .expect("admitted")
            .as_ref(),
        Some(place)
    );
}
