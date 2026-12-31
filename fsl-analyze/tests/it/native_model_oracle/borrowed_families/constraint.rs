// SPDX-License-Identifier: AGPL-3.0-or-later
//! A requested constraint selects one current-state clause, independently of
//! the safety property and the complete ordered findings for a child.

use crate::route::TestRoot;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::{ConstraintValue, TransitionSystem};
use ix_trace_rs::trace;
use std::collections::{BTreeSet, VecDeque};

fn holds(value: ConstraintValue) -> bool {
    match value {
        ConstraintValue::Holds => true,
        ConstraintValue::Boundary => false,
        other => panic!("total comparison produced {other:?}"),
    }
}

#[test]
#[trace("FR-158-AC-1", "FR-1097-AC-10", "FR-120-AC-5")]
fn named_constraints_quantify_live_receivers_independently_of_the_selected_invariant() {
    let mut source = fsl_bench::mc::ring(2, 2, false, "");
    source.objects.reverse();
    source.body = concat!(
        "constraint Zero using v on M::Cell at current { self.v = 0 }\n",
        "post Move using v on M::Cell::step { self.v = 1 }\n",
        "invariant Safe using v on M::Cell at current { self.v <= 1 }\n",
        "constraint One using v on M::Cell at current { self.v = 1 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();

    // Both receiver choices remain enabled. Each receiver violates exactly one
    // constraint per state. Compare every ordered step finding to the source.
    super::compare(world.simulation(), "Safe", (4, 8, 8));

    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let relation = system
        .borrowed_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let mut seen = BTreeSet::new();
    let mut queue = VecDeque::from([initial.clone()]);
    let mut readings = Vec::new();
    while let Some(state) = queue.pop_front() {
        let packed = system.pack_state(&state, &ctx).unwrap().unwrap();
        if !seen.insert(packed.with_row_bytes(<[u8]>::to_vec).unwrap()) {
            continue;
        }
        let expected = ["Zero", "One"]
            .map(|name| holds(system.constraint_value(&state, name, &mut ctx).unwrap()));
        packed
            .with_row_view(|row| {
                assert!(relation.holds(row, &mut ctx).unwrap());
                let actual = ["Zero", "One"]
                    .map(|name| holds(relation.constraint_value(row, name, &mut ctx).unwrap()));
                assert_eq!(actual, expected);
                readings.push(actual);
                for name in ["Safe", "Move", "Missing"] {
                    assert!(system.constraint_node(name).is_none());
                    assert!(
                        relation.constraint_value(row, name, &mut ctx).is_err(),
                        "{name}"
                    );
                }
            })
            .unwrap();
        let expansion = system.successors(&state, &mut ctx).unwrap();
        queue.extend(expansion.successors.into_iter().map(|(_, child)| child));
    }
    // At either mixed state both universal constraints are false.
    readings.sort_unstable();
    assert_eq!(
        readings,
        [[false, false], [false, false], [false, true], [true, false]]
    );
}

#[test]
#[trace("FR-158-AC-1", "FR-1097-AC-10", "FR-120-AC-5")]
fn borrowed_current_predicates_preserve_partial_readings_and_findings() {
    use crate::{graph_world::counter_kernel_world, model_settle_support::handoff_package};
    use fsl_eval::simulation::model::{ClauseOutcome, PackageModelInput, PredicateReading};
    use fsl_eval::simulation::runtime_contract::{ActionKernel, ExpansionScratch};
    use fsl_eval::simulation::NativeParentOrdinal;
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use std::sync::Arc;

    let world = counter_kernel_world(
        "",
        "invariant Boundary using v on C::Counter at current { self.value != 0 }
         invariant Guarded using v on C::Counter at current { self.value = 0 or remainder(self.value) >= 0 }
         constraint Partial using v on C::Counter at current { remainder(self.value) >= 0 }
         invariant Refused using v on C::Counter at current { narrow(self.value + 3) >= 0 }
         invariant Safe using v on C::Counter at current { self.value <= 3 }",
    );
    let handoff = handoff_package(&world.package, world.packages());
    let bare = handoff.bare();
    let package_input = PackageModelInput::of_bounded(
        &bare,
        world.packages(),
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    for input in [
        world.subject(&["c"]).simulation.input,
        package_input.input(),
    ] {
        let root = TestRoot::new();
        let mut ctx = root.exec();
        let mut request = world.subject(&["c"]).simulation;
        let probe = Arc::new(super::Probe::default());
        request.input = input.with_native_probe(probe.clone());
        let system = ModelSystem::new(request, &mut ctx).unwrap();
        let initial = &system.initial_states(&ctx).unwrap()[0];
        let ordinary = system.successors(initial, &mut ctx).unwrap();
        let expected = system
            .constraint_value(initial, "Partial", &mut ctx)
            .unwrap();
        let relation = system
            .borrowed_relation(initial, "Safe", &mut ctx)
            .unwrap()
            .expect("an uncommon current predicate remains on the borrowed route");
        let another_relation = system
            .borrowed_relation(initial, "Safe", &mut ctx)
            .unwrap()
            .unwrap();

        let (expected_object, expected_cause) = match expected {
            ConstraintValue::Undefined { object, cause } => (object, cause),
            unexpected => panic!("ordinary constraint should be undefined: {unexpected:?}"),
        };
        let parent = NativeParentOrdinal(0);
        let mut capture = super::Capture {
            relation: &relation,
            parent,
            edges: Vec::new(),
        };
        let mut root_findings = Vec::new();
        let before = probe.counts();
        relation
            .visit_root_findings(&mut ctx, |finding| {
                root_findings.push(finding);
                Ok(())
            })
            .unwrap();
        relation.root().with_row_view(|row| {
            assert!(matches!(
                relation.constraint_value(row, "Partial", &mut ctx).unwrap(),
                ConstraintValue::Undefined { object, cause }
                    if object == expected_object && cause == expected_cause
            ));
            let mut readings = Vec::new();
            let context = relation.context(parent, row).unwrap();
            let foreign = another_relation.context(parent, row).unwrap();
            assert!(relation.visit_predicates(row, &foreign, &mut ctx, |_, _, _| {
                panic!("a foreign relation exposed a predicate reading")
            }).is_err());
            relation.visit_predicates(row, &context, &mut ctx, |occurrence, receiver, reading| {
                assert_eq!(receiver, &expected_object);
                readings.push((occurrence.node().clone(), reading));
                Ok(())
            }).unwrap();
            let [(_, PredicateReading::False), (_, PredicateReading::True),
                 (partial, PredicateReading::Undefined { cause, .. }),
                 (_, PredicateReading::Refused(refused)), (_, PredicateReading::True)] = readings.as_slice()
            else {
                panic!("unexpected ordered readings: {readings:?}");
            };
            assert_eq!(Some(partial), system.constraint_node("Partial").as_ref());
            assert_eq!(cause, &expected_cause);
            assert!(matches!(refused.as_ref(), ClauseOutcome::KernelRefused(_) | ClauseOutcome::FamilyRefused(_)));
            relation.expand(row, &context, &mut ctx, &mut ExpansionScratch::new(&mut []), &mut capture).unwrap();
        }).unwrap();
        assert_eq!(
            probe.counts(),
            before,
            "predicate evaluation stays on borrowed rows"
        );
        assert!(system
            .findings_equal(
                &root_findings,
                &ordinary.findings,
                ctx.bounds(),
                ctx.builder()
            )
            .unwrap());
        let [edge] = capture.edges.as_slice() else {
            panic!("one ordinary successor should pass the operation clauses");
        };
        let [(_, child)] = ordinary.successors.as_slice() else {
            panic!("ordinary evaluator should produce one increment");
        };
        let expected_child = system.successors(child, &mut ctx).unwrap();
        assert!(system
            .findings_equal(
                &edge.findings,
                &expected_child.findings,
                ctx.bounds(),
                ctx.builder()
            )
            .unwrap());
        ctx.bounds()
            .cancel()
            .cancel(filament_exact::CancelCause::Requested);
        let stopped = relation
            .visit_root_findings(&mut ctx, |_| {
                panic!("a cancelled observation exposed a finding")
            })
            .unwrap_err();
        assert!(
            matches!(stopped, fsl_eval::simulation::ExpansionFailure::Stopped(record)
            if record.cause == fsl_foundation::stop_record::StopCause::Cancelled)
        );
    }
}
