// SPDX-License-Identifier: AGPL-3.0-or-later
//! A requested constraint selects one current-state clause, independently of
//! the safety property and the complete ordered findings for a child.

use crate::route::TestRoot;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    predicate_kernel::{PredicateCapability, PredicateDecline},
    ModelSystem, NativeKernelPreparationMeter, NativeKernelPreparationStopped, PredicateReading,
};
use fsl_eval::simulation::runtime_contract::{ExpansionEvent, ObservationPhase, SuccessorSink};
use fsl_eval::simulation::{
    ConstraintValue, ExpansionFailure, NativeObservation, NativeParentOrdinal, TransitionSystem,
};
use ix_trace_rs::trace;
use std::collections::{BTreeSet, VecDeque};
use std::sync::atomic::Ordering;

struct Meter;

impl NativeKernelPreparationMeter for Meter {
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }

    fn retain_code(&mut self, _: u64) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }
}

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
    use fsl_eval::simulation::model::{ClauseOutcome, PackageModelInput};
    use fsl_eval::simulation::runtime_contract::{ActionKernel, ExpansionScratch};
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use std::sync::Arc;

    let world = counter_kernel_world(
        "",
        "invariant Boundary using v on C::Counter at current { self.value != 0 }
         invariant Guarded using v on C::Counter at current { self.value = 0 or remainder(self.value) >= 0 }
         invariant LiteralTrue using v on C::Counter at current { true }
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
    for (input, compile) in [
        (world.subject(&["c"]).simulation.input, false),
        (world.subject(&["c"]).simulation.input, true),
        (package_input.input(), false),
        (package_input.input(), true),
    ] {
        let root = TestRoot::new();
        let mut ctx = root.exec();
        let mut request = world.subject(&["c"]).simulation;
        let probe = Arc::new(super::Probe::default());
        request.input = input.with_native_probe(probe.clone());
        if compile {
            request.input = request
                .input
                .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
        }
        let system = ModelSystem::new(request, &mut ctx).unwrap();
        let initial = &system.initial_states(&ctx).unwrap()[0];
        let ordinary = system.successors(initial, &mut ctx).unwrap();
        let expected = system
            .constraint_value(initial, "Partial", &mut ctx)
            .unwrap();
        let mut relation = system
            .borrowed_relation(initial, "Safe", &mut ctx)
            .unwrap()
            .expect("an uncommon current predicate remains on the borrowed route");
        if compile {
            assert!(
                relation.compile(&mut Meter).unwrap().unwrap().predicates >= 2,
                "independent scalar clauses should compile beside partial clauses"
            );
        }
        let mut direct = 0;
        let mut compiled = 0;
        let mut evaluated = 0;
        relation.visit_predicate_capabilities(|occurrence, _, phase, capability| {
            if phase != NativeObservation::Current {
                return;
            }
            match capability {
                PredicateCapability::Direct => direct += 1,
                PredicateCapability::Compiled => compiled += 1,
                PredicateCapability::Evaluated(PredicateDecline::Unsupported(_, locus)) => {
                    assert!(matches!(
                        &locus.node,
                        fsl_eval::simulation::NativeIrNodeIdentity::Expression { owner, .. }
                            | fsl_eval::simulation::NativeIrNodeIdentity::Clause(owner)
                                if owner == occurrence.node()
                    ));
                    evaluated += 1;
                }
                PredicateCapability::Evaluated(_) => {}
            }
        });
        assert_eq!(direct, 1);
        assert_eq!(compiled, if compile { 2 } else { 0 });
        assert_eq!(evaluated, 3);
        let another_relation = system
            .borrowed_relation(initial, "Safe", &mut ctx)
            .unwrap()
            .unwrap();

        let (expected_object, expected_cause) = match expected {
            ConstraintValue::Undefined { object, cause } => (object, cause),
            unexpected => panic!("ordinary constraint should be undefined: {unexpected:?}"),
        };
        let parent = NativeParentOrdinal(0);
        let mut capture = CheckSuccessor(super::Capture {
            relation: &relation,
            parent,
            edges: Vec::new(),
            parent_findings: Vec::new(),
        });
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
            relation.visit_predicates(row, &context, &mut ctx, |bound, observation, reading| {
                assert_eq!(bound.pre_state(), Some(row));
                assert!(bound.binding().is_none());
                assert_eq!(observation.phase(), ObservationPhase::Parent);
                assert_eq!(observation.receiver(), Some(&expected_object));
                readings.push((observation.occurrence().node().clone(), reading));
                Ok(())
            }).unwrap();
            let [(_, PredicateReading::False), (_, PredicateReading::True),
                 (_, PredicateReading::True),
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
            probe.compiled_predicates.load(Ordering::Relaxed) > 0,
            compile,
        );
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
        let [edge] = capture.0.edges.as_slice() else {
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

#[test]
#[trace("FR-1097-AC-10")]
fn compiled_predicate_checks_the_observation_value_limits() {
    use crate::graph_world::counter_kernel_world;
    use fsl_foundation::stop_record::StopCause;
    use std::sync::Arc;

    let world = counter_kernel_world(
        "",
        "invariant Safe using v on C::Counter at current { self.value <= 3 }",
    );
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let probe = Arc::new(super::Probe::default());
    let mut request = world.subject(&["c"]).simulation;
    request.input = request
        .input
        .with_native_probe(probe.clone())
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let mut relation = system
        .borrowed_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    assert!(relation.compile(&mut Meter).unwrap().unwrap().predicates > 0);
    let ordinary = system
        .interpreted_borrowed_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    let restricted = TestRoot::with_limits(
        filament_exact::ValueLimits {
            integer_bits: 1,
            ..crate::route::value_limits()
        },
        &filament_exact::Cancel::new(),
    );
    for prepared in [&relation, &ordinary] {
        let stopped = prepared
            .root()
            .with_row_view(|row| prepared.holds(row, &mut restricted.exec()))
            .unwrap()
            .unwrap_err();
        assert!(
            matches!(stopped, ExpansionFailure::Stopped(record) if record.cause == StopCause::ValueLimit)
        );
    }
    assert_eq!(probe.compiled_predicates.load(Ordering::Relaxed), 0);
    assert!(relation
        .root()
        .with_row_view(|row| relation.holds(row, &mut ctx))
        .unwrap()
        .unwrap());
    assert_eq!(probe.compiled_predicates.load(Ordering::Relaxed), 1);
}

struct CheckSuccessor<'a, 's, 'm>(super::Capture<'a, 's, 'm>);

impl SuccessorSink for CheckSuccessor<'_, '_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        if let ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) = event {
            let relation = self.0.relation;
            let mut readings = Vec::new();
            relation.visit_step_predicates(
                self.0.parent,
                step,
                eval,
                |bound, observation, reading| {
                    let binding = bound
                        .binding()
                        .expect("step observation retains its operation");
                    assert_eq!(binding.occurrence(), step.occurrence());
                    assert_eq!(binding.operation(), step.operation());
                    assert_eq!(observation.row(), step.post_state());
                    assert_ne!(bound.pre_state(), Some(step.post_state()));
                    assert_eq!(observation.arguments(), step.arguments());
                    assert_eq!(observation.choice(), Some(step.choice()));
                    assert_eq!(observation.result(), step.result());
                    assert_eq!(observation.phase(), ObservationPhase::Successor);
                    readings.push(reading);
                    Ok(())
                },
            )?;
            assert!(matches!(
                readings.as_slice(),
                [
                    PredicateReading::True,
                    PredicateReading::True,
                    PredicateReading::True,
                    PredicateReading::True,
                    PredicateReading::Refused(_),
                    PredicateReading::True
                ]
            ));
            assert!(relation
                .visit_step_predicates(
                    NativeParentOrdinal(self.0.parent.0 + 1),
                    step,
                    eval,
                    |_, _, _| panic!("a foreign parent ordinal exposed a reading")
                )
                .is_err());
        }
        self.0.observe(event, eval)
    }
}
