// SPDX-License-Identifier: AGPL-3.0-or-later
//! A requested constraint selects one current-state clause, independently of
//! the safety property and the complete ordered findings for a child.

use crate::route::TestRoot;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    predicate_kernel::{
        CompiledPredicateKernel, NativeCompiledPredicates, NativePredicateBatch,
        PredicateCapability, PredicateDecline, PredicateOccurrence,
    },
    ModelSystem, NativeKernelPreparationMeter, NativeKernelPreparationStopped, PredicateReading,
};
use fsl_eval::simulation::runtime_contract::{ExpansionEvent, ObservationPhase, SuccessorSink};
use fsl_eval::simulation::{
    ConstraintValue, ExpansionFailure, NativeKernelCompileError, NativeKernelCompiler,
    NativeKernelProviderFailure, NativeModelIr, NativeObservation, NativeParentOrdinal,
    NativeSuccessorKernel, TransitionSystem,
};
use ix_trace_rs::trace;
use std::collections::{BTreeSet, VecDeque};
use std::sync::{atomic::Ordering, Arc};

struct Meter;

impl NativeKernelPreparationMeter for Meter {
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }

    fn retain_code(&mut self, _: u64) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }
}

struct ZeroCode;

impl NativeKernelPreparationMeter for ZeroCode {
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }

    fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
        if bytes == 0 {
            Ok(())
        } else {
            Err(NativeKernelPreparationStopped)
        }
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
         invariant Safe using v on C::Counter at current { self.value < 3 }",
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
        let mut expected_clauses = [
            "Boundary",
            "Guarded",
            "LiteralTrue",
            "Partial",
            "Refused",
            "Safe",
        ]
        .into_iter();
        relation.visit_predicate_capabilities(|occurrence, _, phase, capability| {
            if phase != NativeObservation::Current {
                return;
            }
            let PredicateOccurrence::State(occurrence) = occurrence else {
                panic!("current predicates must belong to an original state clause")
            };
            let name = expected_clauses
                .next()
                .expect("all current clauses are known");
            let expected = world.package.checked().state_clause(name).unwrap();
            assert_eq!(occurrence.node(), expected.identity());
            match (name, capability) {
                ("LiteralTrue", PredicateCapability::Direct) => {}
                ("Boundary" | "Safe", PredicateCapability::Compiled) if compile => {}
                (
                    "Boundary" | "Safe",
                    PredicateCapability::Evaluated(PredicateDecline::CompilerUnavailable),
                ) if !compile => {}
                (
                    "Guarded" | "Partial" | "Refused",
                    PredicateCapability::Evaluated(PredicateDecline::Unsupported(_, locus)),
                ) => {
                    assert!(matches!(
                        &locus.node,
                        fsl_eval::simulation::NativeIrNodeIdentity::Expression { owner, .. }
                            | fsl_eval::simulation::NativeIrNodeIdentity::Clause(owner)
                                if owner == occurrence.node()
                    ));
                }
                (_, unexpected) => panic!("unexpected capability for {name}: {unexpected:?}"),
            }
        });
        assert!(expected_clauses.next().is_none());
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
            assert_eq!(probe.counts(), before, "predicate reads use the borrowed rows");
            relation.expand(row, &context, &mut ctx, &mut ExpansionScratch::new(&mut []), &mut capture).unwrap();
        }).unwrap();
        assert_eq!(
            probe.compiled_predicates.load(Ordering::Relaxed) > 0,
            compile,
        );
        assert_eq!(
            probe.counts().1,
            before.1,
            "successor ordering encodes labels, while step predicates retain borrowed rows"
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
#[trace("FR-1070-AC-7", "FR-1070-AC-9", "FR-1097-AC-10")]
fn compiled_predicate_checks_the_observation_value_limits() {
    use crate::graph_world::counter_kernel_world;
    use fsl_foundation::stop_record::StopCause;

    let world = counter_kernel_world(
        "",
        // The native compiler folds this comparison, but the exact reader
        // still checks the integer literal under the observation's limits.
        "invariant LiteralTrue using v on C::Counter at current { true }
         invariant Safe using v on C::Counter at current { self.value <= 3 }",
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
    assert_eq!(
        relation.compile(&mut ZeroCode),
        Err(NativeKernelCompileError::PreparationStopped),
    );
    assert!(relation.compile(&mut Meter).unwrap().unwrap().predicates > 0);
    assert_eq!(
        relation.compile(&mut ZeroCode),
        Err(NativeKernelCompileError::AlreadyPrepared),
    );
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
    let zero_occurrences = TestRoot::with_limits(
        filament_exact::ValueLimits {
            value_occurrences: 0,
            ..crate::route::value_limits()
        },
        &filament_exact::Cancel::new(),
    );
    for prepared in [&relation, &ordinary] {
        let stopped = prepared
            .root()
            .with_row_view(|row| {
                let observation = prepared.context(NativeParentOrdinal(0), row).unwrap();
                prepared.visit_predicates(
                    row,
                    &observation,
                    &mut zero_occurrences.exec(),
                    |_, _, _| panic!("even the direct Boolean needs one value occurrence"),
                )
            })
            .unwrap()
            .unwrap_err();
        let setting =
            fsl_foundation::stop_record::limit_setting(filament_exact::LimitKind::ValueOccurrences);
        assert!(matches!(stopped, ExpansionFailure::Stopped(record)
                if record.cause == StopCause::ValueLimit && record.setting == Some(setting)));
    }
    assert_eq!(probe.compiled_predicates.load(Ordering::Relaxed), 0);
    assert!(relation
        .root()
        .with_row_view(|row| relation.holds(row, &mut ctx))
        .unwrap()
        .unwrap());
    assert_eq!(probe.compiled_predicates.load(Ordering::Relaxed), 1);
}

#[test]
#[trace("FR-1070-AC-2", "FR-1097-AC-10")]
fn declaration_contracts_and_predicates_with_arguments_bind_exactly() {
    use crate::graph_world::{Field, Model, Object, Operation, World};
    use crate::model_settle_support::handoff_package;
    use filament_semantic_value::checking::CheckMode;
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use serde_json::{json, Value as Json};

    let model = Model {
        package: "test/counter",
        alias: "C",
        object: "Counter",
        population: "counters",
        symmetric: false,
        fields: vec![Field {
            name: "value",
            range: Some((0, 1)),
        }],
        operations: vec![Operation {
            name: "inc",
            modifies: &["value"],
        }],
    };
    let mut document: Json = serde_json::from_slice(&model.document()).unwrap();
    let object = document["types"]
        .as_array_mut()
        .unwrap()
        .last_mut()
        .unwrap();
    let source = object["operations"][0]["origin"]["source"].clone();
    object["operations"][0]["params"] = json!([{
        "identity": "ix://test/counter/Counter/inc/enable",
        "name": "enable",
        "typeRef": fsl_bench::world::BOOLEAN,
        "presence": "required",
        "nullable": false,
        "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": source},
    }]);
    object["operations"][0]["pre"] = json!(["Gate"]);
    object["operations"][0]["post"] = json!(["Written"]);
    object["clauses"] = json!([
        {
            "identity": "ix://test/counter/Counter/Gate", "clauseId": "Gate",
            "language": "filament", "text": "enable",
            "origin": {"source": source}, "sourceSpan": source
        },
        {
            "identity": "ix://test/counter/Counter/Written", "clauseId": "Written",
            "language": "filament", "text": "self.value > pre(self.value)",
            "origin": {"source": source}, "sourceSpan": source
        }
    ]);
    let counters: [Object<'_>; 1] = [("c", &[("value", 0)])];
    let world = World::from_model_document(
        model,
        serde_json::to_vec(&document).unwrap(),
        "",
        "pre Ready using v on C::Counter::inc { self.value = 0 }
         post Changed using v on C::Counter::inc { self.value = 1 }
         invariant Safe using v on C::Counter at current { self.value = 0 }",
        &[&counters],
        CheckMode::Linked,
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
        let mut request = world.subject(&["c"]).simulation;
        request.input = input.with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
        check_declaration_predicates(request);
    }
}

fn check_declaration_predicates(request: fsl_eval::simulation::model::ModelSimulationRequest<'_>) {
    use fsl_eval::simulation::runtime_contract::{ActionKernel, ExpansionScratch};

    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let mut relation = system
        .borrowed_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    assert_eq!(relation.compile(&mut Meter).unwrap().unwrap().predicates, 1);
    let mut state = Vec::new();
    let mut declarations = Vec::new();
    relation.visit_predicate_capabilities(|occurrence, _, phase, capability| {
        if phase == NativeObservation::Current {
            return;
        }
        match occurrence {
            PredicateOccurrence::State(_) => {
                assert!(matches!(
                    capability,
                    PredicateCapability::Evaluated(PredicateDecline::InvocationBindings)
                ));
                state.push(phase);
            }
            PredicateOccurrence::Operation { .. } => {
                assert!(matches!(
                    capability,
                    PredicateCapability::Evaluated(PredicateDecline::DeclarationContract)
                ));
                declarations.push(phase);
            }
        }
    });
    assert_eq!(state, [NativeObservation::Pre, NativeObservation::Post]);
    assert_eq!(state, declarations);
    let ordinary = system.successors(initial, &mut ctx).unwrap();
    let [(_, expected)] = ordinary.successors.as_slice() else {
        panic!("the declaration guard enables only the true argument")
    };
    let interpreted = system
        .interpreted_borrowed_relation(initial, "Safe", &mut ctx)
        .unwrap()
        .unwrap();
    struct Contracts<'a, 's, 'm> {
        capture: super::Capture<'a, 's, 'm>,
        events: Vec<String>,
        enabled: Vec<bool>,
    }
    impl SuccessorSink for Contracts<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            self.events.push(format!("{event:?}"));
            if let ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) = event {
                let [fsl_eval::simulation::runtime_contract::ValueRef::Bool(argument)] =
                    step.arguments()
                else {
                    panic!("expected one Boolean argument, got {:?}", step.arguments())
                };
                self.enabled.push(*argument);
            }
            self.capture.observe(event, eval)
        }
    }
    let parent = NativeParentOrdinal(0);
    let expected = system.pack_state(expected, &ctx).unwrap().unwrap();
    let key = expected
        .with_row_view(|row| relation.canonical_key_bytes(row, &mut ctx))
        .unwrap()
        .unwrap();
    let captures =
        [("lowered", &relation), ("interpreted", &interpreted)].map(|(route, relation)| {
            let mut output = Contracts {
                capture: super::Capture {
                    relation,
                    parent,
                    edges: Vec::new(),
                    parent_findings: Vec::new(),
                },
                events: Vec::new(),
                enabled: Vec::new(),
            };
            relation
                .root()
                .with_row_view(|row| {
                    let context = relation.context(parent, row).unwrap();
                    relation
                        .expand(
                            row,
                            &context,
                            &mut ctx,
                            &mut ExpansionScratch::new(&mut []),
                            &mut output,
                        )
                        .unwrap();
                })
                .unwrap();
            (route, output)
        });
    for (route, output) in &captures {
        assert_eq!(
            output.enabled,
            [true],
            "{route}: {:?}",
            captures
                .each_ref()
                .map(|(route, capture)| (*route, &capture.events))
        );
        let [edge] = output.capture.edges.as_slice() else {
            panic!(
                "the {route} guards must preserve the declared contract: {:?}",
                output.events
            )
        };
        assert!(matches!(
            edge.findings.as_slice(),
            [fsl_eval::simulation::model::ModelFinding::InvariantViolated { clause, .. }] if clause == "Safe"
        ));
        assert_eq!(edge.post_key, key);
    }
}

#[derive(Debug)]
struct FaultingProvider(NativeKernelProviderFailure);

struct FaultingPredicate {
    batch: Arc<NativePredicateBatch>,
    failure: NativeKernelProviderFailure,
}

impl CompiledPredicateKernel for FaultingPredicate {
    fn binds(&self, batch: &Arc<NativePredicateBatch>, entry: usize, site: usize) -> bool {
        Arc::ptr_eq(batch, &self.batch) && entry == site && site < self.batch.sites.len()
    }

    fn evaluate(&self, _: usize, _: &[u8], _: &[u8]) -> Result<bool, NativeKernelProviderFailure> {
        Err(self.failure)
    }
}

impl NativeKernelCompiler for FaultingProvider {
    fn compile_predicates(
        &self,
        batch: Arc<NativePredicateBatch>,
        _: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Option<NativeCompiledPredicates>, NativeKernelCompileError> {
        Ok(Some(NativeCompiledPredicates {
            batch: Arc::clone(&batch),
            entries: (0..batch.sites.len()).map(Some).collect(),
            predicates: Box::new(FaultingPredicate {
                batch,
                failure: self.0,
            }),
        }))
    }

    fn compile(
        &self,
        _: Arc<NativeModelIr>,
        _: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Arc<dyn NativeSuccessorKernel>, NativeKernelCompileError> {
        panic!("this fixture prepares predicate code only")
    }
}

#[test]
#[trace("FR-1097-AC-10")]
fn compiled_predicate_provider_failure_is_distinct_from_a_false_reading() {
    let world = crate::graph_world::counter_kernel_world(
        "",
        "invariant AFalse using v on C::Counter at current { false }
         invariant Safe using v on C::Counter at current { self.value < 3 }",
    );
    for failure in [
        NativeKernelProviderFailure::Allocation,
        NativeKernelProviderFailure::Backend,
        NativeKernelProviderFailure::MalformedOutput,
        NativeKernelProviderFailure::ScratchBoundUnknown,
    ] {
        let root = TestRoot::new();
        let mut ctx = root.exec();
        let mut request = world.subject(&["c"]).simulation;
        request.input = request
            .input
            .with_native_kernel_compiler(Arc::new(FaultingProvider(failure)));
        let system = ModelSystem::new(request, &mut ctx).unwrap();
        let initial = &system.initial_states(&ctx).unwrap()[0];
        let mut relation = system
            .borrowed_relation(initial, "Safe", &mut ctx)
            .unwrap()
            .unwrap();
        assert!(relation.compile(&mut Meter).unwrap().unwrap().predicates > 0);
        let mut readings = Vec::new();
        let stopped = relation
            .root()
            .with_row_view(|row| {
                let observation = relation.context(NativeParentOrdinal(0), row).unwrap();
                relation.visit_predicates(row, &observation, &mut ctx, |_, _, reading| {
                    readings.push(reading);
                    Ok(())
                })
            })
            .unwrap()
            .unwrap_err();
        assert!(matches!(readings.as_slice(), [PredicateReading::False]));
        assert_eq!(stopped, ExpansionFailure::NativePredicateProvider(failure));
    }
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
