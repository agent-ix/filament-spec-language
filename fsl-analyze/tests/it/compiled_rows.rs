// SPDX-License-Identifier: AGPL-3.0-or-later
//! Differential checks for independently specialized borrowed operations.

use crate::route::TestRoot;
use filament_checked::key::DeclarationKey;
use filament_exact::ObjectReference;
use fsl_bench::field_fixture::{fixture, Family, Variant};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{
    model::{
        compiled_rows::RowCoverage,
        predicate_kernel::{NativeCompiledPredicates, NativePredicateBatch},
        ModelSystem, NativeKernelPreparationMeter, NativeKernelPreparationStopped,
    },
    runtime_contract::{ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink},
    ExpansionFailure, NativeIrNodeIdentity, NativeIrUnsupported, NativeKernelCompileError,
    NativeKernelCompiler, NativeModelIr, NativeParentOrdinal, NativeRank, NativeRowOrdinal,
    NativeSuccessorKernel, TransitionSystem,
};
use ix_trace_rs::trace;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

#[derive(Default, Debug)]
struct Executed {
    compiled: AtomicUsize,
    general: AtomicUsize,
    compiled_test: AtomicUsize,
}

impl fsl_eval::simulation::model::NativeExecutionProbe for Executed {
    fn preparing(&self) {
        panic!("whole-model preparation was not requested")
    }
    fn prepared(&self, _: &str, _: u64, _: u64) {
        panic!("whole-model preparation was not requested")
    }
    fn expanded(&self, _: u64, _: usize) {
        panic!("whole-model expansion was not requested")
    }
    fn borrowed_operation(&self, compiled: bool) {
        if compiled {
            self.compiled.fetch_add(1, Ordering::Relaxed);
        } else {
            self.general.fetch_add(1, Ordering::Relaxed);
        }
    }
    fn borrowed_predicate(&self, compiled: bool) {
        if compiled {
            self.compiled_test.fetch_add(1, Ordering::Relaxed);
        }
    }
}

struct Meter;
impl NativeKernelPreparationMeter for Meter {
    fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }
    fn retain_code(&mut self, _: u64) -> Result<(), NativeKernelPreparationStopped> {
        Ok(())
    }
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
fn parameterized_packed_step_reads_the_selected_native_invariant() {
    use filament_exact::{Cancel, ValueLimits};
    use fsl_eval::simulation::model::{BorrowedRelation, NativeExecutionProbe};
    use fsl_eval::simulation::runtime_contract::StepRef;
    use fsl_foundation::{setting::default_value_limits, stop_record::StopCause};

    #[derive(Default, Debug)]
    struct Reads(AtomicUsize);
    impl NativeExecutionProbe for Reads {
        fn preparing(&self) {}
        fn prepared(&self, _: &str, _: u64, _: u64) {}
        fn expanded(&self, _: u64, _: usize) {}
        fn borrowed_predicate(&self, compiled: bool) {
            if compiled {
                self.0.fetch_add(1, Ordering::Relaxed);
            }
        }
    }

    struct Check<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        tight: &'a TestRoot,
        reads: &'a Reads,
        enabled: usize,
    }
    impl SuccessorSink for Check<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), ExpansionFailure> {
            let ExpansionEvent::EnabledSelfLoop(step) = event else {
                panic!("expected an enabled identity step, got {event:?}");
            };
            let read = |step: StepRef<'_>, eval: &mut EvalContext<'_>| {
                self.relation.step_holds(NativeParentOrdinal(0), step, eval)
            };
            assert_eq!(step.argument_ranks(), &[NativeRank::Present(2)]);
            assert_eq!(step.arguments().len(), 1);
            let before = self.reads.0.load(Ordering::Relaxed);
            assert!(read(step, eval)?);
            let compiled = self.reads.0.load(Ordering::Relaxed);
            assert!(compiled > before, "the selected C4 read must use the JIT");

            // The selected Boolean invariant is compiled-eligible even at
            // this limit. Only the destination argument exceeds it.
            let error = read(step, &mut self.tight.exec()).unwrap_err();
            assert!(
                matches!(error, ExpansionFailure::Stopped(stop) if stop.cause == StopCause::ValueLimit)
            );
            assert_eq!(self.reads.0.load(Ordering::Relaxed), compiled);
            self.enabled += 1;
            Ok(())
        }
    }

    let mut model = fsl_bench::mc::ring(1, 3, false, "");
    model.operations[0].parameters = vec![("destination".into(), model.int("Level"))];
    model
        .fields
        .push(("mark".into(), fsl_bench::world::BOOLEAN.into()));
    model.body = concat!(
        "pre Selected using v on M::Cell::step { destination = 2 }\n",
        "post Keep using v on M::Cell::step { self.v = 0 }\n",
        "invariant TypeSafety using v on M::Cell at current { not self.mark }\n",
        "invariant Other using v on M::Cell at current { self.mark }\n",
    )
    .into();
    let mut world =
        fsl_bench::world::World::build_with_context(&model, &fsl_cst::ParserContext::new())
            .unwrap();
    // The benchmark model's snapshot builder only writes integer fields.
    let snapshot = world.snapshots.get_mut(&world.initial[0]).unwrap();
    let mut document: serde_json::Value = serde_json::from_slice(snapshot).unwrap();
    document["populations"][0]["objects"][0]["fields"]["mark"] =
        serde_json::json!({"boolean": false});
    *snapshot = serde_json::to_vec(&document).unwrap();
    let limits = default_value_limits();
    let root = TestRoot::with_limits(limits, &Cancel::new());
    let tight = TestRoot::with_limits(
        ValueLimits {
            integer_bits: 1,
            ..limits
        },
        &Cancel::new(),
    );
    let mut eval = root.exec();
    let reads = Arc::new(Reads::default());
    let mut request = world.simulation();
    request.input = request
        .input
        .with_native_probe(reads.clone())
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(request, &mut eval).unwrap();
    let initial = &system.initial_states(&eval).unwrap()[0];
    let mut relation = system
        .borrowed_relation(initial, "TypeSafety", &mut eval)
        .unwrap()
        .unwrap();
    relation
        .prepare_invariant(initial, &mut eval, &mut Meter)
        .unwrap();
    let before = reads.0.load(Ordering::Relaxed);
    assert!(relation
        .root()
        .with_row_view(|row| relation.holds(row, &mut tight.exec()))
        .unwrap()
        .unwrap());
    assert!(
        reads.0.load(Ordering::Relaxed) > before,
        "the Boolean invariant must compile at the tight limit"
    );
    let mut sink = Check {
        relation: &relation,
        tight: &tight,
        reads: &reads,
        enabled: 0,
    };
    relation
        .root()
        .with_row_view(|row| {
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            relation.expand(
                row,
                &context,
                &mut eval,
                &mut ExpansionScratch::new(&mut []),
                &mut sink,
            )
        })
        .unwrap()
        .unwrap();
    assert_eq!(sink.enabled, 1);
    assert_eq!(relation.packed_action_execution(), (false, true));
    assert!(relation.completed_delivery().unwrap().direct);
}

#[derive(PartialEq, Eq, Debug)]
struct Write {
    population: DeclarationKey,
    object: ObjectReference,
    field: DeclarationKey,
    value: u64,
}

#[derive(Debug, PartialEq, Eq)]
struct RecordedStep {
    operation: DeclarationKey,
    receiver: Option<ObjectReference>,
    argument_ranks: Vec<NativeRank>,
    choice: NativeRank,
    self_loop: bool,
    transition: Vec<u8>,
    post: Vec<u8>,
    writes: Vec<Write>,
}

#[derive(Default)]
struct Output {
    steps: BTreeMap<NativeRowOrdinal, RecordedStep>,
    attempts: BTreeSet<NativeRowOrdinal>,
}

impl Output {
    fn into_edges(self) -> Vec<(Vec<u8>, Vec<u8>)> {
        self.steps
            .into_values()
            .map(|step| (step.transition, step.post))
            .collect()
    }
}

impl SuccessorSink for Output {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let self_loop = matches!(event, ExpansionEvent::EnabledSelfLoop(_));
        let occurrence = match event {
            ExpansionEvent::Disabled { occurrence } => occurrence,
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => {
                // All operations in these fixtures have a checked void result.
                assert!(step.result().is_none());
                let mut writes = Vec::new();
                step.visit_effects(|effect| {
                    use fsl_eval::simulation::runtime_contract::RowUpdate;
                    let RowUpdate::Field {
                        population,
                        object,
                        field,
                        value:
                            filament_exact::FieldValue::Present(filament_exact::Value::Integer(n)),
                    } = effect
                    else {
                        panic!("unexpected frame effect")
                    };
                    writes.push(Write {
                        population: population.clone(),
                        object: object.clone(),
                        field: field.clone(),
                        value: n.to_u64().unwrap(),
                    });
                    Ok(())
                })?;
                self.steps.insert(
                    step.occurrence().ordinal(),
                    RecordedStep {
                        operation: step.operation().clone(),
                        receiver: step.receiver().cloned(),
                        argument_ranks: step.argument_ranks().to_vec(),
                        choice: step.choice(),
                        self_loop,
                        transition: step.encode_transition(eval).unwrap().to_vec(),
                        post: step.post_state().bytes().to_vec(),
                        writes,
                    },
                );
                step.occurrence()
            }
            other => panic!("unexpected transition {other:?}"),
        };
        assert!(self.attempts.insert(occurrence.ordinal()));
        Ok(())
    }
}

fn compare(model: fsl_bench::world::Model, states: usize) {
    compare_with(model, states, false, |relation, _, _| {
        relation
            .compile(&mut Meter)
            .unwrap()
            .expect("compiled plan")
    });
}

fn assert_all_actions_compiled(
    relation: &fsl_eval::simulation::model::BorrowedRelation<'_, '_>,
    count: usize,
) {
    let sites = relation.prepared_actions().collect::<Vec<_>>();
    assert_eq!(sites.len(), count);
    for (operation, receiver, decline) in sites {
        assert!(
            decline.is_none(),
            "{operation:?} on {receiver:?}: {decline:?}"
        );
    }
}

fn compare_with(
    model: fsl_bench::world::Model,
    states: usize,
    mixed: bool,
    prepare: impl FnOnce(
        &mut fsl_eval::simulation::model::BorrowedRelation<'_, '_>,
        &EvalContext<'_>,
        &fsl_bench::world::Model,
    ) -> RowCoverage,
) -> RowCoverage {
    let world = fsl_bench::world::World::build_with_context(&model, &fsl_cst::ParserContext::new())
        .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let observed = Arc::new(Executed::default());
    let mut request = world.simulation();
    request.input = request
        .input
        .with_native_probe(observed.clone())
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let mut relation = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    let coverage = prepare(&mut relation, &ctx, &model);
    let general = system
        .interpreted_borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    assert_eq!(observed.compiled.load(Ordering::Relaxed), 0);
    assert_eq!(observed.compiled_test.load(Ordering::Relaxed), 0);
    let mut pending = VecDeque::from([initial]);
    let mut seen = BTreeSet::new();
    let mut scratch = ExpansionScratch::new(&mut []);
    while let Some(parent) = pending.pop_front() {
        let packed = system.pack_state(&parent, &ctx).unwrap().unwrap();
        if !seen.insert(packed.with_row_bytes(|b| b.to_vec()).unwrap()) {
            continue;
        }
        let oracle = system.successors(&parent, &mut ctx).unwrap();
        let mut output = Output::default();
        packed
            .with_row_view(|row| {
                let context = relation
                    .context(NativeParentOrdinal(seen.len() as u128), row)
                    .unwrap();
                let mut choices = Vec::new();
                relation
                    .visit_choices(&context, &mut ctx, |_, choice| {
                        choices.push(choice);
                        Ok(())
                    })
                    .unwrap();
                let summary = relation
                    .expand(row, &context, &mut ctx, &mut scratch, &mut output)
                    .unwrap();
                assert_eq!(
                    relation.holds(row, &mut ctx).unwrap(),
                    oracle.findings.is_empty()
                );
                assert_eq!(choices.len(), output.steps.len());
                for choice in choices {
                    let ordinal = choice.occurrence().ordinal();
                    let mut selected = Output::default();
                    relation
                        .execute_choice(choice, &context, &mut ctx, &mut scratch, &mut selected)
                        .unwrap();
                    assert_eq!(selected.attempts, BTreeSet::from([ordinal]));
                    assert_eq!(selected.steps.len(), 1);
                    assert_eq!(selected.steps[&ordinal], output.steps[&ordinal]);
                }
                if mixed && seen.len() == 1 {
                    assert!(observed.general.load(Ordering::Relaxed) > 0);
                    assert!(observed.compiled.load(Ordering::Relaxed) > 0);
                }
                let mut reference = Output::default();
                let context = general
                    .context(NativeParentOrdinal(seen.len() as u128), row)
                    .unwrap();
                assert_eq!(
                    general
                        .expand(row, &context, &mut ctx, &mut scratch, &mut reference)
                        .unwrap(),
                    summary
                );
                assert_eq!(output.attempts, reference.attempts);
                assert_eq!(output.steps, reference.steps);
                if model.operations.len() == 1 {
                    for step in output.steps.values() {
                        let fields = &model.operations[0].modifies;
                        assert_eq!(step.writes.len(), fields.len());
                        for (write, name) in step.writes.iter().zip(fields) {
                            assert_eq!(write.field, world.key(&format!("{}/{name}", model.object)));
                        }
                    }
                }
            })
            .unwrap();
        let mut expected = Vec::new();
        for (label, state) in oracle.successors {
            let post = system.pack_state(&state, &ctx).unwrap().unwrap();
            expected.push((
                system.shared_transition_key(&label).unwrap().to_vec(),
                post.with_row_bytes(|b| b.to_vec()).unwrap(),
            ));
            pending.push_back(state);
        }
        expected.sort();
        let mut actual = output.into_edges();
        actual.sort();
        assert_eq!(actual, expected);
    }
    assert_eq!(seen.len(), states);
    assert!(observed.compiled.load(Ordering::Relaxed) > 0);
    assert!(observed.compiled_test.load(Ordering::Relaxed) > 0);
    coverage
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn commit_compiles_every_operation_and_the_property() {
    let source = fixture(Family::TwoPhaseCommit, 2, Variant::Split);
    let coverage = compare_with(source, 18, false, |relation, _, model| {
        assert_all_actions_compiled(relation, model.operations.len());
        relation.compile(&mut Meter).unwrap().unwrap()
    });
    assert!(coverage.predicates > 0);
}

#[test]
#[trace(
    "FR-1070-AC-1",
    "FR-1070-AC-7",
    "FR-1070-AC-8",
    "FR-1097-AC-9",
    "FR-1097-AC-10",
    "FR-127-AC-22"
)]
fn public_commit_settles_with_compiled_actions_and_predicates() {
    use fsl_analyze::analyze::Engines;
    use fsl_engine_explicit::model_check::{
        check_model_retaining_system_with_accounting, check_model_with_native_preparation_limits,
        ModelCheckRequest, NativePreparationLimits,
    };
    use fsl_eval::simulation::model::PackageModelInput;
    use fsl_foundation::{
        budget::Budget, evidence::EvidenceMode, stop_record::StopCause, RequestIndex,
    };
    use fsl_replay::{CallerLimits, InvariantClause, ModelCheckItem, ModelCheckOutcome};
    use fsl_replay_base::model_check::outcome::RuntimeOutcome;
    use fsl_replay_base::outcome::accounting::{AccountingSettlement, ItemAccounting};
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;

    let source = fixture(Family::TwoPhaseCommit, 2, Variant::Split);
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let property = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "TypeSafety")
        .unwrap();
    let handoff = crate::model_settle_support::handoff_package(&world.package, &world.packages);
    let bare = handoff.bare();
    let package = PackageModelInput::of_bounded(
        &bare,
        &world.packages,
        ModelNormalizationLimits::default(),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let observed = Arc::new(Executed::default());
    let engines = Engines::fsl()
        .unwrap()
        .with_native_model_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let request = |engines: &Engines| {
        let mut subject = world.subject();
        subject.simulation.input = package
            .input()
            .with_independent_evidence(false)
            .with_native_probe(observed.clone());
        let mut request = ModelCheckRequest {
            subject,
            workers: 1,
            temporal_clock_selections: &[],
            item: ModelCheckItem::Invariant {
                clause: InvariantClause::of(property),
            },
            max_depth: None,
            limits: Default::default(),
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            reductions: Default::default(),
            smt_encoding: Default::default(),
            smt_run: Default::default(),
        };
        engines.bind_model_request(&mut request);
        request
    };
    let limited = check_model_with_native_preparation_limits(
        request(&engines),
        NativePreparationLimits { code_bytes: 0 },
        &mut TestRoot::new().exec(),
    )
    .expect("the public run settles the generated-code ceiling");
    let ModelCheckOutcome::Stopped { stop, stats } = limited else {
        panic!("expected a preparation stop");
    };
    assert_eq!(stop.cause, StopCause::StorageLimit);
    assert_eq!(stop.setting, Some("model_check.native_prepare_code_bytes"));
    assert_eq!(stop.bound, Some(0));
    assert_eq!((stats.product_states, stats.product_edges), (0, 0));
    assert_eq!(observed.compiled.load(Ordering::Relaxed), 0);
    assert_eq!(observed.compiled_test.load(Ordering::Relaxed), 0);

    #[derive(Debug)]
    struct CancellingCompiler {
        cancel: filament_exact::Cancel,
        retain: bool,
    }

    impl NativeKernelCompiler for CancellingCompiler {
        fn compile(
            &self,
            _: Arc<NativeModelIr>,
            _: &mut dyn NativeKernelPreparationMeter,
        ) -> Result<Arc<dyn NativeSuccessorKernel>, NativeKernelCompileError> {
            panic!("ordinary discovery does not compile a whole-model provider")
        }

        fn compile_predicates(
            &self,
            _: Arc<NativePredicateBatch>,
            meter: &mut dyn NativeKernelPreparationMeter,
        ) -> Result<Option<NativeCompiledPredicates>, NativeKernelCompileError> {
            self.cancel.cancel(filament_exact::CancelCause::Requested);
            if self.retain {
                meter
                    .retain_code(1)
                    .map_err(|_| NativeKernelCompileError::PreparationStopped)?;
            }
            Ok(None)
        }
    }

    for retain in [false, true] {
        let cancel = filament_exact::Cancel::new();
        let cancelling =
            Engines::fsl()
                .unwrap()
                .with_native_model_compiler(Arc::new(CancellingCompiler {
                    cancel: cancel.clone(),
                    retain,
                }));
        let stopped = check_model_with_native_preparation_limits(
            request(&cancelling),
            NativePreparationLimits { code_bytes: 0 },
            &mut TestRoot::with_cancel(&cancel).exec(),
        )
        .unwrap();
        assert!(
            matches!(&stopped, ModelCheckOutcome::Stopped { stop, stats }
                if stop.cause == StopCause::Cancelled
                    && stats.product_states == 0
                    && stats.product_edges == 0),
            "cancellation during predicate compilation must precede discovery and code retention"
        );
    }

    let cancel = filament_exact::Cancel::new();
    let budget = Budget::from_settings(&CallerLimits::default(), &cancel);
    let mut accounting = ItemAccounting::new(RequestIndex::new(0), AccountingSettlement::Result);
    let run = check_model_retaining_system_with_accounting(
        request(&engines),
        false,
        EvidenceMode::Off,
        &budget,
        None,
        &mut accounting,
        &mut TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the public compiled Commit run completes");
    assert_eq!(
        run.execution_class,
        Some(fsl_analyze::analyze::ExecutedRouteClass::Compiled)
    );
    let bound = match run.into_bound_outcome() {
        Ok(bound) => bound,
        Err(_) => panic!("the public explorer must issue an owner-bound outcome"),
    };
    let (_, claim, _, outcome) = bound.into_parts();
    assert!(claim.is_some());
    let RuntimeOutcome::Exploration(ModelCheckOutcome::HoldsUnchecked { stats }) = outcome else {
        panic!("expected exact ordinary closure: {outcome:?}");
    };
    assert_eq!(stats.product_states, 18);
    assert_eq!(stats.product_edges, 44);
    assert!(observed.compiled.load(Ordering::Relaxed) > 0);
    assert_eq!(observed.general.load(Ordering::Relaxed), 0);
    assert!(observed.compiled_test.load(Ordering::Relaxed) > 0);
}

#[cfg(feature = "engine-probe")]
#[test]
#[trace("FR-1070-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
fn engine_preparation_preserves_code_limit_and_executes_compiled_commit() {
    use fsl_engine_explicit::model_check::{
        prepare_borrowed_relation_for_test, NativePreparationError, NativePreparationLimits,
    };
    use fsl_foundation::stop_record::{StopCause, StopUnit};

    let source = fixture(Family::TwoPhaseCommit, 2, Variant::Split);
    let coverage = compare_with(source, 18, false, |relation, ctx, model| {
        assert_all_actions_compiled(relation, model.operations.len());
        let failure = prepare_borrowed_relation_for_test(
            relation,
            NativePreparationLimits { code_bytes: 0 },
            ctx,
        )
        .unwrap_err();
        let NativePreparationError::Stopped(stop) = failure else {
            panic!("expected a generated-code limit, got {failure:?}")
        };
        assert_eq!(stop.cause, StopCause::StorageLimit);
        assert_eq!(
            stop.setting,
            Some(fsl_foundation::Setting::ModelCheckNativePrepareCodeBytes.name())
        );
        assert_eq!(stop.bound, Some(0));
        let needed = stop.needed.expect("size of generated code");
        assert_eq!(needed.unit, StopUnit::Bytes);
        assert!(matches!(needed.amount, filament_exact::Needed::AtLeast(bytes) if bytes > 0));
        prepare_borrowed_relation_for_test(relation, NativePreparationLimits::default(), ctx)
            .unwrap()
            .expect("injected compiler must specialize Commit")
    });
    assert!(coverage.predicates > 0);
}

fn mixed_borrowed_model() -> fsl_bench::world::Model {
    let mut source = fsl_bench::mc::ring(1, 3, false, "");
    source.operations.push(fsl_bench::world::Operation {
        name: "choose".into(),
        modifies: vec![],
        parameters: vec![],
    });
    source.body = concat!(
        "pre Closed using v on M::Cell::step { self.v = 0 }\n",
        "post Advance using v on M::Cell::step { self.v = 1 }\n",
        "post Change using v on M::Cell::choose {\n",
        "  if pre(self.v) = 0 then true else false\n",
        "}\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n",
    )
    .into();
    source
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn a_residual_operation_does_not_displace_the_compiled_assignment() {
    compare_with(mixed_borrowed_model(), 2, true, |relation, _, _| {
        let mut sites = relation.prepared_actions().collect::<Vec<_>>();
        sites.sort_unstable_by(|left, right| left.0.cmp(right.0));
        let [(choose, receiver, Some((NativeIrUnsupported::NoActionFrame, locus))), (step, same, None)] =
            sites.as_slice()
        else {
            panic!("expected one frame-free operation and one compiled sibling: {sites:?}");
        };
        assert!(choose.node.ends_with("/choose"));
        assert!(step.node.ends_with("/step"));
        assert_eq!(receiver, same);
        assert_eq!(&locus.declaration, *choose);
        assert_eq!(
            locus.node,
            NativeIrNodeIdentity::Declaration((*choose).clone())
        );
        relation.compile(&mut Meter).unwrap().unwrap()
    });
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10", "FR-127-AC-23")]
fn public_ordered_product_reports_mixed_action_dispatch() {
    use fsl_analyze::analyze::{Engines, ExecutedRouteClass};
    use fsl_engine_explicit::model_check::{
        check_model_retaining_system_with_accounting, ModelCheckRequest,
    };
    use fsl_foundation::{budget::Budget, evidence::EvidenceMode, RequestIndex};
    use fsl_replay::{CallerLimits, InvariantClause, ModelCheckItem, ModelCheckOutcome};
    use fsl_replay_base::outcome::accounting::{AccountingSettlement, ItemAccounting};

    let world = fsl_bench::world::World::build_with_context(
        &mixed_borrowed_model(),
        &fsl_cst::ParserContext::new(),
    )
    .expect("checked mixed model");
    let invariant = world
        .package
        .checked()
        .state_clauses()
        .iter()
        .find(|clause| clause.name() == "TypeSafety")
        .expect("selected invariant");
    let observed = Arc::new(Executed::default());
    let mut subject = world.subject();
    subject.simulation.input = subject.simulation.input.with_native_probe(observed.clone());
    let mut request = ModelCheckRequest {
        subject,
        workers: 1,
        temporal_clock_selections: &[],
        item: ModelCheckItem::Invariant {
            clause: InvariantClause::of(invariant),
        },
        max_depth: None,
        limits: Default::default(),
        fingerprint: None,
        spill_memory_ceiling_bytes: None,
        reductions: Default::default(),
        smt_encoding: Default::default(),
        smt_run: Default::default(),
    };
    Engines::fsl()
        .unwrap()
        .with_native_model_compiler(Arc::new(fsl_jit::NativeModelCompiler))
        .bind_model_request(&mut request);

    let cancel = filament_exact::Cancel::new();
    let budget = Budget::from_settings(&CallerLimits::default(), &cancel);
    let mut accounting = ItemAccounting::new(RequestIndex::new(0), AccountingSettlement::Result);
    let run = check_model_retaining_system_with_accounting(
        request,
        false,
        EvidenceMode::Off,
        &budget,
        None,
        &mut accounting,
        &mut TestRoot::with_cancel(&cancel).exec(),
    )
    .expect("the ordered mixed product completes");
    let ModelCheckOutcome::HoldsUnchecked { stats } = run.outcome else {
        panic!("expected exact closure, got {:?}", run.outcome);
    };
    assert_eq!(stats.product_states, 2);
    assert_eq!(run.execution_class, Some(ExecutedRouteClass::Mixed));
    assert!(observed.compiled.load(Ordering::Relaxed) > 0);
    assert!(observed.general.load(Ordering::Relaxed) > 0);
    assert!(observed.compiled_test.load(Ordering::Relaxed) > 0);
}

fn packed_test_root() -> TestRoot {
    TestRoot::with_limits(
        fsl_foundation::setting::default_value_limits(),
        &filament_exact::Cancel::new(),
    )
}

fn expand_prepared_root(
    relation: &fsl_eval::simulation::model::BorrowedRelation<'_, '_>,
    ctx: &mut EvalContext<'_>,
) -> (u64, Output) {
    #[derive(Default)]
    struct EnabledOnly(Output);
    impl SuccessorSink for EnabledOnly {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            self.0.observe(event, eval)
        }
    }
    let mut output = EnabledOnly::default();
    let summary = relation
        .root()
        .with_row_view(|row| {
            let context = relation.context(NativeParentOrdinal(0), row).unwrap();
            relation.expand(
                row,
                &context,
                ctx,
                &mut ExpansionScratch::new(&mut []),
                &mut output,
            )
        })
        .unwrap()
        .unwrap();
    (summary.candidates, output.0)
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
fn prepared_positions_ignore_disabled_frame_size_but_charge_real_candidates() {
    let mut source = fsl_bench::mc::ring(1, 64, false, "");
    source.body = concat!(
        "pre Closed using v on M::Cell::step { self.v = 1 }\n",
        "post Update using v on M::Cell::step { self.v = 2 }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v = 0 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = packed_test_root();
    let mut ctx = root.exec();
    let mut simulation = world.simulation();
    simulation.limits.expansion.max_candidates = 1;
    simulation.input = simulation
        .input
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(simulation, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let mut relation = system
        .borrowed_relation(initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    relation
        .prepare_invariant(initial, &mut ctx, &mut Meter)
        .unwrap();
    let (candidates, output) = expand_prepared_root(&relation, &mut ctx);
    assert_eq!(candidates, 1);
    assert!(output.steps.is_empty());
    assert_eq!(relation.packed_action_execution(), (true, false));
}

#[test]
#[trace("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
fn prepared_word_and_fixed_stride_preserve_the_cross_word_write() {
    for (wide, force_stride) in [(false, false), (false, true), (true, false)] {
        let mut model = fsl_bench::mc::ring(1, 3, false, "");
        model.body = concat!(
            "post Advance using v on M::Cell::step { self.v = 2 }\n",
            "invariant TypeSafety using v on M::Cell at current { self.v != 1 }\n",
        )
        .into();
        if wide {
            let prefix = model.int("Prefix");
            model.integers.push(("Prefix".into(), 0, (1_i64 << 62) - 1));
            model.fields.insert(0, ("pad".into(), prefix));
            model.objects[0].1.insert(0, ("pad".into(), 9));
        }
        let world =
            fsl_bench::world::World::build_with_context(&model, &fsl_cst::ParserContext::new())
                .unwrap();
        let root = packed_test_root();
        let mut ctx = root.exec();
        let mut request = world.simulation();
        request.input = request
            .input
            .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
        let system = ModelSystem::new(request, &mut ctx).unwrap();
        let initial = &system.initial_states(&ctx).unwrap()[0];
        if wide {
            let ir = system
                .native_model_ir(&ctx, &mut || Ok::<(), ()>(()))
                .unwrap()
                .unwrap();
            let field = ir.layout.objects[0].variants[0]
                .fields
                .iter()
                .find(|field| field.name == "v")
                .unwrap();
            assert_eq!((field.bit_offset, field.bit_width), (63, 2));
        }
        let mut relation = system
            .borrowed_relation(initial, "TypeSafety", &mut ctx)
            .unwrap()
            .unwrap();
        if force_stride {
            relation
                .prepare_fixed_stride(initial, &mut ctx, &mut Meter)
                .unwrap();
        } else {
            relation
                .prepare_invariant(initial, &mut ctx, &mut Meter)
                .unwrap();
        }
        let reference = system
            .interpreted_borrowed_relation(initial, "TypeSafety", &mut ctx)
            .unwrap()
            .unwrap();
        let (count, output) = expand_prepared_root(&relation, &mut ctx);
        let (expected, oracle) = expand_prepared_root(&reference, &mut ctx);
        assert_eq!(count, expected);
        assert_eq!(output.steps.len(), 1);
        assert_eq!(output.steps, oracle.steps);
        let delivery = relation.completed_delivery().unwrap();
        assert_eq!(delivery.row_bits, if wide { 65 } else { 3 });
        assert_eq!(delivery.row_stride_bytes, if wide { 16 } else { 8 });
        let staged = wide || force_stride;
        assert_eq!((delivery.staged, delivery.direct), (staged, !staged));
        assert_eq!(relation.packed_action_execution(), (staged, !staged));
    }
}

#[test]
#[trace("FR-1070-AC-7", "FR-1070-AC-9", "FR-1097-AC-9", "FR-1097-AC-10")]
fn commit_preparation_tracks_retained_bytes_and_checked_positions() {
    use std::time::Instant;

    #[derive(Default)]
    struct Retained {
        visits: u64,
        bytes: u64,
        ceiling: Option<u64>,
    }
    impl NativeKernelPreparationMeter for Retained {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            self.visits += 1;
            Ok(())
        }

        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            let next = self.bytes.checked_add(bytes).unwrap();
            if self.ceiling.is_some_and(|limit| next > limit) {
                return Err(NativeKernelPreparationStopped);
            }
            self.bytes = next;
            Ok(())
        }
    }

    for size in [2, 12, 14] {
        let source = fixture(Family::TwoPhaseCommit, size, Variant::Split);
        let world =
            fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
                .unwrap();
        let root = packed_test_root();
        let mut ctx = root.exec();
        let mut simulation = world.simulation();
        simulation.input = simulation
            .input
            .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
        let system = ModelSystem::new(simulation, &mut ctx).unwrap();
        let initial = &system.initial_states(&ctx).unwrap()[0];
        let mut meter = Retained::default();
        let started = Instant::now();
        let mut relation = system
            .borrowed_relation(initial, "TypeSafety", &mut ctx)
            .unwrap()
            .unwrap();
        relation
            .prepare_invariant(initial, &mut ctx, &mut meter)
            .unwrap();
        let elapsed = started.elapsed();
        assert!(meter.visits > 0 && meter.bytes > 0);
        let (candidates, output) = expand_prepared_root(&relation, &mut ctx);
        // Each split postcondition keeps its full four-valued write frame.
        // The final no-op has a single empty-frame candidate.
        let frame_candidates: usize = source
            .operations
            .iter()
            .map(|operation| 4_usize.pow(operation.modifies.len() as u32))
            .sum();
        assert_eq!(candidates, frame_candidates as u64);
        assert_eq!(output.steps.len(), 2, "begin and the labeled no-op");
        let delivery = relation
            .completed_delivery()
            .expect("one exhaustive expansion");
        assert!(delivery.direct || delivery.staged);
        assert_eq!(
            relation.packed_action_execution(),
            (delivery.staged, delivery.direct),
            "the measured expansion must have run prepared writes"
        );
        // The system now holds the action kernel. A new relation must admit
        // that kernel, its own position tables and its own C4 batch.
        for limit in [meter.bytes - 1, meter.bytes] {
            let mut fresh = Retained {
                ceiling: Some(limit),
                ..Default::default()
            };
            let mut next = system
                .borrowed_relation(initial, "TypeSafety", &mut ctx)
                .unwrap()
                .unwrap();
            let result = next.prepare_invariant(initial, &mut ctx, &mut fresh);
            if limit == meter.bytes {
                result.unwrap();
                assert_eq!(fresh.bytes, meter.bytes);
            } else {
                assert!(matches!(
                    result,
                    Err(fsl_eval::simulation::model::FusedPrepareError::Preparation(
                        fsl_eval::simulation::NativeModelPreparationError::Compile(
                            NativeKernelCompileError::PreparationStopped
                        )
                    ))
                ));
            }
        }
        eprintln!(
            "Commit n={size} delivery={delivery:?} positions={} candidates={candidates} preparation_us={} retained_code_and_tables={} visits={}",
            source.operations.len(),
            elapsed.as_micros(),
            meter.bytes,
            meter.visits,
        );
    }
}

#[test]
#[trace("FR-1070-AC-14", "FR-1097-AC-9")]
fn ordinary_invariant_fixed_stride_replays_bounded_pages() {
    use filament_exact::{Cancel, StorageBudget, StorageClass};
    use fsl_eval::simulation::model::NativeExecutionProbe;
    use fsl_foundation::setting::default_value_limits;

    #[derive(Debug, Default)]
    struct Checked {
        operations: AtomicUsize,
        replays: AtomicUsize,
    }
    impl NativeExecutionProbe for Checked {
        fn preparing(&self) {}
        fn prepared(&self, _: &str, _: u64, _: u64) {}
        fn expanded(&self, _: u64, _: usize) {}
        fn borrowed_operation(&self, compiled: bool) {
            assert!(compiled);
            self.operations.fetch_add(1, Ordering::Relaxed);
        }
        fn borrowed_reselection(&self) {
            self.replays.fetch_add(1, Ordering::Relaxed);
        }
    }

    struct Record<'a> {
        checked: &'a Checked,
        ready: bool,
        rows: Vec<(NativeRowOrdinal, Arc<[u8]>, Vec<u8>)>,
    }
    impl SuccessorSink for Record<'_> {
        type Error = ExpansionFailure;

        fn observes_disabled(&self) -> bool {
            false
        }

        fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
            assert!(!self.ready);
            assert_eq!(self.checked.operations.load(Ordering::Relaxed), 17);
            self.ready = true;
            Ok(())
        }

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            assert!(self.ready);
            let (ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step)) = event
            else {
                panic!("expected an enabled prepared assignment");
            };
            assert_eq!(step.choice(), NativeRank::Present(0));
            self.rows.push((
                step.occurrence().ordinal(),
                step.encode_transition(eval).unwrap(),
                step.post_state().bytes().to_vec(),
            ));
            Ok(())
        }
    }

    let mut model = fsl_bench::mc::ring(1, 17, false, "");
    model.operations[0].parameters = vec![("destination".into(), model.int("Level"))];
    model.body = concat!(
        "post AssignDestination using v on M::Cell::step { self.v = destination }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 16 }\n",
    )
    .into();
    let prefix = model.int("Prefix");
    model.integers.push(("Prefix".into(), 0, (1_i64 << 62) - 1));
    model.fields.insert(0, ("pad".into(), prefix));
    model.objects[0].1.insert(0, ("pad".into(), 0));
    let world = fsl_bench::world::World::build_with_context(&model, &fsl_cst::ParserContext::new())
        .expect("checked fixed-stride model");
    let checked = Arc::new(Checked::default());
    let cancel = Cancel::new();
    let root = TestRoot::with_limits(default_value_limits(), &cancel);
    let mut eval = root.exec();
    let mut request = world.simulation();
    request.input = request
        .input
        .with_native_probe(checked.clone())
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(request, &mut eval).unwrap();
    let initial = &system.initial_states(&eval).unwrap()[0];
    let mut relation = system
        .borrowed_relation(initial, "TypeSafety", &mut eval)
        .unwrap()
        .unwrap();
    relation
        .prepare_fixed_stride(initial, &mut eval, &mut Meter)
        .unwrap();

    let visit = |budget| {
        checked.operations.store(0, Ordering::Relaxed);
        checked.replays.store(0, Ordering::Relaxed);
        let mut record = Record {
            checked: &checked,
            ready: false,
            rows: Vec::new(),
        };
        let mut scratch = ExpansionScratch::new(&mut []);
        let mut eval = EvalContext::route_root_with_owner(eval.bounds(), budget);
        let summary = relation
            .root()
            .with_row_view(|row| {
                assert_eq!(row.bytes().len(), 16);
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                relation.expand(row, &context, &mut eval, &mut scratch, &mut record)
            })
            .unwrap()
            .unwrap();
        assert_eq!(summary.candidates, 17);
        assert_eq!(record.rows.len(), 17);
        assert!(record.rows.windows(2).all(|pair| pair[0].1 < pair[1].1));
        record.rows
    };
    let unbounded = visit(StorageBudget::new(StorageClass::Builder, 1 << 20));
    assert_eq!(checked.operations.load(Ordering::Relaxed), 17);
    assert_eq!(checked.replays.load(Ordering::Relaxed), 0);
    let paged = visit(StorageBudget::new(StorageClass::Builder, 512));
    assert!(checked.operations.load(Ordering::Relaxed) > 17);
    assert_eq!(checked.replays.load(Ordering::Relaxed), 1);
    assert_eq!(paged, unbounded);
    let minimum = visit(StorageBudget::new(StorageClass::Builder, 64));
    assert!(checked.operations.load(Ordering::Relaxed) > 17);
    assert_eq!(checked.replays.load(Ordering::Relaxed), 1);
    assert_eq!(minimum, unbounded);
    assert_eq!(relation.packed_action_execution(), (true, false));
    assert!(relation.completed_delivery().unwrap().staged);
}

#[derive(Debug)]
enum Rebound {
    Foreign,
    Swapped,
}
impl NativeKernelCompiler for Rebound {
    fn compile(
        &self,
        _: Arc<NativeModelIr>,
        _: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Arc<dyn NativeSuccessorKernel>, NativeKernelCompileError> {
        panic!("borrowed preparation must not compile the whole-model provider")
    }
    fn compile_predicates(
        &self,
        batch: Arc<NativePredicateBatch>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Option<NativeCompiledPredicates>, NativeKernelCompileError> {
        match self {
            Self::Foreign => fsl_jit::NativeModelCompiler.compile_predicates(
                Arc::new(NativePredicateBatch {
                    model: batch.model.clone(),
                    sites: batch.sites.clone(),
                }),
                meter,
            ),
            Self::Swapped => {
                let mut rows = fsl_jit::NativeModelCompiler
                    .compile_predicates(batch, meter)?
                    .unwrap();
                let mut compiled = rows
                    .entries
                    .iter()
                    .enumerate()
                    .filter_map(|(position, entry)| entry.map(|_| position));
                let invariant = compiled.next().expect("compiled invariant site");
                let guard = compiled.next().expect("compiled guard site");
                assert_ne!(
                    rows.batch.sites[invariant].phase,
                    rows.batch.sites[guard].phase
                );
                rows.entries.swap(invariant, guard);
                Ok(Some(rows))
            }
        }
    }
}

#[test]
#[trace("FR-1097-AC-10")]
fn a_structurally_equal_allocation_cannot_replace_the_checked_owner() {
    rejected_binding(
        fixture(Family::TwoPhaseCommit, 2, Variant::Split),
        Rebound::Foreign,
    );
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn a_same_owner_guard_cannot_replace_the_invariant() {
    let mut source = fsl_bench::mc::ring(1, 3, false, "");
    source.body="pre Ready using v on M::Cell::step { self.v = 0 }\npost Advance using v on M::Cell::step { self.v = 1 }\ninvariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n".into();
    rejected_binding(source, Rebound::Swapped);
}

fn rejected_binding(source: fsl_bench::world::Model, compiler: Rebound) {
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut request = world.simulation();
    request.input = request
        .input
        .with_native_kernel_compiler(Arc::new(compiler));
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let mut relation = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    assert_eq!(
        relation.compile(&mut Meter),
        Err(NativeKernelCompileError::MalformedIr)
    );
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn compiled_ring_filters_each_frame_against_its_own_receiver() {
    let source = fsl_bench::mc::ring(
        2,
        3,
        false,
        "invariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n",
    );
    compare(source, 9);
}

#[test]
#[trace("FR-1097-AC-9")]
fn one_interpreted_guard_does_not_displace_the_other_or_the_write() {
    let mut source = fsl_bench::mc::ring(1, 3, false, "");
    source.operations[0].parameters = vec![("destination".into(), source.fields[0].1.clone())];
    source.operations.push(fsl_bench::world::Operation {
        name: "reset".into(),
        modifies: vec!["v".into()],
        parameters: vec![],
    });
    source.body = concat!(
        "pre Checked using v on M::Cell::step { self.v <= 2 }\n",
        "pre Computed using v on M::Cell::step { destination != self.v }\n",
        "post Advance using v on M::Cell::step { self.v = destination }\n",
        "post Reset using v on M::Cell::reset { self.v = 0 }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n",
    )
    .into();
    compare(source, 3);
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn mutex_and_hanoi_specialize_multiwrite_and_residual_guards() {
    let mutex = fixture(Family::Mutex, 2, Variant::Split);
    compare(mutex, 8);
    let hanoi = fixture(Family::Hanoi, 2, Variant::Split);
    compare(hanoi, 9);
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn commit_twelve_exports_layout_and_prepares_checked_conversions() {
    use fsl_eval::simulation::{NativeExpression, NativeObservation};
    let source = fixture(Family::TwoPhaseCommit, 12, Variant::Split);
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut request = world.simulation();
    request.input = request
        .input
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let ir = system
        .native_model_ir(&ctx, &mut || Ok::<(), ()>(()))
        .unwrap()
        .expect("checked Commit layout");
    assert_eq!(ir.layout.objects.len(), 1);
    assert!(ir.layout.bit_len <= 64);
    let invariant_coercion = ir
        .invariants
        .iter()
        .flat_map(|c| &c.nodes)
        .any(|n| matches!(n.expression, NativeExpression::Coerce { .. }));
    let converted_post_assignment =
        ir.operations
            .iter()
            .flat_map(|op| &op.postconditions)
            .any(|clause| {
                clause.nodes.iter().any(|node| {
                    let NativeExpression::Equal(left, right) = node.expression else {
                        return false;
                    };
                    [(left, right), (right, left)]
                        .iter()
                        .any(|&(target, source)| {
                            matches!(
                                clause.nodes[target].expression,
                                NativeExpression::Field {
                                    observation: NativeObservation::Post,
                                    ..
                                }
                            ) && matches!(
                                clause.nodes[source].expression,
                                NativeExpression::Coerce { .. }
                                    | NativeExpression::IntegerIdentity(_)
                            )
                        })
                })
            });
    assert!(
        invariant_coercion || converted_post_assignment,
        "checked Commit must exercise an invariant coercion or converted post assignment"
    );
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let mut relation = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    assert_all_actions_compiled(&relation, source.operations.len());
    let coverage = relation.compile(&mut Meter).unwrap().unwrap();
    assert!(coverage.predicates > 0);
}

#[test]
#[trace("FR-1097-AC-9")]
fn a_declined_table_allocation_leaves_the_interpreter_installed() {
    struct Refuse {
        bytes: u64,
    }
    impl NativeKernelPreparationMeter for Refuse {
        fn visit(&mut self) -> Result<(), NativeKernelPreparationStopped> {
            Ok(())
        }
        fn retain_code(&mut self, bytes: u64) -> Result<(), NativeKernelPreparationStopped> {
            self.bytes = bytes;
            Err(NativeKernelPreparationStopped)
        }
    }
    let source = fixture(Family::TwoPhaseCommit, 2, Variant::Split);
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut request = world.simulation();
    request.input = request
        .input
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let mut relation = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    let mut refusal = Refuse { bytes: 0 };
    assert_eq!(
        relation.compile(&mut refusal),
        Err(NativeKernelCompileError::PreparationStopped)
    );
    assert!(refusal.bytes > 0);
    assert!(relation
        .root()
        .with_row_view(|row| relation.holds(row, &mut ctx))
        .unwrap()
        .unwrap());
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn ordered_effects_include_unchanged_fields_in_small_and_spilled_frames() {
    for width in [1, 4, 5] {
        let mut source = fsl_bench::mc::ring(1, 2, false, "");
        let mut updates = vec!["self.v = 1".to_owned()];
        for index in 1..width {
            let name = format!("w{index}");
            source.fields.push((name.clone(), source.int("Level")));
            source.objects[0].1.push((name.clone(), 0));
            source.operations[0].modifies.push(name.clone());
            updates.push(format!("self.{name} = 0"));
        }
        source.body = format!(
            "post Advance using v on M::Cell::step {{ {} }}\n\
             invariant TypeSafety using v on M::Cell at current {{ self.v <= 1 }}\n",
            updates.join(" and ")
        );
        // First step changes only v. At the second state every write is a no-op.
        compare_with(source, 2, false, |relation, _, _| {
            assert_all_actions_compiled(relation, 1);
            relation.compile(&mut Meter).unwrap().unwrap()
        });
    }
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn singleton_effect_at_word_end_is_an_unchanged_write() {
    let mut source = fsl_bench::mc::ring(1, 2, false, "");
    source.integers[0].2 = i64::MAX;
    source.integers.push(("Only".into(), 0, 0));
    source.fields.push(("zz".into(), source.int("Only")));
    source.objects[0].1.push(("zz".into(), 0));
    source.operations[0].modifies = vec!["zz".into()];
    source.body = concat!(
        "post Same using v on M::Cell::step { self.zz = 0 }\n",
        "invariant TypeSafety using v on M::Cell at current { self.zz = 0 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let system = ModelSystem::new(world.simulation(), &mut ctx).unwrap();
    let ir = system
        .native_model_ir(&ctx, &mut || Ok::<(), ()>(()))
        .unwrap()
        .unwrap();
    let field = ir.layout.objects[0].variants[0].fields.last().unwrap();
    assert_eq!((field.bit_offset, field.bit_width), (64, 0));
    compare(source, 1);
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn prepared_assignment_never_publishes_a_value_outside_ordinary_limits() {
    use fsl_foundation::stop_record::StopCause;

    let mut source = fsl_bench::mc::ring(1, 3, false, "");
    source.body = concat!(
        "post Step using v on M::Cell::step {\n",
        "  (pre(self.v) = 0 and self.v = 2) or (pre(self.v) = 1 and self.v = 2)\n",
        "}\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n",
    )
    .into();
    let world =
        fsl_bench::world::World::build_with_context(&source, &fsl_cst::ParserContext::new())
            .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let mut request = world.simulation();
    let observed = Arc::new(Executed::default());
    request.input = request
        .input
        .with_native_probe(observed.clone())
        .with_native_kernel_compiler(Arc::new(fsl_jit::NativeModelCompiler));
    let system = ModelSystem::new(request, &mut ctx).unwrap();
    let initial = &system.initial_states(&ctx).unwrap()[0];
    let mut compiled = system
        .borrowed_relation(initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    let general = system
        .interpreted_borrowed_relation(initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    compiled.compile(&mut Meter).unwrap().unwrap();
    assert_all_actions_compiled(&compiled, 1);
    let tight = TestRoot::with_limits(
        filament_exact::ValueLimits {
            integer_bits: 1,
            ..crate::route::value_limits()
        },
        &filament_exact::Cancel::new(),
    );
    let exercise = |relation: &fsl_eval::simulation::model::BorrowedRelation<'_, '_>,
                    mut eval: EvalContext<'_>| {
        relation
            .root()
            .with_row_view(|row| {
                let context = relation.context(NativeParentOrdinal(0), row).unwrap();
                let mut output = Output::default();
                let result = relation.expand(
                    row,
                    &context,
                    &mut eval,
                    &mut ExpansionScratch::new(&mut []),
                    &mut output,
                );
                (result, output)
            })
            .unwrap()
    };
    for relation in [&compiled, &general] {
        let (result, output) = exercise(relation, tight.exec());
        assert!(
            matches!(result, Err(ExpansionFailure::Stopped(stop)) if stop.cause == StopCause::ValueLimit)
        );
        assert!(output.steps.is_empty());
    }
    let (_, expected) = exercise(&general, root.exec());
    let (result, actual) = exercise(&compiled, root.exec());
    assert!(result.unwrap().enabled);
    assert_eq!(actual.steps, expected.steps);
    assert_eq!(actual.steps.len(), 1);
    let step = actual.steps.values().next().unwrap();
    assert_eq!(step.writes.len(), 1);
    assert_eq!(step.writes[0].value, 2);
    assert!(observed.compiled.load(Ordering::Relaxed) > 0);
}
