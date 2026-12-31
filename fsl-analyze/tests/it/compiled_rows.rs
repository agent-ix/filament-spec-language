// SPDX-License-Identifier: AGPL-3.0-or-later
//! Differential checks for independently specialized borrowed operations.

use crate::route::TestRoot;
use fsl_bench::field_fixture::{fixture, Family, Variant};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{
    model::{
        compiled_rows::{NativeCompiledRows, RowCoverage},
        ModelSystem, NativeKernelPreparationMeter, NativeKernelPreparationStopped,
    },
    runtime_contract::{ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink},
    ExpansionFailure, NativeKernelCompileError, NativeKernelCompiler, NativeModelIr,
    NativeParentOrdinal, NativeSuccessorKernel, TransitionSystem,
};
use ix_trace_rs::trace;
use std::collections::{BTreeSet, VecDeque};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;

#[derive(Default, Debug)]
struct Executed {
    compiled: AtomicUsize,
    general: AtomicUsize,
    compiled_test: AtomicUsize,
    general_test: AtomicUsize,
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
        let count = if compiled {
            &self.compiled_test
        } else {
            &self.general_test
        };
        count.fetch_add(1, Ordering::Relaxed);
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

#[derive(PartialEq, Eq, Debug)]
struct Write {
    population: filament_checked::key::DeclarationKey,
    object: filament_exact::ObjectReference,
    field: filament_checked::key::DeclarationKey,
    value: u64,
}

struct Output<'a, 'b> {
    ctx: &'a EvalContext<'b>,
    edges: Vec<(Vec<u8>, Vec<u8>)>,
    writes: Vec<Vec<Write>>,
    positions: BTreeSet<u128>,
    enabled: Vec<u128>,
}
impl SuccessorSink for Output<'_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        _eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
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
                self.writes.push(writes);
                self.edges.push((
                    step.encode_transition(self.ctx).unwrap().to_vec(),
                    step.post_state().bytes().to_vec(),
                ));
                self.enabled.push(step.occurrence().ordinal().0);
                step.occurrence()
            }
            other => panic!("unexpected transition {other:?}"),
        };
        assert!(self.positions.insert(occurrence.ordinal().0));
        Ok(())
    }
}

fn compare(model: fsl_bench::world::Model, states: usize, mixed: bool) -> RowCoverage {
    compare_with(model, states, mixed, |relation, _| {
        relation
            .compile(&mut Meter)
            .unwrap()
            .expect("compiled plan")
    })
}

fn compare_with(
    model: fsl_bench::world::Model,
    states: usize,
    mixed: bool,
    prepare: impl FnOnce(
        &mut fsl_eval::simulation::model::BorrowedRelation<'_, '_>,
        &EvalContext<'_>,
    ) -> RowCoverage,
) -> RowCoverage {
    let world = fsl_bench::world::World::build_with_context(&model, &fsl_cst::ParserContext::new())
        .unwrap();
    let root = TestRoot::new();
    let mut ctx = root.exec();
    let keys = root.exec();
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
    let coverage = prepare(&mut relation, &ctx);
    let general = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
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
        let mut output = Output {
            ctx: &keys,
            edges: vec![],
            writes: vec![],
            positions: BTreeSet::new(),
            enabled: vec![],
        };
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
                assert_eq!(output.positions.len() as u64, summary.candidates);
                assert_eq!(
                    relation.holds(row, &mut ctx).unwrap(),
                    oracle.findings.is_empty()
                );
                assert_eq!(choices.len(), output.edges.len());
                for choice in choices {
                    let ordinal = choice.occurrence().ordinal().0;
                    let edge = &output.edges[output
                        .enabled
                        .iter()
                        .position(|position| *position == ordinal)
                        .expect("the original occurrence was published")];
                    let mut selected = Output {
                        ctx: &keys,
                        edges: vec![],
                        writes: vec![],
                        positions: BTreeSet::new(),
                        enabled: vec![],
                    };
                    relation
                        .execute_choice(choice, &context, &mut ctx, &mut scratch, &mut selected)
                        .unwrap();
                    assert_eq!(selected.positions, BTreeSet::from([ordinal]));
                    assert_eq!(selected.edges.as_slice(), std::slice::from_ref(edge));
                }
                if mixed && seen.len() == 1 {
                    assert!(observed.general.load(Ordering::Relaxed) > 0);
                    assert!(observed.general_test.load(Ordering::Relaxed) > 0);
                }
                let mut reference = Output {
                    ctx: &keys,
                    edges: vec![],
                    writes: vec![],
                    positions: BTreeSet::new(),
                    enabled: vec![],
                };
                let context = general
                    .context(NativeParentOrdinal(seen.len() as u128), row)
                    .unwrap();
                general
                    .expand(row, &context, &mut ctx, &mut scratch, &mut reference)
                    .unwrap();
                assert_eq!(output.edges, reference.edges);
                assert_eq!(output.writes, reference.writes);
                assert_eq!(output.positions, reference.positions);
                if model.operations.len() == 1 {
                    for writes in &output.writes {
                        let fields = &model.operations[0].modifies;
                        assert_eq!(writes.len(), fields.len());
                        for (write, name) in writes.iter().zip(fields) {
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
        output.edges.sort();
        assert_eq!(output.edges, expected);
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
    let operations = source.operations.len();
    let coverage = compare(source, 18, false);
    assert_eq!(coverage.writes, operations);
    assert!(coverage.predicates > 0);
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
    let operations = source.operations.len();
    let coverage = compare_with(source, 18, false, |relation, ctx| {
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
    assert_eq!(coverage.writes, operations);
    assert!(coverage.predicates > 0);
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn a_residual_operation_does_not_displace_the_compiled_assignment() {
    let mut source = fsl_bench::mc::ring(1, 3, false, "");
    source.operations.push(fsl_bench::world::Operation {
        name: "choose".into(),
        modifies: vec!["v".into()],
        parameters: vec![],
    });
    source.body = concat!(
        "pre Closed using v on M::Cell::step { self.v = 0 }\n",
        "post Advance using v on M::Cell::step { self.v = 1 }\n",
        "post Change using v on M::Cell::choose { self.v != pre(self.v) }\n",
        "invariant TypeSafety using v on M::Cell at current { self.v <= 2 }\n",
    )
    .into();
    assert_eq!(
        compare(source, 3, false),
        RowCoverage {
            writes: 1,
            predicates: 3
        }
    );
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
    fn compile_borrowed(
        &self,
        model: Arc<NativeModelIr>,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<Option<NativeCompiledRows>, NativeKernelCompileError> {
        match self {
            Self::Foreign => {
                fsl_jit::NativeModelCompiler.compile_borrowed(Arc::new((*model).clone()), meter)
            }
            Self::Swapped => {
                let mut rows = fsl_jit::NativeModelCompiler
                    .compile_borrowed(model, meter)?
                    .unwrap();
                std::mem::swap(
                    &mut rows.invariants[0][0],
                    &mut rows.actions[0][0].guards[0],
                );
                Ok(Some(rows))
            }
        }
    }
}

#[test]
#[trace("FR-1097-AC-9")]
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
    assert_eq!(
        compare(source, 9, false),
        RowCoverage {
            writes: 0,
            predicates: 4
        }
    );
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
    assert_eq!(
        compare(source, 3, true),
        RowCoverage {
            writes: 1,
            predicates: 2
        }
    );
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn mutex_and_hanoi_specialize_multiwrite_and_residual_guards() {
    let mutex = fixture(Family::Mutex, 2, Variant::Split);
    let count = mutex.operations.len();
    assert_eq!(compare(mutex, 8, false).writes, count);
    let hanoi = fixture(Family::Hanoi, 2, Variant::Split);
    let coverage = compare(hanoi, 9, false);
    assert!(coverage.writes > 0 && coverage.predicates > 1);
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn commit_twelve_has_layout_and_conversions_not_an_absent_ir() {
    use fsl_eval::simulation::NativeExpression;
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
    let coercions = ir
        .invariants
        .iter()
        .flat_map(|c| &c.nodes)
        .filter(|n| matches!(n.expression, NativeExpression::Coerce { .. }))
        .count();
    let wrapped = ir
        .operations
        .iter()
        .flat_map(|op| &op.postconditions)
        .flat_map(|c| &c.nodes)
        .filter(|n| {
            matches!(
                n.expression,
                NativeExpression::Coerce { .. } | NativeExpression::IntegerIdentity(_)
            )
        })
        .count();
    assert!(
        coercions + wrapped > 0,
        "the historical profile rejected conversions"
    );
    let initial = system.initial_states(&ctx).unwrap()[0].clone();
    let mut relation = system
        .borrowed_relation(&initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    let coverage = relation.compile(&mut Meter).unwrap().unwrap();
    assert_eq!(coverage.writes, source.operations.len());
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
    assert!(
        refusal.bytes
            >= (std::mem::size_of::<fsl_eval::simulation::model::compiled_rows::RowAction>()
                * source.operations.len()) as u64
    );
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
        assert_eq!(compare(source, 2, false).writes, 1);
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
    let coverage = compare(source, 1, false);
    assert_eq!(coverage.writes, 0);
    assert!(coverage.predicates >= 2);
}

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn rejected_residual_never_publishes_an_oversized_value() {
    // All three candidate ranks fail at zero. Rank two exceeds the tight
    // limit, so any attempt to publish it before testing is observable.
    let mut source = fsl_bench::mc::ring(1, 3, false, "");
    source.body = concat!(
        "post Step using v on M::Cell::step { self.v < pre(self.v) }\n",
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
        .borrowed_relation(initial, "TypeSafety", &mut ctx)
        .unwrap()
        .unwrap();
    assert_eq!(
        compiled.compile(&mut Meter).unwrap().unwrap(),
        RowCoverage {
            writes: 0,
            predicates: 2
        }
    );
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
                let mut choices = 0;
                relation
                    .visit_choices(&context, &mut eval, |_, _| {
                        choices += 1;
                        Ok(())
                    })
                    .unwrap();
                let mut output = Output {
                    ctx: &ctx,
                    edges: vec![],
                    writes: vec![],
                    positions: BTreeSet::new(),
                    enabled: vec![],
                };
                relation
                    .expand(
                        row,
                        &context,
                        &mut eval,
                        &mut ExpansionScratch::new(&mut []),
                        &mut output,
                    )
                    .unwrap();
                assert_eq!((choices, output.edges.len()), (0, 0));
                assert_eq!(output.positions, BTreeSet::from([0, 1, 2]));
                output.edges
            })
            .unwrap()
    };
    let expected = exercise(&general, tight.exec());
    assert_eq!(exercise(&compiled, tight.exec()), expected);
    assert_eq!(observed.compiled_test.load(Ordering::Relaxed), 0);
    assert_eq!(exercise(&compiled, root.exec()), expected);
    assert!(observed.compiled_test.load(Ordering::Relaxed) > 0);
}
