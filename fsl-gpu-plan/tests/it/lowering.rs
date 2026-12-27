// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked model fixtures for the admitted device target.

use filament_eval::FamilyOutcome;
use filament_exact::{Cancel, CancelCause, Outcome, Value};
use filament_semantic_value::object_closure::ObjectClosure;
use fsl_bench::mc::ring;
use fsl_bench::route;
use fsl_bench::world::{World, AMPLE};
use fsl_eval::context::EvalContext;
use fsl_eval::execution::{PrepareFailure, PrepareLimits, PrepareSteps};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_gpu::GpuDevice;
use fsl_gpu_plan::{BooleanKernel, GpuPlanError, PlanRefusal};
use fsl_plan::{
    Block, BlockId, Edge, Function, FunctionId, Instr, Plan, Rep, Root, SlotId, Terminator,
};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

fn toggle_world() -> World {
    world_with_body(
        r#"
        function Next using val(bit: Boolean): Boolean pure {
            if bit then false else true
        }
        predicate IsSet using val(bit: Boolean): Boolean {
            if bit then true else false
        }
        function Numeric using val(bit: Int[0, 1]): Boolean pure { bit = 1 }
        function Negate using val(bit: Boolean): Boolean pure { not bit }
        post Step using v on M::Cell::step {
            IsSet(self.v = 1) = Next(pre(self.v) = 1)
        }
    "#,
    )
}

pub(super) fn world_with_body(body: &str) -> World {
    let mut model = ring(1, 2, false, "");
    model
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    model.body = body.to_owned();
    World::build_with_context(&model, &fsl_cst::ParserContext::new())
        .expect("the toggle model checks and its initial snapshot admits")
}

pub(super) fn function_index(world: &World, name: &str) -> usize {
    let graph = world.package.checker_record();
    let identity = graph
        .checked()
        .functions()
        .callable(name)
        .expect("the name selects a checked function")
        .identity();
    (0..)
        .map_while(|index| graph.function_identity_at(index).map(|key| (index, key)))
        .find(|(_, key)| key == identity)
        .expect("the function has a checked index")
        .0
}

pub(super) fn pure_objects(world: &World, ctx: &EvalContext<'_>) -> ObjectEnvironment {
    ObjectEnvironment::new(
        ObjectClosure::new(
            world.package.checked().scope().types(),
            [],
            &[],
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("the pure calls admit the empty object environment"),
    )
}

pub(super) fn invoke_native(
    world: &World,
    name: &str,
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
    input: Value,
) -> u32 {
    let name = QualifiedName::unqualified(name, ctx.bounds(), ctx.builder())
        .expect("the function name is admitted");
    let evaluation = world
        .package
        .call(&name, vec![input], objects, ctx)
        .expect("the interpreter evaluates the checked function");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(result))) => u32::from(result),
        other => panic!("the checked fixture should produce a Boolean, got {other:?}"),
    }
}

fn state_word(world: &World, state: &ModelSimState) -> u32 {
    let value = state
        .state()
        .populations
        .get(&world.population)
        .and_then(|objects| objects.get("c0"))
        .and_then(|object| object.fields.get(&world.key("Cell/v")))
        .expect("the admitted state has the toggle field");
    let Value::Integer(value) = value.as_ref() else {
        panic!("the checked toggle stores an integer word");
    };
    u32::try_from(value.to_u64().expect("the toggle field is nonnegative"))
        .expect("the toggle field fits a word")
}

fn checked_transition_words(world: &World, ctx: &mut EvalContext<'_>) -> [u32; 2] {
    let model = ModelSystem::new(world.simulation(), ctx).expect("the toggle model admits");
    let initial = model.try_initial(ctx).expect("the initial snapshot admits");
    let [mut state]: [_; 1] = initial
        .try_into()
        .expect("the fixture has one initial snapshot");
    let mut words = [0; 2];
    for (index, word) in words.iter_mut().enumerate() {
        assert_eq!(usize::try_from(state_word(world, &state)).unwrap(), index);
        let expanded = model
            .successors(&state, ctx)
            .expect("a checked state expands without a stop");
        let [(_, next)]: [_; 1] = expanded
            .successors
            .try_into()
            .expect("the named transition has exactly one checked successor");
        *word = state_word(world, &next);
        state = next;
    }
    words
}

#[test]
#[trace("FR-1085-AC-1")]
#[ignore = "requires a qualified CUDA device"]
fn checked_transition_and_predicate_match_the_native_model() {
    let world = toggle_world();
    let cancel = Cancel::new();
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let device = GpuDevice::probe().expect("the qualification host exposes CUDA");
    let objects = pure_objects(&world, &ctx);
    let transitions = checked_transition_words(&world, &mut ctx);
    let input: Vec<_> = (0..259).map(|index| index % 2).collect();
    let limits = PrepareLimits::default();

    for name in ["Next", "IsSet"] {
        let cpu = [false, true].map(|argument| {
            invoke_native(&world, name, &objects, &mut ctx, Value::Boolean(argument))
        });
        if name == "Next" {
            assert_eq!(cpu, transitions);
        } else {
            assert_eq!(cpu, [0, 1]);
        }
        let lowered = BooleanKernel::lower_function(
            world.package.checker_record(),
            function_index(&world, name),
            &mut PrepareSteps::new(&limits, &cancel),
        )
        .expect("the checked function lowers through the shared Boolean plan");
        let mut kernel = lowered
            .prepare(&device, &cancel)
            .expect("the device prepares the emitted PTX");
        let expected: Vec<_> = input
            .iter()
            .map(|word| cpu[usize::try_from(*word).unwrap()])
            .collect();
        let output = kernel
            .dispatch(&input, 4096, &cancel)
            .expect("the padded group completes");
        assert_eq!(output, expected, "{name}");
    }

    let graph = world.package.checker_record();
    let seed_plan = fsl_plan::lower(
        graph,
        &[Root::Function(function_index(&world, "Next"))],
        fsl_plan::coverage(),
        &mut PrepareSteps::new(&limits, &cancel),
    )
    .expect("the checked function lowers");
    let entry = *seed_plan.roots[0]
        .as_ref()
        .expect("the checked root admits");
    let plan = Plan {
        functions: vec![Function {
            location: seed_plan.plan.functions[entry.0].location.clone(),
            params: vec![Some(SlotId(0))],
            slots: vec![Rep::Boolean; 2],
            blocks: vec![
                Block {
                    params: vec![],
                    instrs: vec![Instr::Const {
                        dst: SlotId(1),
                        word: 0,
                    }],
                    end: Terminator::Jump(Edge {
                        to: BlockId(1),
                        args: vec![SlotId(1), SlotId(0)],
                    }),
                },
                Block {
                    params: vec![SlotId(0), SlotId(1)],
                    instrs: vec![],
                    end: Terminator::Return(SlotId(1)),
                },
            ],
            result: Rep::Boolean,
        }],
        identities: vec![None],
        ops: vec![],
    };
    let lowered = BooleanKernel::from_plan(
        &plan,
        FunctionId(0),
        &mut PrepareSteps::new(&limits, &cancel),
    )
    .expect("the overlapping block transfer is a valid plan");
    let mut kernel = lowered
        .prepare(&device, &cancel)
        .expect("the device prepares the parallel transfer");
    assert_eq!(kernel.dispatch(&[0, 1], 16, &cancel).unwrap(), [0, 1]);
}

#[test]
#[trace("FR-1085-AC-2")]
fn unsupported_words_operations_and_transfers_fail_before_device_load() {
    let world = toggle_world();
    let graph = world.package.checker_record();
    let cancel = Cancel::new();
    let limits = PrepareLimits::default();
    let lower = |name| {
        BooleanKernel::lower_function(
            graph,
            function_index(&world, name),
            &mut PrepareSteps::new(&limits, &cancel),
        )
    };
    let numeric = lower("Numeric");
    assert!(matches!(
        numeric,
        Err(GpuPlanError::Refused(PlanRefusal::SlotRepresentation {
            representation: Rep::Int { low: 0, high: 1 },
            ..
        }))
    ));
    let negate = lower("Negate");
    assert!(matches!(
        negate,
        Err(GpuPlanError::Refused(PlanRefusal::Instruction {
            instruction: "Kernel",
            ..
        }))
    ));

    let mut lowered = fsl_plan::lower(
        graph,
        &[Root::Function(function_index(&world, "Next"))],
        fsl_plan::coverage(),
        &mut PrepareSteps::new(&limits, &cancel),
    )
    .expect("the named branch lowers");
    let entry = *lowered.roots[0].as_ref().expect("the checked root admits");
    let Terminator::Branch { then, .. } = &mut lowered.plan.functions[entry.0].blocks[0].end else {
        panic!("the named conditional lowers to a branch");
    };
    then.to = BlockId(usize::MAX);
    assert!(matches!(
        BooleanKernel::from_plan(
            &lowered.plan,
            entry,
            &mut PrepareSteps::new(&limits, &cancel)
        ),
        Err(GpuPlanError::Refused(PlanRefusal::Transfer(usize::MAX)))
    ));

    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let objects = pure_objects(&world, &ctx);
    let native = [false, true]
        .map(|input| invoke_native(&world, "Negate", &objects, &mut ctx, Value::Boolean(input)));
    assert_eq!(native, [1, 0]);
}

#[test]
#[trace("FR-1085-AC-2")]
fn preparation_bounds_slot_definitions_across_transfers() {
    let world = toggle_world();
    let cancel = Cancel::new();
    let limits = PrepareLimits::default();
    let mut lowered = fsl_plan::lower(
        world.package.checker_record(),
        &[Root::Function(function_index(&world, "Next"))],
        fsl_plan::coverage(),
        &mut PrepareSteps::new(&limits, &cancel),
    )
    .expect("the named branch lowers");
    let entry = *lowered.roots[0].as_ref().expect("the checked root admits");
    let function = &mut lowered.plan.functions[entry.0];
    function.params = vec![Some(SlotId(0))];
    function.slots = vec![Rep::Boolean; 32];
    function.blocks = (1..=16)
        .map(|next| Block {
            params: vec![],
            instrs: Vec::new(),
            end: if next < 16 {
                Terminator::Jump(Edge {
                    to: BlockId(next),
                    args: vec![],
                })
            } else {
                Terminator::Return(SlotId(0))
            },
        })
        .collect();
    function.blocks[0].instrs = (1..32)
        .map(|index| Instr::Const {
            dst: SlotId(index),
            word: 0,
        })
        .collect();

    // This covers the blocks and immediate instructions, but not the cost of
    // propagating 32 definitions across 15 edges.
    let bounded = PrepareLimits {
        compile_steps: 256,
        ..limits
    };
    let emit = |limits| {
        BooleanKernel::from_plan(
            &lowered.plan,
            entry,
            &mut PrepareSteps::new(limits, &cancel),
        )
    };
    assert!(matches!(
        emit(&bounded),
        Err(GpuPlanError::Preparation(PrepareFailure::Limit(_)))
    ));
    assert!(emit(&limits).is_ok());
    cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        emit(&limits),
        Err(GpuPlanError::Preparation(PrepareFailure::Cancelled(
            CancelCause::Requested
        )))
    ));
}
