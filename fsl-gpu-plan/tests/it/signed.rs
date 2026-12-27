// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact signed predicates through the checked Plan and CUDA word ABI.

use filament_exact::{Cancel, CancelCause, Integer, Value};
use fsl_bench::route;
use fsl_bench::world::{World, AMPLE};
use fsl_eval::execution::{PrepareLimits, PrepareSteps};
use fsl_gpu::{GpuDevice, GpuError};
use fsl_gpu_plan::{GpuPlanError, PlanRefusal, SignedKernel};
use fsl_plan::{FunctionId, Instr, Lowered, OpId, Rep, Repr, Root, SlotId, Terminator};
use ix_trace_rs::trace;

use super::lowering::{function_index, invoke_native, pure_objects, world_with_body};

fn signed_world() -> World {
    world_with_body(
        r#"
        function Wide using val(x: Int[-2147483648, 2147483647]): Boolean pure {
            (if x < 0 then 2147483648 else 0) > x
        }
        function WideTransfer using val(x: Int[-2147483648, 2147483647]): Boolean pure {
            (if x < 0 then 2147483648 else 0) > 2147483647
        }
        function Original using val(x: Int[0, 10]): Boolean pure { x <= 5 }
        function Expanded using val(x: Int[0, 10]): Boolean pure { x <= 7 }
        function Restricted using val(x: Int[0, 10]): Boolean pure { x < 5 }
        function Equivalent using val(x: Int[0, 10]): Boolean pure { x < 6 }
        function Small using val(x: Int[-2, 2]): Boolean pure { x >= 0 }
        function Unsupported using val(x: Int[-2, 2]): Boolean pure { x = x }
        function OutsideAbi using val(x: Int[-2147483648, 2147483648]): Boolean pure { x < 0 }
        function OutsideRegister using val(x: Int[-2, 2]): Boolean pure { x < 9223372036854775808 }
    "#,
    )
}

fn lowered<'a>(
    world: &'a World,
    name: &str,
    meter: &mut PrepareSteps<'_>,
) -> (Lowered<'a>, FunctionId) {
    let lowered = fsl_plan::lower_with_signed_order_literals(
        world.package.checker_record(),
        &[Root::Function(function_index(world, name))],
        fsl_plan::coverage(),
        meter,
    )
    .expect("the checked source lowers through the shared plan");
    let entry = *lowered.roots[0].as_ref().expect("the checked root admits");
    (lowered, entry)
}

fn bits(input: i32) -> u32 {
    u32::from_ne_bytes(input.to_ne_bytes())
}

#[test]
#[trace("FR-1085-AC-3")]
#[ignore = "requires a qualified CUDA device"]
fn checked_signed_predicates_match_native_on_device() {
    let world = signed_world();
    let cancel = Cancel::new();
    let limits = PrepareLimits::default();
    let device = GpuDevice::probe().expect("the qualification host exposes CUDA");
    let bounds = route::bounds(AMPLE);
    let mut ctx = route::root(&bounds);
    let objects = pure_objects(&world, &ctx);
    let inputs = [i32::MIN, -2, -1, 0, 1, i32::MAX];
    let canonical: Vec<i32> = (0..=10).collect();
    for (name, cases) in [
        ("Wide", inputs.as_slice()),
        ("WideTransfer", inputs.as_slice()),
        ("Original", canonical.as_slice()),
        ("Expanded", canonical.as_slice()),
        ("Restricted", canonical.as_slice()),
        ("Equivalent", canonical.as_slice()),
        ("Small", &[-2, -1, 0, 1, 2][..]),
    ] {
        let mut gpu = SignedKernel::lower_function(
            world.package.checker_record(),
            function_index(&world, name),
            &mut PrepareSteps::new(&limits, &cancel),
        )
        .expect("the checked integer predicate lowers")
        .prepare(&device, &cancel)
        .expect("the CUDA device loads the admitted predicate");
        let native: Vec<_> = cases
            .iter()
            .map(|&argument| {
                invoke_native(
                    &world,
                    name,
                    &objects,
                    &mut ctx,
                    Value::Integer(Integer::from(i64::from(argument))),
                )
            })
            .collect();
        if name == "WideTransfer" {
            assert_eq!(native, [1, 1, 1, 0, 0, 0]);
        }
        for size in [cases.len(), 255, 256, 257] {
            let words: Vec<_> = cases.iter().copied().cycle().take(size).map(bits).collect();
            let expected: Vec<_> = native.iter().copied().cycle().take(size).collect();
            assert_eq!(
                gpu.dispatch(&words, 4096, &cancel).unwrap(),
                expected,
                "{name}, {size} rows"
            );
        }
        if name == "Small" {
            assert!(matches!(
                gpu.dispatch(&[bits(-2), bits(-1), bits(-3)], 24, &cancel),
                Err(GpuPlanError::SignedInput(2))
            ));
            assert!(matches!(
                gpu.dispatch(&[bits(-2), bits(0)], 15, &cancel),
                Err(GpuPlanError::Device(GpuError::DeviceMemoryLimit {
                    needed: 16,
                    limit: 15
                }))
            ));
            let stopped = Cancel::new();
            stopped.cancel(CancelCause::Requested);
            assert!(matches!(
                gpu.dispatch(&[bits(0)], 8, &stopped),
                Err(GpuPlanError::Device(GpuError::Cancelled(
                    CancelCause::Requested
                )))
            ));
        }
    }
}

#[test]
#[trace("FR-1085-AC-2", "FR-1085-AC-3")]
fn signed_admission_checks_order_operands_and_declared_input() {
    let world = signed_world();
    let cancel = Cancel::new();
    let limits = PrepareLimits::default();
    let meter = || PrepareSteps::new(&limits, &cancel);
    let (mut lowered, entry) = lowered(&world, "Small", &mut meter());
    let emits = |plan: &fsl_plan::Plan<'_>| SignedKernel::from_plan(plan, entry, &mut meter());
    assert!(emits(&lowered.plan).is_ok());
    let ordinary = fsl_plan::lower(
        world.package.checker_record(),
        &[Root::Function(function_index(&world, "Small"))],
        fsl_plan::coverage(),
        &mut meter(),
    )
    .unwrap();
    let ordinary_entry = *ordinary.roots[0].as_ref().unwrap();
    assert!(ordinary.plan.functions[ordinary_entry.0]
        .slots
        .contains(&Rep::Handle));
    for name in ["Unsupported", "OutsideAbi", "OutsideRegister"] {
        let result = SignedKernel::lower_function(
            world.package.checker_record(),
            function_index(&world, name),
            &mut meter(),
        );
        assert!(match name {
            "Unsupported" => matches!(
                result,
                Err(GpuPlanError::Refused(PlanRefusal::Instruction {
                    instruction: "Kernel",
                    ..
                }))
            ),
            "OutsideAbi" => matches!(result, Err(GpuPlanError::Refused(PlanRefusal::Signature))),
            _ => matches!(
                result,
                Err(GpuPlanError::Refused(PlanRefusal::SlotRepresentation {
                    representation: Rep::Handle,
                    ..
                }))
            ),
        });
    }

    let function = &lowered.plan.functions[entry.0];
    let (instruction, (dst, op, args)) = function.blocks[0]
        .instrs
        .iter()
        .enumerate()
        .find_map(|(index, instr)| {
            if let Instr::Kernel { dst, op, args } = *instr {
                Some((index, (dst, op, args)))
            } else {
                None
            }
        })
        .expect("Small lowers into an ordering operation");
    lowered.plan.ops[op.0].operands[0] = Repr::Handle;
    assert!(matches!(
        emits(&lowered.plan),
        Err(GpuPlanError::Refused(PlanRefusal::Instruction {
            instruction: "Kernel",
            ..
        }))
    ));
    lowered.plan.ops[op.0].operands[0] = Repr::Register;

    lowered.plan.functions[entry.0].blocks[0].instrs[instruction] = Instr::Kernel {
        dst,
        op: OpId(usize::MAX),
        args,
    };
    assert!(matches!(
        emits(&lowered.plan),
        Err(GpuPlanError::Refused(PlanRefusal::OperationIndex(
            usize::MAX
        )))
    ));

    let right = args[1].expect("ordering has two arguments");
    lowered.plan.functions[entry.0].blocks[0].instrs[instruction] = Instr::Kernel {
        dst,
        op,
        args: [None, Some(right)],
    };
    assert!(matches!(
        emits(&lowered.plan),
        Err(GpuPlanError::Refused(PlanRefusal::Instruction {
            instruction: "Kernel",
            ..
        }))
    ));

    let left = args[0].expect("ordering has a left argument");
    lowered.plan.functions[entry.0].blocks[0].instrs[instruction] = Instr::Kernel {
        dst: left,
        op,
        args,
    };
    assert!(
        matches!(emits(&lowered.plan), Err(GpuPlanError::Refused(PlanRefusal::BooleanRepresentation(slot))) if slot == left.0)
    );

    let boolean = SlotId(lowered.plan.functions[entry.0].slots.len());
    let function = &mut lowered.plan.functions[entry.0];
    function.slots.push(Rep::Boolean);
    function.blocks[0].instrs[instruction] = Instr::Kernel {
        dst,
        op,
        args: [Some(boolean), Some(right)],
    };
    assert!(
        matches!(emits(&lowered.plan), Err(GpuPlanError::Refused(PlanRefusal::UndefinedSlot(slot))) if slot == boolean.0)
    );
    lowered.plan.functions[entry.0].blocks[0].instrs.insert(
        instruction,
        Instr::Const {
            dst: boolean,
            word: 0,
        },
    );
    assert!(
        matches!(emits(&lowered.plan), Err(GpuPlanError::Refused(PlanRefusal::OperandRepresentation(slot))) if slot == boolean.0)
    );
}

#[test]
#[trace("FR-1085-AC-2", "FR-1085-AC-3")]
fn signed_admission_checks_mixed_control_and_transfer_bounds() {
    let world = signed_world();
    let cancel = Cancel::new();
    let limits = PrepareLimits::default();
    let meter = || PrepareSteps::new(&limits, &cancel);
    let (mut lowered, entry) = lowered(&world, "WideTransfer", &mut meter());
    let emits = |plan: &fsl_plan::Plan<'_>| SignedKernel::from_plan(plan, entry, &mut meter());
    assert!(emits(&lowered.plan).is_ok());
    let function = &mut lowered.plan.functions[entry.0];
    let parameter = function.params[0].unwrap();
    let Terminator::Branch { on, .. } = &mut function.blocks[0].end else {
        panic!("the checked conditional lowers into a branch")
    };
    let original = *on;
    *on = parameter;
    assert!(
        matches!(emits(&lowered.plan), Err(GpuPlanError::Refused(PlanRefusal::BooleanRepresentation(slot))) if slot == parameter.0)
    );
    let function = &mut lowered.plan.functions[entry.0];
    let Terminator::Branch { on, .. } = &mut function.blocks[0].end else {
        unreachable!()
    };
    *on = original;
    let exit = function
        .blocks
        .iter()
        .position(|block| matches!(block.end, Terminator::Return(_)))
        .expect("the checked Plan has a return");
    let returning = std::mem::replace(
        &mut function.blocks[exit].end,
        Terminator::Return(parameter),
    );
    assert!(
        matches!(emits(&lowered.plan), Err(GpuPlanError::Refused(PlanRefusal::BooleanRepresentation(slot))) if slot == parameter.0)
    );

    let function = &mut lowered.plan.functions[entry.0];
    function.blocks[exit].end = returning;
    let edge = function
        .blocks
        .iter()
        .find_map(|block| match &block.end {
            Terminator::Jump(edge) if !edge.args.is_empty() => Some(edge),
            _ => None,
        })
        .expect("the checked integer conditional passes an edge argument");
    let target = edge.to.0;
    let target_slot = function.blocks[target].params[0];
    function.slots[target_slot.0] = Rep::Boolean;
    assert!(
        matches!(emits(&lowered.plan), Err(GpuPlanError::Refused(PlanRefusal::Transfer(block))) if target == block)
    );
    lowered.plan.functions[entry.0].slots[target_slot.0] = Rep::Int {
        low: 0,
        high: i64::from(i32::MAX),
    };
    assert!(
        matches!(emits(&lowered.plan), Err(GpuPlanError::Refused(PlanRefusal::Transfer(block))) if target == block)
    );

    let function = &mut lowered.plan.functions[entry.0];
    function.slots[target_slot.0] = Rep::Int {
        low: 0,
        high: 2_147_483_648,
    };
    let wide_constant = function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .find_map(|instr| match *instr {
            Instr::Const {
                dst,
                word: 2_147_483_648,
            } => Some(dst),
            _ => None,
        })
        .expect("the checked conditional keeps the whole signed constant");
    function.slots[wide_constant.0] = Rep::Int {
        low: 0,
        high: i64::from(i32::MAX),
    };
    assert!(matches!(
        emits(&lowered.plan),
        Err(GpuPlanError::Refused(PlanRefusal::Literal(2_147_483_648)))
    ));
}
