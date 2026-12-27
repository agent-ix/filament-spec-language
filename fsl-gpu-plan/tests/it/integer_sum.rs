// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked scalar sum coverage and independent native/device parity.

use std::time::Instant;

use filament_eval::FamilyOutcome;
use filament_exact::{
    form, Bounds, Cancel, CancelCause, CollectionType, Integer, Outcome, Value, ValueType,
};
use fsl_bench::mc::ring;
use fsl_bench::route;
use fsl_bench::world::{World, AMPLE};
use fsl_eval::execution::{PrepareLimits, PrepareSteps};
use fsl_eval::value::{CheckedPackageEvaluation, IntegerColumn};
use fsl_foundation::QualifiedName;
use fsl_gpu::{GpuDevice, GpuError};
use fsl_gpu_plan::{IntegerSumError, IntegerSumKernel};
use fsl_plan::{Instr, Root, SlotId};
use ix_trace_rs::trace;

use super::lowering::{function_index, pure_objects};

fn world() -> World {
    let mut model = ring(1, 2, false, "");
    model
        .profiles
        .push_str("profile val = \"filament.value.complete/v1\";\n");
    model.body = r#"
        type SumValue = Integer;
        function Total using val(xs: Sequence<SumValue>[0, 65536]): SumValue pure {
            sum<SumValue>(x in xs: x)
        }
        function Other using val(xs: Sequence<SumValue>[0, 65536]): SumValue pure {
            sum<SumValue>(x in xs: x)
        }
        function Twice using val(xs: Sequence<SumValue>[0, 65536]): SumValue pure {
            sum<SumValue>(x in xs: x + x)
        }
    "#
    .to_owned();
    World::build_with_context(&model, &fsl_cst::ParserContext::new())
        .expect("the sum functions check")
}

fn argument(world: &World) -> &CollectionType {
    let graph = world.package.checker_record();
    let callable = graph.checked().functions().callable("Total").unwrap();
    let [(_, ValueType::Collection(argument))] = callable.parameters() else {
        panic!("Total accepts one collection");
    };
    argument
}

#[trace("FR-1077-AC-2")]
#[test]
fn checked_sum_binds_the_actual_plan_operand_and_result() {
    let world = world();
    let cancel = Cancel::new();
    let limits = PrepareLimits::default();
    let graph = world.package.checker_record();
    let total = function_index(&world, "Total");
    let other = function_index(&world, "Other");
    let twice = function_index(&world, "Twice");
    let meter = || PrepareSteps::new(&limits, &cancel);
    assert!(IntegerSumKernel::lower_function(graph, total, &mut meter()).is_ok());
    assert!(matches!(
        IntegerSumKernel::lower_function(graph, twice, &mut meter()),
        Err(IntegerSumError::Plan)
    ));

    let mut lowered = fsl_plan::lower(
        graph,
        &[Root::Function(total), Root::Function(other)],
        fsl_plan::coverage(),
        &mut meter(),
    )
    .unwrap();
    let start = |id: usize| {
        let function = *lowered.roots[id].as_ref().unwrap();
        let Instr::Kernel { op, .. } = lowered.plan.functions[function.0].blocks[0].instrs[0]
        else {
            panic!("the checked input feeds IterationStart");
        };
        (function, op)
    };
    let (entry, op) = start(0);
    let (_, decoy) = start(1);
    assert_eq!(
        lowered
            .plan
            .direct_integer_sum(entry, op, &mut meter())
            .unwrap(),
        Some(&ValueType::Integer)
    );
    assert_eq!(
        lowered
            .plan
            .direct_integer_sum(entry, decoy, &mut meter())
            .unwrap(),
        None
    );
    let Instr::Kernel { args, .. } = &mut lowered.plan.functions[entry.0].blocks[2].instrs[0]
    else {
        panic!("the direct sum visit absorbs one row");
    };
    args[1] = Some(SlotId(0));
    assert_eq!(
        lowered
            .plan
            .direct_integer_sum(entry, op, &mut meter())
            .unwrap(),
        None
    );
}

#[trace("FR-1077-AC-2")]
#[test]
#[ignore = "requires a qualified CUDA device"]
fn checked_scalar_sum_matches_native_on_cuda() {
    let world = world();
    let native_bounds = route::bounds(AMPLE);
    let probe_bounds = route::bounds(AMPLE);
    let cancel = probe_bounds.cancel();
    let mut ctx = route::root(&native_bounds);
    let objects = pure_objects(&world, &ctx);
    let name = QualifiedName::unqualified("Total", ctx.bounds(), ctx.builder()).unwrap();
    let cold = Instant::now();
    let lowered = IntegerSumKernel::lower_function(
        world.package.checker_record(),
        function_index(&world, "Total"),
        &mut PrepareSteps::new(&PrepareLimits::default(), cancel),
    )
    .unwrap();
    let device = GpuDevice::probe().expect("the qualification host exposes CUDA");
    let mut kernel = lowered
        .prepare(&device, cancel)
        .expect("sum PTX loads successfully");
    eprintln!(
        "checked sum lowering, device probe and preparation {:?}",
        cold.elapsed()
    );

    let ceiling = 1 << 24;
    let host_ceiling = 1 << 24;
    for rows in [1, 2, 127, 128, 129, 257, 4096, 65_536] {
        let values = (0..rows)
            .map(|index| {
                let word = if rows == 2 {
                    [i64::MIN, i64::MAX][index]
                } else if index < 128 {
                    [-3_i64, -1, 2][index % 3]
                } else {
                    [5, 1, -2][index % 3]
                };
                Value::Integer(Integer::from(word))
            })
            .collect();
        let Outcome::Completed(input @ Value::Collection(_)) =
            form(argument(&world), values, ctx.bounds(), ctx.builder())
        else {
            panic!("the checked argument admits");
        };
        let native_input = input.checked_copy(ctx.bounds(), ctx.builder()).unwrap();
        let evaluation = world
            .package
            .call(&name, vec![native_input], &objects, &mut ctx)
            .unwrap();
        let FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(native))) =
            evaluation.outcome
        else {
            panic!("the native sum completes: {:?}", evaluation.outcome);
        };
        let Value::Collection(input) = input else {
            unreachable!()
        };
        let actual = kernel
            .dispatch(&input, &probe_bounds, host_ceiling, ceiling)
            .unwrap();
        assert_eq!(Integer::from(actual), native, "{rows} rows");
        if rows == 1 {
            assert!(matches!(
                kernel.dispatch(&input, &probe_bounds, 16, 16),
                Err(IntegerSumError::HostMemoryLimit { needed, limit: 16 }) if needed > 16
            ));
            assert_eq!(
                kernel
                    .dispatch(&input, &probe_bounds, host_ceiling, 16)
                    .unwrap(),
                actual
            );
            assert!(matches!(
                kernel.dispatch(&input, &probe_bounds, host_ceiling, 15),
                Err(IntegerSumError::Device(GpuError::DeviceMemoryLimit {
                    needed: 16,
                    limit: 15
                }))
            ));
        }

        let column = IntegerColumn::scalars(input.elements());
        let cpu = || {
            column
                .exact_total(
                    column.subtotal(0..rows).unwrap(),
                    &ValueType::Integer,
                    &probe_bounds,
                )
                .unwrap()
        };
        let mut cpu_times = Vec::new();
        let mut gpu_times = Vec::new();
        for pair in 0..11 {
            for gpu in [pair % 2 == 1, pair % 2 == 0] {
                let start = Instant::now();
                let value = if gpu {
                    kernel
                        .dispatch(&input, &probe_bounds, host_ceiling, ceiling)
                        .unwrap()
                } else {
                    cpu()
                };
                let elapsed = start.elapsed();
                assert_eq!(Integer::from(value), native);
                if gpu {
                    gpu_times.push(elapsed);
                } else {
                    cpu_times.push(elapsed);
                }
            }
        }
        cpu_times.sort_unstable();
        gpu_times.sort_unstable();
        eprintln!(
            "{rows} admitted rows, 11 pairs: serial host proof {:?}, GPU verified probe {:?}",
            cpu_times[5], gpu_times[5]
        );
    }

    let Outcome::Completed(Value::Collection(input)) = form(
        argument(&world),
        [7_i64, 1, -1]
            .into_iter()
            .map(|word| Value::Integer(Integer::from(word)))
            .collect(),
        ctx.bounds(),
        ctx.builder(),
    ) else {
        panic!("the signed argument admits");
    };
    let mut narrow = AMPLE;
    narrow.integer_bits = 3;
    assert!(matches!(
        kernel.dispatch(&input, &route::bounds(narrow), host_ceiling, ceiling),
        Err(IntegerSumError::Exactness)
    ));
    let cancelled = Cancel::new();
    cancelled.cancel(CancelCause::Requested);
    assert!(matches!(
        kernel.dispatch(
            &input,
            &Bounds::new(AMPLE, cancelled),
            host_ceiling,
            ceiling
        ),
        Err(IntegerSumError::Device(GpuError::Cancelled(
            CancelCause::Requested
        )))
    ));
    assert!(native_bounds.cancel().cause().is_none());
    assert_eq!(
        kernel
            .dispatch(&input, &probe_bounds, host_ceiling, ceiling)
            .unwrap(),
        7
    );
}
