// SPDX-License-Identifier: AGPL-3.0-or-later
//! PTX emission of a validated shared Boolean plan.

use std::ffi::CString;
use std::fmt::Write as _;

use filament_exact::OrderingOperator;
use fsl_eval::execution::PrepareSteps;
use fsl_gpu::U32_BLOCK_THREADS;
use fsl_plan::{Block, Edge, Function, Instr, Plan, Rep, SlotId, Terminator};

use crate::{GpuPlanError, PlanRefusal, WordInput};

pub(super) fn function(
    plan: &Plan<'_>,
    function: &Function,
    parameter: SlotId,
    input: WordInput,
    meter: &mut PrepareSteps<'_>,
) -> Result<CString, GpuPlanError> {
    let slots = function.slots.len();
    let temporaries = function
        .blocks
        .iter()
        .map(|block| block.params.len())
        .max()
        .unwrap_or(0);
    let entry = crate::ENTRY.to_str().map_err(|_| PlanRefusal::Module)?;
    let mut module = String::new();
    let header = format!(
        ".version 7.1\n\
         .target sm_86\n\
         .address_size 64\n\
         .visible .entry {entry}(\n\
         .param .u64 input, .param .u64 output, .param .u32 items, .param .u32 parameter) {{\n\
         .reg .b32 %count, %block, %lane, %index, %v<{slots}>;\n\
         .reg .b64 %offset, %input, %output;\n\
         .reg .pred %take;\n"
    );
    append(&mut module, &header, meter)?;
    if temporaries > 0 {
        append(
            &mut module,
            &format!(".reg .b32 %temp<{temporaries}>;\n"),
            meter,
        )?;
    }
    if matches!(input, WordInput::Signed { .. }) {
        append(
            &mut module,
            &format!(".reg .b32 %word;\n.reg .b64 %s<{slots}>;\n"),
            meter,
        )?;
        if temporaries > 0 {
            append(
                &mut module,
                &format!(".reg .b64 %stemp<{temporaries}>;\n"),
                meter,
            )?;
        }
    }
    let parameter = parameter.0;
    let prologue = format!(
        "ld.param.u32 %count, [items];\n\
         mov.u32 %block, %ctaid.x;\n\
         mov.u32 %lane, %tid.x;\n\
         mad.lo.u32 %index, %block, {U32_BLOCK_THREADS}, %lane;\n\
         setp.ge.u32 %take, %index, %count;\n\
         @%take bra INACTIVE;\n\
         mul.wide.u32 %offset, %index, 4;\n\
         ld.param.u64 %input, [input];\n\
         ld.param.u64 %output, [output];\n\
         add.u64 %input, %input, %offset;\n\
         add.u64 %output, %output, %offset;\n"
    );
    append(&mut module, &prologue, meter)?;
    let load = match input {
        WordInput::Boolean => format!("ld.global.u32 %v{parameter}, [%input];\n"),
        WordInput::Signed { .. } => {
            format!("ld.global.u32 %word, [%input];\ncvt.s64.s32 %s{parameter}, %word;\n")
        }
    };
    append(&mut module, &load, meter)?;
    for (index, block) in function.blocks.iter().enumerate() {
        let mut body = format!("BLOCK_{index}:\n");
        emit_block(&mut body, plan, function, block, index)?;
        append(&mut module, &body, meter)?;
    }
    // The dynamic loader retains a terminated string, not just PTX bytes.
    append(&mut module, "INACTIVE:\nret;\n}\n", meter)?;
    meter.visit_block(1)?;
    CString::new(module).map_err(|_| PlanRefusal::Module.into())
}

fn emit_block(
    body: &mut String,
    plan: &Plan<'_>,
    function: &Function,
    block: &Block,
    index: usize,
) -> Result<(), GpuPlanError> {
    for instruction in &block.instrs {
        match instruction {
            Instr::Const { dst, word } => {
                let (width, register, _) = registers(function.slots[dst.0])?;
                writeln!(body, "mov.{width} %{register}{}, {word};", dst.0)
                    .map_err(|_| PlanRefusal::Module)?;
            }
            Instr::Kernel {
                dst,
                op,
                args: [Some(left), Some(right)],
            } => {
                let operator = match crate::admit::order(plan, *op, index)? {
                    OrderingOperator::Less => "lt",
                    OrderingOperator::LessOrEqual => "le",
                    OrderingOperator::Greater => "gt",
                    OrderingOperator::GreaterOrEqual => "ge",
                };
                writeln!(
                    body,
                    "setp.{operator}.s64 %take, %s{}, %s{};\nselp.u32 %v{}, 1, 0, %take;",
                    left.0, right.0, dst.0
                )
                .map_err(|_| PlanRefusal::Module)?;
            }
            Instr::Kernel { .. } | Instr::Native { .. } | Instr::HasItem { .. } => {
                return Err(PlanRefusal::Module.into());
            }
        }
    }
    match &block.end {
        Terminator::Return(result) => {
            writeln!(body, "st.global.u32 [%output], %v{};\nret;", result.0)
                .map_err(|_| PlanRefusal::Module)
        }
        Terminator::Jump(edge) => emit_edge(body, function, edge),
        Terminator::Branch {
            on,
            then,
            otherwise,
            ..
        } => {
            writeln!(
                body,
                "setp.ne.u32 %take, %v{}, 0;\n@%take bra TAKEN_{index};",
                on.0
            )
            .map_err(|_| PlanRefusal::Module)?;
            emit_edge(body, function, otherwise)?;
            writeln!(body, "TAKEN_{index}:").map_err(|_| PlanRefusal::Module)?;
            emit_edge(body, function, then)
        }
        Terminator::Call { .. } | Terminator::TailCall { .. } => Err(PlanRefusal::Module),
    }?;
    Ok(())
}

fn emit_edge(body: &mut String, function: &Function, edge: &Edge) -> Result<(), PlanRefusal> {
    let target = &function.blocks[edge.to.0];
    // Save all arguments before changing any destination slot. Slot
    // assignment on a plan edge is parallel even when the slots overlap.
    for (index, argument) in edge.args.iter().enumerate() {
        let (width, register, temporary) = registers(function.slots[argument.0])?;
        writeln!(
            body,
            "mov.{width} %{temporary}{index}, %{register}{};",
            argument.0
        )
        .map_err(|_| PlanRefusal::Module)?;
    }
    for (index, parameter) in target.params.iter().enumerate() {
        let (width, register, temporary) = registers(function.slots[parameter.0])?;
        writeln!(
            body,
            "mov.{width} %{register}{}, %{temporary}{index};",
            parameter.0
        )
        .map_err(|_| PlanRefusal::Module)?;
    }
    writeln!(body, "bra BLOCK_{};", edge.to.0).map_err(|_| PlanRefusal::Module)
}

fn registers(rep: Rep) -> Result<(&'static str, &'static str, &'static str), PlanRefusal> {
    match rep {
        Rep::Boolean => Ok(("b32", "v", "temp")),
        Rep::Int { .. } => Ok(("b64", "s", "stemp")),
        Rep::Handle => Err(PlanRefusal::Module),
    }
}

fn append(
    module: &mut String,
    chunk: &str,
    meter: &mut PrepareSteps<'_>,
) -> Result<(), GpuPlanError> {
    let bytes = u64::try_from(chunk.len()).map_err(|_| PlanRefusal::Module)?;
    meter.visit_block(bytes)?;
    module.push_str(chunk);
    Ok(())
}
