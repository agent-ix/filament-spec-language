// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission of the acyclic Boolean plan subset.

use std::collections::{BTreeSet, VecDeque};

use fsl_eval::execution::PrepareSteps;
use fsl_plan::{Edge, Function, Instr, Rep, SlotId, Terminator};

use crate::{GpuPlanError, PlanRefusal};

pub(super) fn function(
    function: &Function,
    meter: &mut PrepareSteps<'_>,
) -> Result<SlotId, GpuPlanError> {
    meter.visit_node()?;
    let [Some(parameter)] = function.params.as_slice() else {
        return Err(PlanRefusal::Signature.into());
    };
    if function.result != Rep::Boolean {
        return Err(PlanRefusal::Signature.into());
    }
    slot(function, *parameter)?;
    for (slot, &representation) in function.slots.iter().enumerate() {
        meter.visit_node()?;
        if representation != Rep::Boolean {
            return Err(PlanRefusal::SlotRepresentation {
                slot,
                representation,
            }
            .into());
        }
    }
    if function
        .blocks
        .first()
        .is_none_or(|entry| !entry.params.is_empty())
    {
        return Err(PlanRefusal::Entry.into());
    }

    let mut incoming = vec![0; function.blocks.len()];
    for (index, block) in function.blocks.iter().enumerate() {
        meter.visit_node()?;
        let mut targets = BTreeSet::new();
        for &parameter in &block.params {
            meter.visit_node()?;
            slot(function, parameter)?;
            if !targets.insert(parameter) {
                return Err(PlanRefusal::Transfer(index).into());
            }
        }
        for instruction in &block.instrs {
            meter.visit_node()?;
            match instruction {
                Instr::Const { dst, word } => {
                    slot(function, *dst)?;
                    if !matches!(word, 0 | 1) {
                        return Err(PlanRefusal::Literal(*word).into());
                    }
                }
                Instr::Kernel { .. } => return Err(unsupported(index, "Kernel")),
                Instr::Native { .. } => return Err(unsupported(index, "Native")),
                Instr::HasItem { .. } => return Err(unsupported(index, "HasItem")),
            }
        }
        match &block.end {
            Terminator::Return(result) | Terminator::Branch { on: result, .. } => {
                slot(function, *result)?;
            }
            Terminator::Jump(_) => {}
            Terminator::Call { .. } => return Err(unsupported(index, "Call")),
            Terminator::TailCall { .. } => return Err(unsupported(index, "TailCall")),
        }
        for edge in edges(&block.end).into_iter().flatten() {
            meter.visit_node()?;
            admit_edge(function, edge, meter)?;
            incoming[edge.to.0] += 1;
        }
    }

    check_acyclic(function, &mut incoming, meter)?;
    if let Some(unbound) = function
        .live_in()
        .first()
        .and_then(|slots| slots.iter().find(|slot| *slot != parameter))
    {
        return Err(PlanRefusal::UndefinedSlot(unbound.0).into());
    }
    Ok(*parameter)
}

fn slot(function: &Function, slot: SlotId) -> Result<(), PlanRefusal> {
    match function.slots.get(slot.0) {
        Some(_) => Ok(()),
        None => Err(PlanRefusal::SlotIndex(slot.0)),
    }
}

fn admit_edge(
    function: &Function,
    edge: &Edge,
    meter: &mut PrepareSteps<'_>,
) -> Result<(), GpuPlanError> {
    let target = function
        .blocks
        .get(edge.to.0)
        .ok_or(PlanRefusal::Transfer(edge.to.0))?;
    if target.params.len() != edge.args.len() {
        return Err(PlanRefusal::Transfer(edge.to.0).into());
    }
    for &argument in &edge.args {
        meter.visit_node()?;
        slot(function, argument)?;
    }
    Ok(())
}

fn edges(terminator: &Terminator) -> [Option<&Edge>; 2] {
    match terminator {
        Terminator::Jump(edge) => [Some(edge), None],
        Terminator::Branch {
            then, otherwise, ..
        } => [Some(then), Some(otherwise)],
        Terminator::Return(_) | Terminator::Call { .. } | Terminator::TailCall { .. } => {
            [None, None]
        }
    }
}

fn unsupported(block: usize, instruction: &'static str) -> GpuPlanError {
    PlanRefusal::Instruction { block, instruction }.into()
}

fn check_acyclic(
    function: &Function,
    incoming: &mut [usize],
    meter: &mut PrepareSteps<'_>,
) -> Result<(), GpuPlanError> {
    let mut ready: VecDeque<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(block, &degree)| (degree == 0).then_some(block))
        .collect();
    let mut visited = 0;
    // All block and edge indices have been validated. Each edge decrements
    // the same incoming count it incremented during admission.
    while let Some(block) = ready.pop_front() {
        meter.visit_node()?;
        visited += 1;
        for edge in edges(&function.blocks[block].end).into_iter().flatten() {
            let degree = &mut incoming[edge.to.0];
            *degree -= 1;
            if *degree == 0 {
                ready.push_back(edge.to.0);
            }
        }
    }
    if visited != function.blocks.len() {
        return Err(PlanRefusal::Cycle.into());
    }
    Ok(())
}
