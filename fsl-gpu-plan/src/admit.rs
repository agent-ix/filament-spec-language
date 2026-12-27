// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission of the acyclic Boolean plan subset.

use std::collections::{BTreeSet, VecDeque};

use fsl_eval::execution::PrepareSteps;
use fsl_plan::{Block, Edge, Function, Instr, Rep, SlotId, Terminator};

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

    let mut incoming = Vec::new();
    for _ in &function.blocks {
        meter.visit_node()?;
        incoming.push(0);
    }
    for block in &function.blocks {
        for edge in edges(&block.end).into_iter().flatten() {
            meter.visit_node()?;
            let count = incoming
                .get_mut(edge.to.0)
                .ok_or(PlanRefusal::Transfer(edge.to.0))?;
            *count += 1;
        }
    }

    admit_flow(function, *parameter, &mut incoming, meter)?;
    Ok(*parameter)
}

/// Visit all predecessors before admitting a block. At a reachable join, keep
/// only the slots supplied by every reachable predecessor. Block parameters
/// are then available because each incoming edge is checked for arity.
fn admit_flow(
    function: &Function,
    parameter: SlotId,
    incoming: &mut [usize],
    meter: &mut PrepareSteps<'_>,
) -> Result<(), GpuPlanError> {
    let mut ready: VecDeque<_> = incoming
        .iter()
        .enumerate()
        .filter_map(|(block, &degree)| (degree == 0).then_some(block))
        .collect();
    let mut definitions = vec![None; function.blocks.len()];
    definitions[0] = Some(BTreeSet::from([parameter]));
    let mut visited = 0;
    while let Some(index) = ready.pop_front() {
        meter.visit_node()?;
        visited += 1;
        let block = &function.blocks[index];
        let mut assigned = definitions[index].take();
        admit_block(function, index, block, assigned.as_mut(), meter)?;
        for edge in edges(&block.end).into_iter().flatten() {
            let destination = edge.to.0;
            admit_edge(function, edge, assigned.as_ref(), meter)?;
            if let Some(assigned) = &assigned {
                merge_definitions(&mut definitions[destination], assigned, meter)?;
            }
            let degree = &mut incoming[destination];
            *degree -= 1;
            if *degree == 0 {
                ready.push_back(destination);
            }
        }
    }
    if visited != function.blocks.len() {
        return Err(PlanRefusal::Cycle.into());
    }
    Ok(())
}

fn admit_block(
    function: &Function,
    index: usize,
    block: &Block,
    mut assigned: Option<&mut BTreeSet<SlotId>>,
    meter: &mut PrepareSteps<'_>,
) -> Result<(), GpuPlanError> {
    let mut parameters = BTreeSet::new();
    for &parameter in &block.params {
        meter.visit_node()?;
        slot(function, parameter)?;
        if !parameters.insert(parameter) {
            return Err(PlanRefusal::Transfer(index).into());
        }
    }
    if let Some(assigned) = &mut assigned {
        assigned.extend(parameters);
    }
    for instruction in &block.instrs {
        meter.visit_node()?;
        match instruction {
            Instr::Const { dst, word } => {
                slot(function, *dst)?;
                if !matches!(word, 0 | 1) {
                    return Err(PlanRefusal::Literal(*word).into());
                }
                if let Some(assigned) = &mut assigned {
                    assigned.insert(*dst);
                }
            }
            Instr::Kernel { .. } => return Err(unsupported(index, "Kernel")),
            Instr::Native { .. } => return Err(unsupported(index, "Native")),
            Instr::HasItem { .. } => return Err(unsupported(index, "HasItem")),
        }
    }
    match &block.end {
        Terminator::Return(result) | Terminator::Branch { on: result, .. } => {
            read(function, *result, assigned.as_deref())?;
        }
        Terminator::Jump(_) => {}
        Terminator::Call { .. } => return Err(unsupported(index, "Call")),
        Terminator::TailCall { .. } => return Err(unsupported(index, "TailCall")),
    }
    Ok(())
}

fn slot(function: &Function, slot: SlotId) -> Result<(), PlanRefusal> {
    match function.slots.get(slot.0) {
        Some(_) => Ok(()),
        None => Err(PlanRefusal::SlotIndex(slot.0)),
    }
}

fn read(
    function: &Function,
    source: SlotId,
    assigned: Option<&BTreeSet<SlotId>>,
) -> Result<(), PlanRefusal> {
    slot(function, source)?;
    if assigned.is_some_and(|assigned| !assigned.contains(&source)) {
        return Err(PlanRefusal::UndefinedSlot(source.0));
    }
    Ok(())
}

fn admit_edge(
    function: &Function,
    edge: &Edge,
    assigned: Option<&BTreeSet<SlotId>>,
    meter: &mut PrepareSteps<'_>,
) -> Result<(), GpuPlanError> {
    if function.blocks[edge.to.0].params.len() != edge.args.len() {
        return Err(PlanRefusal::Transfer(edge.to.0).into());
    }
    for &argument in &edge.args {
        meter.visit_node()?;
        read(function, argument, assigned)?;
    }
    Ok(())
}

fn merge_definitions(
    target: &mut Option<BTreeSet<SlotId>>,
    source: &BTreeSet<SlotId>,
    meter: &mut PrepareSteps<'_>,
) -> Result<(), GpuPlanError> {
    let mut merged = BTreeSet::new();
    for &slot in target.as_ref().unwrap_or(source) {
        meter.visit_node()?;
        if source.contains(&slot) {
            merged.insert(slot);
        }
    }
    *target = Some(merged);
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
