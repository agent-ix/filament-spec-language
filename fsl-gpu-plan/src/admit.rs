// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission of acyclic Boolean and bounded signed predicates.

use std::collections::{BTreeSet, VecDeque};

use filament_checked::node::OrderedKind;
use filament_exact::OrderingOperator;
use fsl_eval::execution::PrepareSteps;
use fsl_plan::{
    Block, Edge, Function, Instr, KernelOp, OpId, Operation, Plan, Rep, Repr, SlotId, Terminator,
};

use crate::{GpuPlanError, InputMode, PlanRefusal, WordInput};

pub(super) fn function(
    plan: &Plan<'_>,
    function: &Function,
    mode: InputMode,
    meter: &mut PrepareSteps<'_>,
) -> Result<(SlotId, WordInput), GpuPlanError> {
    meter.visit_node()?;
    let [Some(parameter)] = function.params.as_slice() else {
        return Err(PlanRefusal::Signature.into());
    };
    if function.result != Rep::Boolean {
        return Err(PlanRefusal::Signature.into());
    }
    let parameter_rep = slot(function, *parameter)?;
    for (slot, &representation) in function.slots.iter().enumerate() {
        meter.visit_node()?;
        let supported = match representation {
            Rep::Boolean => true,
            Rep::Int { low, high } => mode == InputMode::Signed && low <= high,
            Rep::Handle => false,
        };
        if !supported {
            return Err(PlanRefusal::SlotRepresentation {
                slot,
                representation,
            }
            .into());
        }
    }
    let input = match (mode, parameter_rep) {
        (InputMode::Boolean, Rep::Boolean) => WordInput::Boolean,
        (InputMode::Signed, Rep::Int { low, high }) => WordInput::Signed {
            low: i32::try_from(low).map_err(|_| PlanRefusal::Signature)?,
            high: i32::try_from(high).map_err(|_| PlanRefusal::Signature)?,
        },
        _ => return Err(PlanRefusal::Signature.into()),
    };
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

    admit_flow(plan, function, *parameter, &mut incoming, meter)?;
    Ok((*parameter, input))
}

/// Visit all predecessors before admitting a block. At a reachable join, keep
/// only the slots supplied by every reachable predecessor. Block parameters
/// are then available because each incoming edge is checked for arity.
fn admit_flow(
    plan: &Plan<'_>,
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
        admit_block(plan, function, index, block, assigned.as_mut(), meter)?;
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
    plan: &Plan<'_>,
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
        let dst = match *instruction {
            Instr::Const { dst, word } => {
                let rep = slot(function, dst)?;
                if !contains_word(rep, word) {
                    return Err(PlanRefusal::Literal(word).into());
                }
                dst
            }
            Instr::Kernel { dst, op, args } => {
                let [Some(left), Some(right)] = args else {
                    return Err(unsupported(index, "Kernel"));
                };
                order(plan, op, index)?;
                for operand in [left, right] {
                    if !matches!(
                        read(function, operand, assigned.as_deref())?,
                        Rep::Int { .. }
                    ) {
                        return Err(PlanRefusal::OperandRepresentation(operand.0).into());
                    }
                }
                require_boolean(dst, slot(function, dst)?)?;
                dst
            }
            Instr::Native { .. } => return Err(unsupported(index, "Native")),
            Instr::HasItem { .. } => return Err(unsupported(index, "HasItem")),
        };
        if let Some(assigned) = &mut assigned {
            assigned.insert(dst);
        }
    }
    match &block.end {
        Terminator::Return(result) | Terminator::Branch { on: result, .. } => {
            require_boolean(*result, read(function, *result, assigned.as_deref())?)?;
        }
        Terminator::Jump(_) => {}
        Terminator::Call { .. } => return Err(unsupported(index, "Call")),
        Terminator::TailCall { .. } => return Err(unsupported(index, "TailCall")),
    }
    Ok(())
}

fn contains_word(rep: Rep, word: i64) -> bool {
    match rep {
        Rep::Boolean => matches!(word, 0 | 1),
        Rep::Int { low, high } => (low..=high).contains(&word),
        Rep::Handle => false,
    }
}

fn require_boolean(slot: SlotId, rep: Rep) -> Result<(), PlanRefusal> {
    if rep == Rep::Boolean {
        Ok(())
    } else {
        Err(PlanRefusal::BooleanRepresentation(slot.0))
    }
}

fn slot(function: &Function, slot: SlotId) -> Result<Rep, PlanRefusal> {
    function
        .slots
        .get(slot.0)
        .copied()
        .ok_or(PlanRefusal::SlotIndex(slot.0))
}

fn read(
    function: &Function,
    source: SlotId,
    assigned: Option<&BTreeSet<SlotId>>,
) -> Result<Rep, PlanRefusal> {
    let rep = slot(function, source)?;
    if assigned.is_some_and(|assigned| !assigned.contains(&source)) {
        return Err(PlanRefusal::UndefinedSlot(source.0));
    }
    Ok(rep)
}

pub(super) fn order(
    plan: &Plan<'_>,
    op: OpId,
    block: usize,
) -> Result<OrderingOperator, GpuPlanError> {
    let operation = plan
        .ops
        .get(op.0)
        .ok_or(PlanRefusal::OperationIndex(op.0))?;
    match operation {
        Operation {
            kind:
                KernelOp::Order {
                    operator,
                    kind: OrderedKind::Integers,
                },
            operands: [Repr::Register, Repr::Register],
            ..
        } => Ok(*operator),
        _ => Err(unsupported(block, "Kernel")),
    }
}

fn admit_edge(
    function: &Function,
    edge: &Edge,
    assigned: Option<&BTreeSet<SlotId>>,
    meter: &mut PrepareSteps<'_>,
) -> Result<(), GpuPlanError> {
    let params = &function.blocks[edge.to.0].params;
    if params.len() != edge.args.len() {
        return Err(PlanRefusal::Transfer(edge.to.0).into());
    }
    for (&argument, &parameter) in edge.args.iter().zip(params) {
        meter.visit_node()?;
        let source = read(function, argument, assigned)?;
        let target = slot(function, parameter)?;
        let compatible = match (source, target) {
            (Rep::Boolean, Rep::Boolean) => true,
            (
                Rep::Int { low, high },
                Rep::Int {
                    low: min,
                    high: max,
                },
            ) => min <= low && high <= max,
            _ => false,
        };
        if !compatible {
            return Err(PlanRefusal::Transfer(edge.to.0).into());
        }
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
