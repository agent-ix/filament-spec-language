// SPDX-License-Identifier: AGPL-3.0-or-later
//! Recognize the shared plan for a call that returns its scalar sum directly.

use filament_checked::node::Visit;
use filament_exact::ValueType;
use fsl_eval::execution::{PrepareFailure, PrepareSteps};
use fsl_eval::value::collections::Shape;

use crate::{Block, BlockId, Edge, FunctionId, Instr, KernelOp, OpId, Plan, Rep, Repr, Terminator};

impl<'g> Plan<'g> {
    /// Return the checked result domain for the selected direct scalar sum.
    /// Its only argument supplies the collection and its iterator alone
    /// supplies the summands. The matched function returns that sum unchanged.
    ///
    /// # Errors
    /// Returns a preparation stop while examining the fixed-size plan shape.
    pub fn direct_integer_sum(
        &self,
        entry: FunctionId,
        operation: OpId,
        meter: &mut PrepareSteps<'_>,
    ) -> Result<Option<&'g ValueType>, PrepareFailure> {
        meter.visit_node()?;
        let Some(function) = self.functions.get(entry.0) else {
            return Ok(None);
        };
        let [start, head, visit, finish] = function.blocks.as_slice() else {
            return Ok(None);
        };
        for _ in &function.blocks {
            meter.visit_node()?;
        }
        Ok(self.sum_domain(function, operation, start, head, visit, finish))
    }

    fn sum_domain(
        &self,
        function: &crate::Function,
        operation: OpId,
        start: &Block,
        head: &Block,
        visit: &Block,
        finish: &Block,
    ) -> Option<&'g ValueType> {
        let [Some(source)] = function.params.as_slice() else {
            return None;
        };
        if [start, head, visit, finish]
            .iter()
            .any(|block| !block.params.is_empty())
        {
            return None;
        }
        let [Instr::Kernel {
            dst: state,
            op: start_op,
            args: [Some(input), None],
        }] = start.instrs.as_slice()
        else {
            return None;
        };
        let started = self.ops.get(start_op.0)?;
        let sum = Shape::Query(Visit::Sum);
        let KernelOp::IterationStart {
            shape,
            value_type,
            direct_integer_sum: true,
            reduce: false,
            has_identity: false,
            identity_boolean: false,
            identity_integer: false,
            ..
        } = started.kind
        else {
            return None;
        };
        if *start_op != operation
            || source != input
            || shape != sum
            || !matches!(value_type, ValueType::Int(_) | ValueType::Integer)
            || started.location != function.location
            || !jump_to(&start.end, 1)
        {
            return None;
        }

        let [Instr::Kernel {
            dst: item,
            op: next_op,
            args: [Some(next_state), None],
        }, Instr::HasItem {
            dst: available,
            item: tested,
        }] = head.instrs.as_slice()
        else {
            return None;
        };
        let next = self.ops.get(next_op.0)?;
        let Terminator::Branch {
            on,
            then,
            otherwise,
            ..
        } = &head.end
        else {
            return None;
        };
        if next_state != state
            || item != tested
            || on != available
            || !edge_to(then, 2)
            || !edge_to(otherwise, 3)
            || !matches!(
                next.kind,
                KernelOp::IterationNext {
                    element_boolean: false,
                    element_integer: false,
                    ..
                }
            )
        {
            return None;
        }

        let [Instr::Kernel {
            dst: absorbed,
            op: absorb_op,
            args: [Some(absorb_state), Some(summand)],
        }] = visit.instrs.as_slice()
        else {
            return None;
        };
        let absorb = self.ops.get(absorb_op.0)?;
        if absorb_state != state
            || summand != item
            || !jump_to(&visit.end, 1)
            || !matches!(absorb.kind, KernelOp::IterationAbsorb {
                shape, value_type: domain, summand: Some(_), result_boolean: false, result_integer: false,
            } if shape == sum && domain == value_type)
        {
            return None;
        }

        let [Instr::Kernel {
            dst: result,
            op: finish_op,
            args: [Some(finish_state), None],
        }, rest @ ..] = finish.instrs.as_slice()
        else {
            return None;
        };
        let finished = self.ops.get(finish_op.0)?;
        if finish_state != state
            || !matches!(finished.kind, KernelOp::IterationFinish {
            shape, value_type: domain, result_boolean: false, result_integer: false,
        } if shape == sum && domain == value_type)
            || [started, next, absorb, finished]
                .iter()
                .any(|op| op.operands != [Repr::Handle; 2] || op.location != started.location)
        {
            return None;
        }

        let mut slots = [
            (source, Rep::Handle),
            (state, Rep::Handle),
            (item, Rep::Handle),
            (available, Rep::Boolean),
            (absorbed, Rep::Handle),
            (result, Rep::Handle),
        ];
        slots.sort_unstable_by_key(|(slot, _)| **slot);
        for (index, (slot, rep)) in slots.into_iter().enumerate() {
            if slot.0 != index || function.slots.get(index) != Some(&rep) {
                return None;
            }
        }
        let Terminator::Return(returned) = &finish.end else {
            return None;
        };
        let result_rep = Rep::for_type(value_type)?;
        if result_rep != function.result {
            return None;
        }
        match (rest, result_rep) {
            ([], Rep::Handle) if returned == result && function.slots.len() == 6 => {
                Some(value_type)
            }
            (
                [Instr::Kernel {
                    dst,
                    op,
                    args: [Some(input), None],
                }],
                Rep::Int { .. },
            ) if returned == dst
                && input == result
                && dst.0 == 6
                && function.slots.len() == 7
                && function.slots[6] == result_rep =>
            {
                let convert = self.ops.get(op.0)?;
                (matches!(convert.kind, KernelOp::UnboxInteger)
                    && convert.operands == [Repr::Handle; 2]
                    && convert.location == started.location)
                    .then_some(value_type)
            }
            _ => None,
        }
    }
}

fn jump_to(terminator: &Terminator, block: usize) -> bool {
    matches!(terminator, Terminator::Jump(edge) if edge_to(edge, block))
}

fn edge_to(edge: &Edge, block: usize) -> bool {
    edge.to == BlockId(block) && edge.args.is_empty()
}
