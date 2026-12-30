// SPDX-License-Identifier: AGPL-3.0-or-later
//! Typed, target-independent blocks. Edges name their destination and the
//! values bound to its parameters.

use std::collections::{BTreeSet, VecDeque};

use filament_exact::ValueType;
use filament_semantic_value::location::ExpressionLocation;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use crate::CallKind;

/// A function in the plan.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct FunctionId(#[serde(with = "fsl_foundation::scalar_wire::runtime_usize")] pub usize);

/// A block in the current function.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct BlockId(#[serde(with = "fsl_foundation::scalar_wire::runtime_usize")] pub usize);

/// A word in the current function's slot table.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct SlotId(#[serde(with = "fsl_foundation::scalar_wire::runtime_usize")] pub usize);

/// An operation in the plan's kernel table.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, Serialize, Deserialize)]
pub struct OpId(#[serde(with = "fsl_foundation::scalar_wire::runtime_usize")] pub usize);

/// The representation of a word carried between instructions.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
pub enum Rep {
    /// A Boolean encoded as a word.
    Boolean,
    /// A machine integer and its statically known bounds.
    Int {
        /// The least value the slot can contain.
        #[serde(with = "crate::aot::word")]
        low: i64,
        /// The greatest value the slot can contain.
        #[serde(with = "crate::aot::word")]
        high: i64,
    },
    /// An exact-value handle in the execution's table.
    Handle,
}

impl Rep {
    /// Whether a word in this representation can be transferred to `target`.
    pub(crate) fn can_flow_to(self, target: Self) -> bool {
        match (self, target) {
            (
                Self::Int { low, high },
                Self::Int {
                    low: min,
                    high: max,
                },
            ) => min <= low && high <= max,
            _ => self == target,
        }
    }

    /// Select the backend representation for a checked type.
    #[must_use]
    #[implements("FR-560-AC-2")]
    pub fn for_type(value_type: &ValueType) -> Option<Self> {
        match value_type {
            ValueType::Boolean => Some(Self::Boolean),
            ValueType::Int(interval) => {
                let analysis = crate::analysis::analysis();
                Some(
                    match (
                        analysis.to_i64(interval.lower()),
                        analysis.to_i64(interval.upper()),
                    ) {
                        (Some(low), Some(high)) => Self::Int { low, high },
                        _ => Self::Handle,
                    },
                )
            }
            ValueType::Integer
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Text(_)
            | ValueType::Reference(_)
            | ValueType::Composite(_)
            | ValueType::Collection(_)
            | ValueType::Option(_) => Some(Self::Handle),
            _ => None,
        }
    }
}

/// A plan function with one representation at each parameter and result.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Function {
    /// The checked body location for backend entry and return bookkeeping.
    #[serde(with = "crate::aot::location")]
    pub location: ExpressionLocation,
    /// Slots for function parameters. A missing slot is an unused parameter.
    pub params: Vec<Option<SlotId>>,
    /// Each slot's representation.
    pub slots: Vec<Rep>,
    /// In function-local order, with the entry first.
    pub blocks: Vec<Block>,
    /// The representation returned to every call site.
    pub result: Rep,
}

/// A block and its outgoing transfer.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Block {
    /// Slots assigned by the incoming edge.
    pub params: Vec<SlotId>,
    /// Instructions in evaluation order.
    pub instrs: Vec<Instr>,
    /// The transfer at the end of the block.
    pub end: Terminator,
}

/// A machine operation performed after its kernel check succeeds.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Machine {
    /// Add two signed words.
    Add,
    /// Subtract the second word from the first.
    Subtract,
    /// Multiply two signed words.
    Multiply,
    /// Negate the first signed word.
    Negate,
    /// Euclidean modulo with a proven positive divisor.
    Modulo,
}

/// A single instruction, with the destination defined after the operation.
#[derive(Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
pub enum Instr {
    /// Put a register literal in the destination.
    Const {
        /// Assigned slot.
        dst: SlotId,
        /// Literal register image.
        #[serde(with = "crate::aot::word")]
        word: i64,
    },
    /// Call the shared exact kernel.
    Kernel {
        /// Assigned slot.
        dst: SlotId,
        /// Operation and source location.
        op: OpId,
        /// Arguments in evaluation order. An absent argument is a zero word.
        args: [Option<SlotId>; 2],
    },
    /// Check and then compute a proven machine-width operation.
    Native {
        /// Assigned slot.
        dst: SlotId,
        /// Kernel operation that admits the operands and result.
        check: OpId,
        /// Machine operation selected by the lowering.
        machine: Machine,
        /// Register operands. The second is absent for a unary operation.
        args: [Option<SlotId>; 2],
    },
    /// Test the sentinel returned by the iteration cursor.
    HasItem {
        /// Assigned Boolean slot.
        dst: SlotId,
        /// Cursor word, which is negative once iteration finishes.
        item: SlotId,
    },
}

/// An edge to a block with its parameter arguments.
#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Edge {
    /// The successor block.
    pub to: BlockId,
    /// Arguments bound to its parameters.
    pub args: Vec<SlotId>,
}

/// The control transfer at a block boundary.
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "kebab-case", deny_unknown_fields)]
pub enum Terminator {
    /// Return the value carried in this slot.
    Return(SlotId),
    /// Continue at this edge unconditionally.
    Jump(Edge),
    /// Choose one edge from an already evaluated Boolean.
    Branch {
        /// The selector.
        on: SlotId,
        /// The checked location whose selected arm is reported as a clause
        /// decision, when this branch is an `if` or connective.
        #[serde(with = "crate::aot::optional_location")]
        decision: Option<filament_semantic_value::location::ExpressionLocation>,
        /// The edge when the selector holds.
        then: Edge,
        /// The edge otherwise.
        otherwise: Edge,
    },
    /// Enter the callee, then assign its result to the resume block parameter.
    Call {
        /// Function entered.
        callee: FunctionId,
        /// Its evaluated arguments in parameter order.
        args: Vec<SlotId>,
        /// Block resumed with the call result.
        resume: BlockId,
        /// Whether resumption requires a heap activation.
        kind: CallKind,
        /// The checked call site used for frame admission and refusals.
        #[serde(with = "crate::aot::location")]
        location: ExpressionLocation,
    },
    /// Enter the callee with this function's return target.
    TailCall {
        /// Function entered.
        callee: FunctionId,
        /// Its evaluated arguments in parameter order.
        args: Vec<SlotId>,
        /// Return block used when the current native caller has no continuation.
        resume: BlockId,
        /// The checked call site used for frame admission and refusals.
        #[serde(with = "crate::aot::location")]
        location: ExpressionLocation,
    },
}

impl Function {
    /// Return the sorted slots read from outside each block. Block parameters
    /// are defined at entry, so a resume block's set excludes its result slot.
    #[must_use]
    pub fn live_in(&self) -> Vec<BTreeSet<SlotId>> {
        let mut incoming = vec![Vec::new(); self.blocks.len()];
        for (index, block) in self.blocks.iter().enumerate() {
            successors(&block.end, |successor| incoming[successor.0].push(index));
        }
        let mut live = vec![BTreeSet::new(); self.blocks.len()];
        let mut queued = vec![true; self.blocks.len()];
        let mut pending: VecDeque<_> = (0..self.blocks.len()).rev().collect();
        while let Some(index) = pending.pop_front() {
            queued[index] = false;
            let block = &self.blocks[index];
            let mut before = BTreeSet::new();
            successors(&block.end, |successor| {
                before.extend(live[successor.0].iter().copied());
            });
            transfer_terminator(&block.end, &mut before);
            for instruction in block.instrs.iter().rev() {
                transfer_instruction(instruction, &mut before);
            }
            for parameter in &block.params {
                before.remove(parameter);
            }
            if live[index] != before {
                live[index] = before;
                for &predecessor in &incoming[index] {
                    if !queued[predecessor] {
                        queued[predecessor] = true;
                        pending.push_back(predecessor);
                    }
                }
            }
        }
        live
    }
}

fn successors(end: &Terminator, mut visit: impl FnMut(BlockId)) {
    match end {
        Terminator::Jump(edge) => visit(edge.to),
        Terminator::Branch {
            then, otherwise, ..
        } => {
            visit(then.to);
            visit(otherwise.to);
        }
        Terminator::Call { resume, .. } | Terminator::TailCall { resume, .. } => visit(*resume),
        Terminator::Return(_) => {}
    }
}

fn transfer_terminator(end: &Terminator, live: &mut BTreeSet<SlotId>) {
    match end {
        Terminator::Return(value) => {
            live.insert(*value);
        }
        Terminator::Jump(edge) => live.extend(edge.args.iter().copied()),
        Terminator::Branch {
            on,
            then,
            otherwise,
            ..
        } => {
            live.insert(*on);
            live.extend(then.args.iter().chain(&otherwise.args).copied());
        }
        Terminator::Call { args, .. } | Terminator::TailCall { args, .. } => {
            live.extend(args.iter().copied());
        }
    }
}

fn transfer_instruction(instruction: &Instr, live: &mut BTreeSet<SlotId>) {
    match instruction {
        Instr::Const { dst, .. } => {
            live.remove(dst);
        }
        Instr::HasItem { dst, item } => {
            live.remove(dst);
            live.insert(*item);
        }
        Instr::Kernel { dst, args, .. } | Instr::Native { dst, args, .. } => {
            live.remove(dst);
            live.extend(args.iter().flatten().copied());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1056-AC-1", "FR-1056-AC-3")]
    fn call_resume_liveness_keeps_loop_state_and_excludes_return_parameter() {
        let saved = SlotId(0);
        let argument = SlotId(1);
        let result = SlotId(2);
        let comparison = SlotId(3);
        let function = Function {
            location: ExpressionLocation::at(
                filament_semantic_value::location::ExpressionOwner::Expression,
                &[],
            ),
            params: vec![Some(saved), Some(argument)],
            slots: vec![Rep::Boolean; 4],
            blocks: vec![
                Block {
                    params: vec![],
                    instrs: vec![],
                    end: Terminator::Call {
                        callee: FunctionId(0),
                        args: vec![argument],
                        resume: BlockId(1),
                        kind: CallKind::Activation,
                        location: ExpressionLocation::at(
                            filament_semantic_value::location::ExpressionOwner::Expression,
                            &[],
                        ),
                    },
                },
                Block {
                    params: vec![result],
                    instrs: vec![Instr::Kernel {
                        dst: comparison,
                        op: OpId(0),
                        args: [Some(result), Some(saved)],
                    }],
                    end: Terminator::Branch {
                        on: comparison,
                        decision: None,
                        then: Edge {
                            to: BlockId(0),
                            args: vec![],
                        },
                        otherwise: Edge {
                            to: BlockId(2),
                            args: vec![],
                        },
                    },
                },
                Block {
                    params: vec![],
                    instrs: vec![],
                    end: Terminator::Return(result),
                },
            ],
            result: Rep::Boolean,
        };
        let live = function.live_in();
        assert_eq!(live[0], BTreeSet::from([saved, argument]));
        assert_eq!(live[1], BTreeSet::from([saved, argument]));
        assert_eq!(live[2], BTreeSet::from([result]));
    }
}
