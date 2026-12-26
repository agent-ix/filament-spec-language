// SPDX-License-Identifier: AGPL-3.0-or-later
//! Allocate typed slots and close blocks in lowering order.

use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::ExpressionLocation;
use fsl_eval::execution::PrepareFailure;

use crate::{Block, BlockId, CallKind, Function, Instr, Rep, SlotId, Terminator};

#[derive(Default)]
struct OpenBlock {
    params: Vec<SlotId>,
    instrs: Vec<Instr>,
    end: Option<Terminator>,
}

/// A checked body under construction. It holds the current insertion block
/// and issues each slot exactly once.
pub(crate) struct Builder {
    current: BlockId,
    blocks: Vec<OpenBlock>,
    slots: Vec<Rep>,
}

impl Builder {
    pub(crate) fn new() -> Self {
        Self {
            current: BlockId(0),
            blocks: vec![OpenBlock::default()],
            slots: Vec::new(),
        }
    }

    pub(crate) fn current(&self) -> BlockId {
        self.current
    }

    pub(crate) fn block(&mut self) -> BlockId {
        let next = BlockId(self.blocks.len());
        self.blocks.push(OpenBlock::default());
        next
    }

    pub(crate) fn switch(&mut self, block: BlockId) {
        self.current = block;
    }

    pub(crate) fn allocate(&mut self, rep: Rep) -> SlotId {
        let slot = SlotId(self.slots.len());
        self.slots.push(rep);
        slot
    }

    pub(crate) fn rep(&self, slot: SlotId) -> Rep {
        self.slots[slot.0]
    }

    pub(crate) fn param(&mut self, block: BlockId, rep: Rep) -> SlotId {
        let slot = self.allocate(rep);
        self.blocks[block.0].params.push(slot);
        slot
    }

    pub(crate) fn push(&mut self, instruction: Instr) {
        self.blocks[self.current.0].instrs.push(instruction);
    }

    pub(crate) fn end(&mut self, end: Terminator) -> Result<(), PrepareFailure> {
        let block = &mut self.blocks[self.current.0];
        if block.end.is_some() {
            return Err(fault("plan-block-already-closed"));
        }
        block.end = Some(end);
        Ok(())
    }

    pub(crate) fn finish(
        self,
        params: Vec<Option<SlotId>>,
        result: Rep,
        location: ExpressionLocation,
    ) -> Result<Function, PrepareFailure> {
        let mut blocks = self
            .blocks
            .into_iter()
            .map(|block| {
                Ok(Block {
                    params: block.params,
                    instrs: block.instrs,
                    end: block
                        .end
                        .ok_or_else(|| fault("plan-block-has-terminator"))?,
                })
            })
            .collect::<Result<Vec<_>, PrepareFailure>>()?;
        let returns = blocks
            .iter()
            .map(|block| {
                matches!((&block.instrs[..], &block.params[..], &block.end),
                ([], [param], Terminator::Return(value)) if param == value)
            })
            .collect::<Vec<_>>();
        for block in &mut blocks {
            if let Terminator::Call {
                callee,
                args,
                resume,
                kind: CallKind::Activation,
                location,
            } = &mut block.end
            {
                if returns[resume.0] {
                    block.end = Terminator::TailCall {
                        callee: *callee,
                        args: std::mem::take(args),
                        resume: *resume,
                        location: location.clone(),
                    };
                }
            }
        }
        Ok(Function {
            location,
            params,
            slots: self.slots,
            blocks,
            result,
        })
    }
}

pub(crate) fn fault(invariant: &'static str) -> PrepareFailure {
    PrepareFailure::Fault(InternalFault::new("FR-560", invariant))
}
