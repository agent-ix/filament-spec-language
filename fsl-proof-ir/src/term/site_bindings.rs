// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only site and slot custody from the sealed program.

use super::{BlockId, Instruction, Op, Program, Site, SiteEntry, SiteId, Slot, TypedSlot};
use filament_contract_model::CheckedApplicationOperation;
use ix_trace_rs::implements;

/// The original site and ordered operand/result slots of a sealed instruction.
#[derive(Clone, Copy, Debug)]
pub struct SiteInstruction<'program, 'source> {
    block: BlockId,
    site: &'program SiteEntry<'source>,
    instruction: &'program Instruction<'source>,
}

impl<'program, 'source> SiteInstruction<'program, 'source> {
    /// The original region in which the instruction is defined.
    pub const fn block(self) -> BlockId {
        self.block
    }

    /// The exact local identity of the instruction's original site.
    pub const fn id(self) -> SiteId {
        self.instruction.site()
    }

    /// The original typed value site, when this instruction is a value access.
    pub const fn site(self) -> Option<&'program Site<'source>> {
        self.site.value()
    }

    /// The original phase and lane, including slot-free invocation actions.
    pub const fn site_entry(self) -> &'program SiteEntry<'source> {
        self.site
    }

    /// The original role, including its checked operation or effect identity.
    pub const fn operation(self) -> &'program Op {
        self.instruction.operation()
    }

    /// The authored checked application that this instruction implements.
    pub const fn checked_application(self) -> Option<&'source CheckedApplicationOperation> {
        self.instruction.checked_application()
    }

    /// The checked law supplying a synthesized arm value.
    pub const fn synthesized_control(self) -> Option<&'source CheckedApplicationOperation> {
        self.instruction.synthesized_control()
    }

    /// The slots consumed in the original declared order.
    pub fn inputs(self) -> &'program [Slot] {
        self.instruction.inputs()
    }

    /// All defined slots and their types in the original declared order.
    pub fn outputs(self) -> &'program [TypedSlot] {
        self.instruction.outputs()
    }
}

impl<'source> Program<'source> {
    /// Every original site in the sealed arena's order, including sites used by
    /// more than one instruction.
    #[implements("FSpec-FR-840-AC-5")]
    pub fn indexed_sites(&self) -> impl ExactSizeIterator<Item = (SiteId, &SiteEntry<'source>)> {
        self.sites.iter().enumerate().map(|(index, site)| {
            (
                SiteId {
                    arena: self.id.arena,
                    index: index as u32,
                },
                site,
            )
        })
    }

    /// The owner-issued site/slot association in block order, then body/exit
    /// order. A site can participate in several roles, such as a result read
    /// followed by an assertion. Child execution order follows the program's
    /// branch and iteration instructions.
    #[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
    pub fn site_instructions(&self) -> impl Iterator<Item = SiteInstruction<'_, 'source>> {
        self.blocks
            .iter()
            .enumerate()
            .flat_map(move |(index, block)| {
                let block_id = BlockId {
                    arena: self.id.arena,
                    index: index as u32,
                };
                block
                    .body
                    .iter()
                    .chain(std::iter::once(&block.exit))
                    .map(move |instruction| SiteInstruction {
                        block: block_id,
                        site: &self.sites[instruction.site.index as usize],
                        instruction,
                    })
            })
    }
}
