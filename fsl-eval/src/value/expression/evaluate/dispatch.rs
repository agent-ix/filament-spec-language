// SPDX-License-Identifier: AGPL-3.0-or-later
//! Select a linked operation on the runtime receiver in its own node arena.

use super::{invariant, Halt, Machine, NodeSource};
use crate::value::stop::admit_occurrences;
use filament_exact::EffectiveId;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use ix_trace_rs::implements;

impl<'a, N: NodeSource<'a>> Machine<'a, '_, '_, N> {
    /// Both routes preserve the operation of this exact call site. A table
    /// may serve more than one operation, so it cannot identify the member.
    #[implements("FR-390-AC-11", "FR-390-AC-41", "FR-940-AC-86")]
    pub(super) fn select_dispatch(
        &mut self,
        node: N,
        operation: usize,
        table: usize,
        receiver: &EffectiveId,
    ) -> Result<(&'a str, usize, Option<usize>), Halt> {
        if let Some((projection, index)) = node.reader_point() {
            let selected = ReaderProtocolProjection::dispatch_selection(
                projection,
                index,
                receiver,
                |count| admit_occurrences(self.ctx.bounds(), count).map_err(Halt::from),
            )?
            .ok_or_else(|| invariant("reader-dispatch-candidate-unresolved"))?;
            return Ok(selected);
        }
        let operation = self
            .world
            .dispatch_operations()
            .get(operation)
            .ok_or_else(|| invariant("dispatch-operation-unresolved"))?;
        let table = self
            .dispatch_tables
            .get(table)
            .ok_or_else(|| invariant("dispatch-table-unresolved"))?;
        admit_occurrences(self.ctx.bounds(), table.candidate_count())?;
        let candidate = table
            .linked_for(receiver)
            .ok_or_else(|| invariant("dispatch-candidate-unresolved"))?;
        Ok((
            &operation.member,
            candidate.body(),
            candidate.precondition(),
        ))
    }
}
