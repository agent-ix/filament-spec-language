// SPDX-License-Identifier: AGPL-3.0-or-later
//! Select a linked operation on the runtime receiver in its own node arena.

use super::{charge_dispatch_select, invariant, Halt, Machine, NodeSource};
use filament_exact::EffectiveId;
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;
use ix_trace_rs::implements;

impl<'a, N: NodeSource<'a>> Machine<'a, '_, N> {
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
                |count| charge_dispatch_select(self.meter, count),
            )?
            .ok_or_else(|| invariant("reader-dispatch-candidate-unresolved"))?;
            Self::enter_dispatch(node, selected.2.unwrap_or(selected.1))?;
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
        charge_dispatch_select(self.meter, table.candidate_count())?;
        let candidate = table
            .linked_for(receiver)
            .ok_or_else(|| invariant("dispatch-candidate-unresolved"))?;
        Ok((
            &operation.member,
            candidate.body(),
            candidate.precondition(),
        ))
    }

    #[implements("FR-390-AC-41", "FR-940-AC-86")]
    pub(super) fn enter_dispatch(node: N, function: usize) -> Result<(), Halt> {
        if let Some((projection, _)) = node.reader_point() {
            if let Some(cause) = ReaderProtocolProjection::dispatch_refusal(projection, function) {
                return Err(Halt::Family(filament_eval::FamilyResult::Refused(
                    Box::new(cause),
                )));
            }
        }
        Ok(())
    }
}
