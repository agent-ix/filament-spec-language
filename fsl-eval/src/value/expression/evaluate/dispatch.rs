// SPDX-License-Identifier: AGPL-3.0-or-later
//! Select a linked operation on the runtime receiver in its own node arena.

use super::{charge_dispatch_select, invariant, Halt, Machine, NodeSource, World};
use filament_checked::model::dispatch::DispatchTable;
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
        select_linked(
            node,
            operation,
            table,
            receiver,
            self.world,
            self.dispatch_tables,
            |count| charge_dispatch_select(self.meter, count).map_err(Halt::from),
        )
    }
}

/// Give the policy owner the linked count before reading the receiver's
/// candidate. Both node sources use the occurrence of the requesting call.
#[implements("FR-390-AC-11", "FR-390-AC-41", "FR-940-AC-86")]
fn select_linked<'a, N: NodeSource<'a>, E: From<Halt>>(
    node: N,
    operation: usize,
    table: usize,
    receiver: &EffectiveId,
    world: World<'a>,
    tables: &'a [DispatchTable],
    grant: impl FnOnce(u64) -> Result<(), E>,
) -> Result<(&'a str, usize, Option<usize>), E> {
    if let Some((projection, index)) = node.reader_point() {
        return ReaderProtocolProjection::dispatch_selection(projection, index, receiver, grant)?
            .ok_or_else(|| invariant("reader-dispatch-candidate-unresolved").into());
    }
    let operation = world
        .dispatch_operations()
        .get(operation)
        .ok_or_else(|| invariant("dispatch-operation-unresolved"))?;
    let table = tables
        .get(table)
        .ok_or_else(|| invariant("dispatch-table-unresolved"))?;
    grant(table.candidate_count())?;
    let candidate = table
        .linked_for(receiver)
        .ok_or_else(|| invariant("dispatch-candidate-unresolved"))?;
    Ok((
        &operation.member,
        candidate.body(),
        candidate.precondition(),
    ))
}
