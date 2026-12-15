// SPDX-License-Identifier: AGPL-3.0-or-later
//! Dispatch tables are keyed by the admitted call and expression occurrence.
//! Candidate body indices refer to the ordinary projected function arena.

use super::*;
use filament_contract_model::{
    CheckedDispatchCandidateTable, CheckedEffectiveId, CheckedOccurrenceRole,
};
use filament_exact::OriginalDeclarationKey;

mod refusal;
mod visits;
pub(in super::super) use refusal::DispatchRefusal;

pub(in super::super) struct Dispatch {
    member: String,
    tables: Vec<Table>,
}

struct Table {
    ordinal: u64,
    distinct: u64,
    candidates: Vec<Candidate>,
}

struct Candidate {
    receiver: Vec<OriginalDeclarationKey>,
    body: usize,
    guard: Option<usize>,
}

impl ReaderProtocolProjection {
    /// Only a term of a reached body or guard needs a captured location.
    /// Literal bodies have no such rows. QSL-4832 owns captures for functions
    /// whose declaration belongs to a different model package.
    #[implements("FR-940-AC-86", "FR-226-AC-13")]
    pub(in super::super) fn retain_dispatch_locations(
        &mut self,
        package: &str,
        caller: Option<&dyn ReaderProvision>,
    ) -> Result<(), BuildError> {
        for call in &self.dispatch {
            for table in &call.tables {
                if let Some(caller) = caller {
                    caller.work(1).map_err(|_| BuildError::Preparation)?;
                }
                for candidate in &table.candidates {
                    for index in std::iter::once(candidate.body).chain(candidate.guard) {
                        let function = self
                            .functions
                            .get_mut(index)
                            .ok_or_else(|| fault("reader-dispatch-function-is-retained"))?;
                        function.retain_dispatch_refusal(&self.nodes, package, caller)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// A retained missing-location refusal belongs only to the function
    /// entered by the evaluator, never to another candidate or its guard.
    #[implements("FR-390-AC-41", "FR-940-AC-86")]
    pub fn dispatch_refusal(
        &self,
        index: usize,
    ) -> Option<impl filament_semantic_value::catalog::CatalogCoded + 'static> {
        self.functions.get(index)?.dispatch_refusal.clone()
    }

    /// Charge the distinct operations before resolving the runtime receiver.
    /// The result names the member, selected body and effective precondition
    /// for the call's own expression occurrence.
    ///
    /// # Errors
    /// Returns the caller's first refused dispatch charge.
    #[implements("FR-390-AC-41", "FR-940-AC-86")]
    pub fn dispatch_selection<E>(
        &self,
        index: usize,
        receiver: &EffectiveId,
        charge: impl FnOnce(u64) -> Result<(), E>,
    ) -> Result<Option<(&str, usize, Option<usize>)>, E> {
        let Some((member, table)) = self.dispatch_table_at(index) else {
            return Ok(None);
        };
        charge(table.distinct)?;
        Ok(table
            .candidates
            .iter()
            .find(|row| row.receiver == receiver.owner_chain())
            .map(|row| (member, row.body, row.guard)))
    }

    #[implements("FR-390-AC-41")]
    fn dispatch_table_at(&self, index: usize) -> Option<(&str, &Table)> {
        let NodeKind::Dispatch { table, .. } = self.kind(index)? else {
            return None;
        };
        let call = self.dispatch.get(*table)?;
        let occurrence = self.occurrence(index)?.origin();
        if occurrence.role().as_str() != CheckedOccurrenceRole::Expression.as_wire() {
            return None;
        }
        let table = call
            .tables
            .iter()
            .find(|row| row.ordinal == occurrence.ordinal())?;
        Some((&call.member, table))
    }
}

impl<'index, 'wire> ReaderBuilder<'index, 'wire> {
    /// Require one producer table per authored occurrence. Neither the
    /// static type nor another use of a shared application can stand in.
    #[implements("FR-390-AC-41")]
    fn dispatch_tables(
        &self,
        id: &CheckedNodeId,
    ) -> Result<Vec<&'wire CheckedDispatchCandidateTable>, BuildError> {
        let missing = || self.unsupported_operation(id, "filament.op.model.dispatch_call");
        let data = self.admitted().checked_term_data().ok_or_else(missing)?;
        let mut rows = Vec::new();
        for row in &data.dispatch_tables {
            self.work(1)?;
            if !self
                .types()
                .same_id(id, &row.application)
                .ok_or(BuildError::Preparation)?
            {
                continue;
            }
            self.room(&mut rows)?;
            rows.push(row);
        }
        let mut count = 0;
        for occurrence in &self.node(id)?.occurrences {
            self.work(1)?;
            if occurrence.role == CheckedOccurrenceRole::Expression {
                count += 1;
                self.work(rows.len())?;
                if !rows.iter().any(|row| row.occurrence == *occurrence) {
                    return Err(missing());
                }
            }
        }
        if rows.is_empty() || rows.len() != count {
            return Err(missing());
        }
        Ok(rows)
    }

    #[implements("FR-390-AC-41")]
    pub(in super::super) fn dispatch_functions(
        &self,
        id: &CheckedNodeId,
        pending: &mut Vec<(usize, CheckedNodeId)>,
    ) -> Result<(), BuildError> {
        for table in self.dispatch_tables(id)? {
            for target in operation::dispatch_targets(table) {
                self.work(1)?;
                self.room(pending)?;
                pending.push((self.owner, self.copy_id(target)?));
            }
        }
        Ok(())
    }

    #[implements("FR-390-AC-41")]
    fn dispatch_receiver(
        &self,
        key: &CheckedEffectiveId,
    ) -> Result<Vec<OriginalDeclarationKey>, BuildError> {
        let mut chain = Vec::new();
        let mut next = Some(key);
        while let Some(entry) = next {
            self.room(&mut chain)?;
            chain.push(OriginalDeclarationKey::new(
                self.copy_text(&entry.original.package)?,
                self.copy_text(&entry.original.node)?,
            ));
            next = entry.owner_effective_type.as_deref();
        }
        self.work(chain.len())?;
        chain.reverse();
        Ok(chain)
    }

    #[implements("FR-390-AC-41")]
    fn dispatch_table(
        &self,
        id: &CheckedNodeId,
        table: &CheckedDispatchCandidateTable,
    ) -> Result<Table, BuildError> {
        let function = |target: &CheckedNodeId| {
            self.function_indexes
                .get(self.owner, target, self.preparation)
                .map_err(|_| BuildError::Preparation)?
                .copied()
                .ok_or_else(|| self.unsupported_operation(id, "filament.op.model.dispatch_call"))
        };
        let mut candidates = Vec::<Candidate>::new();
        let mut distinct = 0;
        // Each linked operation has its own body declaration. Inheriting
        // that operation gives additional receiver rows, not extra charges.
        for row in &table.candidates {
            let body = function(&row.operation_body)?;
            let guard = row
                .effective_precondition
                .as_ref()
                .map(function)
                .transpose()?;
            self.work(candidates.len())?;
            if !candidates
                .iter()
                .any(|old| old.body == body && old.guard == guard)
            {
                distinct += 1;
            }
            self.room(&mut candidates)?;
            candidates.push(Candidate {
                receiver: self.dispatch_receiver(&row.selection_key)?,
                body,
                guard,
            });
        }
        Ok(Table {
            ordinal: table.occurrence.ordinal,
            distinct,
            candidates,
        })
    }

    #[implements("FR-390-AC-41")]
    pub(super) fn dispatch_node(
        &mut self,
        id: &CheckedNodeId,
        name: &str,
        receiver: usize,
        arguments: &[usize],
    ) -> Result<NodeKind<usize, CheckedLiteral>, BuildError> {
        let mut tables = Vec::new();
        for row in self.dispatch_tables(id)? {
            self.room(&mut tables)?;
            tables.push(self.dispatch_table(id, row)?);
        }
        let table = self.dispatch.len();
        let member = self.copy_text(name)?;
        let mut dispatch = std::mem::take(&mut self.dispatch);
        self.room(&mut dispatch)?;
        dispatch.push(Dispatch { member, tables });
        self.dispatch = dispatch;
        Ok(NodeKind::Dispatch {
            receiver,
            arguments: self.copy_indices(arguments)?,
            operation: table,
            table,
        })
    }
}
