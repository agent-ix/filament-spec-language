// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked action metadata shared across all rows of an effective type.

use std::collections::BTreeMap;

use filament_exact::{Bounds, EffectiveId, StorageBudget};
use filament_semantic_value::location::OperationClauseKind;
use ix_trace_rs::implements;

use super::{AdmissionFailure, Application, ClauseInfo, ModelSystem};
use crate::value::OperationClause;

/// State clause indices refer to the immutable, name-ordered tables owned
/// by this system. Imported operation clauses retain their original world.
#[derive(Default)]
pub(super) struct BoundClauses<'a> {
    pub(super) pre: Vec<usize>,
    pub(super) post: Vec<usize>,
    pub(super) requires: Vec<OperationClause<'a>>,
    pub(super) ensures: Vec<OperationClause<'a>>,
}

impl<'a> ModelSystem<'a> {
    /// Resolve declarations once for each effective receiver type. Selection
    /// of a subset for a protocol attempt stays local to that attempt.
    #[implements("FR-120-AC-2", "FR-120-AC-15", "FR-940-AC-85")]
    pub(super) fn bind_applications(
        &mut self,
        mut applications: BTreeMap<EffectiveId, Vec<Application<'a>>>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(), AdmissionFailure> {
        for (receiver, operations) in &mut applications {
            for application in operations {
                let applicable = |group: &[ClauseInfo]| -> Result<Vec<usize>, AdmissionFailure> {
                    let mut indices = Vec::new();
                    for (index, clause) in group.iter().enumerate() {
                        if clause.operation.as_ref().is_some_and(|(owner, name)| {
                            owner == &application.declaring && name == &application.name
                        }) && self
                            .types
                            .conforms(receiver, &clause.context, bounds, storage)?
                        {
                            indices.push(index);
                        }
                    }
                    Ok(indices)
                };
                application.clauses.pre = applicable(&self.clauses.preconditions)?;
                application.clauses.post = applicable(&self.clauses.postconditions)?;
                let bound = &mut application.clauses;
                for clause in self.operation_clauses() {
                    if clause.operation() != &application.key
                        || clause.declaring() != &application.declaring
                    {
                        continue;
                    }
                    match clause.kind() {
                        OperationClauseKind::Requires => bound.requires.push(clause),
                        OperationClauseKind::Ensures => bound.ensures.push(clause),
                    }
                }
                bound.requires.sort_by_key(OperationClause::position);
                bound.ensures.sort_by_key(OperationClause::position);
            }
        }
        self.applications = applications;
        Ok(())
    }
}
