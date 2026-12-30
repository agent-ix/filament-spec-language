// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked action metadata shared across all rows of an effective type.

use std::collections::BTreeMap;

use filament_exact::{Bounds, EffectiveId, StorageBudget};
use filament_semantic_value::location::OperationClauseKind;
use ix_trace_rs::implements;

use super::{AdmissionFailure, Application, ClauseInfo, ModelSystem};
use crate::value::OperationClause;

/// A declaration-level operation clause with its original checked body.
/// The enclosing application keeps the evaluation authority on the model.
#[derive(Clone, Copy)]
pub enum BoundOperationClause<'a> {
    /// Checked source declaration.
    Source(&'a filament_checked::model::operation_clause::CheckedOperationClause),
    /// Imported declaration from the admitted package.
    Package(&'a fsl_package_read::BareImportedOperationClause),
}

impl<'a> From<OperationClause<'a>> for BoundOperationClause<'a> {
    fn from(value: OperationClause<'a>) -> Self {
        match value {
            OperationClause::Source(_, clause) => Self::Source(clause),
            OperationClause::Package { clause, .. } => Self::Package(clause),
        }
    }
}

/// One effective action of a checked receiver type. This view describes
/// applicability, not the receiver's current membership or enabledness.
#[derive(Clone, Copy)]
pub struct BoundActionRef<'a> {
    receiver: &'a EffectiveId,
    application: &'a Application<'a>,
    clauses: &'a super::Clauses,
    entries: &'a [super::StateClauseEntry],
}

impl<'a> BoundActionRef<'a> {
    /// Most specific receiver type for which the operation was resolved.
    pub fn receiver_type(self) -> &'a EffectiveId {
        self.receiver
    }

    /// Checked identity after inheritance and override resolution.
    pub fn operation(self) -> &'a filament_checked::key::DeclarationKey {
        &self.application.key
    }

    /// Original parameters, result and complete effect frame.
    pub fn declaration(self) -> &'a filament_checked::model::operation::OperationDeclaration {
        self.application.declaration
    }

    /// State preconditions in the evaluator's canonical clause order.
    pub fn preconditions(self) -> impl ExactSizeIterator<Item = &'a super::StateClauseEntry> {
        self.application
            .clauses
            .pre
            .iter()
            .map(move |&index| &self.entries[self.clauses.preconditions[index].source_index])
    }

    /// State postconditions in the evaluator's canonical clause order.
    pub fn postconditions(self) -> impl ExactSizeIterator<Item = &'a super::StateClauseEntry> {
        self.application
            .clauses
            .post
            .iter()
            .map(move |&index| &self.entries[self.clauses.postconditions[index].source_index])
    }

    /// Operation requirements in declaration order.
    pub fn requires(self) -> impl ExactSizeIterator<Item = BoundOperationClause<'a>> {
        self.application
            .clauses
            .requires
            .iter()
            .copied()
            .map(Into::into)
    }

    /// Operation guarantees in declaration order.
    pub fn ensures(self) -> impl ExactSizeIterator<Item = BoundOperationClause<'a>> {
        self.application
            .clauses
            .ensures
            .iter()
            .copied()
            .map(Into::into)
    }
}

impl ModelSystem<'_> {
    /// Borrow all checked effective operations for this receiver type in
    /// the same order as model expansion. An unknown type has no binding.
    #[implements("FR-1097-AC-9", "FR-120-AC-2")]
    pub fn bound_actions<'model>(
        &'model self,
        receiver: &EffectiveId,
    ) -> Option<impl ExactSizeIterator<Item = BoundActionRef<'model>>> {
        let (receiver, applications) = self.applications.get_key_value(receiver)?;
        let applications: &'model [Application<'model>] = applications;
        let clauses = &self.clauses;
        let entries = self.input.state_clauses.as_slice();
        Some(applications.iter().map(move |application| BoundActionRef {
            receiver,
            application,
            clauses,
            entries,
        }))
    }
}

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
