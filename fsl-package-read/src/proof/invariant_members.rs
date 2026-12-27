// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original invariant and its complete ordered preservation census.

use filament_contract_model::{
    ApplicationOperator, CapabilityKind, CheckedApplicationOperation, CheckedModelOperation,
    CheckedModelOperationsBounded, CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole,
    CheckedOperationReadBoundedError, CheckedTerm, StateClauseKind, StateForm,
};
use filament_exact::{Bounds, StorageBudget};
use fsl_proof_ir::rule::RuleKind;
use ix_trace_rs::implements;

use super::{Occurrence, ProofJob, ProofSelectionRefusal, ProofSource};

impl<'a> ProofJob<'a> {
    /// Read the complete member census of this operation-contract invariant
    /// using the original dispatch's live bounds and storage.
    ///
    /// Initialization uses the original invariant alone. Preservation uses the
    /// checked context's effective operations and the optional selected state
    /// constraint, which must be an original claim in that same context.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn invariant_members(
        &self,
        constraint: Option<Occurrence<'a>>,
        owner: (&Bounds, &StorageBudget),
    ) -> Result<InvariantProofMembers<'a>, ProofSelectionRefusal> {
        let (bounds, storage) = owner;
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let original = self.original();
        let package = original.package();
        if !matches!(
            self.source(),
            ProofSource::Requirement(row) if row.kind == CapabilityKind::OperationContract
        ) {
            return Err(ProofSelectionRefusal::WrongInvariantOccurrence);
        }
        let (context, _) = state_clause(original, StateClauseKind::Invariant)
            .ok_or(ProofSelectionRefusal::WrongInvariantOccurrence)?;
        if let Some(constraint) = constraint {
            if !core::ptr::eq(package, constraint.package()) {
                return Err(ProofSelectionRefusal::ForeignPackage);
            }
            let (constraint_context, operation) =
                state_clause(constraint, StateClauseKind::Constraint)
                    .ok_or(ProofSelectionRefusal::WrongConstraintOccurrence)?;
            let same_context = package
                .structural_key(context)
                .zip(package.structural_key(constraint_context))
                .is_some_and(|(left, right)| core::ptr::eq(left, right));
            if !same_context {
                return Err(ProofSelectionRefusal::WrongConstraintContext);
            }
            if operation.execution_point().is_some() {
                return Err(ProofSelectionRefusal::ConstraintExecutionPoint);
            }
        }
        let operations = package
            .model_operations_bounded(context, bounds, storage)
            .map_err(|error| match error {
                CheckedOperationReadBoundedError::Stopped(stop) => {
                    ProofSelectionRefusal::Stopped(stop)
                }
                CheckedOperationReadBoundedError::Refused { code, context } => {
                    ProofSelectionRefusal::InvariantOperationCensus { code, context }
                }
            })?;
        Ok(InvariantProofMembers {
            original,
            operations,
            constraint,
        })
    }
}

fn state_clause(
    occurrence: Occurrence<'_>,
    expected: StateClauseKind,
) -> Option<(&CheckedNodeId, &CheckedApplicationOperation)> {
    if occurrence.site().role != CheckedOccurrenceRole::Claim
        || occurrence.package().node_kind(occurrence.node())
            != Some(CheckedNodeKind::State(StateForm::StateClause))
    {
        return None;
    }
    let CheckedTerm::Application {
        operator: ApplicationOperator::StateClause,
        operation,
        arguments,
        ..
    } = &occurrence.original().body
    else {
        return None;
    };
    let [_, CheckedTerm::Reference { target }, _] = arguments.as_slice() else {
        return None;
    };
    (operation.state_clause_kind().ok().flatten() == Some(expected)).then_some((target, operation))
}

/// The invariant's original occurrence and its complete checked operation census.
#[derive(Debug)]
pub struct InvariantProofMembers<'a> {
    original: Occurrence<'a>,
    operations: CheckedModelOperationsBounded<'a>,
    constraint: Option<Occurrence<'a>>,
}

impl InvariantProofMembers<'_> {
    /// Visit initialization at ordinal zero, then one preservation member per
    /// effective operation in the order of the original checked census.
    pub fn iter(&self) -> impl Iterator<Item = InvariantProofMember<'_>> {
        let initial = InvariantProofMember {
            original: self.original,
            ordinal: 0,
            operation: None,
            constraint: None,
        };
        core::iter::once(initial).chain(self.operations.operations().iter().enumerate().map(
            move |(index, operation)| InvariantProofMember {
                original: self.original,
                ordinal: index + 1,
                operation: Some(operation),
                constraint: self.constraint,
            },
        ))
    }
}

/// One original initialization or preservation member, issued by the census.
#[derive(Clone, Copy, Debug)]
pub struct InvariantProofMember<'a> {
    original: Occurrence<'a>,
    ordinal: usize,
    operation: Option<&'a CheckedModelOperation<'a>>,
    constraint: Option<Occurrence<'a>>,
}

impl<'a> InvariantProofMember<'a> {
    /// The original authored invariant, shared by every member.
    pub const fn original(self) -> Occurrence<'a> {
        self.original
    }

    /// The position within this invariant's complete member census.
    pub const fn ordinal(self) -> usize {
        self.ordinal
    }

    /// The semantic rule of this member.
    pub const fn kind(self) -> RuleKind {
        if self.operation.is_some() {
            RuleKind::Preserved
        } else {
            RuleKind::Initial
        }
    }

    /// The checked operation required by a preservation member. An operation
    /// declaration alone does not supply an executable binding.
    pub const fn operation(self) -> Option<&'a CheckedModelOperation<'a>> {
        self.operation
    }

    /// The exact selected state constraint, which applies only to preservation.
    pub const fn constraint(self) -> Option<Occurrence<'a>> {
        self.constraint
    }
}
