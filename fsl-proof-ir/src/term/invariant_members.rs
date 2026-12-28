// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original invariant and its complete ordered preservation census.

use filament_contract_model::{
    ApplicationOperator, CapabilityKind, CheckedApplicationOperation, CheckedModelOperation,
    CheckedModelOperationsBounded, CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole,
    CheckedOperationReadBoundedError, CheckedTerm, RequirementItemRow, StateClauseKind, StateForm,
};
use filament_exact::{Bounds, StorageBudget};
use ix_trace_rs::implements;

use super::producer::admit_requirement;
use crate::rule::RuleKind;
use crate::term::{Diagnostic, DiagnosticCode, Occurrence, ProofRefusal};

/// Read the complete ordered census from the original invariant requirement.
/// The selected constraint, when present, stays attached only to preservation.
#[implements("FSpec-FR-840-AC-6")]
pub fn invariant_members<'a>(
    original: Occurrence<'a>,
    requirement: &'a RequirementItemRow,
    constraint: Option<Occurrence<'a>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<InvariantProofMembers<'a>, ProofRefusal<'a>> {
    let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, original);
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, original);
    let requirement = admit_requirement(requirement, original, bounds)?;
    if requirement.kind != CapabilityKind::OperationContract {
        return Err(invalid().into());
    }
    let package = original.package();
    let (context, _) = state_clause(original, StateClauseKind::Invariant).ok_or_else(invalid)?;
    if let Some(constraint) = constraint {
        if !core::ptr::eq(package, constraint.package()) {
            return Err(Diagnostic::at(DiagnosticCode::ForeignOwner, constraint).into());
        }
        let (constraint_context, operation) =
            state_clause(constraint, StateClauseKind::Constraint).ok_or_else(invalid)?;
        let same_context = package
            .structural_key(context)
            .zip(package.structural_key(constraint_context))
            .is_some_and(|(left, right)| core::ptr::eq(left, right));
        if !same_context || operation.execution_point().is_some() {
            return Err(invalid().into());
        }
    }
    let operations = package
        .model_operations_bounded(context, bounds, storage)
        .map_err(|error| match error {
            CheckedOperationReadBoundedError::Stopped(stop) => ProofRefusal::Stopped(stop),
            CheckedOperationReadBoundedError::Refused { .. } => ProofRefusal::Admission(missing()),
        })?;
    Ok(InvariantProofMembers {
        original,
        requirement,
        operations,
        constraint,
    })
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
    requirement: &'a RequirementItemRow,
    operations: CheckedModelOperationsBounded<'a>,
    constraint: Option<Occurrence<'a>>,
}

impl<'a> InvariantProofMembers<'a> {
    /// Visit initialization at ordinal zero, then one preservation member per
    /// effective operation in the order of the original checked census.
    pub fn iter(&self) -> impl Iterator<Item = InvariantProofMember<'_>> {
        let initial = InvariantProofMember {
            original: self.original,
            requirement: self.requirement,
            ordinal: 0,
            operation: None,
            constraint: None,
        };
        core::iter::once(initial).chain(self.operations.operations().iter().enumerate().map(
            move |(index, operation)| InvariantProofMember {
                original: self.original,
                requirement: self.requirement,
                ordinal: index + 1,
                operation: Some(operation),
                constraint: self.constraint,
            },
        ))
    }

    /// Borrow the original initialization member, whose payload is owned
    /// directly by the checked package rather than the bounded census buffer.
    pub fn initial(&self) -> InvariantProofMember<'a> {
        InvariantProofMember {
            original: self.original,
            requirement: self.requirement,
            ordinal: 0,
            operation: None,
            constraint: None,
        }
    }
}

/// One original initialization or preservation member, issued by the census.
#[derive(Clone, Copy, Debug)]
pub struct InvariantProofMember<'a> {
    original: Occurrence<'a>,
    requirement: &'a RequirementItemRow,
    ordinal: usize,
    operation: Option<&'a CheckedModelOperation<'a>>,
    constraint: Option<Occurrence<'a>>,
}

impl<'a> InvariantProofMember<'a> {
    /// The original authored invariant, shared by every member.
    pub const fn original(self) -> Occurrence<'a> {
        self.original
    }

    /// The original parent requirement of every generated member.
    pub const fn requirement(self) -> &'a RequirementItemRow {
        self.requirement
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
