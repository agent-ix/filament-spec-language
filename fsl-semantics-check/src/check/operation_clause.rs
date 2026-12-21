// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-103: the `requires` and `ensures` clauses a domain package authors on
//! its own operation, parsed by the caller and checked here.
//!
//! Intake keeps each clause's text ([`OperationContractClause`]) and does not
//! parse it. The compile driver parses it with the unit clause production
//! (`fsl_forms::parse_clause_form`) and hands the body and parser spans to the
//! assembler through [`SelectedModel::operation_clauses`], so this layer takes
//! no dependency on S1. The assembler resolves each clause's operation into an
//! [`OperationClauseDeclaration`]; S3 checks it as a Boolean under the kind
//! FR-104 gives the position. A kept clause names no `using` profile, so it is
//! checked under the typer's profile-independent defaults. Checking retains
//! the checked operation body for shared state-clause lowering and emission;
//! it adds no unit declaration or requestable claim name.
//!
//! [`OperationContractClause`]: crate::model::domain_package::OperationContractClause
//! [`SelectedModel::operation_clauses`]: crate::model::intake::SelectedModel::operation_clauses

use ix_trace_rs::implements;
use std::collections::BTreeMap;

use filament_checked::model::operation::ClauseOperation;
use filament_exact::EffectiveId;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin, OperationClauseKind,
};
use filament_semantic_value::temporal::StateClauseKind;

use super::refusal::SemanticCheckRefusal;
use super::state_clause::{ClauseView, TypedStateClause};
use crate::model::refusal::{MemberPath, MemberRoot};
use filament_checked::model::operation_clause::CheckedOperationClause;
use fsl_semantics_model::model::domain_package::ParsedOperationClause;

/// A [`ParsedOperationClause`] with its operation resolved by the assembler.
#[derive(Debug)]
pub struct OperationClauseDeclaration {
    /// The clause as the driver parsed it.
    pub clause: ParsedOperationClause,
    /// The original type declaration whose namespace scopes this clause.
    pub(crate) owner: filament_checked::key::DeclarationKey,
    /// The object type that owns the operation, and so binds `self`.
    pub context: EffectiveId,
    /// The operation, resolved in its owner's own declarations.
    pub operation: ClauseOperation,
}

impl OperationClauseDeclaration {
    /// Where the clause's checking refusals are located.
    pub(crate) fn origin(&self) -> Origin {
        Origin::ModelOperationClause {
            operation: self.clause.operation.node.clone(),
            kind: self.clause.kind,
            position: self.clause.position,
        }
    }

    /// The root location of the clause's expression.
    pub(crate) fn location(&self) -> Location {
        Location::root(self.origin())
    }

    /// What the family check reads: a `requires` is a precondition and an
    /// `ensures` a postcondition, with no profile selected.
    pub(crate) fn view(&self) -> ClauseView<'_> {
        ClauseView {
            source_owner: None,
            domain_owner: Some(&self.owner),
            kind: match self.clause.kind {
                OperationClauseKind::Requires => StateClauseKind::Precondition,
                OperationClauseKind::Ensures => StateClauseKind::Postcondition,
            },
            complete_value: false,
            context: Some(self.context.clone()),
            receiver: Some((
                "self",
                filament_exact::ValueType::Reference(self.context.clone()),
            )),
            operation: Some(&self.operation),
            authored_operation: None,
            context_population: None,
            frame_population: None,
            binders: &[],
            presence_places: &[],
            body: &self.clause.expression,
        }
    }
}

/// The sidecar key of a kept operation clause.
pub(crate) fn operation_clause_key(
    clause: &CheckedOperationClause,
) -> super::source_facts::OperationClauseKey {
    (
        clause.operation().clone(),
        clause.kind() == OperationClauseKind::Requires,
        clause.position(),
    )
}

/// Build the provider clause of a kept operation contract (FR-702) and record
/// its FSL facts in `facts`. A kept clause emits as an unnamed checked state
/// clause and creates no unit declaration or requestable name.
#[implements("FR-105-AC-20", "FR-105-AC-21")]
#[implements("FR-103-AC-13")]
pub(crate) fn checked_operation_clause(
    declaration: &OperationClauseDeclaration,
    typed: TypedStateClause,
    facts: &mut BTreeMap<
        super::source_facts::OperationClauseKey,
        super::source_facts::OperationClauseFacts,
    >,
    exact: super::exact_ops::Exact<'_>,
) -> Result<CheckedOperationClause, super::SemanticCheckRefusal> {
    use fsl_foundation::source::provenance::{InvalidProvenance, RawSourceRef};

    let source_declaration = ParsedOperationClause::source_declaration(&declaration.clause);
    let source = RawSourceRef::new(
        source_declaration.package.clone(),
        source_declaration.node.clone(),
    )
    .map_err(|reason| {
        // RawSourceRef::new refuses only an empty authority or identity.
        let key = source_declaration.clone();
        let fault = if reason == InvalidProvenance::EmptyAuthority {
            super::KeyFault::UnadmittedPackage(key)
        } else {
            super::KeyFault::EmptyNode(key)
        };
        super::SemanticCheckRefusal {
            location: declaration.location(),
            cause: Box::new(super::CheckCause::InternalFault(Box::new(fault))),
        }
    })?;
    let TypedStateClause {
        parameters,
        body,
        observations,
        slots,
        has_result,
        slot_names,
        population_types,
        formed_units,
        ..
    } = typed;
    let clause = filament_checked::construct::checked_operation_clause(
        declaration.clause.operation.clone(),
        declaration.operation.declaring().clone(),
        declaration.operation.declaration().name().to_owned(),
        declaration.clause.kind,
        declaration.clause.position,
        parameters,
        body,
        observations,
        slots,
        has_result,
    );
    facts.insert(
        operation_clause_key(&clause),
        super::source_facts::OperationClauseFacts {
            artifact: declaration.clause.artifact.clone(),
            span: declaration.clause.span,
            source: Some(source),
            spans: ParsedOperationClause::source_spans(&declaration.clause).cloned(),
            text: ParsedOperationClause::source_text(&declaration.clause).into(),
            operation: declaration
                .operation
                .checked_copy(exact.bounds(), exact.storage())
                .map_err(|stop| super::stage_exec::stop_refusal(&declaration.location(), &stop))?,
            slot_names,
            population_types,
            formed_units,
        },
    );
    Ok(clause)
}

/// The FR-103 model-operation-clause origin used for evaluation reporting.
pub fn operation_clause_origin(clause: &CheckedOperationClause) -> Origin {
    Origin::ModelOperationClause {
        operation: clause.operation().node.clone(),
        kind: clause.kind(),
        position: clause.position(),
    }
}

impl SemanticCheckRefusal {
    /// The operation a refusal in a kept `requires`/`ensures` clause is
    /// about, by its declaration node identity; `None` for a refusal located
    /// anywhere else.
    #[must_use]
    pub fn operation_node(&self) -> Option<&str> {
        match &self.location.origin {
            Origin::ModelOperationClause { operation, .. } => Some(operation),
            _ => None,
        }
    }

    /// The member a refusal in a kept `requires`/`ensures` clause is
    /// located at, spelled as TC-235 does: `Operation.pre[k]` for the
    /// operation's k-th `requires` and `Operation.post[k]` for its k-th
    /// `ensures`; `None` for a refusal located anywhere else.
    #[must_use]
    pub fn operation_member(&self) -> Option<MemberPath> {
        match &self.location.origin {
            Origin::ModelOperationClause { kind, position, .. } => {
                let list = match kind {
                    OperationClauseKind::Requires => "pre",
                    OperationClauseKind::Ensures => "post",
                };
                Some(
                    MemberPath::new(MemberRoot::Operation)
                        .name(list)
                        .index(*position),
                )
            }
            _ => None,
        }
    }
}
