// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolution of model object-type operations through a `TypeEnvironment`'s
//! effective view (FR-103, FR-104), over the provider's operation table
//! (FR-400).

use ix_trace_rs::implements;

/// The authored operation member of an operation clause, such as
/// `Operation.pre[0]`.
#[implements("FR-940-AC-85")]
pub fn operation_clause_member(
    clause: &filament_checked::model::operation_clause::CheckedOperationClause,
) -> crate::model::refusal::MemberPath {
    operation_clause_member_fields(clause.kind(), clause.position())
}

/// The same operation member for a checked body or an admitted package row.
#[implements("FR-940-AC-85")]
pub fn operation_clause_member_fields(
    kind: filament_semantic_value::location::OperationClauseKind,
    position: usize,
) -> crate::model::refusal::MemberPath {
    use filament_semantic_value::location::OperationClauseKind;
    crate::model::refusal::MemberPath::new(crate::model::refusal::MemberRoot::Operation)
        .name(match kind {
            OperationClauseKind::Requires => "pre",
            OperationClauseKind::Ensures => "post",
        })
        .index(position)
}

/// The operation text a transition of `operation` carries
/// (`ModelTransition::operation`): the RFC 8785 text of the identity of the
/// operation declaration, which `node` of its declaring type extends with the
/// operation's name.
pub fn operation_text(
    operation: &filament_checked::model::operation::OperationKey,
) -> Result<String, filament_canonical::Error> {
    crate::model::key::declaration_identity_text(&filament_checked::key::DeclarationKey {
        package: operation.declaring.package.clone(),
        node: format!(
            "{}/{}",
            operation.declaring.node,
            operation.operation.as_str()
        ),
    })
}
