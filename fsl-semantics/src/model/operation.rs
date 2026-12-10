// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolution of model object-type operations through a `TypeEnvironment`'s
//! effective view (FR-103, FR-104), over the provider's operation table
//! (FR-400).

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_checked::model::domain_package::OperationEffect;
    use filament_checked::model::operation::{
        OperationDeclaration, OperationLookup, OperationTable,
    };
    use filament_exact::EffectiveId;
    use filament_semantic_value::declaration::ObjectTypeDeclaration;
    use filament_semantic_value::declaration::TypeEnvironment;

    fn ship() -> OperationDeclaration {
        filament_checked::construct::operation_declaration(
            "ship",
            Vec::new(),
            None,
            OperationEffect::default(),
        )
    }

    /// An operation filed under a key the environment admits as no object
    /// type is never visible: resolving it from that same key is `Missing`,
    /// though `conforms` is reflexive.
    #[test]
    fn an_operation_of_an_unadmitted_type_resolves_missing() {
        let unadmitted = EffectiveId::new(
            None,
            filament_exact::OriginalDeclarationKey::new("test", "n7"),
        );
        let mut table = OperationTable::default();
        filament_checked::construct::declare_operations(
            &mut table,
            unadmitted.clone(),
            vec![ship()],
        );
        let types = TypeEnvironment::new([], []).expect("an empty environment admits");
        assert_eq!(
            table.resolve(&types, unadmitted.clone(), "ship"),
            OperationLookup::Missing
        );
    }

    /// The same operation filed under an admitted object type resolves to
    /// it, declared by that type.
    #[test]
    fn an_operation_of_an_admitted_type_resolves_declared() {
        let admitted = EffectiveId::new(
            None,
            filament_exact::OriginalDeclarationKey::new("test", "n8"),
        );
        let mut table = OperationTable::default();
        filament_checked::construct::declare_operations(&mut table, admitted.clone(), vec![ship()]);
        let types = TypeEnvironment::new(
            [],
            [ObjectTypeDeclaration::new(admitted.clone(), "M::A", vec![])],
        )
        .expect("one object type admits");
        assert_eq!(
            table.resolve(&types, admitted.clone(), "ship"),
            OperationLookup::Declared {
                declaring: admitted,
                operation: &ship(),
            }
        );
    }
}

/// The authored operation member of an operation clause, such as
/// `Operation.pre[0]`.
pub fn operation_clause_member(
    clause: &filament_checked::model::operation_clause::CheckedOperationClause,
) -> crate::model::refusal::MemberPath {
    use filament_semantic_value::location::OperationClauseKind;
    crate::model::refusal::MemberPath::new(crate::model::refusal::MemberRoot::Operation)
        .name(match clause.kind() {
            OperationClauseKind::Requires => "pre",
            OperationClauseKind::Ensures => "post",
        })
        .index(clause.position())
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
