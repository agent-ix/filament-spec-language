// SPDX-License-Identifier: AGPL-3.0-or-later
//! Why a supplied Quire assignment does not resolve.

/// A role whose Quire identities are absent, empty or ambiguous.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.message())]
pub enum QuireAssignmentError {
    /// `subject.protocol.roles` expected_role_spec and selected_scope require quire_assignment.
    WithoutAssignment,
    /// `subject.protocol.roles.quire_assignment` requires independent expected_role_spec and selected_scope identities.
    WithoutIndependentIdentities,
    /// `subject.protocol.roles.quire_assignment` contains an empty identity.
    EmptyIdentity,
    /// `subject.protocol.roles.quire_assignment` assigned_principal does not resolve to its Principal.
    PrincipalUnresolved,
    /// `subject.protocol.roles.quire_assignment` assigned_role does not resolve to its RoleSpec.
    RoleUnresolved,
    /// `subject.protocol.roles.quire_assignment` RoleSpec does not match expected_role_spec.
    RoleSpecMismatch,
    /// `subject.protocol.roles.quire_assignment.applies_to_scope` must contain resolved identities.
    UnresolvedScope,
    /// `subject.protocol.roles.quire_assignment.applies_to_scope` contains an ambiguous duplicate reference.
    DuplicateScope,
    /// `subject.protocol.roles.quire_assignment.applies_to_scope` does not include selected_scope.
    ScopeNotIncluded,
    /// `subject.protocol.roles` contains an ambiguous duplicate RoleAssignment declaration.
    DuplicateDeclaration,
    /// `subject.protocol.roles` contains an ambiguous duplicate RoleAssignment reference.
    DuplicateReference,
}

impl QuireAssignmentError {
    /// The failure's message.
    #[must_use]
    pub const fn message(self) -> &'static str {
        match self {
            Self::WithoutAssignment => "subject.protocol.roles expected_role_spec and selected_scope require quire_assignment",
            Self::WithoutIndependentIdentities => "subject.protocol.roles.quire_assignment requires independent expected_role_spec and selected_scope identities",
            Self::EmptyIdentity => "subject.protocol.roles.quire_assignment contains an empty identity",
            Self::PrincipalUnresolved => "subject.protocol.roles.quire_assignment assigned_principal does not resolve to its Principal",
            Self::RoleUnresolved => "subject.protocol.roles.quire_assignment assigned_role does not resolve to its RoleSpec",
            Self::RoleSpecMismatch => "subject.protocol.roles.quire_assignment RoleSpec does not match expected_role_spec",
            Self::UnresolvedScope => "subject.protocol.roles.quire_assignment.applies_to_scope must contain resolved identities",
            Self::DuplicateScope => "subject.protocol.roles.quire_assignment.applies_to_scope contains an ambiguous duplicate reference",
            Self::ScopeNotIncluded => "subject.protocol.roles.quire_assignment.applies_to_scope does not include selected_scope",
            Self::DuplicateDeclaration => "subject.protocol.roles contains an ambiguous duplicate RoleAssignment declaration",
            Self::DuplicateReference => "subject.protocol.roles contains an ambiguous duplicate RoleAssignment reference",
        }
    }
}
