// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fact an operation-contract item lacks.

/// A fact an operation-contract or step-simulation item needs and the package does not give.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{}", self.fact())]
pub(crate) enum OperationContractFact {
    /// Relation model input owner.
    RelationModelInputOwner,
    /// Relation execution order.
    RelationExecutionOrder,
    /// Source-owned operation-contract record.
    SourceOwnedOperationContractRecord,
    /// Effective operation-contract owner.
    EffectiveOperationContractOwner,
    /// Generated refinement occurrence identity.
    GeneratedRefinementOccurrenceIdentity,
    /// Refinement model input owner.
    RefinementModelInputOwner,
    /// Generated refinement ordinal is outside its step family.
    GeneratedRefinementOrdinalIsOutsideItsStepFamily,
    /// Relation operation signature.
    RelationOperationSignature,
    /// Generated refinement extent.
    GeneratedRefinementExtent,
    /// Relation operation declaring type.
    RelationOperationDeclaringType,
    /// Abstraction bindings.
    AbstractionBindings,
    /// Admitted refinement view.
    AdmittedRefinementView,
    /// Admitted package refinement.
    AdmittedPackageRefinement,
    /// Generated refinement ordinal.
    GeneratedRefinementOrdinal,
    /// Relation operation-contract extent.
    RelationOperationContractExtent,
    /// External abstract owner.
    ExternalAbstractOwner,
    /// Abstract operation signature.
    AbstractOperationSignature,
    /// Simulation operation signature.
    SimulationOperationSignature,
    /// Abstract object type identity.
    AbstractObjectTypeIdentity,
    /// Concrete object type identity.
    ConcreteObjectTypeIdentity,
    /// Protocol step.
    ProtocolStep,
    /// Concrete operation anchor.
    ConcreteOperationAnchor,
    /// Selected operation declaration.
    SelectedOperationDeclaration,
    /// Selected object identity.
    SelectedObjectIdentity,
    /// Operation owner type identity.
    OperationOwnerTypeIdentity,
    /// Lifted type part.
    LiftedTypePart,
    /// Refinement declaration source.
    RefinementDeclarationSource,
    /// Simulation abstract object identity.
    SimulationAbstractObjectIdentity,
    /// Simulation concrete object identity.
    SimulationConcreteObjectIdentity,
    /// Simulation invariant context identity.
    SimulationInvariantContextIdentity,
    /// Simulation population identity.
    SimulationPopulationIdentity,
    /// Simulation projection node.
    SimulationProjectionNode,
    /// Simulation relationship end identity.
    SimulationRelationshipEndIdentity,
    /// Simulation projection children.
    SimulationProjectionChildren,
    /// Open argument map key.
    OpenArgumentMapKey,
    /// Simulation mapping projection.
    SimulationMappingProjection,
    /// Ambiguous simulation population.
    AmbiguousSimulationPopulation,
    /// Simulation clause projection.
    SimulationClauseProjection,
    /// Simulation operation type position.
    SimulationOperationTypePosition,
    /// Simulation operation type extent.
    SimulationOperationTypeExtent,
}

impl OperationContractFact {
    /// The missing fact's name.
    #[must_use]
    pub(crate) const fn fact(self) -> &'static str {
        match self {
            Self::RelationModelInputOwner => "relation model input owner",
            Self::RelationExecutionOrder => "relation execution order",
            Self::SourceOwnedOperationContractRecord => "source-owned operation-contract record",
            Self::EffectiveOperationContractOwner => "effective operation-contract owner",
            Self::GeneratedRefinementOccurrenceIdentity => {
                "generated refinement occurrence identity"
            }
            Self::RefinementModelInputOwner => "refinement model input owner",
            Self::GeneratedRefinementOrdinalIsOutsideItsStepFamily => {
                "generated refinement ordinal is outside its step family"
            }
            Self::RelationOperationSignature => "relation operation signature",
            Self::GeneratedRefinementExtent => "generated refinement extent",
            Self::RelationOperationDeclaringType => "relation operation declaring type",
            Self::AbstractionBindings => "abstraction bindings",
            Self::AdmittedRefinementView => "admitted refinement view",
            Self::AdmittedPackageRefinement => "admitted package refinement",
            Self::GeneratedRefinementOrdinal => "generated refinement ordinal",
            Self::RelationOperationContractExtent => "relation operation-contract extent",
            Self::ExternalAbstractOwner => "external abstract owner",
            Self::AbstractOperationSignature => "abstract operation signature",
            Self::SimulationOperationSignature => "simulation operation signature",
            Self::AbstractObjectTypeIdentity => "abstract object type identity",
            Self::ConcreteObjectTypeIdentity => "concrete object type identity",
            Self::ProtocolStep => "protocol step",
            Self::ConcreteOperationAnchor => "concrete operation anchor",
            Self::SelectedOperationDeclaration => "selected operation declaration",
            Self::SelectedObjectIdentity => "selected object identity",
            Self::OperationOwnerTypeIdentity => "operation owner type identity",
            Self::LiftedTypePart => "lifted type part",
            Self::RefinementDeclarationSource => "refinement declaration source",
            Self::SimulationAbstractObjectIdentity => "simulation abstract object identity",
            Self::SimulationConcreteObjectIdentity => "simulation concrete object identity",
            Self::SimulationInvariantContextIdentity => "simulation invariant context identity",
            Self::SimulationPopulationIdentity => "simulation population identity",
            Self::SimulationProjectionNode => "simulation projection node",
            Self::SimulationRelationshipEndIdentity => "simulation relationship end identity",
            Self::SimulationProjectionChildren => "simulation projection children",
            Self::OpenArgumentMapKey => "open argument map key",
            Self::SimulationMappingProjection => "simulation mapping projection",
            Self::AmbiguousSimulationPopulation => "ambiguous simulation population",
            Self::SimulationClauseProjection => "simulation clause projection",
            Self::SimulationOperationTypePosition => "simulation operation type position",
            Self::SimulationOperationTypeExtent => "simulation operation type extent",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::OperationContractFact as Fact;

    #[test]
    fn a_missing_relation_fact_keeps_its_note_text() {
        for (fact, note) in [
            (Fact::RelationModelInputOwner, "relation model input owner"),
            (Fact::AbstractionBindings, "abstraction bindings"),
            (Fact::RelationExecutionOrder, "relation execution order"),
            (
                Fact::SourceOwnedOperationContractRecord,
                "source-owned operation-contract record",
            ),
            (
                Fact::EffectiveOperationContractOwner,
                "effective operation-contract owner",
            ),
            (
                Fact::RelationOperationDeclaringType,
                "relation operation declaring type",
            ),
            (
                Fact::RelationOperationSignature,
                "relation operation signature",
            ),
            (
                Fact::RelationOperationContractExtent,
                "relation operation-contract extent",
            ),
        ] {
            assert_eq!(fact.fact(), note);
        }
    }
}
