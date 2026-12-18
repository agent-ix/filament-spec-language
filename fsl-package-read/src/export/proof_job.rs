// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_checked::model::capability::Capability;
use filament_contract_model::{CheckedNodeId, CheckedPackageV2, CheckedTraversalBudgetError};
use filament_semantic_value::{catalog::InternalFault, provenance::OccurrenceKey};
use fsl_package_base::obligation_identity::{ObligationIdentity, ObligationIdentityError};

use super::{EntryValues, ExportRefusal, ProviderBoundItem, RulePremise};

/// The shared checked inputs of a proof request, borrowed from its preparation.
pub struct ProofJob<'a> {
    package: &'a CheckedPackageV2,
    claim: &'a OccurrenceKey,
    kind: Capability,
    obligation: &'a ObligationIdentity,
    entries: &'a EntryValues,
    binding: Option<ProviderBoundItem<'a>>,
    constraint: Option<&'a OccurrenceKey>,
    premises: &'a [RulePremise],
    dependencies: &'a [&'a CheckedPackageV2],
    initial: &'a [InitialCase],
}

impl<'a> ProofJob<'a> {
    /// Borrow the original prepared inputs of one selected obligation.
    #[allow(
        clippy::too_many_arguments,
        reason = "the job borrows the existing prepared facts"
    )]
    pub fn new(
        package: &'a CheckedPackageV2,
        claim: &'a OccurrenceKey,
        kind: Capability,
        obligation: &'a ObligationIdentity,
        entries: &'a EntryValues,
        binding: Option<ProviderBoundItem<'a>>,
        constraint: Option<&'a OccurrenceKey>,
        premises: &'a [RulePremise],
        dependencies: &'a [&'a CheckedPackageV2],
        initial: &'a [InitialCase],
    ) -> Self {
        Self {
            package,
            claim,
            kind,
            obligation,
            entries,
            binding,
            constraint,
            premises,
            dependencies,
            initial,
        }
    }

    /// The checked package that owns the request.
    pub fn package(&self) -> &'a CheckedPackageV2 {
        self.package
    }
    /// The selected claim occurrence.
    pub fn claim(&self) -> &'a OccurrenceKey {
        self.claim
    }
    /// The routed capability.
    pub fn kind(&self) -> Capability {
        self.kind
    }
    /// The original checked obligation identity.
    pub fn obligation(&self) -> &'a ObligationIdentity {
        self.obligation
    }
    /// The checked values and operation groups.
    pub fn entries(&self) -> &'a EntryValues {
        self.entries
    }
    /// The checked abstraction bindings, when present.
    pub fn binding(&self) -> Option<ProviderBoundItem<'a>> {
        self.binding
    }
    /// The selected checked state-constraint occurrence, when present.
    pub fn constraint(&self) -> Option<&'a OccurrenceKey> {
        self.constraint
    }
    /// The checked rule-defined premises.
    pub fn premises(&self) -> &'a [RulePremise] {
        self.premises
    }
    /// The admitted dependency closure in dependency order.
    pub fn dependencies(&self) -> impl ExactSizeIterator<Item = &'a CheckedPackageV2> + 'a {
        self.dependencies.iter().copied()
    }
    /// The admitted initial cases of the selected invariant.
    pub fn initial(&self) -> &'a [InitialCase] {
        self.initial
    }
}

/// One finite initial state, with its optional selected context object.
pub struct InitialCase {
    /// The checked FR-181 context object identity.
    pub context_object: Option<serde_json::Value>,
    /// The checked FR-181 state.
    pub state: serde_json::Value,
}

/// Why the checked inputs of a proof job could not be prepared.
#[derive(Debug, thiserror::Error)]
pub enum ProofInputError {
    /// The original abstraction export refused.
    #[error("binding export refused: {0:?}")]
    Export(ExportRefusal),
    /// The obligation identity could not be constructed.
    #[error("obligation identity refused: {0}")]
    Identity(ObligationIdentityError),
    /// The selected slot has no exact declaration occurrence.
    #[error("missing declaration for {members:?} in {owner:?}")]
    MissingDeclaration {
        /// The checked owner of the missing declaration.
        owner: CheckedNodeId,
        /// The parameter or field path relative to that owner.
        members: Vec<String>,
    },
    /// An operation has no checked anchor.
    #[error("missing operation anchor for {0:?}")]
    MissingAnchor(CheckedNodeId),
    /// A preservation operation cannot be joined to its admitted binding and anchor.
    #[error("cannot join preservation operation {operation} in {package}")]
    PreservationOperation {
        /// The operation member's checked identity.
        operation: String,
        /// The document in which the join failed.
        package: String,
    },
    /// A checked declaration has no selected body.
    #[error("missing checked body for {0:?}")]
    MissingBody(CheckedNodeId),
    /// The checked input projection is unavailable.
    #[error("proof input projection unavailable for {0:?}")]
    ProjectionUnavailable(OccurrenceKey),
    /// The original funded traversal stopped.
    #[error("proof input traversal stopped: {0:?}")]
    Stopped(CheckedTraversalBudgetError),
    /// The checked input projection faulted.
    #[error("proof input projection faulted: {0:?}")]
    Fault(InternalFault),
}
