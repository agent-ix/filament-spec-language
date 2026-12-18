// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_checked::model::capability::Capability;
use filament_contract_model::{CheckedNodeId, CheckedPackageV2, CheckedTraversalBudgetError};
use filament_semantic_value::{catalog::InternalFault, provenance::OccurrenceKey};
use fsl_package_base::obligation_identity::{ObligationIdentity, ObligationIdentityError};

use super::{EntryDeclarationRefusal, EntryValues, ExportRefusal, ProviderBoundItem, RulePremise};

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
    ) -> Result<Self, ProofJobRefusal> {
        validate_job_facts(
            package,
            claim,
            obligation,
            entries,
            binding,
            constraint,
            premises,
            dependencies,
            initial,
        )?;
        Ok(Self {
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
        })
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

fn validate_job_facts(
    package: &CheckedPackageV2,
    claim: &OccurrenceKey,
    obligation: &ObligationIdentity,
    entries: &EntryValues,
    binding: Option<ProviderBoundItem<'_>>,
    constraint: Option<&OccurrenceKey>,
    premises: &[RulePremise],
    dependencies: &[&CheckedPackageV2],
    initial: &[InitialCase],
) -> Result<(), ProofJobRefusal> {
    let expected = ObligationIdentity::from_claim_occurrence(claim)
        .map_err(|_| ProofJobRefusal::ObligationMismatch)?;
    if obligation != &expected {
        return Err(ProofJobRefusal::ObligationMismatch);
    }
    let mut expected_dependencies = Vec::new();
    let mut pending: Vec<_> = package
        .direct_dependencies()
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
        .collect();
    let mut seen = std::collections::BTreeSet::new();
    while let Some(dependency) = pending.pop() {
        let identity = std::ptr::from_ref(dependency) as usize;
        if !seen.insert(identity) {
            continue;
        }
        expected_dependencies.push(dependency);
        pending.extend(
            dependency
                .direct_dependencies()
                .collect::<Vec<_>>()
                .into_iter()
                .rev(),
        );
    }
    if dependencies.len() != expected_dependencies.len()
        || dependencies
            .iter()
            .zip(expected_dependencies.iter())
            .any(|(actual, expected)| !std::ptr::eq(*actual, *expected))
    {
        return Err(ProofJobRefusal::PackageMismatch);
    }

    let root = super::super::BarePackage::new(package);
    let claim_row = package.requirement_items().iter().any(|row| {
        root.node_key(&row.claim).as_ref() == Some(claim.node())
            && row.occurrence.role.as_wire() == claim.origin().role().as_str()
            && row.occurrence.ordinal == claim.origin().ordinal()
    });
    if !claim_row {
        let node_belongs = package
            .resolved_graph()
            .nodes
            .iter()
            .any(|node| root.node_key(&node.node_id).as_ref() == Some(claim.node()));
        return Err(if node_belongs {
            ProofJobRefusal::ClaimMismatch
        } else {
            ProofJobRefusal::PackageMismatch
        });
    }
    for value in entries.values().iter().chain(
        entries
            .preservation()
            .iter()
            .flat_map(|group| group.parameters()),
    ) {
        value
            .declaration(package)
            .map_err(ProofJobRefusal::EntryDeclaration)?;
    }
    if let Some(constraint) = constraint {
        if !admitted_occurrence(package, constraint) {
            return Err(ProofJobRefusal::PackageMismatch);
        }
    }
    if premises
        .iter()
        .any(|premise| !admitted_occurrence(package, &premise.occurrence))
    {
        return Err(ProofJobRefusal::PackageMismatch);
    }
    match binding {
        Some(ProviderBoundItem::Bound(bound)) if &bound.item != claim => {
            return Err(ProofJobRefusal::BindingMismatch);
        }
        Some(ProviderBoundItem::InvariantOperations(links))
            if !std::ptr::eq(links, entries.preservation()) =>
        {
            return Err(ProofJobRefusal::BindingMismatch);
        }
        Some(ProviderBoundItem::AdmittedOperationContract(admitted)) => {
            if !std::ptr::eq(admitted.package(), package)
                || root.node_key(&admitted.item().claim).as_ref() != Some(claim.node())
                || admitted.item().occurrence.role.as_wire() != claim.origin().role().as_str()
                || admitted.item().occurrence.ordinal != claim.origin().ordinal()
            {
                return Err(ProofJobRefusal::BindingMismatch);
            }
        }
        _ => {}
    }
    if !initial.is_empty() {
        let Some(ProviderBoundItem::InvariantOperations(links)) = binding else {
            return Err(ProofJobRefusal::InitialStateMismatch);
        };
        if links.is_empty()
            || initial.iter().any(|case| {
                case.owner_package != std::ptr::from_ref(package) as usize
                    || case.context != links[0].binding.context
                    || links
                        .iter()
                        .any(|link| link.binding.context != case.context)
            })
        {
            return Err(ProofJobRefusal::InitialStateMismatch);
        }
    }
    Ok(())
}

fn admitted_occurrence(package: &CheckedPackageV2, occurrence: &OccurrenceKey) -> bool {
    let mut pending = vec![package];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(package) = pending.pop() {
        let identity = std::ptr::from_ref(package) as usize;
        if !seen.insert(identity) {
            continue;
        }
        let view = super::super::BarePackage::new(package);
        if package.source_map().iter().any(|source| {
            view.node_key(&source.node_id).as_ref() == Some(occurrence.node())
                && source.role.as_wire() == occurrence.origin().role().as_str()
                && source.ordinal == occurrence.origin().ordinal()
        }) {
            return true;
        }
        pending.extend(package.direct_dependencies());
    }
    false
}

/// Why one borrowed proof-job handoff did not belong to its checked package.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProofJobRefusal {
    /// The dependency closure or one fact's declaration belongs elsewhere.
    #[error("proof-job facts do not belong to the admitted package")]
    PackageMismatch,
    /// The selected claim occurrence is not a requirement of the package.
    #[error("proof-job claim does not match an admitted requirement row")]
    ClaimMismatch,
    /// The obligation identity does not derive from the selected claim.
    #[error("proof-job obligation identity does not match its claim")]
    ObligationMismatch,
    /// An entry declaration does not resolve in the package or its dependencies.
    #[error("proof-job entry declaration is not admitted: {0}")]
    EntryDeclaration(EntryDeclarationRefusal),
    /// The binding belongs to another claim, package or entry projection.
    #[error("proof-job binding does not match its selected claim and package")]
    BindingMismatch,
    /// The initial cases were not prepared for this checked package and model.
    #[error("proof-job initial cases do not belong to the prepared package and model")]
    InitialStateMismatch,
}

/// One finite initial state, with its checked package/context provenance.
pub struct InitialCase {
    owner_package: usize,
    context: CheckedNodeId,
    /// The checked FR-181 context object identity.
    context_object: Option<serde_json::Value>,
    /// The checked FR-181 state.
    state: serde_json::Value,
}

impl InitialCase {
    /// Retain an initial state with the checked package and model context that prepared it.
    pub fn new(
        package: &CheckedPackageV2,
        context: &CheckedNodeId,
        context_object: Option<serde_json::Value>,
        state: serde_json::Value,
    ) -> Self {
        Self {
            owner_package: std::ptr::from_ref(package) as usize,
            context: context.clone(),
            context_object,
            state,
        }
    }

    /// The optional checked context object identity.
    pub fn context_object(&self) -> Option<&serde_json::Value> {
        self.context_object.as_ref()
    }

    /// The checked state record.
    pub fn state(&self) -> &serde_json::Value {
        &self.state
    }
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
    /// A checked declaration has no selected body.
    #[error("missing checked body for {0:?}")]
    MissingBody(CheckedNodeId),
    /// The admitted package could not join a source operation to its selected witness.
    #[error(transparent)]
    SourceOperation(filament_contract_model::SelectedOperationMemberError),
    /// The admitted package could not join source identity rows to the package.
    #[error(transparent)]
    IdentityRows(crate::IdentityFileRefusal),
    /// The admitted package could not join source-object rows to the package.
    #[error(transparent)]
    SourceObject(filament_contract_model::SelectedSourceObjectError),
    /// The admitted source operation could not provide its callable.
    #[error(transparent)]
    SourceCallable(filament_contract_model::CheckedCallableReadError),
    /// The complete source-operation signature census was unavailable.
    #[error(transparent)]
    SourceOperationCensus(filament_contract_model::CheckedSourceOperationReadError),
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
