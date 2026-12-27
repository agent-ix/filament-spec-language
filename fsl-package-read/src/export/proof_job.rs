// SPDX-License-Identifier: AGPL-3.0-or-later

use filament_contract_model::{
    compare_checked_node_ids, CapabilityKind, CheckedAbstractionFrame, CheckedAbstractionObject,
    CheckedNodeComparisonError, CheckedNodeId, CheckedNodeKind, CheckedNodeOwner,
    CheckedOccurrenceRole, CheckedPackageV2, CheckedTerm, ExactTypeProjection,
    ExactTypeProjectionBoundedError, NativeJoinLocus, NativeJoinLocusSource, RequirementItemRow,
    RequirementRecord, SelectedExactIdentities, StateClauseKind, StateForm, ValueValidityRecord,
};
use filament_exact::{Bounds, Stop, StorageBudget, StorageLease};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package_base::obligation_identity::{ObligationIdentity, ObligationIdentityError};
use fsl_package_base::wire_id::{try_structural_id_bounded, BoundedStructuralIdError};
use ix_trace_rs::implements;

mod contract_calls;
mod scope;

pub use contract_calls::{
    function_helper_name, ContractArtifact, ContractCallSite, ContractProof,
    ContractProofSelection, ContractSiteProperty,
};
mod kani_emission;
pub use kani_emission::{
    AdmittedKaniProperties, EmittedKaniProperties, EmittedKaniProperty, LinkedPropertyRole,
};

const LOCUS: NativeJoinLocus = NativeJoinLocus {
    source: NativeJoinLocusSource::Package,
    form: "proof-requirement",
};

fn read_node<'a>(
    package: &'a CheckedPackageV2,
    id: &CheckedNodeId,
    bounds: &Bounds,
) -> Result<Option<&'a filament_contract_model::CheckedSemanticNodeV2>, ProofSelectionRefusal> {
    bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
    let Some(key) = package.structural_key(id) else {
        return Ok(None);
    };
    for (candidate, node) in package
        .structural_keys()
        .iter()
        .zip(&package.resolved_graph().nodes)
    {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if std::ptr::eq(key, candidate.as_ref()) {
            return Ok(Some(node));
        }
    }
    Ok(None)
}

pub(super) fn source_node_position(
    package: &CheckedPackageV2,
    key: &filament_exact::NodeKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<usize, ProofSelectionRefusal> {
    let node = try_structural_id_bounded(key, bounds, storage).map_err(|error| match error {
        BoundedStructuralIdError::Stopped(stop) => ProofSelectionRefusal::Stopped(stop),
        BoundedStructuralIdError::Allocation(source) => ProofSelectionRefusal::Allocation(source),
    })?;
    let mut funding = crate::input_preparation::InputPreparation::new(bounds, storage, LOCUS);
    for (position, structural) in package.structural_keys().iter().enumerate() {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let order =
            compare_checked_node_ids(&node, structural, &mut funding, LOCUS).map_err(|error| {
                match error {
                    CheckedNodeComparisonError::Budget(stop) => {
                        ProofSelectionRefusal::Stopped(stop)
                    }
                    CheckedNodeComparisonError::Allocation { source, .. } => {
                        ProofSelectionRefusal::Allocation(source)
                    }
                }
            })?;
        if order.is_eq() {
            return Ok(position);
        }
    }
    Err(ProofSelectionRefusal::Binding)
}

/// The checked semantic target of one selected proof item.
#[derive(Debug)]
pub enum Target<'p> {
    /// Scalar validity including the retained application, guard, and bound.
    Value {
        /// The checked function that owns the selected expression.
        declaration: &'p CheckedNodeId,
        /// The scalar-operation record when the proof selects that form.
        record: Option<&'p ValueValidityRecord>,
    },
    /// Definedness of the selected precondition under its entry premises.
    Definedness(&'p CheckedTerm),
    /// A postcondition whose operation is named by the checked clause.
    Post {
        clause: &'p CheckedTerm,
        call: OperationBinding<'p>,
    },
    /// A frame whose operation is named by its retained requirement.
    Frame(OperationBinding<'p>),
    /// An invariant predicate on its checked model context.
    Invariant {
        /// The exact invariant predicate used for initialization and preservation.
        predicate: &'p CheckedTerm,
        /// The checked type whose state the predicate evaluates.
        context: &'p CheckedNodeId,
        /// Every operation that the original census names, in its order.
        members: InvariantMembers<'p>,
        /// The original selected unpointed constraint, if the request names one.
        constraint: Option<SelectedConstraint<'p>>,
    },
    /// An original FSL model, protocol, temporal or theorem target.
    Model(&'p RequirementItemRow),
}

/// The checked source site and predicate of an invariant's entry constraint.
#[derive(Debug)]
pub struct SelectedConstraint<'p> {
    node: &'p CheckedNodeId,
    predicate: &'p CheckedTerm,
    ordinal: u64,
}

impl<'p> SelectedConstraint<'p> {
    /// The original checked claim site.
    pub const fn node(&self) -> &'p CheckedNodeId {
        self.node
    }

    /// The ordinal of the original claim occurrence.
    pub const fn ordinal(&self) -> u64 {
        self.ordinal
    }

    /// The exact entry predicate, owned by the admitted package.
    pub const fn predicate(&self) -> &'p CheckedTerm {
        self.predicate
    }
}

/// The complete ordered preservation membership of an admitted invariant.
#[derive(Debug)]
pub struct InvariantMembers<'p> {
    operations: Vec<OperationBinding<'p>>,
    _storage: filament_exact::StorageLease,
}

impl<'p> InvariantMembers<'p> {
    /// Borrow the selected binding of every preservation member.
    pub fn operations(&self) -> &[OperationBinding<'p>] {
        &self.operations
    }
}

/// The admitted Rust binding of the exact operation selected by a call rule.
#[derive(Debug)]
pub struct OperationBinding<'p> {
    anchor: &'p CheckedNodeId,
    frame_node: &'p CheckedNodeId,
    frame: &'p CheckedAbstractionFrame,
    receiver: &'p CheckedAbstractionObject,
}

impl<'p> OperationBinding<'p> {
    /// The exact operation anchor in the original checked package.
    pub fn anchor(&self) -> &'p CheckedNodeId {
        self.anchor
    }

    /// The checked frame declaration of this operation.
    pub fn frame_node(&self) -> &'p CheckedNodeId {
        self.frame_node
    }

    /// The admitted frame's Rust function, argument and result mapping.
    pub fn frame(&self) -> &'p CheckedAbstractionFrame {
        self.frame
    }

    /// The receiver's Rust type and complete checked field mapping.
    pub fn receiver(&self) -> &'p CheckedAbstractionObject {
        self.receiver
    }
}

/// Original admitted inputs and their authenticated requirement selection.
#[derive(Debug)]
pub struct PreparedProof<'p> {
    package: &'p CheckedPackageV2,
    node: &'p CheckedNodeId,
    row: Option<&'p RequirementItemRow>,
    occurrence: &'p OccurrenceKey,
    obligation: ObligationIdentity,
    target: Target<'p>,
    selected_types: SelectedExactIdentities,
    operation_arguments: fsl_semantics::check::OperationArgumentSites,
    contracts: Vec<ContractProof<'p>>,
    _contract_storage: Option<StorageLease>,
}

/// A proof consumer borrows one projection from its preparation owner.
pub struct ProofJob<'a>(&'a PreparedProof<'a>);

/// One semantic member of the selected linked proof in original order.
#[derive(Clone, Copy, Debug)]
pub enum ProofMember<'a> {
    /// A value, definedness or initial-state member owes no Rust invocation.
    Inputs,
    /// This member owes the original checked operation invocation.
    Call(&'a OperationBinding<'a>),
    /// A callee proof required by a caller that uses a generated contract.
    Contract(&'a ContractProof<'a>),
}

/// The original identity authority of a checked proof input.
pub enum ProofSource<'a> {
    /// The strict read of the original source emission.
    Emitted(&'a fsl_package_base::Emission),
    /// The selected identity rows of a strict checked-package read.
    Admitted(Option<&'a crate::ReadIdentityRows>),
}

impl<'a> ProofSource<'a> {
    fn operation_arguments(&self) -> fsl_semantics::check::OperationArgumentSites {
        match self {
            Self::Admitted(_) => Default::default(),
            Self::Emitted(emission) => emission.operation_argument_occurrences().clone(),
        }
    }

    fn identity_rows(
        self,
        package: &CheckedPackageV2,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<std::borrow::Cow<'a, crate::ReadIdentityRows>>, ProofSelectionRefusal> {
        match self {
            Self::Admitted(rows) => Ok(rows.map(std::borrow::Cow::Borrowed)),
            Self::Emitted(emission) => crate::identity_rows(emission, package, bounds, storage)
                .map(|rows| Some(std::borrow::Cow::Owned(rows)))
                .map_err(|refusal| match refusal {
                    crate::IdentityFileRefusal::Stopped(stop) => {
                        ProofSelectionRefusal::Stopped(stop)
                    }
                    crate::IdentityFileRefusal::Rows(error) => error.into_stop().map_or(
                        ProofSelectionRefusal::SourceCensus,
                        ProofSelectionRefusal::Stopped,
                    ),
                    crate::IdentityFileRefusal::Native(error) => error.stop.map_or(
                        ProofSelectionRefusal::SourceCensus,
                        ProofSelectionRefusal::Stopped,
                    ),
                    _ => ProofSelectionRefusal::SourceCensus,
                }),
        }
    }
}

/// The package reader's receipt for the exact emitted restrictions of one obligation.
#[derive(Debug)]
pub struct AdmittedProofScope<'a> {
    obligation: ObligationIdentity,
    index: RequestIndex,
    backend: BackendId,
    kind: CapabilityKind,
    verus_function: Option<&'a [Box<str>]>,
    artifacts: Vec<AdmittedArtifact<'a>>,
    contract_proofs: &'a [ContractProof<'a>],
    scope: std::sync::Arc<ProofScope>,
    _artifacts_storage: Option<StorageLease>,
}

#[derive(Debug)]
struct AdmittedArtifact<'a> {
    path: &'a str,
    source: &'a str,
    contracts: &'a [ContractArtifact<'a>],
    kani: Option<std::sync::Arc<AdmittedKaniProperties<'a>>>,
}

/// The linked proof's exact ordered restrictions and their retained storage.
#[derive(Debug)]
pub struct ProofScope {
    rows: Vec<serde_json::Value>,
    _storage: Option<StorageLease>,
}

impl ProofScope {
    /// Borrow the ordered restriction rows.
    pub fn as_slice(&self) -> &[serde_json::Value] {
        &self.rows
    }
}

impl PartialEq for ProofScope {
    fn eq(&self, other: &Self) -> bool {
        self.rows == other.rows
    }
}

impl Eq for ProofScope {}

/// One member's restrictions, in the original checked proof order.
pub struct EmittedMemberScope<'a> {
    /// The original operation anchor, absent for an input-only member.
    pub anchor: Option<&'a CheckedNodeId>,
    /// The primary Rust artifact issued for this member.
    pub artifact: &'a str,
    /// The complete emitted source of that artifact.
    pub artifact_source: &'a str,
    /// Exact generated contracts shared by this harness and its linked members.
    pub contracts: &'a [ContractArtifact<'a>],
    /// Renderer-issued Kani properties, when issuing a proof for execution.
    pub kani: Option<EmittedKaniProperties<'a>>,
    /// The ranges and predicates actually assumed by this member.
    pub entries: &'a [serde_json::Value],
}

impl<'a> AdmittedProofScope<'a> {
    /// Borrow the original obligation that authorized these restrictions.
    pub const fn obligation(&self) -> &ObligationIdentity {
        &self.obligation
    }

    /// Read the original request index.
    pub const fn index(&self) -> RequestIndex {
        self.index
    }

    /// Borrow the backend admitted for that original item.
    pub const fn backend(&self) -> &BackendId {
        &self.backend
    }

    /// Read the original checked requirement kind.
    pub const fn kind(&self) -> CapabilityKind {
        self.kind
    }

    /// Test whether a reported Verus function is the original checked Rust binding.
    pub fn matches_verus_function(&self, reported: &[String]) -> bool {
        self.verus_function().is_some_and(|function| {
            function
                .iter()
                .map(|part| part.as_ref())
                .eq(reported.iter().map(String::as_str))
        })
    }

    /// Borrow the original checked function binding of a Verus member.
    pub const fn verus_function(&self) -> Option<&'a [Box<str>]> {
        self.verus_function
    }

    /// Borrow the ordered restrictions admitted at emission.
    pub fn scope(&self) -> &[serde_json::Value] {
        self.scope.as_slice()
    }

    /// Number of original members whose emission the package reader checked.
    pub const fn member_count(&self) -> usize {
        self.artifacts.len()
    }

    /// Read a member's admitted primary artifact in the original census order.
    pub fn member_artifact(&self, position: usize) -> Option<&'a str> {
        self.artifacts.get(position).map(|artifact| artifact.path)
    }

    /// Read the source originally emitted for this member.
    pub fn member_source(&self, position: usize) -> Option<&'a str> {
        self.artifacts.get(position).map(|artifact| artifact.source)
    }

    /// Borrow the generated contract artifacts this member actually uses.
    pub fn member_contracts(&self, position: usize) -> Option<&'a [ContractArtifact<'a>]> {
        self.artifacts
            .get(position)
            .map(|artifact| artifact.contracts)
    }

    /// Retain the admitted Kani sites with the single-use launch member.
    pub fn member_kani(
        &self,
        position: usize,
    ) -> Option<std::sync::Arc<AdmittedKaniProperties<'a>>> {
        self.artifacts.get(position)?.kani.clone()
    }

    /// Borrow the original checked caller and callee associations for this invocation.
    pub const fn contract_proofs(&self) -> &'a [ContractProof<'a>] {
        self.contract_proofs
    }

    /// Consume the receipt with its original request item and linked backend.
    pub fn into_parts(self) -> (RequestIndex, BackendId, std::sync::Arc<ProofScope>) {
        (self.index, self.backend, self.scope)
    }
}

#[cfg(feature = "test-support")]
impl<'a> AdmittedProofScope<'a> {
    /// Fixture receipt for controls on the linked result reader.
    #[doc(hidden)]
    pub fn for_reader_test(
        obligation: ObligationIdentity,
        index: RequestIndex,
        backend: BackendId,
        kind: CapabilityKind,
        verus_function: Option<&'a [Box<str>]>,
        artifacts: Vec<&'a str>,
        scope: Vec<serde_json::Value>,
    ) -> Self {
        Self {
            obligation,
            index,
            backend,
            kind,
            verus_function,
            artifacts: artifacts
                .into_iter()
                .map(|path| AdmittedArtifact {
                    path,
                    source: "fixture",
                    contracts: &[],
                    kani: None,
                })
                .collect(),
            contract_proofs: &[],
            scope: std::sync::Arc::new(ProofScope {
                rows: scope,
                _storage: None,
            }),
            _artifacts_storage: None,
        }
    }
}

impl<'a> ProofJob<'a> {
    /// The strict package that owns the checked target and dependency closure.
    pub fn package(&self) -> &'a CheckedPackageV2 {
        self.0.package
    }

    /// The claim node in the original admitted document.
    pub fn node(&self) -> &'a CheckedNodeId {
        self.0.node
    }

    /// The admitted requirement at the original occurrence.
    pub fn requirement(&self) -> Option<&'a RequirementItemRow> {
        self.0.row
    }

    /// The exact claim occurrence negotiated by the command.
    pub fn occurrence(&self) -> &'a OccurrenceKey {
        self.0.occurrence
    }

    /// The obligation identity derived from the original claim.
    pub fn obligation(&self) -> &'a ObligationIdentity {
        &self.0.obligation
    }

    /// The semantic target retained by this preparation.
    pub fn target(&self) -> &'a Target<'a> {
        &self.0.target
    }

    /// Count all required members of the original linked proof.
    pub fn member_count(&self) -> usize {
        self.base_member_count() + self.0.contracts.len()
    }

    fn base_member_count(&self) -> usize {
        match self.target() {
            Target::Value { .. }
            | Target::Definedness(_)
            | Target::Post { .. }
            | Target::Frame(_) => 1,
            Target::Invariant { members, .. } => 1 + members.operations().len(),
            Target::Model(_) => 0,
        }
    }

    /// Read the original member at this zero-based proof position.
    pub fn member(&self, position: usize) -> Option<ProofMember<'a>> {
        let base = self.base_member_count();
        if position >= base && !self.0.contracts.is_empty() {
            return self
                .0
                .contracts
                .get(position - base)
                .map(ProofMember::Contract);
        }
        match (self.target(), position) {
            (Target::Value { .. } | Target::Definedness(_) | Target::Invariant { .. }, 0) => {
                Some(ProofMember::Inputs)
            }
            (Target::Post { call, .. } | Target::Frame(call), 0) => Some(ProofMember::Call(call)),
            (Target::Invariant { members, .. }, position) => members
                .operations()
                .get(position - 1)
                .map(ProofMember::Call),
            (
                Target::Model(_)
                | Target::Value { .. }
                | Target::Definedness(_)
                | Target::Post { .. }
                | Target::Frame(_),
                _,
            ) => None,
        }
    }

    /// Borrow the checked parameter terms of an input-only value or definedness member.
    pub fn input_parameters(&self) -> Result<&'a [CheckedTerm], ProofSelectionRefusal> {
        match self.target() {
            Target::Value { declaration, .. } => {
                let function = self
                    .package()
                    .term(declaration)
                    .ok_or(ProofSelectionRefusal::Form)?;
                let (parameters, _) = crate::reader_protocol_projection::function_parts(function)
                    .ok_or(ProofSelectionRefusal::Form)?;
                Ok(parameters)
            }
            Target::Definedness(clause) => {
                scope::clause_entry(clause).map(|(parameters, _, _)| parameters)
            }
            Target::Invariant { .. } => Ok(&[]),
            Target::Post { .. } | Target::Frame(_) | Target::Model(_) => {
                Err(ProofSelectionRefusal::Form)
            }
        }
    }

    /// Read a scalar domain from this proof's admitted package.
    pub fn scalar_domain(
        &self,
        type_node: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<filament_exact::ValueType>, ProofSelectionRefusal> {
        let projection = self.type_projection(type_node, bounds, storage)?;
        match projection.value_type() {
            value @ (filament_exact::ValueType::Boolean | filament_exact::ValueType::Int(_)) => {
                value
                    .checked_copy(bounds, storage)
                    .map(Some)
                    .map_err(ProofSelectionRefusal::Stopped)
            }
            _ => Ok(None),
        }
    }

    /// Read a checked site's Exact value type using the selected package's identity witness.
    pub fn type_projection(
        &self,
        node: &CheckedNodeId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ExactTypeProjection, ProofSelectionRefusal> {
        self.package()
            .project_exact_type_bounded(node, &self.0.selected_types, bounds, storage)
            .map_err(|error| match error {
                ExactTypeProjectionBoundedError::Stopped(stop) => {
                    ProofSelectionRefusal::Stopped(stop)
                }
                ExactTypeProjectionBoundedError::Refused(error) => {
                    ProofSelectionRefusal::Type(Box::new(error))
                }
            })
    }

    /// Project the checked restrictions and original loci of an invocation member.
    /// The renderer can carry these loci into its emitted scope in member order.
    #[implements("FSpec-FR-331-AC-95")]
    pub fn member_scope(
        &self,
        position: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ProofScope, ProofSelectionRefusal> {
        if let Some(ProofMember::Contract(contract)) = self.member(position) {
            return contract.callee().member_scope(0, bounds, storage);
        }
        scope::project_member(
            self.package(),
            self.target(),
            &self.0.operation_arguments,
            position,
            bounds,
            storage,
        )
    }

    /// Authenticate every ordered member and the restrictions it recorded.
    pub fn admit_emitted_scope(
        &self,
        index: RequestIndex,
        backend: &BackendId,
        emitted: &[EmittedMemberScope<'a>],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<AdmittedProofScope<'a>, ProofSelectionRefusal> {
        let constrained = matches!(
            self.target(),
            Target::Invariant {
                constraint: Some(_),
                ..
            }
        );
        if !matches!(backend.as_str(), "kani" | "verus")
            || (constrained && backend.as_str() != "kani")
        {
            return Err(ProofSelectionRefusal::EmittedScope);
        }
        if emitted.is_empty() || emitted.len() != self.member_count() {
            return Err(ProofSelectionRefusal::EmittedScope);
        }
        let kind = self
            .requirement()
            .map_or(CapabilityKind::ValueValidity, |row| row.kind);
        let verus_function = match (backend.as_str(), kind, self.member(0)) {
            ("kani", CapabilityKind::ValueValidity | CapabilityKind::OperationContract, _) => None,
            ("verus", CapabilityKind::OperationContract, Some(ProofMember::Call(binding)))
                if emitted.len() == 1 =>
            {
                Some(binding.frame().function.as_slice())
            }
            _ => return Err(ProofSelectionRefusal::EmittedScope),
        };
        let (base, contracts) = emitted.split_at(self.base_member_count());
        let mut scope = scope::admit(
            self.package(),
            self.target(),
            &self.0.operation_arguments,
            base,
            bounds,
            storage,
        )?;
        for (contract, member) in self.0.contracts.iter().zip(contracts) {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if member.artifact != contract.proof_harness()
                || member.contracts != [contract.contract()]
            {
                return Err(ProofSelectionRefusal::EmittedScope);
            }
            let callee = contract.callee();
            let callee_scope = scope::admit(
                callee.package(),
                callee.target(),
                &callee.0.operation_arguments,
                std::slice::from_ref(member),
                bounds,
                storage,
            )?;
            scope::merge_contract_scope(&mut scope, callee_scope, bounds, storage)?;
        }
        if self.0.contracts.iter().any(|contract| {
            base.get(contract.caller_position())
                .is_none_or(|member| member.artifact != contract.caller_harness())
        }) {
            return Err(ProofSelectionRefusal::EmittedScope);
        }
        for (position, member) in base.iter().enumerate() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            let expected = self
                .0
                .contracts
                .iter()
                .filter(|contract| contract.caller_position() == position)
                .map(ContractProof::contract);
            if !expected.eq(member.contracts.iter().copied()) {
                return Err(ProofSelectionRefusal::EmittedScope);
            }
        }
        let artifact_bytes = emitted
            .len()
            .checked_mul(std::mem::size_of::<AdmittedArtifact<'_>>())
            .ok_or(ProofSelectionRefusal::EmittedScope)?;
        let artifacts_storage = storage
            .reserve(filament_exact::length_amount(artifact_bytes))
            .map_err(ProofSelectionRefusal::Stopped)?;
        let mut artifacts: Vec<AdmittedArtifact<'_>> = Vec::new();
        artifacts
            .try_reserve_exact(emitted.len())
            .map_err(ProofSelectionRefusal::Allocation)?;
        for (position, member) in emitted.iter().enumerate() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if member.artifact.is_empty()
                || member.artifact_source.is_empty()
                || artifacts
                    .iter()
                    .any(|artifact| artifact.path == member.artifact)
            {
                return Err(ProofSelectionRefusal::EmittedScope);
            }
            let kani = match member.kani {
                Some(properties) if backend.as_str() == "kani" => {
                    Some(AdmittedKaniProperties::admit(
                        member.artifact_source,
                        properties,
                        self.0.contracts.as_slice(),
                        position,
                        bounds,
                        storage,
                    )?)
                }
                Some(_) => return Err(ProofSelectionRefusal::EmittedScope),
                None => None,
            };
            artifacts.push(AdmittedArtifact {
                path: member.artifact,
                source: member.artifact_source,
                contracts: member.contracts,
                kani,
            });
        }
        Ok(AdmittedProofScope {
            obligation: self.obligation().clone(),
            index,
            backend: backend.clone(),
            kind,
            verus_function,
            artifacts,
            contract_proofs: &self.0.contracts,
            scope: std::sync::Arc::new(scope),
            _artifacts_storage: Some(artifacts_storage),
        })
    }
}

/// A proof selection that cannot be prepared from the admitted package.
#[derive(Debug, thiserror::Error)]
pub enum ProofSelectionRefusal {
    /// A selected abstracted call or its joint invocation lacks exact checked authority.
    #[error("the caller and selected contract proofs do not form a checked invocation")]
    ContractInvocation,
    /// The checked type projection refused at its authoritative node.
    #[error(transparent)]
    Type(#[from] Box<filament_contract_model::ExactTypeProjectionError>),
    /// The occurrence is absent, ambiguous, or belongs to a different role.
    #[error("the proof occurrence has no unique admitted requirement of the requested kind")]
    Requirement,
    /// The admitted requirement carries a different or unsupported form.
    #[error("the admitted requirement has no supported proof target")]
    Form,
    /// The selected operation does not carry a unique checked Rust binding.
    #[error("the selected proof operation has no unique checked frame and object binding")]
    Binding,
    /// The admitted operation census is unavailable for this invariant context.
    #[error("the invariant has no complete checked operation census: {0}")]
    Census(#[source] filament_contract_model::CheckedOperationReadBoundedError),
    /// The selected source operation census could not be read in full.
    #[error("the invariant has no complete selected source operation census")]
    SourceCensus,
    /// A restricted parameter has no original checked operation argument occurrence.
    #[error(
        "the checked operation has no original declaration occurrence for a restricted argument"
    )]
    ArgumentOccurrence,
    /// The rendered proof's ordered restrictions differ from this admitted target.
    #[error("the restrictions emitted for this proof differ from the admitted target")]
    EmittedScope,
    /// The checked obligation identity could not be formed.
    #[error("the checked proof identity could not be formed: {0}")]
    Identity(#[from] ObligationIdentityError),
    /// The caller's original funding or cancellation stopped the read.
    #[error("the checked proof read stopped: {0:?}")]
    Stopped(Stop),
    /// A caller-funded temporary allocation failed.
    #[error("proof identity preparation could not allocate: {0}")]
    Allocation(#[source] std::collections::TryReserveError),
}

impl<'p> PreparedProof<'p> {
    /// Select a requirement by the full structural occurrence and capability.
    /// The target and obligation derive from the admitted row.
    pub fn select(
        package: &'p CheckedPackageV2,
        occurrence: &'p OccurrenceKey,
        kind: CapabilityKind,
        identities: Option<&crate::ReadIdentityRows>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        Self::select_with_witnesses(
            package,
            occurrence,
            kind,
            ProofSource::Admitted(identities),
            bounds,
            storage,
        )
    }

    /// Select a proof of the strict read of the source emission. The source
    /// census materializes its witness only when a selected rule needs it.
    pub fn select_from_source(
        package: &'p CheckedPackageV2,
        emission: &fsl_package_base::Emission,
        occurrence: &'p OccurrenceKey,
        kind: CapabilityKind,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        Self::select_with_witnesses(
            package,
            occurrence,
            kind,
            ProofSource::Emitted(emission),
            bounds,
            storage,
        )
    }

    fn select_with_witnesses(
        package: &'p CheckedPackageV2,
        occurrence: &'p OccurrenceKey,
        kind: CapabilityKind,
        source: ProofSource<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        let node =
            try_structural_id_bounded(occurrence.node(), bounds, storage).map_err(|error| {
                match error {
                    BoundedStructuralIdError::Stopped(stop) => ProofSelectionRefusal::Stopped(stop),
                    BoundedStructuralIdError::Allocation(source) => {
                        ProofSelectionRefusal::Allocation(source)
                    }
                }
            })?;
        let mut funding = crate::input_preparation::InputPreparation::new(bounds, storage, LOCUS);
        let mut selected = None;
        for row in package.requirement_items() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if row.kind != kind
                || row.occurrence.role.as_wire() != occurrence.origin().role().as_str()
                || row.occurrence.ordinal != occurrence.origin().ordinal()
            {
                continue;
            }
            let structural = package
                .structural_key(&row.claim)
                .ok_or(ProofSelectionRefusal::Requirement)?;
            let order = compare_checked_node_ids(&node, structural, &mut funding, LOCUS).map_err(
                |error| match error {
                    CheckedNodeComparisonError::Budget(stop) => {
                        ProofSelectionRefusal::Stopped(stop)
                    }
                    CheckedNodeComparisonError::Allocation { source, .. } => {
                        ProofSelectionRefusal::Allocation(source)
                    }
                },
            )?;
            if order.is_eq() && selected.replace(row).is_some() {
                return Err(ProofSelectionRefusal::Requirement);
            }
        }
        let row = selected.ok_or(ProofSelectionRefusal::Requirement)?;
        let operation_arguments = source.operation_arguments();
        let identities = source.identity_rows(package, bounds, storage)?;
        let target = target(
            package,
            row,
            || {
                identities
                    .as_deref()
                    .map(std::borrow::Cow::Borrowed)
                    .ok_or(ProofSelectionRefusal::SourceCensus)
            },
            bounds,
            storage,
        )?;
        let selected_types = selected_types(package, identities.as_deref(), bounds, storage)?;
        let obligation = ObligationIdentity::from_claim_occurrence(occurrence)?;
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        Ok(Self {
            package,
            node: &row.claim,
            row: Some(row),
            occurrence,
            obligation,
            target,
            selected_types,
            operation_arguments,
            contracts: Vec::new(),
            _contract_storage: None,
        })
    }

    /// Prepare a pure Boolean function's clause from its checked owner and occurrence.
    pub fn select_boolean_function(
        package: &'p CheckedPackageV2,
        occurrence: &'p OccurrenceKey,
        name: &str,
        source: ProofSource<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        use crate::AnalysisView;
        use filament_contract_model::ScalarTypeForm;

        let view = crate::BarePackage::new(package);
        let function = view
            .value_function(name)
            .ok_or(ProofSelectionRefusal::Form)?;
        let declaration =
            read_node(package, &function.node, bounds)?.ok_or(ProofSelectionRefusal::Form)?;
        let body = view
            .value_function_clause(&function, bounds, storage)
            .map_err(ProofSelectionRefusal::Stopped)?
            .ok_or(ProofSelectionRefusal::Form)?;
        if !body
            .occurrences
            .iter()
            .any(|candidate| candidate == occurrence)
        {
            return Err(ProofSelectionRefusal::Requirement);
        }
        let Some((_, CheckedTerm::Reference { target: node })) =
            crate::reader_protocol_projection::function_parts(&declaration.body)
        else {
            return Err(ProofSelectionRefusal::Form);
        };
        let result_type = &read_node(package, node, bounds)?
            .ok_or(ProofSelectionRefusal::Form)?
            .semantic_type;
        if package.node_kind(result_type)
            != Some(CheckedNodeKind::ScalarType(ScalarTypeForm::Boolean))
        {
            return Err(ProofSelectionRefusal::Form);
        }
        let operation_arguments = source.operation_arguments();
        let identities = source.identity_rows(package, bounds, storage)?;
        let selected_types = selected_types(package, identities.as_deref(), bounds, storage)?;
        Ok(Self {
            package,
            node,
            row: None,
            occurrence,
            obligation: ObligationIdentity::from_claim_occurrence(occurrence)?,
            target: Target::Value {
                declaration: &declaration.node_id,
                record: None,
            },
            selected_types,
            operation_arguments,
            contracts: Vec::new(),
            _contract_storage: None,
        })
    }

    /// Lend the checked inputs for one synchronous proof phase.
    pub fn job(&self) -> ProofJob<'_> {
        ProofJob(self)
    }

    /// Join the admitted invariant to the exact selected current-state constraint.
    pub fn with_state_constraint(
        mut self,
        occurrence: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ProofSelectionRefusal> {
        let Target::Invariant {
            context,
            constraint,
            ..
        } = &mut self.target
        else {
            return Err(ProofSelectionRefusal::Form);
        };
        if constraint.is_some()
            || occurrence.origin().role().as_str() != CheckedOccurrenceRole::Claim.as_wire()
        {
            return Err(ProofSelectionRefusal::Requirement);
        }
        let node =
            try_structural_id_bounded(occurrence.node(), bounds, storage).map_err(|error| {
                match error {
                    BoundedStructuralIdError::Stopped(stop) => ProofSelectionRefusal::Stopped(stop),
                    BoundedStructuralIdError::Allocation(source) => {
                        ProofSelectionRefusal::Allocation(source)
                    }
                }
            })?;
        let mut selected = None;
        let mut funding = crate::input_preparation::InputPreparation::new(bounds, storage, LOCUS);
        for row in self.package.source_map() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if row.role != CheckedOccurrenceRole::Claim
                || row.ordinal != occurrence.origin().ordinal()
            {
                continue;
            }
            let Some(structural) = self.package.structural_key(&row.node_id) else {
                continue;
            };
            let order = compare_checked_node_ids(&node, structural, &mut funding, LOCUS).map_err(
                |error| match error {
                    CheckedNodeComparisonError::Budget(stop) => {
                        ProofSelectionRefusal::Stopped(stop)
                    }
                    CheckedNodeComparisonError::Allocation { source, .. } => {
                        ProofSelectionRefusal::Allocation(source)
                    }
                },
            )?;
            if order.is_eq() && selected.replace(&row.node_id).is_some() {
                return Err(ProofSelectionRefusal::Requirement);
            }
        }
        let selected = selected.ok_or(ProofSelectionRefusal::Requirement)?;
        let Some(
            predicate @ CheckedTerm::Application {
                operation,
                arguments,
                ..
            },
        ) = self.package.term(selected)
        else {
            return Err(ProofSelectionRefusal::Form);
        };
        if !matches!(
            operation.state_clause_kind(),
            Ok(Some(StateClauseKind::Constraint))
        ) || operation.execution_point().is_some()
            || !matches!(arguments.as_slice(), [_, CheckedTerm::Reference { target }, _] if target == *context)
        {
            return Err(ProofSelectionRefusal::Form);
        }
        *constraint = Some(SelectedConstraint {
            node: selected,
            predicate,
            ordinal: occurrence.origin().ordinal(),
        });
        Ok(self)
    }
}

fn selected_types(
    package: &CheckedPackageV2,
    identities: Option<&crate::ReadIdentityRows>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SelectedExactIdentities, ProofSelectionRefusal> {
    identities
        .map(|rows| rows.selected(package, bounds, storage))
        .transpose()
        .map(|selected| selected.unwrap_or_default())
        .map_err(|error| match error {
            crate::bare::IdentityJoinFailure::Rows(error) => error.into_stop().map_or(
                ProofSelectionRefusal::SourceCensus,
                ProofSelectionRefusal::Stopped,
            ),
            crate::bare::IdentityJoinFailure::Witness(_) => ProofSelectionRefusal::SourceCensus,
        })
}

fn target<'p, 'w>(
    package: &'p CheckedPackageV2,
    row: &'p RequirementItemRow,
    identities: impl FnOnce() -> Result<
        std::borrow::Cow<'w, crate::ReadIdentityRows>,
        ProofSelectionRefusal,
    >,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Target<'p>, ProofSelectionRefusal> {
    match row.kind {
        CapabilityKind::ValueValidity | CapabilityKind::OperationContract => {}
        CapabilityKind::FiniteReplay
        | CapabilityKind::TemporalSatisfaction
        | CapabilityKind::GlobalConformance
        | CapabilityKind::Monitorability
        | CapabilityKind::LocalProjection
        | CapabilityKind::Refinement
        | CapabilityKind::Realizability
        | CapabilityKind::Composition
        | CapabilityKind::ProbabilisticSatisfaction
        | CapabilityKind::Schedulability => {
            return Ok(Target::Model(row));
        }
    }
    let record = match row.record.as_ref() {
        Some(RequirementRecord::ValueValidity(record)) => {
            return Ok(Target::Value {
                declaration: &record.owner,
                record: Some(record),
            })
        }
        Some(RequirementRecord::OperationContract(record)) => record,
        None => return Err(ProofSelectionRefusal::Form),
    };
    let call = || {
        let anchor = record
            .operation
            .as_ref()
            .ok_or(ProofSelectionRefusal::Binding)?;
        operation_binding(package, anchor, bounds, storage)
    };
    if package.node_kind(&row.claim) == Some(CheckedNodeKind::State(StateForm::Frame)) {
        let binding = call()?;
        if !is_frame_occurrence(row) || binding.frame_node() != &row.claim {
            return Err(ProofSelectionRefusal::Binding);
        }
        return Ok(Target::Frame(binding));
    }
    let Some(term @ CheckedTerm::Application { operation, .. }) = package.term(&row.claim) else {
        return Ok(Target::Model(row));
    };
    match operation.state_clause_kind() {
        Ok(Some(StateClauseKind::Precondition)) => Ok(Target::Definedness(term)),
        Ok(Some(StateClauseKind::Postcondition)) => {
            let recorded = call()?;
            let (_, anchor, _) = scope::clause_entry(term)?;
            let selected = operation_binding(package, anchor, bounds, storage)?;
            if selected.frame_node() != recorded.frame_node()
                || !std::ptr::eq(selected.frame(), recorded.frame())
            {
                return Err(ProofSelectionRefusal::Binding);
            }
            Ok(Target::Post {
                clause: term,
                call: selected,
            })
        }
        Ok(Some(StateClauseKind::Invariant)) => {
            invariant_target(package, term, identities, bounds, storage)
        }
        Ok(Some(StateClauseKind::Constraint) | None) => Ok(Target::Model(row)),
        Err(_) => Err(ProofSelectionRefusal::Form),
    }
}

fn is_frame_occurrence(row: &RequirementItemRow) -> bool {
    matches!(
        row.occurrence.role,
        CheckedOccurrenceRole::Generated | CheckedOccurrenceRole::Anchor
    )
}

fn invariant_target<'p, 'w>(
    package: &'p CheckedPackageV2,
    predicate: &'p CheckedTerm,
    identities: impl FnOnce() -> Result<
        std::borrow::Cow<'w, crate::ReadIdentityRows>,
        ProofSelectionRefusal,
    >,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Target<'p>, ProofSelectionRefusal> {
    use filament_contract_model::CheckedOperationReadBoundedError;
    let CheckedTerm::Application { arguments, .. } = predicate else {
        return Err(ProofSelectionRefusal::Form);
    };
    let [_, CheckedTerm::Reference { target: context }, _] = arguments.as_slice() else {
        return Err(ProofSelectionRefusal::Form);
    };
    let node = read_node(package, context, bounds)?.ok_or(ProofSelectionRefusal::Form)?;
    if matches!(&node.owner, Some(CheckedNodeOwner::Source { .. })) {
        let identities = identities()?;
        return Ok(Target::Invariant {
            predicate,
            context,
            members: source_members(package, &identities, context, bounds, storage)?,
            constraint: None,
        });
    }
    let census = package
        .model_operations_bounded(context, bounds, storage)
        .map_err(|error| match error {
            CheckedOperationReadBoundedError::Stopped(stop) => ProofSelectionRefusal::Stopped(stop),
            error => ProofSelectionRefusal::Census(error),
        })?;
    let members = census.operations().iter().map(|operation| {
        let anchor = operation_anchor(
            package,
            operation.declaring_node_id(),
            operation.name(),
            bounds,
            storage,
        )?;
        operation_binding(package, anchor, bounds, storage)
    });
    Ok(Target::Invariant {
        predicate,
        context,
        members: retain_members(members, storage)?,
        constraint: None,
    })
}

fn source_members<'p>(
    package: &'p CheckedPackageV2,
    identities: &crate::ReadIdentityRows,
    context: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<InvariantMembers<'p>, ProofSelectionRefusal> {
    use filament_contract_model::{
        CheckedSourceOperationBoundedReadError, SelectedSourceOperationBoundedError,
    };

    let objects = identities
        .selected_source_objects(package, bounds, storage)
        .map_err(|error| {
            error.stop.map_or(
                ProofSelectionRefusal::SourceCensus,
                ProofSelectionRefusal::Stopped,
            )
        })?;
    let index = identities
        .selected_source_operations(package, bounds, storage)
        .map_err(|error| match error {
            SelectedSourceOperationBoundedError::Stopped(stop) => {
                ProofSelectionRefusal::Stopped(stop)
            }
            SelectedSourceOperationBoundedError::Refused(_) => ProofSelectionRefusal::SourceCensus,
        })?;
    let census = package
        .source_operations_bounded(&objects, &index, context, bounds, storage)
        .map_err(|error| match error {
            CheckedSourceOperationBoundedReadError::Stopped(stop) => {
                ProofSelectionRefusal::Stopped(stop)
            }
            CheckedSourceOperationBoundedReadError::Refused(_) => {
                ProofSelectionRefusal::SourceCensus
            }
        })?;
    let members = census.operations().iter().map(|operation| {
        let anchor = read_node(package, operation.anchor(), bounds)?
            .ok_or(ProofSelectionRefusal::Binding)?;
        let binding = operation_binding(package, &anchor.node_id, bounds, storage)?;
        if binding.frame().parameters.len() != operation.parameters().len()
            || binding.frame().result_view.is_some() != operation.has_result()
        {
            return Err(ProofSelectionRefusal::Binding);
        }
        Ok(binding)
    });
    retain_members(members, storage)
}

fn retain_members<'p>(
    members: impl ExactSizeIterator<Item = Result<OperationBinding<'p>, ProofSelectionRefusal>>,
    storage: &StorageBudget,
) -> Result<InvariantMembers<'p>, ProofSelectionRefusal> {
    let count = members.len();
    let bytes = (count as u64).saturating_mul(std::mem::size_of::<OperationBinding<'_>>() as u64);
    let held = storage
        .reserve(bytes)
        .map_err(ProofSelectionRefusal::Stopped)?;
    let mut operations = Vec::new();
    operations
        .try_reserve_exact(count)
        .map_err(ProofSelectionRefusal::Allocation)?;
    for member in members {
        operations.push(member?);
    }
    Ok(InvariantMembers {
        operations,
        _storage: held,
    })
}

fn operation_anchor<'p>(
    package: &'p CheckedPackageV2,
    declaring: &CheckedNodeId,
    operation: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<&'p CheckedNodeId, ProofSelectionRefusal> {
    let bare = crate::BarePackage::new(package);
    let mut frame_occurrence = None;
    let mut clause_anchor = None;
    let mut same_clause_anchor = true;
    let mut frame = None;
    for row in package.requirement_items() {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let Some(RequirementRecord::OperationContract(record)) = &row.record else {
            continue;
        };
        let Some(anchor) = &record.operation else {
            continue;
        };
        let observed = bare
            .operation_anchor_ref(anchor, bounds, storage)
            .map_err(ProofSelectionRefusal::Stopped)?;
        if observed != Some((declaring, operation)) {
            continue;
        }
        let selected_frame = operation_anchor_frame(package, anchor)?;
        if frame
            .replace(selected_frame)
            .is_some_and(|other| other != selected_frame)
        {
            return Err(ProofSelectionRefusal::Binding);
        }
        if package.node_kind(&row.claim) == Some(CheckedNodeKind::State(StateForm::Frame)) {
            if !is_frame_occurrence(row)
                || selected_frame != &row.claim
                || frame_occurrence
                    .replace(anchor)
                    .is_some_and(|other| other != anchor)
            {
                return Err(ProofSelectionRefusal::Binding);
            }
        } else {
            same_clause_anchor &= clause_anchor
                .replace(anchor)
                .is_none_or(|other| other == anchor);
        }
    }
    if let Some(anchor) = frame_occurrence.or(clause_anchor.filter(|_| same_clause_anchor)) {
        return Ok(anchor);
    }
    let mut point_free = None;
    let mut pointed = None;
    let mut multiple_points = false;
    for node in &package.resolved_graph().nodes {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let CheckedTerm::OperationAnchorBody(body) = &node.body else {
            continue;
        };
        let observed = bare
            .operation_anchor_ref(&node.node_id, bounds, storage)
            .map_err(ProofSelectionRefusal::Stopped)?;
        if observed != Some((declaring, operation)) {
            continue;
        }
        if body.execution_point.is_some() {
            multiple_points |= pointed.replace(&node.node_id).is_some();
        } else if point_free.replace(&node.node_id).is_some() {
            return Err(ProofSelectionRefusal::Binding);
        }
    }
    match (point_free, pointed, multiple_points) {
        (Some(anchor), _, _) | (None, Some(anchor), false) => Ok(anchor),
        _ => Err(ProofSelectionRefusal::Binding),
    }
}

fn operation_binding<'p>(
    package: &'p CheckedPackageV2,
    anchor: &'p CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<OperationBinding<'p>, ProofSelectionRefusal> {
    let (context, operation) = crate::BarePackage::new(package)
        .operation_anchor_ref(anchor, bounds, storage)
        .map_err(ProofSelectionRefusal::Stopped)?
        .ok_or(ProofSelectionRefusal::Binding)?;
    let frame_node = operation_anchor_frame(package, anchor)?;
    let mut frame = None;
    let mut receiver = None;
    for node in &package.resolved_graph().nodes {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let CheckedTerm::AbstractionRelation {
            frames, objects, ..
        } = &node.body
        else {
            continue;
        };
        for mapping in frames {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if &mapping.context == context
                && mapping.operation.as_ref() == operation
                && frame.replace(mapping).is_some()
            {
                return Err(ProofSelectionRefusal::Binding);
            }
        }
        for mapping in objects {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if &mapping.type_id == context && receiver.replace(mapping).is_some() {
                return Err(ProofSelectionRefusal::Binding);
            }
        }
    }
    Ok(OperationBinding {
        anchor,
        frame_node,
        frame: frame.ok_or(ProofSelectionRefusal::Binding)?,
        receiver: receiver.ok_or(ProofSelectionRefusal::Binding)?,
    })
}

fn operation_anchor_frame<'p>(
    package: &'p CheckedPackageV2,
    anchor: &CheckedNodeId,
) -> Result<&'p CheckedNodeId, ProofSelectionRefusal> {
    let Some(CheckedTerm::OperationAnchorBody(body)) = package.term(anchor) else {
        return Err(ProofSelectionRefusal::Binding);
    };
    let CheckedTerm::Binding { value, .. } = &body.members[2] else {
        return Err(ProofSelectionRefusal::Binding);
    };
    let CheckedTerm::Reference { target } = value.as_ref() else {
        return Err(ProofSelectionRefusal::Binding);
    };
    Ok(target)
}
