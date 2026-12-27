// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader-owned proof selections and authenticated local protocol targets.

use filament_contract_model::{
    CapabilityKind, CheckedNodeKind, CheckedPackageV2, CheckedSemanticNodeV2, CheckedTerm,
    ProtocolForm, RequirementItemRow,
};
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_foundation::RequestIndex;
use ix_trace_rs::implements;

pub use fsl_proof_ir::term::Occurrence;

/// The original checked requirement row and execution scope for a selected request position.
#[derive(Debug)]
pub struct ProofJob<'a> {
    original: Occurrence<'a>,
    requirement: &'a RequirementItemRow,
    request: RequestIndex,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
}

impl<'a> ProofJob<'a> {
    /// Borrow the selected requirement only after it joins the exact original
    /// package occurrence and requested capability.
    #[implements("FSpec-FR-840-AC-6")]
    pub fn select(
        package: &'a CheckedPackageV2,
        original: Occurrence<'a>,
        row: usize,
        capability: CapabilityKind,
        request: RequestIndex,
        owner: (&'a Bounds, &'a StorageBudget),
    ) -> Result<Self, ProofSelectionRefusal> {
        let (bounds, storage) = owner;
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if !core::ptr::eq(package, original.package()) {
            return Err(ProofSelectionRefusal::ForeignPackage);
        }
        let requirement = package
            .requirement_items()
            .get(row)
            .filter(|row| row.kind == capability)
            .filter(|row| &row.occurrence == original.site())
            .ok_or(ProofSelectionRefusal::WrongRequirement)?;
        let same_node = package
            .structural_key(&requirement.claim)
            .zip(package.structural_key(original.node()))
            .is_some_and(|(left, right)| core::ptr::eq(left, right));
        if !same_node {
            return Err(ProofSelectionRefusal::WrongRequirement);
        }
        Ok(Self {
            original,
            requirement,
            request,
            bounds,
            storage,
        })
    }

    /// The exact original claim occurrence and its owner.
    pub const fn original(&self) -> Occurrence<'a> {
        self.original
    }

    /// The reader-owned record, including the declared extent and checked facts.
    pub const fn requirement(&self) -> &'a RequirementItemRow {
        self.requirement
    }

    /// The original request's position.
    pub const fn request(&self) -> RequestIndex {
        self.request
    }

    /// The original caller's live execution and storage owners.
    pub const fn owner(&self) -> (&'a Bounds, &'a StorageBudget) {
        (self.bounds, self.storage)
    }

    /// Resolve this job's original occurrence as a protocol-reference carrier.
    pub fn protocol_target(&self) -> Result<ProtocolTarget<'a>, ProofSelectionRefusal> {
        ProtocolTarget::select(self.original.package(), self.original, self.bounds)
    }
}

/// A local protocol carrier and the exact node its admitted body selects.
#[derive(Debug)]
pub struct ProtocolTarget<'a> {
    carrier: Occurrence<'a>,
    target: &'a CheckedSemanticNodeV2,
}

impl<'a> ProtocolTarget<'a> {
    /// Project the local, already-admitted protocol edge at `/body/target`.
    #[implements("FSpec-FR-322-AC-66", "FSpec-FR-330-AC-4")]
    pub fn select(
        package: &'a CheckedPackageV2,
        carrier: Occurrence<'a>,
        bounds: &Bounds,
    ) -> Result<Self, ProofSelectionRefusal> {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if !core::ptr::eq(package, carrier.package()) {
            return Err(ProofSelectionRefusal::ForeignPackage);
        }
        if package.node_kind(carrier.node())
            != Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolReference))
        {
            return Err(ProofSelectionRefusal::WrongProtocolOccurrence);
        }
        let CheckedTerm::Reference { target } = &carrier.original().body else {
            return Err(ProofSelectionRefusal::MissingProtocolTarget);
        };
        for (node, kind) in package
            .resolved_graph()
            .nodes
            .iter()
            .zip(package.node_kinds())
        {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if &node.node_id != target {
                continue;
            }
            if !matches!(kind, CheckedNodeKind::Protocol(_))
                || node.semantic_type != carrier.original().semantic_type
            {
                return Err(ProofSelectionRefusal::IneligibleProtocolTarget);
            }
            return Ok(Self {
                carrier,
                target: node,
            });
        }
        Err(ProofSelectionRefusal::MissingProtocolTarget)
    }

    /// The original carrier occurrence, for source attribution.
    pub const fn carrier(&self) -> Occurrence<'a> {
        self.carrier
    }

    /// The local protocol node selected by the checked body.
    pub const fn target(&self) -> &'a CheckedSemanticNodeV2 {
        self.target
    }
}

/// A proof selection refused before any physical backend work.
#[derive(Debug, thiserror::Error)]
pub enum ProofSelectionRefusal {
    /// The selected occurrence belongs to a different admitted package.
    #[error("the selected occurrence belongs to a different admitted package")]
    ForeignPackage,
    /// This row does not select the supplied original claim and capability.
    #[error("the requirement row does not match the original occurrence and capability")]
    WrongRequirement,
    /// The original occurrence does not select a checked protocol carrier.
    #[error("the proof occurrence is not a protocol-reference carrier")]
    WrongProtocolOccurrence,
    /// The carrier has no admitted local target.
    #[error("the checked protocol reference has no local target at /body/target")]
    MissingProtocolTarget,
    /// The local target does not have the carrier's checked protocol type.
    #[error("the checked local protocol target is ineligible at /body/target")]
    IneligibleProtocolTarget,
    /// The caller's original owner stopped the selection.
    #[error("proof selection stopped: {0:?}")]
    Stopped(Stop),
}
