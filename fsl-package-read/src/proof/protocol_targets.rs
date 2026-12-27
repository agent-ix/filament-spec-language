// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol carriers reachable through the original checked subject.

use filament_contract_model::{
    CheckedNodeId, CheckedNodeKind, CheckedOccurrenceRole, CheckedPackageV2, CheckedSemanticNodeV2,
    ProtocolForm,
};
use filament_exact::{Bounds, StorageBudget};
use fsl_foundation::{eval_storage::LeasedVec, exec::StorageOwner, Setting};
use ix_trace_rs::implements;

use super::{local_node, Occurrence, ProofJob, ProofSelectionRefusal, ProtocolTarget};

type Reached<'a> = (&'a CheckedPackageV2, &'a CheckedSemanticNodeV2);

impl<'a> ProofJob<'a> {
    /// Borrow the checked targets of reference carriers reached by the original proof subject.
    /// The carrier's own admitted package alone supplies its target.
    #[implements("FSpec-FR-322-AC-66", "FSpec-FR-330-AC-4")]
    pub fn protocol_targets(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<LeasedVec<ProtocolTarget<'a>>, ProofSelectionRefusal> {
        let owner = StorageOwner::new(storage.clone(), Setting::I2NativeJoinStorage.name());
        let mut targets = LeasedVec::new(&owner).map_err(ProofSelectionRefusal::Stopped)?;
        let mut reached: LeasedVec<Reached<'a>> =
            LeasedVec::new(&owner).map_err(ProofSelectionRefusal::Stopped)?;
        let mut pending: LeasedVec<Reached<'a>> =
            LeasedVec::new(&owner).map_err(ProofSelectionRefusal::Stopped)?;
        let original = self.original();
        pending
            .push((original.package(), original.original()))
            .map_err(ProofSelectionRefusal::Stopped)?;

        while let Some((package, node)) = pending.pop() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if reached
                .as_slice()
                .iter()
                .any(|&(owner, held)| std::ptr::eq(owner, package) && std::ptr::eq(held, node))
            {
                continue;
            }
            reached
                .push((package, node))
                .map_err(ProofSelectionRefusal::Stopped)?;
            if package.node_kind(&node.node_id)
                == Some(CheckedNodeKind::Protocol(ProtocolForm::ProtocolReference))
            {
                push_carriers(original, package, node, bounds, &mut targets)?;
                continue;
            }
            for key in node.dependencies.iter().rev() {
                bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
                if let Some(dependency) = reached_node(package, key, bounds, &owner)? {
                    pending
                        .push(dependency)
                        .map_err(ProofSelectionRefusal::Stopped)?;
                }
            }
        }
        Ok(targets)
    }
}

fn push_carriers<'p>(
    original: Occurrence<'p>,
    package: &'p CheckedPackageV2,
    node: &'p CheckedSemanticNodeV2,
    bounds: &Bounds,
    targets: &mut LeasedVec<ProtocolTarget<'p>>,
) -> Result<(), ProofSelectionRefusal> {
    let before = targets.as_slice().len();
    if std::ptr::eq(original.package(), package) && std::ptr::eq(original.original(), node) {
        return targets
            .push(ProtocolTarget::select(package, original, bounds)?)
            .map_err(ProofSelectionRefusal::Stopped);
    }
    let expressions = node
        .occurrences
        .iter()
        .filter(|site| site.role == CheckedOccurrenceRole::Expression);
    let unique = expressions.clone().take(2).count() == 1;
    for site in expressions {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let carrier = Occurrence::from_checked(package, &node.node_id, site)
            .ok_or(ProofSelectionRefusal::AmbiguousProtocolOccurrence)?;
        if unique || within_source(carrier, original, bounds)? {
            targets
                .push(ProtocolTarget::select(package, carrier, bounds)?)
                .map_err(ProofSelectionRefusal::Stopped)?;
        }
    }
    if targets.as_slice().len() == before {
        return Err(ProofSelectionRefusal::AmbiguousProtocolOccurrence);
    }
    Ok(())
}

/// Once the checked semantic edge is present, correlate its expression site
/// with the source span owned by the enclosing use.
pub(super) fn within_source(
    carrier: Occurrence<'_>,
    enclosing: Occurrence<'_>,
    bounds: &Bounds,
) -> Result<bool, ProofSelectionRefusal> {
    if !std::ptr::eq(carrier.package(), enclosing.package()) {
        return Ok(false);
    }
    let Some(use_site) = source_row(carrier, bounds)? else {
        return Ok(false);
    };
    let Some(enclosing) = source_row(enclosing, bounds)? else {
        return Ok(false);
    };
    for region in &use_site.regions {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        let mut contained = false;
        for owner in &enclosing.regions {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if owner.source == region.source
                && owner.start <= region.start
                && region.end <= owner.end
            {
                contained = true;
                break;
            }
        }
        if !contained {
            return Ok(false);
        }
    }
    Ok(!use_site.regions.is_empty())
}

fn source_row<'p>(
    occurrence: Occurrence<'p>,
    bounds: &Bounds,
) -> Result<Option<&'p filament_contract_model::CheckedSourceMapEntry>, ProofSelectionRefusal> {
    for row in occurrence.package().source_map() {
        bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
        if &row.node_id == occurrence.node()
            && row.role == occurrence.site().role
            && row.ordinal == occurrence.site().ordinal
        {
            return Ok(Some(row));
        }
    }
    Ok(None)
}

fn reached_node<'p>(
    package: &'p CheckedPackageV2,
    key: &CheckedNodeId,
    bounds: &Bounds,
    owner: &StorageOwner,
) -> Result<Option<Reached<'p>>, ProofSelectionRefusal> {
    if let Some(local) = local_node(package, key, bounds)? {
        return Ok(Some((package, local)));
    }
    if key.package.as_ref() == package.name() {
        return Ok(None);
    }
    let mut imports = LeasedVec::new(owner).map_err(ProofSelectionRefusal::Stopped)?;
    imports
        .push(package)
        .map_err(ProofSelectionRefusal::Stopped)?;
    while let Some(parent) = imports.pop() {
        for dependency in parent.direct_dependencies() {
            bounds.poll().map_err(ProofSelectionRefusal::Stopped)?;
            if dependency.name() == key.package.as_ref() {
                return local_node(dependency, key, bounds)
                    .map(|node| node.map(|node| (dependency, node)));
            }
            imports
                .push(dependency)
                .map_err(ProofSelectionRefusal::Stopped)?;
        }
    }
    Ok(None)
}
