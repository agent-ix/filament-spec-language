// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read original authored declaration order from an admitted graph.

use filament_contract_model::CheckedNodeId;
use ix_trace_rs::implements;

/// The rank of `node`'s first `claim` occurrence among every `claim`
/// occurrence of the nodes of `form` in the same source, by the start of
/// their source-map regions: the node's declaration index in source order.
///
/// # Errors
/// The original declaration rank is outside the supported index range.
#[implements("FR-226-AC-13")]
pub(crate) fn declaration_index(
    package: &filament_contract_model::CheckedPackageV2,
    node: &CheckedNodeId,
    form: &str,
) -> Result<Option<usize>, crate::wire_id::WireGraphPreparationError> {
    declaration_index_using(package, node, form, None)
}

/// Rank the same original claim occurrences without copying their identities.
///
/// # Errors
/// The first original native comparison/work refusal or count overflow.
#[implements("FR-226-AC-13")]
#[implements("FR-940-AC-67")]
pub(crate) fn declaration_index_with(
    package: &filament_contract_model::CheckedPackageV2,
    node: &CheckedNodeId,
    form: &str,
    budget: &mut dyn filament_exact::IntegerDecimalBudget,
) -> Result<Option<usize>, crate::wire_id::WireGraphPreparationError> {
    declaration_index_using(package, node, form, Some(budget))
}

#[implements("FR-226-AC-13")]
#[implements("FR-940-AC-67")]
fn declaration_index_using(
    package: &filament_contract_model::CheckedPackageV2,
    node: &CheckedNodeId,
    form: &str,
    mut budget: Option<&mut dyn filament_exact::IntegerDecimalBudget>,
) -> Result<Option<usize>, crate::wire_id::WireGraphPreparationError> {
    use crate::wire_id::WireGraphPreparationError as Error;
    fn work(
        budget: &mut Option<&mut dyn filament_exact::IntegerDecimalBudget>,
        units: usize,
    ) -> Result<(), Error> {
        if let Some(budget) = budget.as_deref_mut() {
            budget
                .work(u64::try_from(units).map_err(|_| Error::SizeOverflow)?)
                .map_err(|_| Error::Denied)?;
        }
        Ok(())
    }
    fn same(
        budget: &mut Option<&mut dyn filament_exact::IntegerDecimalBudget>,
        left: &CheckedNodeId,
        right: &CheckedNodeId,
    ) -> Result<bool, Error> {
        match budget.as_deref_mut() {
            Some(budget) => Ok(crate::reader_protocol_projection::compare_node_ids(
                left, right, budget,
            )?
            .is_eq()),
            None => Ok(left == right),
        }
    }
    fn admitted_claim(
        package: &filament_contract_model::CheckedPackageV2,
        entry: &filament_contract_model::CheckedSourceMapEntry,
        form: &str,
        budget: &mut Option<&mut dyn filament_exact::IntegerDecimalBudget>,
    ) -> Result<bool, Error> {
        work(budget, 1)?;
        if entry.role != filament_contract_model::CheckedOccurrenceRole::Claim {
            return Ok(false);
        }
        let mut nodes = package.resolved_graph().nodes.iter();
        loop {
            work(budget, 1)?;
            let Some(candidate) = nodes.next() else {
                return Ok(false);
            };
            work(budget, form.len())?;
            work(budget, candidate.semantic_form.len())?;
            if candidate.semantic_form.as_ref() == form
                && same(budget, &candidate.node_id, &entry.node_id)?
            {
                return Ok(true);
            }
        }
    }
    let mut own: Option<&filament_contract_model::CheckedSourceRegion> = None;
    let mut claims = package.source_map().iter();
    loop {
        work(&mut budget, 1)?;
        let Some(entry) = claims.next() else {
            break;
        };
        if admitted_claim(package, entry, form, &mut budget)?
            && same(&mut budget, &entry.node_id, node)?
        {
            work(&mut budget, 1)?;
            if let Some(region) = entry.regions.first() {
                if own.is_none_or(|previous| region.start < previous.start) {
                    own = Some(region);
                }
            }
        }
    }
    let Some(own) = own else {
        return Ok(None);
    };
    let mut rank = 0usize;
    let mut claims = package.source_map().iter();
    loop {
        work(&mut budget, 1)?;
        let Some(entry) = claims.next() else {
            break;
        };
        if !admitted_claim(package, entry, form, &mut budget)? {
            continue;
        }
        work(&mut budget, 1)?;
        let Some(region) = entry.regions.first() else {
            continue;
        };
        work(&mut budget, region.source.authority.len())?;
        work(&mut budget, region.source.identity.len())?;
        work(&mut budget, own.source.authority.len())?;
        work(&mut budget, own.source.identity.len())?;
        if region.source == own.source && region.start < own.start {
            rank = rank.checked_add(1).ok_or(Error::SizeOverflow)?;
        }
    }
    Ok(Some(rank))
}
