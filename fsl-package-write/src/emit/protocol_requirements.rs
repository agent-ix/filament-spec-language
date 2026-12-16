// SPDX-License-Identifier: AGPL-3.0-or-later
//! The authored protocol requirement bindings kept by the checker.

use super::use_locations::{heap_order, reserve_slot, UseProducerBudget};
use super::{checked_occurrence, EmitRefusal, SourceCheckedGraph, UseEmissionBudget};
use filament_contract_model::{
    CheckedNodeId, CheckedPackageV2, NativeJoinChargeKind, ProtocolRequirementOccurrenceRow,
};
use filament_exact::NodeKey;
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};
use fsl_package_base::wire_id::{compare_node_ids_native, NativeWireGraphError};
use fsl_semantics::check::{protocol_site, ProtocolSite, SourceUseBudget, SourceUseLocus};
use ix_trace_rs::implements;
use std::collections::HashMap;

#[implements("FSpec-FR-464-AC-28", "FSpec-FR-464-AC-29", "FSpec-FR-464-AC-31")]
pub(super) fn rows(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    budget: &mut UseEmissionBudget,
) -> Result<Vec<ProtocolRequirementOccurrenceRow>, EmitRefusal> {
    let checked = graph.checked();
    let broken = || EmitRefusal::SourceMapInvariant;
    let mut rows = Vec::new();
    for (protocol, facts) in checked.protocols().iter().zip(graph.protocol_facts()) {
        if protocol.requirements().is_empty() {
            continue;
        }
        let locus = SourceUseLocus::OutputRow(rows.len());
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        let key = checked
            .protocol_node_keys(protocol.name())
            .and_then(|keys| keys.clause())
            .ok_or_else(broken)?;
        let protocol_id = emitted.get(key).ok_or_else(broken)?;
        let location = ExpressionLocation::root(ExpressionOwner::TypeDeclaration {
            name: protocol_site(protocol.name(), ProtocolSite::Declaration),
        });
        let mut declarations = checked
            .occurrences()
            .at(&location)
            .iter()
            .filter(|(node, origin)| node == key && origin.role().as_str() == "declaration");
        let (_, origin) = declarations.next().ok_or_else(broken)?;
        if declarations.next().is_some() {
            return Err(broken());
        }
        let owner = checked_occurrence(origin).ok_or_else(broken)?;
        for (index, requirement) in protocol.requirements().iter().enumerate() {
            let locus = SourceUseLocus::OutputRow(rows.len());
            budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
            let position = requirement.temporal();
            let temporal = checked
                .temporal_clauses()
                .get(position)
                .ok_or_else(broken)?;
            let required_temporal = emitted.get(temporal.identity()).ok_or_else(broken)?;
            let authored = facts.requirement_position(index).ok_or_else(broken)?;
            reserve_slot(&mut rows, budget, locus)?;
            budget.node_copy(protocol_id, locus)?;
            budget.node_copy(required_temporal, locus)?;
            rows.push(ProtocolRequirementOccurrenceRow {
                protocol: protocol_id.clone(),
                protocol_occurrence: owner.clone(),
                required_temporal: required_temporal.clone(),
                temporal_occurrence: checked_occurrence(temporal.claim()).ok_or_else(broken)?,
                requirement_position: u64::try_from(authored).map_err(|_| broken())?,
                temporal_declaration_position: u64::try_from(position).map_err(|_| broken())?,
            });
        }
    }
    order(&mut rows, budget)?;
    Ok(rows)
}

/// Preserve both legacy absence and admitted occurrence rows on re-emission.
#[implements("FSpec-FR-464-AC-30")]
pub(super) fn carried_rows(
    package: &CheckedPackageV2,
    budget: &mut UseEmissionBudget,
) -> Result<Option<Vec<ProtocolRequirementOccurrenceRow>>, EmitRefusal> {
    let Ok(mut bindings) = package.protocol_requirement_occurrences() else {
        return Ok(None);
    };
    let mut rows = Vec::new();
    for index in 0..bindings.len() {
        let locus = SourceUseLocus::OutputRow(index);
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        let binding = bindings
            .next()
            .expect("the admitted iterator has exact size");
        reserve_slot(&mut rows, budget, locus)?;
        budget.node_copy(&binding.row.protocol, locus)?;
        budget.node_copy(&binding.row.required_temporal, locus)?;
        rows.push(binding.row.clone());
    }
    Ok(Some(rows))
}

pub(super) fn order(
    rows: &mut [ProtocolRequirementOccurrenceRow],
    budget: &mut UseEmissionBudget,
) -> Result<(), EmitRefusal> {
    heap_order(rows, budget, &mut |left, right, budget| {
        let locus = SourceUseLocus::OutputRow(0);
        let order = compare(&left.protocol, &right.protocol, budget, locus)?;
        Ok(order.then_with(|| {
            (left.protocol_occurrence.ordinal, left.requirement_position).cmp(&(
                right.protocol_occurrence.ordinal,
                right.requirement_position,
            ))
        }))
    })
}

pub(super) fn rekey(
    rows: &mut [ProtocolRequirementOccurrenceRow],
    changes: &[(CheckedNodeId, CheckedNodeId)],
    budget: &mut UseEmissionBudget,
) -> Result<(), EmitRefusal> {
    for (index, row) in rows.iter_mut().enumerate() {
        let locus = SourceUseLocus::OutputRow(index);
        for id in [&mut row.protocol, &mut row.required_temporal] {
            for (old, new) in changes {
                if compare(id, old, budget, locus)?.is_eq() {
                    budget.node_copy(new, locus)?;
                    *id = new.clone();
                }
            }
        }
    }
    order(rows, budget)
}

fn compare(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    budget: &mut UseEmissionBudget,
    locus: SourceUseLocus,
) -> Result<std::cmp::Ordering, EmitRefusal> {
    budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
    budget
        .traversal(|native| compare_node_ids_native(left, right, native))
        .map_err(|error| match error {
            NativeWireGraphError::Funding(stop) => budget.traversal_refusal(stop, locus),
            NativeWireGraphError::NativeAllocation { requested, .. } => {
                EmitRefusal::UseLocationAllocation {
                    requested: requested as u128,
                    locus,
                }
            }
            _ => EmitRefusal::SourceMapInvariant,
        })
}
