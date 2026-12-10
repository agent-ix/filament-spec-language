// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-940: retain original model-relation and refinement requirement records.

use std::collections::HashMap;

use super::{checked_occurrence, EmitRefusal};
use filament_checked::model::capability::Capability;
use filament_contract_model::CheckedNodeId;
use filament_contract_model::{
    CapabilityKind, CheckedOccurrenceRole, DomainKey, DomainKind, RequirementExtent,
    RequirementItemRow,
};
use filament_exact::NodeKey;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::family::ClaimExtent;
use ix_trace_rs::implements;

#[implements("FR-531-AC-35")]
pub(super) fn rows(
    graph: &SourceCheckedGraph,
    emitted: &HashMap<NodeKey, CheckedNodeId>,
    emitted_refinements: &HashMap<OccurrenceKey, CheckedNodeId>,
) -> Result<Vec<RequirementItemRow>, EmitRefusal> {
    let mut rows = Vec::new();
    for relation in graph.checked().step_relations() {
        let occurrence = relation
            .occurrence()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        let claim = emitted
            .get(occurrence.node())
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        push_row(graph, occurrence, claim, &mut rows)?;
    }
    for facts in graph.refinement_facts() {
        let occurrence = facts
            .requirement_occurrence()
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        // Refinements use their FR-375 identity, while their requirement
        // occurrence remains the source key for the requirement record.
        let claim = emitted_refinements
            .get(occurrence)
            .ok_or(EmitRefusal::SourceMapInvariant)?;
        push_row(graph, occurrence, claim, &mut rows)?;
    }
    // These declaration IDs contain no operands; their structural order
    // is also their document-held order (FR-825).
    rows.sort_by(|left, right| {
        left.claim
            .cmp(&right.claim)
            .then(role_wire(&left.occurrence.role).cmp(role_wire(&right.occurrence.role)))
            .then(left.occurrence.ordinal.cmp(&right.occurrence.ordinal))
    });
    Ok(rows)
}

#[implements("FR-531-AC-35")]
fn push_row(
    graph: &SourceCheckedGraph,
    occurrence: &OccurrenceKey,
    claim: &CheckedNodeId,
    rows: &mut Vec<RequirementItemRow>,
) -> Result<(), EmitRefusal> {
    let record = graph
        .requirements()
        .get_kind(occurrence, Capability::TemporalSatisfaction)
        .ok_or(EmitRefusal::SourceMapInvariant)?;
    // The model obligation is precisely the declaration's infinite-trace
    // domain. Check the source record rather than inventing an extent.
    let ClaimExtent::Unbounded(domains) = record.requirements().extent() else {
        return Err(EmitRefusal::SourceMapInvariant);
    };
    if domains.len() != 1
        || !domains.iter().any(|(domain, kind)| {
            matches!(domain, filament_semantic_value::bound::DomainKey::Node { node, path }
            if node == occurrence.node() && path.is_empty())
                && kind == fsl_foundation::bound::DomainKind::InfiniteTrace
        })
    {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    rows.push(RequirementItemRow {
        claim: claim.clone(),
        occurrence: checked_occurrence(occurrence.origin())
            .ok_or(EmitRefusal::SourceMapInvariant)?,
        kind: CapabilityKind::TemporalSatisfaction,
        extent: RequirementExtent::Unbounded(vec![(
            DomainKey::Node {
                node: claim.clone(),
                path: Vec::new(),
            },
            DomainKind::InfiniteTrace,
        )]),
        record: None,
    });
    Ok(())
}

fn role_wire(role: &CheckedOccurrenceRole) -> &'static str {
    match role {
        CheckedOccurrenceRole::Declaration => "declaration",
        CheckedOccurrenceRole::Type => "type",
        CheckedOccurrenceRole::Expression => "expression",
        CheckedOccurrenceRole::Anchor => "anchor",
        CheckedOccurrenceRole::Claim => "claim",
        CheckedOccurrenceRole::Generated => "generated",
    }
}
