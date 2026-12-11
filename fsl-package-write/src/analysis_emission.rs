// SPDX-License-Identifier: AGPL-3.0-or-later
//! Writer-side construction of analysis emission identity metadata.

use std::collections::BTreeMap;

use crate::emit::{order_metadata, reserve_metadata_slot, UseProducerBudget};
use crate::wire_id::WireGraph;
use filament_contract_model::{
    CheckedNodeKind, CheckedNodeTag, CheckedOccurrenceRole, CheckedSemanticNodeV2, ClaimForm,
    NativeJoinChargeKind,
};
use filament_exact::{Cancel, NodeKey, Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package_base::{EmissionGraph, EmissionIdentity, EmitRefusal};
use fsl_semantics::check::SourceUseLocus;
use ix_trace_rs::implements;

struct Wrapper {
    key: NodeKey,
    holder: usize,
}

#[implements("FR-621-AC-31", "FR-277-AC-16")]
pub(crate) fn from_emitted_nodes(
    graph: WireGraph,
    unavailable: BTreeMap<NodeKey, EmitRefusal>,
    nodes: &[CheckedSemanticNodeV2],
    cancel: &Cancel,
    budget: &mut impl UseProducerBudget,
) -> Result<EmissionGraph, EmitRefusal> {
    let poll = || match cancel.poll().then(|| cancel.cause()).flatten() {
        Some(cause) => Err(fsl_package_base::EmitRefusal::Cancelled { cause }),
        None => Ok(()),
    };
    let mut wrappers = Vec::<Wrapper>::new();
    for (holder, node) in nodes.iter().enumerate() {
        let locus = SourceUseLocus::CanonicalNode(holder);
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        poll()?;
        if let Some(wrapper) = crate::read::source_read::emitted_hyper_wrapper(&graph, holder, node)
            .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?
        {
            reserve_metadata_slot(&mut wrappers, budget, locus)?;
            wrappers.push(Wrapper {
                key: wrapper,
                holder,
            });
        }
    }
    order_metadata(&mut wrappers, budget, &mut |left, right, budget| {
        budget.charge(
            NativeJoinChargeKind::Work,
            1,
            SourceUseLocus::CanonicalNode(left.holder),
        )?;
        Ok(left.key.cmp(&right.key))
    })?;
    let mut identities = Vec::<(OccurrenceKey, EmissionIdentity, usize)>::new();
    for (holder, node) in nodes.iter().enumerate() {
        let locus = SourceUseLocus::CanonicalNode(holder);
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        poll()?;
        let key = graph
            .keys()
            .get(holder)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        if is_wrapper(&wrappers, key, budget, locus)? {
            continue;
        }
        if CheckedNodeTag::from_wire(&node.node_tag)
            .and_then(|tag| CheckedNodeKind::decode(tag, &node.semantic_form))
            == Some(CheckedNodeKind::Claim(ClaimForm::StateGraph))
        {
            budget.charge(
                NativeJoinChargeKind::Work,
                node.occurrences.len() as u128,
                locus,
            )?;
        }
        let identity = if let Some(identity) =
            crate::read::source_read::emitted_clause_identity(&graph, holder, node)
                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?
        {
            Some(identity)
        } else if let Some(identity) =
            crate::read::source_read::emitted_state_graph_identity(&graph, holder, node)
                .map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?
        {
            Some(identity)
        } else {
            crate::read::source_read::emitted_hyper_identity(node)
        };
        let Some(identity) = identity else {
            continue;
        };
        for occurrence in &node.occurrences {
            budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
            if occurrence.role != CheckedOccurrenceRole::Claim {
                continue;
            }
            reserve_metadata_slot(&mut identities, budget, locus)?;
            let role = copy_role(occurrence.role.as_wire(), budget, locus)?;
            let occurrence = OccurrenceKey::new(
                key.clone(),
                Origin::new(Role::new(role), occurrence.ordinal),
            );
            identities.push((occurrence, identity.clone(), holder));
        }
    }
    order_metadata(&mut identities, budget, &mut |left, right, budget| {
        budget.charge(
            NativeJoinChargeKind::Work,
            1,
            SourceUseLocus::CanonicalNode(left.2),
        )?;
        Ok(left.0.cmp(&right.0))
    })?;
    for pair in identities.windows(2) {
        budget.charge(
            NativeJoinChargeKind::Work,
            1,
            SourceUseLocus::CanonicalNode(pair[1].2),
        )?;
        if pair[0].0 == pair[1].0 {
            return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
        }
    }
    Ok(fsl_package_base::internal::emission_graph_from_parts(
        graph,
        unavailable,
        identities,
    ))
}

#[implements("FR-621-AC-31", "FR-277-AC-16")]
fn is_wrapper(
    wrappers: &[Wrapper],
    key: &NodeKey,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<bool, EmitRefusal> {
    let (mut low, mut high) = (0, wrappers.len());
    while low < high {
        budget.charge(NativeJoinChargeKind::Work, 1, locus)?;
        let middle = low + (high - low) / 2;
        match wrappers[middle].key.cmp(key) {
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Greater => high = middle,
            std::cmp::Ordering::Equal => return Ok(true),
        }
    }
    Ok(false)
}

#[implements("FR-277-AC-16")]
fn copy_role(
    role: &str,
    budget: &mut impl UseProducerBudget,
    locus: SourceUseLocus,
) -> Result<String, EmitRefusal> {
    budget.text_copy(role, locus)?;
    let mut copied = String::new();
    copied.try_reserve_exact(role.len()).map_err(|_| {
        fsl_package_base::EmitRefusal::UseLocationAllocation {
            requested: role.len() as u128,
            locus,
        }
    })?;
    copied.push_str(role);
    Ok(copied)
}
