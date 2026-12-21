// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reader-side plan-candidate rule applied to admitted package bytes.

use alloc::vec;
use filament_contract_model::NativeJoinBudget;
use filament_exact::Stop;
use filament_contract_model::{CheckedNodeId, CheckedPackageV2, CheckedTerm};

/// The source-plan binder is a plan record, never its object grammar.
/// Generic graph admission supplies identity and reference validity; this
/// FSL declaration rule checks the parameter's admitted type family.
#[ix_trace_rs::string_edge]
///
/// # Errors
/// The caller's stop, when its bounds, cancellation or storage owner stopped
/// the refusal's construction; a stop is no refusal of the package.
pub fn plan_candidate_refusal(
    package: &CheckedPackageV2,
    native: &filament_contract_model::NativeJoinBudget,
) -> Result<Option<filament_contract_model::CheckedPackageRefusal>, filament_exact::Stop> {
    plan_candidate_refusal_bounded(package, native.bounds(), native.storage())
}

/// The same plan-candidate rule under route-owned bounds and storage.
pub fn plan_candidate_refusal_bounded(
    package: &CheckedPackageV2,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<filament_contract_model::CheckedPackageRefusal>, filament_exact::Stop> {
    use filament_contract_model::{
        CheckedNodeKind as Kind, CheckedPackageRefusal, CheckedPackageRefusalCause as Cause,
        CheckedPackageRefusalCode as Code, CheckedPackageRefusalData,
        CheckedPackageRefusalLocation, ClaimForm, CompositeTypeForm, HybridForm, ModelForm,
        ValueForm,
    };
    bounds.poll()?;
    let nodes = &package.resolved_graph().nodes;
    let _lease = storage.reserve(
        u64::try_from(nodes.len())
            .unwrap_or(u64::MAX)
            .saturating_mul((2 * std::mem::size_of::<usize>()) as u64),
    )?;
    // Borrow the retained ids rather than cloning structural-key trees.
    let parameters: std::collections::BTreeMap<_, _> = nodes
        .iter()
        .filter(|node| package.node_kind(&node.node_id) == Some(Kind::Value(ValueForm::Parameter)))
        .map(|node| (&node.node_id, &node.semantic_type))
        .collect();
    for (position, node) in nodes.iter().enumerate() {
        bounds.poll()?;
        if package.node_kind(&node.node_id) != Some(Kind::Claim(ClaimForm::SynthesisRequest)) {
            continue;
        }
        let Some(grammar) = binding(&node.body, "grammar").and_then(reference) else {
            continue;
        };
        if !matches!(
            package.node_kind(grammar),
            Some(Kind::Model(ModelForm::ObjectType) | Kind::Hybrid(HybridForm::Model))
        ) {
            continue;
        }
        let CheckedTerm::Aggregate { members, .. } = &node.body else {
            continue;
        };
        let Some((at, candidate)) =
            members
                .iter()
                .enumerate()
                .find_map(|(at, member)| match member {
                    CheckedTerm::Binding { name, value, .. } if &**name == "candidate" => {
                        Some((at, &**value))
                    }
                    _ => None,
                })
        else {
            continue;
        };
        let candidate_type = reference(candidate).and_then(|id| parameters.get(id));
        if candidate_type.is_some_and(|ty| {
            package.node_kind(ty) == Some(Kind::CompositeType(CompositeTypeForm::Record))
        }) {
            continue;
        }
        let data = CheckedPackageRefusalData {
            code: Code::InvalidPackage,
            cause: Some(Cause::InvalidValue),
            loci: vec![CheckedPackageRefusalLocation {
                path: Some(candidate_binding_path(position, at)),
                source_region: None,
            }],
            locus: Some(node.node_id.clone()),
            contract_version: None,
            document_pointer: None,
            extension_detail: None,
            protocol_detail: None,
            type_argument_detail: None,
            selected_function_name: None,
            clause_occurrence: None,
        };
        return CheckedPackageRefusal::from_data(data, bounds, storage)
            .map(Some);
    }
    Ok(None)
}

/// Locate only a strict parameter-type refusal at the uniquely joined plan
/// candidate binding. The original refusal code, cause and node are retained.
///
/// # Errors
/// The caller's stop, when its bounds, cancellation or storage owner stopped
/// the location; a stop is no refusal of the package.
#[ix_trace_rs::string_edge]
pub fn locate_plan_candidate_refusal(
    bytes: &[u8],
    refusal: filament_contract_model::CheckedPackageRefusal,
    native: &NativeJoinBudget,
) -> Result<filament_contract_model::CheckedPackageRefusal, Stop> {
    locate_plan_candidate_refusal_bounded(bytes, refusal, native.bounds(), native.storage())
}

/// Locate a plan-candidate refusal under route-owned bounds and storage.
pub fn locate_plan_candidate_refusal_bounded(
    bytes: &[u8],
    refusal: filament_contract_model::CheckedPackageRefusal,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_contract_model::CheckedPackageRefusal, Stop> {
    use crate::wire_id::WireGraphError;
    use filament_contract_model::{
        CheckedPackageRefusalCause as Cause, CheckedPackageRefusalCode as Code,
    };
    if !matches!(
        refusal.code,
        Code::InvalidSemanticGraph | Code::InvalidPackage
    ) || !matches!(refusal.cause, None | Some(Cause::InvalidValue))
    {
        return Ok(refusal);
    }
    let Some(primary) = refusal.loci.first() else {
        return Ok(refusal);
    };
    let Some(path) = primary.path.as_ref() else {
        return Ok(refusal);
    };
    let Some(position) = path
        .as_str()
        .strip_prefix("/semantic_graph/nodes/")
        .and_then(|path| path.strip_suffix("/semantic_type"))
        .and_then(|position| position.parse::<usize>().ok())
    else {
        return Ok(refusal);
    };
    let parse_bytes = u64::try_from(bytes.len())
        .unwrap_or(u64::MAX)
        .checked_mul(4)
        .ok_or_else(|| filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::Exact(u64::MAX),
        }))?;
    let _parse_lease = storage.reserve(parse_bytes)?;
    let Ok(mut wire) = serde_json::from_slice::<serde_json::Value>(bytes) else {
        return Ok(refusal);
    };
    let graph = match crate::wire_id::WireGraph::of_package_value(
        &wire,
        bounds,
        storage,
    ) {
        Ok(graph) => graph,
        Err(error) => return stop_or(error, refusal),
    };
    let Some(locus) = refusal.locus.as_ref() else {
        return Ok(refusal);
    };
    let locus = match graph.key(locus, bounds, storage) {
        Ok(locus) => locus,
        Err(error) => return stop_or(WireGraphError::from(error), refusal),
    };
    if graph.keys().get(position) != Some(&locus) {
        return Ok(refusal);
    }
    if let Err(error) = crate::wire_id::resolve_operand_slots_bounded(&mut wire, bounds, storage) {
        return match error {
            crate::wire_id::BoundedWireGraphError::Stop(stop) => Err(stop),
            crate::wire_id::BoundedWireGraphError::Graph(error) => stop_or(error, refusal),
        };
    }
    let Some(nodes) = wire["semantic_graph"]["nodes"].as_array() else {
        return Ok(refusal);
    };
    let Some(parameter) = nodes.get(position).filter(|node| {
        reader_wire_kind(node)
            == Some(filament_contract_model::CheckedNodeKind::Value(
                filament_contract_model::ValueForm::Parameter,
            ))
    }) else {
        return Ok(refusal);
    };
    let mut joined = None;
    for (claim_at, claim) in nodes.iter().enumerate().filter(|(_, node)| {
        reader_wire_kind(node)
            == Some(filament_contract_model::CheckedNodeKind::Claim(
                filament_contract_model::ClaimForm::SynthesisRequest,
            ))
    }) {
        let Some(members) = claim["body"]["members"].as_array() else {
            continue;
        };
        let grammar = members
            .iter()
            .find(|member| member["term"] == "binding" && member["name"] == "grammar")
            .map(|member| &member["value"]);
        let Some(grammar) = grammar
            .filter(|value| value["term"] == "reference")
            .map(|value| &value["target"])
        else {
            continue;
        };
        if grammar != &parameter["semantic_type"] {
            continue;
        }
        let mut targets = nodes.iter().filter(|node| &node["node_id"] == grammar);
        let Some(target) = targets.next() else {
            continue;
        };
        if targets.next().is_some()
            || !target["node_tag"]
                .as_str()
                .zip(target["semantic_form"].as_str())
                .is_some_and(|(tag, form)| is_plan_grammar(tag, form))
        {
            continue;
        }
        for (at, member) in members
            .iter()
            .enumerate()
            .filter(|(_, member)| member["term"] == "binding" && member["name"] == "candidate")
        {
            if member["value"]["term"] == "reference"
                && member["value"]["target"] == parameter["node_id"]
            {
                if joined.is_some() {
                    return Ok(refusal);
                }
                joined = Some((claim_at, at));
            }
        }
    }
    let Some((claim_at, at)) = joined else {
        return Ok(refusal);
    };
    let mut loci = refusal.loci.clone();
    loci[0].path = Some(candidate_binding_path(claim_at, at));
    refusal.with_loci(loci, bounds, storage)
}

/// The caller's stop a wire-graph failure carries, which is the location's
/// outcome; any other failure only leaves the refusal unlocated.
fn stop_or(
    error: crate::wire_id::WireGraphError,
    refusal: filament_contract_model::CheckedPackageRefusal,
) -> Result<filament_contract_model::CheckedPackageRefusal, Stop> {
    use crate::wire_id::{
        StructuralKeyMaterializationError as Materialization, WireGraphError as Graph,
        WireGraphPreparationError as Preparation, WireIdError as Id,
    };
    match error {
        Graph::Materialization(
            Materialization::Stopped { stop, .. } | Materialization::Wire(Id::Stopped(stop)),
        )
        | Graph::Id(Id::Stopped(stop))
        | Graph::Preparation(Preparation::Stopped(stop)) => Err(stop),
        Graph::Cancelled(cause) => Err(Stop::Cancelled { cause }),
        _ => Ok(refusal),
    }
}

/// Decode a package node kind from its wire tag and form.
#[ix_trace_rs::string_edge]
fn reader_wire_kind(node: &serde_json::Value) -> Option<filament_contract_model::CheckedNodeKind> {
    filament_contract_model::CheckedNodeTag::from_wire(node["node_tag"].as_str()?).and_then(|tag| {
        filament_contract_model::CheckedNodeKind::decode(tag, node["semantic_form"].as_str()?)
    })
}

/// Whether a checked grammar node is an object type or hybrid model.
#[ix_trace_rs::implements("FR-1021-AC-3")]
fn is_plan_grammar(node_tag: &str, semantic_form: &str) -> bool {
    use filament_contract_model::{CheckedNodeKind, CheckedNodeTag, HybridForm, ModelForm};
    matches!(
        CheckedNodeTag::from_wire(node_tag)
            .and_then(|tag| CheckedNodeKind::decode(tag, semantic_form)),
        Some(
            CheckedNodeKind::Model(ModelForm::ObjectType)
                | CheckedNodeKind::Hybrid(HybridForm::Model)
        )
    )
}

fn candidate_binding_path(position: usize, at: usize) -> filament_contract_model::JsonPointer {
    filament_contract_model::JsonPointer::root()
        .key("semantic_graph")
        .key("nodes")
        .index(position)
        .key("body")
        .key("members")
        .index(at)
        .key("value")
}

/// Read a named binding from an admitted term.
pub fn binding<'a>(term: &'a CheckedTerm, name: &str) -> Option<&'a CheckedTerm> {
    let CheckedTerm::Aggregate { members, .. } = term else {
        return None;
    };
    members.iter().find_map(|member| match member {
        CheckedTerm::Binding {
            name: bound, value, ..
        } if &**bound == name => Some(&**value),
        _ => None,
    })
}

/// Read the structural target of an admitted reference term.
pub fn reference(term: &CheckedTerm) -> Option<&CheckedNodeId> {
    match term {
        CheckedTerm::Reference { target } => Some(target),
        _ => None,
    }
}
