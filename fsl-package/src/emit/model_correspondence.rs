// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-14: carry the admitted FR-081 effective declaration preimages
//! through the checked-package/v2 correspondence node.

use filament_contract_model::{
    CheckedModelCorrespondenceMember, CheckedOccurrence, CheckedOccurrenceRole,
    CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedSourceRegion, CheckedTerm,
};
use filament_exact::{EffectiveId, PathSegment};
use fsl_foundation::source::provenance::SourceRegion;
use fsl_semantics::check::wire_id::StructuralIds;
use fsl_semantics::check::CheckedGraph;
use fsl_semantics::model::key::EffectiveDeclarationPreimage;
use ix_trace_rs::implements;

use super::{
    checked_literal_json, node_id, push_scalar_type, source_artifact, EmitRefusal, OutputMeter,
    GRAPH_V2,
};

/// The positions of the two types in a body's literal-type table. `integer`
/// precedes `text` in encoded-NodeRef byte order, the order FSpec
/// FR-322-AC-553 requires.
const INTEGER_TYPE_REF: u32 = 0;
const TEXT_TYPE_REF: u32 = 1;

/// Append one model-correspondence node per `model_root` that has an admitted
/// effective view, in `model_roots` order. Aliases that select one package
/// share its root, so they share its node. The view of the unit's own `object`
/// declarations (FR-569 "The source model") is no model selection: it has no
/// root and no node. Any other view without a root is refused.
/// The body is a flat, ordered sequence of scalar values indexed into a
/// literal-type table. Its closed grammar is documented by `append_preimage`;
/// the strict reader rebuilds the original model preimage types without
/// encoding identities as strings.
///
/// A body holds one preimage per effective declaration, so it can be far larger
/// than the model it comes from: each preimage's members are charged to `meter`
/// as they are built (FR-264 Behavior 5), and an over-limit body is refused before
/// the rest of it exists.
#[implements("FR-264-AC-9", "FR-400-AC-14", "FSpec-FR-322-AC-553")]
pub(super) fn append(
    ids: &StructuralIds,
    graph: &CheckedGraph,
    regions: &impl Fn(&filament_semantic_value::location::ExpressionLocation) -> Option<SourceRegion>,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    meter: &mut OutputMeter,
) -> Result<(), EmitRefusal> {
    // The source model is selected under the empty alias.
    let views: Vec<_> = graph
        .selected_model_views()
        .iter()
        .filter(|(alias, _)| !alias.is_empty())
        .map(|(_, view)| view)
        .collect();
    if views.iter().any(|view| {
        !graph
            .model_roots()
            .any(|(selection, _)| selection == view.model_selection())
    }) {
        return Err(EmitRefusal::SourceMapInvariant);
    }
    let mut selected = Vec::new();
    for ((selection, _), location) in graph.model_roots().zip(graph.model_root_locations().iter()) {
        let Some(view) = views
            .iter()
            .find(|view| view.model_selection() == selection)
        else {
            continue;
        };
        let region = regions(location).ok_or(EmitRefusal::SourceMapInvariant)?;
        selected.push((selection.identity.as_str(), view, source_region(&region)));
    }
    let Some((_, _, first_region)) = selected.first() else {
        return Ok(());
    };
    let text_type = node_id(
        ids,
        fsl_semantics::check::builtin_text_type_key(graph.package_name()).map_err(encoding)?,
    );
    let integer_type = node_id(
        ids,
        fsl_semantics::check::builtin_integer_type_key(graph.package_name()).map_err(encoding)?,
    );
    push_scalar_type(nodes, source_map, &text_type, "text", first_region);
    push_scalar_type(nodes, source_map, &integer_type, "integer", first_region);

    for (identity, view, region) in selected {
        let mut members = Vec::new();
        push_integer(&mut members, view.declarations().len().to_string())?;
        meter.section(|section| {
            for entry in view.declarations() {
                let built = members.len();
                append_preimage(&mut members, &entry.to_entry().preimage)?;
                for member in &members[built..] {
                    section.push(&MemberRow(member))?;
                }
            }
            Ok(())
        })?;
        // Every table entry must be used: only a declaration preimage holds text.
        let mut literal_types = vec![integer_type.clone()];
        if !view.declarations().is_empty() {
            literal_types.push(text_type.clone());
        }
        let key = fsl_semantics::check::structural_node_key(
            graph.package_name(),
            vec![
                PathSegment::Text("correspondence".to_owned()),
                PathSegment::Text("model_correspondence".to_owned()),
                PathSegment::Text(identity.to_owned()),
            ],
            0,
        )
        .map_err(encoding)?;
        let id = node_id(ids, key);
        let occurrence = CheckedOccurrence {
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
        };
        source_map.push(CheckedSourceMapEntry {
            node_id: id.clone(),
            role: occurrence.role.clone(),
            ordinal: occurrence.ordinal,
            regions: vec![region],
        });
        nodes.push(CheckedSemanticNodeV2 {
            owner_model: None,
            check_mode: None,
            node_id: id.clone(),
            schema_version: GRAPH_V2.into(),
            node_tag: filament_contract_model::CheckedNodeTag::Correspondence
                .as_wire()
                .into(),
            semantic_form: "model_correspondence".into(),
            semantic_type: id,
            dependencies: Vec::new(),
            occurrences: vec![occurrence],
            recursion_group: None,
            declaration: None,
            owner: None,
            body: CheckedTerm::ModelCorrespondence {
                literal_types,
                members,
            },
        });
    }
    Ok(())
}

fn source_region(region: &SourceRegion) -> CheckedSourceRegion {
    CheckedSourceRegion {
        source: source_artifact(region.source()),
        start: region.start(),
        end: region.end(),
    }
}

/// `preimage := optional_effective_id, declaration_key, fact_count, facts`;
/// each key is two text literals (package then node), each fact is ordinal,
/// rule, input_count, input keys, and optional parent effective ID. An
/// effective ID is owner-presence (`none`/`some`), recursively encoded owner,
/// then its original declaration key. Counts delimit every variable list.
fn append_preimage(
    members: &mut Vec<CheckedModelCorrespondenceMember>,
    preimage: &EffectiveDeclarationPreimage,
) -> Result<(), EmitRefusal> {
    append_optional_effective_id(members, preimage.owner_effective_type.as_ref())?;
    append_declaration(members, &preimage.original)?;
    push_integer(members, preimage.derivation.len().to_string())?;
    for fact in &preimage.derivation {
        push_integer(members, fact.ordinal.to_string())?;
        push_text(members, fact.rule.identity)?;
        push_integer(members, fact.inputs.len().to_string())?;
        for input in &fact.inputs {
            append_declaration(members, input)?;
        }
        append_optional_effective_id(members, fact.parent.as_ref())?;
    }
    Ok(())
}

fn append_optional_effective_id(
    members: &mut Vec<CheckedModelCorrespondenceMember>,
    identity: Option<&EffectiveId>,
) -> Result<(), EmitRefusal> {
    let mut chain = Vec::new();
    let mut current = identity.cloned();
    while let Some(value) = current {
        current = value.owner_effective_type().clone();
        chain.push(value);
    }
    if chain.is_empty() {
        push_text(members, "none")?;
    } else {
        for _ in &chain {
            push_text(members, "some")?;
        }
        push_text(members, "none")?;
        for value in chain.iter().rev() {
            append_original_pair(members, value.original().package(), value.original().node())?;
        }
    }
    Ok(())
}

fn append_declaration(
    members: &mut Vec<CheckedModelCorrespondenceMember>,
    declaration: &filament_checked::key::DeclarationKey,
) -> Result<(), EmitRefusal> {
    append_original_pair(
        members,
        declaration.package.as_str(),
        declaration.node.as_str(),
    )
}

fn append_original_pair(
    members: &mut Vec<CheckedModelCorrespondenceMember>,
    package: &str,
    node: &str,
) -> Result<(), EmitRefusal> {
    push_text(members, package)?;
    push_text(members, node)
}

fn push_text(
    members: &mut Vec<CheckedModelCorrespondenceMember>,
    value: &str,
) -> Result<(), EmitRefusal> {
    push_member(members, TEXT_TYPE_REF, value)
}

fn push_integer(
    members: &mut Vec<CheckedModelCorrespondenceMember>,
    value: String,
) -> Result<(), EmitRefusal> {
    push_member(members, INTEGER_TYPE_REF, &value)
}

fn push_member(
    members: &mut Vec<CheckedModelCorrespondenceMember>,
    type_ref: u32,
    value: &str,
) -> Result<(), EmitRefusal> {
    members.push(CheckedModelCorrespondenceMember {
        type_ref,
        value: checked_literal_json(&value)?,
    });
    Ok(())
}

/// One member's canonical bytes, as the body's encoder writes them, for the
/// output meter: IR declares no `Encode` for a member alone.
struct MemberRow<'a>(&'a CheckedModelCorrespondenceMember);

impl quire_canonical::Encode for MemberRow<'_> {
    fn encode_into<S: quire_canonical::Sink + ?Sized>(
        &self,
        writer: &mut quire_canonical::Writer<'_, S>,
    ) -> Result<(), quire_canonical::Error> {
        writer.begin_object()?;
        writer.name("type_ref")?;
        writer.integer(i128::from(self.0.type_ref))?;
        writer.name("value")?;
        self.0.value.encode_into(writer)?;
        writer.end_object()?;
        Ok(())
    }
}

fn encoding(error: impl std::fmt::Display) -> EmitRefusal {
    EmitRefusal::Encoding {
        reason: error.to_string(),
    }
}
