// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-14: carry the admitted FR-081 effective declaration preimages
//! through the checked-package/v2 correspondence node.

use crate::wire_id::StructuralIds;
use filament_canonical::{CanonicalValue, Encode, Sink, Writer};
use filament_contract_model::{
    CheckedCompactModelCorrespondenceMember, CheckedNodeId, CheckedOccurrence,
    CheckedOccurrenceRole, CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedSourceRegion,
    CheckedTerm, LiteralKind,
};
use filament_exact::{Bounds, EffectiveId, Stop, StorageBudget};
use fsl_foundation::source::provenance::SourceRegion;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::view_declarations::DeclarationRef;
use ix_trace_rs::implements;

use super::{
    node_id, node_index::WrittenGraph, source_artifact, Admission, EmitRefusal, OutputSteps,
    GRAPH_V2,
};

/// Append one model-correspondence node per `model_root` that has an admitted
/// effective view, in `model_roots` order. Aliases that select one package
/// share its root, so they share its node. The view of the unit's own `object`
/// declarations (FR-569 "The source model") is no model selection: it has no
/// root and no node. Any other view without a root is refused.
/// The body is a flat, ordered sequence of scalar values indexed into a
/// canonical literal-type table. The strict reader rebuilds the original
/// model preimage types without encoding identities as strings.
///
/// A body holds one preimage per effective declaration, so it can be far larger
/// than the model it comes from: each preimage's terms are charged to `meter` as
/// they are built (FR-264 Behavior 5), and an over-limit body is refused before
/// the rest of it exists.
#[implements("FR-093-CON-2", "FR-264-AC-9", "FR-400-AC-14", "FSpec-FR-322-AC-553")]
pub(super) fn append<'a>(
    ids: &StructuralIds,
    graph: &'a SourceCheckedGraph,
    regions: &impl Fn(&filament_semantic_value::location::ExpressionLocation) -> Option<SourceRegion>,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    meter: &mut OutputSteps,
    admission: Admission<'_>,
) -> Result<
    Vec<(
        filament_exact::NodeKey,
        &'a fsl_semantics::model::normalize::EffectiveView,
    )>,
    EmitRefusal,
> {
    let Admission { bounds, storage } = admission;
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
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
    }
    let mut selected = Vec::new();
    for (index, ((selection, _), location)) in graph
        .model_roots()
        .zip(graph.model_root_locations().iter())
        .enumerate()
    {
        let Some(view) = views
            .iter()
            .find(|view| view.model_selection() == selection)
        else {
            continue;
        };
        let region = regions(location).ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        selected.push((index, *view, source_region(&region)));
    }
    let Some((_, _, first_region)) = selected.first() else {
        return Ok(Vec::new());
    };
    let text_type = node_id(
        ids,
        fsl_semantics::check::builtin_text_type_key(
            graph.checked().package_name(),
            bounds,
            storage,
        )?,
    );
    let integer_type = node_id(
        ids,
        fsl_semantics::check::builtin_integer_type_key(
            graph.checked().package_name(),
            bounds,
            storage,
        )?,
    );
    let mut written = WrittenGraph::new(nodes, source_map);
    written.push_scalar_type(&text_type, "text", first_region);
    written.push_scalar_type(&integer_type, "integer", first_region);

    let mut correspondence_nodes = Vec::with_capacity(selected.len());
    for (index, view, region) in selected {
        let mut literal_types = vec![integer_type.clone()];
        if !view.declarations().is_empty() {
            literal_types.push(text_type.clone());
        }
        meter.section(|section| {
            for type_id in &literal_types {
                section.push(type_id)?;
            }
            Ok(())
        })?;
        meter.section(|section| {
            visit_model_literals(view, admission, EmitRefusal::from, &mut |kind, value| {
                let type_ref = match kind {
                    LiteralKind::Integer => 0,
                    LiteralKind::Text => 1,
                    _ => return Err(fsl_package_base::EmitRefusal::SourceMapInvariant),
                };
                section.push(&CheckedCompactModelCorrespondenceMember { type_ref, value })
            })
        })?;
        let key = graph
            .model_correspondence_key(index)
            .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?
            .map_err(|stop| EmitRefusal::from(stop.clone()))?
            .clone();
        let id = node_id(ids, key.clone());
        let occurrence = CheckedOccurrence {
            role: CheckedOccurrenceRole::Generated,
            ordinal: 0,
        };
        source_map.push(CheckedSourceMapEntry {
            temporal_intervals: None,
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
                members: Vec::new(),
            },
        });
        correspondence_nodes.push((key, view));
    }
    Ok(correspondence_nodes)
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
fn visit_model_literals<E>(
    view: &fsl_semantics::model::normalize::EffectiveView,
    admission: Admission<'_>,
    stopped: impl Fn(Stop) -> E,
    visit: &mut impl FnMut(LiteralKind, &str) -> Result<(), E>,
) -> Result<(), E> {
    visit(LiteralKind::Integer, &view.declarations().len().to_string())?;
    for entry in view.declarations() {
        visit_preimage(entry, admission, &stopped, visit)?;
    }
    Ok(())
}

fn visit_preimage<E>(
    entry: DeclarationRef<'_>,
    admission: Admission<'_>,
    stopped: &impl Fn(Stop) -> E,
    visit: &mut impl FnMut(LiteralKind, &str) -> Result<(), E>,
) -> Result<(), E> {
    visit_optional_effective_id(entry.owner_effective_type().as_ref(), visit)?;
    visit_declaration(entry.original(), visit)?;
    let derivation = entry
        .derivation(admission.bounds, admission.storage)
        .map_err(stopped)?;
    visit(LiteralKind::Integer, &derivation.len().to_string())?;
    for fact in &derivation {
        visit(LiteralKind::Integer, &fact.ordinal.to_string())?;
        visit(LiteralKind::Text, fact.rule.identity)?;
        visit(LiteralKind::Integer, &fact.inputs.len().to_string())?;
        for input in &fact.inputs {
            visit_declaration(input, visit)?;
        }
        visit_optional_effective_id(fact.parent.as_ref(), visit)?;
    }
    Ok(())
}

fn visit_optional_effective_id<E>(
    identity: Option<&EffectiveId>,
    visit: &mut impl FnMut(LiteralKind, &str) -> Result<(), E>,
) -> Result<(), E> {
    let chain = identity.map_or(&[][..], EffectiveId::owner_chain);
    visit_chain(
        chain
            .iter()
            .map(|original| (original.package(), original.node())),
        visit,
    )
}

/// An effective ID's owner chain: one `some` per key, then `none`, then each
/// `(package, node)` key, the root type first. An empty chain is `none`.
fn visit_chain<'k, E>(
    chain: impl Iterator<Item = (&'k str, &'k str)> + Clone,
    visit: &mut impl FnMut(LiteralKind, &str) -> Result<(), E>,
) -> Result<(), E> {
    for _ in chain.clone() {
        visit(LiteralKind::Text, "some")?;
    }
    visit(LiteralKind::Text, "none")?;
    for (package, node) in chain {
        visit_original_pair(package, node, visit)?;
    }
    Ok(())
}

fn visit_declaration<E>(
    declaration: &filament_checked::key::DeclarationKey,
    visit: &mut impl FnMut(LiteralKind, &str) -> Result<(), E>,
) -> Result<(), E> {
    visit_original_pair(
        declaration.package.as_str(),
        declaration.node.as_str(),
        visit,
    )
}

fn visit_original_pair<E>(
    package: &str,
    node: &str,
    visit: &mut impl FnMut(LiteralKind, &str) -> Result<(), E>,
) -> Result<(), E> {
    visit(LiteralKind::Text, package)?;
    visit(LiteralKind::Text, node)
}

/// A typed node body borrowed until the canonical encoder reaches its row.
pub(super) struct StreamingBody<'a> {
    pub(super) term: &'a CheckedTerm,
    pub(super) view: Option<&'a fsl_semantics::model::normalize::EffectiveView>,
    pub(super) type_kinds: &'a std::collections::BTreeMap<CheckedNodeId, LiteralKind>,
    pub(super) admission: Admission<'a>,
    pub(super) refusal: &'a std::cell::OnceCell<EmitRefusal>,
}

impl Encode for StreamingBody<'_> {
    #[implements("FSpec-FR-322-AC-553", "NFR-141-AC-29")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        let body = prepare_body(self.term, self.view, self.type_kinds, self.admission).map_err(
            |refusal| {
                let _ = self.refusal.set(refusal);
                filament_canonical::Error::Internal {
                    invariant: "typed node body preparation failed",
                }
            },
        )?;
        let result = body.encode_into(writer);
        if let PreparedBody::Correspondence { stop, .. } = body {
            if let Some(stop) = stop.into_inner() {
                let _ = self.refusal.set(stop.into());
            }
        }
        result
    }
}

enum PreparedBody<'a> {
    /// The canonical bytes of a typed term. The bytes are a small part of
    /// the typed term's heap, and the encoder splices them without opening
    /// an object per nested term.
    Encoded(CanonicalValue),
    Correspondence {
        literal_types: Vec<CheckedNodeId>,
        type_refs: Vec<(LiteralKind, u32)>,
        view: &'a fsl_semantics::model::normalize::EffectiveView,
        bounds: Bounds,
        storage: StorageBudget,
        /// The kernel stop that ended the final encode, which the
        /// canonical error cannot carry.
        stop: std::cell::OnceCell<Stop>,
    },
}

#[implements("FSpec-FR-322-AC-553", "NFR-141-AC-29")]
fn prepare_body<'a>(
    term: &CheckedTerm,
    view: Option<&'a fsl_semantics::model::normalize::EffectiveView>,
    type_kinds: &std::collections::BTreeMap<CheckedNodeId, LiteralKind>,
    admission: Admission<'_>,
) -> Result<PreparedBody<'a>, EmitRefusal> {
    let Some(view) = view else {
        return if matches!(term, CheckedTerm::ModelCorrespondence { .. }) {
            Err(fsl_package_base::EmitRefusal::SourceMapInvariant)
        } else {
            canonical_term(term).map(PreparedBody::Encoded)
        };
    };
    let CheckedTerm::ModelCorrespondence { literal_types, .. } = term else {
        return Err(fsl_package_base::EmitRefusal::SourceMapInvariant);
    };
    let mut types = literal_types
        .iter()
        .map(|id| {
            let kind = type_kinds
                .get(id)
                .copied()
                .ok_or(fsl_package_base::EmitRefusal::SourceMapInvariant)?;
            let encoded =
                filament_canonical::to_vec(id, filament_canonical::Limits::new(u64::MAX))?;
            Ok((encoded, id.clone(), kind))
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    types.sort_by(|left, right| left.0.cmp(&right.0));
    let mut ordered_ids = Vec::with_capacity(types.len());
    let mut type_refs = Vec::with_capacity(types.len());
    for (index, (_, id, kind)) in types.into_iter().enumerate() {
        let type_ref =
            u32::try_from(index).map_err(|_| fsl_package_base::EmitRefusal::SourceMapInvariant)?;
        ordered_ids.push(id);
        type_refs.push((kind, type_ref));
    }
    Ok(PreparedBody::Correspondence {
        literal_types: ordered_ids,
        type_refs,
        view,
        bounds: admission.bounds.clone(),
        storage: admission.storage.clone(),
        stop: std::cell::OnceCell::new(),
    })
}

/// `term`'s canonical bytes. The final encoder applies the package ceiling
/// when it splices the bytes.
#[implements("NFR-141-AC-29")]
fn canonical_term(term: &CheckedTerm) -> Result<CanonicalValue, EmitRefusal> {
    let bytes = filament_canonical::to_vec(term, filament_canonical::Limits::new(u64::MAX))?;
    CanonicalValue::new(&bytes, u64::MAX).map_err(encoding)
}

impl Encode for PreparedBody<'_> {
    #[implements("FSpec-FR-322-AC-553")]
    fn encode_into<S: Sink + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        match self {
            Self::Encoded(term) => writer.canonical_value(term),
            Self::Correspondence {
                literal_types,
                type_refs,
                view,
                bounds,
                storage,
                stop,
            } => {
                writer.begin_object()?;
                writer.name("term")?;
                writer.string("model_correspondence")?;
                writer.name("literal_types")?;
                writer.begin_array()?;
                for type_id in literal_types {
                    type_id.encode_into(writer)?;
                }
                writer.end_array()?;
                writer.name("members")?;
                writer.begin_array()?;
                let stopped = |denial: Stop| {
                    let _first = stop.set(denial);
                    filament_canonical::Error::Internal {
                        invariant: "model correspondence derivation was stopped",
                    }
                };
                let admission = Admission { bounds, storage };
                visit_model_literals(view, admission, stopped, &mut |kind, value| {
                    let type_ref = type_refs
                        .iter()
                        .find_map(|(candidate, index)| (*candidate == kind).then_some(*index))
                        .ok_or(filament_canonical::Error::Internal {
                            invariant: "model correspondence literal type is absent from its table",
                        })?;
                    CheckedCompactModelCorrespondenceMember { type_ref, value }.encode_into(writer)
                })?;
                writer.end_array()?;
                writer.end_object()?;
                Ok(())
            }
        }
    }
}

fn encoding(error: impl std::fmt::Display) -> EmitRefusal {
    fsl_package_base::EmitRefusal::Encoding {
        reason: error.to_string(),
    }
}
