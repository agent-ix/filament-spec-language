// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-400-AC-14: carry the admitted FR-081 effective declaration preimages
//! through the checked-package/v2 correspondence node.

use filament_canonical::{CanonicalValue, Encode, Sink, Writer};
use filament_contract_model::{
    CheckedCompactModelCorrespondenceMember, CheckedNodeId, CheckedOccurrence,
    CheckedOccurrenceRole, CheckedSemanticNodeV2, CheckedSourceMapEntry, CheckedSourceRegion,
    CheckedTerm, LiteralKind,
};
use filament_exact::EffectiveId;
use fsl_foundation::source::provenance::SourceRegion;
use fsl_semantics::check::wire_id::StructuralIds;
use fsl_semantics::model::view_declarations::DeclarationRef;
use fsl_semantics::CheckedGraph;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use super::{node_id, push_scalar_type, source_artifact, EmitRefusal, OutputMeter, GRAPH_V2};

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
#[implements("FR-264-AC-9", "FR-400-AC-14", "FSpec-FR-322-AC-553")]
pub(super) fn append<'a>(
    ids: &StructuralIds,
    graph: &'a CheckedGraph,
    regions: &impl Fn(&filament_semantic_value::location::ExpressionLocation) -> Option<SourceRegion>,
    nodes: &mut Vec<CheckedSemanticNodeV2>,
    source_map: &mut Vec<CheckedSourceMapEntry>,
    meter: &mut OutputMeter,
) -> Result<
    Vec<(
        filament_exact::NodeKey,
        &'a fsl_semantics::model::normalize::EffectiveView,
    )>,
    EmitRefusal,
> {
    // The source model is selected under the empty alias.
    let views: Vec<_> = graph
        .selected_model_views()
        .iter()
        .filter(|(alias, _)| !alias.is_empty())
        .map(|(_, view)| view)
        .collect();
    let view_positions = first_model_view_positions(
        graph
            .model_roots()
            .map(|(selection, _)| selection.identity.as_str()),
        views
            .iter()
            .map(|view| view.model_selection().identity.as_str()),
    )?;
    let mut selected = Vec::new();
    for ((selection, _), location) in graph.model_roots().zip(graph.model_root_locations().iter()) {
        let Some(&position) = view_positions.get(selection.identity.as_str()) else {
            continue;
        };
        let view = views[position];
        let region = regions(location).ok_or(EmitRefusal::SourceMapInvariant)?;
        selected.push((selection.identity.as_str(), view, source_region(&region)));
    }
    let Some((_, _, first_region)) = selected.first() else {
        return Ok(Vec::new());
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

    let mut correspondence_nodes = Vec::with_capacity(selected.len());
    for (identity, view, region) in selected {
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
            visit_model_literals(view, &mut |kind, value| {
                let type_ref = match kind {
                    LiteralKind::Integer => 0,
                    LiteralKind::Text => 1,
                    _ => return Err(EmitRefusal::SourceMapInvariant),
                };
                section.push(&CheckedCompactModelCorrespondenceMember { type_ref, value })
            })
        })?;
        let key = fsl_semantics::check::node_path::model_correspondence_path(identity)
            .and_then(|path| {
                fsl_semantics::check::node_path::node_key(graph.package_name(), path, 0)
            })
            .map_err(encoding)?;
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

/// Selection equality is the admitted package identity alone. Keep each
/// identity's first view without changing the caller's root encounter order.
#[implements("FR-400-AC-14")]
fn first_model_view_positions<'a>(
    roots: impl Iterator<Item = &'a str>,
    views: impl Iterator<Item = &'a str>,
) -> Result<BTreeMap<&'a str, usize>, EmitRefusal> {
    let mut views = views.enumerate().peekable();
    let mut positions = BTreeMap::new();
    if views.peek().is_none() {
        return Ok(positions);
    }
    let roots: BTreeSet<_> = roots.collect();
    for (position, identity) in views {
        if !roots.contains(identity) {
            return Err(EmitRefusal::SourceMapInvariant);
        }
        positions.entry(identity).or_insert(position);
    }
    Ok(positions)
}

#[cfg(test)]
mod selection_tests {
    use super::{first_model_view_positions, EmitRefusal};
    use ix_trace_rs::trace;

    #[trace("FR-400-AC-14")]
    #[test]
    fn indexed_selection_preserves_first_views_root_duplicates_and_unused_paths() {
        struct Case {
            roots: &'static [&'static str],
            views: &'static [&'static str],
            expected: Result<&'static [Option<usize>], fsl_foundation::Code>,
        }
        let refused = Err(EmitRefusal::SourceMapInvariant.code());
        let cases = [
            Case {
                roots: &[],
                views: &[],
                expected: Ok(&[]),
            },
            Case {
                roots: &["unused"],
                views: &[],
                expected: Ok(&[None]),
            },
            Case {
                roots: &[],
                views: &["missing"],
                expected: refused,
            },
            Case {
                roots: &["a", "b"],
                views: &["b", "a"],
                expected: Ok(&[Some(1), Some(0)]),
            },
            Case {
                roots: &["b", "a", "b"],
                views: &["a", "b", "a"],
                expected: Ok(&[Some(1), Some(0), Some(1)]),
            },
            Case {
                roots: &["a", "b", "unused"],
                views: &["a", "a"],
                expected: Ok(&[Some(0), None, None]),
            },
            Case {
                roots: &["a"],
                views: &["a", "missing", "a"],
                expected: refused,
            },
        ];
        for Case {
            roots,
            views,
            expected,
        } in cases
        {
            let actual = first_model_view_positions(roots.iter().copied(), views.iter().copied())
                .map(|positions| {
                    roots
                        .iter()
                        .map(|root| positions.get(root).copied())
                        .collect::<Vec<_>>()
                });
            assert_eq!(actual.as_deref().map_err(|error| error.code()), expected);
        }
    }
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
    visit: &mut impl FnMut(LiteralKind, &str) -> Result<(), E>,
) -> Result<(), E> {
    visit(LiteralKind::Integer, &view.declarations().len().to_string())?;
    for entry in view.declarations() {
        visit_preimage(entry, visit)?;
    }
    Ok(())
}

fn visit_preimage<E>(
    entry: DeclarationRef<'_>,
    visit: &mut impl FnMut(LiteralKind, &str) -> Result<(), E>,
) -> Result<(), E> {
    visit_optional_effective_id(entry.owner_effective_type().as_ref(), visit)?;
    visit_declaration(entry.original(), visit)?;
    let derivation = entry.derivation();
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
    let mut chain = Vec::new();
    let mut current = identity.cloned();
    while let Some(value) = current {
        current = value.owner_effective_type().clone();
        chain.push(value);
    }
    if chain.is_empty() {
        visit(LiteralKind::Text, "none")?;
    } else {
        for _ in &chain {
            visit(LiteralKind::Text, "some")?;
        }
        visit(LiteralKind::Text, "none")?;
        for value in chain.iter().rev() {
            visit_original_pair(value.original().package(), value.original().node(), visit)?;
        }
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

/// A node body as the final encode holds it.
pub(super) enum StreamingBody<'a> {
    /// The canonical bytes of a typed term. The bytes are a small part of
    /// the typed term's heap, and the encoder splices them without opening
    /// an object per nested term.
    Encoded(CanonicalValue),
    Correspondence {
        literal_types: Vec<CheckedNodeId>,
        type_refs: Vec<(LiteralKind, u32)>,
        view: &'a fsl_semantics::model::normalize::EffectiveView,
    },
}

#[implements("FSpec-FR-322-AC-553", "NFR-141-AC-29")]
pub(super) fn streaming_body<'a>(
    term: CheckedTerm,
    view: Option<&'a fsl_semantics::model::normalize::EffectiveView>,
    type_kinds: &std::collections::BTreeMap<CheckedNodeId, LiteralKind>,
) -> Result<StreamingBody<'a>, EmitRefusal> {
    let Some(view) = view else {
        return if matches!(term, CheckedTerm::ModelCorrespondence { .. }) {
            Err(EmitRefusal::SourceMapInvariant)
        } else {
            canonical_term(term).map(StreamingBody::Encoded)
        };
    };
    let CheckedTerm::ModelCorrespondence { literal_types, .. } = term else {
        return Err(EmitRefusal::SourceMapInvariant);
    };
    let mut types = literal_types
        .into_iter()
        .map(|id| {
            let kind = type_kinds
                .get(&id)
                .copied()
                .ok_or(EmitRefusal::SourceMapInvariant)?;
            let encoded =
                filament_canonical::to_vec(&id, filament_canonical::Limits::new(u64::MAX))?;
            Ok((encoded, id, kind))
        })
        .collect::<Result<Vec<_>, EmitRefusal>>()?;
    types.sort_by(|left, right| left.0.cmp(&right.0));
    let mut ordered_ids = Vec::with_capacity(types.len());
    let mut type_refs = Vec::with_capacity(types.len());
    for (index, (_, id, kind)) in types.into_iter().enumerate() {
        let type_ref = u32::try_from(index).map_err(|_| EmitRefusal::SourceMapInvariant)?;
        ordered_ids.push(id);
        type_refs.push((kind, type_ref));
    }
    Ok(StreamingBody::Correspondence {
        literal_types: ordered_ids,
        type_refs,
        view,
    })
}

/// `term`'s canonical bytes, releasing the term. The package ceiling is the
/// final encode's, which counts these bytes where it splices them.
#[implements("NFR-141-AC-29")]
fn canonical_term(term: CheckedTerm) -> Result<CanonicalValue, EmitRefusal> {
    let bytes = filament_canonical::to_vec(&term, filament_canonical::Limits::new(u64::MAX))?;
    drop(term);
    CanonicalValue::new(&bytes, u64::MAX).map_err(encoding)
}

impl Encode for StreamingBody<'_> {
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
                visit_model_literals(view, &mut |kind, value| {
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
    EmitRefusal::Encoding {
        reason: error.to_string(),
    }
}
