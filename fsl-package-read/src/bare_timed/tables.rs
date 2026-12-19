// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original time-source provenance and native clock-place ordering.

use super::*;
use crate::{
    input_preparation::{InputPreparation, InputPreparationFailure},
    ClockDeclarations, TimedNodeMetadata,
};
use filament_contract_model::{
    CheckedNodeOwner, CheckedOccurrence, CheckedSemanticNodeV2, CheckedSourceMapEntry,
    CheckedSourceRegion, CheckedTerm,
};
use fsl_semantics::source::TimedModelDraft;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

#[cfg(test)]
mod tests;

type TimedPlaceTables = (
    Vec<filament_exact::NodeKey>,
    BTreeMap<CheckedNodeId, ClockId>,
    BTreeSet<CheckedNodeId>,
);

type TimedGraphIndexes = (BTreeMap<NodeKey, CheckedNodeId>, Vec<NodeKey>);

/// Index original graph identities and the clock places selected by a size term.
#[implements("FR-940-AC-67", "FR-940-AC-77")]
pub(super) fn graph_indexes(
    graph_nodes: &BTreeMap<&CheckedNodeId, &CheckedSemanticNodeV2>,
    keys: &fsl_package_base::wire_id::WireGraph,
    preparation: &mut InputPreparation<'_>,
    failure: impl Fn() -> BareTimedModelFailure,
) -> Result<TimedGraphIndexes, BareTimedModelFailure> {
    let mut graph_ids_by_key = std::collections::BTreeMap::new();
    let mut clock_size_places = Vec::new();
    for node in graph_nodes.values() {
        let key = keys
            .try_key_native(&node.node_id, preparation)
            .map_err(|_| {
                preparation
                    .first_stop()
                    .map(BareTimedModelFailure::Stopped)
                    .unwrap_or_else(&failure)
            })?;
        preparation
            .storage(
                1,
                std::mem::size_of::<(filament_exact::NodeKey, CheckedNodeId)>() as u128,
            )
            .map_err(BareTimedModelFailure::Stopped)?;
        graph_ids_by_key.insert(key, node.node_id.clone());
        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = &node.body
        else {
            continue;
        };
        if operation.identity() != Some("filament.op.collection.size") {
            continue;
        }
        let [CheckedTerm::Reference { target: operand }] = arguments.as_slice() else {
            continue;
        };
        let Some(CheckedTerm::Application {
            operation,
            arguments,
            ..
        }) = graph_nodes.get(operand).map(|operand| &operand.body)
        else {
            continue;
        };
        if operation.identity() != Some("filament.op.option.slots") {
            continue;
        }
        preparation
            .work(1)
            .map_err(BareTimedModelFailure::Stopped)?;
        let [CheckedTerm::Reference { target: template }, ..] = arguments.as_slice() else {
            return Err(failure());
        };
        let place = keys.try_key_native(template, preparation).map_err(|_| {
            preparation
                .first_stop()
                .map(BareTimedModelFailure::Stopped)
                .unwrap_or_else(&failure)
        })?;
        let bytes = std::mem::size_of::<NodeKey>();
        preparation
            .storage(1, bytes as u128)
            .map_err(BareTimedModelFailure::Stopped)?;
        clock_size_places.try_reserve_exact(1).map_err(|source| {
            let original = fsl_package_base::wire_id::NativeWireGraphError::Allocation(source);
            BareTimedModelFailure::SourceInput(Box::new(
                crate::input_preparation::InputPreparationFailure::from(original).into(),
            ))
        })?;
        clock_size_places.push(place);
    }
    Ok((graph_ids_by_key, clock_size_places))
}

pub(super) fn has_shared_expressions(
    occurrences: &[CheckedOccurrence],
    preparation: &mut InputPreparation<'_>,
) -> Result<bool, BareTimedModelFailure> {
    if occurrences.len() < 2 {
        return Ok(false);
    }
    let mut seen = false;
    for occurrence in occurrences {
        preparation
            .work(1)
            .map_err(BareTimedModelFailure::Stopped)?;
        if occurrence.role == CheckedOccurrenceRole::Expression {
            if seen {
                return Ok(true);
            }
            seen = true;
        }
    }
    Ok(false)
}

// Shared structural sources retain one expression occurrence per authored declaration.
// The root's own declaration identifies the region to join on its source edge.
#[implements("FR-230-AC-32", "FR-940-AC-67")]
pub(super) fn shared_time_source_region<'a>(
    source_map: &'a [CheckedSourceMapEntry],
    root: &TimedNodeMetadata,
    source: &TimedNodeMetadata,
    preparation: &mut InputPreparation<'_>,
) -> Result<(&'a CheckedSourceRegion, u64), BareTimedModelFailure> {
    let bad = || BareTimedModelFailure::Unread(root.node_id.clone());
    let Some(CheckedNodeOwner::Source {
        authority,
        identity,
    }) = &root.owner
    else {
        return Err(bad());
    };
    let mut declaration = None;
    for row in source_map {
        preparation
            .work(1)
            .map_err(BareTimedModelFailure::Stopped)?;
        if row.role == CheckedOccurrenceRole::Declaration
            && row.ordinal == 0
            && same_source_node(&row.node_id, &root.node_id, preparation)?
        {
            let [region] = row.regions.as_slice() else {
                return Err(bad());
            };
            if !same_source_text(&region.source.authority, authority, preparation)?
                || !same_source_text(&region.source.identity, identity, preparation)?
                || declaration.replace(region).is_some()
            {
                return Err(bad());
            }
        }
    }
    let declaration = declaration.ok_or_else(bad)?;
    let mut selected = None;
    for row in source_map {
        preparation
            .work(1)
            .map_err(BareTimedModelFailure::Stopped)?;
        if row.role != CheckedOccurrenceRole::Expression
            || !same_source_node(&row.node_id, &source.node_id, preparation)?
        {
            continue;
        }
        for region in &row.regions {
            preparation
                .work(1)
                .map_err(BareTimedModelFailure::Stopped)?;
            preparation
                .work(2)
                .map_err(BareTimedModelFailure::Stopped)?;
            if region.start == declaration.start
                && region.end == declaration.end
                && same_source_text(
                    &region.source.authority,
                    &declaration.source.authority,
                    preparation,
                )?
                && same_source_text(
                    &region.source.identity,
                    &declaration.source.identity,
                    preparation,
                )?
                && selected.replace((region, row.ordinal)).is_some()
            {
                return Err(bad());
            }
        }
    }
    let (region, ordinal) = selected.ok_or_else(bad)?;
    for occurrence in &source.occurrences {
        preparation
            .work(1)
            .map_err(BareTimedModelFailure::Stopped)?;
        if occurrence.role == CheckedOccurrenceRole::Expression && occurrence.ordinal == ordinal {
            return Ok((region, ordinal));
        }
    }
    Err(bad())
}

fn same_source_text(
    left: &str,
    right: &str,
    preparation: &mut InputPreparation<'_>,
) -> Result<bool, BareTimedModelFailure> {
    filament_exact::compare_bytes(
        left.as_bytes(),
        right.as_bytes(),
        preparation.bounds(),
        preparation.storage_owner(),
    )
    .map(|order| order.is_eq())
    .map_err(BareTimedModelFailure::Stopped)
}

fn preparation_failure(original: InputPreparationFailure) -> BareTimedModelFailure {
    if let Some(stop) = original.stop() {
        BareTimedModelFailure::Stopped(stop.clone())
    } else {
        BareTimedModelFailure::SourceInput(Box::new(original.into()))
    }
}

fn same_source_node(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    preparation: &mut InputPreparation<'_>,
) -> Result<bool, BareTimedModelFailure> {
    fsl_package_base::wire_id::compare_node_ids_native(left, right, preparation)
        .map(|order| order.is_eq())
        .map_err(|original| preparation_failure(original.into()))
}

#[derive(Default)]
pub(super) struct ConsumedSourceOccurrences<'a>(BTreeSet<(&'a CheckedNodeId, u64)>);

impl<'a> ConsumedSourceOccurrences<'a> {
    #[implements("FR-940-AC-67")]
    pub(super) fn insert(
        &mut self,
        node: &'a CheckedNodeId,
        ordinal: u64,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<bool, BareTimedModelFailure> {
        // Prepay the borrowed comparison schedule before the tree inserts.
        for &(earlier, _) in &self.0 {
            for _ in 0..2 {
                if same_source_node(earlier, node, preparation)? {
                    preparation
                        .work(1)
                        .map_err(BareTimedModelFailure::Stopped)?;
                }
            }
        }
        preparation
            .storage(1, std::mem::size_of::<(&CheckedNodeId, u64)>() as u128)
            .map_err(BareTimedModelFailure::Stopped)?;
        Ok(self.0.insert((node, ordinal)))
    }

    #[implements("FR-940-AC-67")]
    pub(super) fn contains(
        &self,
        node: &CheckedNodeId,
        ordinal: u64,
        preparation: &mut InputPreparation<'_>,
    ) -> Result<bool, BareTimedModelFailure> {
        for &(earlier, occurrence) in &self.0 {
            preparation
                .work(1)
                .map_err(BareTimedModelFailure::Stopped)?;
            if occurrence == ordinal && same_source_node(earlier, node, preparation)? {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

impl BarePackage<'_> {
    #[implements("FR-940-AC-6", "FR-940-AC-29")]
    pub(super) fn timed_source(
        &self,
        root: &TimedModelNodes,
        model: &TimedModelDraft,
        model_node: &filament_exact::NodeKey,
        state: &StateModel,
        operation_table: &OperationTable,
        shared_region: Option<&CheckedSourceRegion>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<ModelTimeSource, BareTimedModelFailure> {
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let unit_node = self
            .node_key(&root.source.unit, bounds, storage)
            .map_err(BareTimedModelFailure::Stopped)?
            .ok_or_else(bad)?;
        let time_dimension = self
            .node_key(&root.time_dimension, bounds, storage)
            .map_err(BareTimedModelFailure::Stopped)?
            .ok_or_else(bad)?;
        let (unit, nominal_nodes) = self
            .units
            .direct_time_nodes(
                self.package(),
                &unit_node,
                &time_dimension,
                bounds,
                storage,
            )
            .map_err(BareTimedModelFailure::Stopped)?
            .ok_or_else(bad)?;
        let region = if let Some(region) = shared_region {
            region
        } else {
            let mut regions = self
                .package()
                .source_map()
                .iter()
                .filter(|entry| {
                    entry.node_id == root.source.metadata.node_id
                        && entry.role == CheckedOccurrenceRole::Expression
                })
                .flat_map(|entry| &entry.regions);
            let region = regions.next().ok_or_else(bad)?;
            if regions.next().is_some() {
                return Err(bad());
            }
            region
        };
        let region = crate::read::source_region(region).map_err(|_| bad())?;
        if shared_region.is_none() {
            let Some(CheckedNodeOwner::Source {
                authority,
                identity,
            }) = root.metadata.owner.as_ref()
            else {
                return Err(bad());
            };
            if region.source().authority() != authority.as_ref()
                || region.source().identity() != identity.as_ref()
            {
                return Err(bad());
            }
        }
        let (source_kind, tick_key, tick_anchor) = match root.source.kind {
            CheckedTimeSourceKind::Dense => (TimeSourceKind::Dense, None, None),
            CheckedTimeSourceKind::Tick => {
                if root.source.model.as_ref() != Some(&root.model) {
                    return Err(bad());
                }
                let anchor = root.source.operation.as_ref().ok_or_else(bad)?;
                let (declaring, name) = self
                    .operation_anchor(anchor, bounds, storage)
                    .map_err(BareTimedModelFailure::Stopped)?
                    .ok_or_else(bad)?;
                let declaring = self
                    .node_key(declaring, bounds, storage)
                    .map_err(BareTimedModelFailure::Stopped)?
                    .ok_or_else(bad)?;
                let operation = fsl_semantics::source::package_probabilistic_operation(
                    state,
                    operation_table,
                    &declaring,
                    &name,
                    bounds,
                    storage,
                )
                .map_err(|refusal| match refusal {
                    fsl_semantics::source::PackageProbabilisticRefusal::Stopped(stop) => {
                        BareTimedModelFailure::Stopped(stop)
                    }
                    refusal => BareTimedModelFailure::Operation(refusal),
                })?;
                if operation.model() != model.model() {
                    return Err(bad());
                }
                let period = package_rational(
                    root.source.period.as_deref().ok_or_else(bad)?,
                    bounds,
                    storage,
                )
                .map_err(BareTimedModelFailure::Stopped)?
                .ok_or_else(bad)?;
                (
                    TimeSourceKind::Tick {
                        operation: operation.key().node.clone(),
                        period,
                    },
                    Some(operation.key().clone()),
                    Some(
                        self.node_key(anchor, bounds, storage)
                            .map_err(BareTimedModelFailure::Stopped)?
                            .ok_or_else(bad)?,
                    ),
                )
            }
        };
        Ok(ModelTimeSource {
            model: model.model().to_owned(),
            model_node: model_node.clone(),
            span: fsl_foundation::Span {
                start: usize::try_from(region.start()).map_err(|_| bad())?,
                end: usize::try_from(region.end()).map_err(|_| bad())?,
            },
            declared_in: Some(region.source().clone()),
            tick_operation_key: tick_key,
            tick_operation_span: None,
            tick_operation_anchor: tick_anchor,
            source: source_kind,
            unit,
            unit_node,
            time_dimension,
            nominal_nodes,
        })
    }
    #[implements("FR-940-AC-6", "FR-940-AC-29")]
    pub(super) fn timed_places(
        &self,
        root: &TimedModelNodes,
        model: &TimedModelDraft,
        declarations: &ClockDeclarations,
        clock_size_places: &[filament_exact::NodeKey],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<TimedPlaceTables, BareTimedModelFailure> {
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        use fsl_semantics::model::clock_reference::normalization::ClockDeclarationResolutionError;
        let resolution = |error: ClockDeclarationResolutionError| match error {
            ClockDeclarationResolutionError::Stopped(stop) => BareTimedModelFailure::Stopped(stop),
            _ => bad(),
        };
        let mut places = Vec::new();
        let mut place_clocks = std::collections::BTreeMap::new();
        let mut joined = BTreeSet::new();
        for clock in model.clocks() {
            use filament_checked::model::timed::ClockPlaceStep;
            let mapped = clock
                .path()
                .iter()
                .any(|step| matches!(step, ClockPlaceStep::Slot(shape) if shape.is_map()));
            let normalized = if mapped {
                None
            } else {
                Some((
                    declarations
                        .source()
                        .clock_template_rows(clock.path(), clock.resolved_path(), bounds, storage)
                        .map_err(resolution)?,
                    declarations
                        .source()
                        .clock_origin_rows(clock.path(), clock.resolved_path(), bounds, storage)
                        .map_err(resolution)?,
                ))
            };
            let mut matching = Vec::new();
            for place in &root.clock_places {
                if place.model != root.model {
                    return Err(BareTimedModelFailure::Unread(
                        place.metadata.node_id.clone(),
                    ));
                }
                let place_mapped = place.path.iter().any(|step| {
                    matches!(step, crate::ClockPathStep::Slot { collection, .. } if collection == "map")
                });
                if mapped != place_mapped {
                    continue;
                }
                let same = if let Some((template, origin)) = &normalized {
                    declarations
                        .clock_template(place, bounds, storage)
                        .map_err(resolution)?
                        == *template
                        && declarations
                            .clock_origin(place, bounds, storage)
                            .map_err(resolution)?
                            == *origin
                } else {
                    // A map slot has a checked key domain and cannot use the
                    // positional ClockReference normalization. Its selected
                    // size joins the original path and declaring member rows.
                    let key = self
                        .node_key(&place.metadata.node_id, bounds, storage)
                        .map_err(BareTimedModelFailure::Stopped)?
                        .ok_or_else(bad)?;
                    if !clock_size_places.contains(&key) {
                        continue;
                    }
                    let (path, rows) =
                        crate::clock_authority::clock_rows(place).map_err(|_| bad())?;
                    path == clock.path() && rows == clock.resolved_path()
                };
                if same {
                    matching.push(place);
                }
            }
            let [place] = matching.as_slice() else {
                return Err(bad());
            };
            if !joined.insert(place.metadata.node_id.clone()) {
                return Err(bad());
            }
            places.push(
                self.node_key(&place.metadata.node_id, bounds, storage)
                    .map_err(BareTimedModelFailure::Stopped)?
                    .ok_or_else(bad)?,
            );
            place_clocks.insert(
                place.metadata.node_id.clone(),
                ClockId::from_index(places.len() - 1),
            );
        }
        if joined.len() != root.clock_places.len() {
            return Err(bad());
        }
        Ok((places, place_clocks, joined))
    }
}
