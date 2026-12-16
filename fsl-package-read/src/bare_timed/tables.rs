// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original time-source provenance and native clock-place ordering.

use super::*;
use crate::{
    input_preparation::{InputPreparation, InputPreparationFailure},
    ClockDeclarations, TimedNodeMetadata,
};
use filament_contract_model::{
    CheckedNodeOwner, CheckedOccurrence, CheckedSourceMapEntry, CheckedSourceRegion,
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
            if region.source.authority != *authority
                || region.source.identity != *identity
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
            if region == declaration && selected.replace((region, row.ordinal)).is_some() {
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

fn same_source_node(
    left: &CheckedNodeId,
    right: &CheckedNodeId,
    preparation: &mut InputPreparation<'_>,
) -> Result<bool, BareTimedModelFailure> {
    fsl_package_base::wire_id::compare_node_ids_native(left, right, preparation)
        .map(|order| order.is_eq())
        .map_err(|original| {
            BareTimedModelFailure::SourceInput(Box::new(
                InputPreparationFailure::from(original).into(),
            ))
        })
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
    ) -> Result<ModelTimeSource, BareTimedModelFailure> {
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let unit_node = self.node_key(&root.source.unit).ok_or_else(bad)?;
        let time_dimension = self.node_key(&root.time_dimension).ok_or_else(bad)?;
        let (unit, nominal_nodes) = self
            .units
            .direct_time_nodes(self.package(), &unit_node, &time_dimension)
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
        let Some(filament_contract_model::CheckedNodeOwner::Source {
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
        let (source_kind, tick_key, tick_anchor) = match root.source.kind {
            CheckedTimeSourceKind::Dense => (TimeSourceKind::Dense, None, None),
            CheckedTimeSourceKind::Tick => {
                if root.source.model.as_ref() != Some(&root.model) {
                    return Err(bad());
                }
                let anchor = root.source.operation.as_ref().ok_or_else(bad)?;
                let (declaring, name) = self.operation_anchor(anchor).ok_or_else(bad)?;
                let operation = fsl_semantics::source::package_probabilistic_operation(
                    state,
                    operation_table,
                    &self.node_key(declaring).ok_or_else(bad)?,
                    &name,
                )
                .map_err(BareTimedModelFailure::Operation)?;
                if operation.model() != model.model() {
                    return Err(bad());
                }
                let period = package_rational(root.source.period.as_deref().ok_or_else(bad)?)
                    .ok_or_else(bad)?;
                (
                    TimeSourceKind::Tick {
                        operation: operation.key().node.clone(),
                        period,
                    },
                    Some(operation.key().clone()),
                    Some(self.node_key(anchor).ok_or_else(bad)?),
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
    ) -> Result<TimedPlaceTables, BareTimedModelFailure> {
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let mut places = Vec::new();
        let mut place_clocks = std::collections::BTreeMap::new();
        let mut joined = BTreeSet::new();
        for clock in model.clocks() {
            let template = declarations
                .source()
                .clock_template_rows(clock.path(), clock.resolved_path())
                .map_err(|_| bad())?;
            let origin = declarations
                .source()
                .clock_origin_rows(clock.path(), clock.resolved_path())
                .map_err(|_| bad())?;
            let mut matching = Vec::new();
            for place in &root.clock_places {
                if place.model != root.model {
                    return Err(BareTimedModelFailure::Unread(
                        place.metadata.node_id.clone(),
                    ));
                }
                if declarations.clock_template(place).map_err(|_| bad())? == template
                    && declarations.clock_origin(place).map_err(|_| bad())? == origin
                {
                    matching.push(place);
                }
            }
            let [place] = matching.as_slice() else {
                return Err(bad());
            };
            if !joined.insert(place.metadata.node_id.clone()) {
                return Err(bad());
            }
            places.push(self.node_key(&place.metadata.node_id).ok_or_else(bad)?);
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
