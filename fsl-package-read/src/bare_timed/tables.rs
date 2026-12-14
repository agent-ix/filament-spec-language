// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original time-source provenance and native clock-place ordering.

use super::*;
use crate::ClockDeclarations;
use fsl_semantics::source::TimedModelDraft;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

impl BarePackage<'_> {
    #[implements("FR-940-AC-6", "FR-940-AC-29")]
    pub(super) fn timed_source(
        &self,
        root: &TimedModelNodes,
        model: &TimedModelDraft,
        model_node: &filament_exact::NodeKey,
        state: &StateModel,
        operation_table: &OperationTable,
    ) -> Result<ModelTimeSource, BareTimedModelFailure> {
        let bad = || BareTimedModelFailure::Unread(root.metadata.node_id.clone());
        let unit_node = self.node_key(&root.source.unit).ok_or_else(bad)?;
        let time_dimension = self.node_key(&root.time_dimension).ok_or_else(bad)?;
        let (unit, nominal_nodes) = self
            .units
            .direct_time_nodes(self.package(), &unit_node, &time_dimension)
            .ok_or_else(bad)?;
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
    ) -> Result<
        (
            Vec<filament_exact::NodeKey>,
            BTreeMap<CheckedNodeId, ClockId>,
            BTreeSet<CheckedNodeId>,
        ),
        BareTimedModelFailure,
    > {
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
