// SPDX-License-Identifier: AGPL-3.0-or-later
//! Expression coordinates in an admitted hybrid selection.

use filament_contract_model::{CheckedOccurrenceRole, CheckedSourceRegion};
use fsl_semantics::check::HybridTermHome;

use super::*;

/// The package's expression occurrence at a real hybrid term visit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HybridExpressionOccurrence {
    /// One expression row identifies the term.
    Recorded(u64),
    /// The construct region contains several rows for the same expression.
    Ambiguous,
    /// The term is a parameter reference without an expression record.
    Parameter,
    /// The admitted package carries no source association for the expression.
    Missing,
}

/// The original structural node and source association for a selected hybrid
/// term. No origin is assigned to a term without a unique source association.
#[derive(Debug)]
pub struct HybridExpressionLocation {
    /// The original term node.
    pub node: NodeKey,
    /// Exact construct region, when it has an admitted source-map row.
    pub region: Option<CheckedSourceRegion>,
    /// The term's authenticated expression occurrence or its typed absence.
    pub occurrence: HybridExpressionOccurrence,
}

#[derive(Debug)]
struct Site {
    home: HybridTermHome,
    visits: Vec<(Vec<usize>, HybridExpressionLocation)>,
}

#[derive(Debug, Default)]
pub(super) struct Locations(Vec<Site>);

impl Locations {
    pub(super) fn get(
        &self,
        home: HybridTermHome,
        path: &[usize],
    ) -> Option<&HybridExpressionLocation> {
        let site = self.0.iter().find(|site| site.home == home)?;
        site.visits
            .iter()
            .find_map(|(visit, location)| (visit == path).then_some(location))
    }
}

fn fits(child: &CheckedSourceRegion, owner: &CheckedSourceRegion) -> bool {
    child.source == owner.source && owner.start <= child.start && child.end <= owner.end
}

impl Reader<'_, '_> {
    pub(super) fn locations(
        &self,
        model: &CheckedSemanticNodeV2,
        claim: &CheckedSemanticNodeV2,
        row: &TemporalClauseName,
    ) -> Result<Locations, HybridReadError> {
        use HybridTermHome::*;
        let mut locations = Locations::default();
        let model_body = self.body(model)?;
        for (mode, edge) in members(self.bound(model_body, "modes")?)?
            .iter()
            .enumerate()
        {
            let node = self.node(target(edge)?)?;
            let zone =
                self.construct_region(&node.node_id, CheckedOccurrenceRole::Declaration, None)?;
            let body = self.body(node)?;
            self.location_slot(
                &mut locations,
                Invariant { model: 0, mode },
                self.bound(body, "invariant")?,
                zone,
            )?;
            for (variable, rate) in members(self.bound(body, "rates")?)?.iter().enumerate() {
                self.location_slot(
                    &mut locations,
                    Rate {
                        model: 0,
                        mode,
                        variable,
                    },
                    rate,
                    zone,
                )?;
            }
            for (transition, edge) in members(self.bound(body, "transitions")?)?
                .iter()
                .enumerate()
            {
                let node = self.node(target(edge)?)?;
                let zone = match zone {
                    Some(mode_zone) => self.construct_region(
                        &node.node_id,
                        CheckedOccurrenceRole::Expression,
                        Some(mode_zone),
                    )?,
                    None => None,
                };
                let body = self.body(node)?;
                self.location_slot(
                    &mut locations,
                    Guard {
                        model: 0,
                        mode,
                        transition,
                    },
                    self.bound(body, "guard")?,
                    zone,
                )?;
                for (constraint, reset) in members(self.bound(body, "resets")?)?.iter().enumerate()
                {
                    self.location_slot(
                        &mut locations,
                        Reset {
                            model: 0,
                            mode,
                            transition,
                            constraint,
                        },
                        self.bound(reset, "value")?,
                        zone,
                    )?;
                }
            }
        }
        if self.binds(model_body, "initial")? {
            let zone =
                self.construct_region(&model.node_id, CheckedOccurrenceRole::Declaration, None)?;
            for (entry, initial) in members(self.bound(model_body, "initial")?)?
                .iter()
                .enumerate()
            {
                self.location_slot(
                    &mut locations,
                    Initial { model: 0, entry },
                    self.bound(initial, "condition")?,
                    zone,
                )?;
            }
        }
        let (arguments, _) = application(self.body(claim)?)?;
        let [_, _, activation, captures, _, formula] = arguments else {
            return Err(HybridReadError::Fault(SHAPE));
        };
        let zone = Some(&row.declaration_region);
        if self.binds(activation, "guard")? {
            self.location_slot(
                &mut locations,
                Activation { claim: 0 },
                self.bound(activation, "guard")?,
                zone,
            )?;
        }
        for (capture, entry) in members(captures)?.iter().enumerate() {
            let CheckedTerm::Binding { value, .. } = entry else {
                return Err(HybridReadError::Fault(SHAPE));
            };
            self.location_slot(&mut locations, Capture { claim: 0, capture }, value, zone)?;
        }
        self.formula_locations(&mut locations, target(formula)?, zone)?;
        Ok(locations)
    }

    fn formula_locations(
        &self,
        locations: &mut Locations,
        root: &CheckedNodeId,
        zone: Option<&CheckedSourceRegion>,
    ) -> Result<(), HybridReadError> {
        let mut pending = Vec::new();
        self.push(&mut pending, root)?;
        let mut atom = 0;
        while let Some(id) = pending.pop() {
            let (arguments, identity) = application(self.body(self.node(id)?)?)?;
            let identity = shape(identity)?;
            self.work(identity.len())?;
            match shape(formula_operation(identity))? {
                FormulaOperation::Holds => {
                    self.location_slot(
                        locations,
                        HybridTermHome::ClaimAtom { claim: 0, atom },
                        shape(arguments.first())?,
                        zone,
                    )?;
                    atom += 1;
                }
                FormulaOperation::Constant(_) => atom += 1,
                _ => {
                    for argument in arguments.iter().rev() {
                        self.push(&mut pending, target(argument)?)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn location_slot(
        &self,
        locations: &mut Locations,
        home: HybridTermHome,
        root: &CheckedTerm,
        zone: Option<&CheckedSourceRegion>,
    ) -> Result<(), HybridReadError> {
        let mut pending = Vec::new();
        self.push(&mut pending, (target(root)?, Vec::new()))?;
        let mut visits = Vec::new();
        while let Some((id, path)) = pending.pop() {
            let node = self.node(id)?;
            if let CheckedTerm::Application { arguments, .. } = self.body(node)? {
                for (position, argument) in arguments.iter().enumerate().rev() {
                    let mut child = Vec::new();
                    for &step in &path {
                        self.push(&mut child, step)?;
                    }
                    self.push(&mut child, position)?;
                    self.push(&mut pending, (target(argument)?, child))?;
                }
            }
            let occurrence = if self.kind(id)? == CheckedNodeKind::Value(ValueForm::Parameter) {
                HybridExpressionOccurrence::Parameter
            } else if let Some(region) = zone {
                self.expression_occurrence(id, region)?
            } else {
                HybridExpressionOccurrence::Missing
            };
            let region = zone.map(|zone| self.copy_region(zone)).transpose()?;
            self.push(
                &mut visits,
                (
                    path,
                    HybridExpressionLocation {
                        node: self.key(id)?,
                        region,
                        occurrence,
                    },
                ),
            )?;
        }
        self.push(&mut locations.0, Site { home, visits })
    }

    fn copy_region(
        &self,
        region: &CheckedSourceRegion,
    ) -> Result<CheckedSourceRegion, HybridReadError> {
        let Some(native) = self.native else {
            return Ok(region.clone());
        };
        let authority = self
            .native_result(native.text(&region.source.authority))?
            .into_boxed_str();
        let identity = self
            .native_result(native.text(&region.source.identity))?
            .into_boxed_str();
        Ok(CheckedSourceRegion {
            source: filament_contract_model::CheckedSourceRef {
                authority,
                identity,
            },
            start: region.start,
            end: region.end,
        })
    }

    fn region_work(
        &self,
        left: &CheckedSourceRegion,
        right: &CheckedSourceRegion,
    ) -> Result<(), HybridReadError> {
        self.work(
            1 + left
                .source
                .authority
                .len()
                .max(right.source.authority.len())
                + left.source.identity.len().max(right.source.identity.len()),
        )
    }

    fn construct_region(
        &self,
        node: &CheckedNodeId,
        role: CheckedOccurrenceRole,
        owner: Option<&CheckedSourceRegion>,
    ) -> Result<Option<&CheckedSourceRegion>, HybridReadError> {
        let mut found = None;
        for row in self.package.source_map() {
            self.work(1)?;
            if row.role != role || !self.equal_ids(node, &row.node_id)? {
                continue;
            }
            for region in &row.regions {
                self.work(1)?;
                if let Some(owner) = owner {
                    self.region_work(region, owner)?;
                    if !fits(region, owner) {
                        continue;
                    }
                }
                if found.replace(region).is_some() {
                    return Ok(None);
                }
            }
        }
        Ok(found)
    }

    fn expression_occurrence(
        &self,
        node: &CheckedNodeId,
        region: &CheckedSourceRegion,
    ) -> Result<HybridExpressionOccurrence, HybridReadError> {
        let mut found = None;
        for row in self.package.source_map() {
            self.work(1)?;
            if row.role != CheckedOccurrenceRole::Expression
                || !self.equal_ids(node, &row.node_id)?
            {
                continue;
            }
            for zone in &row.regions {
                self.region_work(region, zone)?;
                if zone == region {
                    if found.replace(row.ordinal).is_some() {
                        return Ok(HybridExpressionOccurrence::Ambiguous);
                    }
                    break;
                }
            }
        }
        Ok(found.map_or(
            HybridExpressionOccurrence::Missing,
            HybridExpressionOccurrence::Recorded,
        ))
    }
}
