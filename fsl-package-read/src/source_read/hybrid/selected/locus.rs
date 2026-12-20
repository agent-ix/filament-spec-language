// SPDX-License-Identifier: AGPL-3.0-or-later
//! Expression coordinates in an admitted hybrid selection.

use filament_contract_model::{
    CheckedOccurrenceRole, CheckedSourceRegion, CheckedUseLocationSlot, CheckedUseSemanticLocation,
};
use fsl_semantics::check::HybridTermHome;
use ix_trace_rs::implements;

use super::*;

#[derive(Clone, Copy)]
struct ClaimUse<'a> {
    claim: &'a TemporalClauseName,
    slot: CheckedUseLocationSlot,
}

#[derive(Clone, Copy, Default)]
struct Construct<'a> {
    region: Option<&'a CheckedSourceRegion>,
    identified: bool,
}

struct ModelVisit<'a> {
    id: &'a CheckedNodeId,
    site: usize,
    visit: usize,
}

struct ModelGroup<'a> {
    construct: Construct<'a>,
    terms: Vec<ModelVisit<'a>>,
}

impl<'a> ModelGroup<'a> {
    fn new(construct: Construct<'a>) -> Self {
        Self {
            construct,
            terms: Vec::new(),
        }
    }
}

/// The package's expression occurrence at a real hybrid term visit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HybridExpressionOccurrence {
    /// One expression row identifies the term.
    Recorded(u64),
    /// The authored construct occurrence or its exact region is unresolved.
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

    pub(super) fn resolve(
        &self,
        node: &NodeKey,
        ordinal: u64,
    ) -> Option<(HybridTermHome, &[usize])> {
        let mut matching = self.0.iter().flat_map(|site| {
            site.visits.iter().filter_map(move |(path, place)| {
                (&place.node == node
                    && place.occurrence == HybridExpressionOccurrence::Recorded(ordinal))
                .then_some((site.home, path.as_slice()))
            })
        });
        let found = matching.next()?;
        matching.next().is_none().then_some(found)
    }
}

fn fits(child: &CheckedSourceRegion, owner: &CheckedSourceRegion) -> bool {
    child.source == owner.source && owner.start <= child.start && child.end <= owner.end
}

impl Reader<'_, '_> {
    #[implements("FR-447-AC-21", "FSpec-FR-322-AC-679")]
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
            let construct =
                self.construct_region(&node.node_id, CheckedOccurrenceRole::Declaration, None)?;
            let mut group = ModelGroup::new(construct);
            let body = self.body(node)?;
            self.location_slot(
                &mut locations,
                Invariant { model: 0, mode },
                self.bound(body, "invariant")?,
                &mut group,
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
                    &mut group,
                )?;
            }
            self.assign_occurrences(&mut locations, group)?;
            for (transition, edge) in members(self.bound(body, "transitions")?)?
                .iter()
                .enumerate()
            {
                let node = self.node(target(edge)?)?;
                let construct = match construct.region.filter(|_| construct.identified) {
                    Some(mode_zone) => self.construct_region(
                        &node.node_id,
                        CheckedOccurrenceRole::Expression,
                        Some(mode_zone),
                    )?,
                    None => Construct::default(),
                };
                let mut group = ModelGroup::new(construct);
                let body = self.body(node)?;
                self.location_slot(
                    &mut locations,
                    Guard {
                        model: 0,
                        mode,
                        transition,
                    },
                    self.bound(body, "guard")?,
                    &mut group,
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
                        &mut group,
                    )?;
                }
                self.assign_occurrences(&mut locations, group)?;
            }
        }
        if self.binds(model_body, "initial")? {
            let construct =
                self.construct_region(&model.node_id, CheckedOccurrenceRole::Declaration, None)?;
            let mut group = ModelGroup::new(construct);
            for (entry, initial) in members(self.bound(model_body, "initial")?)?
                .iter()
                .enumerate()
            {
                self.location_slot(
                    &mut locations,
                    Initial { model: 0, entry },
                    self.bound(initial, "condition")?,
                    &mut group,
                )?;
            }
            self.assign_occurrences(&mut locations, group)?;
        }
        let (arguments, _) = application(self.body(claim)?)?;
        let [_, _, activation, captures, _, formula] = arguments else {
            return Err(HybridReadError::Fault(SHAPE));
        };
        if self.binds(activation, "guard")? {
            self.claim_location_slot(
                &mut locations,
                Activation { claim: 0 },
                self.bound(activation, "guard")?,
                ClaimUse {
                    claim: row,
                    slot: CheckedUseLocationSlot::ActivationGuard,
                },
            )?;
        }
        for (capture, entry) in members(captures)?.iter().enumerate() {
            let CheckedTerm::Binding { value, .. } = entry else {
                return Err(HybridReadError::Fault(SHAPE));
            };
            self.claim_location_slot(
                &mut locations,
                Capture { claim: 0, capture },
                value,
                ClaimUse {
                    claim: row,
                    slot: CheckedUseLocationSlot::Capture {
                        index: u64::try_from(capture).map_err(|_| HybridReadError::Fault(SHAPE))?,
                    },
                },
            )?;
        }
        self.formula_locations(&mut locations, target(formula)?, row)?;
        Ok(locations)
    }

    fn formula_locations(
        &self,
        locations: &mut Locations,
        root: &CheckedNodeId,
        claim: &TemporalClauseName,
    ) -> Result<(), HybridReadError> {
        let mut pending = Vec::new();
        self.push(&mut pending, root)?;
        let mut atom = 0;
        let mut formula_ordinal = 0_u64;
        while let Some(id) = pending.pop() {
            let (arguments, identity) = application(self.body(self.node(id)?)?)?;
            let identity = shape(identity)?;
            self.work(identity.len())?;
            match shape(formula_operation(identity))? {
                FormulaOperation::Holds => {
                    self.claim_location_slot(
                        locations,
                        HybridTermHome::ClaimAtom { claim: 0, atom },
                        shape(arguments.first())?,
                        ClaimUse {
                            claim,
                            slot: CheckedUseLocationSlot::Holds { formula_ordinal },
                        },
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
            formula_ordinal = formula_ordinal
                .checked_add(1)
                .ok_or(HybridReadError::Fault(SHAPE))?;
        }
        Ok(())
    }

    fn location_slot<'a>(
        &'a self,
        locations: &mut Locations,
        home: HybridTermHome,
        root: &'a CheckedTerm,
        group: &mut ModelGroup<'a>,
    ) -> Result<(), HybridReadError> {
        self.read_locations(
            locations,
            home,
            root,
            group.construct.region,
            None,
            Some(group),
        )
    }

    #[implements("FR-447-AC-21")]
    fn claim_location_slot(
        &self,
        locations: &mut Locations,
        home: HybridTermHome,
        root: &CheckedTerm,
        owner: ClaimUse<'_>,
    ) -> Result<(), HybridReadError> {
        let native = shape(self.prepared())?;
        let rows = self.native_result(native.apply(|input| {
            use crate::bare_term::ImportedClauseFailure;
            use crate::occurrence_source::{OccurrenceSourceRefusal, UseSourceRefusal};
            match crate::occurrence_source::admitted_use_rows_native(
                self.package,
                &owner.claim.declaration,
                owner.claim.occurrence,
                owner.slot,
                input,
            ) {
                Ok(rows) => Ok(Ok(Some(rows.rows()))),
                Err(ImportedClauseFailure::Preparation(original)) => Err(original),
                Err(ImportedClauseFailure::Use(UseSourceRefusal::Source(
                    OccurrenceSourceRefusal::Use(
                        filament_contract_model::CheckedUseLocationReadError::Unavailable,
                    ),
                ))) => Ok(Ok(None)),
                Err(_) => Ok(Err(HybridReadError::Fault(SHAPE))),
            }
        }))??;
        self.read_locations(
            locations,
            home,
            root,
            Some(&owner.claim.declaration_region),
            rows,
            None,
        )
    }

    fn read_locations<'a>(
        &'a self,
        locations: &mut Locations,
        home: HybridTermHome,
        root: &'a CheckedTerm,
        zone: Option<&CheckedSourceRegion>,
        captured: Option<&[CheckedUseSemanticLocation]>,
        mut model: Option<&mut ModelGroup<'a>>,
    ) -> Result<(), HybridReadError> {
        enum Step<'a, 'row> {
            Enter(&'a CheckedNodeId, Vec<usize>),
            Leave {
                id: &'a CheckedNodeId,
                path: Vec<usize>,
                use_row: Option<&'row CheckedUseSemanticLocation>,
                application: bool,
            },
        }
        let mut pending = Vec::new();
        self.push(&mut pending, Step::Enter(target(root)?, Vec::new()))?;
        let mut visits = Vec::new();
        let mut application_visit = 0_usize;
        while let Some(step) = pending.pop() {
            let (id, path, use_row, application) = match step {
                Step::Enter(id, path) => {
                    let body = self.body(self.node(id)?)?;
                    let mut use_row = None;
                    let arguments = match body {
                        CheckedTerm::Application { arguments, .. } => Some(arguments),
                        _ => None,
                    };
                    if arguments.is_some() {
                        if let Some(rows) = captured {
                            self.work(1)?;
                            if let Some(row) = rows.get(application_visit) {
                                if row.visit
                                    != u64::try_from(application_visit)
                                        .map_err(|_| HybridReadError::Fault(SHAPE))?
                                    || !self.equal_ids(id, &row.application)?
                                    || row.occurrence.role != CheckedOccurrenceRole::Expression
                                {
                                    return Err(HybridReadError::Fault(SHAPE));
                                }
                                use_row = Some(row);
                            }
                            application_visit += 1;
                        }
                    }
                    let leave = pending.len();
                    self.push(
                        &mut pending,
                        Step::Leave {
                            id,
                            path,
                            use_row,
                            application: arguments.is_some(),
                        },
                    )?;
                    if let Some(arguments) = arguments {
                        for (position, argument) in arguments.iter().enumerate().rev() {
                            let mut child = Vec::new();
                            let Step::Leave { path, .. } = &pending[leave] else {
                                unreachable!("the parent's departure stays on the stack");
                            };
                            for &step in path {
                                self.push(&mut child, step)?;
                            }
                            self.push(&mut child, position)?;
                            self.push(&mut pending, Step::Enter(target(argument)?, child))?;
                        }
                    }
                    continue;
                }
                Step::Leave {
                    id,
                    path,
                    use_row,
                    application,
                } => (id, path, use_row, application),
            };
            let occurrence = if let Some(row) = use_row {
                HybridExpressionOccurrence::Recorded(row.occurrence.ordinal)
            } else if self.kind(id)? == CheckedNodeKind::Value(ValueForm::Parameter) {
                HybridExpressionOccurrence::Parameter
            } else if let Some(group) = model.as_mut() {
                if group.construct.identified {
                    self.push(
                        &mut group.terms,
                        ModelVisit {
                            id,
                            site: locations.0.len(),
                            visit: visits.len(),
                        },
                    )?;
                    HybridExpressionOccurrence::Missing
                } else {
                    HybridExpressionOccurrence::Ambiguous
                }
            } else if application {
                HybridExpressionOccurrence::Missing
            } else if let Some(region) = zone {
                self.expression_occurrence(id, region)?
            } else {
                HybridExpressionOccurrence::Missing
            };
            let region = use_row
                .map(|row| &row.region)
                .or(zone)
                .map(|zone| self.copy_region(zone))
                .transpose()?;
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
        if captured.is_some_and(|rows| rows.len() > application_visit) {
            return Err(HybridReadError::Fault(SHAPE));
        }
        self.push(&mut locations.0, Site { home, visits })
    }

    fn copy_region(
        &self,
        region: &CheckedSourceRegion,
    ) -> Result<CheckedSourceRegion, HybridReadError> {
        let Some(native) = self.prepared() else {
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
    ) -> Result<Construct<'_>, HybridReadError> {
        let mut found = None;
        let mut multiple = false;
        let mut same_region = true;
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
                if let Some(previous) = found {
                    self.region_work(previous, region)?;
                    same_region &= previous == region;
                    multiple = true;
                } else {
                    found = Some(region);
                }
            }
        }
        Ok(Construct {
            region: found.filter(|_| same_region),
            identified: found.is_some() && !multiple,
        })
    }

    #[implements("FSpec-FR-322-AC-679", "FSpec-FR-322-AC-680", "FSpec-FR-322-AC-681")]
    fn assign_occurrences(
        &self,
        locations: &mut Locations,
        group: ModelGroup<'_>,
    ) -> Result<(), HybridReadError> {
        let Some(region) = group
            .construct
            .region
            .filter(|_| group.construct.identified)
        else {
            return Ok(());
        };
        for first in &group.terms {
            self.work(1)?;
            if locations.0[first.site].visits[first.visit].1.occurrence
                != HybridExpressionOccurrence::Missing
            {
                continue;
            }
            let mut uses = Vec::new();
            for term in &group.terms {
                if self.equal_ids(first.id, term.id)? {
                    self.push(&mut uses, term)?;
                }
            }
            let mut ordinals = Vec::new();
            for row in self.package.source_map() {
                self.work(1)?;
                if row.role != CheckedOccurrenceRole::Expression
                    || !self.equal_ids(first.id, &row.node_id)?
                {
                    continue;
                }
                for zone in &row.regions {
                    self.region_work(region, zone)?;
                    if zone == region {
                        self.insert_ordinal(&mut ordinals, row.ordinal)?;
                        break;
                    }
                }
            }
            if uses.len() != ordinals.len() {
                return Err(HybridReadError::OccurrenceCount(self.boxed(
                    HybridOccurrenceCount {
                        node: self.key(first.id)?,
                        region: self.copy_region(region)?,
                        expected: uses.len(),
                        observed: ordinals.len(),
                    },
                )?));
            }
            for (term, ordinal) in uses.into_iter().zip(ordinals) {
                self.work(1)?;
                locations.0[term.site].visits[term.visit].1.occurrence =
                    HybridExpressionOccurrence::Recorded(ordinal);
            }
        }
        Ok(())
    }

    fn insert_ordinal(&self, ordinals: &mut Vec<u64>, ordinal: u64) -> Result<(), HybridReadError> {
        let (mut start, mut end) = (0, ordinals.len());
        while start < end {
            self.work(1)?;
            let middle = start + (end - start) / 2;
            if ordinals[middle] < ordinal {
                start = middle + 1;
            } else {
                end = middle;
            }
        }
        self.work(1 + ordinals.len() - start)?;
        self.push(ordinals, ordinal)?;
        ordinals[start..].rotate_right(1);
        Ok(())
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
