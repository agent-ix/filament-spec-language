// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-146 (ADR-020 RE-2): the per-step simulation records a refinement
//! declaration's `requirements` hook writes beside its refinement record.
//!
//! A refinement with no hidden field, no history field and no `any` row
//! writes one [`StepObligation::Initial`] record and one
//! [`StepObligation::Step`] record per step row, each listing as hypotheses
//! the invariant clauses whose context is an object type of the concrete
//! model. With a hidden field, a history field or an `any` row it writes
//! none: an `any` row has no per-step obligation, so the other rows' records
//! would not discharge the safety half, and a hidden field or a history field
//! makes `map` no function of the concrete step.
//!
//! A record's members are the refinement node, the obligation and the
//! hypotheses. Each record is written into `SourceCheckedGraph::requirements()` as
//! an `operation-contract` record keyed by its occurrence (ADR-013 O-07):
//! the refinement node, role `generated`, and ordinal 0 for `Initial` or row
//! position + 1 for a `Step`. The hypotheses are sorted ascending by node
//! key and deduplicated, so the order of the invariant clauses in the source
//! does not change a record.
//!
//! A row is named by its zero-based position among the refinement's step
//! rows in declaration order, and the records come out in that order.
//!
//! A record's extent is FR-146 "Claim extent"'s: a `Step` record ranges over
//! its concrete operation's receiver, result and parameter types (keyed
//! under the operation's anchor node, as a frame record keys them under its
//! frame node), each `_` argument's abstract parameter domain, the context
//! population, each population the operation's contract clauses walk and
//! each population a `reaches` in the state mapping walks; an `Initial`
//! record over the population covering each concrete object type the state
//! mapping maps and, since its obligation evaluates the mapping, each
//! population a `reaches` in the state mapping walks. Every record reads
//! its hypotheses, so the populations they range over enter every record.

use filament_checked::model::state_clause::CheckedStateClause;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{EffectiveId, NodeKey, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::step_simulation::{StepObligation, StepRowRef, StepSimulationRecord};
use filament_semantic_value::temporal::StateClauseKind;

use super::claims::{wire, RequirementRecord};
use super::family::OccurrenceRole;
use super::references::ModelReferences;
use super::refinement::RowRoots;
use super::refusal::internal::semantic_key as build_fault;
use super::refusal::{KeyFault, SemanticCheckRefusal};
use super::state_clause::{classify_refusal, record};
use super::RefinementDraft;
use filament_checked::model::population::PopulationDomain;

/// One per-step simulation record with its ADR-013 O-07 occurrence key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StepSimulationEntry {
    occurrence: OccurrenceKey,
    record: StepSimulationRecord,
}

impl StepSimulationEntry {
    fn new(
        refinement: NodeKey,
        ordinal: u64,
        record: StepSimulationRecord,
        exact: crate::check::exact_ops::Exact<'_>,
    ) -> Result<Self, filament_exact::Stop> {
        let origin = OccurrenceRole::Generated.origin(ordinal, exact)?;
        Ok(Self {
            occurrence: OccurrenceKey::new(wire(refinement), origin),
            record,
        })
    }

    /// The occurrence key: the refinement node, role `generated`, and
    /// ordinal 0 for the `Initial` record or the row's position + 1.
    pub fn occurrence(&self) -> &OccurrenceKey {
        &self.occurrence
    }

    /// The FSV record.
    pub fn record(&self) -> &StepSimulationRecord {
        &self.record
    }
}

/// What S3 reads to give the records their extents.
pub(crate) struct ExtentInputs<'a> {
    /// The refinement's V2 node.
    pub(crate) node: NodeKey,
    /// The `Boolean` type node every record is result-bounded at.
    pub(crate) boolean: NodeKey,
    /// The populations each concrete operation's contract clauses range
    /// over, by the operation's declaring type and name.
    pub(crate) contracts: &'a BTreeMap<(EffectiveId, String), BTreeSet<PopulationDomain>>,
    /// The populations each state clause ranges over, by its node.
    pub(crate) clauses: &'a BTreeMap<NodeKey, BTreeSet<PopulationDomain>>,
    /// The `model`/`object_type` node of a population's member type.
    pub(crate) object_node: &'a dyn Fn(EffectiveId) -> Option<NodeKey>,
    pub(crate) types: &'a TypeEnvironment,
    pub(crate) position_limit: u64,
    /// The refinement declaration's location, where a fault is reported.
    pub(crate) location: &'a Location,
    /// The arithmetic and bounds each record's keys are built under.
    pub(crate) exact: crate::check::exact_ops::Exact<'a>,
}

/// The per-step simulation records of `refinement`, each with its
/// `operation-contract` requirement record; empty when the refinement
/// writes none (it has no [`RefinementDraft::simulation`] roots). The
/// hypotheses are the invariants among `clauses` whose context is a
/// concrete-model object type.
pub(crate) fn simulation_records(
    refinement: &RefinementDraft,
    clauses: &[CheckedStateClause],
    inputs: &ExtentInputs<'_>,
) -> Result<Vec<(StepSimulationEntry, RequirementRecord)>, SemanticCheckRefusal> {
    let Some(roots) = &refinement.simulation else {
        return Ok(Vec::new());
    };
    let location = inputs.location;
    let hypotheses: Vec<NodeKey> = clauses
        .iter()
        .filter(|clause| {
            clause.kind() == StateClauseKind::Invariant
                && refinement
                    .concrete_object_types()
                    .contains(clause.context())
        })
        .map(|clause| clause.identity().clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let keyed = refinement
        .row_keys
        .as_ref()
        .ok_or_else(|| build_fault(location, KeyFault::UnkeyableRequirements))?;
    let mut written = Vec::with_capacity(refinement.steps().len() + 1);
    // The `Initial` obligation evaluates the state mapping, so it ranges
    // over the populations a `reaches` there walks as well.
    // Every record reads its hypotheses, so the populations they range over
    // enter every record.
    let read: BTreeSet<PopulationDomain> = roots
        .mapping
        .iter()
        .cloned()
        .chain(
            hypotheses
                .iter()
                .filter_map(|hypothesis| inputs.clauses.get(hypothesis))
                .flatten()
                .cloned(),
        )
        .collect();
    let mut initial_populations = roots.initial.clone();
    initial_populations.extend(read.iter().cloned());
    let initial = extent_record(None, &initial_populations, None, inputs)?;
    written.push((
        StepSimulationEntry::new(
            inputs.node.clone(),
            0,
            StepSimulationRecord::new(
                inputs.node.clone(),
                StepObligation::Initial,
                hypotheses.clone(),
            ),
            inputs.exact,
        )
        .map_err(|stop| crate::check::stage_exec::stop_refusal(location, &stop))?,
        initial,
    ));
    for (position, row) in refinement.steps().iter().enumerate() {
        let Some(RowRoots {
            operation,
            types,
            context: Ok(context),
            ..
        }) = &row.roots
        else {
            return Err(build_fault(location, KeyFault::UnkeyableRequirements));
        };
        let anchor = keyed
            .steps
            .get(position)
            .and_then(|keyed| keyed.source_node.clone())
            .ok_or_else(|| build_fault(location, KeyFault::UnkeyableRequirements))?;
        let mut populations: BTreeSet<PopulationDomain> = read.clone();
        populations.extend(context.clone());
        populations.extend(
            inputs
                .contracts
                .get(operation)
                .into_iter()
                .flatten()
                .cloned(),
        );
        let record = extent_record(
            Some((anchor, types)),
            &populations,
            Some(operation.clone()),
            inputs,
        )?;
        let position = u32::try_from(position)
            .map_err(|_| build_fault(location, KeyFault::UnkeyableRequirements))?;
        written.push((
            StepSimulationEntry::new(
                inputs.node.clone(),
                u64::from(position) + 1,
                StepSimulationRecord::new(
                    inputs.node.clone(),
                    StepObligation::Step {
                        row: StepRowRef::new(position),
                    },
                    hypotheses.clone(),
                ),
                inputs.exact,
            )
            .map_err(|stop| crate::check::stage_exec::stop_refusal(location, &stop))?,
            record,
        ));
    }
    Ok(written)
}

/// One record's `operation-contract` requirement record: its type roots
/// keyed under `anchor`, and `populations`, an authored bound making one
/// add no domain (FR-380).
fn extent_record(
    roots: Option<(NodeKey, &Vec<ValueType>)>,
    populations: &BTreeSet<PopulationDomain>,
    operation: Option<(EffectiveId, String)>,
    inputs: &ExtentInputs<'_>,
) -> Result<RequirementRecord, SemanticCheckRefusal> {
    let location = inputs.location;
    let populations: Vec<(PopulationDomain, NodeKey)> = populations
        .iter()
        .map(|domain| {
            (inputs.object_node)(domain.object().clone()).map(|object| (domain.clone(), object))
        })
        .collect::<Option<_>>()
        .ok_or_else(|| build_fault(location, KeyFault::UnkeyableRequirements))?;
    let (anchor, types) = match roots {
        Some((anchor, types)) => (
            anchor.clone(),
            types.iter().map(|value| (anchor.clone(), value)).collect(),
        ),
        None => (inputs.node.clone(), Vec::new()),
    };
    let references = ModelReferences::new(
        BTreeSet::new(),
        populations.iter().map(|(domain, _)| domain.clone()),
        operation,
    );
    record(
        &types,
        Some(anchor),
        &populations,
        inputs.boolean.clone(),
        inputs.types,
        inputs.position_limit,
        references,
        inputs.exact,
    )
    .map_err(|failure| classify_refusal(failure, location))
}
