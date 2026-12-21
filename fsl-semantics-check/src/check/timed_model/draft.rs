// SPDX-License-Identifier: AGPL-3.0-or-later
//! The drafts the timed-model check works on before it publishes the
//! provider's records (FR-400).
//!
//! A [`ClockConstraintDraft`] is a constraint beside the site it was read at;
//! a [`ClockFieldDraft`] is a clock place beside the checker's reading aids;
//! a [`TimedModelDraft`] is a model whose place nodes, clause nodes and claim
//! constraints S3 still fills in. [`TimedModelDraft::publish`] hands the
//! provider's records to the checked graph and every FSL-only fact to its
//! [`TimedModelFacts`], once. A draft is never part of a public signature.

use std::collections::BTreeSet;

use filament_checked::construct;
use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::ClauseOperation;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::{
    CheckedClockConstraint, CheckedClockField, CheckedClockGuard, CheckedClockParameterRange,
    CheckedClockResets, CheckedTimeInvariant, CheckedTimedModel, CheckedUrgency,
    ClockCollectionShape, ClockElementBinding, ClockId, ClockPlaceStep, ClockSlotRef,
};
use filament_exact::{Bounds, EffectiveId, NodeKey, Rational, Stop, StorageBudget};
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::{
    guard_covered, guard_part_site, ConstraintNodes, ConstraintTargetNodes, TimedClauseNodes,
    UrgencyPredicate,
};
use crate::check::exact_ops::Exact;
use crate::check::lowering::{AdmittedModel, ClaimConstraint, PlaceRow};
use crate::check::refusal::{ExcludedClauseForm, TimedOmission, UnwrittenTimedMember};
use crate::check::source_facts::{
    ClockFieldFacts, GuardFacts, InvariantFacts, ResetsFacts, TimedModelFacts, TimedSite,
    UrgencyFacts,
};
use crate::check::temporal_clause::ModelTimeSource;

/// One clock place of a timed model's object type (FR-230 `ClockField`,
/// "Places"): an object's clock field, or a clock below one of its fields
/// along a path of record fields. Every object of the type holds its own
/// clock of the place.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClockFieldDraft {
    pub(super) owner: EffectiveId,
    pub(super) field: DeclarationKey,
    pub(super) path: Vec<ClockPlaceStep>,
    pub(super) name: String,
    /// The clock aliases the clock is typed by, each alias of an alias on
    /// the chain.
    pub(super) aliases: Vec<DeclarationKey>,
    /// Whether the place is an `Option<Clock>`, whose presence is a bit of
    /// the state (FR-230 "Presence bit").
    pub(super) bit: bool,
    /// Whether reading the place needs its presence: an `Option<Clock>`, or
    /// a union case's payload, present while the value is that case.
    pub(super) guarded: bool,
    /// The place's `resolved_path` rows, one for each path step.
    pub(super) rows: Vec<PlaceRow>,
}

impl ClockFieldDraft {
    /// Whether the place is an `Option<Clock>` field: its presence is a bit
    /// of each object's state, which `present(self.f)` reads, a write of a
    /// constant sets and `absent` clears (FR-230 "Presence bit").
    pub fn presence_bit(&self) -> bool {
        self.bit
    }

    /// The object type that declares the place's field.
    pub fn owner(&self) -> EffectiveId {
        self.owner.clone()
    }

    /// The declaration key of the object's field the place is under.
    pub fn field(&self) -> &DeclarationKey {
        &self.field
    }

    /// The path from the object to the clock, the object's field first.
    pub fn path(&self) -> &[ClockPlaceStep] {
        &self.path
    }

    /// The `resolved_path` rows of the place's `clock_place` template node,
    /// one for each path step (FSpec FR-322 "Timed-model nodes").
    pub fn resolved_path(&self) -> &[PlaceRow] {
        &self.rows
    }

    /// The place's path written with `.` between its steps.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The most clocks of this place one object holds (FR-230 "Clock
    /// collections", the static clock dimension), `None` when a collection
    /// on its path declares no maximum or the product overflows.
    pub fn bound(&self) -> Option<u64> {
        self.path.iter().try_fold(1_u64, |count, step| match step {
            ClockPlaceStep::Field(_) | ClockPlaceStep::Union(_) => Some(count),
            ClockPlaceStep::Slot(shape) => count.checked_mul((*shape).max()?),
        })
    }

    /// The collection shapes on the place's path, outermost first.
    pub fn slots(&self) -> impl Iterator<Item = &ClockCollectionShape> {
        self.path.iter().filter_map(|step| match step {
            ClockPlaceStep::Slot(shape) => Some(shape),
            ClockPlaceStep::Field(_) | ClockPlaceStep::Union(_) => None,
        })
    }

    fn record(&self) -> CheckedClockField {
        construct::checked_clock_field(
            self.owner.clone(),
            self.field.clone(),
            self.path.clone(),
            self.name.clone(),
            self.bit,
        )
    }

    fn facts(&self) -> ClockFieldFacts {
        ClockFieldFacts {
            aliases: self.aliases.clone(),
            guarded: self.guarded,
            rows: self.rows.clone(),
        }
    }
}

/// An atomic clock constraint `x ~ c` over the clock `x` of `self`, or of the
/// object `self` reaches through the reference fields `via`, its bound exact
/// in the model's unit (FR-230 `ClockConstraint`), beside the site it was
/// read at.
#[derive(Debug, Eq, PartialEq)]
pub struct ClockConstraintDraft {
    pub(super) clock: ClockId,
    pub(super) via: Vec<ClockPlaceStep>,
    pub(super) slots: Vec<ClockSlotRef>,
    /// The slot selector introduced by a quantified read, when present.
    pub(super) binding: Option<ClockElementBinding>,
    pub(super) op: ClockOp,
    pub(super) bound: Rational,
    pub(super) site: TimedSite,
    /// The position of the operation's `Clock` parameter the constraint
    /// reads (FR-230 "Operation parameters").
    pub(super) parameter: Option<usize>,
}

impl ClockConstraintDraft {
    /// A normalized clock constraint read from source at `span`.
    #[expect(
        clippy::too_many_arguments,
        reason = "each argument is one normalized constraint component shared by both routes"
    )]
    #[implements("FR-940-AC-39")]
    pub fn from_parts(
        clock: ClockId,
        via: Vec<ClockPlaceStep>,
        slots: Vec<ClockSlotRef>,
        binding: Option<ClockElementBinding>,
        op: ClockOp,
        bound: Rational,
        span: Span,
        parameter: Option<usize>,
    ) -> Self {
        Self {
            clock,
            via,
            slots,
            binding,
            op,
            bound,
            site: TimedSite::Source(span),
            parameter,
        }
    }

    /// The position of the operation's `Clock` parameter this constrains.
    pub fn parameter(&self) -> Option<usize> {
        self.parameter
    }

    /// The constrained clock of the object holding it.
    pub fn clock(&self) -> ClockId {
        self.clock
    }

    /// The quantifier binding that supplies this constraint's slot terms.
    pub fn binding(&self) -> Option<&ClockElementBinding> {
        self.binding.as_ref()
    }

    /// The span of the constraint as written.
    pub fn site(&self) -> &TimedSite {
        &self.site
    }

    /// The source location when this constraint originated in source.
    pub fn span(&self) -> Option<Span> {
        self.site.source_span()
    }

    /// An exact copy, its bound copied under `exact`.
    pub(crate) fn copy(&self, exact: Exact<'_>) -> Result<Self, Stop> {
        Ok(Self {
            clock: self.clock,
            via: self.via.clone(),
            slots: self.slots.clone(),
            binding: self.binding.clone(),
            op: self.op,
            bound: exact.copy_rational(&self.bound)?,
            site: self.site.clone(),
            parameter: self.parameter,
        })
    }

    /// This constraint with its comparison replaced by `op`, its bound
    /// copied under `exact`.
    pub(crate) fn with_op(&self, op: ClockOp, exact: Exact<'_>) -> Result<Self, Stop> {
        let mut copy = self.copy(exact)?;
        copy.op = op;
        Ok(copy)
    }

    /// The provider's constraint beside its site.
    pub(crate) fn into_pair(self) -> (CheckedClockConstraint, TimedSite) {
        let Self {
            clock,
            via,
            slots,
            binding,
            op,
            bound,
            site,
            parameter,
        } = self;
        (
            construct::checked_clock_constraint(clock, via, slots, binding, op, bound, parameter),
            site,
        )
    }

    /// The provider's record of each constraint, and the site of each.
    pub(super) fn split(drafts: Vec<Self>) -> (Vec<CheckedClockConstraint>, Vec<TimedSite>) {
        drafts.into_iter().map(Self::into_pair).unzip()
    }
}

/// A timed model for one dense time source, whose place nodes, clause nodes
/// and claim constraints S3 fills in after the model is checked.
pub struct TimedModelDraft {
    pub(super) model: String,
    pub(super) model_node: NodeKey,
    pub(super) clocks: Vec<ClockFieldDraft>,
    pub(super) clock_parameters: Vec<CheckedClockParameterRange>,
    pub(super) dimensions: Vec<(EffectiveId, Option<u64>)>,
    pub(super) guards: Vec<CheckedClockGuard>,
    pub(super) resets: Vec<CheckedClockResets>,
    pub(super) invariants: Vec<CheckedTimeInvariant>,
    pub(super) urgency: Vec<CheckedUrgency>,
    pub(super) place_nodes: Vec<NodeKey>,
    /// Everything but the clock facts, which [`Self::publish`] reads off
    /// `clocks`.
    pub(super) facts: TimedModelFacts,
}

impl TimedModelDraft {
    /// The delay tables of an admitted model with required dense clock
    /// places outside collection slots, whose place nodes and clauses a
    /// package reader attaches.
    #[implements("FR-940-AC-29")]
    pub(crate) fn direct_dense(
        model: &AdmittedModel,
        identity: String,
        model_node: NodeKey,
    ) -> Option<Self> {
        let clocks = super::clock_fields(model);
        let dimensions = model
            .object_types()
            .map(|(_, object)| {
                let dimension = clocks
                    .iter()
                    .filter(|clock| model.conforms(object.clone(), clock.owner.clone()))
                    .filter_map(ClockFieldDraft::bound)
                    .try_fold(0_u64, u64::checked_add);
                (object, dimension)
            })
            .collect();
        Some(Self {
            model: identity,
            model_node,
            clocks,
            clock_parameters: Vec::new(),
            dimensions,
            guards: Vec::new(),
            resets: Vec::new(),
            invariants: Vec::new(),
            urgency: Vec::new(),
            place_nodes: Vec::new(),
            facts: TimedModelFacts::default(),
        })
    }

    /// Attach a package reader's bijectively verified clock-place nodes, in
    /// the same order as [`Self::clocks`].
    pub fn with_package_places(mut self, nodes: Vec<NodeKey>) -> Option<Self> {
        if nodes.len() != self.clocks.len()
            || nodes.iter().collect::<BTreeSet<_>>().len() != nodes.len()
        {
            return None;
        }
        self.place_nodes = nodes;
        Some(self)
    }

    /// Retain Clock parameter ranges under the same original operation-frame
    /// rule used by source checking. Reset positions name declared Clock
    /// parameters; every other Clock parameter ranges over all model clocks.
    #[implements("FR-230-AC-13", "FR-230-AC-16", "FR-940-AC-6")]
    pub fn with_package_clock_parameters(
        mut self,
        operations: &[(ClauseOperation, BTreeSet<usize>)],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        for (operation, resets) in operations {
            if resets.iter().any(|position| {
                !operation
                    .declaration()
                    .clock_parameters()
                    .iter()
                    .any(|(actual, _)| actual == position)
            }) {
                return Ok(None);
            }
            let parameters =
                super::operation_clock_parameters(operation, &self.clocks, |position, _| {
                    resets.contains(&position)
                });
            super::note_parameter_ranges(
                &mut self.clock_parameters,
                operation,
                &parameters,
                Exact::new(bounds, storage),
            )?;
        }
        Ok(Some(self))
    }

    /// Attach normalized timed clauses reconstructed from an admitted
    /// package. Every clock reference must point into this model's clock
    /// table; incomplete clause tables are rejected as a whole.
    #[implements("FR-940-AC-39")]
    pub fn with_package_clauses(
        mut self,
        guards: Vec<(CheckedClockGuard, GuardFacts)>,
        resets: Vec<(CheckedClockResets, ResetsFacts)>,
        invariants: Vec<(CheckedTimeInvariant, InvariantFacts)>,
    ) -> Option<Self> {
        let clock_count = self.clocks.len();
        let valid_parameter = |operation: &ClauseOperation, position: usize| {
            operation
                .declaration()
                .clock_parameters()
                .iter()
                .any(|(actual, _)| *actual == position)
        };
        let valid_constraint =
            |constraint: &CheckedClockConstraint, operation: Option<&ClauseOperation>| {
                match constraint.parameter() {
                    Some(position) => {
                        operation.is_some_and(|operation| valid_parameter(operation, position))
                            && constraint.via().is_empty()
                            && constraint.slots().is_empty()
                            && constraint.binding().is_none()
                    }
                    None => {
                        constraint.clock().index() < clock_count
                            && (!constraint.slots().is_empty() || constraint.binding().is_none())
                    }
                }
            };
        if guards.iter().any(|(guard, _)| {
            guard.parts().is_empty()
                || guard.parts().iter().any(|part| {
                    part.clocks()
                        .iter()
                        .any(|constraint| !valid_constraint(constraint, Some(guard.operation())))
                        || part
                            .presences()
                            .iter()
                            .any(|(clock, _)| clock.index() >= clock_count)
                        || part
                            .element_presences()
                            .iter()
                            .any(|(clock, _, _)| clock.index() >= clock_count)
                })
        }) || resets.iter().any(|(table, _)| {
            table
                .drops()
                .iter()
                .any(|clock| clock.index() >= clock_count)
                || table
                    .requires()
                    .iter()
                    .any(|(clock, _)| clock.index() >= clock_count)
                || table.resets().iter().any(|reset| match reset.parameter() {
                    Some(position) => {
                        !valid_parameter(table.operation(), position)
                            || !reset.slots().is_empty()
                            || reset.selection().is_some()
                    }
                    None => reset.clock().index() >= clock_count,
                })
        }) || invariants.iter().any(|(invariant, _)| {
            invariant.alternatives().iter().any(|alternative| {
                alternative
                    .presences()
                    .iter()
                    .any(|(clock, _)| clock.index() >= clock_count)
            }) || invariant
                .bounds()
                .iter()
                .any(|bound| !valid_constraint(bound, None))
        }) {
            return None;
        }
        (self.guards, self.facts.guards) = guards.into_iter().unzip();
        (self.resets, self.facts.resets) = resets.into_iter().unzip();
        (self.invariants, self.facts.invariants) = invariants.into_iter().unzip();
        Some(self)
    }

    /// Attach the urgency declarations projected from the same admitted model.
    #[implements("FR-940-AC-6", "FR-230-AC-53")]
    pub fn with_package_urgencies(mut self, entries: Vec<(CheckedUrgency, UrgencyFacts)>) -> Self {
        (self.urgency, self.facts.urgency) = entries.into_iter().unzip();
        self.facts.urgency_predicates = self.urgency.iter().map(|_| None).collect();
        self
    }

    /// The model alias.
    pub fn model(&self) -> &str {
        &self.model
    }

    /// The model node of the model's state object.
    pub fn model_node(&self) -> &NodeKey {
        &self.model_node
    }

    /// Whether `source` is this model's time source.
    pub fn is_timed_by(&self, source: &ModelTimeSource) -> bool {
        source.model == self.model && source.model_node == self.model_node
    }

    /// The clock fields, in ascending declaration-key order.
    pub fn clocks(&self) -> &[ClockFieldDraft] {
        &self.clocks
    }

    /// Each clock field with its id, in order.
    pub fn clock_fields(&self) -> impl Iterator<Item = (ClockId, &ClockFieldDraft)> {
        self.clocks
            .iter()
            .enumerate()
            .map(|(index, field)| (ClockId::from_index(index), field))
    }

    /// The clock field `id` names.
    pub(crate) fn clock(&self, id: ClockId) -> Option<&ClockFieldDraft> {
        self.clocks.get(id.index())
    }

    /// The model's guards, in clause order.
    pub(crate) fn guards(&self) -> &[CheckedClockGuard] {
        &self.guards
    }

    /// The model's reset tables, in clause order.
    pub(crate) fn resets(&self) -> &[CheckedClockResets] {
        &self.resets
    }

    /// The model's time invariants, in declaration order.
    pub(crate) fn invariants(&self) -> &[CheckedTimeInvariant] {
        &self.invariants
    }

    /// The model's urgency declarations, in declaration order.
    pub(crate) fn urgency(&self) -> &[CheckedUrgency] {
        &self.urgency
    }

    /// The facts recorded beside the model's records so far.
    pub(crate) fn facts(&self) -> &TimedModelFacts {
        &self.facts
    }

    /// The site of each guard part's and time invariant's predicate S3
    /// typed at its own site, with the predicate's spans.
    pub(crate) fn predicate_sites(&self) -> &[(String, fsl_forms::ExpressionSpans)] {
        &self.facts.predicate_sites
    }

    /// Each `urgent when` predicate S3 writes, with its index among the
    /// urgency declarations.
    pub(crate) fn urgency_predicates(&self) -> impl Iterator<Item = (usize, &UrgencyPredicate)> {
        self.facts
            .urgency_predicates
            .iter()
            .enumerate()
            .filter_map(|(index, predicate)| predicate.as_ref().map(|predicate| (index, predicate)))
    }

    /// The facts of the alternatives of the `urgency` declaration at `index`.
    pub(crate) fn urgency_alternative_facts(
        &self,
        index: usize,
    ) -> &[crate::check::source_facts::PredicateFacts] {
        self.facts
            .urgency
            .get(index)
            .map_or(&[][..], |facts| facts.alternatives())
    }

    /// Record the lowered nodes of the model's clauses.
    pub(crate) fn set_clause_nodes(&mut self, nodes: TimedClauseNodes) {
        self.facts.clause_nodes = Some(nodes);
    }

    /// Record each lowered `urgent when` predicate's expression node, by its
    /// index among the urgency declarations.
    pub(crate) fn set_urgency_predicate_nodes(&mut self, nodes: Vec<(usize, NodeKey)>) {
        for (index, node) in nodes {
            if let Some(Some(predicate)) = self.facts.urgency_predicates.get_mut(index) {
                predicate.node = Some(node);
            }
        }
    }

    /// Record the `clock_place` template node of each clock.
    pub(crate) fn set_place_nodes(&mut self, nodes: Vec<NodeKey>) {
        self.place_nodes = nodes;
    }

    /// List a `clock_constraint` node a claim names on a clock of this
    /// model: `false` when `claim`'s place is no clock of this model.
    #[implements("FR-254-AC-14")]
    pub(crate) fn add_claim_constraint(
        &mut self,
        claim: &ClaimConstraint,
        exact: Exact<'_>,
    ) -> Result<bool, Stop> {
        let Some(index) = self
            .place_nodes
            .iter()
            .position(|held| *held == claim.place)
        else {
            return Ok(false);
        };
        self.facts.claim_constraints.push((
            ConstraintNodes {
                target: ConstraintTargetNodes::Place {
                    clock: ClockId::from_index(index),
                    owner: claim.owner.clone(),
                    slots: Vec::new(),
                },
                comparison: claim.comparison,
                bound: exact.copy_rational(&claim.bound)?,
                span: claim.span,
            },
            claim.node.clone(),
        ));
        Ok(true)
    }

    /// Publish the provider's model and the facts beside it.
    pub fn publish(self) -> (CheckedTimedModel, TimedModelFacts) {
        let Self {
            model,
            model_node,
            clocks,
            clock_parameters,
            dimensions,
            guards,
            resets,
            invariants,
            urgency,
            place_nodes,
            mut facts,
        } = self;
        facts.clocks = clocks.iter().map(ClockFieldDraft::facts).collect();
        let record = construct::checked_timed_model(
            model,
            model_node,
            clocks.iter().map(ClockFieldDraft::record).collect(),
            clock_parameters,
            dimensions,
            guards,
            resets,
            invariants,
            urgency,
            place_nodes,
        );
        (record, facts)
    }

    /// The first member no S4 emission writes yet or form the checked
    /// package excludes, with its site (FR-230 "Checked package", FSpec
    /// FR-322 "Clause nodes" and FR-322-AC-267): `None` when S4 writes every
    /// clock place, guard, reset, time invariant, `Clock` parameter and
    /// urgency of the model.
    #[implements("FR-230-AC-70", "FR-940-AC-6")]
    pub fn unwritten(&self) -> Option<(TimedOmission, TimedSite)> {
        use TimedOmission::{Excluded, Unwritten};
        use UnwrittenTimedMember as Member;
        for (at, (guard, facts)) in self.guards.iter().zip(&self.facts.guards).enumerate() {
            for (index, (part, part_facts)) in guard.parts().iter().zip(&facts.parts).enumerate() {
                let Some((part, part_facts, quantifier)) =
                    self.wire_guard_part(guard, part, part_facts)
                else {
                    return Some((Unwritten(Member::QuantifiedClause), facts.site.clone()));
                };
                if !part.elements().is_empty() {
                    return Some((Unwritten(Member::QuantifiedClause), facts.site.clone()));
                }
                if part.clocks().is_empty()
                    && !guard_covered(guard)
                    && !part.empty_collection_branch()
                    && part.element_presences().is_empty()
                {
                    // Located at the disjunct: its data predicate's site.
                    let site = guard_part_site(&self.model, at, index);
                    let site = self
                        .facts
                        .predicate_sites
                        .iter()
                        .find(|(held, _)| *held == site)
                        .and_then(|(_, spans)| spans.span(spans.root()))
                        .map(TimedSite::Source)
                        .unwrap_or_else(|| facts.site.clone());
                    return Some((Excluded(ExcludedClauseForm::DataOnlyDisjunct), site));
                }
                if let Some(found) =
                    part.clocks()
                        .iter()
                        .zip(&part_facts.clocks)
                        .find_map(|(constraint, site)| {
                            (quantifier.is_none())
                                .then(|| unwritten_constraint(constraint))
                                .flatten()
                                .map(|member| (Unwritten(member), site.clone()))
                        })
                {
                    return Some(found);
                }
            }
        }
        for (written, facts) in self.resets.iter().zip(&self.facts.resets) {
            if let Some(span) = facts.write_spans.first() {
                return Some((
                    Excluded(ExcludedClauseForm::CollectionWrite),
                    TimedSite::Source(*span),
                ));
            }
            if !written.drops().is_empty() {
                let site = facts
                    .drop_spans
                    .first()
                    .copied()
                    .map(TimedSite::Source)
                    .unwrap_or_else(|| facts.site.clone());
                return Some((Excluded(ExcludedClauseForm::PresenceDrop), site));
            }
            for (reset, reset_facts) in written.resets().iter().zip(&facts.resets) {
                if reset.parameter().is_some() {
                    continue;
                }
                let slots = self
                    .clock(reset.clock())
                    .map_or(0, |clock| clock.slots().count());
                let condition = reset_facts
                    .selection
                    .as_ref()
                    .and_then(|selection| selection.condition);
                let presence = reset
                    .selection()
                    .is_some_and(|selection| selection.presence_condition());
                let omission = match (reset.selection(), condition) {
                    (None, _) if slots == 0 => continue,
                    // The element each literal selector names is written with one
                    // slot term per level (FR-230-AC-67).
                    (None, _) if reset.slots().len() == slots => continue,
                    // A condition reading the element's presence alone is the
                    // `presence_read` of its place (FSpec `SD-02`).
                    (Some(_), Some(_)) if presence && slots == 1 => continue,
                    (Some(_), Some(span)) => {
                        return Some(if presence {
                            (Unwritten(Member::ElementReset), TimedSite::Source(span))
                        } else {
                            (
                                Excluded(ExcludedClauseForm::ElementDataSelection),
                                TimedSite::Source(span),
                            )
                        });
                    }
                    (Some(_), None) if slots == 1 => continue,
                    (None, _) | (Some(_), None) => Unwritten(Member::ElementReset),
                };
                return Some((omission, reset_facts.site.clone()));
            }
        }
        for (invariant, facts) in self.invariants.iter().zip(&self.facts.invariants) {
            if invariant.bounds().iter().any(|bound| {
                unwritten_constraint(bound).is_some()
                    && !bound
                        .binding()
                        .is_some_and(|binding| invariant.binders().contains(binding))
            }) {
                return Some((Unwritten(Member::QuantifiedClause), facts.site.clone()));
            }
        }
        self.urgency
            .iter()
            .zip(&self.facts.urgency_predicates)
            .zip(&self.facts.urgency)
            .find(|((urgency, predicate), _)| {
                matches!(urgency, CheckedUrgency::When { .. }) && predicate.is_none()
            })
            .map(|(_, facts)| {
                (
                    Unwritten(Member::ElementPresence),
                    TimedSite::Source(facts.span),
                )
            })
    }
}

/// Why S4 does not write `constraint` yet, `None` when it does: a constraint
/// on a clock of a collection's element, which a quantified clause reads.
fn unwritten_constraint(constraint: &CheckedClockConstraint) -> Option<UnwrittenTimedMember> {
    if constraint.parameter().is_some() {
        return None;
    }
    constraint
        .slots()
        .contains(&ClockSlotRef::Family)
        .then_some(UnwrittenTimedMember::QuantifiedClause)
}
