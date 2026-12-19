// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-230, FSpec FR-322 "Clause nodes": lower the terms a timed model's
//! guards, resets and time invariants name into checked nodes, which the
//! emitter's `clock_guard`, `clock_reset`, `time_invariant` and
//! `clock_constraint` nodes reference.
//!
//! A clause names its operation by the operation's no-point
//! `state`/`operation_anchor` (FSpec FR-342-AC-11), the anchor a point-free
//! `pre` or `post` clause already binds, so the reference adds no
//! occurrence. The owner term of a place is `self`, a `parameter` node at
//! level 0 typed `Reference<T>`, `T` the clause's context. A guard part's or
//! a time invariant's predicate is the Boolean `expression` node of its
//! data predicate, lowered at its own site so that its nodes are located,
//! or of `true` when it reads no data. A predicate whose root is a value (a
//! literal, or a read of a parameter) is wrapped in an
//! `expression`/`reference` node, as FSpec's clause fixture writes `true`.
//! A reset by selection binds its element by a `parameter` node of the
//! slot's selector domain, `Integer`, which is its one slot term.

use filament_checked::model::operation::ClauseOperation;
use filament_checked::model::timed::{ClockCollectionShape, ClockPlaceStep};
use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_exact::{EffectiveId, NodeKey, Rational, Value, ValueType};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_foundation::Span;
use ix_trace_rs::implements;

use super::{refuse, require_admitted, Binder, Binders, Lowering};
use crate::check::family::OccurrenceRole;

use crate::check::node_key::{
    Binding, BindingValue, BodyTerm, GroupMember, GroupTerm, LeafTerm, LiteralValue, MemberTerm,
    NodeTag, Operation, TupleMember, TupleTerm,
};
use crate::check::refusal::{CheckCause, KeyFault, SemanticCheckRefusal};
use crate::check::source_facts::{PredicateFacts, TimedSite};
use crate::check::timed_model::{
    ClockFieldDraft, ConstraintNodes, ConstraintTargetNodes, GuardNodes, InvariantNodes, PartNodes,
    ResetNodes, ResetTargetNodes, TimedClauseNodes, TimedModelDraft,
};
use crate::value::member::{AcceptedPoint, Member};
use filament_checked::model::semantic_graph::Operator;
use filament_checked::model::task::ClockOp;
use filament_checked::model::timed::ClockId;
use filament_checked::model::timed::{
    CheckedClockAlternative, CheckedClockConstraint, CheckedTimedPredicate, ClockElementBinding,
    ClockSlotRef,
};

/// What [`Lowering::timed_clauses`] reads beside the model.
pub(crate) struct TimedClauseInput<'a> {
    /// The checked model, which [`TimedModelDraft::unwritten`] admits.
    pub(crate) model: &'a TimedModelDraft,
    /// Each state clause's root location, by its index among the unit's
    /// state clauses.
    pub(crate) clause_locations: &'a [Location],
    /// The location of the model's time declaration, where the nodes of a
    /// bound of a `max` constraint on clocks are located.
    pub(crate) declaration: &'a Location,
    /// The root location of a guard part's predicate site, by guard and
    /// part.
    pub(crate) part_site: &'a dyn Fn(usize, usize) -> Location,
    /// The root location of a time invariant's alternative's predicate
    /// site, by invariant and alternative.
    pub(crate) invariant_site: &'a dyn Fn(usize, usize) -> Location,
}

/// One `clock_constraint` node a claim's `clock_predicate` names: its
/// `clock_place` template node and what it holds, which the timed model's
/// root lists.
#[derive(Debug)]
pub(crate) struct ClaimConstraint {
    pub(crate) place: NodeKey,
    pub(crate) owner: NodeKey,
    pub(crate) comparison: ClockOp,
    pub(crate) bound: Rational,
    pub(crate) span: Span,
    pub(crate) node: NodeKey,
}

/// What a claim's `clock_constraint` constrains and compares.
pub(super) struct ClaimConstraintInput<'a> {
    /// The object type declaring the clock's field.
    pub(super) declaring: EffectiveId,
    /// The clock's path from that type.
    pub(super) path: &'a [ClockPlaceStep],
    /// The `parameter` node of the claim's `over` parameter.
    pub(super) owner: NodeKey,
    /// The comparison.
    pub(super) comparison: ClockOp,
    /// The bound, in the model's time unit.
    pub(super) bound: &'a Rational,
    /// The unit node of the model's time unit.
    pub(super) unit: NodeKey,
    /// The constraint's span as written.
    pub(super) span: Span,
}

/// One clock place's `clock_place` template node (FSpec FR-322
/// "Timed-model nodes"), which a `presence_read` and a clause name.
#[derive(Clone, Debug)]
pub(crate) struct TimedPlace {
    /// The object type declaring the place's field.
    owner: EffectiveId,
    /// The place's path from its owner.
    path: Vec<ClockPlaceStep>,
    /// The template node.
    node: NodeKey,
}

impl Lowering<'_> {
    /// The `clock_constraint` node (FSpec FR-322 "Clause nodes", kind
    /// `place`) of one atomic constraint of a claim predicate: exactly
    /// `kind`, `place`, `owner`, the empty `slots`, `comparison` and `bound`.
    /// Equal constraints are one node.
    #[implements("FR-254-AC-14")]
    pub(super) fn claim_constraint(
        &mut self,
        input: &ClaimConstraintInput<'_>,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let place = self
            .timed_place(input.declaring.clone(), input.path)
            .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))?;
        let comparison = match input.comparison {
            ClockOp::Less => "lt",
            ClockOp::LessOrEqual => "le",
            ClockOp::Equal => "eq",
            ClockOp::GreaterOrEqual => "ge",
            ClockOp::Greater => "gt",
        };
        let body = BodyTerm::aggregate(vec![
            MemberTerm::bound("kind", self.text_literal("place", location)?),
            MemberTerm::bound("place", LeafTerm::reference(place.clone())),
            MemberTerm::bound("owner", LeafTerm::reference(input.owner.clone())),
            MemberTerm::binding("slots", BindingValue::Tuple(TupleTerm::new(Vec::new()))),
            MemberTerm::bound("comparison", self.text_literal(comparison, location)?),
            MemberTerm::bound(
                "bound",
                LeafTerm::literal(
                    input.unit.clone(),
                    LiteralValue::ClockBound(
                        self.exact()
                            .copy_rational(&input.bound)
                            .and_then(|bound| self.exact().retain(bound))
                            .map_err(super::stopped(location))?,
                    ),
                ),
            ),
        ]);
        let node = self.insert(
            location,
            NodeTag::TimedModel,
            "clock_constraint",
            None,
            None,
            body,
        )?;
        if !self.claim_constraints.iter().any(|held| held.node == node) {
            self.record(node.clone(), OccurrenceRole::Expression, location.clone())?;
            self.claim_constraints.push(ClaimConstraint {
                place,
                owner: input.owner.clone(),
                comparison: input.comparison,
                bound: self
                    .exact()
                    .copy_rational(&input.bound)
                    .map_err(super::stopped(location))?,
                span: input.span,
                node: node.clone(),
            });
        }
        Ok(node)
    }

    /// The constraints claims named so far.
    pub(crate) fn claim_constraints(&self) -> &[ClaimConstraint] {
        &self.claim_constraints
    }

    /// Lower the terms of every guard, reset and time invariant of
    /// `input.model`, one guard for each guarded operation.
    #[implements("FR-230-AC-70", "FR-940-AC-6")]
    pub(crate) fn timed_clauses(
        &mut self,
        input: &TimedClauseInput<'_>,
    ) -> Result<TimedClauseNodes, SemanticCheckRefusal> {
        let model = input.model;
        // Every guard and reset is of a state clause of the unit.
        let clause_at = |index: usize| {
            input
                .clause_locations
                .get(index)
                .ok_or_else(|| super::fault(input.declaration, KeyFault::UnkeyableRequirements))
        };
        // FSpec FR-342 "Point-bound timed clauses": an operation's guard is
        // point-bound when any clause it holds is, and then holds every clause
        // of the operation, so the anchor is decided once for each operation
        // over all its clauses; likewise for its resets.
        let guard_anchors = self.operation_anchors(
            model
                .guards()
                .iter()
                .zip(model.facts().guards())
                .map(|(guard, facts)| (guard.operation(), facts.index(), facts.point())),
            &clause_at,
        )?;
        let reset_anchors = self.operation_anchors(
            model
                .resets()
                .iter()
                .zip(model.facts().resets())
                .map(|(written, facts)| (written.operation(), facts.index(), facts.point())),
            &clause_at,
        )?;
        let mut guards = Vec::with_capacity(model.guards().len());
        for (at, (guard, guard_facts)) in model
            .guards()
            .iter()
            .zip(model.facts().guards())
            .enumerate()
        {
            let location = clause_at(guard_facts.index())?;
            let context = guard_facts.context().clone();
            let operation = self.clause_anchor(guard.operation(), location)?;
            let point_anchor = guard_anchors
                .iter()
                .find(|(held, _)| *held == operation)
                .map(|(_, anchor)| anchor.clone());
            let mut parts = Vec::with_capacity(guard.parts().len());
            // A covered guard is its always-holding part: the disjuncts that
            // constrain no clock add nothing (FSpec `GJ-03`).
            let covered = crate::check::guard_covered(guard);
            for (index, (part, part_facts)) in
                guard.parts().iter().zip(guard_facts.parts()).enumerate()
            {
                if covered && part.clocks().is_empty() {
                    continue;
                }
                let (part, part_facts, quantifier) = model
                    .wire_guard_part(guard, part, part_facts)
                    .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))?;
                // A part with no data predicate has no site of its own: its
                // presences are located at the clause.
                let site = match part.data() {
                    Some(_) => (input.part_site)(at, index),
                    None => location.clone(),
                };
                let slot_binders = self.timed_slot_binders(
                    part.binders(),
                    quantifier.map(|(_, name)| name),
                    location,
                )?;
                let mut conjuncts =
                    self.self_presences(model.clocks(), part.presences(), context.clone(), &site)?;
                conjuncts.extend(self.element_presences(
                    model.clocks(),
                    part.element_presences(),
                    &slot_binders,
                    context.clone(),
                    &site,
                )?);
                if let Some(data) = part.data() {
                    conjuncts.push(
                        self.timed_predicate(
                            data,
                            part_facts
                                .data()
                                .map_or(&[][..], PredicateFacts::slot_names),
                            &site,
                        )?,
                    );
                }
                let predicate = match self.conjunction(&conjuncts, &site)? {
                    Some(predicate) => predicate,
                    None => self.timed_true(location)?,
                };
                let binders = slot_binders
                    .iter()
                    .map(|(_, parameter)| parameter.clone())
                    .collect();
                let constraints = part
                    .clocks()
                    .iter()
                    .zip(part_facts.clocks())
                    .map(|(constraint, constraint_site)| {
                        self.constraint_nodes(
                            constraint,
                            constraint_site,
                            context.clone(),
                            guard.operation(),
                            location,
                            &slot_binders,
                        )
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                parts.push(PartNodes {
                    predicate,
                    binders,
                    quantifier: quantifier.map(|(kind, _)| kind),
                    constraints,
                });
            }
            // FSpec FR-322 "Clause nodes": one `clock_guard` for each
            // operation anchor. A second guarded precondition of the same
            // operation conjoins with the first: each part of the one guard
            // is a part of each, its predicate their conjunction and its
            // constraints both lists.
            match guards
                .iter_mut()
                .find(|held: &&mut GuardNodes| held.operation == operation)
            {
                Some(held) => {
                    held.parts = self.guard_product(&held.parts, &parts, location)?;
                }
                None => guards.push(GuardNodes {
                    operation,
                    point_anchor,
                    span: guard_facts
                        .span()
                        .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))?,
                    parts,
                }),
            }
        }
        let mut resets = Vec::new();
        for (written, written_facts) in model.resets().iter().zip(model.facts().resets()) {
            let location = clause_at(written_facts.index())?;
            let context = written_facts.context().clone();
            let operation = self.clause_anchor(written.operation(), location)?;
            let point_anchor = reset_anchors
                .iter()
                .find(|(held, _)| *held == operation)
                .map(|(_, anchor)| anchor.clone());
            for (reset, reset_facts) in written.resets().iter().zip(written_facts.resets()) {
                let target = match reset.parameter() {
                    Some(position) => ResetTargetNodes::Parameter {
                        parameter: clock_parameter_name(written.operation(), position, location)?,
                    },
                    None if !reset.slots().is_empty() => {
                        // A reset of the element each literal selector names
                        // (FR-230 "Selection"): one slot term for each
                        // collection level, no binder, condition `true`.
                        let owner = self.timed_self(context.clone(), location)?;
                        let slots = reset
                            .slots()
                            .iter()
                            .map(|slot| self.slot_literal_node(*slot, location))
                            .collect::<Result<Vec<_>, _>>()?;
                        ResetTargetNodes::Place {
                            clock: reset.clock(),
                            owner,
                            slots,
                            binders: Vec::new(),
                            condition: self.timed_true(location)?,
                        }
                    }
                    None => {
                        let owner = self.timed_self(context.clone(), location)?;
                        let binders = match reset.selection() {
                            None => Vec::new(),
                            Some(selection) => {
                                let integer = self.type_node(&ValueType::Integer, location)?;
                                vec![self.parameter(selection.binder(), 0, integer, location)?]
                            }
                        };
                        // A selection by `present(e)` resets the held
                        // elements that are present: its condition is the
                        // `presence_read` of the element's place (FSpec
                        // `SD-02`); every other reset holds under `true`.
                        let condition = match reset.selection() {
                            Some(selection) if selection.presence_condition() => {
                                let clock =
                                    model.clocks().get(reset.clock().index()).ok_or_else(|| {
                                        super::fault(location, KeyFault::UnkeyableRequirements)
                                    })?;
                                let place =
                                    self.timed_place(clock.owner(), clock.path()).ok_or_else(
                                        || super::fault(location, KeyFault::UnkeyableRequirements),
                                    )?;
                                self.presence_read(place, owner.clone(), &binders, location)?
                            }
                            _ => self.timed_true(location)?,
                        };
                        ResetTargetNodes::Place {
                            clock: reset.clock(),
                            owner,
                            slots: binders.clone(),
                            binders,
                            condition,
                        }
                    }
                };
                resets.push(ResetNodes {
                    operation: operation.clone(),
                    point_anchor: point_anchor.clone(),
                    target,
                    value: self
                        .exact()
                        .copy_rational(reset.value())
                        .map_err(super::stopped(location))?,
                    span: reset_facts
                        .span()
                        .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))?,
                });
            }
        }
        let mut invariants = Vec::with_capacity(model.invariants().len());
        for (at, (invariant, invariant_facts)) in model
            .invariants()
            .iter()
            .zip(model.facts().invariants())
            .enumerate()
        {
            let predicate = if invariant.from_bound() {
                self.timed_true(input.declaration)?
            } else {
                let sites: Vec<Location> = (0..invariant.alternatives().len())
                    .map(|alternative| (input.invariant_site)(at, alternative))
                    .collect();
                self.timed_state(
                    model.clocks(),
                    invariant.context().clone(),
                    invariant.alternatives(),
                    invariant_facts.alternatives(),
                    &sites,
                )?
            };
            let slot_binders =
                self.timed_slot_binders(invariant.binders(), None, input.declaration)?;
            let binders = slot_binders
                .iter()
                .map(|(_, parameter)| parameter.clone())
                .collect();
            let bounds = invariant
                .bounds()
                .iter()
                .zip(invariant_facts.bounds())
                .map(|(bound, bound_site)| {
                    self.place_constraint(
                        bound,
                        bound_site,
                        invariant.context().clone(),
                        input.declaration,
                        &slot_binders,
                    )
                })
                .collect::<Result<Vec<_>, _>>()?;
            invariants.push(InvariantNodes {
                predicate,
                binders,
                bounds,
                span: invariant_facts.span().ok_or_else(|| {
                    super::fault(input.declaration, KeyFault::UnkeyableRequirements)
                })?,
            });
        }
        Ok(TimedClauseNodes {
            guards,
            resets,
            invariants,
        })
    }

    /// Lower the original slot binders in order. An atomic family's name is
    /// the authored name retained by S3; native binding identities stay opaque.
    #[implements("FR-230-AC-55", "FR-230-AC-56", "FR-230-AC-70")]
    fn timed_slot_binders(
        &mut self,
        bindings: &[ClockElementBinding],
        authored: Option<&str>,
        location: &Location,
    ) -> Result<Vec<(ClockElementBinding, NodeKey)>, SemanticCheckRefusal> {
        if bindings.is_empty() {
            return Ok(Vec::new());
        }
        let integer = self.type_node(&ValueType::Integer, location)?;
        bindings
            .iter()
            .enumerate()
            .map(|(level, binding)| {
                let parameter = self.parameter(
                    authored.unwrap_or_else(|| binding.name()),
                    level,
                    integer.clone(),
                    location,
                )?;
                Ok((binding.clone(), parameter))
            })
            .collect()
    }

    /// The no-point `operation_anchor` of `operation`, which a point-free
    /// clause naming it binds at `location` with its `anchor` occurrence.
    fn clause_anchor(
        &mut self,
        operation: &ClauseOperation,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let anchor = super::AnchorInput {
            declaring: operation.declaring().clone(),
            operation: operation.declaration(),
            location,
            reference: location,
        };
        Ok(self.operation_anchor(&anchor, None, location)?.anchor)
    }

    /// The parts of two guards of one operation conjoined: each part of the
    /// first with each of the second, as one guard holding both.
    #[implements("FR-230-AC-5", "FR-940-AC-6")]
    fn guard_product(
        &mut self,
        held: &[PartNodes],
        parts: &[PartNodes],
        location: &Location,
    ) -> Result<Vec<PartNodes>, SemanticCheckRefusal> {
        let mut product = Vec::with_capacity(held.len() * parts.len());
        for left in held {
            for right in parts {
                if left.quantifier.is_some() || right.quantifier.is_some() {
                    return Err(super::fault(location, KeyFault::UnkeyableRequirements));
                }
                let predicate = if self.is_truth(left.predicate.clone()) {
                    right.predicate.clone()
                } else if self.is_truth(right.predicate.clone())
                    || left.predicate == right.predicate
                {
                    left.predicate.clone()
                } else {
                    self.connective(
                        "filament.op.boolean.and",
                        left.predicate.clone(),
                        right.predicate.clone(),
                        location,
                    )?
                };
                let exact = self.exact();
                let constraints = left
                    .constraints
                    .iter()
                    .chain(&right.constraints)
                    .map(|constraint| constraint.copy(exact))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(super::stopped(location))?;
                let mut binders = left.binders.clone();
                for binder in &right.binders {
                    if !binders.contains(binder) {
                        binders.push(binder.clone());
                    }
                }
                let part = PartNodes {
                    predicate,
                    binders,
                    quantifier: None,
                    constraints,
                };
                if !product.contains(&part) {
                    product.push(part);
                }
            }
        }
        Ok(product)
    }

    /// The point anchor of each operation among `clauses`, one for each
    /// operation: the first clause of an operation that binds a point decides
    /// it.
    fn operation_anchors<'c>(
        &mut self,
        clauses: impl Iterator<Item = (&'c ClauseOperation, usize, Option<&'c AcceptedPoint>)>,
        clause_at: &dyn Fn(usize) -> Result<&'c Location, SemanticCheckRefusal>,
    ) -> Result<Vec<(NodeKey, NodeKey)>, SemanticCheckRefusal> {
        let mut anchors: Vec<(NodeKey, NodeKey)> = Vec::new();
        for (operation, index, point) in clauses {
            let location = clause_at(index)?;
            let node = self.clause_anchor(operation, location)?;
            if anchors.iter().any(|(held, _)| *held == node) {
                continue;
            }
            if let Some(anchor) = self.point_anchor(operation, point, location)? {
                anchors.push((node, anchor));
            }
        }
        Ok(anchors)
    }

    /// FSpec FR-342-AC-13: the point-qualified `operation_anchor` a
    /// point-bound guard or reset names by its final `point_anchor` binding,
    /// the anchor its state clause binds; `None` for a point-free clause. The
    /// clause names it already, so the reference adds no occurrence.
    fn point_anchor(
        &mut self,
        operation: &ClauseOperation,
        point: Option<&AcceptedPoint>,
        location: &Location,
    ) -> Result<Option<NodeKey>, SemanticCheckRefusal> {
        let Some(point) = point else {
            return Ok(None);
        };
        let anchor = super::AnchorInput {
            declaring: operation.declaring().clone(),
            operation: operation.declaration(),
            location,
            reference: location,
        };
        Ok(Some(
            self.operation_anchor(&anchor, Some(point), location)?
                .anchor,
        ))
    }

    /// The nodes of a guard part's constraint.
    fn constraint_nodes(
        &mut self,
        constraint: &CheckedClockConstraint,
        site: &TimedSite,
        context: EffectiveId,
        operation: &ClauseOperation,
        location: &Location,
        slot_binders: &[(ClockElementBinding, NodeKey)],
    ) -> Result<ConstraintNodes, SemanticCheckRefusal> {
        match constraint.parameter() {
            Some(position) => Ok(ConstraintNodes {
                target: ConstraintTargetNodes::Parameter {
                    operation: self.clause_anchor(operation, location)?,
                    parameter: clock_parameter_name(operation, position, location)?,
                },
                comparison: constraint.op(),
                bound: self
                    .exact()
                    .copy_rational(constraint.bound())
                    .map_err(super::stopped(location))?,
                span: site
                    .source_span()
                    .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))?,
            }),
            None => self.place_constraint(constraint, site, context, location, slot_binders),
        }
    }

    /// The nodes of a constraint on a clock of `self`, an object of
    /// `context`.
    fn place_constraint(
        &mut self,
        constraint: &CheckedClockConstraint,
        site: &TimedSite,
        context: EffectiveId,
        location: &Location,
        slot_binders: &[(ClockElementBinding, NodeKey)],
    ) -> Result<ConstraintNodes, SemanticCheckRefusal> {
        let slots = if let Some(binding) = constraint.binding() {
            constraint
                .slots()
                .iter()
                .map(|_| {
                    slot_binders
                        .iter()
                        .find(|(held, _)| held == binding)
                        .map(|(_, key)| key.clone())
                        .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))
                })
                .collect::<Result<Vec<_>, _>>()?
        } else {
            constraint
                .slots()
                .iter()
                .enumerate()
                .map(|(ordinal, slot)| match slot {
                    ClockSlotRef::Held(index) => {
                        let span = site.selector_spans().get(ordinal).ok_or_else(|| {
                            super::fault(location, KeyFault::UnkeyableRequirements)
                        })?;
                        let site = crate::check::timed_model::site_location(
                            &crate::check::timed_model::clock_selector_site(&context, *span),
                        );
                        let key = self.slot_literal_node(*index, &site)?;
                        self.record(key.clone(), OccurrenceRole::Generated, site)?;
                        Ok(key)
                    }
                    ClockSlotRef::Family => {
                        Err(super::fault(location, KeyFault::UnkeyableRequirements))
                    }
                })
                .collect::<Result<Vec<_>, _>>()?
        };
        Ok(ConstraintNodes {
            target: ConstraintTargetNodes::Place {
                clock: constraint.clock(),
                owner: self.timed_owner(context, constraint.via(), location)?,
                slots,
            },
            comparison: constraint.op(),
            bound: self
                .exact()
                .copy_rational(constraint.bound())
                .map_err(super::stopped(location))?,
            span: site
                .source_span()
                .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))?,
        })
    }

    /// The owner term of a clock `self` reaches through the reference
    /// fields `via` (FR-230-AC-10's `self.peer`): `self`, then for each
    /// field the `filament.op.model.deref` of the reference so far, typed at
    /// its object type's model node, and over it the `record.project` of the
    /// field, typed `Reference<T>`, as S3 lowers an attribute read.
    fn timed_owner(
        &mut self,
        context: EffectiveId,
        via: &[ClockPlaceStep],
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let mut owner = self.timed_self(context.clone(), location)?;
        let mut at = context;
        for step in via {
            let unreachable = || super::fault(location, KeyFault::UnkeyableRequirements);
            let ClockPlaceStep::Field(name) = step else {
                return Err(unreachable());
            };
            let next = self
                .models
                .iter()
                .find_map(|model| model.referenced_object(at.clone(), name))
                .ok_or_else(unreachable)?;
            let object = self.object_node(at, location)?;
            let dereferenced = self.typed_application(
                location,
                object.clone(),
                Operator::Deref,
                Operation::plain("filament.op.model.deref"),
                vec![MemberTerm::Leaf(LeafTerm::reference(owner))],
            )?;
            let field_type = self.type_node(&ValueType::Reference(next.clone()), location)?;
            self.record(field_type.clone(), OccurrenceRole::Type, location.clone())?;
            let name = super::identifier(name.as_str(), location, self.exact())?;
            let read = self.typed_application(
                location,
                field_type,
                Operator::Query,
                Operation {
                    member: Some(Member::Field {
                        declaration: object,
                        name,
                        explicit_deref: None,
                        population: None,
                    }),
                    ..Operation::plain("filament.op.record.project")
                },
                vec![MemberTerm::Leaf(dereferenced)],
            )?;
            owner = read.key().ok_or_else(unreachable)?;
            at = next;
        }
        Ok(owner)
    }

    /// `self`: the `parameter` node at level 0 typed `Reference<context>`.
    fn timed_self(
        &mut self,
        context: EffectiveId,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let self_type = self.type_node(&ValueType::Reference(context), location)?;
        self.record(self_type.clone(), OccurrenceRole::Type, location.clone())?;
        self.parameter("self", 0, self_type, location)
    }

    /// The Boolean `expression` node of `predicate`, typed at `site`: each
    /// slot the body reads is a `parameter` node at its level.
    fn timed_predicate(
        &mut self,
        predicate: &CheckedTimedPredicate,
        slot_names: &[String],
        site: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let Some(body) = predicate.body() else {
            return Err(super::union_fault(
                site,
                "source-timed-predicate-has-checked-body",
            ));
        };
        let mut scope = Vec::new();
        for (slot, (name, value_type)) in predicate.parameters().iter().enumerate() {
            if !body.reads_local(slot) {
                continue;
            }
            let semantic_type = self.binder_type(value_type, None, site)?;
            self.record(semantic_type.clone(), OccurrenceRole::Type, site.clone())?;
            let parameter = self.parameter(name, slot, semantic_type.clone(), site)?;
            scope.push(Binder {
                slot,
                parameter: parameter.into(),
                semantic_type: semantic_type.into(),
            });
        }
        let mut binders = Binders::new(slot_names, &scope);
        let term = self.expression(body.root(), &mut binders)?;
        let key = term
            .key()
            .ok_or_else(|| super::fault(site, KeyFault::UnkeyableRequirements))?;
        self.boolean_expression(key, site)
    }

    /// The `expression` node of the predicate `true`.
    fn timed_true(&mut self, location: &Location) -> Result<NodeKey, SemanticCheckRefusal> {
        let boolean = self.type_node(&ValueType::Boolean, location)?;
        let literal = self.insert(
            location,
            NodeTag::Value,
            "literal",
            Some(boolean.clone()),
            None,
            BodyTerm::literal(boolean, LiteralValue::Boolean(true)),
        )?;
        self.record(
            literal.clone(),
            OccurrenceRole::Expression,
            location.clone(),
        )?;
        self.boolean_expression(literal, location)
    }

    /// The `expression` node of the Boolean connective `identity` over
    /// `left` and `right`.
    fn connective(
        &mut self,
        identity: &str,
        left: NodeKey,
        right: NodeKey,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let boolean = self.type_node(&ValueType::Boolean, location)?;
        let term = self.typed_application(
            location,
            boolean,
            Operator::Binary,
            Operation::plain(identity),
            vec![
                MemberTerm::Leaf(LeafTerm::reference(left)),
                MemberTerm::Leaf(LeafTerm::reference(right)),
            ],
        )?;
        term.key()
            .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))
    }

    /// The `and` of `conjuncts`, left to right; `None` for none.
    fn conjunction(
        &mut self,
        conjuncts: &[NodeKey],
        location: &Location,
    ) -> Result<Option<NodeKey>, SemanticCheckRefusal> {
        let Some((first, rest)) = conjuncts.split_first() else {
            return Ok(None);
        };
        let mut joined = first.clone();
        for conjunct in rest {
            joined = self.connective(
                "filament.op.boolean.and",
                joined,
                conjunct.clone(),
                location,
            )?;
        }
        Ok(Some(joined))
    }

    /// Whether `key` is the node [`Self::timed_true`] writes: the
    /// `expression`/`reference` node over the literal `true`.
    fn is_truth(&self, key: NodeKey) -> bool {
        let content = |key: NodeKey| self.graph.nodes.get(&key).map(|node| &node.content);
        let Some(wrapper) = content(key) else {
            return false;
        };
        let BodyTerm::Leaf(LeafTerm::Reference { target }) = &wrapper.body else {
            return false;
        };
        wrapper.node_tag == NodeTag::Expression
            && target
                .admitted()
                .cloned()
                .and_then(content)
                .is_some_and(|literal| {
                    matches!(
                        &literal.body,
                        BodyTerm::Leaf(LeafTerm::Literal {
                            value: LiteralValue::Boolean(true),
                            ..
                        })
                    )
                })
    }

    /// For each step of `clock`'s path, the key type of the map it selects an
    /// entry of (a map slot step), read from the declared type of the field
    /// holding the place and followed down the path; `None` for any other
    /// step.
    #[ix_trace_rs::string_edge]
    fn map_key_types(
        &self,
        clock: &ClockFieldDraft,
        location: &Location,
    ) -> Result<Vec<Option<ValueType>>, SemanticCheckRefusal> {
        use filament_semantic_value::declaration::{CompositeShape, FieldDeclaration};
        let types = self.scope.types();
        let (bounds, storage) = (self.exec.bounds(), self.exec.storage());
        let stopped = super::stopped(location);
        let mut keys: Vec<Option<ValueType>> = clock.path().iter().map(|_| None).collect();
        let Some(ClockPlaceStep::Field(field)) = clock.path().first() else {
            return Ok(keys);
        };
        let owner = clock.owner();
        // A map-valued clock field is no ordinary attribute of its object:
        // its key type comes from the model's own record of the place.
        if let [_, ClockPlaceStep::Slot(shape)] = clock.path() {
            if shape.is_map() {
                keys[1] = self.clock_map_key_type(&owner, field, location)?;
                return Ok(keys);
            }
        }
        let Some(mut current) = types.object_type_ref(&owner).and_then(|object| {
            object
                .attributes()
                .iter()
                .find(|attribute| attribute.name() == field)
                .map(FieldDeclaration::value_type)
        }) else {
            return Ok(keys);
        };
        for (index, step) in clock.path().iter().enumerate().skip(1) {
            while let ValueType::Option(option) = current {
                current = option.payload();
            }
            current = match (step, current) {
                (ClockPlaceStep::Slot(shape), ValueType::Map(map)) if shape.is_map() => {
                    keys[index] = Some(map.key().checked_copy(bounds, storage).map_err(&stopped)?);
                    map.values()
                }
                (ClockPlaceStep::Slot(_), ValueType::Collection(collection)) => {
                    collection.element()
                }
                (ClockPlaceStep::Field(name), ValueType::Composite(handle)) => {
                    match types
                        .composite(handle, bounds, storage)
                        .map_err(&stopped)?
                        .map(|c| c.shape())
                    {
                        Some(CompositeShape::Record(fields)) => {
                            let Some(found) = fields.iter().find(|f| f.name() == name) else {
                                return Ok(keys);
                            };
                            found.value_type()
                        }
                        Some(CompositeShape::Tuple(positions)) => {
                            let Some(position) = name
                                .parse::<usize>()
                                .ok()
                                .and_then(|position| {
                                    self.scope.tuple_data_position(handle, position)
                                })
                                .and_then(|position| positions.get(position))
                            else {
                                return Ok(keys);
                            };
                            position
                        }
                        _ => return Ok(keys),
                    }
                }
                (ClockPlaceStep::Union(case), ValueType::Composite(handle)) => {
                    let Some(CompositeShape::Union(members)) = types
                        .composite(handle, bounds, storage)
                        .map_err(&stopped)?
                        .map(|c| c.shape())
                    else {
                        return Ok(keys);
                    };
                    let Some(member) = members.iter().find(|member| member.identifier() == case)
                    else {
                        return Ok(keys);
                    };
                    let [payload] = member.positions() else {
                        return Ok(keys);
                    };
                    payload
                }
                _ => return Ok(keys),
            };
        }
        Ok(keys)
    }

    /// The `clock_place` template node of every clock of `clocks`, the
    /// clocks of the timed model whose model node is `model_node`, located
    /// at the model's time declaration `location` (FSpec FR-322
    /// "Timed-model nodes"): exactly `model`, `path` and `resolved_path`,
    /// a map slot's selector names its key type and other slots name the
    /// `Integer` type node. The place is self-typed, and retained for
    /// `presence_read` and for clauses that name it.
    #[ix_trace_rs::string_edge]
    #[implements("FR-230-AC-79")]
    pub(crate) fn clock_places(
        &mut self,
        clocks: &[ClockFieldDraft],
        model_node: NodeKey,
        location: &Location,
    ) -> Result<Vec<NodeKey>, SemanticCheckRefusal> {
        if clocks.is_empty() {
            return Ok(Vec::new());
        }
        let integer = self.scalar("integer", location)?;
        let count = |value: u64| LeafTerm::literal(integer.clone(), LiteralValue::Count(value));
        let group = |members: Vec<(&str, LeafTerm)>| {
            TupleMember::Group(GroupTerm::new(
                members
                    .into_iter()
                    .map(|(name, leaf)| GroupMember::Binding(Binding::new(name, leaf)))
                    .collect(),
            ))
        };
        let mut nodes = Vec::with_capacity(clocks.len());
        for clock in clocks {
            let mut path = Vec::with_capacity(clock.path().len());
            let keys = self.map_key_types(clock, location)?;
            for (index, step) in clock.path().iter().enumerate() {
                let members = match step {
                    ClockPlaceStep::Field(name) => match name.parse::<u64>() {
                        Ok(position) => vec![
                            ("kind", self.text_literal("tuple", location)?),
                            ("index", count(position)),
                        ],
                        Err(_) => vec![
                            ("kind", self.text_literal("field", location)?),
                            ("name", self.text_literal(name, location)?),
                        ],
                    },
                    ClockPlaceStep::Union(case) => vec![
                        ("kind", self.text_literal("union", location)?),
                        ("case", self.text_literal(case, location)?),
                    ],
                    ClockPlaceStep::Slot(shape) => vec![
                        ("kind", self.text_literal("slot", location)?),
                        (
                            "collection",
                            self.text_literal(super::collection_kind(*shape), location)?,
                        ),
                        (
                            "selector",
                            // A map slot is selected by the entry's key: the
                            // node of the map's key type, never the
                            // position's `Integer` (FR-230 "Clock
                            // collections", AC-62).
                            match (shape.is_map(), keys.get(index).and_then(Option::as_ref)) {
                                (true, Some(key)) => {
                                    let node = self.map_key_node(key, location)?;
                                    LeafTerm::reference(require_admitted(node, location)?)
                                }
                                (true, None) => {
                                    return Err(refuse(
                                        location,
                                        CheckCause::InternalFault(Box::new(
                                            KeyFault::UnknownDeclaration(clock.field().clone()),
                                        )),
                                    ));
                                }
                                (false, _) => LeafTerm::reference(integer.clone()),
                            },
                        ),
                        ("minimum", count((*shape).min())),
                        (
                            "maximum",
                            match (*shape).max() {
                                Some(maximum) => count(maximum),
                                None => self.text_literal("unbounded", location)?,
                            },
                        ),
                    ],
                };
                path.push(group(members));
            }
            let mut rows = Vec::with_capacity(clock.resolved_path().len());
            for (row, at) in clock.resolved_path().iter().zip(0_u64..) {
                rows.push(group(vec![
                    ("path_step", count(at)),
                    (
                        "declaring_type",
                        self.text_literal(&row.declaring_type, location)?,
                    ),
                    (
                        "member_identity",
                        self.text_literal(&row.member_identity, location)?,
                    ),
                    (
                        "member_type",
                        self.text_literal(&row.member_type, location)?,
                    ),
                    (
                        "collection_kind",
                        self.text_literal(&row.collection_kind, location)?,
                    ),
                    ("minimum", self.text_literal(&row.minimum, location)?),
                    ("maximum", self.text_literal(&row.maximum, location)?),
                ]));
            }
            let body = BodyTerm::aggregate(vec![
                MemberTerm::bound("model", LeafTerm::reference(model_node.clone())),
                MemberTerm::binding("path", BindingValue::Tuple(TupleTerm::new(path))),
                MemberTerm::binding("resolved_path", BindingValue::Tuple(TupleTerm::new(rows))),
            ]);
            let operands = super::timed_body_operands(&body, self.exact())
                .map_err(super::stopped(location))?;
            let node = self.insert(
                location,
                NodeTag::TimedModel,
                "clock_place",
                None,
                None,
                body,
            )?;
            // The writer keys the place by its content under the ordinal the
            // checker gave it (`timed_node_ordinal`).
            if let Some(operands) = operands {
                let exact = self.exact();
                let settled = crate::check::derived_node_key(
                    &self.package_name,
                    NodeTag::TimedModel,
                    "clock_place",
                    operands,
                    crate::check::timed_node_ordinal("clock_place", node.ordinal()),
                    exact.bounds(),
                    exact.storage(),
                )
                .map_err(super::stopped(location))?;
                self.place_final.insert(node.clone(), settled);
            }
            self.record(node.clone(), OccurrenceRole::Expression, location.clone())?;
            self.timed_places.push(TimedPlace {
                owner: clock.owner(),
                path: clock.path().to_vec(),
                node: node.clone(),
            });
            nodes.push(node);
        }
        Ok(nodes)
    }

    /// The `clock_place` template node of the place at `path` of the object
    /// type `owner`, once [`Self::clock_places`] wrote it.
    pub(super) fn timed_place(
        &self,
        owner: EffectiveId,
        path: &[ClockPlaceStep],
    ) -> Option<NodeKey> {
        self.timed_places
            .iter()
            .find(|place| place.owner == owner && place.path == path)
            .map(|place| place.node.clone())
    }

    /// The checked clock-place template selected by a `PlacePresence` node,
    /// whose field/case pair is the stable key assigned from its full path.
    pub(super) fn timed_place_presence(
        &self,
        owner: EffectiveId,
        field: &str,
        case: Option<&str>,
    ) -> Option<NodeKey> {
        self.timed_places
            .iter()
            .find(|place| {
                place.owner == owner
                    && crate::check::timed_model::place_presence_key(&place.path).is_some_and(
                        |(root, nested_case)| root == field && nested_case.as_deref() == case,
                    )
            })
            .map(|place| place.node.clone())
    }

    /// The slot place and its final collection shape for a guarded clock
    /// collection field.
    pub(super) fn timed_place_slot(
        &self,
        owner: &EffectiveId,
        field: &str,
        location: &Location,
    ) -> Result<Option<(NodeKey, ClockCollectionShape)>, SemanticCheckRefusal> {
        for place in &self.timed_places {
            if !matches!(place.path.first(), Some(ClockPlaceStep::Field(name)) if name == field)
                || !self
                    .scope
                    .types()
                    .conforms(owner, &place.owner, self.exec.bounds(), self.exec.storage())
                    .map_err(super::stopped(location))?
            {
                continue;
            }
            if let Some(ClockPlaceStep::Slot(shape)) = place.path.last() {
                return Ok(Some((place.node.clone(), *shape)));
            }
        }
        Ok(None)
    }

    /// The key type the first model records for the map-valued clock place
    /// field `field` of `owner`.
    pub(super) fn clock_map_key_type(
        &self,
        owner: &EffectiveId,
        field: &str,
        location: &Location,
    ) -> Result<Option<ValueType>, SemanticCheckRefusal> {
        for model in self.models {
            let key = model
                .clock_map_key_type(owner, field, self.exact())
                .map_err(super::stopped(location))?;
            if key.is_some() {
                return Ok(key);
            }
        }
        Ok(None)
    }

    /// The `presence_read` of the place `place` at the owner term `owner`
    /// and one slot term for each slot step (FSpec FR-322 "Presence"): the
    /// application of `filament.op.option.present`, typed `Boolean`.
    fn presence_read(
        &mut self,
        place: NodeKey,
        owner: NodeKey,
        slots: &[NodeKey],
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let boolean = self.type_node(&ValueType::Boolean, location)?;
        let mut arguments = vec![
            MemberTerm::Leaf(LeafTerm::reference(place)),
            MemberTerm::Leaf(LeafTerm::reference(owner)),
        ];
        arguments.extend(
            slots
                .iter()
                .map(|slot| MemberTerm::Leaf(LeafTerm::reference(slot.clone()))),
        );
        self.typed_application(
            location,
            boolean,
            Operator::Present,
            Operation::plain("filament.op.option.present"),
            arguments,
        )?
        .key()
        .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))
    }

    /// The `presence_read` of each of `presences`, a place of `self`, an
    /// object of `context`, with whether present: the application of
    /// `filament.op.option.present` over the place's template and the owner
    /// term `self` (FSpec FR-322 "Presence"), under `not` where absent.
    fn self_presences(
        &mut self,
        clocks: &[ClockFieldDraft],
        presences: &[(ClockId, bool)],
        context: EffectiveId,
        location: &Location,
    ) -> Result<Vec<NodeKey>, SemanticCheckRefusal> {
        let mut reads = Vec::with_capacity(presences.len());
        for (clock, present) in presences {
            let unplaced = || super::fault(location, KeyFault::UnkeyableRequirements);
            let clock = clocks.get(clock.index()).ok_or_else(unplaced)?;
            let place = self
                .timed_place(clock.owner(), clock.path())
                .ok_or_else(unplaced)?;
            let owner = self.timed_self(context.clone(), location)?;
            let boolean = self.type_node(&ValueType::Boolean, location)?;
            let read = self.presence_read(place, owner, &[], location)?;
            reads.push(if *present {
                read
            } else {
                self.typed_application(
                    location,
                    boolean,
                    Operator::Unary,
                    Operation::plain("filament.op.boolean.not"),
                    vec![MemberTerm::Leaf(LeafTerm::reference(read))],
                )?
                .key()
                .ok_or_else(unplaced)?
            });
        }
        Ok(reads)
    }

    /// The `presence_read` of each element place of `presences` at its
    /// binding's slot, with whether present (FR-930 "Shared binder"): the
    /// slot term is the binding's own binder where a constraint of the part
    /// reads it, and the literal of its held slot otherwise.
    fn element_presences(
        &mut self,
        clocks: &[ClockFieldDraft],
        presences: &[(ClockId, ClockElementBinding, bool)],
        slot_binders: &[(ClockElementBinding, NodeKey)],
        context: EffectiveId,
        location: &Location,
    ) -> Result<Vec<NodeKey>, SemanticCheckRefusal> {
        let mut reads = Vec::with_capacity(presences.len());
        for (clock, binding, present) in presences {
            let unplaced = || super::fault(location, KeyFault::UnkeyableRequirements);
            let clock = clocks.get(clock.index()).ok_or_else(unplaced)?;
            let place = self
                .timed_place(clock.owner(), clock.path())
                .ok_or_else(unplaced)?;
            let owner = self.timed_self(context.clone(), location)?;
            let slot = match slot_binders.iter().find(|(held, _)| held == binding) {
                Some((_, parameter)) => parameter.clone(),
                None => match binding.slot() {
                    ClockSlotRef::Held(at) => self.slot_literal_node(at, location)?,
                    ClockSlotRef::Family => return Err(unplaced()),
                },
            };
            let read = self.presence_read(place, owner, &[slot], location)?;
            reads.push(if *present {
                read
            } else {
                let boolean = self.type_node(&ValueType::Boolean, location)?;
                self.typed_application(
                    location,
                    boolean,
                    Operator::Unary,
                    Operation::plain("filament.op.boolean.not"),
                    vec![MemberTerm::Leaf(LeafTerm::reference(read))],
                )?
                .key()
                .ok_or_else(unplaced)?
            });
        }
        Ok(reads)
    }

    /// The Boolean `expression` node of a state predicate over objects of
    /// `context` in its disjunctive form over the presences of `self`'s
    /// places (FR-230 "Presence bit"): the `or` of its alternatives, each
    /// the `and` of its presences' `presence_read`s and its data predicate,
    /// typed at the alternative's site in `sites`; a data predicate `true`
    /// beside a presence is left out.
    pub(crate) fn timed_state(
        &mut self,
        clocks: &[ClockFieldDraft],
        context: EffectiveId,
        alternatives: &[CheckedClockAlternative],
        facts: &[PredicateFacts],
        sites: &[Location],
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let mut disjuncts = Vec::with_capacity(alternatives.len());
        for ((alternative, facts), site) in alternatives.iter().zip(facts).zip(sites) {
            let mut conjuncts =
                self.self_presences(clocks, alternative.presences(), context.clone(), site)?;
            let data = alternative.predicate();
            let trivial = data.body().is_some_and(|body| {
                matches!(
                    body.root().kind(),
                    NodeKind::Literal(CheckedLiteral(Value::Boolean(true)))
                )
            });
            if conjuncts.is_empty() || !trivial {
                conjuncts.push(self.timed_predicate(data, facts.slot_names(), site)?);
            }
            disjuncts.extend(self.conjunction(&conjuncts, site)?);
        }
        let (Some((first, rest)), Some(site)) = (disjuncts.split_first(), sites.first()) else {
            return Err(super::fault(
                &Location::root(filament_semantic_value::location::ExpressionOwner::Expression),
                KeyFault::UnkeyableRequirements,
            ));
        };
        let mut joined = first.clone();
        for disjunct in rest {
            joined = self.connective("filament.op.boolean.or", joined, disjunct.clone(), site)?;
        }
        self.boolean_expression(joined, site)
    }

    /// `key` when it is an `expression` node; else the
    /// `expression`/`reference` node over it, typed `Boolean`.
    pub(super) fn boolean_expression(
        &mut self,
        key: NodeKey,
        location: &Location,
    ) -> Result<NodeKey, SemanticCheckRefusal> {
        let tag = self.graph.nodes.get(&key).map(|node| node.content.node_tag);
        if tag == Some(NodeTag::Expression) {
            return Ok(key);
        }
        let boolean = self.type_node(&ValueType::Boolean, location)?;
        let wrapped = self.insert(
            location,
            NodeTag::Expression,
            "reference",
            Some(boolean),
            None,
            BodyTerm::Leaf(LeafTerm::reference(key)),
        )?;
        self.record(
            wrapped.clone(),
            OccurrenceRole::Expression,
            location.clone(),
        )?;
        Ok(wrapped)
    }
}

/// The declared name of `operation`'s `Clock` parameter at `position`.
fn clock_parameter_name(
    operation: &ClauseOperation,
    position: usize,
    location: &Location,
) -> Result<String, SemanticCheckRefusal> {
    operation
        .declaration()
        .clock_parameters()
        .iter()
        .find(|(at, _)| *at == position)
        .map(|(_, name)| name.clone())
        .ok_or_else(|| super::fault(location, KeyFault::UnkeyableRequirements))
}
