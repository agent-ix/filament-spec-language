// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned value-family model observations over the original environment.

use super::collections::charge_visit;
use super::stop::{fault as invariant, Halt};
use super::{composite, slot_admission};
use filament_checked::key::DeclarationKey;
use filament_checked::node::{AuthoredBound, EndSide, NodeKind};
use filament_eval::{
    FamilyResult, ProtocolReferenceUnsupported, ReferenceUnresolved, StateModelUndefined,
};
use filament_exact::{
    form, form_grouped, BoundViolation, CardinalityBound, Charge, ChargePoint, CollectionKind,
    FieldValue, LimitKind, Meter, NodeKey, ObjectReference, OptionValue, PathSegmentView,
    PopulationId, Refusal, Value, ValueType,
};
use filament_semantic_value::catalog::{render_identity, InternalFault};
use filament_semantic_value::declaration::{FieldDeclaration, FieldRef};
use filament_semantic_value::relationship_extent::Resolution;
use filament_semantic_value::stop::{outcome_into_stop, Stop};
use fsl_eval::value::{
    ClockOriginUnavailable, HistoryUnresolved, ModelQueryRefusal, NamedPopulationIncomplete,
    NavigationRefusal, ObjectFieldIllTyped,
};
use fsl_semantics::model::{
    object_environment::ObjectEnvironment, observation::OutOfRange, population::PopulationBinding,
};
use fsl_semantics::source::CheckedNode;
use fsl_semantics::value::model_query::{evaluate_all_instances, evaluate_lookup, ModelQueryHalt};
use fsl_semantics::CheckedGraph;
use std::collections::{BTreeSet, VecDeque};

pub(super) struct Model<'a, 'run> {
    pub(super) graph: &'a CheckedGraph,
    pub(super) objects: &'a ObjectEnvironment,
    pub(super) meter: &'run mut Meter,
    pub(super) values: &'run mut Vec<Value>,
}

fn query_refusal(refusal: fsl_semantics::model::normalize::ModelRefusal) -> ModelQueryRefusal {
    ModelQueryRefusal {
        cause: refusal.cause,
        detail: refusal.detail,
    }
}

fn admitted_reference<'a>(
    environment: &'a ObjectEnvironment,
    requested: &ObjectReference,
) -> Option<&'a ObjectReference> {
    environment
        .references()
        .iter()
        .find(|candidate| same_object_reference(candidate, requested))
}

fn same_object_reference(left: &ObjectReference, right: &ObjectReference) -> bool {
    left.object_type() == right.object_type()
        && left.object().as_str() == right.object().as_str()
        && same_node_key(left.universe().root_type(), right.universe().root_type())
}

fn same_node_key(left: &NodeKey, right: &NodeKey) -> bool {
    let mut pending = vec![(left.view(), right.view())];
    while let Some((left, right)) = pending.pop() {
        if left.package() != right.package() || left.ordinal() != right.ordinal() {
            return false;
        }
        let mut left_path = left.path();
        let mut right_path = right.path();
        loop {
            match (left_path.next(), right_path.next()) {
                (None, None) => break,
                (Some(PathSegmentView::Text(left)), Some(PathSegmentView::Text(right)))
                    if left == right => {}
                (Some(PathSegmentView::Node(left)), Some(PathSegmentView::Node(right))) => {
                    pending.push((left, right));
                }
                _ => return false,
            }
        }
    }
    true
}

fn charge_named(meter: &mut Meter, point: ChargePoint) -> Result<(), Stop> {
    Ok(meter.charge(Charge::new(point))?)
}

fn charge_model_read(meter: &mut Meter, point: ChargePoint) -> Result<(), Stop> {
    Ok(meter.charge(Charge::new(point).size(LimitKind::ValueOccurrences, 1))?)
}

fn charge_graph_expand(meter: &mut Meter, discovered: u64) -> Result<(), Stop> {
    Ok(meter.charge(
        Charge::new(ChargePoint::GraphExpand).size(LimitKind::ValueOccurrences, discovered),
    )?)
}

fn discovered_count(discovered: &BTreeSet<ObjectReference>) -> u64 {
    u64::try_from(discovered.len()).unwrap_or(u64::MAX)
}

fn charge_graph_result_retain(meter: &mut Meter) -> Result<(), Stop> {
    Ok(meter.charge(Charge::new(ChargePoint::GraphResultRetain).results(1))?)
}

fn single_target(
    mut elements: Vec<Value>,
    lower: u64,
    upper: u64,
    unique: bool,
) -> Result<Option<Value>, Halt> {
    let count = u64::try_from(elements.len()).unwrap_or(u64::MAX);
    let violation = if count < lower {
        Some(BoundViolation::BelowMinimum)
    } else if count > upper {
        Some(BoundViolation::AboveMaximum)
    } else {
        None
    };
    if let Some(violation) = violation {
        let bound = CardinalityBound::new(lower, upper)
            .map_err(|_| invariant("navigate-single-valued-bound-invalid"))?;
        return Err(Halt::Stop(Stop::Refused(Refusal::CardinalityOutOfBound {
            violation,
            kind: if unique {
                CollectionKind::Set
            } else {
                CollectionKind::Bag
            },
            bound,
            count,
        })));
    }
    Ok(elements.pop())
}

fn check_authored_bound(objects: &ObjectEnvironment, bound: &AuthoredBound) -> Result<(), Halt> {
    match authored_bound_refusal(objects, bound).map_err(Halt::Fault)? {
        Some(refusal) => Err(Halt::Stop(Stop::Refused(refusal))),
        None => Ok(()),
    }
}

pub(super) fn authored_bound_refusal(
    objects: &ObjectEnvironment,
    bound: &AuthoredBound,
) -> Result<Option<Refusal>, InternalFault> {
    let Some(count) = objects
        .population_size(&bound.population.node)
        .filter(|count| *count > bound.maximum)
    else {
        return Ok(None);
    };
    let maximum = CardinalityBound::new(0, bound.maximum)
        .map_err(|_| InternalFault::new("S6a", "authored-population-bound-invalid"))?;
    Ok(Some(Refusal::CardinalityOutOfBound {
        violation: BoundViolation::AboveMaximum,
        kind: CollectionKind::Set,
        bound: maximum,
        count,
    }))
}
impl<'a> Model<'a, '_> {
    pub(super) fn apply(&mut self, node: CheckedNode<'a>) -> Result<Value, Halt> {
        match node.kind() {
            NodeKind::Attribute {
                field, optional, ..
            } => {
                let Value::Reference(reference) = self.pop()? else {
                    return Err(invariant("attribute-reference-value-expected"));
                };
                if self.objects.references_are_unresolved()
                    && !self.objects.objects().contains(&reference)
                {
                    return Err(Halt::Family(FamilyResult::Refused(Box::new(
                        ReferenceUnresolved,
                    ))));
                }
                let (slot, witnessed) = self.admitted_slot(self.objects, &reference, field)?;
                composite::project(
                    self.graph.evaluator_scope().types(),
                    slot,
                    *optional,
                    node.value_type(),
                    witnessed,
                )
                .map_err(invariant)
            }
            NodeKind::History { field, .. } => {
                let Value::Reference(reference) = self.pop()? else {
                    return Err(invariant("history-reference-value-expected"));
                };
                self.objects
                    .history(&reference, field)
                    .cloned()
                    .ok_or_else(|| {
                        Halt::Family(FamilyResult::Refused(Box::new(HistoryUnresolved {
                            field: field.clone(),
                        })))
                    })
            }
            NodeKind::PlacePresence { field, case, .. } => {
                let Value::Reference(reference) = self.pop()? else {
                    return Err(invariant("place-presence-reference-expected"));
                };
                let value = self
                    .objects
                    .place_presence(&reference, &field.name, case.as_deref())
                    .ok_or_else(|| invariant("place-presence-unrecorded"))?;
                Ok(Value::Boolean(value))
            }
            NodeKind::SlotPresence { field, all, .. } => {
                let Value::Reference(reference) = self.pop()? else {
                    return Err(invariant("slot-presence-reference-expected"));
                };
                let bits = self
                    .objects
                    .slot_presences(&reference, &field.name)
                    .ok_or_else(|| invariant("slot-presence-unrecorded"))?;
                Ok(Value::Boolean(if *all {
                    bits.iter().all(|bit| *bit)
                } else {
                    bits.iter().any(|bit| *bit)
                }))
            }
            NodeKind::PlaceReference { slots, .. } => {
                let count = slots
                    .len()
                    .checked_add(1)
                    .ok_or_else(|| invariant("place-reference-child-count-overflow"))?;
                let begin = self
                    .values
                    .len()
                    .checked_sub(count)
                    .ok_or_else(|| invariant("evaluation-value-stack-underflow"))?;
                let operands = self.values.split_off(begin);
                if !matches!(operands.first(), Some(Value::Reference(_))) {
                    return Err(invariant("place-reference-owner-expected"));
                }
                // The checked-value expression session has no clock declaration
                // authority. A finite body cannot mint it from a descriptor.
                Err(Halt::Family(FamilyResult::Refused(Box::new(
                    ClockOriginUnavailable { locus: None },
                ))))
            }
            NodeKind::PopulationObjects { population } => self.population_objects(node, population),
            NodeKind::NamedPopulation { .. } => {
                Err(invariant("named-population-is-read-by-its-parent"))
            }
            NodeKind::AllInstances { population } => {
                if let NodeKind::NamedPopulation {
                    population,
                    members,
                } = node.at(*population).kind()
                {
                    return self.named_all_instances(node, population, members);
                }
                let Value::Population(id) = self.pop()? else {
                    return Err(invariant("query-population-value-expected"));
                };
                let ValueType::Population(maximum) = node.at(*population).value_type() else {
                    return Err(invariant("query-population-type-expected"));
                };
                let ValueType::Collection(collection) = node.value_type() else {
                    return Err(invariant("all-instances-collection-result-expected"));
                };
                let binding = self.resolve_population(id, *maximum)?;
                Self::require_complete_population(self.objects, binding.population_key())?;
                Ok(evaluate_all_instances(binding, collection, self.meter)?)
            }
            NodeKind::Lookup {
                population,
                reference,
                absence,
            } => {
                let value = self.pop()?;
                if let NodeKind::NamedPopulation {
                    population,
                    members,
                } = node.at(*population).kind()
                {
                    return self.named_lookup(node, population, members, *absence, value);
                }
                let Value::Population(id) = self.pop()? else {
                    return Err(invariant("query-population-value-expected"));
                };
                let ValueType::Population(maximum) = node.at(*population).value_type() else {
                    return Err(invariant("query-population-type-expected"));
                };
                let ValueType::Reference(static_key) = node.at(*reference).value_type() else {
                    return Err(invariant("lookup-reference-type-expected"));
                };
                let target = match node.value_type() {
                    ValueType::Reference(key) => key,
                    ValueType::Option(payload) => match &**payload {
                        ValueType::Reference(key) => key,
                        _ => return Err(invariant("lookup-reference-result-expected")),
                    },
                    _ => return Err(invariant("lookup-reference-result-expected")),
                };
                let binding = self.resolve_population(id, *maximum)?;
                Ok(evaluate_lookup(
                    binding,
                    target.clone(),
                    static_key.clone(),
                    value,
                    *absence,
                    node.value_type(),
                    self.meter,
                )?)
            }
            NodeKind::Navigate {
                relationship,
                near,
                unique,
                ..
            } => self.navigate(node, relationship, *near, *unique),
            NodeKind::Reaches { edge, .. } => {
                let (Value::Reference(target), Value::Reference(source)) =
                    (self.pop()?, self.pop()?)
                else {
                    return Err(invariant("reaches-reference-value-expected"));
                };
                Ok(Value::Boolean(
                    self.evaluate_reaches(node, &source, &target, edge)?,
                ))
            }
            NodeKind::ReachesEnd {
                relationship,
                near,
                population,
                ..
            } => {
                let (Value::Reference(target), Value::Reference(source)) =
                    (self.pop()?, self.pop()?)
                else {
                    return Err(invariant("reaches-reference-value-expected"));
                };
                Ok(Value::Boolean(self.evaluate_reaches_end(
                    node,
                    &source,
                    &target,
                    relationship,
                    *near,
                    population.as_ref(),
                )?))
            }
            NodeKind::ProtocolReference { .. } => Err(Halt::Family(FamilyResult::Refused(
                Box::new(ProtocolReferenceUnsupported),
            ))),
            _ => Err(invariant("evaluation-apply-node-invalid")),
        }
    }

    fn population_objects(
        &mut self,
        node: CheckedNode<'a>,
        population: &DeclarationKey,
    ) -> Result<Value, Halt> {
        let objects = self.objects_for(node)?;
        let members = objects
            .population_members(&population.node)
            .ok_or_else(|| invariant("population-members-unobserved"))?;
        let ValueType::Collection(result_type) = node.value_type() else {
            return Err(invariant("population-objects-collection-result-expected"));
        };

        let elements = members.iter().cloned().map(Value::Reference).collect();
        Ok(outcome_into_stop(form(result_type, elements, self.meter))?)
    }

    fn named_all_instances(
        &mut self,
        node: CheckedNode<'a>,
        population: &DeclarationKey,
        members: &[filament_exact::EffectiveId],
    ) -> Result<Value, Halt> {
        let ValueType::Collection(result_type) = node.value_type() else {
            return Err(invariant("all-instances-collection-result-expected"));
        };
        let ValueType::Reference(target) = result_type.element() else {
            return Err(invariant("all-instances-reference-element-expected"));
        };
        self.named_covers(members, target.clone())?;
        let types = self.graph.evaluator_scope().types();
        let listed = self.named_members(node, population)?;
        let mut selected = Vec::new();
        for reference in listed {
            charge_named(self.meter, ChargePoint::PopulationVisit)?;
            if types.conforms(reference.object_type().clone(), target.clone()) {
                selected.push(Value::Reference(reference.clone()));
            }
        }
        let count = u64::try_from(selected.len()).unwrap_or(u64::MAX);
        self.meter.charge(
            Charge::new(ChargePoint::CollectionBound).size(LimitKind::ValueOccurrences, count),
        )?;

        Ok(outcome_into_stop(form(result_type, selected, self.meter))?)
    }

    fn named_covers(
        &self,
        members: &[filament_exact::EffectiveId],
        target: filament_exact::EffectiveId,
    ) -> Result<(), Halt> {
        let types = self.graph.evaluator_scope().types();
        if members
            .iter()
            .any(|member| types.conforms(target.clone(), member.clone()))
        {
            return Ok(());
        }
        let queried = self
            .object_type_node(target)
            .ok_or_else(|| invariant("named-queried-type-declared"))?;
        Err(ModelQueryHalt::IncompleteClosure {
            queried_type: queried.clone(),
            uncovered_subtypes: vec![queried],
        }
        .into())
    }

    fn named_members(
        &self,
        node: CheckedNode<'a>,
        population: &DeclarationKey,
    ) -> Result<&'a [ObjectReference], Halt> {
        let objects = self.objects_for(node)?;
        Self::require_complete_population(objects, population)?;
        objects
            .population_members(&population.node)
            .ok_or_else(|| invariant("named-population-unobserved"))
    }

    fn named_lookup(
        &mut self,
        node: CheckedNode<'a>,
        population: &DeclarationKey,
        members: &[filament_exact::EffectiveId],
        absence: filament_semantic_value::absence::AbsenceMode,
        reference: Value,
    ) -> Result<Value, Halt> {
        use filament_semantic_value::absence::AbsenceMode;
        let Value::Reference(reference) = reference else {
            return Err(invariant("lookup-reference-value-expected"));
        };
        let target = match node.value_type() {
            ValueType::Option(payload) => &**payload,
            other => other,
        };
        let ValueType::Reference(target) = target else {
            return Err(invariant("lookup-reference-result-expected"));
        };
        self.named_covers(members, target.clone())?;
        if !self
            .graph
            .evaluator_scope()
            .types()
            .conforms(reference.object_type().clone(), target.clone())
        {
            return Err(Halt::Family(FamilyResult::Refused(Box::new(
                query_refusal(
                    fsl_semantics::model::normalize::ModelRefusal::type_mismatch(
                        self.object_type_node(reference.object_type().clone())
                            .ok_or_else(|| invariant("named-reference-type-declared"))?,
                        self.object_type_node(target.clone())
                            .ok_or_else(|| invariant("named-queried-type-declared"))?,
                    ),
                ),
            ))));
        }
        self.meter
            .charge(Charge::new(ChargePoint::LookupKey).size(LimitKind::ValueOccurrences, 1))?;
        let present = self.named_members(node, population)?.contains(&reference);

        let retain = |meter: &mut Meter, occurrences: u64| -> Result<(), Halt> {
            Ok(meter.charge(
                Charge::new(ChargePoint::LookupResultRetain)
                    .size(LimitKind::ValueOccurrences, occurrences)
                    .results(occurrences),
            )?)
        };
        let payload = || match node.value_type() {
            ValueType::Option(payload) => Ok((**payload).clone()),
            _ => Err(invariant("lookup-option-result-expected")),
        };
        let key = render_identity(reference.object().as_str().as_bytes());
        match (present, absence) {
            (true, AbsenceMode::Empty) => {
                retain(self.meter, 2)?;
                Ok(OptionValue::from_admitted(
                    payload()?,
                    Some(Value::Reference(reference)),
                ))
            }
            (true, AbsenceMode::Undefined | AbsenceMode::Refused) => {
                retain(self.meter, 1)?;
                Ok(Value::Reference(reference))
            }
            (false, AbsenceMode::Empty) => {
                retain(self.meter, 1)?;
                Ok(OptionValue::from_admitted(payload()?, None))
            }
            (false, AbsenceMode::Undefined) => Err(Halt::Family(FamilyResult::Undefined(
                Box::new(StateModelUndefined::AbsentKey {
                    binding: population.node.clone(),
                    key,
                }),
            ))),
            (false, AbsenceMode::Refused) => Err(Halt::Family(FamilyResult::Refused(Box::new(
                query_refusal(fsl_semantics::model::normalize::ModelRefusal::absent_key(
                    population.node.clone(),
                    reference.object().as_str().as_bytes().to_vec(),
                )),
            )))),
        }
    }

    fn resolve_population(
        &self,
        population_id: PopulationId,
        maximum: Option<u64>,
    ) -> Result<&'a PopulationBinding, Halt> {
        match self.objects.resolve_population(population_id) {
            // The declared maximum matches exactly, absence included: an
            // unbounded population binds only an unbounded parameter.
            Some(binding) if binding.declared_maximum() == maximum => Ok(binding),
            Some(_) => Err(Halt::Fault(InternalFault::new(
                "S6a",
                "population-argument-maximum-mismatch-past-admission",
            ))),
            None => Err(Halt::Fault(InternalFault::new(
                "S6a",
                "population-argument-unresolved-past-admission",
            ))),
        }
    }

    fn require_complete_population(
        objects: &ObjectEnvironment,
        population: &DeclarationKey,
    ) -> Result<(), Halt> {
        let listed = objects
            .population_completeness()
            .contains_key(&population.node);
        if !objects.population_complete(&population.node) {
            return Err(Halt::Family(FamilyResult::Refused(Box::new(
                NamedPopulationIncomplete {
                    population: population.node.clone(),
                    listed,
                },
            ))));
        }
        Ok(())
    }

    fn navigate(
        &mut self,
        node: CheckedNode<'a>,
        relationship: &DeclarationKey,
        near: EndSide,
        unique: bool,
    ) -> Result<Value, Halt> {
        let Value::Reference(receiver) = self.pop()? else {
            return Err(invariant("navigate-reference-value-expected"));
        };
        charge_model_read(self.meter, ChargePoint::ModelNavigate)?;
        let objects = self.objects_for(node)?;
        let refuse =
            |cause: NavigationRefusal| Halt::Family(FamilyResult::Refused(Box::new(cause)));
        let Some(extents) = objects
            .extents()
            .filter(|extents| extents.complete(relationship))
        else {
            return Err(refuse(NavigationRefusal::ExtentIncomplete {
                relationship: relationship.clone(),
                receiver,
            }));
        };
        let selected: Vec<&ObjectReference> = match near {
            EndSide::Source => extents.targets(relationship, &receiver).collect(),
            EndSide::Target => extents.sources(relationship, &receiver).collect(),
        };
        let types = self.graph.evaluator_scope().types();
        let manifest = extents
            .manifest(types)
            .map_err(|_| invariant("navigate-manifest-unavailable"))?;
        let multi_valued = matches!(node.value_type(), ValueType::Collection(_));
        let mut elements = Vec::with_capacity(selected.len());
        for target in selected {
            match objects.objects().resolve(target, types, &manifest) {
                Resolution::Present => {}
                Resolution::Dangling => {
                    return Err(refuse(NavigationRefusal::TargetDangling {
                        relationship: relationship.clone(),
                        reference: target.clone(),
                    }));
                }
                Resolution::Undecidable => {
                    return Err(refuse(NavigationRefusal::TargetUndecidable {
                        relationship: relationship.clone(),
                        reference: target.clone(),
                    }));
                }
            }
            if multi_valued {
                charge_visit(self.meter)?;
            }
            elements.push(Value::Reference(target.clone()));
        }
        match node.value_type() {
            ValueType::Collection(collection_type) => Ok(outcome_into_stop(form_grouped(
                collection_type,
                elements,
                self.meter,
            ))?),
            ValueType::Reference(_) => {
                let reference = single_target(elements, 1, 1, unique)?;
                reference.ok_or_else(|| invariant("navigate-required-target-absent"))
            }
            ValueType::Option(payload) => {
                let target = single_target(elements, 0, 1, unique)?;
                Ok(OptionValue::from_admitted((**payload).clone(), target))
            }
            // The checker types a navigation to exactly the three shapes
            // above (`state_model::navigation`); any other type is an
            // invariant break, not a closed enum's missing arm.
            #[allow(clippy::wildcard_enum_match_arm)]
            _ => Err(invariant("navigate-result-type-unexpected")),
        }
    }

    fn evaluate_reaches(
        &mut self,
        node: CheckedNode<'a>,
        source: &ObjectReference,
        target: &ObjectReference,
        edge: &FieldRef,
    ) -> Result<bool, Halt> {
        charge_named(self.meter, ChargePoint::GraphExpand)?;
        let mut discovered: BTreeSet<ObjectReference> = BTreeSet::new();
        discovered.insert(source.clone());
        let mut queue: VecDeque<ObjectReference> = VecDeque::new();
        queue.push_back(source.clone());
        let mut found = false;
        'walk: while let Some(current) = queue.pop_front() {
            for next in self.edge_targets(node, &current, edge)? {
                charge_named(self.meter, ChargePoint::GraphEdge)?;
                if next == *target {
                    found = true;
                    break 'walk;
                }
                if discovered.insert(next.clone()) {
                    charge_named(self.meter, ChargePoint::GraphExpand)?;
                    queue.push_back(next);
                }
            }
        }
        charge_named(self.meter, ChargePoint::GraphResultRetain)?;
        Ok(found)
    }

    fn evaluate_reaches_end(
        &mut self,
        node: CheckedNode<'a>,
        source: &ObjectReference,
        target: &ObjectReference,
        relationship: &DeclarationKey,
        near: EndSide,
        population: Option<&AuthoredBound>,
    ) -> Result<bool, Halt> {
        let objects = self.objects_for(node)?;
        // FR-380: a population with an authored bound holds at most that
        // many objects; more refuses `cardinality_out_of_bound` before any
        // charge, and is no resource outcome (ADR-014 B-1).
        if let Some(bound) = population {
            check_authored_bound(objects, bound)?;
        }
        let refuse =
            |cause: NavigationRefusal| Halt::Family(FamilyResult::Refused(Box::new(cause)));
        let extents = objects.extents();
        let types = self.graph.evaluator_scope().types();
        let manifest = extents
            .map(|extents| extents.manifest(types))
            .transpose()
            .map_err(|_| invariant("reaches-manifest-unavailable"))?;
        // A neighbour or the start decided as `navigate` decides a target.
        let decide = |reference: &ObjectReference| match &manifest {
            Some(manifest) => match objects.objects().resolve(reference, types, manifest) {
                Resolution::Present => Ok(()),
                Resolution::Dangling => Err(refuse(NavigationRefusal::TargetDangling {
                    relationship: relationship.clone(),
                    reference: reference.clone(),
                })),
                Resolution::Undecidable => Err(refuse(NavigationRefusal::TargetUndecidable {
                    relationship: relationship.clone(),
                    reference: reference.clone(),
                })),
            },
            None => Ok(()),
        };
        decide(source)?;
        charge_graph_expand(self.meter, 1)?;
        let Some(extents) = extents.filter(|extents| extents.complete(relationship)) else {
            return Err(refuse(NavigationRefusal::ExtentIncomplete {
                relationship: relationship.clone(),
                receiver: source.clone(),
            }));
        };
        let mut discovered: BTreeSet<ObjectReference> = BTreeSet::new();
        discovered.insert(source.clone());
        let mut queue: VecDeque<ObjectReference> = VecDeque::new();
        queue.push_back(source.clone());
        let mut found = false;
        'walk: while let Some(current) = queue.pop_front() {
            let neighbours: Vec<&ObjectReference> = match near {
                EndSide::Source => extents.targets(relationship, &current).collect(),
                EndSide::Target => extents.sources(relationship, &current).collect(),
            };
            for next in neighbours {
                decide(next)?;
                charge_named(self.meter, ChargePoint::GraphEdge)?;
                if next == target {
                    found = true;
                    break 'walk;
                }
                if discovered.insert(next.clone()) {
                    charge_graph_expand(self.meter, discovered_count(&discovered))?;
                    queue.push_back(next.clone());
                }
            }
        }
        charge_graph_result_retain(self.meter)?;
        Ok(found)
    }

    fn edge_targets(
        &self,
        node: CheckedNode<'a>,
        current: &ObjectReference,
        edge: &FieldRef,
    ) -> Result<Vec<ObjectReference>, Halt> {
        let declared = self
            .graph
            .evaluator_scope()
            .types()
            .attributes(current.object_type().clone())
            .ok_or_else(|| invariant("edge-attribute-declarations-unresolved"))?;
        let attribute = declared
            .iter()
            .find(|attribute| attribute.stands_for(edge))
            .ok_or_else(|| invariant("edge-attribute-unresolved"))?;
        let field = attribute.field();
        let objects = self.objects_for(node)?;
        if !objects.objects().contains(current) {
            return Err(invariant("edge-slot-unresolved"));
        }
        let (slot, _) = self.admitted_slot(objects, current, edge)?;
        Self::slot_edge_targets(field, slot)
    }

    fn slot_edge_targets(
        field: &FieldDeclaration,
        slot: &FieldValue,
    ) -> Result<Vec<ObjectReference>, Halt> {
        match field.value_type() {
            ValueType::Reference(_) => match (slot, field.presence()) {
                (FieldValue::Present(Value::Reference(reference)), _) => {
                    Ok(vec![reference.clone()])
                }
                (FieldValue::Absent | FieldValue::Null, filament_exact::Presence::Optional) => {
                    Ok(Vec::new())
                }
                _ => Err(invariant("edge-reference-slot-invalid")),
            },
            ValueType::Collection(collection) if collection.kind() == CollectionKind::Sequence => {
                match slot {
                    FieldValue::Present(Value::Collection(collection)) => collection
                        .elements()
                        .iter()
                        .map(|element| match element {
                            Value::Reference(reference) => Ok(reference.clone()),
                            _ => Err(invariant("edge-reference-element-expected")),
                        })
                        .collect(),
                    _ => Err(invariant("edge-sequence-slot-invalid")),
                }
            }
            _ => Err(invariant("edge-field-type-invalid")),
        }
    }

    fn admitted_slot<'o>(
        &self,
        objects: &'o ObjectEnvironment,
        reference: &ObjectReference,
        field: &FieldRef,
    ) -> Result<(&'o FieldValue, bool), Halt> {
        let types = self.graph.evaluator_scope().types();
        let refuse = || {
            Halt::Family(FamilyResult::Refused(Box::new(ObjectFieldIllTyped {
                field: field.name.clone(),
            })))
        };
        // An admitted reference whose object is absent has no value to read;
        // the population correspondence distinguishes absence from a bad layout.
        let admitted_reference = admitted_reference(objects, reference);
        let is_admitted = admitted_reference.is_some()
            || (objects.references().is_empty() && objects.objects().contains(reference));
        if !is_admitted {
            let binding = objects
                .population_completeness()
                .keys()
                .find(|identity| {
                    objects
                        .population_node(identity)
                        .and_then(|node| objects.population_provenance(node))
                        .is_some_and(|population| {
                            population.member_types().iter().any(|(member, universe)| {
                                member == reference.object_type()
                                    && universe == reference.universe()
                            })
                        })
                        || objects
                            .population_binding(identity)
                            .is_some_and(|binding| binding.universe() == reference.universe())
                })
                .ok_or_else(|| invariant("attribute-slot-unresolved"))?;
            return Err(Halt::Family(FamilyResult::Undefined(Box::new(
                StateModelUndefined::AbsentKey {
                    binding: binding.clone(),
                    key: render_identity(reference.object().as_str().as_bytes()),
                },
            ))));
        };
        let admitted_reference = admitted_reference.unwrap_or(reference);
        let declared = types
            .attributes(reference.object_type().clone())
            .ok_or_else(refuse)?;
        let attribute = declared
            .iter()
            .find(|attribute| attribute.stands_for(field))
            .ok_or_else(|| invariant("attribute-slot-unresolved"))?;
        let slot = objects
            .attribute(types, admitted_reference, field)
            .ok_or_else(refuse)?;
        let witnesses: Vec<&OutOfRange> = objects.witnesses(types, reference, field).collect();
        match slot_admission::admits_slot(
            types,
            attribute.field(),
            slot,
            &witnesses,
            objects.holds_out_of_range(),
        ) {
            Ok(true) => Ok((slot, !witnesses.is_empty())),
            Ok(false) => Err(refuse()),
            Err(failure) => Err(invariant(slot_admission::fault_identifier(&failure))),
        }
    }

    fn objects_for(&self, _node: CheckedNode<'a>) -> Result<&'a ObjectEnvironment, Halt> {
        Ok(self.objects)
    }
    fn object_type_node(&self, id: filament_exact::EffectiveId) -> Option<String> {
        self.graph.object_type_key(id).map(|key| key.node.clone())
    }
    fn pop(&mut self) -> Result<Value, Halt> {
        self.values
            .pop()
            .ok_or_else(|| invariant("evaluation-value-stack-underflow"))
    }
}
