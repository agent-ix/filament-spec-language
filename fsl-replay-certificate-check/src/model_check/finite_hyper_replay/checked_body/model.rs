// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned value-family model observations over the original environment.

use super::bare_cursor::Cursor;
use super::bare_cursor::World;
use super::hyper::Stack;
use super::stop::{admit_size, fault as invariant, model_query_halt, poll, Halt};
use super::{composite, slot_admission};
use filament_checked::key::DeclarationKey;
use filament_checked::node::{AuthoredBound, EndSide, NodeKind};
use filament_eval::Exec;
use filament_eval::{
    FamilyResult, ProtocolReferenceUnsupported, ReferenceUnresolved, StateModelUndefined,
};
use filament_exact::SemanticStop;
use filament_exact::Stop;
use filament_exact::{
    form, form_grouped, BoundViolation, CardinalityBound, CollectionKind, FieldValue, LimitKind,
    NodeKey, ObjectReference, OptionValue, PathSegmentView, PopulationId, Refusal, Value,
    ValueType,
};
use filament_semantic_value::catalog::{render_identity, InternalFault};
use filament_semantic_value::declaration::{EnvironmentError, FieldDeclaration, FieldRef};
use filament_semantic_value::relationship_extent::Resolution;
use fsl_eval::value::stop::into_stop as outcome_into_stop;
use fsl_eval::value::{
    ClockOriginUnavailable, HistoryUnresolved, ModelQueryRefusal, NamedPopulationIncomplete,
    NavigationRefusal, ObjectFieldIllTyped,
};
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::model_query::{evaluate_all_instances, evaluate_lookup, ModelQueryHalt};
use fsl_semantics::model::{
    object_environment::ObjectEnvironment, observation::OutOfRange, population::PopulationBinding,
};
use std::collections::{BTreeSet, VecDeque};

pub(super) struct Model<'a, 'run> {
    pub(super) world: World<'a>,
    pub(super) objects: &'a ObjectEnvironment,
    pub(super) exec: &'run Exec<'run>,
    pub(super) stack: Stack<'a, 'run>,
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

fn discovered_count(discovered: &BTreeSet<ObjectReference>) -> u64 {
    u64::try_from(discovered.len()).unwrap_or(u64::MAX)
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
        return Err(Halt::Stop(Stop::Semantic(SemanticStop::Refused(
            Refusal::CardinalityOutOfBound {
                violation,
                kind: if unique {
                    CollectionKind::Set
                } else {
                    CollectionKind::Bag
                },
                bound,
                count,
            },
        ))));
    }
    Ok(elements.pop())
}

fn check_authored_bound(objects: &ObjectEnvironment, bound: &AuthoredBound) -> Result<(), Halt> {
    match authored_bound_refusal(objects, bound).map_err(Halt::from)? {
        Some(refusal) => Err(Halt::Stop(Stop::Semantic(SemanticStop::Refused(refusal)))),
        None => Ok(()),
    }
}

pub(super) fn authored_bound_refusal(
    objects: &ObjectEnvironment,
    bound: &AuthoredBound,
) -> Result<Option<Refusal>, InternalFault> {
    let Some(count) = objects
        .population_size(&PopulationKey::from_declaration(&bound.population))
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
    pub(super) fn apply<C: Cursor<'a>>(&mut self, node: C) -> Result<Value, Halt> {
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
                    self.world.types(),
                    slot,
                    *optional,
                    node.value_type(),
                    witnessed,
                    (self.exec.bounds(), self.exec.builder()),
                )
                .map_err(Halt::from)
            }
            NodeKind::History { field, .. } => {
                let Value::Reference(reference) = self.pop()? else {
                    return Err(invariant("history-reference-value-expected"));
                };
                let held = self.objects.history(&reference, field).ok_or_else(|| {
                    Halt::Family(FamilyResult::Refused(Box::new(HistoryUnresolved {
                        field: field.clone(),
                    })))
                })?;
                Ok(held.checked_copy(self.exec.bounds(), self.exec.builder())?)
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
                let operands = self.stack.pop_many(count)?;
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
                evaluate_all_instances(binding, collection, self.exec.bounds(), self.exec.builder())
                    .map_err(|halt| model_query_halt(halt, self.exec))
            }
            NodeKind::Lookup {
                population,
                reference,
                absence,
            } => {
                let value = self.stack.forwarded()?.0;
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
                    ValueType::Option(payload) => match payload.payload() {
                        ValueType::Reference(key) => key,
                        _ => return Err(invariant("lookup-reference-result-expected")),
                    },
                    _ => return Err(invariant("lookup-reference-result-expected")),
                };
                let binding = self.resolve_population(id, *maximum)?;
                evaluate_lookup(
                    binding,
                    target.clone(),
                    static_key.clone(),
                    value,
                    *absence,
                    node.value_type(),
                    self.exec.bounds(),
                    self.exec.builder(),
                )
                .map_err(|halt| model_query_halt(halt, self.exec))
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
            NodeKind::ProtocolReference { .. } | NodeKind::StepRead { .. } => Err(Halt::Family(
                FamilyResult::Refused(Box::new(ProtocolReferenceUnsupported)),
            )),
            _ => Err(invariant("evaluation-apply-node-invalid")),
        }
    }

    fn population_objects<C: Cursor<'a>>(
        &mut self,
        node: C,
        population: &DeclarationKey,
    ) -> Result<Value, Halt> {
        let objects = self.objects_for(node)?;
        let members = objects
            .population_members(&PopulationKey::from_declaration(population))
            .ok_or_else(|| invariant("population-members-unobserved"))?;
        let ValueType::Collection(result_type) = node.value_type() else {
            return Err(invariant("population-objects-collection-result-expected"));
        };

        let elements = members.iter().cloned().map(Value::Reference).collect();
        Ok(outcome_into_stop(form(
            result_type,
            elements,
            self.exec.bounds(),
            self.exec.builder(),
        ))?)
    }

    fn named_all_instances<C: Cursor<'a>>(
        &mut self,
        node: C,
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
        let types = self.world.types();
        let listed = self.named_members(node, population)?;
        let mut selected = Vec::new();
        for reference in listed {
            poll(self.exec)?;
            if types.conforms(
                reference.object_type(),
                target,
                self.exec.bounds(),
                self.exec.builder(),
            )? {
                selected.push(Value::Reference(reference.clone()));
            }
        }
        let count = u64::try_from(selected.len()).unwrap_or(u64::MAX);
        admit_size(self.exec, LimitKind::ValueOccurrences, count)?;

        Ok(outcome_into_stop(form(
            result_type,
            selected,
            self.exec.bounds(),
            self.exec.builder(),
        ))?)
    }

    fn named_covers(
        &self,
        members: &[filament_exact::EffectiveId],
        target: filament_exact::EffectiveId,
    ) -> Result<(), Halt> {
        let types = self.world.types();
        for member in members {
            if types.conforms(&target, member, self.exec.bounds(), self.exec.builder())? {
                return Ok(());
            }
        }
        let queried = self
            .object_type_node(target)
            .ok_or_else(|| invariant("named-queried-type-declared"))?;
        Err(model_query_halt(
            ModelQueryHalt::IncompleteClosure {
                queried_type: queried.clone(),
                uncovered_subtypes: vec![queried],
            },
            self.exec,
        ))
    }

    fn named_members<C: Cursor<'a>>(
        &self,
        node: C,
        population: &DeclarationKey,
    ) -> Result<&'a [ObjectReference], Halt> {
        let objects = self.objects_for(node)?;
        Self::require_complete_population(objects, population)?;
        objects
            .population_members(&PopulationKey::from_declaration(population))
            .ok_or_else(|| invariant("named-population-unobserved"))
    }

    fn named_lookup<C: Cursor<'a>>(
        &mut self,
        node: C,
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
            ValueType::Option(payload) => payload.payload(),
            other => other,
        };
        let ValueType::Reference(target) = target else {
            return Err(invariant("lookup-reference-result-expected"));
        };
        self.named_covers(members, target.clone())?;
        if !self.world.types().conforms(
            reference.object_type(),
            target,
            self.exec.bounds(),
            self.exec.builder(),
        )? {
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
        poll(self.exec)?;
        let present = self.named_members(node, population)?.contains(&reference);

        let retain = |exec: &Exec<'_>, occurrences: u64| -> Result<(), Halt> {
            admit_size(exec, LimitKind::ValueOccurrences, occurrences)?;
            Ok(poll(exec)?)
        };
        let payload = || match node.value_type() {
            ValueType::Option(payload) => Ok(&**payload),
            _ => Err(invariant("lookup-option-result-expected")),
        };
        let key = render_identity(reference.object().as_str().as_bytes());
        match (present, absence) {
            (true, AbsenceMode::Empty) => {
                retain(self.exec, 2)?;
                option_of(payload()?, Some(Value::Reference(reference)), self.exec)
            }
            (true, AbsenceMode::Undefined | AbsenceMode::Refused) => {
                retain(self.exec, 1)?;
                Ok(Value::Reference(reference))
            }
            (false, AbsenceMode::Empty) => {
                retain(self.exec, 1)?;
                option_of(payload()?, None, self.exec)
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
            Some(_) => Err(Halt::Fault(
                InternalFault::new("S6a", "population-argument-maximum-mismatch-past-admission")
                    .into(),
            )),
            None => Err(Halt::Fault(
                InternalFault::new("S6a", "population-argument-unresolved-past-admission").into(),
            )),
        }
    }

    fn require_complete_population(
        objects: &ObjectEnvironment,
        population: &DeclarationKey,
    ) -> Result<(), Halt> {
        let listed = objects
            .population_completeness()
            .contains_key(&PopulationKey::from_declaration(population));
        if !objects.population_complete(&PopulationKey::from_declaration(population)) {
            return Err(Halt::Family(FamilyResult::Refused(Box::new(
                NamedPopulationIncomplete {
                    population: PopulationKey::from_declaration(population),
                    listed,
                },
            ))));
        }
        Ok(())
    }

    fn navigate<C: Cursor<'a>>(
        &mut self,
        node: C,
        relationship: &DeclarationKey,
        near: EndSide,
        unique: bool,
    ) -> Result<Value, Halt> {
        let Value::Reference(receiver) = self.pop()? else {
            return Err(invariant("navigate-reference-value-expected"));
        };
        poll(self.exec)?;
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
        let types = self.world.types();
        let manifest = extents
            .manifest(types, self.exec.bounds(), self.exec.builder())
            .map_err(manifest_halt("navigate-manifest-unavailable"))?;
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
                poll(self.exec)?;
            }
            elements.push(Value::Reference(target.clone()));
        }
        match node.value_type() {
            ValueType::Collection(collection_type) => Ok(outcome_into_stop(form_grouped(
                collection_type,
                elements,
                self.exec.bounds(),
                self.exec.builder(),
            ))?),
            ValueType::Reference(_) => {
                let reference = single_target(elements, 1, 1, unique)?;
                reference.ok_or_else(|| invariant("navigate-required-target-absent"))
            }
            ValueType::Option(payload) => {
                let target = single_target(elements, 0, 1, unique)?;
                option_of(payload, target, self.exec)
            }
            // The checker types a navigation to exactly the three shapes
            // above (`state_model::navigation`); any other type is an
            // invariant break, not a closed enum's missing arm.
            #[allow(clippy::wildcard_enum_match_arm)]
            _ => Err(invariant("navigate-result-type-unexpected")),
        }
    }

    fn evaluate_reaches<C: Cursor<'a>>(
        &mut self,
        node: C,
        source: &ObjectReference,
        target: &ObjectReference,
        edge: &FieldRef,
    ) -> Result<bool, Halt> {
        poll(self.exec)?;
        let mut discovered: BTreeSet<ObjectReference> = BTreeSet::new();
        discovered.insert(source.clone());
        let mut queue: VecDeque<ObjectReference> = VecDeque::new();
        queue.push_back(source.clone());
        let mut found = false;
        'walk: while let Some(current) = queue.pop_front() {
            for next in self.edge_targets(node, &current, edge)? {
                poll(self.exec)?;
                if next == *target {
                    found = true;
                    break 'walk;
                }
                if discovered.insert(next.clone()) {
                    poll(self.exec)?;
                    queue.push_back(next);
                }
            }
        }
        poll(self.exec)?;
        Ok(found)
    }

    fn evaluate_reaches_end<C: Cursor<'a>>(
        &mut self,
        node: C,
        source: &ObjectReference,
        target: &ObjectReference,
        relationship: &DeclarationKey,
        near: EndSide,
        population: Option<&AuthoredBound>,
    ) -> Result<bool, Halt> {
        let objects = self.objects_for(node)?;
        // FR-380: a population with an authored bound holds at most that
        // many objects; more refuses `cardinality_out_of_bound` before any
        // evaluation step, and is no resource outcome (ADR-014 B-1).
        if let Some(bound) = population {
            check_authored_bound(objects, bound)?;
        }
        let refuse =
            |cause: NavigationRefusal| Halt::Family(FamilyResult::Refused(Box::new(cause)));
        let extents = objects.extents();
        let types = self.world.types();
        let manifest = extents
            .map(|extents| extents.manifest(types, self.exec.bounds(), self.exec.builder()))
            .transpose()
            .map_err(manifest_halt("reaches-manifest-unavailable"))?;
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
        admit_size(self.exec, LimitKind::ValueOccurrences, 1)?;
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
                poll(self.exec)?;
                if next == target {
                    found = true;
                    break 'walk;
                }
                if discovered.insert(next.clone()) {
                    admit_size(
                        self.exec,
                        LimitKind::ValueOccurrences,
                        discovered_count(&discovered),
                    )?;
                    queue.push_back(next.clone());
                }
            }
        }
        poll(self.exec)?;
        Ok(found)
    }

    fn edge_targets<C: Cursor<'a>>(
        &self,
        node: C,
        current: &ObjectReference,
        edge: &FieldRef,
    ) -> Result<Vec<ObjectReference>, Halt> {
        let declared = self
            .world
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
        let types = self.world.types();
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
                    binding: binding.as_str().to_owned(),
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
            self.exec.bounds(),
            self.exec.builder(),
        ) {
            Ok(true) => Ok((slot, !witnesses.is_empty())),
            Ok(false) => Err(refuse()),
            Err(EnvironmentError::Stopped(stop)) => Err(match self.exec.stop_record(stop.clone(), None) {
                Some(record) => Halt::Recorded(record),
                None => Halt::Stop(stop),
            }),
            Err(EnvironmentError::Failure(failure)) => {
                Err(invariant(slot_admission::fault_identifier(&failure)))
            }
        }
    }

    fn objects_for<C: Cursor<'a>>(&self, _node: C) -> Result<&'a ObjectEnvironment, Halt> {
        Ok(self.objects)
    }
    fn object_type_node(&self, id: filament_exact::EffectiveId) -> Option<String> {
        self.world.object_type_node(id)
    }
    fn pop(&mut self) -> Result<Value, Halt> {
        self.stack.pop()
    }
}

/// The option of `payload` type holding `value`, retained under the route.
fn option_of(payload: &ValueType, value: Option<Value>, exec: &Exec<'_>) -> Result<Value, Halt> {
    let (bounds, storage) = (exec.bounds(), exec.builder());
    Ok(outcome_into_stop(OptionValue::construct_admitted(
        payload.checked_copy(bounds, storage)?,
        value,
        bounds,
        storage,
    ))?)
}

/// The halt of a population manifest that could not be formed: its stop is
/// carried, and any other failure is the named invariant.
fn manifest_halt(
    identifier: &'static str,
) -> impl FnOnce(fsl_semantics::model::observation::AdmissionFailure) -> Halt {
    move |failure| match failure {
        fsl_semantics::model::observation::AdmissionFailure::Stopped(stop) => {
            Halt::Recorded(stop)
        }
        fsl_semantics::model::observation::AdmissionFailure::Refused(_)
        | fsl_semantics::model::observation::AdmissionFailure::Incomplete(_)
        | fsl_semantics::model::observation::AdmissionFailure::Fault(_) => invariant(identifier),
    }
}
