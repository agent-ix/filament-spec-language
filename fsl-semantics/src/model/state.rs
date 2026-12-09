// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120: the layer-3 state-model seam a simulator of a checked package's
//! state family calls.
//!
//! [`StateModel`] re-derives or retains the domain package views FR-106
//! admission reads and keeps the checked [`TypeEnvironment`]. It admits an initial snapshot
//! into a [`ModelState`] ([`StateModel::admit_initial`]) and builds the
//! [`Observation`] FR-107 evaluates a clause over for any state
//! ([`StateModel::observation`]). The frame decision a simulator makes
//! between two states is [`crate::model::population::decide_frame`], called
//! directly over the model's [`StateModel::population_index`].

use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::sync::{Arc, Mutex, OnceLock};

use ix_trace_rs::implements;

use filament_contract_model::{
    NativeJoinBudget, NativeJoinChargeKind, NativeJoinDeniedCharge, NativeJoinLocus,
    NativeJoinLocusSource,
};

use filament_checked::model::domain_package::DomainPackageRef;
use filament_checked::node::AuthoredBound;
use filament_exact::{EffectiveId, NodeKey, ObjectReference, Value, ValueType};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::relationship_extent::RelationshipExtent;

mod mutation;
mod storage;
pub use mutation::StateMutationAdmission;
pub use storage::{visit_state_objects_storage, StateStorageSink};

use crate::model::accounting::ModelNormalizationLimits;
use crate::model::domain_package::{
    DomainPackageRecord, FieldMemberRecord, PopulationRecord, ValueTypeRef,
};
use crate::model::index::ModelIndex;
use crate::model::intake::{ModelPackageInput, NormalizedModel};
use crate::model::normalize::EffectiveView;
use crate::model::observation::{
    admit_initial_state, failure::observation_admission, model_views, observation_facts,
    observation_facts_with_budget, observe_state, observe_state_with_budget, state_fields,
    state_reference, AdmissionFailure, DocumentRef, ModelFacts, ModelSelections, ModelView,
    Observation, ObservationLimits, PathStep, SelectedAnchor,
};
use filament_checked::key::DeclarationKey;
use filament_checked::node::EndSide;
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};

/// One complete, closed population state: for each population, its objects
/// by declared key.
#[derive(Clone, Debug)]
pub struct ModelState {
    /// Each listed population's objects, by the object's declared key.
    pub populations: BTreeMap<DeclarationKey, Arc<StateObjects>>,
    /// The relationship extents the state lists, one per listed
    /// relationship.
    pub extents: Vec<RelationshipExtent<DeclarationKey>>,
}

/// The objects of one population, with immutable keys and objects shared
/// between states until an object is written.
pub type StateObjects = BTreeMap<Arc<str>, Arc<StateObject>>;

/// The selected package declarations and effective type identities shared by
/// model reads and the checker admission wrapper.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ModelDeclarationTable {
    pub(crate) selection: DomainPackageRef,
    pub(crate) records: BTreeMap<DeclarationKey, DomainPackageRecord>,
    pub(crate) types: BTreeMap<EffectiveId, DeclarationKey>,
}

impl ModelDeclarationTable {
    pub(crate) fn new(
        selection: DomainPackageRef,
        records: BTreeMap<DeclarationKey, DomainPackageRecord>,
        types: BTreeMap<EffectiveId, DeclarationKey>,
    ) -> Self {
        Self {
            selection,
            records,
            types,
        }
    }

    /// Copy only the selected declaration rows and effective type identities.
    pub(crate) fn from_view(view: &EffectiveView) -> Self {
        let package = view.domain_package();
        Self::new(
            package.model_selection.clone(),
            package
                .records
                .iter()
                .map(|record| (record.key().clone(), record.clone()))
                .collect(),
            view.type_identities()
                .iter()
                .map(|(key, identity)| (identity.clone(), key.clone()))
                .collect(),
        )
    }

    /// Every object type's declaration key and effective identity.
    pub(crate) fn object_types(&self) -> impl Iterator<Item = (&DeclarationKey, EffectiveId)> {
        self.types
            .iter()
            .filter(|(_, key)| {
                matches!(
                    self.records.get(*key),
                    Some(DomainPackageRecord::ObjectType(_))
                )
            })
            .map(|(identity, key)| (key, identity.clone()))
    }

    /// The selected package's object type node keys in declaration order.
    pub(crate) fn object_type_model_node_keys(
        &self,
        alias: Option<&str>,
        source_package: Option<&str>,
    ) -> Vec<NodeKey> {
        self.object_types()
            .filter_map(|(declaration, _)| self.model_node_key(declaration, alias, source_package))
            .collect()
    }

    /// The model node key of one declaration in this selected package.
    pub(crate) fn model_node_key(
        &self,
        declaration: &DeclarationKey,
        alias: Option<&str>,
        source_package: Option<&str>,
    ) -> Option<NodeKey> {
        if self.selection.identity != declaration.package {
            return None;
        }
        let record = self.records.get(declaration)?;
        if alias == Some("") && matches!(record, DomainPackageRecord::ObjectType(_)) {
            return crate::model::key::source_object_node_key(declaration, source_package?);
        }
        let (tag, form) = match record {
            DomainPackageRecord::ObjectType(object) => (
                "model",
                if object.interface_features.is_some() {
                    "systems_interface"
                } else {
                    "object_type"
                },
            ),
            DomainPackageRecord::StateMachine(_) => ("model", "state_machine"),
            DomainPackageRecord::Process(_) => ("model", "process"),
            DomainPackageRecord::PersistenceInterface(_) => ("model", "persistence_interface"),
            DomainPackageRecord::Relationship(_) => ("relation", "relationship"),
            DomainPackageRecord::RecordValueType(_) => ("model", "record_value_type"),
            DomainPackageRecord::TupleValueType(_) => ("model", "tuple_value_type"),
            DomainPackageRecord::EventType(_) => ("model", "event_type"),
            DomainPackageRecord::Enum(_) => ("model", "variant_type"),
            DomainPackageRecord::Variant(_)
            | DomainPackageRecord::TuplePosition(_)
            | DomainPackageRecord::FieldMember(_)
            | DomainPackageRecord::Clause(_)
            | DomainPackageRecord::Namespace(_)
            | DomainPackageRecord::ScalarType(_)
            | DomainPackageRecord::SequenceType(_)
            | DomainPackageRecord::OptionType(_)
            | DomainPackageRecord::MapType(_)
            | DomainPackageRecord::AliasType(_)
            | DomainPackageRecord::ValueBound(_)
            | DomainPackageRecord::OperationMember(_)
            | DomainPackageRecord::Component(_)
            | DomainPackageRecord::Endpoint(_)
            | DomainPackageRecord::Allocation(_)
            | DomainPackageRecord::Population(_) => return None,
        };
        crate::model::key::model_node_key(&declaration.package, tag, form, &declaration.node).ok()
    }

    /// Every population declaration in key order, with its canonical member
    /// type and stable ordinal.
    pub(crate) fn population_domains(
        &self,
    ) -> impl Iterator<Item = (usize, &PopulationRecord, EffectiveId)> {
        self.records
            .values()
            .filter_map(|record| match record {
                DomainPackageRecord::Population(population) => Some(population),
                _ => None,
            })
            .enumerate()
            .filter_map(|(ordinal, population)| {
                let canonical = population.member_types.iter().min()?;
                let identity = self.types.iter().find_map(|(identity, declared)| {
                    (declared == canonical).then_some(identity.clone())
                })?;
                Some((ordinal, population, identity))
            })
    }

    /// The populations covering `target`, before any unit-specific bound is
    /// interpreted by the checker.
    #[implements("FR-104-AC-5")]
    pub(crate) fn populations_of<'a>(
        &'a self,
        target: &EffectiveId,
        bounds: &'a BTreeMap<DeclarationKey, AuthoredBound>,
        conforms: impl Fn(EffectiveId, EffectiveId) -> bool,
    ) -> Vec<(
        usize,
        &'a DeclarationKey,
        EffectiveId,
        Option<&'a AuthoredBound>,
    )> {
        let covers = |member: &DeclarationKey| {
            self.types.iter().any(|(identity, declared)| {
                declared == member
                    && (identity == target || conforms(target.clone(), identity.clone()))
            })
        };
        self.population_domains()
            .filter(|(_, population, _)| population.member_types.iter().any(covers))
            .map(|(ordinal, population, canonical)| {
                (
                    ordinal,
                    &population.key,
                    canonical,
                    bounds.get(&population.key),
                )
            })
            .collect()
    }

    /// The populations whose member types overlap `target` by subtyping.
    pub(crate) fn populations_overlapping<'a>(
        &'a self,
        target: &EffectiveId,
        bounds: &'a BTreeMap<DeclarationKey, AuthoredBound>,
        conforms: impl Fn(EffectiveId, EffectiveId) -> bool,
    ) -> Vec<(
        usize,
        &'a DeclarationKey,
        EffectiveId,
        Option<&'a AuthoredBound>,
    )> {
        let overlaps = |member: &DeclarationKey| {
            self.types.iter().any(|(identity, declared)| {
                declared == member
                    && (identity == target
                        || conforms(target.clone(), identity.clone())
                        || conforms(identity.clone(), target.clone()))
            })
        };
        self.population_domains()
            .filter(|(_, population, _)| population.member_types.iter().any(overlaps))
            .map(|(ordinal, population, canonical)| {
                (
                    ordinal,
                    &population.key,
                    canonical,
                    bounds.get(&population.key),
                )
            })
            .collect()
    }
}

/// Resolve the covering population across selected declaration tables.
#[implements("FR-104-AC-5")]
pub(crate) fn population_of(
    models: &[(
        &ModelDeclarationTable,
        &BTreeMap<DeclarationKey, AuthoredBound>,
    )],
    object: EffectiveId,
    types: &TypeEnvironment,
) -> Result<Option<PopulationDomain>, Vec<DeclarationKey>> {
    let mut package_roots = BTreeSet::new();
    let found: Vec<(usize, &DeclarationKey, EffectiveId, Option<&AuthoredBound>)> = models
        .iter()
        .filter(|(model, _)| package_roots.insert(model.selection.identity.as_str()))
        .flat_map(|(model, bounds)| {
            model.populations_of(&object, bounds, |sub, sup| types.conforms(sub, sup))
        })
        .collect();
    match found.as_slice() {
        [] => Ok(None),
        [(ordinal, _, member, bound)] => Ok(Some(filament_checked::construct::population_domain(
            member.clone(),
            *ordinal,
            bound.map(|bound| bound.maximum),
        ))),
        many => {
            let mut keys: Vec<DeclarationKey> =
                many.iter().map(|(_, key, _, _)| (*key).clone()).collect();
            keys.sort();
            Err(keys)
        }
    }
}

/// Resolve all populations whose member types overlap `object`.
#[implements("FR-336-AC-7")]
pub(crate) fn populations_overlapping(
    models: &[(
        &ModelDeclarationTable,
        &BTreeMap<DeclarationKey, AuthoredBound>,
    )],
    object: EffectiveId,
    types: &TypeEnvironment,
) -> Vec<PopulationDomain> {
    let mut package_roots = BTreeSet::new();
    let mut found: Vec<(&DeclarationKey, PopulationDomain)> = models
        .iter()
        .filter(|(model, _)| package_roots.insert(model.selection.identity.as_str()))
        .flat_map(|(model, bounds)| {
            model.populations_overlapping(&object, bounds, |sub, sup| types.conforms(sub, sup))
        })
        .map(|(ordinal, key, member, bound)| {
            (
                key,
                filament_checked::construct::population_domain(
                    member,
                    ordinal,
                    bound.map(|bound| bound.maximum),
                ),
            )
        })
        .collect();
    found.sort_by_key(|(key, _)| *key);
    found.into_iter().map(|(_, domain)| domain).collect()
}

/// One population domain of a requested item (FR-104 "Requirements").
pub use filament_checked::model::population::PopulationDomain;

impl ModelState {
    /// The object to write, detaching this state's population and object
    /// from the other states that share them. An absent object stays absent.
    #[implements("FR-120-AC-11")]
    pub fn object_mut(
        &mut self,
        population: &DeclarationKey,
        key: &str,
    ) -> Option<&mut StateObject> {
        match self.object_mut_with_admission(population, key, &mut mutation::Plain) {
            Ok(object) => object,
            Err(never) => match never {},
        }
    }
}

/// One object of a [`ModelState`].
#[derive(Clone, Debug)]
pub struct StateObject {
    /// The object's most-specific type.
    pub type_identity: DeclarationKey,
    /// The object's present declared field values, by the field's own
    /// declaration key. A field declared `?` that the object leaves absent
    /// has no entry.
    pub fields: BTreeMap<DeclarationKey, Value>,
}

/// One declared field of an object type, in the type's effective attribute
/// order.
#[derive(Clone, Debug)]
pub struct StateField {
    /// The field's own declaration key, the key a [`StateObject`] holds its
    /// value under.
    pub key: DeclarationKey,
    /// The field's declared name.
    pub name: String,
    /// The field's declared value type.
    pub value_type: ValueType,
    /// Whether the field is declared `?` and so may be absent.
    pub optional: bool,
}

/// A `min` or `max` bound on the quantities a member holds (FSpec FR-154
/// "Unit bounds"): read from a constraint on the unit the quantity is typed
/// by, or on an alias on the way to it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemberBound {
    /// The member whose value holds the quantities: an object type's field
    /// (the key a [`StateObject`] holds its value under), an operation
    /// parameter, or an operation for its result.
    pub member: DeclarationKey,
    /// The record fields from the member's value down to the quantity,
    /// outermost first: empty when the member is typed by the unit itself.
    pub path: Vec<String>,
    /// The constraint's declaration key.
    pub constraint: DeclarationKey,
    /// `max` or `min`.
    pub upper: bool,
    /// The bound, a magnitude in the unit.
    pub bound: filament_exact::Rational,
}

impl MemberBound {
    /// The constraint's keyword, `max` or `min`.
    pub fn keyword(&self) -> &'static str {
        if self.upper {
            "max"
        } else {
            "min"
        }
    }

    /// The bound spelled canonically, as the constraint's `operands.value`
    /// is: `n`, or `n/d` when the denominator is not 1.
    pub fn canonical_bound(&self) -> String {
        if self.bound.denominator() == &filament_exact::Integer::from(1_i64) {
            self.bound.numerator().to_string()
        } else {
            self.bound.to_string()
        }
    }

    /// Whether a quantity of `magnitude` satisfies the bound, equality
    /// satisfying.
    pub(crate) fn admits_magnitude(&self, magnitude: &filament_exact::Rational) -> bool {
        if self.upper {
            magnitude <= &self.bound
        } else {
            magnitude >= &self.bound
        }
    }

    /// Whether the quantity `value` satisfies the bound, equality
    /// satisfying; `true` for any value that is no quantity.
    pub fn admits(&self, value: &Value) -> bool {
        let Value::Quantity(quantity) = value else {
            return true;
        };
        self.admits_magnitude(quantity.magnitude())
    }

    /// The first quantity the member's value `value` holds at [`Self::path`]
    /// that violates the bound, with its path below the member: through
    /// each element of a collection, the payload of a present optional
    /// value and the record field the path names, read by `types`.
    pub fn violation(&self, value: &Value, types: &TypeEnvironment) -> Option<Vec<PathStep>> {
        violation_at(self, value, &self.path, types)
    }
}

/// [`MemberBound::violation`] with `rest` of the path still to walk.
#[implements("FR-106-AC-89")]
fn violation_at(
    bound: &MemberBound,
    value: &Value,
    rest: &[String],
    types: &TypeEnvironment,
) -> Option<Vec<PathStep>> {
    let mut walk = ViolationWalk {
        bound,
        types,
        steps: Vec::new(),
        found: None,
    };
    let Ok(_) = fold(&mut walk, (value, rest, None));
    walk.found
}

/// The walk of [`violation_at`] on the heap stack of [`fold`]: a node is a
/// value, the path still to walk below it, and the step that reached it.
/// `steps` is the path to the node being entered, pushed in `enter` and
/// popped in `exit`; the path of the first violation is copied once, where
/// it is found, so a deep value costs no quadratic prefixing.
struct ViolationWalk<'a> {
    bound: &'a MemberBound,
    types: &'a TypeEnvironment,
    steps: Vec<PathStep>,
    found: Option<Vec<PathStep>>,
}

/// A value to read, the path still to walk below it, and the step that
/// reached it (none for the root).
type ViolationNode<'a> = (&'a Value, &'a [String], Option<PathStep>);

impl<'a> Fold for ViolationWalk<'a> {
    type Node = ViolationNode<'a>;
    /// Whether the node's step is on `steps`, and whether it is the violation.
    type Frame = (bool, bool);
    type Out = bool;
    type Err = Infallible;

    fn enter(
        &mut self,
        (value, rest, step): ViolationNode<'a>,
        kids: &mut Kids<'_, '_, ViolationNode<'a>>,
    ) -> Result<Entered<(bool, bool), bool>, Infallible> {
        let pushed = step.is_some();
        if let Some(step) = step {
            self.steps.push(step);
        }
        let mut hit = false;
        match value {
            Value::Collection(collection) => {
                kids.extend(
                    collection
                        .elements()
                        .iter()
                        .enumerate()
                        .map(|(index, element)| (element, rest, Some(PathStep::Index(index)))),
                );
            }
            Value::Option(option) => {
                if let Some(payload) = option.payload() {
                    kids.push((payload, rest, Some(PathStep::OptionValue)));
                }
            }
            Value::Map(map) => {
                kids.extend(
                    map.entries()
                        .iter()
                        .enumerate()
                        .map(|(index, (_, held))| (held, rest, Some(PathStep::Index(index)))),
                );
            }
            Value::Composite(composite) => {
                if let Some(field) = self.field(composite, rest) {
                    kids.push(field);
                }
            }
            value => {
                hit = rest.is_empty() && !self.bound.admits(value);
                if hit {
                    self.found = Some(self.steps.clone());
                }
            }
        }
        Ok(Entered::Open((pushed, hit)))
    }

    fn after_child(&mut self, _: &mut (bool, bool), violated: &bool) -> Result<Flow, Infallible> {
        Ok(if *violated {
            Flow::Skip
        } else {
            Flow::Continue
        })
    }

    fn exit(&mut self, (pushed, hit): (bool, bool), kids: &mut [bool]) -> Result<bool, Infallible> {
        if pushed {
            self.steps.pop();
        }
        Ok(hit || kids.iter().any(|violated| *violated))
    }
}

impl<'a> ViolationWalk<'a> {
    /// The field of `composite` that the path names: the node holding its
    /// value, below the rest of the path, and the step that reaches it;
    /// `None` when the path names no present field.
    fn field(
        &self,
        composite: &'a filament_exact::CompositeValue,
        rest: &'a [String],
    ) -> Option<ViolationNode<'a>> {
        let (name, rest) = rest.split_first()?;
        let (slot, step) = match self
            .types
            .composite(composite.declaration().clone())?
            .shape()
        {
            CompositeShape::Record(fields) => (
                fields.iter().position(|field| field.name() == name)?,
                PathStep::Field(name.clone()),
            ),
            CompositeShape::Tuple(_) => {
                let slot = name.parse().ok()?;
                (slot, PathStep::Index(slot))
            }
            CompositeShape::Union(_) => return None,
        };
        let filament_exact::FieldValue::Present(inner) = composite.slots().get(slot)? else {
            return None;
        };
        Some((inner, rest, Some(step)))
    }
}

/// The bounds of every member of `views`' packages (FSpec FR-154 "Unit
/// bounds"): for a quantity of the unit `u` an object or state-machine
/// context field, an operation parameter or result holds, directly, through
/// aliases, as a sequence's items, a map's values or a field of a record or
/// event it holds, every bound on `u` itself and every bound on an alias the
/// quantity's type passes. A bound on an alias bounds no other member of `u`.
#[implements("FR-106-AC-85")]
#[implements("FR-106-AC-87")]
#[implements("FR-106-AC-89")]
pub(crate) fn member_bounds(views: &[ModelView]) -> Vec<MemberBound> {
    let mut bounds = Vec::new();
    for view in views {
        let records = &view.view.domain_package().records;
        let walk = Walk::new(records, true);
        for record in records {
            match record {
                DomainPackageRecord::FieldMember(field) => {
                    walk.member(&field.key, &field.value_type, &mut Vec::new(), &mut bounds);
                }
                DomainPackageRecord::OperationMember(operation) => {
                    for parameter in &operation.parameters {
                        walk.member(
                            &parameter.key,
                            &parameter.value_type,
                            &mut Vec::new(),
                            &mut bounds,
                        );
                    }
                    if let Some(result) = &operation.result {
                        walk.member(
                            &operation.key,
                            &result.value_type,
                            &mut Vec::new(),
                            &mut bounds,
                        );
                    }
                }
                _ => {}
            }
        }
    }
    bounds
}

/// The unit bounds on the slots of each model composite of some packages: a
/// record's or event's fields and a tuple's positions, by the composite's node
/// key. A bound's path is its one slot (the field name or the position's data
/// slot); a composite the slot holds, as a variant's payload does, is bounded
/// by its own entry, so a recursive type has a finite one.
#[derive(Clone, Debug, Default)]
pub struct CompositeBounds {
    slots: BTreeMap<filament_exact::NodeKey, Vec<MemberBound>>,
    /// The bounds a value typed by a model alias holds, by the alias's node
    /// (`ix://<package>/<path>`): the alias is the bounded member. A source
    /// position typed by the alias is checked against them (FSpec FR-154-AC-31).
    aliases: BTreeMap<String, Vec<MemberBound>>,
    /// The bounds on the quantities a field member holds directly, by the
    /// field's node: the bounds of a postcondition assignment to the field
    /// (FSpec FR-154-AC-31).
    fields: BTreeMap<String, Vec<MemberBound>>,
    /// The bounds on the quantities an operation parameter holds, by the
    /// parameter's node: the bounds of an argument to the parameter
    /// (FSpec FR-154-AC-31).
    parameters: BTreeMap<String, Vec<MemberBound>>,
}

impl CompositeBounds {
    /// The slot bounds of every composite the packages of `views` declare.
    pub fn of<'v>(views: impl IntoIterator<Item = &'v EffectiveView>) -> Self {
        Self::of_records(
            views
                .into_iter()
                .map(|view| view.domain_package().records.as_slice()),
        )
    }

    /// The slot bounds of every composite declared by `packages`, each one
    /// package's records.
    pub(crate) fn of_records<'r>(
        packages: impl IntoIterator<Item = &'r [DomainPackageRecord]>,
    ) -> Self {
        let mut slots = BTreeMap::new();
        let mut aliases = BTreeMap::new();
        let mut fields = BTreeMap::new();
        let mut parameters = BTreeMap::new();
        for records in packages {
            if !records
                .iter()
                .any(|record| matches!(record, DomainPackageRecord::ValueBound(_)))
            {
                continue;
            }
            let walk = Walk::new(records, false);
            for record in records {
                if let DomainPackageRecord::AliasType(alias) = record {
                    let mut bounds = Vec::new();
                    let held = ValueTypeRef::Package(alias.key.clone());
                    walk.member(&alias.key, &held, &mut Vec::new(), &mut bounds);
                    if !bounds.is_empty() {
                        aliases.insert(alias.key.node.clone(), bounds);
                    }
                }
                if let DomainPackageRecord::FieldMember(field) = record {
                    let mut bounds = Vec::new();
                    walk.member(&field.key, &field.value_type, &mut Vec::new(), &mut bounds);
                    if !bounds.is_empty() {
                        fields.insert(field.key.node.clone(), bounds);
                    }
                }
                if let DomainPackageRecord::OperationMember(operation) = record {
                    for parameter in &operation.parameters {
                        let mut bounds = Vec::new();
                        walk.member(
                            &parameter.key,
                            &parameter.value_type,
                            &mut Vec::new(),
                            &mut bounds,
                        );
                        if !bounds.is_empty() {
                            parameters.insert(parameter.key.node.clone(), bounds);
                        }
                    }
                }
                let bounds = walk.slots(record);
                if bounds.is_empty() {
                    continue;
                }
                // A key that cannot be formed declares no composite a value
                // could name.
                if let Ok(Some(node)) = crate::check::record_node_key(record) {
                    slots.insert(node, bounds);
                }
            }
        }
        Self {
            slots,
            aliases,
            fields,
            parameters,
        }
    }

    /// The bounds on a quantity a source position typed by the model alias
    /// `node` holds; empty for an alias no package bounds.
    pub(crate) fn alias_bounds(&self, node: &str) -> &[MemberBound] {
        self.aliases.get(node).map_or(&[], Vec::as_slice)
    }

    /// The bounds on the quantities the field member `node` holds; empty for
    /// a field no package bounds.
    pub(crate) fn field_bounds(&self, node: &str) -> &[MemberBound] {
        self.fields.get(node).map_or(&[], Vec::as_slice)
    }

    /// The bounds on the quantities the operation parameter `node` holds;
    /// empty for a parameter no package bounds.
    pub(crate) fn parameter_bounds(&self, node: &str) -> &[MemberBound] {
        self.parameters.get(node).map_or(&[], Vec::as_slice)
    }

    /// The bounds on the slots of the composite `node`, each path naming its
    /// slot; empty for a composite no package bounds.
    pub(crate) fn slot_bounds(&self, node: &filament_exact::NodeKey) -> &[MemberBound] {
        self.slots.get(node).map_or(&[], Vec::as_slice)
    }

    /// The first bound a quantity held by a composite inside `value`
    /// violates, with the steps from `value` down to the quantity. `value`
    /// is walked on an explicit stack, in slot order, outermost composite
    /// first.
    #[implements("FR-650-AC-24")]
    pub fn violation(
        &self,
        value: &Value,
        types: &TypeEnvironment,
    ) -> Option<(&MemberBound, Vec<PathStep>)> {
        if self.slots.is_empty() {
            return None;
        }
        // Each visited value with the step that reached it and the visit that
        // holds it, so a path is built only for a violation.
        let mut visits: Vec<(&Value, Option<(usize, PathStep)>)> = vec![(value, None)];
        let mut pending = vec![0_usize];
        while let Some(current) = pending.pop() {
            let value = visits[current].0;
            let declared = match value {
                Value::Composite(composite) => self.slots.get(composite.declaration()),
                _ => None,
            };
            for bound in declared.into_iter().flatten() {
                if let Some(below) = bound.violation(value, types) {
                    let mut steps = Vec::new();
                    let mut at = current;
                    while let Some((holder, step)) = &visits[at].1 {
                        steps.push(step.clone());
                        at = *holder;
                    }
                    steps.reverse();
                    steps.extend(below);
                    return Some((bound, steps));
                }
            }
            let first = visits.len();
            let mut held = |step: PathStep, value| visits.push((value, Some((current, step))));
            match value {
                Value::Collection(collection) => {
                    for (index, element) in collection.elements().iter().enumerate() {
                        held(PathStep::Index(index), element);
                    }
                }
                Value::Map(map) => {
                    for (index, (_, value)) in map.entries().iter().enumerate() {
                        held(PathStep::Index(index), value);
                    }
                }
                Value::Option(option) => {
                    if let Some(payload) = option.payload() {
                        held(PathStep::OptionValue, payload);
                    }
                }
                Value::Union(union) => {
                    for (index, payload) in union.payload().iter().enumerate() {
                        held(PathStep::Index(index), payload);
                    }
                }
                Value::Composite(composite) => {
                    let shape = types
                        .composite(composite.declaration().clone())
                        .map(filament_semantic_value::declaration::CompositeDeclaration::shape);
                    for (slot, field) in composite.slots().iter().enumerate() {
                        let filament_exact::FieldValue::Present(inner) = field else {
                            continue;
                        };
                        let step = match shape {
                            Some(CompositeShape::Record(fields)) => fields
                                .get(slot)
                                .map(|field| PathStep::Field(field.name().to_owned())),
                            _ => Some(PathStep::Index(slot)),
                        };
                        if let Some(step) = step {
                            held(step, inner);
                        }
                    }
                }
                _ => {}
            }
            pending.extend((first..visits.len()).rev());
        }
        None
    }
}

/// The walk of one package's records for [`member_bounds`] and
/// [`CompositeBounds`].
struct Walk<'r> {
    records: &'r [DomainPackageRecord],
    by_key: BTreeMap<&'r DeclarationKey, &'r DomainPackageRecord>,
    fields: BTreeMap<&'r DeclarationKey, Vec<&'r FieldMemberRecord>>,
    /// Whether a member's bounds reach into the records it holds.
    into_records: bool,
}

impl<'r> Walk<'r> {
    fn new(records: &'r [DomainPackageRecord], into_records: bool) -> Self {
        let by_key = records
            .iter()
            .map(|record| (record.key(), record))
            .collect();
        let mut fields: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for record in records {
            if let DomainPackageRecord::FieldMember(field) = record {
                fields.entry(&field.owner).or_default().push(field);
            }
        }
        Self {
            records,
            by_key,
            fields,
            into_records,
        }
    }

    /// The fields the record or event `key` holds, its own and those it
    /// inherits, each with its declared name.
    #[implements("FR-106-AC-89")]
    fn record_fields(&self, key: &'r DeclarationKey) -> Vec<(&'r str, &'r FieldMemberRecord)> {
        let mut seen = BTreeSet::new();
        let mut owners = vec![key];
        let mut held = Vec::new();
        while let Some(owner) = owners.pop() {
            if !seen.insert(owner) {
                continue;
            }
            match self.by_key.get(owner) {
                Some(DomainPackageRecord::RecordValueType(record)) => {
                    owners.extend(&record.supertypes);
                }
                Some(DomainPackageRecord::EventType(event)) => owners.extend(&event.supertypes),
                _ => continue,
            }
            held.extend(
                self.fields
                    .get(owner)
                    .into_iter()
                    .flatten()
                    .filter_map(|field| {
                        crate::model::intake::member_identity_name(
                            &field.owner.node,
                            &field.key.node,
                        )
                        .map(|name| (name, *field))
                    }),
            );
        }
        held
    }

    /// The bounds on the quantities the slots of the composite `record`
    /// declares; empty for a record that declares no composite.
    fn slots(&self, record: &'r DomainPackageRecord) -> Vec<MemberBound> {
        let mut bounds = Vec::new();
        let mut slot = |member: &DeclarationKey, value_type: &ValueTypeRef, name: String| {
            self.member(member, value_type, &mut vec![name], &mut bounds);
        };
        match record {
            DomainPackageRecord::RecordValueType(_) | DomainPackageRecord::EventType(_) => {
                for (name, field) in self.record_fields(record.key()) {
                    slot(&field.key, &field.value_type, name.to_owned());
                }
            }
            DomainPackageRecord::TupleValueType(tuple) => {
                let mut positions: Vec<_> = self
                    .records
                    .iter()
                    .filter_map(|record| match record {
                        DomainPackageRecord::TuplePosition(position)
                            if position.owner == tuple.key =>
                        {
                            Some(position)
                        }
                        _ => None,
                    })
                    .collect();
                positions.sort_by_key(|position| position.ordinal);
                let slots =
                    crate::model::domain_package::tuple_data_projection(self.records, &tuple.key);
                for (position, data) in positions.into_iter().zip(slots) {
                    if let Some(data) = data {
                        slot(&position.key, &position.value_type, data.to_string());
                    }
                }
            }
            _ => {}
        }
        bounds
    }

    /// The bounds on the quantities a value of `value_type` holds at
    /// `path` below `member`.
    fn member(
        &self,
        member: &DeclarationKey,
        value_type: &ValueTypeRef,
        path: &mut Vec<String>,
        bounds: &mut Vec<MemberBound>,
    ) {
        let mut walk = MemberWalk {
            records: self,
            member,
            path,
            bounds,
        };
        let Ok(()) = fold(&mut walk, (value_type, None));
    }
}

/// The walk of [`Walk::member`] on the heap stack of [`fold`]: a node is a
/// value type and the field name it was reached by (none for the root).
/// `path` holds the field names down to the node being entered, pushed in
/// `enter` and popped in `exit`, and `bounds` takes each unit's bounds in
/// pre-order.
struct MemberWalk<'w, 'r> {
    records: &'w Walk<'r>,
    member: &'w DeclarationKey,
    path: &'w mut Vec<String>,
    bounds: &'w mut Vec<MemberBound>,
}

impl<'w, 'r: 'w> Fold for MemberWalk<'w, 'r> {
    type Node = (&'w ValueTypeRef, Option<&'w str>);
    /// Whether the node's field name is on `path`.
    type Frame = bool;
    type Out = ();
    type Err = Infallible;

    fn enter(
        &mut self,
        (value_type, name): (&'w ValueTypeRef, Option<&'w str>),
        kids: &mut Kids<'_, '_, (&'w ValueTypeRef, Option<&'w str>)>,
    ) -> Result<Entered<bool, ()>, Infallible> {
        if let Some(name) = name {
            self.path.push(name.to_owned());
        }
        self.read(value_type, kids);
        Ok(Entered::Open(name.is_some()))
    }

    fn exit(&mut self, named: bool, _: &mut [()]) -> Result<(), Infallible> {
        if named {
            self.path.pop();
        }
        Ok(())
    }
}

impl<'w, 'r: 'w> MemberWalk<'w, 'r> {
    /// Follow `value_type` through aliases, sequences, options and map
    /// values: a record's fields become the node's children, and a unit
    /// takes the bounds that apply to it.
    fn read(
        &mut self,
        value_type: &'w ValueTypeRef,
        kids: &mut Kids<'_, '_, (&'w ValueTypeRef, Option<&'w str>)>,
    ) {
        let records = self.records;
        let mut aliases = Vec::new();
        let mut value_type = value_type;
        let mut steps = 0_usize;
        while let ValueTypeRef::Package(key) = value_type {
            steps += 1;
            if steps > records.records.len() {
                return;
            }
            let Some((&key, &record)) = records.by_key.get_key_value(key) else {
                return;
            };
            value_type = match record {
                DomainPackageRecord::AliasType(alias) => {
                    aliases.push(key);
                    &alias.target
                }
                DomainPackageRecord::SequenceType(sequence) => &sequence.items,
                DomainPackageRecord::OptionType(option) => &option.inner,
                DomainPackageRecord::MapType(map) => &map.values,
                DomainPackageRecord::RecordValueType(_) | DomainPackageRecord::EventType(_)
                    if records.into_records && self.path.len() < records.records.len() =>
                {
                    kids.extend(
                        records
                            .record_fields(key)
                            .into_iter()
                            .map(|(name, field)| (&field.value_type, Some(name))),
                    );
                    return;
                }
                _ => return,
            };
        }
        let ValueTypeRef::Unit(unit) = value_type else {
            return;
        };
        for record in records.records {
            let DomainPackageRecord::ValueBound(bound) = record else {
                continue;
            };
            let applies = match &bound.alias {
                Some(alias) => aliases.contains(&alias),
                None => bound.target == ValueTypeRef::Unit(unit.clone()),
            };
            if applies {
                self.bounds.push(MemberBound {
                    member: self.member.clone(),
                    path: self.path.clone(),
                    constraint: bound.key.clone(),
                    upper: bound.upper,
                    bound: bound.value.clone(),
                });
            }
        }
    }
}

/// One population of the selected models and its declared member types.
#[derive(Clone, Debug)]
pub struct StatePopulation {
    /// The population's declaration key.
    pub key: DeclarationKey,
    /// The population's declared member types, in declaration order.
    pub member_types: Vec<DeclarationKey>,
    /// Whether the population is declared `symmetric` (FR-150).
    pub symmetric: bool,
}

/// The populations and relationships of one selected model.
#[derive(Clone, Debug)]
pub struct StateModelMembers {
    /// The model's name: its package identity.
    pub name: String,
    /// Its populations, in ascending declaration key.
    pub populations: Vec<StatePopulation>,
    /// Its relationships' declaration keys, in ascending order.
    pub relationships: Vec<DeclarationKey>,
}

/// Why [`StateModel::read_state_object_types`] stopped.
#[derive(Debug)]
pub enum StateObjectTypesFailure {
    /// A retained owner's original allowance was exhausted at its first
    /// unpaid charge, or the model retains no owner to charge.
    Admission(AdmissionFailure),
    /// Assembly refused a declaration, the request was cancelled, or a model
    /// type is left without checked attributes.
    Assembly(crate::check::AssemblyRefusal),
}

/// FR-106's re-derived model views and the checked type environment.
#[derive(Debug)]
pub struct StateModel {
    pub(crate) views: Vec<ModelView>,
    pub(crate) types: StateTypes,
    pub(crate) limits: ModelNormalizationLimits,
    observation_facts: OnceLock<Result<ModelFacts, AdmissionFailure>>,
    normalized_models: Option<Arc<Vec<NormalizedModel>>>,
    // Only actual original fields() products enter this native owner cache.
    // Effective identity is the same first-view resolution used by state_fields.
    shared_fields: Mutex<BTreeMap<EffectiveId, Arc<Vec<StateField>>>>,
}

#[derive(Debug)]
pub(crate) enum StateTypes {
    Owned(Box<TypeEnvironment>),
    Shared(Arc<dyn filament_semantic_value::relationship_extent::TypeEnvironmentOwner>),
}

impl std::ops::Deref for StateTypes {
    type Target = TypeEnvironment;

    #[implements("FR-226-AC-13")]
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(types) => types,
            Self::Shared(owner) => owner.type_environment(),
        }
    }
}

/// A failure to retain or select genuine normalized model owners.
#[derive(Debug, thiserror::Error)]
pub enum RetainedModelFailure {
    /// Selected owners came from incompatible structural admission policies.
    #[error(
        "normalized model structural policies differ between owners {first_owner} and {owner}"
    )]
    IncompatiblePolicy {
        /// Index of the first selected owner in the shared owner vector.
        first_owner: usize,
        /// That owner's original structural ancestor bound.
        first_ancestor_steps: u64,
        /// Index of the incompatible owner in the shared owner vector.
        owner: usize,
        /// The incompatible owner's original structural ancestor bound.
        ancestor_steps: u64,
    },
    /// A requested model is absent, duplicated, or supplied more than once.
    #[error("normalized model selection is missing or duplicated at {selection}")]
    Selection {
        /// Position in the caller's requested selection list.
        selection: usize,
    },
    /// The original model's normalization allowance refused inspection.
    #[error("normalized model reference inspection was denied")]
    Normalization {
        /// Index of the original owner whose meter denied the inspection.
        owner: usize,
        /// The original normalization refusal, unchanged.
        incomplete: crate::model::accounting::NormalizationIncomplete,
    },
    /// The invocation's native allowance refused wrapper work or storage.
    #[error("retained model wrapper charge was denied")]
    Native {
        /// The original first unpaid charge.
        denied: NativeJoinDeniedCharge,
        /// The original first unpaid location.
        locus: Option<NativeJoinLocus>,
        /// The original configured bound for the denied resource.
        configured_bound: u64,
    },
    /// Wrapper allocation failed after its reservation was admitted.
    #[error("retained model wrapper allocation failed")]
    Allocation,
}

fn retain_charge(
    budget: &mut NativeJoinBudget,
    kind: NativeJoinChargeKind,
    amount: u128,
    source: NativeJoinLocusSource,
) -> Result<(), RetainedModelFailure> {
    let locus = NativeJoinLocus {
        source,
        form: "retained-normalized-model",
    };
    budget
        .accounted_charge(kind, amount, locus)
        .map_err(|denied| RetainedModelFailure::Native {
            denied,
            locus: budget.first_unpaid_locus(),
            configured_bound: match denied.kind {
                NativeJoinChargeKind::Work => budget.work_limit(),
                NativeJoinChargeKind::Storage => budget.storage_limit(),
            },
        })
}

impl StateModel {
    /// The type environment admitted with this model and its selected packages.
    pub fn type_environment(&self) -> &TypeEnvironment {
        &self.types
    }

    /// Restore the complete data declarations of dense models from this
    /// model's existing admitted views. Each source has already been joined
    /// to its actual selected object node and source declaration region.
    /// Clock places remain outside the data environment. No model is
    /// re-normalized and the admitted views and their allowances are retained.
    pub fn read_dense_data_types(
        &mut self,
        sources: &[crate::check::ModelTimeSource],
        units: &BTreeMap<String, filament_exact::UnitId>,
    ) -> Result<&TypeEnvironment, crate::check::AssemblyRefusal> {
        let mut types = (*self.types).clone();
        for source in sources {
            let view = self.views.iter().find(|view| {
                !view.is_source()
                    && view.view.domain_package().model_selection.identity == source.model
                    && ModelDeclarationTable::from_view(&view.view)
                        .object_type_model_node_keys(None, None)
                        .as_slice()
                        == [source.model_node.clone()]
            });
            let Some(view) = view else {
                return Err(crate::check::AssemblyRefusal::single(
                    crate::check::AssemblyError {
                        span: source.span,
                        cause: crate::check::AssemblyCause::ModelType {
                            alias: source.model.clone(),
                            node: source.model_node.to_string(),
                        },
                    },
                ));
            };
            types =
                crate::check::dense_model_data_environment(&view.view, source.span, &types, units)?;
        }
        self.types = StateTypes::Owned(Box::new(types));
        self.observation_facts.take();
        Ok(&self.types)
    }

    /// How many state-machine and process object types the selected domain
    /// packages declare, the work [`Self::read_state_object_types`] performs.
    pub fn state_object_declaration_count(&self) -> usize {
        self.views
            .iter()
            .filter(|view| !view.is_source())
            .flat_map(|view| view.view.domain_package().records.iter())
            .filter(|record| {
                matches!(
                    record,
                    DomainPackageRecord::StateMachine(_) | DomainPackageRecord::Process(_)
                )
            })
            .count()
    }

    /// Declare the state-machine and process object types of this model's
    /// retained normalization owners beside the types it holds, as S3's
    /// assembly declares them. A package world projected from Contract IR
    /// declares object types only, so a snapshot naming a lifecycle or
    /// process would otherwise fault. No model is re-normalized. Each owner
    /// pays one work unit per declaration to its original meter (ceiling,
    /// counter and cancellation), and type admission runs under that owner's
    /// `ancestor_steps` and the work it has left, and under `cancel`; no
    /// allowance is granted here.
    ///
    /// # Errors
    ///
    /// [`StateObjectTypesFailure::Admission`] when an owner's allowance is
    /// exhausted at its first unpaid charge or the model retains no owners;
    /// [`StateObjectTypesFailure::Assembly`] when assembly cannot type a
    /// member, `cancel` is tripped, or a model type is left without attributes.
    #[implements("FR-940-AC-66", "FR-940-AC-67")]
    pub fn read_state_object_types(
        &mut self,
        units: &BTreeMap<String, filament_exact::UnitId>,
        cancel: &filament_exact::Cancel,
    ) -> Result<&TypeEnvironment, StateObjectTypesFailure> {
        use crate::model::accounting::{NormalizationChargePoint, NormalizationLimitKind};
        let owners = self.normalized_models.clone().ok_or_else(|| {
            StateObjectTypesFailure::Admission(observation_admission(
                "state-object-types-need-retained-owners",
            ))
        })?;
        let span = fsl_foundation::Span { start: 0, end: 0 };
        let mut types = (*self.types).clone();
        for owner in owners.iter().filter(|owner| !owner.source) {
            let declarations = owner
                .view()
                .domain_package()
                .records
                .iter()
                .filter(|record| {
                    matches!(
                        record,
                        DomainPackageRecord::StateMachine(_) | DomainPackageRecord::Process(_)
                    )
                })
                .count();
            if declarations == 0 {
                continue;
            }
            owner
                .charge_reference_work(
                    NormalizationChargePoint::NormalizeDeclaration,
                    u64::try_from(declarations).unwrap_or(u64::MAX),
                )
                .map_err(|incomplete| {
                    StateObjectTypesFailure::Admission(AdmissionFailure::Refused(Box::new(
                        crate::model::observation::normalization_limit_record(&incomplete),
                    )))
                })?;
            let limits = owner.normalization_limits();
            let environment = filament_semantic_value::declaration::TypeEnvironmentLimits {
                ancestor_steps: limits.ancestor_steps,
                work_units: limits
                    .work_units
                    .saturating_sub(owner.consumed(NormalizationLimitKind::WorkUnits)),
            };
            types = crate::check::state_object_environment(
                owner.view(),
                span,
                &types,
                units,
                environment,
                cancel,
            )
            .map_err(StateObjectTypesFailure::Assembly)?;
        }
        self.types = StateTypes::Owned(Box::new(types));
        self.observation_facts.take();
        Ok(&self.types)
    }

    /// Refuse, at its original declaration, an object type of a selected
    /// domain package that has no checked attributes: the snapshot admission
    /// of a value-invariant run would otherwise find it and fault. Other
    /// analyses never read such a type's attributes and do not call this.
    ///
    /// # Errors
    ///
    /// [`StateObjectTypesFailure::Assembly`] naming the declaration.
    pub fn require_object_attributes(&self) -> Result<(), StateObjectTypesFailure> {
        let span = fsl_foundation::Span { start: 0, end: 0 };
        for view in self.views.iter().filter(|view| !view.is_source()) {
            for (key, effective) in view.view.type_identities() {
                if view.view.object_universe_of(key).is_some()
                    && self.types.attributes(effective.clone()).is_none()
                {
                    return Err(StateObjectTypesFailure::Assembly(
                        crate::check::AssemblyRefusal::single(crate::check::AssemblyError {
                            span,
                            cause: crate::check::AssemblyCause::UnsupportedModelMember {
                                alias: view.view.domain_package().model_selection.identity.clone(),
                                node: key.node.clone(),
                            },
                        }),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Reconstruct a dense timed model from the selected domain package whose
    /// actual object node is `node`. Returns no model for an ambiguous
    /// selection or a clock place inside a collection slot.
    #[implements("FR-940-AC-29")]
    pub fn direct_dense_model(
        &self,
        node: &filament_exact::NodeKey,
    ) -> Option<crate::check::TimedModelDraft> {
        let mut matches = self
            .views
            .iter()
            .filter(|view| !view.is_source())
            .filter_map(|view| {
                let model = ModelDeclarationTable::from_view(&view.view);
                (model.object_type_model_node_keys(None, None).as_slice() == [node.clone()])
                    .then_some(view)
            });
        let view = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        let model = crate::check::lowering::AdmittedModel::from_view(&view.view);
        let package = view.view.domain_package();
        let lookup =
            |key: &DeclarationKey| package.records.iter().find(|record| record.key() == key);
        if package.records.iter().any(|record| match record {
            DomainPackageRecord::OperationMember(operation) => {
                operation.parameters.iter().any(|parameter| {
                    matches!(
                        crate::model::domain_package::unaliased(&parameter.value_type, lookup),
                        Some((crate::model::domain_package::ValueTypeRef::Clock, _))
                    )
                })
            }
            _ => false,
        }) {
            return None;
        }
        crate::check::TimedModelDraft::direct_dense(
            &model,
            view.view.domain_package().model_selection.identity.clone(),
            node.clone(),
        )
    }

    /// The checked object type denoted by one selected dense timed model.
    #[implements("FR-940-AC-39")]
    pub fn direct_dense_model_context(
        &self,
        node: &filament_exact::NodeKey,
    ) -> Option<filament_exact::EffectiveId> {
        let mut matches = self
            .views
            .iter()
            .filter(|view| !view.is_source())
            .filter_map(|view| {
                let model = ModelDeclarationTable::from_view(&view.view);
                (model.object_type_model_node_keys(None, None).as_slice() == [node.clone()])
                    .then_some(model)
            });
        let model = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        let mut object_types = model.object_types();
        let (declaration, context) = object_types.next()?;
        (object_types.next().is_none()
            && model.model_node_key(declaration, None, None).as_ref() == Some(node))
        .then_some(context)
    }

    /// Move the genuine owners into one shared invocation container, reserving
    /// its fixed control block before allocation on the caller's native ledger.
    /// The existing vector, payloads, maps and original meters are moved intact.
    ///
    /// # Errors
    /// Returns the original native denial before allocating the shared owner.
    pub fn retain_normalized_models(
        models: Vec<NormalizedModel>,
        budget: &mut NativeJoinBudget,
    ) -> Result<Arc<Vec<NormalizedModel>>, RetainedModelFailure> {
        retain_charge(
            budget,
            NativeJoinChargeKind::Work,
            1,
            NativeJoinLocusSource::Package,
        )?;
        retain_charge(
            budget,
            NativeJoinChargeKind::Storage,
            (std::mem::size_of::<Vec<NormalizedModel>>() + 2 * std::mem::size_of::<usize>())
                as u128,
            NativeJoinLocusSource::Package,
        )?;
        Ok(Arc::new(models))
    }

    /// Construct a state model by borrowing the actual selected owners. The
    /// supplied type environment is moved; no model or identity map is copied
    /// and every inspection consumes that owner's original normalization meter.
    /// Selected owners must have the same original structural ancestor bound;
    /// that exact bound is retained.
    ///
    /// # Errors
    /// Refuses absent or repeated selections, incompatible original structural
    /// policies, original normalization denials, native wrapper denials, and
    /// failed vector reservation distinctly.
    #[implements("FR-940-AC-61")]
    pub fn from_normalized_models(
        selections: &[filament_checked::model::domain_package::DomainPackageRef],
        types: TypeEnvironment,
        owners: &Arc<Vec<NormalizedModel>>,
        budget: &mut NativeJoinBudget,
    ) -> Result<Self, RetainedModelFailure> {
        Self::reserve_retained_wrapper(budget)?;
        Self::from_retained_parts(
            selections,
            StateTypes::Owned(Box::new(types)),
            owners,
            Some(budget),
        )
    }

    /// Construct a retained model sharing the immutable genuine type environment
    /// of its prepared package world. Only Arc handles are copied, after native
    /// reservation; original model policy and work counters remain unchanged.
    ///
    /// # Errors
    /// The same typed refusals as [`Self::from_normalized_models`].
    #[implements("FR-940-AC-61")]
    pub fn from_normalized_models_shared_types(
        selections: &[filament_checked::model::domain_package::DomainPackageRef],
        types: &Arc<TypeEnvironment>,
        owners: &Arc<Vec<NormalizedModel>>,
        budget: &mut NativeJoinBudget,
    ) -> Result<Self, RetainedModelFailure> {
        Self::reserve_retained_wrapper(budget)?;
        retain_charge(
            budget,
            NativeJoinChargeKind::Work,
            1,
            NativeJoinLocusSource::Package,
        )?;
        Self::from_retained_parts(
            selections,
            StateTypes::Shared(types.clone()),
            owners,
            Some(budget),
        )
    }

    fn reserve_retained_wrapper(budget: &mut NativeJoinBudget) -> Result<(), RetainedModelFailure> {
        retain_charge(
            budget,
            NativeJoinChargeKind::Work,
            1,
            NativeJoinLocusSource::Package,
        )?;
        retain_charge(
            budget,
            NativeJoinChargeKind::Storage,
            std::mem::size_of::<Self>() as u128,
            NativeJoinLocusSource::Package,
        )
    }

    #[implements("FR-940-AC-61")]
    fn from_retained_parts(
        selections: &[filament_checked::model::domain_package::DomainPackageRef],
        types: StateTypes,
        owners: &Arc<Vec<NormalizedModel>>,
        mut budget: Option<&mut NativeJoinBudget>,
    ) -> Result<Self, RetainedModelFailure> {
        if let Some(budget) = budget.as_deref_mut() {
            retain_charge(
                budget,
                NativeJoinChargeKind::Storage,
                (selections.len() as u128) * (std::mem::size_of::<ModelView>() as u128),
                NativeJoinLocusSource::Package,
            )?;
        }
        let mut views: Vec<ModelView> = Vec::new();
        views
            .try_reserve_exact(selections.len())
            .map_err(|_| RetainedModelFailure::Allocation)?;
        let mut limits = None::<(usize, ModelNormalizationLimits)>;
        for (selection, requested) in selections.iter().enumerate() {
            if let Some(budget) = budget.as_deref_mut() {
                retain_charge(
                    budget,
                    NativeJoinChargeKind::Work,
                    1,
                    NativeJoinLocusSource::PreparationSelection(selection),
                )?;
            }
            let mut selected = None;
            for (index, owner) in owners.iter().enumerate() {
                let actual = owner.view().model_selection();
                let mut work = |units| {
                    owner.charge_reference_work(
                        crate::model::accounting::NormalizationChargePoint::ReferenceCatalog,
                        units,
                    )
                };
                owner
                    .charge_reference_work(
                        crate::model::accounting::NormalizationChargePoint::ReferenceCatalog,
                        1,
                    )
                    .map_err(|incomplete| RetainedModelFailure::Normalization {
                        owner: index,
                        incomplete,
                    })?;
                if crate::model::key::text_equal_with_work(
                    &actual.identity,
                    &requested.identity,
                    &mut work,
                )
                .map_err(|incomplete| RetainedModelFailure::Normalization {
                    owner: index,
                    incomplete,
                })? {
                    if selected.is_some() {
                        return Err(RetainedModelFailure::Selection { selection });
                    }
                    selected = Some(index);
                }
            }
            let index = selected.ok_or(RetainedModelFailure::Selection { selection })?;
            for previous in &views {
                if let Some(budget) = budget.as_deref_mut() {
                    retain_charge(
                        budget,
                        NativeJoinChargeKind::Work,
                        1,
                        NativeJoinLocusSource::PreparationSelection(selection),
                    )?;
                }
                if std::ptr::eq::<EffectiveView>(&previous.view, owners[index].view()) {
                    return Err(RetainedModelFailure::Selection { selection });
                }
            }
            let original = owners[index].normalization_limits();
            match limits {
                Some((first_owner, first)) if first.ancestor_steps != original.ancestor_steps => {
                    return Err(RetainedModelFailure::IncompatiblePolicy {
                        first_owner,
                        first_ancestor_steps: first.ancestor_steps,
                        owner: index,
                        ancestor_steps: original.ancestor_steps,
                    });
                }
                Some(_) => {}
                None => limits = Some((index, original)),
            }
            let view = ModelView::retained(owners.clone(), index)
                .ok_or(RetainedModelFailure::Selection { selection })?;
            views.push(view);
        }
        Ok(Self {
            views,
            types,
            limits: limits.map_or_else(ModelNormalizationLimits::default, |(_, limits)| limits),
            observation_facts: OnceLock::new(),
            normalized_models: Some(owners.clone()),
            shared_fields: Mutex::new(BTreeMap::new()),
        })
    }

    /// Normalize once at runtime preparation and move the genuine views,
    /// declaration rows and cumulative meters into a shared owner container.
    /// No snapshot or independent native-join allowance is introduced.
    ///
    /// # Errors
    /// Preserves ordinary model admission and original normalization denials.
    #[implements("FR-940-AC-61")]
    pub fn prepare_normalized_models<'a>(
        selections: impl Into<ModelSelections<'a>>,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
    ) -> Result<Arc<Vec<NormalizedModel>>, AdmissionFailure> {
        let models =
            crate::model::observation::normalized_model_owners(selections, packages, limits)?;
        for owner in &models {
            owner
                .charge_reference_work(
                    crate::model::accounting::NormalizationChargePoint::ReferenceCatalog,
                    1,
                )
                .map_err(|incomplete| {
                    AdmissionFailure::Refused(Box::new(
                        crate::model::observation::normalization_limit_record(&incomplete),
                    ))
                })?;
        }
        Ok(Arc::new(models))
    }

    /// Construct the runtime model over already prepared owners. Explicit
    /// selections and implicit source packages borrow their original payloads
    /// and reverse indexes; inspection charges those owners' original meters.
    ///
    /// # Errors
    /// Refuses missing or ambiguous selections, allocation failure and the
    /// original owner's normalization denial without resetting its policy.
    #[implements("FR-940-AC-61")]
    pub fn from_prepared_models<'a>(
        selections: impl Into<ModelSelections<'a>>,
        types: &TypeEnvironment,
        owners: &Arc<Vec<NormalizedModel>>,
    ) -> Result<Self, AdmissionFailure> {
        Self::from_prepared_models_using_types(selections, owners, || {
            StateTypes::Owned(Box::new(types.clone()))
        })
    }

    /// Construct over the same original normalized models and retain the
    /// immutable owner of their actual type environment without copying it.
    ///
    /// # Errors
    /// The same selection, normalization and native preparation failures as
    /// [`Self::from_prepared_models`].
    #[implements("FR-226-AC-13", "FR-940-AC-61")]
    pub fn from_prepared_models_with_type_environment_owner<'a>(
        selections: impl Into<ModelSelections<'a>>,
        owner: Arc<dyn filament_semantic_value::relationship_extent::TypeEnvironmentOwner>,
        owners: &Arc<Vec<NormalizedModel>>,
    ) -> Result<Self, AdmissionFailure> {
        Self::from_prepared_models_using_types(selections, owners, || StateTypes::Shared(owner))
    }

    #[implements("FR-226-AC-13", "FR-940-AC-61")]
    fn from_prepared_models_using_types<'a>(
        selections: impl Into<ModelSelections<'a>>,
        owners: &Arc<Vec<NormalizedModel>>,
        types: impl FnOnce() -> StateTypes,
    ) -> Result<Self, AdmissionFailure> {
        use crate::model::observation::{admission_record, AdmissionRecordExt};
        let selections = selections.into();
        let mut selected = Vec::new();
        selected
            .try_reserve_exact(selections.selections().len().saturating_add(owners.len()))
            .map_err(|_| {
                AdmissionFailure::Refused(Box::new(
                    admission_record(fsl_foundation::Code::ResourceExhausted, "allocation-failed")
                        .with(
                            "requested",
                            owners
                                .len()
                                .saturating_mul(size_of::<ModelView>())
                                .to_string(),
                        ),
                ))
            })?;
        selected.extend_from_slice(selections.selections());
        for owner in owners.iter().filter(|owner| owner.source) {
            let actual = owner.view().model_selection();
            let mut included = false;
            for selection in &selected {
                if crate::model::key::text_equal_with_work(
                    &selection.identity,
                    &actual.identity,
                    &mut |units| {
                        owner.charge_reference_work(
                            crate::model::accounting::NormalizationChargePoint::ReferenceCatalog,
                            units,
                        )
                    },
                )
                .map_err(|incomplete| {
                    AdmissionFailure::Refused(Box::new(
                        crate::model::observation::normalization_limit_record(&incomplete),
                    ))
                })? {
                    included = true;
                    break;
                }
            }
            if !included {
                selected.push(actual.clone());
            }
        }
        Self::from_retained_parts(&selected, types(), owners, None).map_err(|failure| match failure
        {
            RetainedModelFailure::Normalization { incomplete, .. } => {
                AdmissionFailure::Refused(Box::new(
                    crate::model::observation::normalization_limit_record(&incomplete),
                ))
            }
            RetainedModelFailure::Allocation => AdmissionFailure::Refused(Box::new(
                admission_record(fsl_foundation::Code::ResourceExhausted, "allocation-failed")
                    .with(
                        "requested",
                        selected
                            .len()
                            .saturating_mul(size_of::<ModelView>())
                            .to_string(),
                    ),
            )),
            RetainedModelFailure::Selection { .. }
            | RetainedModelFailure::IncompatiblePolicy { .. } => {
                AdmissionFailure::Refused(Box::new(admission_record(
                    fsl_foundation::Code::InvalidModelBinding,
                    "wrong-model-selection",
                )))
            }
            RetainedModelFailure::Native { .. } => {
                AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                    "model-preparation",
                    "native-denial-without-native-ledger",
                ))
            }
        })
    }

    /// Lend the actual retained native input owner without acquiring a pin.
    /// Legacy standalone environments have no shared input owner. A caller
    /// cloning this handle admits its actual work and outgoing reference.
    #[implements("FR-226-AC-13")]
    pub fn retained_type_environment_owner(
        &self,
    ) -> Option<&Arc<dyn filament_semantic_value::relationship_extent::TypeEnvironmentOwner>> {
        match &self.types {
            StateTypes::Owned(_) => None,
            StateTypes::Shared(owner) => Some(owner),
        }
    }

    /// Prepare and retain owners at this model's original normalization.
    ///
    /// # Errors
    /// The ordinary model-admission, allocation and original meter refusals.
    #[implements("FR-940-AC-61")]
    pub fn new_retaining<'a>(
        selections: impl Into<ModelSelections<'a>>,
        types: &TypeEnvironment,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
    ) -> Result<Self, AdmissionFailure> {
        let selections = selections.into();
        let owners = Self::prepare_normalized_models(selections, packages, limits)?;
        Self::from_prepared_models(selections, types, &owners)
    }

    /// Borrow the genuine owners retained by this runtime model.
    #[implements("FR-940-AC-61")]
    pub fn normalized_models(&self) -> Option<&[NormalizedModel]> {
        self.normalized_models.as_deref().map(Vec::as_slice)
    }

    /// Share the existing owner container without cloning normalized payloads.
    #[implements("FR-940-AC-61")]
    pub fn shared_normalized_models(&self) -> Option<&Arc<Vec<NormalizedModel>>> {
        self.normalized_models.as_ref()
    }

    /// Compare complete native type identities under the caller's work budget.
    ///
    /// # Errors
    /// Returns the first work denial unchanged, before the denied comparison.
    pub fn reference_identity_equal_with_work<E>(
        left: &EffectiveId,
        right: &EffectiveId,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<bool, E> {
        crate::model::key::effective_equal_with_work(left, right, work)
    }

    /// Whether a selected domain package declares an operation member.
    pub fn declares_operations(&self) -> bool {
        self.views.iter().any(|view| {
            view.view
                .domain_package()
                .records
                .iter()
                .any(|record| matches!(record, DomainPackageRecord::OperationMember(_)))
        })
    }

    /// FR-940: the operations the selected domain packages declare, typed as
    /// S3's assembly types them ([`crate::check::model_operation_table`]),
    /// each type naming a unit of `units`. The unit's own source package
    /// (FR-569) is not a domain package and contributes none.
    ///
    /// # Errors
    ///
    /// As [`crate::check::model_operation_table`].
    pub fn operation_table(
        &self,
        units: &BTreeMap<String, filament_exact::UnitId>,
    ) -> Result<filament_checked::model::operation::OperationTable, crate::check::AssemblyRefusal>
    {
        crate::check::model_operation_table(self.views.iter().map(|view| &view.view), units)
    }

    /// FR-940: the one population domain of the selected domain packages
    /// that covers `object` by conformance, as S3 reads a state clause's
    /// context population (FR-104 "Resolution"), before the unit's authored
    /// bounds (FR-380) are applied: `Ok(None)` when none does, and the
    /// populations' keys when several do.
    ///
    /// # Errors
    ///
    /// The covering populations' declaration keys, ascending, when more
    /// than one covers `object`.
    #[implements("FR-104-AC-5")]
    pub fn covering_population(
        &self,
        object: filament_exact::EffectiveId,
    ) -> Result<Option<PopulationDomain>, Vec<filament_checked::key::DeclarationKey>> {
        let models: Vec<ModelDeclarationTable> = self
            .views
            .iter()
            .filter(|view| !view.is_source())
            .map(|view| ModelDeclarationTable::from_view(&view.view))
            .collect();
        let no_bounds = BTreeMap::new();
        let models: Vec<_> = models.iter().map(|model| (model, &no_bounds)).collect();
        population_of(&models, object, &self.types)
    }

    /// The canonical wire key of an admitted population domain.
    #[implements("FR-940-AC-54")]
    pub fn population_domain_key(
        &self,
        population: &PopulationDomain,
    ) -> Option<filament_semantic_value::bound::DomainKey> {
        let member = self.type_key(population.object())?;
        let member_type = self.views.iter().find_map(|view| {
            ModelDeclarationTable::from_view(&view.view).model_node_key(member, None, None)
        })?;
        let ordinal = u32::try_from(population.ordinal()).ok()?;
        Some(filament_semantic_value::bound::DomainKey::Population {
            member_type,
            ordinal,
        })
    }

    /// FR-940: the population domains of the selected domain packages whose
    /// member types overlap `object`, as S3 reads them for a temporal
    /// clause's claim over `object` (FR-336), before the unit's authored
    /// bounds (FR-380) are applied.
    #[implements("FR-336-AC-7")]
    pub fn overlapping_populations(
        &self,
        object: filament_exact::EffectiveId,
    ) -> Vec<PopulationDomain> {
        let models: Vec<ModelDeclarationTable> = self
            .views
            .iter()
            .filter(|view| !view.is_source())
            .map(|view| ModelDeclarationTable::from_view(&view.view))
            .collect();
        let no_bounds = BTreeMap::new();
        let models: Vec<_> = models.iter().map(|model| (model, &no_bounds)).collect();
        populations_overlapping(&models, object, &self.types)
    }

    /// Re-admit and re-normalize the domain packages `model_selections` name
    /// against `packages`, as FR-106 admission does.
    ///
    /// # Errors
    ///
    /// An [`AdmissionFailure`] when the packages do not re-normalize within
    /// `limits`.
    pub fn new<'a>(
        model_selections: impl Into<ModelSelections<'a>>,
        types: &TypeEnvironment,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
    ) -> Result<Self, AdmissionFailure> {
        Ok(Self {
            views: model_views(model_selections, packages, limits)?,
            types: StateTypes::Owned(Box::new(types.clone())),
            limits,
            observation_facts: OnceLock::new(),
            normalized_models: None,
            shared_fields: Mutex::new(BTreeMap::new()),
        })
    }

    /// The model of a package still being checked, over the effective views
    /// its `model` declarations admitted. The views stand for the same
    /// packages [`Self::new`] re-admits from their bytes.
    pub(crate) fn from_views(
        views: impl IntoIterator<Item = EffectiveView>,
        types: &TypeEnvironment,
        limits: ModelNormalizationLimits,
    ) -> Self {
        Self {
            views: views.into_iter().map(ModelView::new).collect(),
            types: StateTypes::Owned(Box::new(types.clone())),
            limits,
            observation_facts: OnceLock::new(),
            normalized_models: None,
            shared_fields: Mutex::new(BTreeMap::new()),
        }
    }

    /// Admit the `filament.state.snapshot/v1` document `selected` names in
    /// `provision` as an initial state: FR-106 check 1 (read), check 3 (an
    /// `observation` of `current` anchored by an `initialization`), check 4
    /// (model), check 6 (populations and values), check 7 (every population
    /// the document lists is required complete) and check 8 (closure).
    ///
    /// # Errors
    ///
    /// The first [`AdmissionFailure`] in check order.
    pub fn admit_initial(
        &self,
        provision: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
        admit_initial_state(
            &self.views,
            &self.types,
            provision,
            selected,
            limits,
            self.limits.ancestor_steps,
        )
    }

    /// Admit the same original snapshot and move its authenticated origin
    /// owner alongside the state. This runs no second observer or admission.
    ///
    /// # Errors
    /// The original ordered failures of [`Self::admit_initial`].
    #[implements("FR-226-AC-9")]
    pub fn admit_initial_with_origins(
        &self,
        provision: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> Result<
        (
            ModelState,
            SelectedAnchor,
            crate::model::object_environment::ObjectEnvironment,
        ),
        AdmissionFailure,
    > {
        crate::model::observation::admit_initial_state_with_origins(
            &self.views,
            &self.types,
            provision,
            selected,
            limits,
            self.limits.ancestor_steps,
        )
    }

    /// Admit a multi-model initial snapshot for this model's subject.
    /// Original bytes pass native read, duplicate-member and resource checks
    /// before another selected model's declared populations are excluded.
    /// Unknown populations remain subject to ordinary admission.
    ///
    /// # Errors
    /// The same ordered admission failures as [`Self::admit_initial`].
    pub fn admit_initial_scoped(
        &self,
        all_models: &Self,
        provision: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
        crate::model::observation::admit_initial_state_scoped(
            &self.views,
            Some(&all_models.views),
            &self.types,
            provision,
            selected,
            limits,
            self.limits.ancestor_steps,
        )
    }

    /// The same scoped admission, retaining its actual origin owner by move.
    ///
    /// # Errors
    /// The original ordered failures of [`Self::admit_initial_scoped`].
    #[implements("FR-226-AC-9")]
    pub fn admit_initial_scoped_with_origins(
        &self,
        all_models: &Self,
        provision: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
    ) -> Result<
        (
            ModelState,
            SelectedAnchor,
            crate::model::object_environment::ObjectEnvironment,
        ),
        AdmissionFailure,
    > {
        crate::model::observation::admit_initial_state_scoped_with_origins(
            &self.views,
            Some(&all_models.views),
            &self.types,
            provision,
            selected,
            limits,
            self.limits.ancestor_steps,
        )
    }

    /// The `min`/`max` bounds on the quantities each member of the
    /// selected models holds (the `member_bounds` of its views).
    pub fn member_bounds(&self) -> Vec<MemberBound> {
        member_bounds(&self.views)
    }

    /// Each selected record value type's field names in declaration order
    /// (each field's `position`), by the record's node key: the order of its
    /// components in an enumerated value domain (FR-120, FR-215). The
    /// record's slots stay name-sorted.
    pub fn record_orders(&self) -> BTreeMap<filament_exact::NodeKey, Vec<String>> {
        let mut orders = BTreeMap::new();
        for view in &self.views {
            let records = &view.view.domain_package().records;
            for record in records {
                let DomainPackageRecord::RecordValueType(declared) = record else {
                    continue;
                };
                let Ok(Some(node)) = crate::check::record_node_key(record) else {
                    continue;
                };
                let mut fields: Vec<(usize, &str)> = records
                    .iter()
                    .filter_map(|record| match record {
                        DomainPackageRecord::FieldMember(field) if field.owner == declared.key => {
                            crate::model::intake::member_identity_name(
                                &declared.key.node,
                                &field.key.node,
                            )
                            .map(|name| (field.position, name))
                        }
                        _ => None,
                    })
                    .collect();
                fields.sort_unstable();
                orders.entry(node).or_insert_with(|| {
                    fields
                        .into_iter()
                        .map(|(_, name)| name.to_owned())
                        .collect()
                });
            }
        }
        orders
    }

    /// Each model tuple's authored positions mapped to its data slots.
    /// Clock positions have no data slot, including aliases of Clock.
    pub fn tuple_data_positions(&self) -> BTreeMap<filament_exact::NodeKey, Vec<Option<usize>>> {
        let mut positions = BTreeMap::new();
        for view in &self.views {
            let records = &view.view.domain_package().records;
            for record in records {
                let DomainPackageRecord::TupleValueType(tuple) = record else {
                    continue;
                };
                let Ok(Some(node)) = crate::check::record_node_key(record) else {
                    continue;
                };
                positions.insert(
                    node,
                    crate::model::domain_package::tuple_data_projection(records, &tuple.key),
                );
            }
        }
        positions
    }

    /// Declaration row count and identity-byte size for pre-admitting atomic observation validation.
    /// The callback admits each traversal step and may stop or cancel it. Saturation
    /// reports the largest size, so the caller must refuse an unrepresentable cost.
    ///
    /// # Errors
    /// Returns the callback's actual admission failure without validation or allocation.
    pub fn observation_work_size<E>(
        &self,
        mut admit: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<(usize, usize), E> {
        let size = |key: &DeclarationKey| {
            key.package
                .len()
                .saturating_add(key.node.len())
                .saturating_add(1)
        };
        let mut rows = self.views.len();
        let mut units = 0usize;
        for view in &self.views {
            admit(1)?;
            let records = &view.view.domain_package().records;
            admit(records.len())?;
            rows = rows.saturating_add(records.len());
            for record in records {
                match record {
                    DomainPackageRecord::Relationship(row) => {
                        units = units
                            .saturating_add(size(&row.key))
                            .saturating_add(size(&row.source.type_identity))
                            .saturating_add(size(&row.target.type_identity));
                    }
                    DomainPackageRecord::Population(row) => {
                        units = units.saturating_add(size(&row.key));
                        for member in &row.member_types {
                            admit(1)?;
                            rows = rows.saturating_add(1);
                            units = units.saturating_add(size(member));
                        }
                    }
                    _ => {}
                }
            }
        }
        Ok((rows, units))
    }

    /// The [`Observation`] of `state`, named `identity`: the object
    /// environment of every object with every field value, and every listed
    /// population complete.
    ///
    /// # Preconditions
    ///
    /// `state` must have been produced during this model's current run or
    /// already admitted for that run. This trusted Rust interface does not
    /// authenticate caller-constructed Clock references from another model
    /// or run; handcrafted Clock references are outside its contract. Raw
    /// transport inputs must use document admission.
    ///
    /// # Errors
    ///
    /// A `Fault` when `state` is not a state of this model.
    #[implements("FR-120-AC-29")]
    pub fn observation(
        &self,
        state: &ModelState,
        identity: DocumentRef,
    ) -> Result<Observation, AdmissionFailure> {
        let facts = self
            .observation_facts
            .get_or_init(|| observation_facts(self, &self.views, &self.types));
        observe_state(
            &self.views,
            &self.types,
            state,
            identity,
            Some(facts.as_ref().map_err(Clone::clone)?),
        )
    }

    /// The SAME original state observation with its local preparation owned
    /// by the actual diagnostic request, for a successfully built ModelSystem.
    /// It creates no allowance and never calls a cold fields getter as fallback.
    ///
    /// # Preconditions
    /// `state` has the same native run authority as [`Self::observation`]. The
    /// original ModelSystem constructor has called [`Self::fields_shared`] at
    /// its unchanged exhaustive native object-type getter sites. The actual
    /// caller admits those exact shared field roots through its one ledger.
    /// This precondition is NOT established by an arbitrary map or equal data.
    /// A standalone unprepared StateModel must use its original ordinary port.
    ///
    /// # Errors
    /// Original native observation failure or the caller's first resource
    /// stop, with local allocator/arithmetic failures retained distinctly.
    #[implements("FR-120-AC-29")]
    #[implements("FR-226-AC-13")]
    pub fn observation_with_budget<B>(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        budget: &mut B,
    ) -> Result<Observation, crate::model::observation::ObservationPreparationError>
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget
            + crate::model::footprint::FootprintBudget
            + ?Sized,
    {
        self.prepared_observation_with_budget(state, identity, budget)
            .map(|(observation, _facts)| observation)
    }

    /// The SAME paid observer, returning its original facts product by move.
    ///
    /// Keep this product when its exact native universe roots must remain
    /// available for later liveness marking. No facts are copied, installed
    /// into a different cache or reconstructed from the resulting closure.
    /// The original `observation_with_budget` immediately delegates here and
    /// retains its previous facts-drop policy. Its ModelSystem preparation
    /// preconditions apply unchanged.
    ///
    /// # Errors
    /// The first original preparation or native observation error unchanged.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn prepared_observation_with_budget<B>(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        budget: &mut B,
    ) -> Result<(Observation, ModelFacts), crate::model::observation::ObservationPreparationError>
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget
            + crate::model::footprint::FootprintBudget
            + ?Sized,
    {
        let facts = observation_facts_with_budget(self, &self.views, &self.types, budget)?;
        let observation =
            observe_state_with_budget(&self.views, &self.types, state, identity, &facts, budget)?;
        Ok((observation, facts))
    }

    /// Borrow the ordinary observer's existing facts cache without preparing
    /// it. A failed original cache remains distinguishable from absence and
    /// its native error is borrowed unchanged. This accessor does not fund or
    /// authenticate a new holder, and never substitutes for an observation.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn prepared_observation_facts(&self) -> Option<Result<&ModelFacts, &AdmissionFailure>> {
        self.observation_facts.get().map(Result::as_ref)
    }

    /// Observe the same state once, then install ONLY its actual admitted
    /// origin custody and exact native write shadows. Values and keys remain
    /// the original observer's output; equality is not custody authority.
    ///
    /// # Errors
    /// The original observer or declaring-field invariant failure.
    #[implements("FR-226-AC-9")]
    pub fn observation_with_origins(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
    ) -> Result<Observation, AdmissionFailure> {
        let observation = self.observation(state, identity)?;
        crate::model::observation::install_origins(self, state, observation, indices, writes)
    }

    /// The SAME observer/custody installer with original preparation charged
    /// to the caller. Before this call, its actual retained field and index
    /// roots must have been registered through the SAME native ledgers.
    ///
    /// # Errors
    /// Original observation, copy, allocation or first caller stop unchanged.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn observation_with_origins_with_budget<B>(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
        budget: &mut B,
    ) -> Result<Observation, crate::model::observation::ObservationPreparationError>
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget
            + crate::model::footprint::FootprintBudget
            + ?Sized,
    {
        self.observation_with_origins_using_facts(state, identity, indices, writes, budget, drop)
            .map(|(observation, ())| observation)
    }

    /// The same paid observer and authentic origin installer, preserving the
    /// original facts product by move for the caller's native root lifetime.
    /// No input origin index or result is cloned by this companion.
    ///
    /// # Errors
    /// The first original observation or origin-installation error unchanged.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn prepared_observation_with_origins_with_budget<B>(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
        budget: &mut B,
    ) -> Result<(Observation, ModelFacts), crate::model::observation::ObservationPreparationError>
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget
            + crate::model::footprint::FootprintBudget
            + ?Sized,
    {
        self.observation_with_origins_using_facts(
            state,
            identity,
            indices,
            writes,
            budget,
            |facts| facts,
        )
    }

    /// One original observer/installer sequence with an ownership action on
    /// its actual facts BEFORE installation. The existing budgeted wrapper
    /// drops its temporary facts at precisely that original boundary; the
    /// prepared continuation instead moves and keeps that exact product.
    /// This private action changes no construction, failure or funding body.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn observation_with_origins_using_facts<B, Kept>(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
        budget: &mut B,
        keep: impl FnOnce(ModelFacts) -> Kept,
    ) -> Result<(Observation, Kept), crate::model::observation::ObservationPreparationError>
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget
            + crate::model::footprint::FootprintBudget
            + ?Sized,
    {
        let (observation, facts) =
            self.prepared_observation_with_budget(state, identity, budget)?;
        let kept = keep(facts);
        let observation = crate::model::observation::install_origins_with_budget(
            self,
            state,
            observation,
            indices,
            writes,
            budget,
        )?;
        Ok((observation, kept))
    }

    /// Prepare the original native write shadows for an immediate controlled
    /// delta construction. This creates no observation or alternate index.
    ///
    /// # Errors
    /// The original field, copy, allocation or caller preparation failure.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn origin_shadow_rows_with_budget<B>(
        &self,
        state: &ModelState,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
        budget: &mut B,
    ) -> Result<
        Vec<(
            filament_exact::NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            crate::model::object_environment::ReferenceOrigins,
        )>,
        crate::model::observation::ObservationPreparationError,
    >
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget
            + crate::model::footprint::FootprintBudget
            + ?Sized,
    {
        crate::model::observation::origin_shadow_rows_with_budget(
            self, state, indices, writes, budget,
        )
    }

    /// Observe the complete simulated state with the population authority
    /// required to admit protocol reference arguments. All listed populations
    /// are complete and their whole object closure is validated together.
    ///
    /// # Preconditions
    ///
    /// `state` must have been produced during this model's current run or
    /// already admitted for that run. This trusted Rust interface does not
    /// authenticate caller-constructed Clock references from another model
    /// or run; handcrafted Clock references are outside its contract. Raw
    /// transport inputs must use document admission.
    ///
    /// # Errors
    /// The same state/model invariant failures as [`Self::observation`].
    pub fn protocol_observation(
        &self,
        state: &ModelState,
        identity: DocumentRef,
    ) -> Result<Observation, AdmissionFailure> {
        crate::model::observation::observe_protocol_state(&self.views, &self.types, state, identity)
    }

    /// Whether this original model contains the exact selected domain package.
    /// This reads retained native view identities without model admission.
    #[implements("FR-533-AC-5", "FR-533-AC-6")]
    pub fn selects_model(
        &self,
        selected: &filament_checked::model::domain_package::DomainPackageRef,
    ) -> bool {
        self.views
            .iter()
            .any(|view| &view.view.domain_package().model_selection == selected)
    }

    /// The model index `population`'s declarations resolve in, for the
    /// [`FrameDecision`](crate::model::population::FrameDecision) over that
    /// population; `None` when no selected model declares it.
    pub fn population_index(&self, population: &DeclarationKey) -> Option<&ModelIndex> {
        self.views
            .iter()
            .find(|view| view.view.population(population).is_some())
            .map(|view| view.view.model_index())
    }

    /// The conformance walk's `ancestor_steps` ceiling, for
    /// [`FrameDecision::ancestor_steps`](crate::model::population::FrameDecision).
    pub fn ancestor_steps(&self) -> u64 {
        self.limits.ancestor_steps
    }

    /// Visit original retained population records in their view/record order,
    /// without cloning a table. A caller needing declaration-key order sorts
    /// its own admitted borrowed index as [`Self::populations`] does.
    ///
    /// # Errors
    /// The original work or visitor error, before later records are visited.
    #[implements("FR-155-AC-7", "FR-226-AC-13")]
    pub fn try_for_each_population_with_work<'model, E>(
        &'model self,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        visit: &mut impl FnMut(&'model DeclarationKey, &'model [DeclarationKey], bool) -> Result<(), E>,
    ) -> Result<(), E> {
        for view in &self.views {
            work(1)?;
            for record in &view.view.domain_package().records {
                work(1)?;
                if let DomainPackageRecord::Population(population) = record {
                    visit(
                        &population.key,
                        &population.member_types,
                        population.symmetric,
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Every population of the selected models, in ascending declaration
    /// key order.
    pub fn populations(&self) -> Vec<StatePopulation> {
        let mut populations: Vec<StatePopulation> = self
            .views
            .iter()
            .flat_map(|view| view.view.domain_package().records.iter())
            .filter_map(|record| match record {
                DomainPackageRecord::Population(population) => Some(StatePopulation {
                    key: population.key.clone(),
                    member_types: population.member_types.clone(),
                    symmetric: population.symmetric,
                }),
                _ => None,
            })
            .collect();
        populations.sort_by(|left, right| left.key.cmp(&right.key));
        populations
    }

    /// The populations and relationships of the selected model that declares
    /// the object type `context` (FSpec FR-485 "State record"): populations in
    /// population declaration order, which is the source order of the unit's
    /// own source model and the ascending declaration key of a domain package,
    /// then relationships in ascending declaration key. The model's name is its
    /// package identity.
    #[implements("FSpec-FR-485-AC-15")]
    pub fn members_declaring(&self, context: &DeclarationKey) -> Option<StateModelMembers> {
        let view = self.views.iter().find(|view| {
            view.view.domain_package().records.iter().any(|record| {
                matches!(record, DomainPackageRecord::ObjectType(object) if &object.key == context)
            })
        })?;
        let mut populations = Vec::new();
        let mut relationships = Vec::new();
        for record in &view.view.domain_package().records {
            match record {
                DomainPackageRecord::Population(population) => populations.push(StatePopulation {
                    key: population.key.clone(),
                    member_types: population.member_types.clone(),
                    symmetric: population.symmetric,
                }),
                DomainPackageRecord::Relationship(relationship) => {
                    relationships.push(relationship.key.clone());
                }
                _ => {}
            }
        }
        if !view.is_source() {
            populations.sort_by(|left, right| left.key.cmp(&right.key));
        }
        relationships.sort();
        Some(StateModelMembers {
            name: view.view.domain_package().model_selection.identity.clone(),
            populations,
            relationships,
        })
    }

    /// FSpec FR-485 "The context" of `simulation` ordinal 0: the first declared
    /// member type of the first population, in population declaration order, of
    /// the first selected model; with no population, the model's one root
    /// object type.
    #[implements("FSpec-FR-485-AC-16")]
    pub fn initial_context(&self) -> Option<DeclarationKey> {
        let view = self.views.first()?;
        let records = &view.view.domain_package().records;
        let mut populations: Vec<&DomainPackageRecord> = records
            .iter()
            .filter(|record| matches!(record, DomainPackageRecord::Population(_)))
            .collect();
        if !view.is_source() {
            populations.sort_by(|left, right| left.key().cmp(right.key()));
        }
        if let Some(DomainPackageRecord::Population(first)) = populations.first() {
            return first.member_types.first().cloned();
        }
        let mut objects = records.iter().filter_map(|record| match record {
            DomainPackageRecord::ObjectType(object) => Some(object.key.clone()),
            _ => None,
        });
        let root = objects.next()?;
        objects.next().is_none().then_some(root)
    }

    /// The name of the selected model that declares the population or
    /// relationship `key`.
    pub fn model_name_declaring(&self, key: &DeclarationKey) -> Option<String> {
        self.views
            .iter()
            .find(|view| {
                view.view
                    .domain_package()
                    .records
                    .iter()
                    .any(|record| record.key() == key)
            })
            .map(|view| view.view.domain_package().model_selection.identity.clone())
    }

    /// The effective identity of the declared type `key`.
    pub fn type_identity(&self, key: &DeclarationKey) -> Option<EffectiveId> {
        self.views
            .iter()
            .find_map(|view| view.view.type_identities().get(key).cloned())
    }

    /// The admitted object type identities of one selected domain package.
    #[implements("FR-940-AC-54")]
    pub fn object_type_identities_for_package(&self, package: &str) -> Option<Vec<EffectiveId>> {
        let view = self
            .views
            .iter()
            .find(|view| view.view.domain_package().model_selection.identity == package)?;
        let mut identities = BTreeSet::new();
        for record in &view.view.domain_package().records {
            if let DomainPackageRecord::ObjectType(object_type) = record {
                identities.insert(self.type_identity(&object_type.key)?);
            }
        }
        Some(identities.into_iter().collect())
    }

    /// The object type at `side` of an admitted model relationship.
    #[implements("FR-940-AC-54")]
    pub fn relationship_end_object(
        &self,
        relationship: &DeclarationKey,
        side: EndSide,
    ) -> Option<EffectiveId> {
        self.views.iter().find_map(|view| {
            let record = view
                .view
                .domain_package()
                .records
                .iter()
                .find(|record| record.key() == relationship)?;
            let DomainPackageRecord::Relationship(record) = record else {
                return None;
            };
            let end = match side {
                EndSide::Source => &record.source,
                EndSide::Target => &record.target,
            };
            self.type_identity(&end.type_identity)
        })
    }

    /// Borrow an admitted type identity, charging each model-index visit and
    /// declaration text comparison before it occurs.
    ///
    /// # Errors
    /// The caller's original work or cancellation refusal.
    pub fn type_identity_with_work<E>(
        &self,
        key: &DeclarationKey,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&EffectiveId>, E> {
        for view in &self.views {
            work(1)?;
            for (candidate, effective) in view.view.type_identities() {
                work(1)?;
                if crate::model::key::declaration_equal_with_work(candidate, key, work)? {
                    return Ok(Some(effective));
                }
            }
        }
        Ok(None)
    }

    /// The declaration key of the type whose effective identity is
    /// `identity`.
    pub fn type_key(&self, identity: EffectiveId) -> Option<&DeclarationKey> {
        self.views
            .iter()
            .find_map(|view| view.declaration_key(identity.clone()))
    }

    /// The original operation member whose declaration key is `key`.
    /// This borrows the retained normalized domain records; it creates no
    /// declaration, type identity or operation binding.
    pub fn operation_by_key(
        &self,
        key: &DeclarationKey,
    ) -> Option<&crate::model::domain_package::OperationMemberRecord> {
        self.views
            .iter()
            .flat_map(|view| &view.view.domain_package().records)
            .find_map(|record| match record {
                DomainPackageRecord::OperationMember(operation) if &operation.key == key => {
                    Some(operation)
                }
                _ => None,
            })
    }

    /// The original operation member declared by `owner` under `name`.
    /// This borrows the retained normalized domain records; it creates no
    /// declaration, type identity or operation binding.
    pub fn operation_declaration(
        &self,
        owner: &DeclarationKey,
        name: &str,
    ) -> Option<&crate::model::domain_package::OperationMemberRecord> {
        let mut found = self
            .views
            .iter()
            .flat_map(|view| &view.view.domain_package().records)
            .filter_map(|record| match record {
                DomainPackageRecord::OperationMember(operation)
                    if &operation.owner == owner
                        && crate::model::intake::member_identity_name(
                            &owner.node,
                            &operation.key.node,
                        ) == Some(name) =>
                {
                    Some(operation)
                }
                _ => None,
            });
        let first = found.next()?;
        found.next().is_none().then_some(first)
    }

    /// Whether the object type `key` is declared abstract.
    pub fn is_abstract(&self, key: &DeclarationKey) -> bool {
        self.views
            .iter()
            .any(|view| view.view.model_index().is_abstract(key))
    }

    /// The fields of the object type `type_key`, in its effective attribute
    /// order; `None` when no selected model declares it.
    ///
    /// # Errors
    ///
    /// A `Fault` when a field's owner has no declaration key.
    #[implements("FR-120-AC-29")]
    pub fn fields(
        &self,
        type_key: &DeclarationKey,
    ) -> Result<Option<Vec<StateField>>, AdmissionFailure> {
        state_fields(&self.views, &self.types, type_key)
    }

    /// Retain the SAME original field-vector product for native consumers.
    ///
    /// Calls resolve the requested key through the same first view as
    /// [`Self::fields`]. Equal effective aliases share the actual stored vector;
    /// unrelated equal-looking descriptors do not stand in for that owner.
    /// This is original model preparation, not a caller-funded cold fallback.
    /// A diagnostic consumer must separately admit this actual prepared root.
    ///
    /// # Errors
    /// The original field getter failure, or a poisoned native owner cache.
    #[implements("FR-120-AC-29")]
    pub fn fields_shared(
        &self,
        type_key: &DeclarationKey,
    ) -> Result<Option<Arc<Vec<StateField>>>, AdmissionFailure> {
        let Some(identity) = self
            .views
            .iter()
            .find_map(|view| view.view.type_identities().get(type_key))
        else {
            return Ok(None);
        };
        let mut cache = self.shared_fields.lock().map_err(|_| {
            AdmissionFailure::Fault(filament_semantic_value::catalog::InternalFault::new(
                "state-field-cache",
                "original-field-cache-is-not-poisoned",
            ))
        })?;
        if let Some(fields) = cache.get(identity) {
            return Ok(Some(Arc::clone(fields)));
        }
        let Some(fields) = state_fields(&self.views, &self.types, type_key)? else {
            return Ok(None);
        };
        let fields = Arc::new(fields);
        cache.insert(identity.clone(), Arc::clone(&fields));
        Ok(Some(fields))
    }

    /// Visit the original declared-only field Arc products retained by THIS
    /// StateModel, without copying a table/key/descriptor or inferring owner
    /// identity from an augmented consumer list. Native consumers use these
    /// exact owners for their existing baseline admission and GC roots.
    ///
    /// # Errors
    /// Original caller work/visitor error unchanged; `native` moves the actual
    /// native cache fault into that same caller's existing error owner.
    #[implements("FR-226-AC-13")]
    pub fn try_for_each_prepared_field_product<E>(
        &self,
        work: &mut impl FnMut(u64) -> Result<(), E>,
        visit: &mut impl FnMut(&EffectiveId, &Arc<Vec<StateField>>) -> Result<(), E>,
        native: &mut impl FnMut(AdmissionFailure) -> E,
    ) -> Result<(), E> {
        work(1)?;
        let cache = self.shared_fields.lock().map_err(|_| {
            native(AdmissionFailure::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "state-field-cache",
                    "original-field-cache-is-not-poisoned",
                ),
            ))
        })?;
        work(1)?;
        let mut products = cache.iter();
        loop {
            work(1)?;
            let Some((identity, fields)) = products.next() else {
                return Ok(());
            };
            visit(identity, fields)?;
        }
    }

    /// Get ONLY an already prepared original field product, with admission
    /// before each native declaration/effective-identity comparison and the
    /// new outgoing Arc reference. None means metadata was not prepared; it is
    /// never evidence of an empty field vector or permission for a cold getter.
    /// The same ledger must admit the actual backing before diagnostic use.
    ///
    /// # Errors
    /// The caller's original denied marker/arithmetic failure, or cache fault.
    #[implements("FR-120-AC-29")]
    #[implements("FR-226-AC-13")]
    pub fn prepared_fields_with_budget<B>(
        &self,
        type_key: &DeclarationKey,
        budget: &mut B,
    ) -> Result<Option<Arc<Vec<StateField>>>, crate::model::observation::ObservationPreparationError>
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized,
    {
        use crate::model::observation::ObservationPreparationError as Error;
        let mut identity = None;
        budget.work(1).map_err(|_| Error::Denied)?;
        'views: for view in &self.views {
            budget.work(1).map_err(|_| Error::Denied)?;
            budget.work(1).map_err(|_| Error::Denied)?;
            for (key, candidate) in view.view.type_identities() {
                budget.work(1).map_err(|_| Error::Denied)?;
                if crate::model::key::declaration_equal_with_work(key, type_key, &mut |units| {
                    budget.work(units)
                })
                .map_err(|_| Error::Denied)?
                {
                    identity = Some(candidate);
                    break 'views;
                }
            }
        }
        let Some(identity) = identity else {
            return Ok(None);
        };
        let cache = self.shared_fields.lock().map_err(|_| {
            Error::Native(AdmissionFailure::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "state-field-cache",
                    "original-field-cache-is-not-poisoned",
                ),
            ))
        })?;
        budget.work(1).map_err(|_| Error::Denied)?;
        for (key, fields) in &*cache {
            budget.work(1).map_err(|_| Error::Denied)?;
            if Self::reference_identity_equal_with_work(key, identity, &mut |units| {
                budget.work(units)
            })
            .map_err(|_| Error::Denied)?
            {
                budget.reserve(8).map_err(|_| Error::Denied)?;
                budget.work(1).map_err(|_| Error::Denied)?;
                return Ok(Some(Arc::clone(fields)));
            }
        }
        Ok(None)
    }

    /// Copy the actual declaring identity of a field returned by this model's
    /// [`Self::fields`], admitting scans and owned identity/name storage first.
    /// Inherited and redefined fields use their original retained declaration.
    ///
    /// # Errors
    /// The caller's original work/storage denial, a native allocation refusal,
    /// or a representational size overflow. An unresolved declaration is `None`.
    #[implements("FR-226-AC-9")]
    pub fn field_identity_with(
        &self,
        field: &StateField,
        budget: &mut (impl filament_exact::IntegerDecimalBudget + ?Sized),
    ) -> Result<
        Option<filament_semantic_value::declaration::FieldRef>,
        crate::model::object_environment::ReferenceOriginProjectionError,
    > {
        use crate::model::object_environment::ReferenceOriginProjectionError as Error;

        let Some(owner) = self.field_owner_with_work(field, &mut |units| {
            budget.work(units).map_err(|_| Error::Denied)
        })?
        else {
            return Ok(None);
        };
        for part in owner.owner_chain() {
            let bytes = part
                .package()
                .len()
                .checked_add(part.node().len())
                .ok_or(Error::SizeOverflow)?;
            budget
                .work(u64::try_from(bytes).map_err(|_| Error::SizeOverflow)?)
                .map_err(|_| Error::Denied)?;
        }
        let owner = owner
            .try_clone_with(&mut |bytes| budget.reserve(bytes).map_err(|_| Error::Denied))
            .map_err(|error| match error {
                filament_exact::IdentityCopyError::Policy(error) => error,
                filament_exact::IdentityCopyError::Allocation { requested }
                | filament_exact::IdentityCopyError::Capacity { requested } => {
                    Error::Allocation { requested }
                }
            })?;
        budget
            .work(u64::try_from(field.name.len()).map_err(|_| Error::SizeOverflow)?)
            .map_err(|_| Error::Denied)?;
        budget
            .reserve(field.name.len())
            .map_err(|_| Error::Denied)?;
        let mut name = String::new();
        name.try_reserve_exact(field.name.len())
            .map_err(|_| Error::Allocation {
                requested: field.name.len(),
            })?;
        name.push_str(&field.name);
        Ok(Some(filament_semantic_value::declaration::FieldRef::new(
            owner, name,
        )))
    }

    /// Borrow the ORIGINAL declaring owner selected by the field admission.
    /// Work precedes the same original view/record comparisons and lookup.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    fn field_owner_with_work<E>(
        &self,
        field: &StateField,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&EffectiveId>, E> {
        for view in &self.views {
            work(1)?;
            for record in &view.view.domain_package().records {
                work(1)?;
                let DomainPackageRecord::FieldMember(declared) = record else {
                    continue;
                };
                if crate::model::key::declaration_equal_with_work(&declared.key, &field.key, work)?
                {
                    return self.type_identity_with_work(&declared.owner, work);
                }
            }
        }
        Ok(None)
    }

    /// Copy the actual declaring field identity using the ordinary native
    /// metadata policy. No diagnostic owner or verdict counter is selected.
    #[implements("FR-226-AC-9")]
    pub fn field_identity(
        &self,
        field: &StateField,
    ) -> Option<filament_semantic_value::declaration::FieldRef> {
        let owner = match self
            .field_owner_with_work(field, &mut |_| Ok::<_, std::convert::Infallible>(()))
        {
            Ok(owner) => owner?,
            Err(never) => match never {},
        };
        Some(filament_semantic_value::declaration::FieldRef::new(
            owner.clone(),
            field.name.clone(),
        ))
    }

    /// Copy that SAME native identity under the actual preparation owner.
    /// Logical input admission and original physical copy errors remain distinct.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn field_identity_for_origins_with_budget<B>(
        &self,
        field: &StateField,
        budget: &mut B,
    ) -> Result<
        Option<filament_semantic_value::declaration::FieldRef>,
        crate::model::observation::ObservationPreparationError,
    >
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized,
    {
        use crate::model::observation::ObservationPreparationError as Error;
        let Some(owner) = self.field_owner_with_work(field, &mut |units| {
            budget.work(units).map_err(|_| Error::Denied)
        })?
        else {
            return Ok(None);
        };
        crate::model::object_environment::copy_field_identity_parts_with_budget(
            owner,
            &field.name,
            budget,
        )
        .map(Some)
    }

    /// Prepare actual chosen-field rows through the SAME original address
    /// and metadata-copy core used by native write shadows.
    ///
    /// # Errors
    /// Original declaring-field invariant failure.
    #[implements("FR-226-AC-9")]
    pub fn field_origin_rows<'a>(
        &self,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        fields: impl IntoIterator<
            Item = (
                &'a DeclarationKey,
                &'a str,
                &'a StateField,
                &'a crate::model::object_environment::ReferenceOrigins,
            ),
        >,
    ) -> Result<
        Vec<(
            filament_exact::NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            crate::model::object_environment::ReferenceOrigins,
        )>,
        AdmissionFailure,
    > {
        crate::model::observation::field_origin_rows(self, indices, fields)
    }

    /// The SAME borrowed original rows, funded before each new owned field,
    /// text, origin handle and initialized output slot. Shared input backing
    /// is registered separately through the original same-owner ledger.
    ///
    /// # Errors
    /// Original native/preparation failure and first denial unchanged.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn field_origin_rows_with_budget<'a, B>(
        &self,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        fields: impl IntoIterator<
            Item = (
                &'a DeclarationKey,
                &'a str,
                &'a StateField,
                &'a crate::model::object_environment::ReferenceOrigins,
            ),
        >,
        budget: &mut B,
    ) -> Result<
        Vec<(
            filament_exact::NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            crate::model::object_environment::ReferenceOrigins,
        )>,
        crate::model::observation::ObservationPreparationError,
    >
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget
            + crate::model::footprint::FootprintBudget
            + ?Sized,
    {
        crate::model::observation::field_origin_rows_with_budget(self, indices, fields, budget)
    }

    /// The reference to the object `object` of the type `type_key`, in the
    /// universe admission assigns it.
    ///
    /// # Errors
    ///
    /// A `Refused` record when `object` is empty, and a `Fault` when no
    /// selected model declares the type.
    pub fn object_reference(
        &self,
        type_key: &DeclarationKey,
        object: &str,
    ) -> Result<ObjectReference, AdmissionFailure> {
        state_reference(&self.views, type_key, object)
    }

    /// Borrow the effective object type and its normalized object universe
    /// that [`Self::object_reference`] uses, without constructing a reference.
    /// The first matching model view and its validated reverse identity index
    /// are selected in the same order as reference admission.
    ///
    /// `None` means the type or its universe cannot be resolved. The caller
    /// remains responsible for validating the object's nonempty identity.
    pub fn reference_components(
        &self,
        type_key: &DeclarationKey,
    ) -> Option<(&EffectiveId, &crate::model::normalize::ObjectUniverse)> {
        match self.reference_components_with_work(type_key, &mut |_| {
            Ok::<(), std::convert::Infallible>(())
        }) {
            Ok(value) => value,
            Err(never) => match never {},
        }
    }

    /// The same validated reference components with admission before each
    /// index visit and compared text byte. No identity is copied. The lookup
    /// retains the first-view and validated reverse-index choices.
    ///
    /// # Errors
    /// The callback's work or cancellation denial.
    pub fn reference_components_with_work<E>(
        &self,
        type_key: &DeclarationKey,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<(&EffectiveId, &crate::model::normalize::ObjectUniverse)>, E> {
        let mut effective = None;
        'views: for view in &self.views {
            work(1)?;
            for (candidate, value) in view.view.type_identities() {
                work(1)?;
                if crate::model::key::declaration_equal_with_work(candidate, type_key, work)? {
                    effective = Some(value);
                    break 'views;
                }
            }
        }
        let Some(effective) = effective else {
            return Ok(None);
        };
        for view in &self.views {
            work(1)?;
            if let Some(declaration) = view.declaration_key_with_work(effective, work)? {
                return Ok(view
                    .view
                    .object_universe_with_work(declaration, work)?
                    .map(|universe| (effective, universe)));
            }
        }
        Ok(None)
    }

    /// Resolve an admitted effective type to its actual declaring model node.
    /// Every owner-chain comparison is charged through the caller's work hook.
    ///
    /// # Errors
    /// Returns the work hook's first refusal unchanged.
    pub fn declaration_key_with_work<E>(
        &self,
        effective: &EffectiveId,
        work: &mut impl FnMut(u64) -> Result<(), E>,
    ) -> Result<Option<&DeclarationKey>, E> {
        for view in &self.views {
            work(1)?;
            if let Some(key) = view.declaration_key_with_work(effective, work)? {
                return Ok(Some(key));
            }
        }
        Ok(None)
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod retained_owner_tests {
    use super::*;
    use crate::model::accounting::{NormalizationChargePoint, NormalizationLimitKind};
    use crate::model::observation::admit_current_snapshot_with_provenance;
    use filament_checked::model::domain_package::DomainPackageRef;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn selection(identity: &str) -> DomainPackageRef {
        DomainPackageRef {
            identity: identity.to_owned(),
        }
    }

    fn owner(identity: &str, limits: ModelNormalizationLimits) -> NormalizedModel {
        let document = include_str!("../../../examples/config-version/model.semantic-ir.json")
            .replace("example/config-version", identity);
        let packages =
            crate::test_package_input([document.as_bytes()]).expect("real model document admits");
        let (model_selection, document) = crate::model::intake::admit(
            identity,
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap();
        let package =
            crate::model::intake::read_domain_package(model_selection, &document).unwrap();
        let crate::model::normalize::NormalizeOutcome::Completed(view) =
            crate::model::normalize::normalize(&package, ModelNormalizationLimits::default())
        else {
            panic!("fixture view normalizes for its checked type environment")
        };
        let types =
            crate::check::model_type_environment("M", &view).expect("fixture types assemble");
        let selected = DocumentRef {
            authority: "test".into(),
            identity: "current".into(),
        };
        let snapshot = json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "current"},
            "observation": "current", "model": {"identity": identity},
            "populations": [{"population": format!("ix://{identity}/config_history"),
                "complete": true, "objects": []}]
        });
        let (_, _, mut owners) = admit_current_snapshot_with_provenance(
            &[selection(identity)],
            &types,
            &packages,
            limits,
            &BTreeMap::from([(selected.clone(), snapshot.to_string().into_bytes())]),
            &selected,
            ObservationLimits::default(),
        )
        .expect("real snapshot producer retains its model");
        assert_eq!(owners.len(), 1);
        owners.remove(0)
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn runtime_preparation_without_snapshot_retains_original_payload_indexes_and_meter() {
        let document = include_bytes!("../../../examples/config-version/model.semantic-ir.json");
        let packages = crate::test_package_input([document.as_slice()]).unwrap();
        let (reference, document) = crate::model::intake::admit(
            "example/config-version",
            &packages,
            fsl_foundation::IntakeLimits::default(),
        )
        .unwrap();
        let package = crate::model::intake::read_domain_package(reference, &document).unwrap();
        let limits = ModelNormalizationLimits::default().with_ancestor_steps(7);
        let crate::model::normalize::NormalizeOutcome::Completed(checked_view) =
            crate::model::normalize::normalize(&package, limits)
        else {
            panic!("genuine fixture's compile-time view normalizes")
        };
        let types = crate::check::model_type_environment("M", &checked_view).unwrap();
        let selected = [selection("example/config-version")];
        let first = StateModel::new_retaining(&selected, &types, &packages, limits).unwrap();
        let owners = first.shared_normalized_models().unwrap();
        let original = &owners[0];
        let rows = original.exact_declaration_rows().as_ptr();
        let payload = original.view().domain_package().records.as_ptr();
        let before = original.consumed(NormalizationLimitKind::WorkUnits);
        let second = StateModel::from_prepared_models(&selected, &types, owners).unwrap();
        assert!(Arc::ptr_eq(
            owners,
            second.shared_normalized_models().unwrap()
        ));
        assert_eq!(second.ancestor_steps(), 7);
        assert!(std::ptr::eq(&*first.views[0], &original.data));
        assert!(std::ptr::eq(&*second.views[0], &original.data));
        assert_eq!(
            second.views[0].view.domain_package().records.as_ptr(),
            payload
        );
        assert_eq!(
            second.normalized_models().unwrap()[0]
                .exact_declaration_rows()
                .as_ptr(),
            rows
        );
        let (_, effective) = original.view().type_identities().iter().next().unwrap();
        let mut work = |units| {
            original.charge_reference_work(NormalizationChargePoint::ReferenceCatalog, units)
        };
        let first_key = first
            .declaration_key_with_work(effective, &mut work)
            .unwrap()
            .unwrap();
        let second_key = second
            .declaration_key_with_work(effective, &mut work)
            .unwrap()
            .unwrap();
        assert!(std::ptr::eq(first_key, second_key));
        assert!(original.consumed(NormalizationLimitKind::WorkUnits) > before);
        let consumed = original.consumed(NormalizationLimitKind::WorkUnits);
        second.normalized_models().unwrap()[0]
            .charge_reference_work(NormalizationChargePoint::ReferenceResult, 5)
            .unwrap();
        assert_eq!(
            first.normalized_models().unwrap()[0].consumed(NormalizationLimitKind::WorkUnits),
            consumed + 5
        );
        assert_eq!(original.normalization_limits(), limits);
    }

    #[trace("FR-940-AC-61")]
    #[test]
    fn runtime_scoping_keeps_selected_original_owner_without_reindexing_the_container() {
        let models = vec![
            owner("test/first", ModelNormalizationLimits::default()),
            owner("test/second", ModelNormalizationLimits::default()),
        ];
        let types = crate::check::model_type_environment("M", models[1].view()).unwrap();
        let mut budget = NativeJoinBudget::new(10_000_000, 10_000_000);
        let owners = StateModel::retain_normalized_models(models, &mut budget).unwrap();
        let selected = [selection("test/second")];
        let scoped = StateModel::from_prepared_models(&selected, &types, &owners).unwrap();
        assert_eq!(scoped.views.len(), 1);
        assert!(Arc::ptr_eq(
            &owners,
            scoped.shared_normalized_models().unwrap()
        ));
        assert_eq!(scoped.normalized_models().unwrap().len(), 2);
        assert!(std::ptr::eq(&*scoped.views[0], &owners[1].data));
        assert!(scoped.views[0].view.model_selection().identity == "test/second");
        assert!(scoped
            .object_type_identities_for_package("test/first")
            .is_none());
        assert!(scoped
            .object_type_identities_for_package("test/second")
            .is_some());
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_contexts_borrow_the_same_payload_reverse_index_and_counter() {
        let models = vec![
            owner(
                "test/first",
                ModelNormalizationLimits::default().with_ancestor_steps(4),
            ),
            owner(
                "test/second",
                ModelNormalizationLimits::default().with_ancestor_steps(4),
            ),
        ];
        let records = models[1].view().domain_package().records.as_ptr();
        let exact_rows = models[1].exact_declaration_rows().as_ptr();
        let before = models[1].consumed(NormalizationLimitKind::WorkUnits);
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owners = StateModel::retain_normalized_models(models, &mut budget).unwrap();
        let types = Arc::new(crate::check::model_type_environment("M", owners[0].view()).unwrap());
        let selected = [selection("test/second"), selection("test/first")];
        let first = StateModel::from_normalized_models_shared_types(
            &selected,
            &types,
            &owners,
            &mut budget,
        )
        .unwrap();
        let second = StateModel::from_normalized_models_shared_types(
            &selected,
            &types,
            &owners,
            &mut budget,
        )
        .unwrap();
        assert_eq!(first.views.len(), 2);
        assert_eq!(second.views.len(), 2);
        assert!(std::ptr::eq(&*first.views[0], &owners[1].data));
        assert!(std::ptr::eq(&*first.views[1], &owners[0].data));
        assert!(std::ptr::eq(&*second.views[0], &owners[1].data));
        assert!(std::ptr::eq(&*second.views[1], &owners[0].data));
        assert_eq!(first.ancestor_steps(), 4);
        assert_eq!(
            first.ancestor_steps(),
            owners[0].view().effective_limits().ancestor_steps
        );
        assert!(std::ptr::eq::<TypeEnvironment>(&*first.types, &*types));
        assert!(std::ptr::eq::<TypeEnvironment>(&*second.types, &*types));
        let legacy = StateModel::from_views(
            [owners[0].view().clone()],
            &types,
            *owners[0].view().effective_limits(),
        );
        assert!(!std::ptr::eq::<TypeEnvironment>(&*legacy.types, &*types));
        assert_eq!(first.views[0].view.model_selection(), &selected[0]);
        assert_eq!(
            first.views[0].view.domain_package().records.as_ptr(),
            records
        );
        assert_eq!(owners[1].exact_declaration_rows().as_ptr(), exact_rows);
        let (key, effective) = first.views[0].view.type_identities().iter().next().unwrap();
        let first_key = first.views[0].declaration_key_borrowed(effective).unwrap();
        let second_key = second.views[0].declaration_key_borrowed(effective).unwrap();
        assert_eq!(first_key, key);
        assert!(std::ptr::eq(first_key, second_key));
        assert!(owners[1].consumed(NormalizationLimitKind::WorkUnits) > before);
        let consumed = owners[1].consumed(NormalizationLimitKind::WorkUnits);
        let other_consumed = owners[0].consumed(NormalizationLimitKind::WorkUnits);
        owners[1]
            .charge_reference_work(NormalizationChargePoint::ReferenceResult, 7)
            .unwrap();
        assert_eq!(
            owners[1].consumed(NormalizationLimitKind::WorkUnits),
            consumed + 7
        );
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            other_consumed
        );
        assert!(std::ptr::eq(&*first.views[0], &*second.views[0]));
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_structural_policy_refuses_mixed_original_bounds_exactly() {
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owners = StateModel::retain_normalized_models(
            vec![
                owner(
                    "test/first",
                    ModelNormalizationLimits::default().with_ancestor_steps(4),
                ),
                owner(
                    "test/second",
                    ModelNormalizationLimits::default().with_ancestor_steps(2),
                ),
            ],
            &mut budget,
        )
        .unwrap();
        let result = StateModel::from_normalized_models(
            &[selection("test/second"), selection("test/first")],
            TypeEnvironment::default(),
            &owners,
            &mut budget,
        );
        let Err(RetainedModelFailure::IncompatiblePolicy {
            first_owner,
            first_ancestor_steps,
            owner,
            ancestor_steps,
        }) = result
        else {
            panic!("mixed original structural policies must refuse explicitly")
        };
        assert_eq!(
            (first_owner, first_ancestor_steps, owner, ancestor_steps),
            (1, 2, 0, 4)
        );
        assert_eq!(budget.first_unpaid(), None);
        assert_eq!(owners[0].view().effective_limits().ancestor_steps, 4);
        assert_eq!(owners[1].view().effective_limits().ancestor_steps, 2);
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_selection_refuses_missing_repeated_and_ambiguous_owners() {
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owners = StateModel::retain_normalized_models(
            vec![owner("test/model", ModelNormalizationLimits::default())],
            &mut budget,
        )
        .unwrap();
        for selected in [
            vec![selection("test/missing")],
            vec![selection("test/model"), selection("test/model")],
        ] {
            assert!(matches!(
                StateModel::from_normalized_models(
                    &selected,
                    TypeEnvironment::default(),
                    &owners,
                    &mut budget
                ),
                Err(RetainedModelFailure::Selection { .. })
            ));
        }
        let ambiguous = StateModel::retain_normalized_models(
            vec![
                owner("test/model", ModelNormalizationLimits::default()),
                owner("test/model", ModelNormalizationLimits::default()),
            ],
            &mut budget,
        )
        .unwrap();
        assert!(matches!(
            StateModel::from_normalized_models(
                &[selection("test/model")],
                TypeEnvironment::default(),
                &ambiguous,
                &mut budget
            ),
            Err(RetainedModelFailure::Selection { selection: 0 })
        ));
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_native_reservation_denial_precedes_model_inspection() {
        let mut budget = NativeJoinBudget::new(100, 0);
        let error = StateModel::retain_normalized_models(Vec::new(), &mut budget).unwrap_err();
        let RetainedModelFailure::Native {
            denied,
            locus,
            configured_bound,
        } = error
        else {
            panic!("native storage denial expected")
        };
        assert_eq!(denied.kind, NativeJoinChargeKind::Storage);
        assert_eq!(
            denied.amount,
            (std::mem::size_of::<Vec<NormalizedModel>>() + 2 * std::mem::size_of::<usize>())
                as u128
        );
        assert_eq!(configured_bound, 0);
        assert_eq!(Some(denied), budget.first_unpaid());
        assert_eq!(locus, budget.first_unpaid_locus());
        let owners = Arc::new(vec![owner(
            "test/model",
            ModelNormalizationLimits::default(),
        )]);
        let consumed = owners[0].consumed(NormalizationLimitKind::WorkUnits);
        let result = StateModel::from_normalized_models(
            &[selection("test/model")],
            TypeEnvironment::default(),
            &owners,
            &mut budget,
        );
        let Err(RetainedModelFailure::Native {
            denied: retained_denied,
            locus: retained_locus,
            configured_bound: retained_bound,
        }) = result
        else {
            panic!("original native denial must remain first")
        };
        assert_eq!(retained_denied, denied);
        assert_eq!(retained_locus, locus);
        assert_eq!(retained_bound, configured_bound);
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            consumed
        );
        let mut work_short = NativeJoinBudget::new(0, u64::MAX);
        let result = StateModel::from_normalized_models(
            &[selection("test/model")],
            TypeEnvironment::default(),
            &owners,
            &mut work_short,
        );
        let Err(RetainedModelFailure::Native {
            denied,
            configured_bound,
            ..
        }) = result
        else {
            panic!("wrapper work must be admitted before allocating its vector")
        };
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(denied.amount, 1);
        assert_eq!(configured_bound, 0);
        assert_eq!(work_short.consumed().storage, 0);
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            consumed
        );
    }

    #[trace("FR-940-AC-10")]
    #[test]
    fn retained_owner_reference_denial_keeps_the_original_limit_and_consumption() {
        let baseline = owner("test/model", ModelNormalizationLimits::default())
            .consumed(NormalizationLimitKind::WorkUnits);
        let original = ModelNormalizationLimits::default().with_work_units(baseline + 26);
        let mut budget = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let owners =
            StateModel::retain_normalized_models(vec![owner("test/model", original)], &mut budget)
                .unwrap();
        for _ in 0..2 {
            StateModel::from_normalized_models(
                &[selection("test/model")],
                TypeEnvironment::default(),
                &owners,
                &mut budget,
            )
            .expect("the original allowance admits two retained contexts");
        }
        let result = StateModel::from_normalized_models(
            &[selection("test/model")],
            TypeEnvironment::default(),
            &owners,
            &mut budget,
        );
        let Err(RetainedModelFailure::Normalization {
            owner: index,
            incomplete,
        }) = result
        else {
            panic!("original normalization owner must deny reference inspection")
        };
        assert_eq!(index, 0);
        assert_eq!(incomplete.limit, original.work_units);
        assert_eq!(incomplete.consumed, original.work_units);
        assert_eq!(incomplete.next_charge, 1);
        assert_eq!(
            incomplete.charge_point,
            NormalizationChargePoint::ReferenceCatalog
        );
        assert_eq!(
            owners[0].consumed(NormalizationLimitKind::WorkUnits),
            original.work_units
        );
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod shared_state_tests {
    use super::{ModelState, StateObject};
    use filament_checked::key::DeclarationKey;
    use filament_exact::{Integer, Value};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;
    use std::sync::Arc;

    fn declaration(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "test/shared-state".to_owned(),
            node: node.to_owned(),
        }
    }

    #[test]
    #[trace("FR-120-AC-11")]
    fn writing_one_object_preserves_parent_siblings_and_unchanged_storage() {
        let first_population = declaration("first");
        let second_population = declaration("second");
        let field = declaration("Object/value");
        let object = |value: i64| {
            Arc::new(StateObject {
                type_identity: declaration("Object"),
                fields: BTreeMap::from([(field.clone(), Value::Integer(Integer::from(value)))]),
            })
        };
        let parent = ModelState {
            populations: BTreeMap::from([
                (
                    first_population.clone(),
                    Arc::new(BTreeMap::from([
                        (Arc::<str>::from("a"), object(0)),
                        (Arc::<str>::from("b"), object(1)),
                    ])),
                ),
                (
                    second_population.clone(),
                    Arc::new(BTreeMap::from([(Arc::<str>::from("c"), object(2))])),
                ),
            ]),
            extents: Vec::new(),
        };
        let mut first = parent.clone();
        let mut sibling = parent.clone();
        first
            .object_mut(&first_population, "a")
            .expect("a exists")
            .fields
            .insert(field.clone(), Value::Integer(Integer::from(3_i64)));
        sibling
            .object_mut(&first_population, "a")
            .expect("a exists")
            .fields
            .insert(field.clone(), Value::Integer(Integer::from(4_i64)));
        let value =
            |state: &ModelState| match &state.populations[&first_population]["a"].fields[&field] {
                Value::Integer(value) => value.clone(),
                other => panic!("integer field: {other:?}"),
            };
        assert_eq!(value(&parent), Integer::from(0_i64));
        assert_eq!(value(&first), Integer::from(3_i64));
        assert_eq!(value(&sibling), Integer::from(4_i64));
        for child in [&first, &sibling] {
            assert!(Arc::ptr_eq(
                &parent.populations[&second_population],
                &child.populations[&second_population]
            ));
            assert!(!Arc::ptr_eq(
                &parent.populations[&first_population],
                &child.populations[&first_population]
            ));
            assert!(Arc::ptr_eq(
                &parent.populations[&first_population]["b"],
                &child.populations[&first_population]["b"]
            ));
            let (parent_key, _) = parent.populations[&first_population]
                .get_key_value("a")
                .expect("parent a");
            let (child_key, _) = child.populations[&first_population]
                .get_key_value("a")
                .expect("child a");
            assert!(Arc::ptr_eq(parent_key, child_key));
        }
        assert!(!Arc::ptr_eq(
            &first.populations[&first_population]["a"],
            &sibling.populations[&first_population]["a"]
        ));
        let before = sibling.populations[&first_population].len();
        assert!(sibling.object_mut(&first_population, "absent").is_none());
        assert_eq!(sibling.populations[&first_population].len(), before);
    }
}

#[cfg(test)]
mod stack_safe_tests {
    use super::*;
    use crate::model::domain_package::{
        AliasTypeRecord, MapTypeRecord, Multiplicity, OptionTypeRecord, RecordValueTypeRecord,
        ValueBoundRecord,
    };
    use crate::small_stack::on_small_stack;
    use filament_exact::{Integer, Presence, Quantity, Rational, UnitId};
    use ix_trace_rs::trace;

    fn declared(label: &str) -> DeclarationKey {
        DeclarationKey::fixture(label)
    }

    // ---- violation_at -------------------------------------------------

    /// The old recursive body of [`violation_at`].
    fn violation_at_recursive(
        bound: &MemberBound,
        value: &Value,
        rest: &[String],
        types: &TypeEnvironment,
    ) -> Option<Vec<PathStep>> {
        let below = |step: PathStep, path: Option<Vec<PathStep>>| {
            path.map(|mut path| {
                path.insert(0, step);
                path
            })
        };
        match value {
            Value::Collection(collection) => {
                collection
                    .elements()
                    .iter()
                    .enumerate()
                    .find_map(|(index, element)| {
                        below(
                            PathStep::Index(index),
                            violation_at_recursive(bound, element, rest, types),
                        )
                    })
            }
            Value::Option(option) => below(
                PathStep::OptionValue,
                violation_at_recursive(bound, option.payload()?, rest, types),
            ),
            Value::Map(map) => map
                .entries()
                .iter()
                .enumerate()
                .find_map(|(index, (_, held))| {
                    below(
                        PathStep::Index(index),
                        violation_at_recursive(bound, held, rest, types),
                    )
                }),
            Value::Composite(composite) => {
                let (name, rest) = rest.split_first()?;
                let (slot, step) = match types.composite(composite.declaration().clone())?.shape() {
                    CompositeShape::Record(fields) => (
                        fields.iter().position(|field| field.name() == name)?,
                        PathStep::Field(name.clone()),
                    ),
                    CompositeShape::Tuple(_) => {
                        let slot = name.parse().ok()?;
                        (slot, PathStep::Index(slot))
                    }
                    CompositeShape::Union(_) => return None,
                };
                let filament_exact::FieldValue::Present(inner) = composite.slots().get(slot)?
                else {
                    return None;
                };
                below(step, violation_at_recursive(bound, inner, rest, types))
            }
            value => (rest.is_empty() && !bound.admits(value)).then(Vec::new),
        }
    }

    fn upper_bound() -> MemberBound {
        MemberBound {
            member: declared("member"),
            path: Vec::new(),
            constraint: declared("constraint"),
            upper: true,
            bound: Rational::from_integer(Integer::from(5_i64)),
        }
    }

    fn quantity(magnitude: i64) -> Value {
        Value::Quantity(Quantity::new(
            Rational::from_integer(Integer::from(magnitude)),
            UnitId::declared(
                filament_exact::NodeKey::new(
                    "fixture".to_owned(),
                    vec![filament_exact::PathSegment::Text("unit".to_owned())],
                    0,
                )
                .expect("a fixture key"),
            ),
        ))
    }

    fn option_of(value: Value) -> Value {
        filament_exact::OptionValue::from_admitted(ValueType::Boolean, Some(value))
    }

    fn sequence_of(elements: Vec<Value>) -> Value {
        filament_exact::from_admitted(
            filament_exact::CollectionType::new(
                filament_exact::CollectionKind::Sequence,
                ValueType::Boolean,
                None,
            ),
            elements,
        )
    }

    /// A map of `false` to `first` and `true` to `second`.
    fn map_of(first: Value, second: Value) -> Value {
        filament_exact::from_admitted_map(
            filament_exact::MapType::new(ValueType::Boolean, ValueType::Boolean, None)
                .expect("a Boolean key does not nest"),
            vec![
                (Value::Boolean(false), first),
                (Value::Boolean(true), second),
            ],
        )
        .expect("the keys are distinct Booleans")
    }

    /// Every value of nesting up to `depth`: quantities within and over the
    /// bound, an absent and a present option, and sequences of up to three
    /// elements.
    fn values(depth: usize) -> Vec<Value> {
        let mut found = vec![
            quantity(1),
            quantity(9),
            Value::Boolean(true),
            filament_exact::OptionValue::from_admitted(ValueType::Boolean, None),
        ];
        if depth == 0 {
            return found;
        }
        let inner = values(depth - 1);
        for first in &inner {
            found.push(option_of(first.clone()));
            found.push(sequence_of(vec![first.clone()]));
            for second in &inner {
                found.push(map_of(first.clone(), second.clone()));
                found.push(sequence_of(vec![first.clone(), second.clone()]));
                for third in inner.iter().take(5) {
                    found.push(sequence_of(vec![
                        first.clone(),
                        second.clone(),
                        third.clone(),
                    ]));
                }
            }
        }
        found
    }

    /// FR-356-AC-11: the walk of `violation_at` returns the first violation
    /// and its path as the recursive body did, on every value of nesting two
    /// (several violations where the second must not win, options with no
    /// payload, a path left to walk below a quantity).
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_violation_at_matches_recursive() {
        let (bound, types) = (upper_bound(), TypeEnvironment::default());
        let (mut hits, mut misses) = (0_usize, 0_usize);
        for value in values(2) {
            for rest in [vec![], vec!["field".to_owned()]] {
                let walked = violation_at(&bound, &value, &rest, &types);
                assert_eq!(
                    walked,
                    violation_at_recursive(&bound, &value, &rest, &types)
                );
                if walked.is_some() {
                    hits += 1;
                } else {
                    misses += 1;
                }
            }
        }
        assert!(hits > 1_000 && misses > 1_000, "{hits} {misses}");

        // The Composite arm: a record `R` (fields `a`, `b`), a tuple `T`
        // (two positions) and a composite `X` its environment does not
        // declare, over slots absent, null or holding a quantity, a nested
        // composite or an option of one, read along paths that name fields,
        // positions, nothing, or what is not there.
        let node = |label: &str| {
            filament_exact::NodeKey::new(
                "fixture".to_owned(),
                vec![filament_exact::PathSegment::Text(label.to_owned())],
                0,
            )
            .expect("a fixture key")
        };
        let field = |name: &str| {
            filament_semantic_value::declaration::FieldDeclaration::new(
                name,
                ValueType::Boolean,
                Presence::Required,
            )
        };
        let types = TypeEnvironment::new(
            [
                filament_semantic_value::declaration::CompositeDeclaration::new(
                    node("R"),
                    "R",
                    CompositeShape::Record(vec![field("a"), field("b")]),
                ),
                filament_semantic_value::declaration::CompositeDeclaration::new(
                    node("T"),
                    "T",
                    CompositeShape::Tuple(vec![ValueType::Boolean, ValueType::Boolean]),
                ),
                filament_semantic_value::declaration::CompositeDeclaration::new(
                    node("U"),
                    "U",
                    CompositeShape::Union(vec![
                        filament_semantic_value::declaration::UnionMemberDeclaration::resolved(
                            filament_exact::Identifier::new("m").expect("an identifier"),
                            vec![ValueType::Boolean],
                        ),
                    ]),
                ),
            ],
            [],
        )
        .expect("the environment admits");
        let composite = |label: &str, first: filament_exact::FieldValue, second| {
            filament_exact::from_admitted_slots(node(label), vec![first, second].into_boxed_slice())
        };
        let present = filament_exact::FieldValue::Present;
        let below = vec![
            quantity(1),
            quantity(9),
            composite("R", present(quantity(9)), present(quantity(1))),
            option_of(composite("T", present(quantity(1)), present(quantity(9)))),
        ];
        let slots: Vec<filament_exact::FieldValue> = [
            filament_exact::FieldValue::Absent,
            filament_exact::FieldValue::Null,
        ]
        .into_iter()
        .chain(below.into_iter().map(present))
        .collect();
        let paths: [&[&str]; 8] = [
            &[],
            &["a"],
            &["b"],
            &["0"],
            &["1"],
            &["a", "b"],
            &["0", "a"],
            &["c"],
        ];
        let (mut composite_hits, mut composite_misses) = (0_usize, 0_usize);
        for label in ["R", "T", "U", "X"] {
            for first in &slots {
                for second in &slots {
                    let value = composite(label, first.clone(), second.clone());
                    for rest in paths {
                        let rest: Vec<String> =
                            rest.iter().map(|name| (*name).to_owned()).collect();
                        let walked = violation_at(&bound, &value, &rest, &types);
                        assert_eq!(
                            walked,
                            violation_at_recursive(&bound, &value, &rest, &types),
                            "{label} {rest:?}"
                        );
                        if walked.is_some() {
                            composite_hits += 1;
                        } else {
                            composite_misses += 1;
                        }
                    }
                }
            }
        }
        assert!(
            composite_hits > 20 && composite_misses > 100,
            "{composite_hits} {composite_misses}"
        );
        // A union composite reads as no violation, below any path, in the
        // old body and in the walk alike: its payload is never entered.
        let union = composite("U", present(quantity(9)), present(quantity(9)));
        for rest in [vec![], vec!["m".to_owned()], vec!["0".to_owned()]] {
            assert_eq!(violation_at(&bound, &union, &rest, &types), None);
            assert_eq!(violation_at_recursive(&bound, &union, &rest, &types), None);
        }
        // A map reports the position of the entry (entries ascend by key).
        let map = map_of(quantity(1), quantity(9));
        assert_eq!(
            violation_at(&bound, &map, &[], &types),
            Some(vec![PathStep::Index(1)])
        );
    }

    /// FR-356-AC-11: the violation at the bottom of an option and sequence
    /// nesting 100,000 levels deep is found on a 512 KiB stack, with its
    /// whole path (the path is built once, at the hit).
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_violation_at_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let mut value = quantity(9);
            for level in 0..DEPTH {
                value = if level % 2 == 0 {
                    option_of(value)
                } else {
                    sequence_of(vec![value])
                };
            }
            let path = violation_at(&upper_bound(), &value, &[], &TypeEnvironment::default())
                .expect("the quantity violates the bound");
            assert_eq!(path.len(), DEPTH);
            assert_eq!(path[0], PathStep::Index(0));
            assert_eq!(path[DEPTH - 1], PathStep::OptionValue);
        });
    }

    // ---- Walk::member -------------------------------------------------

    /// The old recursive body of [`Walk::member`].
    fn member_recursive<'r>(
        walk: &Walk<'r>,
        member: &DeclarationKey,
        value_type: &ValueTypeRef,
        path: &mut Vec<String>,
        bounds: &mut Vec<MemberBound>,
    ) {
        let mut aliases = Vec::new();
        let mut value_type = value_type;
        let mut steps = 0_usize;
        while let ValueTypeRef::Package(key) = value_type {
            steps += 1;
            if steps > walk.records.len() {
                return;
            }
            let Some((&key, &record)) = walk.by_key.get_key_value(key) else {
                return;
            };
            value_type = match record {
                DomainPackageRecord::AliasType(alias) => {
                    aliases.push(key);
                    &alias.target
                }
                DomainPackageRecord::SequenceType(sequence) => &sequence.items,
                DomainPackageRecord::OptionType(option) => &option.inner,
                DomainPackageRecord::MapType(map) => &map.values,
                DomainPackageRecord::RecordValueType(_) | DomainPackageRecord::EventType(_)
                    if walk.into_records && path.len() < walk.records.len() =>
                {
                    for (name, field) in walk.record_fields(key) {
                        path.push(name.to_owned());
                        member_recursive(walk, member, &field.value_type, path, bounds);
                        path.pop();
                    }
                    return;
                }
                _ => return,
            };
        }
        let ValueTypeRef::Unit(unit) = value_type else {
            return;
        };
        for record in walk.records {
            let DomainPackageRecord::ValueBound(bound) = record else {
                continue;
            };
            let applies = match &bound.alias {
                Some(alias) => aliases.contains(&alias),
                None => bound.target == ValueTypeRef::Unit(unit.clone()),
            };
            if applies {
                bounds.push(MemberBound {
                    member: member.clone(),
                    path: path.clone(),
                    constraint: bound.key.clone(),
                    upper: bound.upper,
                    bound: bound.value.clone(),
                });
            }
        }
    }

    fn one() -> Multiplicity {
        Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        }
    }

    fn field(
        owner: &DeclarationKey,
        index: usize,
        value_type: ValueTypeRef,
    ) -> DomainPackageRecord {
        DomainPackageRecord::FieldMember(FieldMemberRecord {
            key: declared(&format!("{}/f{index}", owner.node)),
            owner: owner.clone(),
            value_type,
            multiplicity: one(),
            presence: Presence::Required,
            subsets: Vec::new(),
            redefines: None,
            position: index,
        })
    }

    fn record(key: &DeclarationKey) -> DomainPackageRecord {
        DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
            key: key.clone(),
            identity_fields: Vec::new(),
            supertypes: Vec::new(),
        })
    }

    fn bounds_on_unit(alias: Option<DeclarationKey>) -> DomainPackageRecord {
        DomainPackageRecord::ValueBound(ValueBoundRecord {
            key: declared(if alias.is_some() {
                "bound/alias"
            } else {
                "bound/unit"
            }),
            owner: declared("owner"),
            alias,
            target: ValueTypeRef::Unit("u".to_owned()),
            upper: true,
            value: Rational::from_integer(Integer::from(5_i64)),
        })
    }

    /// The records one choice (0..16) declares for `key`, over the targets
    /// `A`, `B`, `C` and the unit: an alias, an option, a map, or a record
    /// with one field or with two fields (the second a unit).
    fn declare(
        key: &DeclarationKey,
        choice: usize,
        targets: &[ValueTypeRef],
    ) -> Vec<DomainPackageRecord> {
        let target = targets[choice % 4].clone();
        match choice / 4 {
            0 => vec![DomainPackageRecord::AliasType(AliasTypeRecord {
                key: key.clone(),
                target,
            })],
            1 => vec![DomainPackageRecord::OptionType(OptionTypeRecord {
                key: key.clone(),
                inner: target,
            })],
            2 => vec![DomainPackageRecord::MapType(MapTypeRecord {
                key: key.clone(),
                keys: ValueTypeRef::Unit("k".to_owned()),
                values: target,
                lower: 0,
                upper: None,
            })],
            _ => vec![
                record(key),
                field(key, 0, target),
                field(key, 1, ValueTypeRef::Unit("u".to_owned())),
            ],
        }
    }

    /// FR-356-AC-11: the walk of `Walk::member` collects the bounds the
    /// recursive body collected, in the same order, and leaves `path` as it
    /// found it, over every package of three types (each an alias, an
    /// option, a map or a record, over any of the three and the unit,
    /// cycles included), from each type and the unit, with and without
    /// reaching into records.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_state_member_matches_recursive() {
        let keys = [declared("A"), declared("B"), declared("C")];
        let targets: Vec<ValueTypeRef> = keys
            .iter()
            .map(|key| ValueTypeRef::Package(key.clone()))
            .chain([ValueTypeRef::Unit("u".to_owned())])
            .collect();
        let (mut with_bounds, mut without) = (0_usize, 0_usize);
        for code in 0..16_usize.pow(3) {
            let mut records = vec![bounds_on_unit(None), bounds_on_unit(Some(keys[0].clone()))];
            for (index, key) in keys.iter().enumerate() {
                records.extend(declare(key, (code >> (4 * index)) & 15, &targets));
            }
            for into_records in [true, false] {
                let walk = Walk::new(&records, into_records);
                for start in &targets {
                    let (mut walked_path, mut recursed_path) =
                        (vec!["root".to_owned()], vec!["root".to_owned()]);
                    let (mut walked, mut recursed) = (Vec::new(), Vec::new());
                    walk.member(&declared("m"), start, &mut walked_path, &mut walked);
                    member_recursive(
                        &walk,
                        &declared("m"),
                        start,
                        &mut recursed_path,
                        &mut recursed,
                    );
                    assert_eq!(walked, recursed, "{code} {into_records} {start:?}");
                    assert_eq!(walked_path, recursed_path);
                    if walked.is_empty() {
                        without += 1;
                    } else {
                        with_bounds += 1;
                    }
                }
            }
        }
        assert!(
            with_bounds > 1_000 && without > 1_000,
            "{with_bounds} {without}"
        );
    }

    /// FR-356-AC-11: a record chain 100,000 types deep (each holding the
    /// next in a field, the last a unit) is read to its unit on a 512 KiB
    /// stack, with the bound at the full path.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_state_member_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let keys: Vec<DeclarationKey> =
                (0..=DEPTH).map(|i| declared(&format!("R{i}"))).collect();
            let mut records = vec![bounds_on_unit(None)];
            for (index, key) in keys.iter().enumerate() {
                records.push(record(key));
                let held = if index == DEPTH {
                    ValueTypeRef::Unit("u".to_owned())
                } else {
                    ValueTypeRef::Package(keys[index + 1].clone())
                };
                records.push(field(key, 0, held));
            }
            let walk = Walk::new(&records, true);
            let (mut path, mut bounds) = (Vec::new(), Vec::new());
            walk.member(
                &declared("m"),
                &ValueTypeRef::Package(keys[0].clone()),
                &mut path,
                &mut bounds,
            );
            assert!(path.is_empty());
            assert_eq!(bounds.len(), 1);
            assert_eq!(bounds[0].path.len(), DEPTH + 1);
        });
    }
}
