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
use filament_checked::model::population::PopulationDomain;
use filament_checked::node::AuthoredBound;
use filament_exact::{
    Bounds, EffectiveId, NodeKey, ObjectReference, Stop, StorageBox, StorageBudget, Value, ValueType,
};
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::relationship_extent::RelationshipExtent;

mod coverage;
mod mutation;
mod storage;
pub use coverage::{overlapping_population_candidates, population_candidates, population_covers};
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
    admit_initial_state, model_views, observation_facts,
    observe_state, observe_state_with_budget, state_fields, state_reference, AdmissionFailure,
    DocumentRef, ModelFacts, ModelSelections, ModelView, Observation, ObservationLimits, PathStep,
    SelectedAnchor,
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
pub struct ModelDeclarationTable {
    /// The selected model package reference.
    pub selection: DomainPackageRef,
    /// Declared package records indexed by their declaration keys.
    pub records: BTreeMap<DeclarationKey, DomainPackageRecord>,
    /// Declaration keys indexed by their effective type identities.
    pub types: BTreeMap<EffectiveId, DeclarationKey>,
}

impl ModelDeclarationTable {
    /// Store the supplied selection, records and effective-type index.
    pub fn new(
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
    pub fn from_view(view: &EffectiveView) -> Self {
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
    pub fn object_types(&self) -> impl Iterator<Item = (&DeclarationKey, EffectiveId)> {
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
    pub fn object_type_model_node_keys(
        &self,
        alias: Option<&str>,
        source_package: Option<&str>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<NodeKey>, Stop> {
        let mut keys = Vec::new();
        for (declaration, _) in self.object_types() {
            if let Some(key) =
                self.model_node_key(declaration, alias, source_package, bounds, storage)?
            {
                keys.push(key);
            }
        }
        Ok(keys)
    }

    /// The model node key of one declaration in this selected package.
    pub fn model_node_key(
        &self,
        declaration: &DeclarationKey,
        alias: Option<&str>,
        source_package: Option<&str>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<NodeKey>, Stop> {
        if self.selection.identity != declaration.package {
            return Ok(None);
        }
        let Some(record) = self.records.get(declaration) else {
            return Ok(None);
        };
        if alias == Some("") && matches!(record, DomainPackageRecord::ObjectType(_)) {
            let Some(source_package) = source_package else {
                return Ok(None);
            };
            return crate::model::key::source_object_node_key(
                declaration,
                source_package,
                bounds,
                storage,
            );
        }
        let Some((tag, form)) = crate::model::key::record_form(record) else {
            return Ok(None);
        };
        crate::model::key::model_declaration_key(
            &declaration.package,
            tag,
            form,
            &declaration.node,
            bounds,
            storage,
        )
        .map(Some)
    }

    /// Every population declaration in key order, with its canonical member
    /// type and stable ordinal.
    pub fn population_domains(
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
    pub fn populations_of<'a>(
        &'a self,
        target: &EffectiveId,
        bounds: &'a BTreeMap<DeclarationKey, AuthoredBound>,
        conforms: impl Fn(&EffectiveId, &EffectiveId) -> Result<bool, Stop>,
    ) -> Result<Vec<DeclaredPopulation<'a>>, Stop> {
        let covers = |member: &DeclarationKey| {
            let identities = self
                .types
                .iter()
                .filter_map(|(identity, declared)| (declared == member).then_some(identity));
            population_covers(
                identities,
                |identity| Ok(identity == target),
                |identity| conforms(target, identity),
            )
        };
        let mut found = Vec::new();
        for (ordinal, population, canonical) in self.population_domains() {
            if any_member(&population.member_types, covers)? {
                found.push((ordinal, &population.key, canonical, bounds.get(&population.key)));
            }
        }
        Ok(found)
    }

    /// The populations whose member types overlap `target` by subtyping.
    pub fn populations_overlapping<'a>(
        &'a self,
        target: &EffectiveId,
        bounds: &'a BTreeMap<DeclarationKey, AuthoredBound>,
        conforms: impl Fn(&EffectiveId, &EffectiveId) -> Result<bool, Stop>,
    ) -> Result<Vec<DeclaredPopulation<'a>>, Stop> {
        let overlaps = |member: &DeclarationKey| -> Result<bool, Stop> {
            for (identity, declared) in &self.types {
                if declared == member
                    && (identity == target
                        || conforms(target, identity)?
                        || conforms(identity, target)?)
                {
                    return Ok(true);
                }
            }
            Ok(false)
        };
        let mut found = Vec::new();
        for (ordinal, population, canonical) in self.population_domains() {
            if any_member(&population.member_types, overlaps)? {
                found.push((ordinal, &population.key, canonical, bounds.get(&population.key)));
            }
        }
        Ok(found)
    }
}

/// One population a table declares: its ordinal, its key, its canonical
/// member identity and its authored bound.
pub type DeclaredPopulation<'a> = (
    usize,
    &'a DeclarationKey,
    EffectiveId,
    Option<&'a AuthoredBound>,
);

/// Whether any of `members` satisfies the fallible `test`.
fn any_member<'m>(
    members: impl IntoIterator<Item = &'m DeclarationKey>,
    mut test: impl FnMut(&DeclarationKey) -> Result<bool, Stop>,
) -> Result<bool, Stop> {
    for member in members {
        if test(member)? {
            return Ok(true);
        }
    }
    Ok(false)
}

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
    pub fields: BTreeMap<DeclarationKey, StorageBox<Value>>,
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
    /// The field's declared value type, one shared admitted allocation.
    pub value_type: StorageBox<ValueType>,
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
    /// The bound, a magnitude in the unit, retained as one shared allocation.
    pub bound: filament_exact::StorageBox<filament_exact::Rational>,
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
    ///
    /// # Errors
    /// The kernel stop of rendering the spelling.
    pub fn canonical_bound(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<String, Stop> {
        let numerator = self.bound.numerator().to_decimal_text(bounds, storage)?;
        if self.bound.denominator() == &filament_exact::Integer::from(1_i64) {
            Ok(numerator.as_str().to_owned())
        } else {
            let denominator = self.bound.denominator().to_decimal_text(bounds, storage)?;
            Ok(format!("{}/{}", numerator.as_str(), denominator.as_str()))
        }
    }

    /// Whether a quantity of `magnitude` satisfies the bound, equality
    /// satisfying.
    ///
    /// # Errors
    /// The kernel stop of the comparison.
    pub fn admits_magnitude(
        &self,
        magnitude: &filament_exact::Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        let operator = if self.upper {
            filament_exact::OrderingOperator::LessOrEqual
        } else {
            filament_exact::OrderingOperator::GreaterOrEqual
        };
        match filament_exact::order_numbers(
            operator,
            filament_exact::OrderedOperands::Rationals(magnitude, &self.bound),
            bounds,
            storage,
        ) {
            filament_exact::Outcome::Completed(admitted) => Ok(admitted),
            filament_exact::Outcome::Stopped(stop) => Err(stop),
        }
    }

    /// Whether the quantity `value` satisfies the bound, equality
    /// satisfying; `true` for any value that is no quantity.
    ///
    /// # Errors
    /// The kernel stop of the comparison.
    pub fn admits(&self, value: &Value, bounds: &Bounds, storage: &StorageBudget) -> Result<bool, Stop> {
        let Value::Quantity(quantity) = value else {
            return Ok(true);
        };
        self.admits_magnitude(quantity.magnitude(), bounds, storage)
    }

    /// The first quantity the member's value `value` holds at [`Self::path`]
    /// that violates the bound, with its path below the member: through
    /// each element of a collection, the payload of a present optional
    /// value and the record field the path names, read by `types`.
    ///
    /// # Errors
    /// The kernel stop of a comparison or of an environment query.
    pub fn violation(
        &self,
        value: &Value,
        types: &TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Vec<PathStep>>, Stop> {
        violation_at(self, value, &self.path, types, bounds, storage)
    }
}

/// [`MemberBound::violation`] with `rest` of the path still to walk.
#[implements("FR-106-AC-89")]
fn violation_at(
    bound: &MemberBound,
    value: &Value,
    rest: &[String],
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<PathStep>>, Stop> {
    let mut walk = ViolationWalk {
        bound,
        types,
        bounds,
        storage,
        steps: Vec::new(),
        found: None,
    };
    fold(&mut walk, (value, rest, None))?;
    Ok(walk.found)
}

/// The walk of [`violation_at`] on the heap stack of [`fold`]: a node is a
/// value, the path still to walk below it, and the step that reached it.
/// `steps` is the path to the node being entered, pushed in `enter` and
/// popped in `exit`; the path of the first violation is copied once, where
/// it is found, so a deep value costs no quadratic prefixing.
struct ViolationWalk<'a> {
    bound: &'a MemberBound,
    types: &'a TypeEnvironment,
    bounds: &'a Bounds,
    storage: &'a StorageBudget,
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
    type Err = Stop;

    fn enter(
        &mut self,
        (value, rest, step): ViolationNode<'a>,
        kids: &mut Kids<'_, '_, ViolationNode<'a>>,
    ) -> Result<Entered<(bool, bool), bool>, Stop> {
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
                if let Some(field) = self.field(composite, rest)? {
                    kids.push(field);
                }
            }
            value => {
                hit = rest.is_empty() && !self.bound.admits(value, self.bounds, self.storage)?;
                if hit {
                    self.found = Some(self.steps.clone());
                }
            }
        }
        Ok(Entered::Open((pushed, hit)))
    }

    fn after_child(&mut self, _: &mut (bool, bool), violated: &bool) -> Result<Flow, Stop> {
        Ok(if *violated {
            Flow::Skip
        } else {
            Flow::Continue
        })
    }

    fn exit(&mut self, (pushed, hit): (bool, bool), kids: &mut [bool]) -> Result<bool, Stop> {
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
    ) -> Result<Option<ViolationNode<'a>>, Stop> {
        let Some((name, rest)) = rest.split_first() else {
            return Ok(None);
        };
        let Some(declaration) =
            self.types
                .composite(composite.declaration(), self.bounds, self.storage)?
        else {
            return Ok(None);
        };
        let (slot, step) = match declaration.shape() {
            CompositeShape::Record(fields) => {
                let Some(slot) = fields.iter().position(|field| field.name() == name) else {
                    return Ok(None);
                };
                (slot, PathStep::Field(name.clone()))
            }
            CompositeShape::Tuple(_) => {
                let Ok(slot) = name.parse() else {
                    return Ok(None);
                };
                (slot, PathStep::Index(slot))
            }
            CompositeShape::Union(_) => return Ok(None),
        };
        let Some(filament_exact::FieldValue::Present(inner)) = composite.slots().get(slot) else {
            return Ok(None);
        };
        Ok(Some((inner, rest, Some(step))))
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
pub(crate) fn member_bounds(
    views: &[ModelView],
    limits: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<MemberBound>, Stop> {
    let mut bounds = Vec::new();
    for view in views {
        let records = &view.view.domain_package().records;
        let walk = Walk::new(records, true, limits, storage);
        for record in records {
            match record {
                DomainPackageRecord::FieldMember(field) => {
                    walk.member(&field.key, &field.value_type, &mut Vec::new(), &mut bounds)?;
                }
                DomainPackageRecord::OperationMember(operation) => {
                    for parameter in &operation.parameters {
                        walk.member(
                            &parameter.key,
                            &parameter.value_type,
                            &mut Vec::new(),
                            &mut bounds,
                        )?;
                    }
                    if let Some(result) = &operation.result {
                        walk.member(
                            &operation.key,
                            &result.value_type,
                            &mut Vec::new(),
                            &mut bounds,
                        )?;
                    }
                }
                _ => {}
            }
        }
    }
    Ok(bounds)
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
    pub fn of<'v>(
        views: impl IntoIterator<Item = &'v EffectiveView>,
        limits: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Self::of_records(
            views
                .into_iter()
                .map(|view| view.domain_package().records.as_slice()),
            limits,
            storage,
        )
    }

    /// The slot bounds of every composite declared by `packages`, each one
    /// package's records.
    pub fn of_records<'r>(
        packages: impl IntoIterator<Item = &'r [DomainPackageRecord]>,
        limits: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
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
            let walk = Walk::new(records, false, limits, storage);
            for record in records {
                if let DomainPackageRecord::AliasType(alias) = record {
                    let mut bounds = Vec::new();
                    let held = ValueTypeRef::Package(alias.key.clone());
                    walk.member(&alias.key, &held, &mut Vec::new(), &mut bounds)?;
                    if !bounds.is_empty() {
                        aliases.insert(alias.key.node.clone(), bounds);
                    }
                }
                if let DomainPackageRecord::FieldMember(field) = record {
                    let mut bounds = Vec::new();
                    walk.member(&field.key, &field.value_type, &mut Vec::new(), &mut bounds)?;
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
                        )?;
                        if !bounds.is_empty() {
                            parameters.insert(parameter.key.node.clone(), bounds);
                        }
                    }
                }
                let bounds = walk.slots(record)?;
                if bounds.is_empty() {
                    continue;
                }
                // A key that cannot be formed declares no composite a value
                // could name.
                if let Some(node) = crate::model::key::record_node_key(record, limits, storage)? {
                    slots.insert(node, bounds);
                }
            }
        }
        Ok(Self {
            slots,
            aliases,
            fields,
            parameters,
        })
    }

    /// The bounds on a quantity a source position typed by the model alias
    /// `node` holds; empty for an alias no package bounds.
    pub fn alias_bounds(&self, node: &str) -> &[MemberBound] {
        self.aliases.get(node).map_or(&[], Vec::as_slice)
    }

    /// The bounds on the quantities the field member `node` holds; empty for
    /// a field no package bounds.
    pub fn field_bounds(&self, node: &str) -> &[MemberBound] {
        self.fields.get(node).map_or(&[], Vec::as_slice)
    }

    /// The bounds on the quantities the operation parameter `node` holds;
    /// empty for a parameter no package bounds.
    pub fn parameter_bounds(&self, node: &str) -> &[MemberBound] {
        self.parameters.get(node).map_or(&[], Vec::as_slice)
    }

    /// The bounds on the slots of the composite `node`, each path naming its
    /// slot; empty for a composite no package bounds.
    pub fn slot_bounds(&self, node: &filament_exact::NodeKey) -> &[MemberBound] {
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
        limits: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(&MemberBound, Vec<PathStep>)>, Stop> {
        if self.slots.is_empty() {
            return Ok(None);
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
                if let Some(below) = bound.violation(value, types, limits, storage)? {
                    let mut steps = Vec::new();
                    let mut at = current;
                    while let Some((holder, step)) = &visits[at].1 {
                        steps.push(step.clone());
                        at = *holder;
                    }
                    steps.reverse();
                    steps.extend(below);
                    return Ok(Some((bound, steps)));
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
                        .composite(composite.declaration(), limits, storage)?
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
        Ok(None)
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
    limits: &'r Bounds,
    storage: &'r StorageBudget,
}

impl<'r> Walk<'r> {
    fn new(
        records: &'r [DomainPackageRecord],
        into_records: bool,
        limits: &'r Bounds,
        storage: &'r StorageBudget,
    ) -> Self {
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
            limits,
            storage,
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
    fn slots(&self, record: &'r DomainPackageRecord) -> Result<Vec<MemberBound>, Stop> {
        let mut bounds = Vec::new();
        let mut slot = |member: &DeclarationKey, value_type: &ValueTypeRef, name: String| {
            self.member(member, value_type, &mut vec![name], &mut bounds)
        };
        match record {
            DomainPackageRecord::RecordValueType(_) | DomainPackageRecord::EventType(_) => {
                for (name, field) in self.record_fields(record.key()) {
                    slot(&field.key, &field.value_type, name.to_owned())?;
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
                        slot(&position.key, &position.value_type, data.to_string())?;
                    }
                }
            }
            _ => {}
        }
        Ok(bounds)
    }

    /// The bounds on the quantities a value of `value_type` holds at
    /// `path` below `member`.
    fn member(
        &self,
        member: &DeclarationKey,
        value_type: &ValueTypeRef,
        path: &mut Vec<String>,
        bounds: &mut Vec<MemberBound>,
    ) -> Result<(), Stop> {
        let mut walk = MemberWalk {
            records: self,
            member,
            path,
            bounds,
        };
        fold(&mut walk, (value_type, None))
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
    type Err = Stop;

    fn enter(
        &mut self,
        (value_type, name): (&'w ValueTypeRef, Option<&'w str>),
        kids: &mut Kids<'_, '_, (&'w ValueTypeRef, Option<&'w str>)>,
    ) -> Result<Entered<bool, ()>, Stop> {
        if let Some(name) = name {
            self.path.push(name.to_owned());
        }
        self.read(value_type, kids)?;
        Ok(Entered::Open(name.is_some()))
    }

    fn exit(&mut self, named: bool, _: &mut [()]) -> Result<(), Stop> {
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
    ) -> Result<(), Stop> {
        let records = self.records;
        let mut aliases = Vec::new();
        let mut value_type = value_type;
        let mut steps = 0_usize;
        while let ValueTypeRef::Package(key) = value_type {
            steps += 1;
            if steps > records.records.len() {
                return Ok(());
            }
            let Some((&key, &record)) = records.by_key.get_key_value(key) else {
                return Ok(());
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
                    return Ok(());
                }
                _ => return Ok(()),
            };
        }
        let ValueTypeRef::Unit(unit) = value_type else {
            return Ok(());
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
                    bound: StorageBox::admitted(
                        bound.value.checked_copy(records.limits, records.storage)?,
                        records.limits,
                        records.storage,
                    )?,
                });
            }
        }
        Ok(())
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

/// FR-106's re-derived model views and the checked type environment.
#[derive(Debug)]
pub struct StateModel {
    /// The model views supplied to state admission.
    pub views: Vec<ModelView>,
    /// The owned or shared type environment used by state reads.
    pub types: StateTypes,
    /// Normalization limits associated with this state model.
    pub limits: ModelNormalizationLimits,
    /// Cached observation facts or the failure encountered deriving them.
    pub observation_facts: OnceLock<Result<ModelFacts, AdmissionFailure>>,
    /// Original normalized-model owners retained with this model, when present.
    pub normalized_models: Option<Arc<Vec<NormalizedModel>>>,
    // Population domains are checked once by the checker and retained here.
    // The declaration key and all member identities preserve the selection
    // behavior of the checker-side catalog while allowing runtime reads to
    // choose domains for their evaluation-time effective identity.
    population_domains: Vec<PopulationDomainEntry>,
    // Only actual original fields() products enter this native owner cache.
    // Effective identity is the same first-view resolution used by state_fields.
    shared_fields: Mutex<BTreeMap<EffectiveId, Arc<Vec<StateField>>>>,
}

#[derive(Clone, Debug)]
struct PopulationDomainEntry {
    declaration: DeclarationKey,
    member_types: Vec<EffectiveId>,
    domain: PopulationDomain,
}

/// Selected declaration tables needed by the check layer's population joins.
pub fn selected_declaration_tables(model: &StateModel) -> Vec<ModelDeclarationTable> {
    model
        .views
        .iter()
        .filter(|view| !view.is_source())
        .map(|view| ModelDeclarationTable::from_view(&view.view))
        .collect()
}

/// Storage for the type environment read by a state model.
#[derive(Debug)]
pub enum StateTypes {
    /// A type environment owned directly by this state model.
    Owned(Box<TypeEnvironment>),
    /// A shared owner that supplies the retained type environment.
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

    /// Retain population domains that the checker has already established.
    /// Each domain remains tied to its selected declaration and member types;
    /// runtime reads use those stored values with their evaluation-time type.
    #[implements("FR-104-AC-5", "FR-336-AC-7")]
    pub fn retain_population_domains(
        &mut self,
        domains: Vec<(DeclarationKey, Vec<EffectiveId>, PopulationDomain)>,
    ) {
        self.population_domains = domains
            .into_iter()
            .map(|(declaration, member_types, domain)| PopulationDomainEntry {
                declaration,
                member_types,
                domain,
            })
            .collect();
    }

    /// The selected population covering `object` by conformance.
    ///
    /// # Errors
    /// Returns the ascending declaration keys when several populations cover
    /// the object.
    #[implements("FR-104-AC-5")]
    ///
    /// # Errors
    /// The kernel stop of a conformance query; a stop is never a verdict.
    pub fn covering_population(
        &self,
        object: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<Option<PopulationDomain>, Vec<DeclarationKey>>, Stop> {
        let mut found = Vec::new();
        for entry in &self.population_domains {
            let mut covers = false;
            for identity in &entry.member_types {
                if identity == object || self.types.conforms(object, identity, bounds, storage)? {
                    covers = true;
                    break;
                }
            }
            if covers {
                found.push(entry);
            }
        }
        Ok(match found.as_slice() {
            [] => Ok(None),
            [entry] => Ok(Some(entry.domain.clone())),
            many => {
                let mut declarations: Vec<_> =
                    many.iter().map(|entry| entry.declaration.clone()).collect();
                declarations.sort();
                Err(declarations)
            }
        })
    }

    /// The selected populations whose member types overlap `object`.
    #[implements("FR-336-AC-7")]
    ///
    /// # Errors
    /// The kernel stop of a conformance query; a stop is never a verdict.
    pub fn overlapping_populations(
        &self,
        object: &EffectiveId,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<PopulationDomain>, Stop> {
        let mut found = Vec::new();
        for entry in &self.population_domains {
            let mut overlaps = false;
            for identity in &entry.member_types {
                if identity == object
                    || self.types.conforms(object, identity, bounds, storage)?
                    || self.types.conforms(identity, object, bounds, storage)?
                {
                    overlaps = true;
                    break;
                }
            }
            if overlaps {
                found.push(entry);
            }
        }
        found.sort_by(|left, right| left.declaration.cmp(&right.declaration));
        Ok(found
            .into_iter()
            .map(|entry| entry.domain.clone())
            .collect())
    }

    /// The native object declarations whose data this assembly must supply.
    /// Lifecycle declarations are always assembled here; ordinary object
    /// declarations are supplied only when the held environment lacks them.
    #[implements("FR-940-AC-77")]
    pub fn state_object_declarations(&self, view: &EffectiveView) -> BTreeSet<EffectiveId> {
        let identities = view.type_identities();
        view.domain_package()
            .records
            .iter()
            .filter_map(|record| match record {
                DomainPackageRecord::StateMachine(machine) => identities.get(&machine.key),
                DomainPackageRecord::Process(process) => identities.get(&process.key),
                DomainPackageRecord::ObjectType(object) => identities
                    .get(&object.key)
                    .filter(|identity| self.types.attributes((*identity).clone()).is_none()),
                _ => None,
            })
            .cloned()
            .collect()
    }

    /// How many native object declarations the retained-owner assembly reads.
    #[implements("FR-940-AC-77")]
    pub fn state_object_declaration_count(&self) -> usize {
        self.views
            .iter()
            .filter(|view| !view.is_source())
            .map(|view| self.state_object_declarations(&view.view).len())
            .sum()
    }

    /// The checked object type denoted by one selected dense timed model.
    #[implements("FR-940-AC-39")]
    ///
    /// # Errors
    /// The kernel stop of forming a model node key.
    pub fn direct_dense_model_context(
        &self,
        node: &filament_exact::NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<filament_exact::EffectiveId>, Stop> {
        let mut matched = None;
        for view in self.views.iter().filter(|view| !view.is_source()) {
            let model = ModelDeclarationTable::from_view(&view.view);
            let keys = model.object_type_model_node_keys(None, None, bounds, storage)?;
            if keys.len() == 1 && keys[0] == *node {
                if matched.is_some() {
                    return Ok(None);
                }
                matched = Some(model);
            }
        }
        let Some(model) = matched else {
            return Ok(None);
        };
        let mut object_types = model.object_types();
        let Some((declaration, context)) = object_types.next() else {
            return Ok(None);
        };
        if object_types.next().is_some() {
            return Ok(None);
        }
        let key = model.model_node_key(declaration, None, None, bounds, storage)?;
        Ok((key.as_ref() == Some(node)).then_some(context))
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
            population_domains: Vec::new(),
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Arc<Vec<NormalizedModel>>, AdmissionFailure> {
        let models = crate::model::observation::normalized_model_owners(
            selections, packages, limits, bounds, storage,
        )?;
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
        types: TypeEnvironment,
        owners: &Arc<Vec<NormalizedModel>>,
    ) -> Result<Self, AdmissionFailure> {
        Self::from_prepared_models_using_types(selections, owners, || {
            StateTypes::Owned(Box::new(types))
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
        types: TypeEnvironment,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        let selections = selections.into();
        let owners = Self::prepare_normalized_models(selections, packages, limits, bounds, storage)?;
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

    /// The canonical wire key of an admitted population domain.
    #[implements("FR-940-AC-54")]
    ///
    /// # Errors
    /// The kernel stop of forming the member type's node key.
    pub fn population_domain_key(
        &self,
        population: &PopulationDomain,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<filament_semantic_value::bound::DomainKey>, Stop> {
        let Some(member) = self.type_key(population.object()) else {
            return Ok(None);
        };
        let mut member_type = None;
        for view in &self.views {
            if let Some(key) = ModelDeclarationTable::from_view(&view.view)
                .model_node_key(member, None, None, bounds, storage)?
            {
                member_type = Some(key);
                break;
            }
        }
        let (Some(member_type), Ok(ordinal)) =
            (member_type, u32::try_from(population.ordinal()))
        else {
            return Ok(None);
        };
        Ok(Some(filament_semantic_value::bound::DomainKey::Population {
            member_type,
            ordinal,
        }))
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
        types: TypeEnvironment,
        packages: &ModelPackageInput,
        limits: ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, AdmissionFailure> {
        Ok(Self {
            views: model_views(model_selections, packages, limits, bounds, storage)?,
            types: StateTypes::Owned(Box::new(types)),
            limits,
            observation_facts: OnceLock::new(),
            normalized_models: None,
            population_domains: Vec::new(),
            shared_fields: Mutex::new(BTreeMap::new()),
        })
    }

    /// The model of a package still being checked, over the effective views
    /// its `model` declarations admitted. The views stand for the same
    /// packages [`Self::new`] re-admits from their bytes.
    pub fn from_views(
        views: impl IntoIterator<Item = EffectiveView>,
        types: TypeEnvironment,
        limits: ModelNormalizationLimits,
    ) -> Self {
        Self {
            views: views.into_iter().map(ModelView::new).collect(),
            types: StateTypes::Owned(Box::new(types)),
            limits,
            observation_facts: OnceLock::new(),
            normalized_models: None,
            population_domains: Vec::new(),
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
        admit_initial_state(
            &self.views,
            &self.types,
            provision,
            selected,
            limits,
            self.limits.ancestor_steps,
            bounds,
            storage,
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
        bounds: &Bounds,
        storage: &StorageBudget,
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
            bounds,
            storage,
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(ModelState, SelectedAnchor), AdmissionFailure> {
        crate::model::observation::admit_initial_state_scoped(
            &self.views,
            Some(&all_models.views),
            &self.types,
            provision,
            selected,
            limits,
            self.limits.ancestor_steps,
            bounds,
            storage,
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
        bounds: &Bounds,
        storage: &StorageBudget,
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
            bounds,
            storage,
        )
    }

    /// Admit selected clock collection shapes together with the original
    /// initial snapshot and its original provenance.
    ///
    /// # Errors
    /// The original ordered snapshot admission failures.
    #[implements("FR-106-AC-84", "FR-230-AC-67")]
    pub fn admit_initial_with_clock_shapes(
        &self,
        all_models: Option<&Self>,
        provision: &BTreeMap<DocumentRef, Vec<u8>>,
        selected: &DocumentRef,
        limits: ObservationLimits,
        shapes: &[crate::model::observation::ClockSnapshotShape<'_>],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        (ModelState, SelectedAnchor, crate::model::object_environment::ObjectEnvironment),
        AdmissionFailure,
    > {
        crate::model::observation::admit_initial_state_scoped_with_clock_shapes(
            &self.views,
            all_models.map(|all| all.views.as_slice()),
            &self.types,
            provision,
            selected,
            limits,
            self.limits.ancestor_steps,
            shapes,
            bounds,
            storage,
        )
    }

    /// The `min`/`max` bounds on the quantities each member of the
    /// selected models holds (the `member_bounds` of its views).
    ///
    /// # Errors
    /// The kernel stop of copying a bound.
    pub fn member_bounds(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<MemberBound>, Stop> {
        member_bounds(&self.views, bounds, storage)
    }

    /// Each selected record value type's field names in declaration order
    /// (each field's `position`), by the record's node key: the order of its
    /// components in an enumerated value domain (FR-120, FR-215). The
    /// record's slots stay name-sorted.
    ///
    /// # Errors
    /// The kernel stop of forming a record's node key.
    pub fn record_orders(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeMap<filament_exact::NodeKey, Vec<String>>, Stop> {
        let mut orders = BTreeMap::new();
        for view in &self.views {
            let records = &view.view.domain_package().records;
            for record in records {
                let DomainPackageRecord::RecordValueType(declared) = record else {
                    continue;
                };
                let Some(node) = crate::model::key::record_node_key(record, bounds, storage)?
                else {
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
        Ok(orders)
    }

    /// Each model tuple's authored positions mapped to its data slots.
    /// Clock positions have no data slot, including aliases of Clock.
    ///
    /// # Errors
    /// The kernel stop of forming a tuple's node key.
    pub fn tuple_data_positions(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<BTreeMap<filament_exact::NodeKey, Vec<Option<usize>>>, Stop> {
        let mut positions = BTreeMap::new();
        for view in &self.views {
            let records = &view.view.domain_package().records;
            for record in records {
                let DomainPackageRecord::TupleValueType(tuple) = record else {
                    continue;
                };
                let Some(node) = crate::model::key::record_node_key(record, bounds, storage)?
                else {
                    continue;
                };
                positions.insert(
                    node,
                    crate::model::domain_package::tuple_data_projection(records, &tuple.key),
                );
            }
        }
        Ok(positions)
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Observation, AdmissionFailure> {
        let facts = self.cached_observation_facts(bounds, storage)?;
        observe_state(
            &self.views,
            &self.types,
            state,
            identity,
            Some(facts),
            bounds,
            storage,
        )
    }

    /// The model's observation facts, computed once and then shared. A kernel
    /// stop is never a verdict about the model, so it is returned and not
    /// cached: the next caller computes under its own bounds.
    fn cached_observation_facts(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<&ModelFacts, AdmissionFailure> {
        if self.observation_facts.get().is_none() {
            let computed = observation_facts(self, &self.views, &self.types, bounds, storage);
            match computed {
                Err(stopped @ AdmissionFailure::Stopped(_)) => return Err(stopped),
                settled => {
                    let _ = self.observation_facts.set(settled);
                }
            }
        }
        match self.observation_facts.get() {
            Some(cached) => cached.as_ref().map_err(Clone::clone),
            None => unreachable!("the cache was just set"),
        }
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
    pub fn observation_with_budget(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Observation, crate::model::observation::ObservationPreparationError>
    {
        self.prepared_observation_with_budget(state, identity, bounds, storage)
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
    pub fn prepared_observation_with_budget(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(Observation, ModelFacts), crate::model::observation::ObservationPreparationError>
    {
        let facts = observation_facts(self, &self.views, &self.types, bounds, storage)?;
        let observation =
            observe_state_with_budget(&self.views, &self.types, state, identity, &facts, bounds, storage)?;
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

    /// The SAME observer/custody installer with original preparation charged
    /// to the caller. Before this call, its actual retained field and index
    /// roots must have been registered through the SAME native ledgers.
    ///
    /// # Errors
    /// Original observation, copy, allocation or first caller stop unchanged.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn observation_with_origins_with_budget(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Observation, crate::model::observation::ObservationPreparationError>
    {
        self.observation_with_origins_using_facts(state, identity, indices, writes, bounds, storage, drop)
            .map(|(observation, ())| observation)
    }

    /// The same paid observer and authentic origin installer, preserving the
    /// original facts product by move for the caller's native root lifetime.
    /// No input origin index or result is cloned by this companion.
    ///
    /// # Errors
    /// The first original observation or origin-installation error unchanged.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub fn prepared_observation_with_origins_with_budget(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(Observation, ModelFacts), crate::model::observation::ObservationPreparationError>
    {
        self.observation_with_origins_using_facts(
            state,
            identity,
            indices,
            writes,
            bounds,
            storage,
            |facts| facts,
        )
    }

    /// One original observer/installer sequence with an ownership action on
    /// its actual facts BEFORE installation. The existing budgeted wrapper
    /// drops its temporary facts at precisely that original boundary; the
    /// prepared continuation instead moves and keeps that exact product.
    /// This private action changes no construction, failure or funding body.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn observation_with_origins_using_facts<Kept>(
        &self,
        state: &ModelState,
        identity: DocumentRef,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
        bounds: &Bounds,
        storage: &StorageBudget,
        keep: impl FnOnce(ModelFacts) -> Kept,
    ) -> Result<(Observation, Kept), crate::model::observation::ObservationPreparationError>
    {
        let (observation, facts) =
            self.prepared_observation_with_budget(state, identity, bounds, storage)?;
        let kept = keep(facts);
        let observation = crate::model::observation::install_origins(
            self,
            state,
            observation,
            indices,
            writes,
            bounds,
            storage,
        )?;
        Ok((observation, kept))
    }

    /// Prepare the original native write shadows for an immediate controlled
    /// delta construction. This creates no observation or alternate index.
    ///
    /// # Errors
    /// The original field, copy, allocation or caller preparation failure.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn origin_shadow_rows_with_budget(
        &self,
        state: &ModelState,
        indices: &crate::model::object_environment::ReferenceOriginIndices,
        writes: Option<&crate::model::object_environment::ReferenceOriginWrites>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        Vec<(
            filament_exact::NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            crate::model::object_environment::ReferenceOrigins,
        )>,
        crate::model::observation::ObservationPreparationError,
    >
    {
        crate::model::observation::origin_shadow_rows(self, state, indices, writes, bounds, storage,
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Observation, AdmissionFailure> {
        crate::model::observation::observe_protocol_state(
            &self.views,
            &self.types,
            state,
            identity,
            bounds,
            storage,
        )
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Vec<StateField>>, AdmissionFailure> {
        state_fields(&self.views, &self.types, type_key, bounds, storage)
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
        bounds: &Bounds,
        storage: &StorageBudget,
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
        let Some(fields) = state_fields(&self.views, &self.types, type_key, bounds, storage)? else {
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

    /// Get ONLY an already prepared original field product, polling the
    /// caller's cancellation before each native declaration/effective-identity
    /// comparison. None means metadata was not prepared; it is never evidence
    /// of an empty field vector or permission for a cold getter. The returned
    /// handle shares the prepared vector and allocates nothing.
    ///
    /// # Errors
    /// The caller's cancellation stop, or the native cache fault.
    #[implements("FR-120-AC-29")]
    #[implements("FR-226-AC-13")]
    pub fn prepared_fields_with_budget(
        &self,
        type_key: &DeclarationKey,
        bounds: &Bounds,
    ) -> Result<Option<Arc<Vec<StateField>>>, crate::model::observation::ObservationPreparationError>
    {
        use crate::model::observation::ObservationPreparationError as Error;
        let mut work = |_: u64| bounds.poll();
        let mut identity = None;
        'views: for view in &self.views {
            work(1)?;
            for (key, candidate) in view.view.type_identities() {
                work(1)?;
                if crate::model::key::declaration_equal_with_work(key, type_key, &mut work)? {
                    identity = Some(candidate);
                    break 'views;
                }
            }
        }
        let Some(identity) = identity else {
            return Ok(None);
        };
        let Ok(cache) = self.shared_fields.lock() else {
            return Err(Error::Native(AdmissionFailure::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "state-field-cache",
                    "original-field-cache-is-not-poisoned",
                ),
            )));
        };
        for (key, fields) in &*cache {
            work(1)?;
            if Self::reference_identity_equal_with_work(key, identity, &mut work)? {
                return Ok(Some(Arc::clone(fields)));
            }
        }
        Ok(None)
    }

    /// Copy the actual declaring identity of a field returned by this model's
    /// [`Self::fields`], polling the caller's cancellation at each scan step
    /// and admitting the owned name under `storage` before it is allocated.
    /// Inherited and redefined fields use their original retained declaration.
    ///
    /// # Errors
    /// The caller's cancellation or storage stop, or a native allocation
    /// refusal. An unresolved declaration is `None`.
    #[implements("FR-226-AC-9")]
    pub fn field_identity_with(
        &self,
        field: &StateField,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        Option<filament_semantic_value::declaration::FieldRef>,
        crate::model::object_environment::ReferenceOriginProjectionError,
    > {
        let Some(owner) = self.field_owner_with_work(field, &mut |_: u64| bounds.poll())? else {
            return Ok(None);
        };
        let mut admission = crate::model::object_environment::OriginAdmission::new(bounds, storage)?;
        admission.reserve(field.name.len())?;
        let mut name = String::new();
        name.try_reserve_exact(field.name.len()).map_err(|_| {
            crate::model::object_environment::ReferenceOriginProjectionError::Allocation {
                requested: field.name.len(),
            }
        })?;
        name.push_str(&field.name);
        Ok(Some(filament_semantic_value::declaration::FieldRef::new(
            owner.clone(),
            name,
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
    pub fn field_identity_for_origins_with_budget(
        &self,
        field: &StateField,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        Option<filament_semantic_value::declaration::FieldRef>,
        crate::model::observation::ObservationPreparationError,
    >
    {
        let Some(owner) = self.field_owner_with_work(field, &mut |_: u64| bounds.poll())? else {
            return Ok(None);
        };
        crate::model::object_environment::copy_field_identity_parts_with_budget(
            owner,
            &field.name,
            bounds,
            storage,
        )
        .map(Some)
    }

    /// The SAME borrowed original rows, funded before each new owned field,
    /// text, origin handle and initialized output slot. Shared input backing
    /// is registered separately through the original same-owner ledger.
    ///
    /// # Errors
    /// Original native/preparation failure and first denial unchanged.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub fn field_origin_rows_with_budget<'a>(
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<
        Vec<(
            filament_exact::NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            crate::model::object_environment::ReferenceOrigins,
        )>,
        crate::model::observation::ObservationPreparationError,
    >
    {
        crate::model::observation::field_origin_rows(self, indices, fields, bounds, storage)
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
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<ObjectReference, AdmissionFailure> {
        state_reference(&self.views, type_key, object, bounds, storage)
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

#[cfg(test)]
mod tests;
