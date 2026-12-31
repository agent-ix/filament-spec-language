// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "Applications and transition identities": the finite value domain
//! of a declared type, indexed rather than materialized so a caller walks a
//! product of domains one element at a time.

use super::{ModelKeyError, ModelKeyExpansionError};
use crate::context::EvalContext;
use filament_exact::{
    ClockPlaceReference, CollectionKind, CollectionType, FieldValue, IeeeValue, IeeeWidth, Integer,
    MapType, NodeKey, ObjectReference, Presence, TextType, UnionMember, Value, ValueType,
};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, TypeEnvironment, UnionMemberDeclaration,
};
use filament_walk::drop_children;
use fsl_foundation::walk::{fold_reserved, Entered, Fold, Kids, StorageReservation};
use fsl_semantics::model::object_environment::ReferenceOccurrence;
use ix_trace_rs::implements;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashSet};
use std::marker::PhantomData;
use std::sync::Arc;

mod record_targets;
#[cfg(test)]
use record_targets::composite_values;
pub(super) use record_targets::composite_values_with_clock_references;

#[path = "domain/arrangements.rs"]
mod arrangements_impl;
#[cfg(any(test, kani))]
use arrangements_impl::arrangements;
#[cfg(kani)]
use arrangements_impl::arrangements_multiply_step;
#[path = "domain/exact_division.rs"]
mod exact_division_impl;
#[path = "domain/gcd_step.rs"]
mod gcd_step_impl;
#[cfg(kani)]
use gcd_step_impl::greatest_common_divisor_step;
#[path = "domain/combinations.rs"]
mod combinations_impl;
use combinations_impl::combinations;
#[cfg(kani)]
use combinations_impl::small_binomial;

mod exact_rank;
mod lowered;
mod synthesis;
mod synthesis_text;
pub use synthesis::{finite_record_domain, FiniteRecordDomain};
mod tester_quantity;
pub(super) use tester_quantity::{finite_tester_domain, supports_carried_quantity};
#[cfg(test)]
mod roomy;
#[cfg(test)]
mod value_tests;
pub(super) mod values;
pub(super) use values::admit_text_value;
#[cfg(test)]
mod work_tests;

pub(super) use super::clock_domain::{ClockSelectorMaxima, ClockTuples};

/// The indexed native choices, with optional diagnostic provenance. Columns
/// are filtered together when a reference domain is constructed. Every copy
/// and growth runs under the route's bounds through one [`values::Values`].
pub(super) struct ReferenceDomains<'a> {
    objects: &'a [ObjectReference],
    clocks: &'a [ClockPlaceReference],
    populations: Option<&'a [NodeKey]>,
    clock_populations: Option<&'a [NodeKey]>,
    tester_quantities: bool,
    values: RefCell<values::Values<'a>>,
}

impl<'a> ReferenceDomains<'a> {
    pub(super) fn plain(
        objects: &'a [ObjectReference],
        clocks: &'a [ClockPlaceReference],
        ctx: &'a EvalContext<'_>,
    ) -> Self {
        Self {
            objects,
            clocks,
            populations: None,
            clock_populations: None,
            tester_quantities: false,
            values: RefCell::new(values::Values::new(ctx)),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    pub(super) fn attributed(
        objects: &'a [ObjectReference],
        populations: &'a [NodeKey],
        clocks: &'a [ClockPlaceReference],
        clock_populations: &'a [NodeKey],
        ctx: &'a EvalContext<'_>,
    ) -> Self {
        Self {
            populations: Some(populations),
            clock_populations: Some(clock_populations),
            ..Self::plain(objects, clocks, ctx)
        }
    }

    #[implements("FR-226-AC-13")]
    fn poll(&self) -> Option<()> {
        self.values.borrow_mut().poll()
    }

    #[implements("FR-226-AC-13")]
    fn storage(&self, bytes: usize) -> Option<()> {
        self.values.borrow_mut().storage(bytes)
    }

    #[implements("FR-226-AC-13")]
    fn capacity<T>(&self, len: usize) -> Option<Vec<T>> {
        self.values.borrow_mut().capacity(len)
    }

    #[implements("FR-226-AC-13")]
    fn push<T>(&self, values: &mut Vec<T>, ready: T) -> Option<()> {
        self.values.borrow_mut().push(values, ready)
    }

    #[implements("FR-226-AC-13")]
    fn stop<T>(&self, original: ModelKeyExpansionError) -> Option<T> {
        let mut values = self.values.borrow_mut();
        if values.stopped.is_none() {
            values.stopped = Some(original);
        }
        None
    }

    #[implements("FR-226-AC-13")]
    fn allocation(&self, requested: usize) -> Option<()> {
        self.values.borrow_mut().allocation(requested)
    }

    #[implements("FR-226-AC-13")]
    fn field_step(&self, name: &str) -> Option<PathStep> {
        self.values.borrow_mut().text(name).map(PathStep::Field)
    }

    fn node_copy_room(&self, node: &NodeKey) -> Option<()> {
        self.values.borrow_mut().node_copy_room(node)
    }

    fn composite<'t>(
        &self,
        types: &'t TypeEnvironment,
        key: &NodeKey,
    ) -> Option<Option<&'t CompositeDeclaration>> {
        self.values.borrow_mut().composite(types, key)
    }

    fn is_clock_type(&self, target: &filament_exact::EffectiveId) -> Option<bool> {
        self.values.borrow_mut().is_clock_type(target)
    }

    fn conforms(
        &self,
        types: &TypeEnvironment,
        sub: &filament_exact::EffectiveId,
        sup: &filament_exact::EffectiveId,
    ) -> Option<bool> {
        self.values.borrow_mut().conforms(types, sub, sup)
    }

    /// The first stop the construction met, or the value when it met none.
    #[implements("FR-226-AC-13")]
    fn finish<T>(&self, value: Option<T>) -> Result<Option<T>, ModelKeyExpansionError> {
        match self.values.borrow_mut().stopped.take() {
            Some(error) => Err(error),
            None => Ok(value),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn wrap(
        &self,
        inner: Domain,
        populations: Option<&[NodeKey]>,
        cardinality: usize,
    ) -> Option<Domain> {
        let Some(populations) = populations else {
            return Some(inner);
        };
        if cardinality != populations.len() {
            return None;
        }
        let mut origins = self.capacity(populations.len())?;
        for population in populations {
            self.node_copy_room(population)?;
            let ready = population.clone();
            self.push(&mut origins, ready)?;
        }
        let inner = self.boxed(inner)?;
        Some(Domain::Attributed {
            inner,
            populations: origins,
        })
    }

    /// Box `value` after its bytes are admitted.
    fn boxed<T>(&self, value: T) -> Option<Box<T>> {
        self.storage(std::mem::size_of::<T>())?;
        self.allocation(std::mem::size_of::<T>())?;
        Some(Box::new(value))
    }

    /// Walk `root` with every walk, frame, result and queue growth admitted
    /// from the route's builder storage before it happens.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn fold<F: Fold>(&self, site: &mut F, root: F::Node) -> Option<F::Out> {
        let (bounds, storage) = {
            let values = self.values.borrow();
            (values.bounds(), values.budget())
        };
        match fold_stored(site, root, bounds, storage) {
            Ok(result) => result.ok(),
            Err(error) => self.stop(error),
        }
    }

    fn text_order(&self, left: &str, right: &str) -> Option<std::cmp::Ordering> {
        self.poll()?;
        Some(left.cmp(right))
    }
}

/// Fold `root` under `bounds`, reserving the walk's own growth from
/// `storage`. The outer error is the stop of a refused reservation.
fn fold_stored<F: Fold>(
    site: &mut F,
    root: F::Node,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Result<F::Out, F::Err>, ModelKeyExpansionError> {
    let mut reservation = StorageReservation::new(bounds, storage);
    match fold_reserved(site, root, &mut reservation) {
        Ok(result) => Ok(result),
        Err(_) => Err(match reservation.take_stop() {
            Some(stop) => ModelKeyError::from(stop).into(),
            None => ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN)),
        }),
    }
}

/// What the native chooser keeps while it builds one value: the shared
/// admission, and, for a diagnostic choice, the selector path and the
/// reference occurrences it produced. A chooser that is not diagnostic
/// collects neither.
struct ChoiceOrigins<'a, 'b, 'v> {
    path: Vec<PathStep>,
    references: Vec<ReferenceOccurrence>,
    collect: bool,
    values: &'a RefCell<&'b mut values::Values<'v>>,
}

impl<'a, 'b, 'v> ChoiceOrigins<'a, 'b, 'v> {
    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn reference(&mut self, population: &NodeKey) -> Option<()> {
        if !self.collect {
            return Some(());
        }
        let mut values = self.values.borrow_mut();
        values.poll()?;
        let mut path = values.capacity(self.path.len())?;
        for step in &self.path {
            let step = copy_origin_step(step, &mut values)?;
            values.push(&mut path, step)?;
        }
        values.node_copy_room(population)?;
        let ready = ReferenceOccurrence {
            path,
            population: population.clone(),
        };
        values.push(&mut self.references, ready)?;
        Some(())
    }
}

/// Run `choose` with a chooser over a fresh admission under `ctx`; a stop the
/// chooser met is the error, and `None` is absence.
fn choosing<R>(
    ctx: &EvalContext<'_>,
    collect: bool,
    choose: impl FnOnce(&mut ChoiceOrigins<'_, '_, '_>) -> Option<R>,
) -> Result<Option<(R, Vec<ReferenceOccurrence>)>, ModelKeyExpansionError> {
    let mut admission = values::Values::new(ctx);
    let (chosen, references) = {
        let cell = RefCell::new(&mut admission);
        let mut origins = ChoiceOrigins {
            path: Vec::new(),
            references: Vec::new(),
            collect,
            values: &cell,
        };
        let chosen = choose(&mut origins);
        (chosen, origins.references)
    };
    match admission.stopped.take() {
        Some(error) => Err(error),
        None => Ok(chosen.map(|chosen| (chosen, references))),
    }
}

/// Walk `root` with every walk, frame, result and queue growth admitted from
/// the chooser's builder storage.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn fold_values<F: Fold>(
    site: &mut F,
    root: F::Node,
    values: &RefCell<&mut values::Values<'_>>,
) -> Option<F::Out> {
    let (bounds, storage) = {
        let held = values.borrow();
        (held.bounds(), held.budget())
    };
    match fold_stored(site, root, bounds, storage) {
        Ok(result) => result.ok(),
        Err(error) => {
            values.borrow_mut().stopped.get_or_insert(error);
            None
        }
    }
}

/// The chosen value, or the stop that ended the choice. A choice that ended
/// without a stop has no value to give, which the chooser never does.
fn chosen<R>(
    result: Result<Option<(R, Vec<ReferenceOccurrence>)>, ModelKeyExpansionError>,
) -> Result<R, ModelKeyExpansionError> {
    match result? {
        Some((chosen, _)) => Ok(chosen),
        None => Err(ModelKeyExpansionError::Expansion(super::walk::stop(
            super::BROKEN,
        ))),
    }
}

fn value_poll(origins: &mut ChoiceOrigins<'_, '_, '_>) -> Option<()> {
    origins.values.borrow_mut().poll()
}

#[implements("FR-226-AC-13")]
fn value_capacity<T>(origins: &mut ChoiceOrigins<'_, '_, '_>, len: usize) -> Option<Vec<T>> {
    origins.values.borrow_mut().capacity(len)
}

#[implements("FR-226-AC-13")]
fn value_push<T>(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    values: &mut Vec<T>,
    ready: T,
) -> Option<()> {
    origins.values.borrow_mut().push(values, ready)
}

// The only bulk initializers here are known immediate primitive constants
// (None, zero Integer/u64). No fallible child work follows grant before fill.
#[implements("FR-226-AC-13")]
fn value_bulk_resize<T>(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    values: &mut Vec<T>,
    len: usize,
    ready: fn() -> T,
) -> Option<()> {
    let new = len.saturating_sub(values.len());
    value_room(origins, values, new)?;
    values.resize_with(len, ready);
    Some(())
}

fn value_copy(origins: &mut ChoiceOrigins<'_, '_, '_>, value: &Value) -> Option<Value> {
    origins.values.borrow_mut().copied_value(value)
}

#[implements("FR-226-AC-13")]
fn value_integer_add(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    left: &Integer,
    right: &Integer,
) -> Option<Integer> {
    origins.values.borrow_mut().integer_add(left, right)
}

#[implements("FR-226-AC-13")]
fn value_integer_mul(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    left: &Integer,
    right: &Integer,
) -> Option<Integer> {
    origins.values.borrow_mut().integer_mul(left, right)
}

#[implements("FR-226-AC-13")]
fn value_integer_sub(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    left: &Integer,
    right: &Integer,
) -> Option<Integer> {
    origins.values.borrow_mut().integer_sub(left, right)
}

#[implements("FR-226-AC-13")]
fn value_integer_pow(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    value: &Integer,
    exponent: &Integer,
) -> Option<Integer> {
    origins.values.borrow_mut().integer_pow(value, exponent)
}

#[implements("FR-226-AC-13")]
fn value_integer_div_mod_floor(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    value: &Integer,
    divisor: filament_exact::NonZeroInteger<'_>,
) -> Option<(Integer, Integer)> {
    origins
        .values
        .borrow_mut()
        .integer_div_mod_floor(value, divisor)
}

#[implements("FR-226-AC-13")]
fn value_integer_order(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    left: &Integer,
    right: &Integer,
) -> Option<std::cmp::Ordering> {
    origins.values.borrow_mut().integer_order(left, right)
}

#[implements("FR-226-AC-13")]
fn value_room<T>(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    values: &mut Vec<T>,
    additional: usize,
) -> Option<()> {
    origins.values.borrow_mut().room(values, additional)
}

fn value_integer_copy(origins: &mut ChoiceOrigins<'_, '_, '_>, value: &Integer) -> Option<Integer> {
    origins.values.borrow_mut().integer_copy(value)
}

fn value_push_char(
    origins: &mut ChoiceOrigins<'_, '_, '_>,
    text: &mut String,
    character: char,
) -> Option<()> {
    origins.values.borrow_mut().push_char(text, character)
}

#[implements("FR-226-AC-13", "FR-226-AC-9")]
fn copy_origin_step(step: &PathStep, values: &mut values::Values<'_>) -> Option<PathStep> {
    match step {
        PathStep::Field(name) => values.text(name).map(PathStep::Field),
        PathStep::Index(index) => Some(PathStep::Index(*index)),
        PathStep::OptionValue => Some(PathStep::OptionValue),
    }
}

/// Adapt a validated clock-place value to the common Reference domain form.
///
/// # Errors
///
/// The stop of a construction that exceeded the route's bounds. `Ok(None)`
/// is a place whose spelling is not an object identity.
pub(super) fn clock_reference_as_object(
    reference: &ClockPlaceReference,
    ctx: &EvalContext<'_>,
) -> Result<Option<ObjectReference>, ModelKeyExpansionError> {
    let target = fsl_semantics::clock_reference_target(ctx.bounds(), ctx.builder())
        .map_err(|stop| ModelKeyExpansionError::Key(super::ModelKeyError::from(stop)))?;
    let mut admission = values::Values::new(ctx);
    let converted = admission.clock_as_object(reference, &target);
    match admission.stopped.take() {
        Some(error) => Err(error),
        None => Ok(converted),
    }
}

/// Each record type's slot indices in declaration order, the first the most
/// significant component of its enumerated domain (FR-120, FR-215). A record
/// it does not list enumerates in slot order.
pub(crate) type RecordOrders = BTreeMap<NodeKey, Vec<usize>>;

/// The slot indices of each record of `types` in the declaration order
/// `declared` names its fields, then any slot it does not name in slot
/// order.
///
/// # Errors
///
/// The stop of a lookup that exceeded the route's bounds.
pub(crate) fn record_orders(
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
    ctx: &EvalContext<'_>,
) -> Result<RecordOrders, ModelKeyExpansionError> {
    let mut admission = values::Values::new(ctx);
    let mut orders = RecordOrders::new();
    for (declaration, names) in declared {
        let Some(Some(declared)) = admission.composite(types, declaration) else {
            if let Some(error) = admission.stopped.take() {
                return Err(error);
            }
            continue;
        };
        let CompositeShape::Record(fields) = declared.shape() else {
            continue;
        };
        let mut order: Vec<usize> = names
            .iter()
            .filter_map(|name| fields.iter().position(|field| field.name() == name))
            .collect();
        let rest: Vec<usize> = (0..fields.len())
            .filter(|slot| !order.contains(slot))
            .collect();
        order.extend(rest);
        orders.insert(declaration.clone(), order);
    }
    Ok(orders)
}

/// The composite declarations open on a walk's current path. Membership is a
/// lookup by the declaration's cached hash, so what a step costs does not grow
/// with its depth.
#[derive(Default)]
struct OpenDeclarations<'t> {
    /// Innermost last.
    path: Vec<&'t NodeKey>,
    members: HashSet<&'t NodeKey>,
}

impl<'t> OpenDeclarations<'t> {
    fn contains(&self, declaration: &NodeKey, values: &mut values::Values<'_>) -> Option<bool> {
        values.poll()?;
        Some(self.members.contains(declaration))
    }

    /// Open `declaration`, which is not open yet, after both of its entries
    /// are admitted.
    #[implements("FR-226-AC-13")]
    fn enter(&mut self, declaration: &'t NodeKey, values: &mut values::Values<'_>) -> Option<()> {
        values.storage(std::mem::size_of::<&NodeKey>())?;
        values.push(&mut self.path, declaration)?;
        self.members.insert(declaration);
        Some(())
    }

    /// Close the innermost open declaration.
    fn leave(&mut self) {
        if let Some(declaration) = self.path.pop() {
            self.members.remove(declaration);
        }
    }
}

/// Positions of clock-reference leaves from the SAME original Fold.
///
/// # Errors
///
/// The stop of a walk that exceeded the route's bounds.
pub(super) fn clock_reference_paths(
    value_type: &ValueType,
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Vec<u32>>, ModelKeyExpansionError> {
    let mut admission = values::Values::new(ctx);
    let paths = clock_reference_paths_with(value_type, types, &mut admission);
    match admission.stopped.take() {
        Some(error) => Err(error),
        None => Ok(paths.unwrap_or_default()),
    }
}

pub(super) fn clock_reference_paths_with(
    value_type: &ValueType,
    types: &TypeEnvironment,
    admission: &mut values::Values<'_>,
) -> Option<Vec<Vec<u32>>> {
    let path = admission.capacity(0)?;
    let paths = admission.capacity(0)?;
    let (bounds, storage) = (admission.bounds(), admission.budget());
    let values = RefCell::new(admission);
    let mut site = ClockReferencePaths {
        types,
        path,
        entered: OpenDeclarations::default(),
        paths,
        values: &values,
    };
    match fold_stored(&mut site, (value_type, None), bounds, storage) {
        Ok(result) => result.ok()?,
        Err(error) => {
            values.borrow_mut().stopped.get_or_insert(error);
            return None;
        }
    }
    Some(site.paths)
}

struct ClockReferencePaths<'t, 'a, 'b, 'v> {
    types: &'t TypeEnvironment,
    path: Vec<u32>,
    entered: OpenDeclarations<'t>,
    paths: Vec<Vec<u32>>,
    values: &'a RefCell<&'b mut values::Values<'v>>,
}

impl ClockReferencePaths<'_, '_, '_, '_> {
    fn poll(&self) -> Option<()> {
        self.values.borrow_mut().poll()
    }
    fn push<T>(&self, list: &mut Vec<T>, ready: T) -> Option<()> {
        self.values.borrow_mut().push(list, ready)
    }
    fn capacity<T>(&self, len: usize) -> Option<Vec<T>> {
        self.values.borrow_mut().capacity(len)
    }
    fn is_clock(&self, target: &filament_exact::EffectiveId) -> Option<bool> {
        self.values.borrow_mut().is_clock_type(target)
    }
    fn open(&self, key: &NodeKey) -> Option<bool> {
        self.entered.contains(key, &mut self.values.borrow_mut())
    }
}

impl<'t> Fold for ClockReferencePaths<'t, '_, '_, '_> {
    type Node = (&'t ValueType, Option<u32>);
    type Frame = (Option<u32>, bool);
    type Out = ();
    type Err = NoDomain;
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn enter(
        &mut self,
        (value_type, index): Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, ()>, NoDomain> {
        self.poll().ok_or(NoDomain)?;
        if let Some(index) = index {
            self.values
                .borrow_mut()
                .push(&mut self.path, index)
                .ok_or(NoDomain)?;
        }
        let clock = match value_type {
            ValueType::ClockReference => true,
            ValueType::Reference(target) => self.is_clock(target).ok_or(NoDomain)?,
            _ => false,
        };
        if clock {
            let mut path = self.capacity(self.path.len()).ok_or(NoDomain)?;
            for at in &self.path {
                self.push(&mut path, *at).ok_or(NoDomain)?;
            }
            self.values
                .borrow_mut()
                .push(&mut self.paths, path)
                .ok_or(NoDomain)?;
        }
        let mut composite = false;
        let mut children = self.capacity(0).ok_or(NoDomain)?;
        match value_type {
            ValueType::Option(payload) => self
                .push(&mut children, payload.payload())
                .ok_or(NoDomain)?,
            ValueType::Collection(collection) => self
                .push(&mut children, collection.element())
                .ok_or(NoDomain)?,
            ValueType::Map(map) => self.push(&mut children, map.values()).ok_or(NoDomain)?,
            ValueType::Composite(key) if !self.open(key).ok_or(NoDomain)? => {
                self.entered
                    .enter(key, &mut self.values.borrow_mut())
                    .ok_or(NoDomain)?;
                composite = true;
                let descriptor = self
                    .values
                    .borrow_mut()
                    .composite(self.types, key)
                    .ok_or(NoDomain)?;
                match descriptor.map(CompositeDeclaration::shape) {
                    Some(CompositeShape::Record(fields)) => {
                        for field in fields {
                            self.push(&mut children, field.value_type())
                                .ok_or(NoDomain)?;
                        }
                    }
                    Some(CompositeShape::Tuple(positions)) => {
                        for position in positions {
                            self.push(&mut children, position).ok_or(NoDomain)?;
                        }
                    }
                    Some(CompositeShape::Union(members)) => {
                        for member in members {
                            for position in member.positions() {
                                self.push(&mut children, position).ok_or(NoDomain)?;
                            }
                        }
                    }
                    None => {}
                }
            }
            _ => {}
        }
        for (at, child) in children.into_iter().enumerate() {
            let Ok(at) = u32::try_from(at) else { break };
            kids.try_push((child, Some(at))).map_err(|_| NoDomain)?;
        }
        Ok(Entered::Open((index, composite)))
    }
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn exit(&mut self, (index, composite): Self::Frame, _: &mut [()]) -> Result<(), NoDomain> {
        self.poll().ok_or(NoDomain)?;
        if composite {
            self.entered.leave();
        }
        if index.is_some() {
            self.path.pop();
        }
        Ok(())
    }
}

/// Whether this module can enumerate `value_type`: `Boolean`, `Int[..]`,
/// `Option<T>`, `Reference<T>` and a sequence with a declared maximum over
/// one of them. Every other type is an unbounded domain (FR-120 "Bounds").
pub(crate) fn enumerable(value_type: &ValueType) -> bool {
    let mut value_type = value_type;
    loop {
        value_type = match value_type {
            ValueType::Boolean | ValueType::Int(_) | ValueType::Reference(_) => return true,
            ValueType::Text(_) => return true,
            ValueType::Option(payload) => payload,
            ValueType::Collection(collection) => {
                if collection.kind() != CollectionKind::Sequence || collection.bound().is_none() {
                    return false;
                }
                collection.element()
            }
            ValueType::Integer
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Quantity(_)
            | ValueType::BoundedQuantity(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Map(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Enum(_)
            | ValueType::Composite(_)
            | ValueType::ClockReference
            | ValueType::Population(_) => return false,
        };
    }
}

/// The finite space of a template's attempt type (ADR-027 ST-11): a type FR-120
/// enumerates, an enum, a record with optional fields, or a record or tuple of
/// such, indexed in declaration order with the last field moving fastest and
/// an absent optional field first.
pub(super) enum Space {
    Plain(Domain),
    Enum(Vec<Value>),
    Composite {
        declaration: NodeKey,
        fields: Vec<(bool, Space)>,
        /// The slot indices, most significant first.
        order: Vec<usize>,
        selectors: Option<Vec<PathStep>>,
    },
    /// A union: its members in declaration order, each with the spaces of
    /// its payload positions.
    Union(Vec<(UnionMember, Vec<Space>)>),
}

impl Space {
    /// The space of `value_type`; `None` for a type with no finite space
    /// here (a recursive record, or a field FR-120 does not enumerate).
    #[implements("FR-120-AC-22", "FR-120-AC-23", "FR-120-AC-25")]
    fn of(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        Self::of_with_clock_references(value_type, objects, &[], types, orders, ctx)
    }

    fn of_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        let references = ReferenceDomains::plain(objects, clock_references, ctx);
        Self::of_references(value_type, &references, types, orders)
    }

    #[implements("FR-120-AC-22", "FR-120-AC-23", "FR-120-AC-25", "FR-226-AC-9")]
    fn of_references(
        value_type: &ValueType,
        references: &ReferenceDomains<'_>,
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        let mut builder = Builder::new(references, types, orders);
        let space = match references.fold(&mut builder, Want::Space(value_type)) {
            Some(Built::Space(space)) => Some(space),
            Some(Built::Domain(_)) | None => None,
        };
        references.finish(space)
    }

    /// The value at `index`; `Ok(None)` past the end.
    fn nth(
        &self,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Value>, ModelKeyExpansionError> {
        unrank(Ranked::Space(self, index), &mut TextCache::default(), ctx)
    }
}

impl Drop for Space {
    /// Moves the nested domains and spaces out and drops them through
    /// [`Domain`]'s iterative drop, so a space of any depth drops on a small
    /// fixed native stack.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        let mut children = Vec::new();
        take_space_children(self, &mut children);
        drop(children);
    }
}

/// Move the domains and spaces nested directly in `space` onto `out`, each
/// space wrapped as a [`Domain::Space`], leaving `space` without children.
fn take_space_children(space: &mut Space, out: &mut Vec<Domain>) {
    match space {
        Space::Plain(domain) => out.push(std::mem::replace(domain, Domain::Boolean)),
        Space::Enum(_) => {}
        Space::Composite { fields, .. } => out.extend(
            fields
                .drain(..)
                .map(|(_, space)| Domain::Space(Box::new(space))),
        ),
        Space::Union(members) => out.extend(
            members
                .drain(..)
                .flat_map(|(_, positions)| positions)
                .map(|space| Domain::Space(Box::new(space))),
        ),
    }
}

/// Move the domains and spaces nested directly in `domain` onto `out`,
/// leaving `domain` without children.
fn take_domain_children(domain: &mut Domain, out: &mut Vec<Domain>) {
    match domain {
        Domain::Attributed { inner, .. }
        | Domain::Option { inner, .. }
        | Domain::Sequence { element: inner, .. }
        | Domain::Combinations { element: inner, .. }
        | Domain::Arrangements { element: inner, .. } => {
            out.push(std::mem::replace(&mut **inner, Domain::Boolean));
        }
        Domain::Space(space) => take_space_children(space, out),
        Domain::Map { keys, values, .. } => {
            out.push(std::mem::replace(&mut **keys, Domain::Boolean));
            out.push(std::mem::replace(&mut **values, Domain::Boolean));
        }
        Domain::Boolean
        | Domain::Binary64
        | Domain::SizeInteger { .. }
        | Domain::Int { .. }
        | Domain::CarriedQuantity(_)
        | Domain::Reference(_)
        | Domain::ClockReference(_)
        | Domain::Text(_)
        | Domain::Listed(_) => {}
    }
}

/// What [`Builder`] is asked for: the domain or the space of a type.
#[derive(Clone, Copy)]
enum Want<'t> {
    Domain(&'t ValueType),
    Space(&'t ValueType),
}

/// A finished [`Want`].
enum Built {
    Domain(Domain),
    Space(Space),
}

/// What an open [`Want`] keeps until its children are built.
enum Building<'t> {
    /// `Domain::Option`; its child is the payload's domain.
    Option(&'t ValueType),
    /// A bounded collection's domain; its child is the element's domain.
    Collection(&'t CollectionType),
    /// A bounded map, with key and value domains in that order.
    Map(&'t MapType),
    /// `Domain::Space`; its child is the enum's or composite's space.
    Space,
    /// `Space::Plain`; its child is the type's domain.
    Plain,
    /// A record or tuple space; one child per member, in member order.
    Composite {
        declaration: &'t NodeKey,
        optional: Vec<bool>,
        selectors: Option<Vec<PathStep>>,
    },
    /// A union space; its children are each member's positions, members in
    /// case order, with the number of positions of each.
    Union(Vec<(UnionMember, usize)>),
}

/// A type with no finite domain or space here; the whole build is `None`.
struct NoDomain;

/// Builds [`Domain`]s and [`Space`]s on the heap stack of [`fold`]. Every
/// failure is `None` for the whole build, so the build is all-or-nothing.
/// `visiting` holds the composite declarations open on the current path: a
/// declaration met again below itself has no finite space.
struct Builder<'a, 'r, 'v> {
    references: &'r ReferenceDomains<'v>,
    types: &'a TypeEnvironment,
    orders: &'a RecordOrders,
    visiting: OpenDeclarations<'a>,
    lowered_action: bool,
}

impl<'a, 'r, 'v> Builder<'a, 'r, 'v> {
    fn new(
        references: &'r ReferenceDomains<'v>,
        types: &'a TypeEnvironment,
        orders: &'a RecordOrders,
    ) -> Self {
        Self {
            references,
            types,
            orders,
            visiting: OpenDeclarations::default(),
            lowered_action: false,
        }
    }

    fn open(&self, declaration: &NodeKey) -> Option<bool> {
        self.visiting
            .contains(declaration, &mut self.references.values.borrow_mut())
    }

    fn push_open(&mut self, declaration: &'a NodeKey) -> Option<()> {
        self.visiting
            .enter(declaration, &mut self.references.values.borrow_mut())
    }

    fn pop_open(&mut self) -> Option<()> {
        self.references.poll()?;
        self.visiting.leave();
        Some(())
    }

    fn boxed<T>(&self, value: T) -> Option<Box<T>> {
        self.references.boxed(value)
    }

    fn domain<'t>(
        &mut self,
        value_type: &'t ValueType,
        kids: &mut Kids<'_, '_, Want<'t>>,
    ) -> Result<Entered<Building<'t>, Built>, NoDomain>
    where
        'a: 't,
    {
        self.references.poll().ok_or(NoDomain)?;
        let leaf = |domain| Ok(Entered::Done(Built::Domain(domain)));
        match value_type {
            ValueType::Boolean => leaf(Domain::Boolean),
            ValueType::Float(float)
                if self.lowered_action && float.width() == IeeeWidth::Binary64 =>
            {
                leaf(Domain::Binary64)
            }
            ValueType::BoundedQuantity(bounds) => leaf(self.references.singleton_quantity(bounds)?),
            ValueType::CarriedQuantity(carried) => leaf(self.carried_quantity(carried)?),
            ValueType::Text(text_type) => leaf(Domain::Text(*text_type)),
            ValueType::Int(interval) => {
                // The size is a count of the declared type, not a value of
                // the subject, so no integer wider than an endpoint is formed:
                // the caller's `integer_bits` must not stop an interval whose
                // endpoints it admits.
                let (lower, distance) = {
                    let mut values = self.references.values.borrow_mut();
                    let distance =
                        if interval.lower().is_negative() && !interval.upper().is_negative() {
                            let below = values.integer_abs(interval.lower()).ok_or(NoDomain)?;
                            let below = values.integer_u64(&below).ok_or(NoDomain)?;
                            let above = values.integer_u64(interval.upper()).ok_or(NoDomain)?;
                            below
                                .zip(above)
                                .and_then(|(below, above)| below.checked_add(above))
                        } else {
                            let difference = values
                                .integer_sub(interval.upper(), interval.lower())
                                .ok_or(NoDomain)?;
                            values.integer_u64(&difference).ok_or(NoDomain)?
                        };
                    let lower = values.integer_copy(interval.lower()).ok_or(NoDomain)?;
                    (lower, distance)
                };
                leaf(Domain::Int {
                    lower,
                    len: distance.map_or(u128::MAX, |distance| u128::from(distance) + 1),
                })
            }
            ValueType::Option(payload) => {
                self.references
                    .storage(std::mem::size_of::<Arc<ValueType>>())
                    .ok_or(NoDomain)?;
                let payload = payload.payload();
                kids.try_push(Want::Domain(payload)).map_err(|_| NoDomain)?;
                Ok(Entered::Open(Building::Option(payload)))
            }
            ValueType::Enum(_) | ValueType::Composite(_) => {
                kids.try_push(Want::Space(value_type))
                    .map_err(|_| NoDomain)?;
                Ok(Entered::Open(Building::Space))
            }
            ValueType::Reference(target) => {
                if self.references.is_clock_type(target).ok_or(NoDomain)? {
                    let mut objects = self
                        .references
                        .capacity(self.references.clocks.len())
                        .ok_or(NoDomain)?;
                    for reference in self.references.clocks {
                        let copied = self
                            .references
                            .values
                            .borrow_mut()
                            .clock_as_object(reference, target)
                            .ok_or(NoDomain)?;
                        self.references.push(&mut objects, copied).ok_or(NoDomain)?;
                    }
                    let cardinality = objects.len();
                    leaf(
                        self.references
                            .wrap(
                                Domain::Reference(objects),
                                self.references.clock_populations,
                                cardinality,
                            )
                            .ok_or(NoDomain)?,
                    )
                } else {
                    let mut objects = self
                        .references
                        .capacity(self.references.objects.len())
                        .ok_or(NoDomain)?;
                    let mut populations = match self.references.populations {
                        Some(_) => Some(
                            self.references
                                .capacity(self.references.objects.len())
                                .ok_or(NoDomain)?,
                        ),
                        None => None,
                    };
                    self.references.poll().ok_or(NoDomain)?;
                    let mut rows = self.references.objects.iter().enumerate();
                    loop {
                        self.references.poll().ok_or(NoDomain)?;
                        let Some((at, object)) = rows.next() else {
                            break;
                        };
                        if !self
                            .references
                            .conforms(self.types, object.object_type(), target)
                            .ok_or(NoDomain)?
                        {
                            continue;
                        }
                        let copied = self
                            .references
                            .values
                            .borrow_mut()
                            .reference_copy(object)
                            .ok_or(NoDomain)?;
                        self.references.push(&mut objects, copied).ok_or(NoDomain)?;
                        if let Some(output) = &mut populations {
                            let population = self
                                .references
                                .populations
                                .and_then(|all| all.get(at))
                                .ok_or(NoDomain)?;
                            self.references.node_copy_room(population).ok_or(NoDomain)?;
                            let ready = population.clone();
                            self.references.push(output, ready).ok_or(NoDomain)?;
                        }
                    }
                    let cardinality = objects.len();
                    leaf(
                        self.references
                            .wrap(
                                Domain::Reference(objects),
                                populations.as_deref(),
                                cardinality,
                            )
                            .ok_or(NoDomain)?,
                    )
                }
            }
            ValueType::ClockReference => {
                let mut clocks = self
                    .references
                    .capacity(self.references.clocks.len())
                    .ok_or(NoDomain)?;
                for clock in self.references.clocks {
                    let copied = self
                        .references
                        .values
                        .borrow_mut()
                        .clock_copy(clock)
                        .ok_or(NoDomain)?;
                    self.references.push(&mut clocks, copied).ok_or(NoDomain)?;
                }
                let cardinality = clocks.len();
                leaf(
                    self.references
                        .wrap(
                            Domain::ClockReference(clocks),
                            self.references.clock_populations,
                            cardinality,
                        )
                        .ok_or(NoDomain)?,
                )
            }
            ValueType::Collection(collection) => {
                collection.bound().ok_or(NoDomain)?;
                kids.try_push(Want::Domain(collection.element()))
                    .map_err(|_| NoDomain)?;
                Ok(Entered::Open(Building::Collection(collection)))
            }
            ValueType::Map(map) if self.lowered_action => {
                // Map keys and values have no distinct canonical PathStep.
                // Do not build a domain which could lend a false path.
                if self.references.populations.is_some()
                    || self.references.clock_populations.is_some()
                {
                    return Err(NoDomain);
                }
                map.bound().ok_or(NoDomain)?;
                kids.try_push(Want::Domain(map.key()))
                    .map_err(|_| NoDomain)?;
                kids.try_push(Want::Domain(map.values()))
                    .map_err(|_| NoDomain)?;
                Ok(Entered::Open(Building::Map(map)))
            }
            _ => Err(NoDomain),
        }
    }

    fn space(
        &mut self,
        value_type: &'a ValueType,
        kids: &mut Kids<'_, '_, Want<'a>>,
    ) -> Result<Entered<Building<'a>, Built>, NoDomain> {
        self.references.poll().ok_or(NoDomain)?;
        match value_type {
            ValueType::Enum(shape) => {
                let mut values = self.references.capacity(0).ok_or(NoDomain)?;
                self.references.poll().ok_or(NoDomain)?;
                let mut variants = shape.variants();
                let mut rank = 0usize;
                loop {
                    self.references.poll().ok_or(NoDomain)?;
                    let Some(variant) = variants.next() else {
                        break;
                    };
                    let admitted_rank = u32::try_from(rank).map_err(|_| NoDomain)?;
                    let ready = self
                        .references
                        .values
                        .borrow_mut()
                        .enum_value(variant, admitted_rank)
                        .ok_or(NoDomain)?;
                    self.references.push(&mut values, ready).ok_or(NoDomain)?;
                    rank = rank.checked_add(1).ok_or(NoDomain)?;
                }
                Ok(Entered::Done(Built::Space(Space::Enum(values))))
            }
            ValueType::Composite(declaration) => {
                if self.open(declaration).ok_or(NoDomain)? {
                    return Err(NoDomain);
                }
                let shape = self
                    .references
                    .composite(self.types, declaration)
                    .ok_or(NoDomain)?
                    .ok_or(NoDomain)?
                    .shape();
                let selectors = match shape {
                    CompositeShape::Record(fields) => {
                        let mut selectors =
                            self.references.capacity(fields.len()).ok_or(NoDomain)?;
                        for field in fields {
                            let ready = self.references.field_step(field.name()).ok_or(NoDomain)?;
                            self.references
                                .push(&mut selectors, ready)
                                .ok_or(NoDomain)?;
                        }
                        Some(selectors)
                    }
                    CompositeShape::Tuple(positions) => {
                        let mut selectors =
                            self.references.capacity(positions.len()).ok_or(NoDomain)?;
                        for at in 0..positions.len() {
                            self.references
                                .push(&mut selectors, PathStep::Index(at))
                                .ok_or(NoDomain)?;
                        }
                        Some(selectors)
                    }
                    CompositeShape::Union(_) => None,
                };
                let mut members = self
                    .references
                    .capacity(match shape {
                        CompositeShape::Record(fields) => fields.len(),
                        CompositeShape::Tuple(positions) => positions.len(),
                        CompositeShape::Union(_) => 0,
                    })
                    .ok_or(NoDomain)?;
                match shape {
                    CompositeShape::Record(fields) => {
                        for field in fields {
                            let ready =
                                (field.presence() == Presence::Optional, field.value_type());
                            self.references.push(&mut members, ready).ok_or(NoDomain)?;
                        }
                    }
                    CompositeShape::Tuple(positions) => {
                        for position in positions {
                            self.references
                                .push(&mut members, (false, position))
                                .ok_or(NoDomain)?;
                        }
                    }
                    CompositeShape::Union(declared) => {
                        let mut order = self.references.capacity(declared.len()).ok_or(NoDomain)?;
                        for member in declared {
                            self.references.push(&mut order, member).ok_or(NoDomain)?;
                        }
                        for position in 1..order.len() {
                            let mut at = position;
                            while at > 0
                                && self
                                    .references
                                    .text_order(order[at - 1].identifier(), order[at].identifier())
                                    .ok_or(NoDomain)?
                                    .is_gt()
                            {
                                self.references.poll().ok_or(NoDomain)?;
                                order.swap(at - 1, at);
                                at -= 1;
                            }
                        }
                        let mut selected = self.references.capacity(order.len()).ok_or(NoDomain)?;
                        for member in order {
                            let member_value = self
                                .references
                                .values
                                .borrow_mut()
                                .union_member_copy(member.member().ok_or(NoDomain)?)
                                .ok_or(NoDomain)?;
                            self.references
                                .push(&mut selected, (member_value, member.positions().len()))
                                .ok_or(NoDomain)?;
                            for position in member.positions() {
                                kids.try_push(Want::Space(position)).map_err(|_| NoDomain)?;
                            }
                        }
                        self.push_open(declaration).ok_or(NoDomain)?;
                        return Ok(Entered::Open(Building::Union(selected)));
                    }
                }
                self.push_open(declaration).ok_or(NoDomain)?;
                let mut optional = self.references.capacity(members.len()).ok_or(NoDomain)?;
                for (is_optional, member) in members {
                    self.references
                        .push(&mut optional, is_optional)
                        .ok_or(NoDomain)?;
                    kids.try_push(Want::Space(member)).map_err(|_| NoDomain)?;
                }
                Ok(Entered::Open(Building::Composite {
                    declaration,
                    optional,
                    selectors,
                }))
            }
            _ => {
                kids.try_push(Want::Domain(value_type))
                    .map_err(|_| NoDomain)?;
                Ok(Entered::Open(Building::Plain))
            }
        }
    }
}

impl<'a, 'r, 'v> Fold for Builder<'a, 'r, 'v> {
    type Node = Want<'a>;
    type Frame = Building<'a>;
    type Out = Built;
    type Err = NoDomain;
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn enter(
        &mut self,
        want: Want<'a>,
        kids: &mut Kids<'_, '_, Want<'a>>,
    ) -> Result<Entered<Building<'a>, Built>, NoDomain> {
        match want {
            Want::Domain(value_type) => self.domain(value_type, kids),
            Want::Space(value_type) => self.space(value_type, kids),
        }
    }
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn exit(&mut self, building: Building<'a>, kids: &mut [Built]) -> Result<Built, NoDomain> {
        let first = |kids: &mut [Built]| kids.first_mut().map(take_built).ok_or(NoDomain);
        Ok(match building {
            Building::Option(payload) => {
                let inner = built_domain(&mut first(kids)?)?;
                let payload_type = self
                    .references
                    .values
                    .borrow_mut()
                    .copied_type(payload)
                    .ok_or(NoDomain)?;
                Built::Domain(Domain::Option {
                    payload_type: Arc::new(payload_type),
                    inner: self.boxed(inner).ok_or(NoDomain)?,
                })
            }
            Building::Collection(collection) => {
                let element = self
                    .boxed(built_domain(&mut first(kids)?)?)
                    .ok_or(NoDomain)?;
                let bound = collection.bound().ok_or(NoDomain)?;
                let collection = Box::new(
                    self.references
                        .values
                        .borrow_mut()
                        .copied_collection(collection)
                        .ok_or(NoDomain)?,
                );
                let (min, max) = (bound.minimum(), bound.maximum());
                Built::Domain(match collection.kind() {
                    CollectionKind::Sequence => Domain::Sequence {
                        collection,
                        element,
                        min,
                        max,
                    },
                    CollectionKind::Set | CollectionKind::Bag => Domain::Combinations {
                        repeat: collection.kind() == CollectionKind::Bag,
                        collection,
                        element,
                        min,
                        max,
                    },
                    CollectionKind::OrderedSet => Domain::Arrangements {
                        collection,
                        element,
                        min,
                        max,
                    },
                })
            }
            Building::Map(map) => {
                let [keys, values] = kids else {
                    return Err(NoDomain);
                };
                let keys = self
                    .boxed(built_domain(&mut take_built(keys))?)
                    .ok_or(NoDomain)?;
                let values = self
                    .boxed(built_domain(&mut take_built(values))?)
                    .ok_or(NoDomain)?;
                let map = self
                    .references
                    .values
                    .borrow_mut()
                    .copied_map(map)
                    .ok_or(NoDomain)?;
                Built::Domain(Domain::Map {
                    map: self.boxed(map).ok_or(NoDomain)?,
                    keys,
                    values,
                })
            }
            Building::Space => Built::Domain(Domain::Space(
                self.boxed(built_space(&mut first(kids)?)?)
                    .ok_or(NoDomain)?,
            )),
            Building::Plain => Built::Space(Space::Plain(built_domain(&mut first(kids)?)?)),
            Building::Composite {
                declaration,
                optional,
                selectors,
            } => {
                self.pop_open().ok_or(NoDomain)?;
                let mut fields = self.references.capacity(optional.len()).ok_or(NoDomain)?;
                for (optional, kid) in optional.into_iter().zip(kids.iter_mut()) {
                    let space = built_space(kid)?;
                    self.references
                        .push(&mut fields, (optional, space))
                        .ok_or(NoDomain)?;
                }
                let order = {
                    self.references.poll().ok_or(NoDomain)?;
                    let chosen = self
                        .orders
                        .get(declaration)
                        .filter(|order| order.len() == fields.len());
                    let mut result = self.references.capacity(fields.len()).ok_or(NoDomain)?;
                    if let Some(order) = chosen {
                        for at in order {
                            self.references.push(&mut result, *at).ok_or(NoDomain)?;
                        }
                    } else {
                        for at in 0..fields.len() {
                            self.references.push(&mut result, at).ok_or(NoDomain)?;
                        }
                    }
                    result
                };
                self.references
                    .node_copy_room(declaration)
                    .ok_or(NoDomain)?;
                Built::Space(Space::Composite {
                    declaration: declaration.clone(),
                    fields,
                    order,
                    selectors,
                })
            }
            Building::Union(members) => {
                self.pop_open().ok_or(NoDomain)?;
                let mut children = kids.iter_mut();
                let mut spaces = self.references.capacity(members.len()).ok_or(NoDomain)?;
                for (member, count) in members {
                    let mut positions = self.references.capacity(count).ok_or(NoDomain)?;
                    for kid in children.by_ref().take(count) {
                        let space = built_space(kid)?;
                        self.references
                            .push(&mut positions, space)
                            .ok_or(NoDomain)?;
                    }
                    self.references
                        .push(&mut spaces, (member, positions))
                        .ok_or(NoDomain)?;
                }
                Built::Space(Space::Union(spaces))
            }
        })
    }
}

fn take_built(kid: &mut Built) -> Built {
    std::mem::replace(kid, Built::Domain(Domain::Boolean))
}

fn built_domain(kid: &mut Built) -> Result<Domain, NoDomain> {
    match take_built(kid) {
        Built::Domain(domain) => Ok(domain),
        Built::Space(_) => Err(NoDomain),
    }
}

fn built_space(kid: &mut Built) -> Result<Space, NoDomain> {
    match take_built(kid) {
        Built::Space(space) => Ok(space),
        Built::Domain(_) => Err(NoDomain),
    }
}

/// What [`count`] counts: a domain or a space.
#[derive(Clone, Copy)]
enum Counted<'d> {
    Domain(&'d Domain),
    Space(&'d Space),
}

/// What an open [`Counted`] keeps until its children are counted.
enum Counting {
    /// The count of the one child.
    Same,
    /// An option: the payload's count plus the absent value.
    Option,
    /// A sequence of `min..=max` elements.
    Sequence {
        min: u64,
        max: u64,
    },
    /// A set or bag of `min..=max` elements.
    Combinations {
        min: u64,
        max: u64,
        repeat: bool,
    },
    /// An ordered set of `min..=max` distinct elements.
    Arrangements {
        min: u64,
        max: u64,
    },
    Map(u64, u64),
    /// A union: the number of positions of each member, in order.
    Union(Vec<usize>),
    /// A record or tuple: whether each field, in order, is optional.
    Composite(Vec<bool>),
}

/// Counts domains and spaces on the heap stack of the original Fold.
struct Counter<'c, 'd, 'o, 'a, 'b, 'v> {
    cache: &'c mut TextCache,
    counts: &'c mut Counts,
    origins: &'o mut ChoiceOrigins<'a, 'b, 'v>,
    counted: PhantomData<Counted<'d>>,
}

/// The count of each domain and space already counted, by borrowed identity.
type Counts = std::collections::HashMap<(bool, usize), u128>;

impl Counted<'_> {
    fn key(self) -> (bool, usize) {
        match self {
            Self::Domain(domain) => (false, std::ptr::from_ref(domain).addr()),
            Self::Space(space) => (true, std::ptr::from_ref(space).addr()),
        }
    }
}

impl Counter<'_, '_, '_, '_, '_, '_> {
    fn remember(&mut self, key: (bool, usize), count: u128) -> Result<u128, NoDomain> {
        value_poll(self.origins).ok_or(NoDomain)?;
        if let Some(held) = self.counts.get_mut(&key) {
            *held = count;
            return Ok(count);
        }
        // The key and count own no buffers; each map entry is admitted as one
        // fixed-size unit before it is inserted.
        self.origins
            .values
            .borrow_mut()
            .storage(256)
            .ok_or(NoDomain)?;
        self.counts.insert(key, count);
        Ok(count)
    }
}

impl<'d> Fold for Counter<'_, 'd, '_, '_, '_, '_> {
    type Node = Counted<'d>;
    type Frame = ((bool, usize), Counting);
    type Out = u128;
    type Err = NoDomain;

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn enter(
        &mut self,
        counted: Counted<'d>,
        kids: &mut Kids<'_, '_, Counted<'d>>,
    ) -> Result<Entered<Self::Frame, u128>, NoDomain> {
        value_poll(self.origins).ok_or(NoDomain)?;
        let key = counted.key();
        if let Some(count) = self.counts.get(&key) {
            return Ok(Entered::Done(*count));
        }
        let counting = match counted {
            Counted::Domain(domain) => match domain {
                Domain::Attributed { inner, .. } => {
                    kids.try_push(Counted::Domain(inner))
                        .map_err(|_| NoDomain)?;
                    Counting::Same
                }
                Domain::Space(space) => {
                    kids.try_push(Counted::Space(space)).map_err(|_| NoDomain)?;
                    Counting::Same
                }
                Domain::Option { inner, .. } => {
                    kids.try_push(Counted::Domain(inner))
                        .map_err(|_| NoDomain)?;
                    Counting::Option
                }
                Domain::Sequence {
                    element, min, max, ..
                } => {
                    kids.try_push(Counted::Domain(element))
                        .map_err(|_| NoDomain)?;
                    Counting::Sequence {
                        min: *min,
                        max: *max,
                    }
                }
                Domain::Combinations {
                    element,
                    min,
                    max,
                    repeat,
                    ..
                } => {
                    kids.try_push(Counted::Domain(element))
                        .map_err(|_| NoDomain)?;
                    Counting::Combinations {
                        min: *min,
                        max: *max,
                        repeat: *repeat,
                    }
                }
                Domain::Arrangements {
                    element, min, max, ..
                } => {
                    kids.try_push(Counted::Domain(element))
                        .map_err(|_| NoDomain)?;
                    Counting::Arrangements {
                        min: *min,
                        max: *max,
                    }
                }
                Domain::Map { map, keys, values } => {
                    kids.try_push(Counted::Domain(keys)).map_err(|_| NoDomain)?;
                    kids.try_push(Counted::Domain(values))
                        .map_err(|_| NoDomain)?;
                    let bound = map.bound().ok_or(NoDomain)?;
                    Counting::Map(bound.minimum(), bound.maximum())
                }
                leaf => {
                    let count = match leaf {
                        Domain::Boolean => 2,
                        Domain::Binary64 => 1u128 << 64,
                        Domain::SizeInteger { bits } => (1_u128 << (u32::from(*bits) + 1)) - 1,
                        Domain::Int { len, .. } => *len,
                        Domain::CarriedQuantity(domain) => domain.len(self.origins)?,
                        Domain::Reference(objects) => objects.len() as u128,
                        Domain::ClockReference(references) => references.len() as u128,
                        Domain::Listed(values) => values.len() as u128,
                        Domain::Text(text_type) => {
                            let count = text_domain_count_selected(
                                text_type,
                                self.cache,
                                &mut *self.origins,
                            )
                            .ok_or(NoDomain)?;
                            self.origins
                                .values
                                .borrow_mut()
                                .count_u128(&count)
                                .ok_or(NoDomain)?
                        }
                        Domain::Attributed { .. }
                        | Domain::Space(_)
                        | Domain::Option { .. }
                        | Domain::Sequence { .. }
                        | Domain::Combinations { .. }
                        | Domain::Arrangements { .. }
                        | Domain::Map { .. } => unreachable!("non-leaves handled above"),
                    };
                    return self.remember(key, count).map(Entered::Done);
                }
            },
            Counted::Space(space) => match space {
                Space::Plain(domain) => {
                    kids.try_push(Counted::Domain(domain))
                        .map_err(|_| NoDomain)?;
                    Counting::Same
                }
                Space::Enum(values) => {
                    return self.remember(key, values.len() as u128).map(Entered::Done)
                }
                Space::Union(members) => {
                    let mut lengths =
                        value_capacity(self.origins, members.len()).ok_or(NoDomain)?;
                    value_poll(self.origins).ok_or(NoDomain)?;
                    for (_, positions) in members {
                        value_poll(self.origins).ok_or(NoDomain)?;
                        for space in positions {
                            value_poll(self.origins).ok_or(NoDomain)?;
                            kids.try_push(Counted::Space(space)).map_err(|_| NoDomain)?;
                        }
                        value_push(self.origins, &mut lengths, positions.len()).ok_or(NoDomain)?;
                    }
                    Counting::Union(lengths)
                }
                Space::Composite { fields, .. } => {
                    let mut optional =
                        value_capacity(self.origins, fields.len()).ok_or(NoDomain)?;
                    value_poll(self.origins).ok_or(NoDomain)?;
                    for (present, space) in fields {
                        value_poll(self.origins).ok_or(NoDomain)?;
                        kids.try_push(Counted::Space(space)).map_err(|_| NoDomain)?;
                        value_push(self.origins, &mut optional, *present).ok_or(NoDomain)?;
                    }
                    Counting::Composite(optional)
                }
            },
        };
        Ok(Entered::Open((key, counting)))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn exit(&mut self, (key, counting): Self::Frame, kids: &mut [u128]) -> Result<u128, NoDomain> {
        value_poll(self.origins).ok_or(NoDomain)?;
        let first = kids.first().copied().unwrap_or(0);
        let count = match counting {
            Counting::Same => first,
            Counting::Option => first.saturating_add(1),
            Counting::Sequence { min, max } => {
                let mut total = 0u128;
                for length in min..=max {
                    value_poll(self.origins).ok_or(NoDomain)?;
                    total = total.saturating_add(
                        power_selected(first, length, self.origins).ok_or(NoDomain)?,
                    );
                }
                total
            }
            Counting::Combinations { min, max, repeat } => {
                let mut total = 0u128;
                for count in min..=max {
                    value_poll(self.origins).ok_or(NoDomain)?;
                    total = total.saturating_add(
                        combinations_selected(first, u128::from(count), repeat, self.origins)
                            .ok_or(NoDomain)?,
                    );
                }
                total
            }
            Counting::Arrangements { min, max } => {
                let mut total = 0u128;
                for length in min..=max {
                    value_poll(self.origins).ok_or(NoDomain)?;
                    total = total.saturating_add(
                        arrangements_selected(first, u128::from(length), self.origins)
                            .ok_or(NoDomain)?,
                    );
                }
                total
            }
            Counting::Map(min, max) => {
                let values = kids.get(1).copied().ok_or(NoDomain)?;
                lowered::map_entries_size(first, values, min, max, self.origins).ok_or(NoDomain)?
            }
            Counting::Union(members) => {
                let mut total = 0u128;
                let mut kids = kids.iter();
                for positions in members {
                    value_poll(self.origins).ok_or(NoDomain)?;
                    let mut product = 1u128;
                    for count in kids.by_ref().take(positions) {
                        value_poll(self.origins).ok_or(NoDomain)?;
                        product = product.saturating_mul(*count);
                    }
                    total = total.saturating_add(product);
                }
                total
            }
            Counting::Composite(optional) => {
                let mut total = 1u128;
                for (optional, count) in optional.iter().zip(kids.iter()) {
                    value_poll(self.origins).ok_or(NoDomain)?;
                    total = total.saturating_mul(count.saturating_add(u128::from(*optional)));
                }
                total
            }
        };
        self.remember(key, count)
    }
}

/// How many values `counted` holds, saturating at `u128::MAX`.
fn count(
    counted: Counted<'_>,
    cache: &mut TextCache,
    ctx: &EvalContext<'_>,
) -> Result<u128, ModelKeyExpansionError> {
    count_with(counted, cache, &mut Counts::new(), ctx)
}

fn count_with(
    counted: Counted<'_>,
    cache: &mut TextCache,
    counts: &mut Counts,
    ctx: &EvalContext<'_>,
) -> Result<u128, ModelKeyExpansionError> {
    chosen(choosing(ctx, false, |origins| {
        count_selected(counted, cache, counts, origins)
    }))
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn count_selected(
    counted: Counted<'_>,
    cache: &mut TextCache,
    counts: &mut Counts,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<u128> {
    let values = origins.values;
    let mut counter = Counter {
        cache,
        counts,
        origins,
        counted: PhantomData,
    };
    fold_values(&mut counter, counted, values)
}

/// A domain or a space, and the index of the value [`unrank`] is asked for.
#[derive(Clone, Copy)]
enum Ranked<'d> {
    Domain(&'d Domain, u128),
    Space(&'d Space, u128),
}

/// What an open [`Ranked`] keeps until its children's values are built.
enum Ranking<'d> {
    /// The value of the one child.
    Same,
    /// A present option of this payload type.
    Option(&'d ValueType),
    /// A collection of this type, one child per element in order.
    Collection(&'d CollectionType),
    /// A map with interleaved key/value children in entry order.
    Map(&'d MapType),
    /// A union value of this member, one child per position in order.
    Union(&'d UnionMember),
    /// A record or tuple of this declaration; for each slot in slot order,
    /// whether it is present (and so has the next child).
    Composite {
        declaration: &'d NodeKey,
        present: Vec<bool>,
    },
}

/// A value past the end of a domain or space; the whole unranking is `None`.
struct PastEnd;

/// Borrowed selector data carried by the original iterative work item. Owned
/// PathSteps are admitted/copied only when this actual child is entered.
#[derive(Clone, Copy)]
enum RankStep<'d> {
    Borrowed(&'d PathStep),
    Index(usize),
    Option,
}
#[derive(Clone, Copy)]
struct RankPath<'d> {
    step: Option<RankStep<'d>>,
    option: bool,
}
impl RankPath<'_> {
    fn none() -> Self {
        Self {
            step: None,
            option: false,
        }
    }
    fn index(index: usize) -> Self {
        Self {
            step: Some(RankStep::Index(index)),
            option: false,
        }
    }
    fn option() -> Self {
        Self {
            step: Some(RankStep::Option),
            option: false,
        }
    }
}

/// Unranks values of domains and spaces on the heap stack of [`fold`]. Every
/// failure is `None` for the whole value. The child indices of a node are
/// computed from the node's index and the children's counts alone, before
/// any child is unranked.
struct Unranker<'c, 'd, 'o, 'a, 'b, 'v> {
    cache: &'c mut TextCache,
    /// The counts of the nodes below the root, all borrowed for `'d`.
    counts: Counts,
    ranked: PhantomData<Ranked<'d>>,
    origins: &'o mut ChoiceOrigins<'a, 'b, 'v>,
}

impl<'d> Unranker<'_, 'd, '_, '_, '_, '_> {
    fn counted(&mut self, counted: Counted<'d>) -> Result<u128, PastEnd> {
        count_selected(counted, self.cache, &mut self.counts, &mut *self.origins).ok_or(PastEnd)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn enter_path(&mut self, path: RankPath<'d>) -> Result<usize, PastEnd> {
        if !self.origins.collect {
            return Ok(0);
        }
        let origins = &mut *self.origins;
        let mut pushed = 0;
        if let Some(step) = path.step {
            value_poll(origins).ok_or(PastEnd)?;
            let mut values = origins.values.borrow_mut();
            let step = match step {
                RankStep::Borrowed(step) => copy_origin_step(step, &mut values).ok_or(PastEnd)?,
                RankStep::Index(index) => PathStep::Index(index),
                RankStep::Option => PathStep::OptionValue,
            };
            values.push(&mut origins.path, step).ok_or(PastEnd)?;
            pushed += 1;
        }
        if path.option {
            value_poll(origins).ok_or(PastEnd)?;
            origins
                .values
                .borrow_mut()
                .push(&mut origins.path, PathStep::OptionValue)
                .ok_or(PastEnd)?;
            pushed += 1;
        }
        Ok(pushed)
    }

    fn leave_path(&mut self, pushed: usize) {
        for _ in 0..pushed {
            self.origins.path.pop();
        }
    }

    fn domain(
        &mut self,
        domain: &'d Domain,
        index: u128,
        kids: &mut Kids<'_, '_, (Ranked<'d>, RankPath<'d>)>,
    ) -> Result<Entered<Ranking<'d>, Value>, PastEnd> {
        let leaf = |value: Option<Value>| value.map(Entered::Done).ok_or(PastEnd);
        let index_usize = || usize::try_from(index).map_err(|_| PastEnd);
        value_poll(self.origins).ok_or(PastEnd)?;
        match domain {
            Domain::Attributed { inner, populations } => {
                self.origins
                    .reference(populations.get(index_usize()?).ok_or(PastEnd)?)
                    .ok_or(PastEnd)?;
                kids.try_push((Ranked::Domain(inner, index), RankPath::none()))
                    .map_err(|_| PastEnd)?;
                Ok(Entered::Open(Ranking::Same))
            }
            Domain::Boolean => leaf(match index {
                0 => Some(Value::Boolean(false)),
                1 => Some(Value::Boolean(true)),
                _ => None,
            }),
            Domain::Binary64 => leaf(
                u64::try_from(index)
                    .ok()
                    .map(IeeeValue::binary64)
                    .map(Value::Float),
            ),
            Domain::SizeInteger { bits } => {
                let value =
                    size_integer_nth_selected(*bits, index, &mut self.origins.values.borrow_mut());
                leaf(value)
            }
            Domain::Int { lower, len } => {
                if index >= *len {
                    return Err(PastEnd);
                }
                let offset = u64::try_from(index).map_err(|_| PastEnd)?;
                leaf(Some(Value::Integer(
                    value_integer_add(self.origins, lower, &Integer::from(offset))
                        .ok_or(PastEnd)?,
                )))
            }
            Domain::CarriedQuantity(domain) => leaf(domain.nth(index, self.origins)),
            Domain::Option {
                payload_type,
                inner,
            } => match index.checked_sub(1) {
                None => {
                    let none = self
                        .origins
                        .values
                        .borrow_mut()
                        .option_value(payload_type, None);
                    leaf(none)
                }
                Some(payload) => {
                    kids.try_push((Ranked::Domain(inner, payload), RankPath::option()))
                        .map_err(|_| PastEnd)?;
                    Ok(Entered::Open(Ranking::Option(payload_type)))
                }
            },
            Domain::Reference(objects) => {
                let original = objects.get(index_usize()?).ok_or(PastEnd)?;
                let copied = self.origins.values.borrow_mut().reference_copy(original);
                leaf(copied.map(Value::Reference))
            }
            Domain::ClockReference(references) => {
                let original = references.get(index_usize()?).ok_or(PastEnd)?;
                let copied = self.origins.values.borrow_mut().clock_copy(original);
                leaf(copied.map(Value::ClockReference))
            }
            Domain::Listed(values) => leaf(value_copy(
                self.origins,
                values.get(index_usize()?).ok_or(PastEnd)?,
            )),
            Domain::Space(space) => {
                kids.try_push((Ranked::Space(space, index), RankPath::none()))
                    .map_err(|_| PastEnd)?;
                Ok(Entered::Open(Ranking::Same))
            }
            Domain::Map { map, keys, values } => self.map(map, keys, values, index, kids),
            Domain::Sequence {
                collection,
                element,
                min,
                max,
            } => {
                let base = self.counted(Counted::Domain(element))?;
                let mut remaining = index;
                for length in *min..=*max {
                    value_poll(self.origins).ok_or(PastEnd)?;
                    let count = power_selected(base, length, self.origins).ok_or(PastEnd)?;
                    if remaining < count {
                        let mut digits = value_capacity(
                            self.origins,
                            usize::try_from(length).map_err(|_| PastEnd)?,
                        )
                        .ok_or(PastEnd)?;
                        for _ in 0..length {
                            value_poll(self.origins).ok_or(PastEnd)?;
                            value_push(self.origins, &mut digits, remaining % base)
                                .ok_or(PastEnd)?;
                            remaining /= base;
                        }
                        value_poll(self.origins).ok_or(PastEnd)?;
                        digits.reverse();
                        for (position, digit) in digits.into_iter().enumerate() {
                            value_poll(self.origins).ok_or(PastEnd)?;
                            kids.try_push((
                                Ranked::Domain(element, digit),
                                RankPath::index(position),
                            ))
                            .map_err(|_| PastEnd)?;
                        }
                        return Ok(Entered::Open(Ranking::Collection(collection)));
                    }
                    remaining -= count;
                }
                Err(PastEnd)
            }
            Domain::Combinations {
                collection,
                element,
                min,
                max,
                repeat,
            } => {
                let base = self.counted(Counted::Domain(element))?;
                let mut remaining = index;
                for count in *min..=*max {
                    value_poll(self.origins).ok_or(PastEnd)?;
                    let count = u128::from(count);
                    let total =
                        combinations_selected(base, count, *repeat, self.origins).ok_or(PastEnd)?;
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    // Unrank the ascending index combination: each position
                    // takes the least index whose completions cover
                    // `remaining`.
                    let mut indices =
                        value_capacity(self.origins, usize::try_from(count).map_err(|_| PastEnd)?)
                            .ok_or(PastEnd)?;
                    let mut least = 0u128;
                    for position in 0..count {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        let left = count - position - 1;
                        let mut candidate = least;
                        loop {
                            value_poll(self.origins).ok_or(PastEnd)?;
                            if candidate >= base {
                                return Err(PastEnd);
                            }
                            let after = if *repeat { candidate } else { candidate + 1 };
                            let completions =
                                combinations_selected(base - after, left, *repeat, self.origins)
                                    .ok_or(PastEnd)?;
                            if remaining < completions {
                                break;
                            }
                            remaining -= completions;
                            candidate += 1;
                        }
                        value_push(self.origins, &mut indices, candidate).ok_or(PastEnd)?;
                        least = if *repeat { candidate } else { candidate + 1 };
                    }
                    for (position, digit) in indices.into_iter().enumerate() {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        kids.try_push((Ranked::Domain(element, digit), RankPath::index(position)))
                            .map_err(|_| PastEnd)?;
                    }
                    return Ok(Entered::Open(Ranking::Collection(collection)));
                }
                Err(PastEnd)
            }
            Domain::Arrangements {
                collection,
                element,
                min,
                max,
            } => {
                let base = self.counted(Counted::Domain(element))?;
                let mut remaining = index;
                for length in *min..=*max {
                    value_poll(self.origins).ok_or(PastEnd)?;
                    let length = u128::from(length);
                    let total = arrangements_selected(base, length, self.origins).ok_or(PastEnd)?;
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    // Each position takes the least unused element whose
                    // completions cover `remaining`.
                    let mut used: Vec<u128> =
                        value_capacity(self.origins, usize::try_from(length).map_err(|_| PastEnd)?)
                            .ok_or(PastEnd)?;
                    for position in 0..length {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        let block = arrangements_selected(
                            base - position - 1,
                            length - position - 1,
                            self.origins,
                        )
                        .ok_or(PastEnd)?;
                        // The `rank`-th unused index, counting past the
                        // used ones (kept ascending).
                        let mut digit = remaining / block;
                        remaining %= block;
                        for taken in &used {
                            value_poll(self.origins).ok_or(PastEnd)?;
                            if *taken <= digit {
                                digit += 1;
                            }
                        }
                        {
                            let mut insertion = used.len();
                            while insertion != 0 {
                                value_poll(self.origins).ok_or(PastEnd)?;
                                if used[insertion - 1] <= digit {
                                    break;
                                }
                                insertion -= 1;
                            }
                            value_poll(self.origins).ok_or(PastEnd)?;
                            value_room(self.origins, &mut used, 1).ok_or(PastEnd)?;
                            used.insert(insertion, digit);
                        }
                        kids.try_push((
                            Ranked::Domain(element, digit),
                            RankPath::index(usize::try_from(position).map_err(|_| PastEnd)?),
                        ))
                        .map_err(|_| PastEnd)?;
                    }
                    return Ok(Entered::Open(Ranking::Collection(collection)));
                }
                Err(PastEnd)
            }
            Domain::Text(text_type) => {
                let index = self
                    .origins
                    .values
                    .borrow_mut()
                    .index_integer(index)
                    .ok_or(PastEnd)?;
                let text = text_unrank_selected(text_type, &index, self.cache, &mut *self.origins)
                    .ok_or(PastEnd)?;
                let value = self
                    .origins
                    .values
                    .borrow_mut()
                    .admitted_text(text_type, &text)
                    .ok_or(PastEnd)?;
                leaf(value)
            }
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn space(
        &mut self,
        space: &'d Space,
        index: u128,
        kids: &mut Kids<'_, '_, (Ranked<'d>, RankPath<'d>)>,
    ) -> Result<Entered<Ranking<'d>, Value>, PastEnd> {
        value_poll(self.origins).ok_or(PastEnd)?;
        match space {
            Space::Plain(domain) => {
                kids.try_push((Ranked::Domain(domain, index), RankPath::none()))
                    .map_err(|_| PastEnd)?;
                Ok(Entered::Open(Ranking::Same))
            }
            Space::Enum(values) => value_copy(
                self.origins,
                values
                    .get(usize::try_from(index).map_err(|_| PastEnd)?)
                    .ok_or(PastEnd)?,
            )
            .map(Entered::Done)
            .ok_or(PastEnd),
            Space::Union(members) => {
                let mut remaining = index;
                for (member, positions) in members {
                    value_poll(self.origins).ok_or(PastEnd)?;
                    let mut counts =
                        value_capacity(self.origins, positions.len()).ok_or(PastEnd)?;
                    for space in positions {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        let count = self.counted(Counted::Space(space))?;
                        value_push(self.origins, &mut counts, count).ok_or(PastEnd)?;
                    }
                    let mut total = 1u128;
                    for count in &counts {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        total = total.saturating_mul(*count);
                    }
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    let digits =
                        product_digits_selected(remaining, counts.into_iter(), self.origins)
                            .ok_or(PastEnd)?;
                    for (position, (space, digit)) in positions.iter().zip(digits).enumerate() {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        kids.try_push((Ranked::Space(space, digit), RankPath::index(position)))
                            .map_err(|_| PastEnd)?;
                    }
                    return Ok(Entered::Open(Ranking::Union(member)));
                }
                Err(PastEnd)
            }
            Space::Composite {
                declaration,
                fields,
                order,
                selectors,
            } => {
                if index >= self.counted(Counted::Space(space))? {
                    return Err(PastEnd);
                }
                let mut remaining = index;
                // Per slot: `None` unset, `Some(None)` absent,
                // `Some(Some((space, index)))` present.
                let mut slots: Vec<Option<Option<(&'d Space, u128)>>> =
                    value_capacity(self.origins, fields.len()).ok_or(PastEnd)?;
                value_bulk_resize(self.origins, &mut slots, fields.len(), || None)
                    .ok_or(PastEnd)?;
                for slot in order.iter().rev() {
                    value_poll(self.origins).ok_or(PastEnd)?;
                    let (optional, space) = fields.get(*slot).ok_or(PastEnd)?;
                    let radix = self
                        .counted(Counted::Space(space))?
                        .saturating_add(u128::from(*optional));
                    let digit = remaining.checked_rem(radix).ok_or(PastEnd)?;
                    remaining = remaining.checked_div(radix).ok_or(PastEnd)?;
                    *slots.get_mut(*slot).ok_or(PastEnd)? =
                        Some(match (optional, digit.checked_sub(1)) {
                            (true, None) => None,
                            (true, Some(inner)) => Some((space, inner)),
                            (false, _) => Some((space, digit)),
                        });
                }
                let mut ready_slots = value_capacity(self.origins, slots.len()).ok_or(PastEnd)?;
                for slot in slots {
                    value_poll(self.origins).ok_or(PastEnd)?;
                    value_push(self.origins, &mut ready_slots, slot.ok_or(PastEnd)?)
                        .ok_or(PastEnd)?;
                }
                let mut present = value_capacity(self.origins, ready_slots.len()).ok_or(PastEnd)?;
                for (slot, selected) in ready_slots.into_iter().enumerate() {
                    value_poll(self.origins).ok_or(PastEnd)?;
                    value_push(self.origins, &mut present, selected.is_some()).ok_or(PastEnd)?;
                    if let Some((space, index)) = selected {
                        let path = if self.origins.collect {
                            RankPath {
                                step: Some(RankStep::Borrowed(
                                    selectors
                                        .as_ref()
                                        .and_then(|steps| steps.get(slot))
                                        .ok_or(PastEnd)?,
                                )),
                                option: fields.get(slot).ok_or(PastEnd)?.0,
                            }
                        } else {
                            RankPath::none()
                        };
                        kids.try_push((Ranked::Space(space, index), path))
                            .map_err(|_| PastEnd)?;
                    }
                }
                Ok(Entered::Open(Ranking::Composite {
                    declaration,
                    present,
                }))
            }
        }
    }
}

impl<'d> Fold for Unranker<'_, 'd, '_, '_, '_, '_> {
    type Node = (Ranked<'d>, RankPath<'d>);
    type Frame = (Ranking<'d>, usize);
    type Out = Value;
    type Err = PastEnd;

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn enter(
        &mut self,
        (ranked, path): Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Value>, PastEnd> {
        let pushed = self.enter_path(path)?;
        let entered = match ranked {
            Ranked::Domain(domain, index) => self.domain(domain, index, kids),
            Ranked::Space(space, index) => self.space(space, index, kids),
        };
        match entered {
            Ok(Entered::Open(ranking)) => Ok(Entered::Open((ranking, pushed))),
            Ok(Entered::Done(value)) => {
                self.leave_path(pushed);
                Ok(Entered::Done(value))
            }
            Err(error) => {
                self.leave_path(pushed);
                Err(error)
            }
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn exit(
        &mut self,
        (ranking, pushed): Self::Frame,
        kids: &mut [Value],
    ) -> Result<Value, PastEnd> {
        let result = (|| {
            let child_count = kids.len();
            let mut values = kids
                .iter_mut()
                .map(|kid| std::mem::replace(kid, Value::Boolean(false)));
            Ok(match ranking {
                Ranking::Same => values.next().ok_or(PastEnd)?,
                Ranking::Option(payload_type) => {
                    let payload = values.next().ok_or(PastEnd)?;
                    self.origins
                        .values
                        .borrow_mut()
                        .option_value(payload_type, Some(payload))
                        .ok_or(PastEnd)?
                }
                Ranking::Collection(collection) => {
                    let mut elements = value_capacity(self.origins, child_count).ok_or(PastEnd)?;
                    for value in values {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        value_push(self.origins, &mut elements, value).ok_or(PastEnd)?;
                    }
                    self.origins
                        .values
                        .borrow_mut()
                        .collection_value(collection, elements)
                        .ok_or(PastEnd)?
                }
                Ranking::Map(map) => {
                    let mut entries =
                        value_capacity(self.origins, child_count / 2).ok_or(PastEnd)?;
                    while let Some(key) = values.next() {
                        let value = values.next().ok_or(PastEnd)?;
                        value_push(self.origins, &mut entries, (key, value)).ok_or(PastEnd)?;
                    }
                    self.origins
                        .values
                        .borrow_mut()
                        .map_value(map, entries)
                        .ok_or(PastEnd)?
                }
                Ranking::Union(member) => {
                    let mut payload = value_capacity(self.origins, child_count).ok_or(PastEnd)?;
                    for value in values {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        value_push(self.origins, &mut payload, value).ok_or(PastEnd)?;
                    }
                    self.origins
                        .values
                        .borrow_mut()
                        .union_value(member, payload)
                        .ok_or(PastEnd)?
                }
                Ranking::Composite {
                    declaration,
                    present,
                } => {
                    let mut slots = value_capacity(self.origins, present.len()).ok_or(PastEnd)?;
                    for present in present {
                        value_poll(self.origins).ok_or(PastEnd)?;
                        let ready = if present {
                            FieldValue::Present(values.next().ok_or(PastEnd)?)
                        } else {
                            FieldValue::Absent
                        };
                        value_push(self.origins, &mut slots, ready).ok_or(PastEnd)?;
                    }
                    self.origins
                        .values
                        .borrow_mut()
                        .composite_value(declaration, slots)
                        .ok_or(PastEnd)?
                }
            })
        })();
        self.leave_path(pushed);
        result
    }
}

fn unrank(
    ranked: Ranked<'_>,
    cache: &mut TextCache,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, ModelKeyExpansionError> {
    Ok(choosing(ctx, false, |origins| {
        unrank_selected(ranked, cache, origins)
    })?
    .map(|(value, _)| value))
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn unrank_selected(
    ranked: Ranked<'_>,
    cache: &mut TextCache,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Value> {
    let values = origins.values;
    let mut site = Unranker {
        cache,
        counts: Counts::new(),
        ranked: PhantomData,
        origins,
    };
    fold_values(&mut site, (ranked, RankPath::none()), values)
}

/// Whether `value_type` has a finite FR-120 value domain ([`Domain::of`]).
pub(crate) fn finite(
    value_type: &ValueType,
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<bool, ModelKeyExpansionError> {
    Ok(Domain::of(value_type, &[], types, &RecordOrders::new(), ctx)?.is_some())
}

/// Whether [`composite_values`] and [`Domain`] together enumerate `value_type`:
/// a type FR-120 enumerates, or an enum, record, tuple or union of finite
/// fields (ADR-027 ST-11: the records of a template's attempt type).
pub(crate) fn enumerable_in(
    value_type: &ValueType,
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<bool, ModelKeyExpansionError> {
    match value_type {
        ValueType::Composite(_) | ValueType::Enum(_) => {
            Ok(Space::of(value_type, &[], types, &RecordOrders::new(), ctx)?.is_some())
        }
        other => Ok(enumerable(other)),
    }
}

/// The child-index paths (the classifier's: record field, tuple position,
/// flattened union payload position, each from 0) of the leaves of
/// `value_type` this module cannot enumerate; the type's own path when no
/// leaf is to blame.
///
/// # Errors
///
/// The stop of a walk or a domain construction that exceeded the route's
/// bounds.
pub(crate) fn unenumerable_paths(
    value_type: &ValueType,
    types: &TypeEnvironment,
    ctx: &EvalContext<'_>,
) -> Result<Vec<Vec<u32>>, ModelKeyExpansionError> {
    let mut paths = UnenumerablePaths {
        types,
        ctx,
        admission: values::Values::new(ctx),
        path: Vec::new(),
        visiting: OpenDeclarations::default(),
        found: Vec::new(),
    };
    fold_stored(&mut paths, (value_type, None), ctx.bounds(), ctx.builder())??;
    let mut found = paths.found;
    if found.is_empty() && !enumerable_in(value_type, types, ctx)? {
        found.push(Vec::new());
    }
    Ok(found)
}

/// The pre-order walk of [`unenumerable_paths`] on the heap stack of
/// [`fold`]: a node is a member type and its child index in its composite
/// (none for the root); `path` and `visiting` hold the current path.
struct UnenumerablePaths<'t, 'c> {
    types: &'t TypeEnvironment,
    ctx: &'c EvalContext<'c>,
    admission: values::Values<'c>,
    path: Vec<u32>,
    visiting: OpenDeclarations<'t>,
    found: Vec<Vec<u32>>,
}

impl UnenumerablePaths<'_, '_> {
    /// The stop the admission recorded, or a fault when it recorded none.
    fn stopped(&mut self) -> ModelKeyExpansionError {
        self.admission
            .stopped
            .take()
            .unwrap_or_else(|| ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN)))
    }

    fn require<T>(&mut self, value: Option<T>) -> Result<T, ModelKeyExpansionError> {
        value.ok_or_else(|| self.stopped())
    }

    /// Leave a node entered at child `index`.
    fn leave(&mut self, index: Option<u32>) {
        if index.is_some() {
            self.path.pop();
        }
    }

    /// Record the current path as one that cannot be enumerated.
    fn record_path(&mut self) -> Result<(), ModelKeyExpansionError> {
        let copy = self.admission.capacity(self.path.len());
        let mut copy = self.require(copy)?;
        for index in 0..self.path.len() {
            let at = self.path[index];
            let pushed = self.admission.push(&mut copy, at);
            self.require(pushed)?;
        }
        let pushed = self.admission.push(&mut self.found, copy);
        self.require(pushed)
    }

    fn is_open(&mut self, declaration: &NodeKey) -> Result<bool, ModelKeyExpansionError> {
        let open = self.visiting.contains(declaration, &mut self.admission);
        self.require(open)
    }
}

impl<'t> Fold for UnenumerablePaths<'t, '_> {
    type Node = (&'t ValueType, Option<u32>);
    /// The child index the open composite was entered at.
    type Frame = Option<u32>;
    type Out = ();
    type Err = ModelKeyExpansionError;

    fn enter(
        &mut self,
        (value_type, index): (&'t ValueType, Option<u32>),
        kids: &mut Kids<'_, '_, (&'t ValueType, Option<u32>)>,
    ) -> Result<Entered<Option<u32>, ()>, ModelKeyExpansionError> {
        if let Some(index) = index {
            let pushed = self.admission.push(&mut self.path, index);
            self.require(pushed)?;
        }
        match value_type {
            ValueType::Enum(_) => {}
            ValueType::Composite(declaration) => {
                if self.is_open(declaration)? {
                    self.leave(index);
                    return Ok(Entered::Done(()));
                }
                let declared = self.admission.composite(self.types, declaration);
                let Some(declared) = self.require(declared)? else {
                    self.record_path()?;
                    self.leave(index);
                    return Ok(Entered::Done(()));
                };
                let mut members: Vec<&ValueType> = {
                    let room = self.admission.capacity(0);
                    self.require(room)?
                };
                match declared.shape() {
                    CompositeShape::Record(fields) => {
                        for field in fields {
                            let pushed = self.admission.push(&mut members, field.value_type());
                            self.require(pushed)?;
                        }
                    }
                    CompositeShape::Tuple(positions) => {
                        for position in positions {
                            let pushed = self.admission.push(&mut members, position);
                            self.require(pushed)?;
                        }
                    }
                    CompositeShape::Union(declared_members) => {
                        for member in declared_members
                            .iter()
                            .flat_map(UnionMemberDeclaration::positions)
                        {
                            let pushed = self.admission.push(&mut members, member);
                            self.require(pushed)?;
                        }
                    }
                }
                let entered = self.visiting.enter(declaration, &mut self.admission);
                self.require(entered)?;
                for (at, member) in members.into_iter().enumerate() {
                    let Ok(at) = u32::try_from(at) else {
                        break;
                    };
                    kids.push((member, Some(at)));
                }
                return Ok(Entered::Open(index));
            }
            other => {
                if Domain::of(other, &[], self.types, &RecordOrders::new(), self.ctx)?.is_none() {
                    self.record_path()?;
                }
            }
        }
        self.leave(index);
        Ok(Entered::Done(()))
    }

    fn exit(&mut self, index: Option<u32>, _: &mut [()]) -> Result<(), ModelKeyExpansionError> {
        self.visiting.leave();
        self.leave(index);
        Ok(())
    }
}

#[implements("FR-226-AC-13")]
fn product_digits_selected(
    mut index: u128,
    radices: impl DoubleEndedIterator<Item = u128>,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Vec<u128>> {
    let mut digits = value_capacity(origins, 0)?;
    for radix in radices.rev() {
        value_poll(origins)?;
        let ready = index.checked_rem(radix)?;
        value_push(origins, &mut digits, ready)?;
        index = index.checked_div(radix)?;
    }
    if index != 0 {
        return None;
    }
    value_poll(origins)?;
    digits.reverse();
    Some(digits)
}

/// The finite domain of one declared type over a set of objects, in
/// FR-120's order: `false` then `true`; the integers ascending; absent then
/// each payload; the objects in the order given; sequences by length then
/// by element index, the first element most significant.
pub(super) enum Domain {
    /// The native leaf domain with a population column from the same indexed
    /// choices. Only diagnostic construction supplies this metadata.
    Attributed {
        inner: Box<Domain>,
        populations: Vec<NodeKey>,
    },
    Boolean,
    /// Every binary64 bit pattern in the native provider's unsigned bit order.
    Binary64,
    /// An unbounded integer type restricted to FR-190's size-ordered `S_b`.
    SizeInteger {
        bits: u8,
    },
    Int {
        lower: Integer,
        len: u128,
    },
    CarriedQuantity(Box<tester_quantity::CarriedDomain>),
    Option {
        // The declared Option already owns this exact descriptor backing.
        // Preparation keeps that owner; materialization uses the native
        // constructor's required owned descriptor at the final boundary.
        payload_type: Arc<ValueType>,
        inner: Box<Domain>,
    },
    Reference(Vec<ObjectReference>),
    ClockReference(Vec<ClockPlaceReference>),
    Sequence {
        collection: Box<CollectionType>,
        element: Box<Domain>,
        min: u64,
        max: u64,
    },
    /// A `Set` (`repeat` false) or a `Bag` (`repeat` true) with a declared
    /// maximum (FR-120-AC-26): its values by element count, then each
    /// count's combinations of ascending element indices, the smallest
    /// element most significant.
    Combinations {
        collection: Box<CollectionType>,
        element: Box<Domain>,
        min: u64,
        max: u64,
        repeat: bool,
    },
    /// An `OrderedSet` with a declared maximum (FR-120-AC-28): its values by
    /// length, then each length's sequences of distinct elements in
    /// lexicographic element order, the first element most significant.
    Arrangements {
        collection: Box<CollectionType>,
        element: Box<Domain>,
        min: u64,
        max: u64,
    },
    /// A bounded map by entry count, ascending key rank combination and
    /// lexicographic value ranks.
    Map {
        map: Box<MapType>,
        keys: Box<Domain>,
        values: Box<Domain>,
    },
    /// A bounded FR-141 text domain in FR-804 retained-value order.
    Text(TextType),
    /// A random parameter's support, in declared order (FR-187, ADR-024
    /// PM-1): its finite domain whatever its declared type.
    Listed(Vec<Value>),
    /// An enum, or a record or tuple of finite components.
    Space(Box<Space>),
}

impl Drop for Domain {
    /// Drops the nested domains and spaces from a heap stack, so a domain of
    /// any depth drops on a small fixed native stack.
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, take_domain_children);
    }
}

impl Domain {
    /// The domain of `value_type`, where a `Reference<T>` ranges over the
    /// members of `objects` whose most-specific type conforms to `T`.
    /// `Ok(None)` when `value_type` is not [`enumerable`]; an error is a stop
    /// of the construction under the route's bounds.
    pub(super) fn of(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        Self::of_with_clock_references(value_type, objects, &[], types, orders, ctx)
    }

    pub(super) fn of_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        let references = ReferenceDomains::plain(objects, clock_references, ctx);
        Self::of_references(value_type, &references, types, orders)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn of_references(
        value_type: &ValueType,
        references: &ReferenceDomains<'_>,
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        Self::from_builder(value_type, Builder::new(references, types, orders))
    }

    fn from_builder<'a>(
        value_type: &'a ValueType,
        mut builder: Builder<'a, '_, '_>,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        let references = builder.references;
        let domain = match references.fold(&mut builder, Want::Domain(value_type)) {
            Some(Built::Domain(domain)) => Some(domain),
            Some(Built::Space(_)) | None => None,
        };
        references.finish(domain)
    }

    /// Build the finite domain of a qualified packed CPU action. The ordinary
    /// evaluator retains its existing domain admission rules.
    #[implements("FR-1070-AC-1", "FR-1070-AC-13", "FR-120-AC-28")]
    pub(super) fn of_bounded_for_lowered_action(
        value_type: &ValueType,
        references: &ReferenceDomains<'_>,
        types: &TypeEnvironment,
        orders: &RecordOrders,
        max_value_bits: Option<u8>,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        if matches!(value_type, ValueType::Integer) {
            return Self::of_bounded_with_references(
                value_type,
                references,
                types,
                orders,
                max_value_bits,
            );
        }
        let mut builder = Builder::new(references, types, orders);
        builder.lowered_action = true;
        Self::from_builder(value_type, builder)
    }

    /// The domain of `value_type` under FR-190's size bound for an otherwise
    /// unbounded integer. Other unbounded carriers remain unavailable until
    /// their canonical size measures are implemented.
    pub(super) fn of_bounded(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        max_value_bits: Option<u8>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        Self::of_bounded_with_references(
            value_type,
            &ReferenceDomains::plain(objects, &[], ctx),
            types,
            orders,
            max_value_bits,
        )
    }

    /// [`Self::of_bounded`] over the choices of `references`, which carry the
    /// admission the construction runs under, and any population columns.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    #[implements("FR-226-AC-9")]
    pub(super) fn of_bounded_with_references(
        value_type: &ValueType,
        references: &ReferenceDomains<'_>,
        types: &TypeEnvironment,
        orders: &RecordOrders,
        max_value_bits: Option<u8>,
    ) -> Result<Option<Self>, ModelKeyExpansionError> {
        match value_type {
            ValueType::Integer => {
                references.finish(max_value_bits.map(|bits| Self::SizeInteger { bits }))
            }
            _ => Self::of_references(value_type, references, types, orders),
        }
    }

    /// A random parameter's support as a listed domain.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn listed_with_origins(
        support: &super::probabilistic::RandomSupport,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ModelKeyExpansionError> {
        let mut admission = values::Values::new(ctx);
        let selected = (|| {
            let mut values = admission.capacity(support.items.len())?;
            for item in &support.items {
                let ready = admission.copied_value(item.value)?;
                admission.push(&mut values, ready)?;
            }
            Some(Self::Listed(values))
        })();
        admission.required(selected)
    }

    /// How many values a `Map<K, V>[min, max]` of FR-120 holds without
    /// enumerating them, saturating at `u128::MAX`: a map is a set of
    /// distinct keys each with a value, so with `|K|` keys and `|V|` values it
    /// holds the sum over entry counts `k` from `min` to `max` of
    /// C(`|K|`, `k`) * `|V|`^`k`. Its values order by entry count, then by
    /// keys ascending in `K`'s domain order, then by values in `V`'s.
    /// The ordinary evaluator uses this size for limit checks. The packed
    /// action kernel seeks individual values through its qualified domain.
    #[cfg(test)]
    pub(super) fn map_size(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<u128>, ModelKeyExpansionError> {
        Self::map_size_with_clock_references(value_type, objects, &[], types, orders, ctx)
    }

    /// [`Self::map_size`] over `clock_references` as well. A map nested as
    /// the value type of a map is counted in one loop down the chain of
    /// value types and then back up. A map key type never nests another
    /// type (`MapType::new` refuses one), so a key is counted as a domain.
    pub(super) fn map_size_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<u128>, ModelKeyExpansionError> {
        let size = |member: &ValueType| -> Result<Option<u128>, ModelKeyExpansionError> {
            match Self::of_with_clock_references(
                member,
                objects,
                clock_references,
                types,
                orders,
                ctx,
            )? {
                Some(domain) => Ok(Some(domain.len(ctx)?)),
                None => Ok(None),
            }
        };
        let ValueType::Map(map) = value_type else {
            return Ok(None);
        };
        let mut map: &MapType = map;
        // Per map from the outermost: its key count and its entry bound.
        let mut levels = Vec::new();
        let values = loop {
            let Some(bound) = map.bound() else {
                return Ok(None);
            };
            let Some(keys) = size(map.key())? else {
                return Ok(None);
            };
            levels.push((keys, bound.minimum(), bound.maximum()));
            match map.values() {
                ValueType::Map(inner) => map = inner,
                other => {
                    let Some(values) = size(other)? else {
                        return Ok(None);
                    };
                    break values;
                }
            }
        };
        Ok(Some(
            levels
                .into_iter()
                .rev()
                .fold(values, |values, (keys, min, max)| {
                    entries_size(keys, values, min, max)
                }),
        ))
    }

    /// How many values the domain holds, saturating at `u128::MAX`.
    pub(super) fn len(&self, ctx: &EvalContext<'_>) -> Result<u128, ModelKeyExpansionError> {
        self.len_with_cache(&mut TextCache::default(), ctx)
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn len_with_cache(
        &self,
        cache: &mut TextCache,
        ctx: &EvalContext<'_>,
    ) -> Result<u128, ModelKeyExpansionError> {
        count(Counted::Domain(self), cache, ctx)
    }

    /// The value at `index`; `Ok(None)` past the end.
    pub(super) fn nth(
        &self,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Value>, ModelKeyExpansionError> {
        self.nth_with_cache(index, &mut TextCache::default(), ctx)
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn nth_with_cache(
        &self,
        index: u128,
        cache: &mut TextCache,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Value>, ModelKeyExpansionError> {
        unrank(Ranked::Domain(self, index), cache, ctx)
    }

    /// How many values the domain holds, counted through the chooser that
    /// records the reference occurrences of its walk.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn len_with_origins(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<u128, ModelKeyExpansionError> {
        chosen(choosing(ctx, true, |origins| {
            count_selected(
                Counted::Domain(self),
                &mut TextCache::default(),
                &mut Counts::new(),
                origins,
            )
        }))
    }

    /// The value at `index` with the reference occurrences its choice passed
    /// through; `Ok(None)` past the end.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    #[implements("FR-226-AC-9")]
    pub(super) fn nth_with_origins(
        &self,
        index: u128,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<(Value, Vec<ReferenceOccurrence>)>, ModelKeyExpansionError> {
        choosing(ctx, true, |origins| {
            unrank_selected(
                Ranked::Domain(self, index),
                &mut TextCache::default(),
                origins,
            )
        })
    }

    /// The zero-based FR-120/FR-190 domain index of `value`; `Ok(None)` when
    /// the domain does not hold it.
    pub(super) fn index_of(
        &self,
        value: &Value,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<u128>, ModelKeyExpansionError> {
        self.index_of_with_cache(value, &mut TextCache::default(), ctx)
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn index_of_with_cache(
        &self,
        value: &Value,
        cache: &mut TextCache,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<u128>, ModelKeyExpansionError> {
        let mut admission = values::Values::new(ctx);
        let polled = admission.poll();
        admission.required(polled)?;
        match (self, value) {
            (Self::Attributed { inner, .. }, value) => inner.index_of_with_cache(value, cache, ctx),
            (Self::CarriedQuantity(domain), Value::Quantity(value)) => domain.index_of(value, ctx),
            (Self::Boolean, Value::Boolean(false)) => Ok(Some(0)),
            (Self::Boolean, Value::Boolean(true)) => Ok(Some(1)),
            (Self::Int { lower, len }, Value::Integer(value)) => {
                let difference = admission.integer_sub(value, lower);
                let difference = admission.required(difference)?;
                let text = admission.integer_text(&difference);
                let text = admission.required(text)?;
                let offset = text.parse::<u128>().ok();
                Ok(offset.filter(|offset| *offset < *len))
            }
            (Self::SizeInteger { bits }, Value::Integer(value)) => {
                let magnitude = admission.integer_abs(value);
                let magnitude = admission.required(magnitude)?;
                let magnitude = admission.integer_u64(&magnitude);
                let magnitude = admission.required(magnitude)?;
                Ok((|| {
                    if value.is_zero() {
                        return Some(0);
                    }
                    let magnitude = u128::from(magnitude?);
                    let level = u8::try_from(u128::BITS - magnitude.leading_zeros()).ok()?;
                    if level > *bits {
                        return None;
                    }
                    let start = (1_u128.checked_shl(u32::from(level))?).checked_sub(1)?;
                    let half = 1_u128.checked_shl(u32::from(level - 1))?;
                    let offset = if value.is_negative() {
                        (half.checked_mul(2)?.checked_sub(1)?).checked_sub(magnitude)?
                    } else {
                        half.checked_add(magnitude.checked_sub(half)?)?
                    };
                    start.checked_add(offset)
                })())
            }
            _ => {
                let mut index = 0_u128;
                loop {
                    let Some(candidate) = self.nth_with_cache(index, cache, ctx)? else {
                        return Ok(None);
                    };
                    let equal = match (&candidate, value) {
                        (Value::Quantity(_), Value::Quantity(_)) => {
                            let polled = admission.poll();
                            admission.required(polled)?;
                            super::probabilistic::same_value(&candidate, value)
                        }
                        _ => {
                            let funded =
                                super::encode::Funded::new(ctx, Some(super::identity_limits()));
                            super::encode::values_equal_selected(&candidate, value, Some(&funded))?
                        }
                    };
                    if equal {
                        return Ok(Some(index));
                    }
                    let Some(next) = index.checked_add(1) else {
                        return Ok(None);
                    };
                    index = next;
                }
            }
        }
    }
}

/// `Integer` at the zero-based index in FR-190's size order.
#[implements("FR-226-AC-13")]
fn text_domain_count_selected(
    text_type: &TextType,
    cache: &mut TextCache,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Integer> {
    let min = text_type.min();
    let max = text_type.max();
    let profile = text_type.profile();
    match profile {
        filament_exact::TextProfile::UnicodeScalars => {
            let alphabet = Integer::from(1_112_064_u64);
            let mut total = Integer::zero();
            for length in min..=max {
                value_poll(origins)?;
                let power = value_integer_pow(origins, &alphabet, &Integer::from(length))?;
                total = value_integer_add(origins, &total, &power)?;
            }
            Some(total)
        }
        filament_exact::TextProfile::BinaryUtf8 => {
            let max = usize::try_from(max).ok()?;
            let mut weights = value_capacity(origins, max.checked_add(1)?)?;
            for length in 0..=max {
                value_poll(origins)?;
                let count = match length {
                    0 => Integer::one(),
                    _ => {
                        let mut total = Integer::zero();
                        for (width, alphabet) in
                            [128_u64, 1_920, 61_440, 1_048_576].into_iter().enumerate()
                        {
                            if let Some(previous) = length.checked_sub(width + 1) {
                                let term = value_integer_mul(
                                    origins,
                                    &Integer::from(alphabet),
                                    &weights[previous],
                                )?;
                                total = value_integer_add(origins, &total, &term)?;
                            }
                        }
                        total
                    }
                };
                {
                    let ready = count;
                    value_push(origins, &mut weights, ready)?;
                };
            }
            let mut total = Integer::zero();
            for length in usize::try_from(min).ok()?..=max {
                value_poll(origins)?;
                total = value_integer_add(origins, &total, weights.get(length)?)?;
            }
            Some(total)
        }
        filament_exact::TextProfile::Nfd | filament_exact::TextProfile::Nfkd => {
            let table = nfd_suffix_counts(cache, profile, max, &mut *origins)?;
            let first = usize::try_from(min).ok()?;
            let last = usize::try_from(max).ok()?;
            let mut total = Integer::zero();
            for length in first..=last {
                value_poll(origins)?;
                total = value_integer_add(origins, &total, &table[length][0])?;
            }
            Some(total)
        }
        filament_exact::TextProfile::Nfc | filament_exact::TextProfile::Nfkc => {
            let table = composed_suffix_counts(cache, profile, max, &mut *origins)?;
            let first = usize::try_from(min).ok()?;
            let last = usize::try_from(max).ok()?;
            let mut total = Integer::zero();
            for length in first..=last {
                value_poll(origins)?;
                total = value_integer_add(origins, &total, &table[length][0][0])?;
            }
            Some(total)
        }
    }
}

#[implements("FR-226-AC-13")]
fn text_unrank_selected(
    text_type: &TextType,
    index: &Integer,
    cache: &mut TextCache,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<String> {
    if index.is_negative() {
        return None;
    }
    if index.is_zero() {
        if text_type.min() == 0 {
            return Some(String::new());
        }
        let count = usize::try_from(text_type.min()).ok()?;
        let mut text = String::new();
        for _ in 0..count {
            value_push_char(origins, &mut text, '\0')?;
        }
        return Some(text);
    }
    let count = text_domain_count_selected(text_type, cache, &mut *origins)?;
    if value_integer_order(origins, index, &count)?.is_ge() {
        return None;
    }
    match text_type.profile() {
        filament_exact::TextProfile::UnicodeScalars => {
            let mut prefix = String::new();
            let mut remaining = value_integer_copy(origins, index)?;
            loop {
                value_poll(origins)?;
                value_poll(origins)?;
                let length = u64::try_from(prefix.chars().count()).ok()?;
                if (text_type.min()..=text_type.max()).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = value_integer_sub(origins, &remaining, &Integer::one())?;
                }
                let child_count =
                    unicode_prefix_count(length.checked_add(1)?, text_type, &mut *origins)?;
                let alphabet = Integer::from(1_112_064_u64);
                let scalar_index = value_integer_div_mod_floor(
                    origins,
                    &remaining,
                    filament_exact::NonZeroInteger::try_from(&child_count).ok()?,
                )?;
                let scalar_rank = origins.values.borrow_mut().integer_u64(&scalar_index.0)??;
                let scalar_rank = u32::try_from(scalar_rank).ok()?;
                if scalar_rank >= 1_112_064 {
                    return None;
                }
                let _ = alphabet;
                remaining = scalar_index.1;
                value_push_char(origins, &mut prefix, scalar_from_rank(scalar_rank)?)?;
            }
        }
        filament_exact::TextProfile::BinaryUtf8 => {
            let mut prefix = String::new();
            let mut remaining = value_integer_copy(origins, index)?;
            let max = usize::try_from(text_type.max()).ok()?;
            let mut weights = value_capacity(origins, max.checked_add(1)?)?;
            for length in 0..=max {
                value_poll(origins)?;
                let count = match length {
                    0 => Integer::one(),
                    _ => {
                        let mut total = Integer::zero();
                        for (width, alphabet) in
                            [128_u64, 1_920, 61_440, 1_048_576].into_iter().enumerate()
                        {
                            if let Some(previous) = length.checked_sub(width + 1) {
                                let term = value_integer_mul(
                                    origins,
                                    &Integer::from(alphabet),
                                    &weights[previous],
                                )?;
                                total = value_integer_add(origins, &total, &term)?;
                            }
                        }
                        total
                    }
                };
                {
                    let ready = count;
                    value_push(origins, &mut weights, ready)?;
                };
            }
            loop {
                value_poll(origins)?;
                let byte_length = u64::try_from(prefix.len()).ok()?;
                if (text_type.min()..=text_type.max()).contains(&byte_length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = value_integer_sub(origins, &remaining, &Integer::one())?;
                }
                let mut found = None;
                for (width, start, end) in [
                    (1_usize, 0_u32, 0x7f_u32),
                    (2, 0x80, 0x7ff),
                    (3, 0x800, 0xffff),
                    (4, 0x10000, 0x10ffff),
                ] {
                    let Some(next_bytes) = prefix.len().checked_add(width) else {
                        continue;
                    };
                    let mut child_count = Integer::zero();
                    for length in usize::try_from(text_type.min()).ok()?.max(next_bytes)..=max {
                        let left = length.checked_sub(next_bytes)?;
                        child_count = value_integer_add(origins, &child_count, weights.get(left)?)?;
                    }
                    if child_count.is_zero() {
                        continue;
                    }
                    let width_count = if width == 3 {
                        u64::from(0xd7ff - start + 1) + u64::from(end - 0xe000 + 1)
                    } else {
                        u64::from(end - start + 1)
                    };
                    let group_count =
                        value_integer_mul(origins, &child_count, &Integer::from(width_count))?;
                    if value_integer_order(origins, &remaining, &group_count)?.is_ge() {
                        remaining = value_integer_sub(origins, &remaining, &group_count)?;
                        continue;
                    }
                    let (rank, suffix) = value_integer_div_mod_floor(
                        origins,
                        &remaining,
                        filament_exact::NonZeroInteger::try_from(&child_count).ok()?,
                    )?;
                    let rank = origins.values.borrow_mut().integer_u64(&rank)??;
                    let rank = u32::try_from(rank).ok()?;
                    let surrogate_gap = 0xd800 - start;
                    let scalar = if width == 3 && rank >= surrogate_gap {
                        0xe000 + (rank - surrogate_gap)
                    } else {
                        start + rank
                    };
                    found = Some((scalar_from_rank_or_scalar(scalar)?, suffix));
                    break;
                }
                let (character, suffix) = found?;
                value_push_char(origins, &mut prefix, character)?;
                remaining = suffix;
            }
        }
        filament_exact::TextProfile::Nfd | filament_exact::TextProfile::Nfkd => {
            let mut prefix = String::new();
            let mut remaining = value_integer_copy(origins, index)?;
            let max = usize::try_from(text_type.max()).ok()?;
            let table =
                nfd_suffix_counts(cache, text_type.profile(), text_type.max(), &mut *origins)?;
            let alphabet = normalized_scalar_alphabet(cache, text_type.profile(), &mut *origins)?;
            let mut last_ccc = 0_u8;
            loop {
                value_poll(origins)?;
                value_poll(origins)?;
                let length = prefix.chars().count();
                if (usize::try_from(text_type.min()).ok()?..=max).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = value_integer_sub(origins, &remaining, &Integer::one())?;
                }
                if length >= max {
                    return None;
                }
                let mut selected = None;
                for (character, ccc) in alphabet.iter() {
                    value_poll(origins)?;
                    if *ccc != 0 && last_ccc > *ccc {
                        continue;
                    }
                    let new_length = length.checked_add(1)?;
                    let first = usize::try_from(text_type.min()).ok()?.max(new_length);
                    let mut child_count = Integer::zero();
                    for target in first..=max {
                        value_poll(origins)?;
                        child_count = value_integer_add(
                            origins,
                            &child_count,
                            &table[target - new_length][usize::from(*ccc)],
                        )?;
                    }
                    if child_count.is_zero() {
                        continue;
                    }
                    if value_integer_order(origins, &remaining, &child_count)?.is_lt() {
                        selected = Some((*character, *ccc));
                        break;
                    }
                    remaining = value_integer_sub(origins, &remaining, &child_count)?;
                }
                let (character, ccc) = selected?;
                value_push_char(origins, &mut prefix, character)?;
                last_ccc = ccc;
            }
        }
        filament_exact::TextProfile::Nfc | filament_exact::TextProfile::Nfkc => {
            let table =
                composed_suffix_counts(cache, text_type.profile(), text_type.max(), &mut *origins)?;
            let alphabet = composed_scalar_alphabet(cache, text_type.profile(), &mut *origins)?;
            let mut prefix = String::new();
            let mut remaining = value_integer_copy(origins, index)?;
            let mut starter = 0_usize;
            let mut last_ccc = 0_u8;
            let max = usize::try_from(text_type.max()).ok()?;
            loop {
                value_poll(origins)?;
                value_poll(origins)?;
                let length = prefix.chars().count();
                if (usize::try_from(text_type.min()).ok()?..=max).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = value_integer_sub(origins, &remaining, &Integer::one())?;
                }
                if length >= max {
                    return None;
                }
                let mut selected = None;
                for (character, ccc, next_starter) in &alphabet.alphabet {
                    value_poll(origins)?;
                    if *ccc != 0 && last_ccc > *ccc {
                        continue;
                    }
                    if (last_ccc == 0 || last_ccc < *ccc)
                        && composed_pair_exists(&alphabet, starter, *character)
                    {
                        continue;
                    }
                    let new_length = length.checked_add(1)?;
                    let first = usize::try_from(text_type.min()).ok()?.max(new_length);
                    let ccc_index = alphabet.ccc_indexes[usize::from(*ccc)];
                    let mut child_count = Integer::zero();
                    for target in first..=max {
                        value_poll(origins)?;
                        child_count = value_integer_add(
                            origins,
                            &child_count,
                            &table[target - new_length][*next_starter][ccc_index],
                        )?;
                    }
                    if child_count.is_zero() {
                        continue;
                    }
                    if value_integer_order(origins, &remaining, &child_count)?.is_lt() {
                        selected = Some((*character, *ccc, *next_starter));
                        break;
                    }
                    remaining = value_integer_sub(origins, &remaining, &child_count)?;
                }
                let (character, ccc, next_starter) = selected?;
                value_push_char(origins, &mut prefix, character)?;
                if ccc == 0 {
                    starter = next_starter;
                }
                last_ccc = ccc;
            }
        }
    }
}

#[implements("FR-226-AC-13")]
fn unicode_prefix_count(
    prefix_length: u64,
    text_type: &TextType,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Integer> {
    if prefix_length > text_type.max() {
        return Some(Integer::zero());
    }
    let alphabet = Integer::from(1_112_064_u64);
    let first = prefix_length.max(text_type.min());
    let mut total = Integer::zero();
    for length in first..=text_type.max() {
        value_poll(origins)?;
        let power = value_integer_pow(origins, &alphabet, &Integer::from(length - prefix_length))?;
        total = value_integer_add(origins, &total, &power)?;
    }
    Some(total)
}

fn scalar_from_rank(rank: u32) -> Option<char> {
    let scalar = if rank < 0xd800 {
        rank
    } else {
        rank.checked_add(0x800)?
    };
    char::from_u32(scalar)
}

fn scalar_from_rank_or_scalar(scalar: u32) -> Option<char> {
    char::from_u32(scalar)
}

fn is_normalized(profile: filament_exact::TextProfile, text: &str) -> bool {
    match profile.normalization() {
        None => true,
        Some(filament_exact::NormalizationForm::Nfc) => unicode_normalization::is_nfc(text),
        Some(filament_exact::NormalizationForm::Nfd) => unicode_normalization::is_nfd(text),
        Some(filament_exact::NormalizationForm::Nfkc) => unicode_normalization::is_nfkc(text),
        Some(filament_exact::NormalizationForm::Nfkd) => unicode_normalization::is_nfkd(text),
    }
}

type DecomposedCounts = Vec<Vec<Integer>>;
/// Each normalized scalar of a text profile's alphabet with its encoded length.
type NormalizedAlphabet = Vec<(char, u8)>;
type ComposedCounts = Vec<Vec<Vec<Integer>>>;

#[derive(Default)]
pub(super) struct TextCache {
    normalized: [Option<Arc<NormalizedAlphabet>>; 2],
    decomposed_counts: [BTreeMap<usize, Arc<DecomposedCounts>>; 2],
    composed_tables: [Option<Arc<ComposedTextTables>>; 2],
    composed_counts: [BTreeMap<usize, Arc<ComposedCounts>>; 2],
}

#[implements("FR-226-AC-13")]
fn normalized_scalar_alphabet(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Arc<NormalizedAlphabet>> {
    let slot = match profile {
        filament_exact::TextProfile::Nfd => 0,
        filament_exact::TextProfile::Nfkd => 1,
        _ => return None,
    };
    if let Some(alphabet) = &cache.normalized[slot] {
        return Some(Arc::clone(alphabet));
    }
    let mut alphabet = Vec::new();
    for rank in 0..1_112_064_u32 {
        value_poll(origins)?;
        let character = scalar_from_rank(rank)?;
        let mut encoded = [0; 4];
        if is_normalized(profile, character.encode_utf8(&mut encoded)) {
            let ready = (
                character,
                unicode_normalization::char::canonical_combining_class(character),
            );
            value_push(origins, &mut alphabet, ready)?;
        }
    }
    let alphabet = Arc::new(alphabet);
    cache.normalized[slot] = Some(Arc::clone(&alphabet));
    Some(alphabet)
}

#[implements("FR-226-AC-13")]
fn nfd_suffix_counts(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
    max: u64,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Arc<DecomposedCounts>> {
    let slot = match profile {
        filament_exact::TextProfile::Nfd => 0,
        filament_exact::TextProfile::Nfkd => 1,
        _ => return None,
    };
    let max = usize::try_from(max).ok()?;
    if let Some(counts) = cache.decomposed_counts[slot].get(&max) {
        return Some(Arc::clone(counts));
    }
    let alphabet = normalized_scalar_alphabet(cache, profile, &mut *origins)?;
    let mut by_ccc = [0_u64; 256];
    for (_, ccc) in alphabet.iter() {
        value_poll(origins)?;
        by_ccc[usize::from(*ccc)] = by_ccc[usize::from(*ccc)].saturating_add(1);
    }
    let mut counts = value_capacity(origins, max.checked_add(1)?)?;
    for _ in 0..=max {
        value_poll(origins)?;
        let mut row = value_capacity(origins, 256)?;
        value_bulk_resize(origins, &mut row, 256, Integer::zero)?;
        {
            let ready = row;
            value_push(origins, &mut counts, ready)?;
        };
    }
    value_poll(origins)?;
    for cell in &mut counts[0] {
        *cell = Integer::one();
    }
    for remaining in 1..=max {
        value_poll(origins)?;
        for previous in 0..=u8::MAX {
            value_poll(origins)?;
            let mut total = value_integer_mul(
                origins,
                &Integer::from(by_ccc[0]),
                &counts[remaining - 1][0],
            )?;
            for ccc in 1..=u8::MAX {
                if previous <= ccc {
                    value_poll(origins)?;
                    let term = value_integer_mul(
                        origins,
                        &Integer::from(by_ccc[usize::from(ccc)]),
                        &counts[remaining - 1][usize::from(ccc)],
                    )?;
                    total = value_integer_add(origins, &total, &term)?;
                }
            }
            counts[remaining][usize::from(previous)] = total;
        }
    }
    let counts = Arc::new(counts);
    origins.values.borrow_mut().storage(256)?;
    cache.decomposed_counts[slot].insert(max, Arc::clone(&counts));
    Some(counts)
}

struct ComposedTextTables {
    alphabet: Vec<(char, u8, usize)>,
    starters: Vec<char>,
    compositions: BTreeMap<char, Vec<char>>,
    by_ccc: [u64; 256],
    ccc_values: Vec<u8>,
    ccc_indexes: [usize; 256],
    by_starter: Vec<u64>,
}

#[implements("FR-226-AC-13")]
fn composed_scalar_alphabet(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Arc<ComposedTextTables>> {
    use unicode_normalization::char::{canonical_combining_class, compose, decompose_canonical};
    let slot = match profile {
        filament_exact::TextProfile::Nfc => 0,
        filament_exact::TextProfile::Nfkc => 1,
        _ => return None,
    };
    if let Some(tables) = &cache.composed_tables[slot] {
        return Some(Arc::clone(tables));
    }
    let mut alphabet = Vec::new();
    for rank in 0..1_112_064_u32 {
        value_poll(origins)?;
        let character = scalar_from_rank(rank)?;
        let mut encoded = [0; 4];
        if is_normalized(profile, character.encode_utf8(&mut encoded)) {
            let ready = (character, canonical_combining_class(character));
            value_push(origins, &mut alphabet, ready)?;
        }
    }
    let mut compositions = BTreeMap::<char, Vec<char>>::new();
    for (output, _) in &alphabet {
        value_poll(origins)?;
        let mut decomposition = Vec::new();
        let mut funded = Some(());
        decompose_canonical(*output, |character| {
            if funded.is_some() {
                funded = value_push(origins, &mut decomposition, character);
            }
        });
        funded?;
        let Some(mut starter) = decomposition.first().copied() else {
            continue;
        };
        for character in decomposition.into_iter().skip(1) {
            value_poll(origins)?;
            if let Some(composed) = compose(starter, character) {
                // The scalar alphabet is already in scalar order. The
                // native membership test borrows that same original row.
                let mut first = 0;
                let mut last = alphabet.len();
                let mut member = false;
                while first < last {
                    value_poll(origins)?;
                    let middle = first + (last - first) / 2;
                    match alphabet[middle].0.cmp(&character) {
                        std::cmp::Ordering::Less => first = middle + 1,
                        std::cmp::Ordering::Greater => last = middle,
                        std::cmp::Ordering::Equal => {
                            member = true;
                            break;
                        }
                    }
                }
                if member {
                    value_poll(origins)?;
                    if !compositions.contains_key(&starter) {
                        origins.values.borrow_mut().storage(256)?;
                    }
                    let choices = compositions.entry(starter).or_default();
                    value_push(origins, choices, character)?;
                }
                starter = composed;
            } else if canonical_combining_class(character) == 0 {
                starter = character;
            }
        }
    }
    for candidates in compositions.values_mut() {
        for at in 1..candidates.len() {
            let mut next = at;
            while next != 0 {
                value_poll(origins)?;
                if candidates[next - 1] <= candidates[next] {
                    break;
                }
                value_poll(origins)?;
                candidates.swap(next - 1, next);
                next -= 1;
            }
        }
        let mut kept = 0;
        for read in 0..candidates.len() {
            value_poll(origins)?;
            if kept == 0 || candidates[kept - 1] != candidates[read] {
                candidates[kept] = candidates[read];
                kept += 1;
            }
        }
        candidates.truncate(kept);
    }
    // Every inserted row has a genuine composition candidate.
    let mut starters = value_capacity(origins, compositions.len())?;
    for starter in compositions.keys() {
        value_poll(origins)?;
        {
            let ready = *starter;
            value_push(origins, &mut starters, ready)?;
        };
    }
    let mut by_ccc = [0_u64; 256];
    let mut by_starter = value_capacity(origins, starters.len().checked_add(1)?)?;
    value_bulk_resize(
        origins,
        &mut by_starter,
        starters.len().checked_add(1)?,
        || 0u64,
    )?;
    let mut attributed = value_capacity(origins, alphabet.len())?;
    for (character, ccc) in alphabet {
        value_poll(origins)?;
        by_ccc[usize::from(ccc)] = by_ccc[usize::from(ccc)].saturating_add(1);
        let next_starter = if ccc == 0 {
            text_starter_index(&starters, character, origins)?
        } else {
            0
        };
        if ccc == 0 {
            by_starter[next_starter] = by_starter[next_starter].saturating_add(1);
        }
        {
            let ready = (character, ccc, next_starter);
            value_push(origins, &mut attributed, ready)?;
        };
    }
    let mut ccc_values = Vec::new();
    for ccc in 0..=u8::MAX {
        value_poll(origins)?;
        if by_ccc[usize::from(ccc)] > 0 {
            value_push(origins, &mut ccc_values, ccc)?;
        }
    }
    let mut ccc_indexes = [0_usize; 256];
    for (index, ccc) in ccc_values.iter().copied().enumerate() {
        value_poll(origins)?;
        ccc_indexes[usize::from(ccc)] = index;
    }
    let tables = Arc::new(ComposedTextTables {
        alphabet: attributed,
        starters,
        compositions,
        by_ccc,
        ccc_values,
        ccc_indexes,
        by_starter,
    });
    cache.composed_tables[slot] = Some(Arc::clone(&tables));
    Some(tables)
}

fn text_starter_index(
    starters: &[char],
    character: char,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<usize> {
    let mut first = 0;
    let mut last = starters.len();
    while first < last {
        value_poll(origins)?;
        let middle = first + (last - first) / 2;
        match starters[middle].cmp(&character) {
            std::cmp::Ordering::Less => first = middle + 1,
            std::cmp::Ordering::Greater => last = middle,
            std::cmp::Ordering::Equal => return Some(middle + 1),
        }
    }
    Some(0)
}

fn composed_pair_exists(tables: &ComposedTextTables, starter: usize, following: char) -> bool {
    starter > 0
        && tables
            .starters
            .get(starter - 1)
            .and_then(|starter| tables.compositions.get(starter))
            .is_some_and(|candidates| candidates.binary_search(&following).is_ok())
}

#[implements("FR-226-AC-13")]
fn composed_suffix_counts(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
    max: u64,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<Arc<ComposedCounts>> {
    let slot = match profile {
        filament_exact::TextProfile::Nfc => 0,
        filament_exact::TextProfile::Nfkc => 1,
        _ => return None,
    };
    let max = usize::try_from(max).ok()?;
    if let Some(counts) = cache.composed_counts[slot].get(&max) {
        return Some(Arc::clone(counts));
    }
    let tables = composed_scalar_alphabet(cache, profile, &mut *origins)?;
    let states = tables.starters.len().checked_add(1)?;
    let mut counts = value_capacity(origins, max.checked_add(1)?)?;
    for _ in 0..=max {
        value_poll(origins)?;
        let mut row = value_capacity(origins, states)?;
        for _ in 0..states {
            value_poll(origins)?;
            let mut values = value_capacity(origins, tables.ccc_values.len())?;
            value_bulk_resize(origins, &mut values, tables.ccc_values.len(), Integer::zero)?;
            {
                let ready = values;
                value_push(origins, &mut row, ready)?;
            };
        }
        {
            let ready = row;
            value_push(origins, &mut counts, ready)?;
        };
    }
    for starter in &mut counts[0] {
        value_poll(origins)?;
        for cell in starter.iter_mut() {
            *cell = Integer::one();
        }
    }
    for remaining in 1..=max {
        value_poll(origins)?;
        let mut zero_total = Integer::zero();
        for (next_starter, amount) in tables.by_starter.iter().enumerate() {
            value_poll(origins)?;
            let term = value_integer_mul(
                origins,
                &Integer::from(*amount),
                &counts[remaining - 1][next_starter][0],
            )?;
            zero_total = value_integer_add(origins, &zero_total, &term)?;
        }
        for starter in 0..states {
            for (previous_index, previous_ccc) in tables.ccc_values.iter().copied().enumerate() {
                value_poll(origins)?;
                let mut total = value_integer_copy(origins, &zero_total)?;
                if previous_ccc == 0 && starter > 0 {
                    let character = tables.starters[starter - 1];
                    if let Some(composing) = tables.compositions.get(&character) {
                        for following in composing {
                            if unicode_normalization::char::canonical_combining_class(*following)
                                == 0
                            {
                                let following_starter =
                                    text_starter_index(&tables.starters, *following, origins)?;
                                let ccc_zero = tables.ccc_indexes[0];
                                total = value_integer_sub(
                                    origins,
                                    &total,
                                    &counts[remaining - 1][following_starter][ccc_zero],
                                )?;
                            }
                        }
                    }
                }
                for ccc in tables.ccc_values.iter().copied().filter(|ccc| *ccc > 0) {
                    if previous_ccc > ccc || tables.by_ccc[usize::from(ccc)] == 0 {
                        continue;
                    }
                    let mut allowed = tables.by_ccc[usize::from(ccc)];
                    if previous_ccc < ccc && starter > 0 {
                        let character = tables.starters[starter - 1];
                        if let Some(composing) = tables.compositions.get(&character) {
                            let composed = composing
                                .iter()
                                .filter(|following| {
                                    unicode_normalization::char::canonical_combining_class(
                                        **following,
                                    ) == ccc
                                })
                                .count() as u64;
                            allowed = allowed.saturating_sub(composed);
                        }
                    }
                    let term = value_integer_mul(
                        origins,
                        &Integer::from(allowed),
                        &counts[remaining - 1][starter][tables.ccc_indexes[usize::from(ccc)]],
                    )?;
                    total = value_integer_add(origins, &total, &term)?;
                }
                counts[remaining][starter][previous_index] = total;
            }
        }
    }
    let counts = Arc::new(counts);
    origins.values.borrow_mut().storage(256)?;
    cache.composed_counts[slot].insert(max, Arc::clone(&counts));
    Some(counts)
}

fn size_integer_nth_selected(
    bits: u8,
    index: u128,
    admission: &mut values::Values<'_>,
) -> Option<Value> {
    if index == 0 {
        return Some(Value::Integer(Integer::from(0_i64)));
    }
    let level = u8::try_from(127_u32.checked_sub((index + 1).leading_zeros())?).ok()?;
    if level == 0 || level > bits {
        return None;
    }
    let start = (1_u128.checked_shl(u32::from(level))?).checked_sub(1)?;
    let offset = index.checked_sub(start)?;
    let half = 1_u128.checked_shl(u32::from(level - 1))?;
    let magnitude = if offset < half {
        (half.checked_mul(2)?).checked_sub(1)?.checked_sub(offset)?
    } else {
        half.checked_add(offset.checked_sub(half)?)?
    };
    let magnitude = Integer::from(u64::try_from(magnitude).ok()?);
    let value = if offset < half {
        admission.integer_mul(&magnitude, &Integer::from(-1_i64))?
    } else {
        magnitude
    };
    Some(Value::Integer(value))
}

/// The number of maps of `min` to `max` entries over `keys` possible keys and
/// `values` possible values: the sum over entry counts `k` of
/// C(`keys`, `k`) * `values`^`k`, saturating at `u128::MAX`. A map holds at
/// most one entry for each key, so the terms above `keys` are 0 and the sum
/// covers `min` to `min(max, keys)` only: a term outside the declared range
/// is never computed, so a binomial that overflows below `min` does not
/// saturate the sum. Each term is exact or saturates, and a saturated term
/// saturates the sum, so a declared bound as wide as `u64::MAX` costs no
/// more than the terms up to the first that no longer fits.
fn entries_size(keys: u128, values: u128, min: u64, max: u64) -> u128 {
    if values == 0 {
        // Only the empty map exists.
        return u128::from(min == 0);
    }
    let top = max.min(u64::try_from(keys).unwrap_or(u64::MAX));
    let mut total = 0u128;
    for count in min..=top {
        let term = combinations(keys, u128::from(count), false)
            .saturating_mul(values.saturating_pow(u32::try_from(count).unwrap_or(u32::MAX)));
        total = total.saturating_add(term);
        if total == u128::MAX {
            break;
        }
    }
    total
}

#[cfg(kani)]
mod proofs;

/// Every combination of digits `0..radix` for a list of radices, the last
/// digit moving fastest, produced one at a time. No radices is one empty
/// combination; a zero radix is none.
pub(super) struct Odometer<R = Vec<u128>, D = Vec<u128>> {
    radices: R,
    digits: D,
    started: bool,
    exhausted: bool,
}

impl Odometer {
    /// An odometer over `radices`.
    pub(super) fn new(radices: Vec<u128>) -> Self {
        Self {
            digits: vec![0; radices.len()],
            radices,
            started: false,
            exhausted: false,
        }
    }

    /// The next combination, or `None` once every one has been produced.
    pub(super) fn next_digits(&mut self) -> Option<Vec<u128>> {
        self.advance(&mut || Some(()))?.then(|| self.digits.clone())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn new_admitted(
        radices: Vec<u128>,
        admission: &mut values::Values<'_>,
    ) -> Option<Self> {
        let mut digits = admission.capacity(radices.len())?;
        for _ in &radices {
            admission.poll()?;
            admission.push(&mut digits, 0)?;
        }
        Some(Self {
            radices,
            digits,
            started: false,
            exhausted: false,
        })
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn next_admitted(
        &mut self,
        admission: &mut values::Values<'_>,
    ) -> Option<Option<Vec<u128>>> {
        if !self.advance(&mut || admission.poll())? {
            return Some(None);
        }
        let mut digits = admission.capacity(self.digits.len())?;
        for digit in &self.digits {
            admission.poll()?;
            admission.push(&mut digits, *digit)?;
        }
        Some(Some(digits))
    }
}

impl<'a> Odometer<&'a [u128], &'a mut [u128]> {
    pub(super) fn borrowed(radices: &'a [u128], digits: &'a mut [u128]) -> Self {
        debug_assert_eq!(radices.len(), digits.len());
        digits.fill(0);
        Self {
            radices,
            digits,
            started: false,
            exhausted: false,
        }
    }

    pub(super) fn next_borrowed(&mut self) -> Option<&[u128]> {
        self.advance(&mut || Some(()))?.then_some(&*self.digits)
    }
}

impl<R: AsRef<[u128]>, D: AsMut<[u128]>> Odometer<R, D> {
    fn advance(&mut self, work: &mut impl FnMut() -> Option<()>) -> Option<bool> {
        if self.exhausted {
            return Some(false);
        }
        let radices = self.radices.as_ref();
        if !self.started {
            self.started = true;
            for radix in radices {
                work()?;
                if *radix == 0 {
                    self.exhausted = true;
                    return Some(false);
                }
            }
            return Some(true);
        }
        let digits = self.digits.as_mut();
        let mut position = digits.len();
        loop {
            work()?;
            let Some(previous) = position.checked_sub(1) else {
                self.exhausted = true;
                return Some(false);
            };
            position = previous;
            digits[position] += 1;
            if digits[position] < radices[position] {
                return Some(true);
            }
            digits[position] = 0;
        }
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn arrangements_selected(
    base: u128,
    length: u128,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<u128> {
    arrangements_impl::arrangements_with_work(base, length, &mut || value_poll(origins).ok_or(()))
        .ok()
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn combinations_selected(
    base: u128,
    count: u128,
    repeat: bool,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<u128> {
    combinations_impl::combinations_with_work(base, count, repeat, &mut || {
        value_poll(origins).ok_or(())
    })
    .ok()
}

/// `base` to the `exponent`, saturating at `u128::MAX`.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn power_selected(
    base: u128,
    exponent: u64,
    origins: &mut ChoiceOrigins<'_, '_, '_>,
) -> Option<u128> {
    let mut product = 1u128;
    for _ in 0..exponent {
        value_poll(origins)?;
        product = product.saturating_mul(base);
    }
    Some(product)
}

#[cfg(test)]
mod tests {
    use filament_exact::CardinalityBound;
    use ix_trace_rs::trace;
    use unicode_normalization::UnicodeNormalization;

    use super::super::encode::{value_enc, Enc, Typing};
    use super::roomy::{
        self, clock_reference_as_object, collection_type, composite_values, copy, copy_reference,
        copy_types, effective, enumerable_in, environment, integer_text, interval, map_size,
        map_type, member, object_reference, of, of_bounded, of_with_clocks, option_type, sum,
        Enumerated,
    };
    use super::*;

    fn types() -> TypeEnvironment {
        environment([], []).expect("an empty environment admits")
    }

    /// `value`'s typed canonical form over the declarations `types`.
    fn typed(value: &Value, types: &TypeEnvironment) -> Enc {
        value_enc(value, Typing::with_variants(types, &[]))
    }

    fn int(lower: i64, upper: i64) -> ValueType {
        ValueType::Int(interval(Integer::from(lower), Integer::from(upper)))
    }

    fn integer(value: &Value) -> String {
        match value {
            Value::Integer(integer) => integer_text(integer),
            other => panic!("expected an integer, got {other:?}"),
        }
    }

    /// A clock-reference domain holds exactly the supplied declared-place
    /// identities, never an owner object; ordinary object references still
    /// enumerate their actual owners.
    #[trace("TC-3084", "FR-106-AC-80")]
    #[test]
    fn clock_reference_domains_hold_exactly_the_supplied_place_identities() {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        use fsl_semantics::model::intake::admit_unit;
        use fsl_semantics::model::state::StateModel;

        let source = "language \"ix:native\" edition \"1-draft\";\n\
            profile v = \"filament.model.complete/v1\";\n\
            profile t = \"filament.temporal.complete/v1\";\n\
            dimension Time; unit ms : Time = rational(1, 1); time Call dense unit ms;\n\
            object Call { q: Sequence<Clock>[0, 2]; x: Clock; }\n";
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "clock-reference-domain"),
            "clock-domain.native",
            source.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("source parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let unit = fsl_forms::build_unit(&parsed).expect("forms build");
        let bounds = super::values::tests::roomy_bounds(filament_exact::Cancel::new());
        let ctx = super::values::tests::context(&bounds);
        let packages = fsl_model_intake::package_input(
            std::iter::empty::<&[u8]>(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("source-only package input");
        let models = admit_unit(
            &unit.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("model selections");
        let graph = fsl_semantics::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "clock-reference-domain".to_owned(),
            unit,
            models,
            Vec::new(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("declarations assemble")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::value::S6aRewardEvaluator,
        )
        .unwrap_or_else(|refusals| panic!("source clock model checks: {refusals:?}"));
        let [timed] = graph.checked().timed_models() else {
            panic!("one checked timed model")
        };
        let templates: Vec<_> = timed.clocks().iter().zip(timed.place_nodes()).collect();
        let [(collection, _), (scalar, _)] = templates.as_slice() else {
            panic!("q and x templates")
        };
        assert_eq!(
            collection
                .slots()
                .map(|shape| (*shape).max())
                .collect::<Vec<_>>(),
            [Some(2)]
        );
        assert_eq!(scalar.slots().count(), 0);
        let model = StateModel::new(
            graph.model_inputs(),
            copy_types(graph.scope().types()),
            &packages,
            ModelNormalizationLimits::default(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("checked source model");
        let owner_type = model
            .type_key(collection.owner().clone())
            .expect("declared owner type");
        let c1 = model
            .object_reference(owner_type, "c1", ctx.bounds(), ctx.builder())
            .expect("first owner");
        let c2 = model
            .object_reference(owner_type, "c2", ctx.bounds(), ctx.builder())
            .expect("second owner");
        let references = [copy_reference(&c1), copy_reference(&c2)];
        let target = graph
            .scope()
            .types()
            .object_types()
            .find(|declaration| {
                fsl_semantics::model::clock_reference::is_clock_type(&declaration.key())
            })
            .expect("checked native clock reference target")
            .key();
        let value_type = ValueType::Reference(target);
        let owners_only = of_with_clocks(
            &value_type,
            &references,
            &[],
            graph.scope().types(),
            &RecordOrders::new(),
        )
        .expect("a clock reference domain is finite");
        assert_eq!(
            owners_only.size(),
            0,
            "an owner object is never a clock-place identity"
        );
        let clock_places = ["place-a", "place-b"].map(|name| {
            let Value::ClockReference(fixture) =
                crate::test_clock_reference::clock_reference_of(name)
            else {
                panic!("a canonical clock-place fixture")
            };
            roomy::run(|ctx| {
                ClockPlaceReference::new(
                    c1.universe().clone(),
                    fixture.text(),
                    ctx.bounds(),
                    ctx.builder(),
                )
                .expect("a supplied canonical clock-place identity")
            })
        });
        let candidates = [copy_reference(&c1), copy_reference(&c2)];
        let supplied = of_with_clocks(
            &value_type,
            &candidates,
            &clock_places,
            graph.scope().types(),
            &RecordOrders::new(),
        )
        .expect("a clock reference domain is finite");
        assert_eq!(supplied.size(), 2);
        for (index, expected) in [(0, &clock_places[0]), (1, &clock_places[1])] {
            let Some(Value::Reference(actual)) = supplied.at(index) else {
                panic!("a clock reference candidate");
            };
            assert_eq!(
                actual,
                clock_reference_as_object(expected).expect("place adapts")
            );
        }
        assert!(supplied.at(2).is_none());
        let ordinary = of(
            &ValueType::Reference(collection.owner().clone()),
            &references,
            graph.scope().types(),
            &RecordOrders::new(),
        )
        .expect("ordinary references remain enumerable");
        assert_eq!(ordinary.size(), 2);
        for (index, expected) in [(0, c1), (1, c2)] {
            let Some(Value::Reference(actual)) = ordinary.at(index) else {
                panic!("the ordinary reference domain retains both real owners");
            };
            assert_eq!(actual, expected);
        }
        assert!(ordinary.at(2).is_none());
    }

    /// A supplied clock identity enumerates through optional values, collections,
    /// records, tuples and union cases, and the domain size is exact.
    #[trace("TC-3084", "FR-106-AC-80")]
    #[test]
    fn clock_reference_domains_enumerate_through_nested_carriers() {
        use filament_semantic_value::declaration::{FieldDeclaration, ObjectTypeDeclaration};

        let target = effective("filament/native", "Clock");
        let clock = ValueType::Reference(target.clone());
        let place = object_reference(
            crate::test_ids::universe_id(b"clock-owner"),
            &target,
            "place-a",
        );
        let Value::ClockReference(fixture) =
            crate::test_clock_reference::clock_reference_of("place-a")
        else {
            panic!("a canonical clock-place fixture")
        };
        let clock_place = roomy::run(|ctx| {
            ClockPlaceReference::new(
                place.universe().clone(),
                fixture.text(),
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("a supplied canonical clock-place identity")
        });
        let expected_place = clock_reference_as_object(&clock_place).expect("place adapts");
        let record = crate::test_ids::node_key([21]);
        let tuple = crate::test_ids::node_key([22]);
        let union = crate::test_ids::node_key([23]);
        let types = environment(
            [
                CompositeDeclaration::new(
                    record.clone(),
                    "Record",
                    CompositeShape::Record(vec![
                        FieldDeclaration::new("clock", copy(&clock), Presence::Optional),
                        FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required),
                    ]),
                ),
                CompositeDeclaration::new(
                    tuple.clone(),
                    "Tuple",
                    CompositeShape::Tuple(vec![ValueType::Boolean, copy(&clock)]),
                ),
                CompositeDeclaration::new(
                    union.clone(),
                    "Choice",
                    CompositeShape::Union(vec![
                        UnionMemberDeclaration::from_verified(
                            member(&union, "Flag"),
                            vec![ValueType::Boolean],
                        ),
                        UnionMemberDeclaration::from_verified(
                            member(&union, "Clock"),
                            vec![copy(&clock)],
                        ),
                    ]),
                ),
            ],
            [ObjectTypeDeclaration::new(
                target,
                "ClockReference",
                Vec::new(),
            )],
        )
        .expect("carrier declarations admit");
        let sequence = collection_type(CollectionType::new(
            CollectionKind::Sequence,
            copy(&clock),
            Some(CardinalityBound::new(0, 2).expect("bounded collection")),
        ));
        // One identity: a bare clock holds it, an option adds absence, a
        // sequence of at most two holds the empty and each repetition, a
        // record multiplies its optional clock (2) by its flag (2), a tuple
        // its flag by the clock, and a union sums its two cases.
        for (value_type, size) in [
            (copy(&clock), 1),
            (option_type(clock), 2),
            (option_type(copy(&sequence)), 4),
            (sequence, 3),
            (ValueType::Composite(record), 4),
            (ValueType::Composite(tuple), 2),
            (ValueType::Composite(union), 3),
        ] {
            let domain = of_with_clocks(
                &value_type,
                &[],
                std::slice::from_ref(&clock_place),
                &types,
                &RecordOrders::new(),
            )
            .unwrap_or_else(|| panic!("a clock domain for {value_type:?}"));
            assert_eq!(domain.size(), size, "domain size of {value_type:?}");
            assert!(domain.at(size).is_none());
            let mut seen = 0;
            while let Some(value) = domain.at(seen) {
                seen += 1;
                if let Value::Reference(reference) = value {
                    assert_eq!(reference, expected_place);
                }
            }
            assert_eq!(seen, size);
        }
    }

    /// FR-120 "Applications": an `Int[lower, upper]` domain is every integer
    /// in the range, ascending, and `Option<T>` is absent then each value.
    #[trace("TC-471", "FR-120-AC-2")]
    #[test]
    fn integers_ascend_and_an_option_starts_absent() {
        let domain =
            of(&int(-1, 1), &[], &types(), &RecordOrders::new()).expect("Int is enumerable");
        let values: Vec<String> = (0..domain.size())
            .map(|index| integer(&domain.at(index).expect("in range")))
            .collect();
        assert_eq!(values, ["-1", "0", "1"]);
        assert!(domain.at(3).is_none());

        let option =
            of(&option_type(int(0, 1)), &[], &types(), &RecordOrders::new()).expect("enumerable");
        assert_eq!(option.size(), 3);
        let Some(Value::Option(none)) = option.at(0) else {
            panic!("index 0 is an option")
        };
        assert!(none.payload().is_none());
    }

    /// FSpec FR-190's size domain is ordered least-magnitude first and has
    /// exactly `2^(bits + 1) - 1` signed integers.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-9")]
    #[test]
    fn size_bounded_integer_uses_the_pinned_size_order() {
        let domain = of_bounded(
            &ValueType::Integer,
            &[],
            &types(),
            &RecordOrders::new(),
            Some(3),
        )
        .expect("max_value_bits bounds Integer");
        let values: Vec<String> = (0..domain.size())
            .map(|index| integer(&domain.at(index).expect("in range")))
            .collect();
        assert_eq!(
            values,
            ["0", "-1", "1", "-3", "-2", "2", "3", "-7", "-6", "-5", "-4", "4", "5", "6", "7"]
        );
        assert_eq!(domain.size(), 15);
        assert!(domain.at(15).is_none());
    }

    /// FR-120: a sequence with a declared maximum ranges over every length
    /// from its minimum to its maximum; with `Int[0, 1]` elements and bound
    /// `[0, 2]` that is 1 + 2 + 4 sequences.
    #[trace("TC-471", "FR-120-AC-2")]
    #[test]
    fn a_bounded_sequence_ranges_over_every_length() {
        let sequence = collection_type(CollectionType::new(
            CollectionKind::Sequence,
            int(0, 1),
            Some(CardinalityBound::new(0, 2).expect("bound")),
        ));
        let domain = of(&sequence, &[], &types(), &RecordOrders::new()).expect("enumerable");
        assert_eq!(domain.size(), 7);
        let lengths: Vec<usize> = (0..7)
            .map(|index| match domain.at(index) {
                Some(Value::Collection(collection)) => collection.elements().len(),
                other => panic!("expected a sequence, got {other:?}"),
            })
            .collect();
        assert_eq!(lengths, [0, 1, 1, 2, 2, 2, 2]);
    }

    /// The odometer visits every combination once, last digit fastest.
    #[trace("TC-471", "FR-120-AC-3")]
    #[test]
    fn an_odometer_visits_every_combination_once() {
        let mut odometer = Odometer::new(vec![2, 3]);
        let mut seen = Vec::new();
        while let Some(digits) = odometer.next_digits() {
            seen.push(digits);
        }
        assert_eq!(seen.len(), 6);
        assert_eq!(seen[0], [0, 0]);
        assert_eq!(seen[1], [0, 1]);
        assert_eq!(seen[5], [1, 2]);
        assert_eq!(Odometer::new(vec![]).next_digits(), Some(vec![]));
        assert_eq!(Odometer::new(vec![2, 0]).next_digits(), None);
    }

    /// Every other type is unbounded here.
    #[trace("TC-472", "FR-120-AC-7")]
    #[test]
    fn an_unenumerable_type_has_no_domain() {
        assert!(!enumerable(&ValueType::Integer));
        assert!(of(&ValueType::String, &[], &types(), &RecordOrders::new()).is_none());
    }

    /// The type environment of `Inner { e: Boolean, o?: Boolean }` and
    /// `Outer { inner: Inner, flag: Boolean }`.
    fn nested() -> (TypeEnvironment, NodeKey, NodeKey) {
        use filament_semantic_value::declaration::FieldDeclaration;
        let inner = crate::test_ids::node_key([2]);
        let outer = crate::test_ids::node_key([3]);
        let declarations = [
            CompositeDeclaration::new(
                inner.clone(),
                "Inner",
                CompositeShape::Record(vec![
                    FieldDeclaration::new("e", ValueType::Boolean, Presence::Required),
                    FieldDeclaration::new("o", ValueType::Boolean, Presence::Optional),
                ]),
            ),
            CompositeDeclaration::new(
                outer.clone(),
                "Outer",
                CompositeShape::Record(vec![
                    FieldDeclaration::new(
                        "inner",
                        ValueType::Composite(inner.clone()),
                        Presence::Required,
                    ),
                    FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required),
                ]),
            ),
        ];
        (
            environment(declarations, []).expect("the declarations admit"),
            inner,
            outer,
        )
    }

    /// ADR-027 ST-11: the records of an attempt type range over its whole
    /// finite domain: an optional field (absent first) and a nested record of
    /// finite fields enumerate, each combination once.
    #[test]
    fn an_attempt_type_of_finite_fields_enumerates_every_record() {
        let (types, inner, outer) = nested();
        let mut charged = 0;
        let values = |declaration, charged: &mut u32| {
            composite_values::<ModelKeyExpansionError>(
                &ValueType::Composite(declaration),
                &[],
                &types,
                &RecordOrders::new(),
                || {
                    *charged += 1;
                    Ok(())
                },
            )
            .expect("no stop")
            .expect("a finite domain")
        };
        assert_eq!(values(inner, &mut charged).len(), 6);
        assert_eq!(values(outer.clone(), &mut charged).len(), 12);
        assert_eq!(charged, 18);
        let all = values(outer, &mut charged);
        let distinct: std::collections::BTreeSet<String> = all
            .iter()
            .map(|value| format!("{:?}", typed(value, &types)))
            .collect();
        assert_eq!(distinct.len(), 12);
    }

    /// ADR-027 ST-11: a union over finite members enumerates every member
    /// with every combination of its payload, in declaration order, and is
    /// written as FR-120's union form.
    #[trace("TC-1270", "FR-120-AC-25")]
    #[test]
    fn a_union_attempt_type_enumerates_every_member() {
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([5]);
        let member = |name: &str, _key: u8, positions: Vec<ValueType>| {
            UnionMemberDeclaration::from_verified(member(&union, name), positions)
        };
        let declaration = CompositeDeclaration::new(
            union.clone(),
            "Choice",
            CompositeShape::Union(vec![
                member("Flag", 6, vec![ValueType::Boolean]),
                member("Pair", 7, vec![ValueType::Boolean, int(0, 1)]),
                member("Nothing", 8, vec![]),
            ]),
        );
        let types = environment([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(union.clone()), &types));
        let values = composite_values::<ModelKeyExpansionError>(
            &ValueType::Composite(union),
            &[],
            &types,
            &RecordOrders::new(),
            || Ok(()),
        )
        .expect("no stop")
        .expect("a finite domain");
        assert_eq!(values.len(), 2 + 4 + 1);
        let written = filament_canonical::to_vec(
            &typed(&values[1], &types),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("encodes");
        assert_eq!(
            String::from_utf8(written).expect("UTF-8"),
            r#"{"components":[{"type":"boolean","value":true}],"member":"Flag","name":"{\"node\":\"[5]\",\"package\":\"fixture\"}","type":"union"}"#
        );
    }

    /// FR-120 "Applications": a model-variant union's cases are ordered by
    /// ascending UTF-8 bytes of their names, whatever their declared order:
    /// `Zed` declared before `Alpha` still lists `Alpha` first.
    #[trace("TC-1270", "FR-120-AC-25")]
    #[test]
    fn a_variant_union_orders_its_cases_by_name() {
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([12]);
        let case = |_byte: u8, name: &str| member(&union, name);
        let (zed, alpha) = (case(13, "Zed"), case(14, "Alpha"));
        let declaration = CompositeDeclaration::new(
            union.clone(),
            "Ordered",
            CompositeShape::Union(vec![
                UnionMemberDeclaration::from_verified(zed.clone(), vec![]),
                UnionMemberDeclaration::from_verified(alpha.clone(), vec![]),
            ]),
        );
        let types = environment([declaration], []).expect("the declaration admits");
        let domain = of(
            &ValueType::Composite(union),
            &[],
            &types,
            &RecordOrders::new(),
        )
        .expect("a finite domain");
        let names: Vec<String> = (0..domain.size())
            .map(|index| match domain.at(index) {
                Some(Value::Union(value)) => value.member().identifier().to_owned(),
                other => panic!("a union value: {other:?}"),
            })
            .collect();
        assert_eq!(names, ["Alpha", "Zed"]);
    }

    /// FR-120-AC-25 / TC-1270: an admitted model variant union adds the
    /// nullary case's one value to each value of a finite Boolean payload.
    #[trace("TC-1270", "FR-120-AC-25")]
    #[test]
    fn a_variant_union_adds_nullary_and_payload_case_domains() {
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([9]);
        let empty = member(&union, "Empty");
        let enabled = member(&union, "Enabled");
        let declaration = CompositeDeclaration::new(
            union.clone(),
            "Choice",
            CompositeShape::Union(vec![
                UnionMemberDeclaration::from_verified(empty.clone(), vec![]),
                UnionMemberDeclaration::from_verified(enabled.clone(), vec![ValueType::Boolean]),
            ]),
        );
        let types = environment([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(union.clone()), &types));
        let values = composite_values::<ModelKeyExpansionError>(
            &ValueType::Composite(union),
            &[],
            &types,
            &RecordOrders::new(),
            || Ok(()),
        )
        .expect("no stop")
        .expect("the union has a finite domain");
        assert_eq!(values.len(), 3);
        let Value::Union(empty_value) = &values[0] else {
            panic!("the nullary case is first")
        };
        assert_eq!(empty_value.member().variant(), empty.variant());
        assert!(empty_value.payload().is_empty());
        for (index, expected) in [(1, false), (2, true)] {
            let Value::Union(enabled_value) = &values[index] else {
                panic!("the payload case follows the nullary case")
            };
            assert_eq!(enabled_value.member().variant(), enabled.variant());
            assert!(
                matches!(enabled_value.payload(), [Value::Boolean(value)] if *value == expected)
            );
        }
    }

    /// FR-120-AC-22 / TC-1270: a tuple's finite domain is the ordered
    /// Cartesian product of its positions, with the first position most
    /// significant.
    #[trace("TC-1270", "FR-120-AC-22")]
    #[test]
    fn a_tuple_value_domain_is_the_ordered_product_of_its_positions() {
        let tuple = crate::test_ids::node_key([12]);
        let declaration = CompositeDeclaration::new(
            tuple.clone(),
            "Pair",
            CompositeShape::Tuple(vec![ValueType::Boolean, int(0, 1)]),
        );
        let types = environment([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(tuple.clone()), &types));
        let values = composite_values::<ModelKeyExpansionError>(
            &ValueType::Composite(tuple),
            &[],
            &types,
            &RecordOrders::new(),
            || Ok(()),
        )
        .expect("no stop")
        .expect("both positions have finite domains");
        assert_eq!(values.len(), 4);
        let rendered = values
            .iter()
            .map(|value| {
                let Value::Composite(tuple_value) = value else {
                    panic!("the tuple declaration yields tuple values")
                };
                let [
                    FieldValue::Present(Value::Boolean(first)),
                    FieldValue::Present(Value::Integer(second)),
                ] = tuple_value.slots()
                else {
                    panic!("both tuple positions retain their declared order")
                };
                (*first, integer_text(second))
            })
            .collect::<Vec<_>>();
        assert_eq!(
            rendered,
            [
                (false, "0".into()),
                (false, "1".into()),
                (true, "0".into()),
                (true, "1".into())
            ]
        );
    }

    /// FR-120's record form, written exactly: `type`, the DeclarationKey's
    /// RFC 8785 text as `name`, and one `{name, value}` entry per declared
    /// field with an absent optional field `null`.
    #[test]
    fn a_record_value_is_written_in_fr_120_s_record_form() {
        let (types, inner, _) = nested();
        let first = composite_values::<ModelKeyExpansionError>(
            &ValueType::Composite(inner.clone()),
            &[],
            &types,
            &RecordOrders::new(),
            || Ok(()),
        )
        .expect("no stop")
        .expect("a finite domain")
        .remove(0);
        let written = filament_canonical::to_vec(
            &typed(&first, &types),
            filament_canonical::Limits::new(u64::MAX),
        )
        .expect("encodes");
        assert_eq!(
            String::from_utf8(written).expect("UTF-8"),
            r#"{"fields":[{"name":"e","value":{"type":"boolean","value":false}},{"name":"o","value":null}],"name":"{\"node\":\"[2]\",\"package\":\"fixture\"}","type":"record"}"#
        );
    }

    /// FR-120-AC-28: an `OrderedSet<E>[0, N]` is every sequence of up to `N`
    /// distinct elements, by length and then lexicographically: 1 + 2 + 2
    /// for `Boolean` and `[0, 2]`, and 1 + 3 + 6 + 6 = 16 for `Int[0, 2]`
    /// with `[0, 3]` and with `[0, 5]`.
    #[trace("TC-1270", "FR-120-AC-28")]
    #[test]
    fn a_bounded_ordered_set_ranges_over_distinct_arrangements() {
        let ordered = |element: ValueType, max: u64| {
            collection_type(CollectionType::new(
                CollectionKind::OrderedSet,
                element,
                Some(CardinalityBound::new(0, max).expect("bound")),
            ))
        };
        // Each value's elements as text: a value's `Debug` names only its kind.
        let render = |value_type: &ValueType| -> Vec<Vec<String>> {
            let domain =
                of(value_type, &[], &types(), &RecordOrders::new()).expect("a finite domain");
            let values = (0..domain.size())
                .map(|index| match domain.at(index).expect("in range") {
                    Value::Collection(collection) => collection
                        .elements()
                        .iter()
                        .map(|element| match element {
                            Value::Boolean(flag) => flag.to_string(),
                            Value::Integer(integer) => integer_text(integer),
                            other => panic!("expected a scalar element, got {other:?}"),
                        })
                        .collect(),
                    other => panic!("expected an ordered set, got {other:?}"),
                })
                .collect();
            assert!(domain.at(domain.size()).is_none());
            values
        };
        let booleans = render(&ordered(ValueType::Boolean, 2));
        assert_eq!(booleans.len(), 5);
        assert_eq!(
            booleans,
            [
                vec![],
                vec!["false".to_owned()],
                vec!["true".to_owned()],
                vec!["false".to_owned(), "true".to_owned()],
                vec!["true".to_owned(), "false".to_owned()]
            ]
        );
        let small = render(&ordered(int(0, 2), 3));
        assert_eq!(small.len(), 16);
        let order: Vec<String> = small.iter().map(|value| value.concat()).collect();
        let wide: Vec<String> = render(&ordered(int(0, 2), 5))
            .iter()
            .map(|value| value.concat())
            .collect();
        assert_eq!(wide, order);
        assert_eq!(
            order,
            [
                "", "0", "1", "2", "01", "02", "10", "12", "20", "21", "012", "021", "102", "120",
                "201", "210"
            ]
        );
    }

    /// FR-120-AC-28: an `OrderedSet` whose size does not fit in 128 bits
    /// saturates at `u128::MAX`, which exceeds every limit, rather than
    /// wrapping to a small size.
    #[trace("TC-1270", "FR-120-AC-28")]
    #[test]
    fn an_overflowing_ordered_set_size_saturates() {
        let huge = sum(&Integer::from(u64::MAX), &Integer::from(u64::MAX));
        let element = ValueType::Int(interval(Integer::from(0_i64), huge));
        let ordered = collection_type(CollectionType::new(
            CollectionKind::OrderedSet,
            element,
            Some(CardinalityBound::new(0, 4).expect("bound")),
        ));
        let domain = of(&ordered, &[], &types(), &RecordOrders::new()).expect("a finite domain");
        assert_eq!(domain.size(), u128::MAX);
        // Within 128 bits the sum is exact: 1 + 3 + 3 * 2 + 3 * 2 * 1.
        let small = collection_type(CollectionType::new(
            CollectionKind::OrderedSet,
            int(0, 2),
            Some(CardinalityBound::new(0, 4).expect("bound")),
        ));
        let exact = of(&small, &[], &types(), &RecordOrders::new()).expect("finite");
        assert_eq!(exact.size(), 16);
    }

    /// FR-120-AC-26 / TC-1270: a multiset count whose pool addition exceeds
    /// `u128` saturates instead of panicking in a debug build.
    #[trace("TC-1270", "FR-120-AC-26")]
    #[test]
    fn a_multiset_count_near_the_type_limit_saturates() {
        assert_eq!(combinations(u128::MAX, 2, true), u128::MAX);
    }

    /// FR-120-AC-26 / TC-1270: a one-value domain has exactly one multiset at
    /// every cardinality, including when forming the stars-and-bars pool
    /// would overflow `u128`.
    #[trace("TC-1270", "FR-120-AC-26")]
    #[test]
    fn a_single_value_multiset_count_does_not_overflow() {
        assert_eq!(combinations(1, u128::MAX, true), 1);
    }

    /// FR-120-AC-26 / TC-1270: division before multiplication avoids
    /// saturating an exact binomial coefficient whose unreduced product is too
    /// large for `u128`.
    #[trace("TC-1270", "FR-120-AC-26")]
    #[test]
    fn a_binomial_coefficient_can_fit_after_reducing_its_factors() {
        let base = (1_u128 << 64) + 1;
        let expected = (1_u128 << 127) + (1_u128 << 63);
        assert_eq!(combinations(base, 2, false), expected);
    }

    /// FR-120-AC-28: a `Map<K, V>[min, max]` holds the sum over entry counts
    /// `k` of C(`|K|`, `k`) * `|V|`^`k` values, counted without enumeration
    /// and saturating rather than wrapping.
    #[trace("TC-1270", "FR-120-AC-28")]
    #[test]
    fn a_bounded_map_counts_its_entries_by_key_subsets_and_values() {
        let map = |keys: ValueType, values: ValueType, min: u64, max: u64| {
            map_type(
                filament_exact::MapType::new(
                    keys,
                    values,
                    Some(CardinalityBound::new(min, max).expect("ordered")),
                )
                .expect("a leaf key"),
            )
        };
        let size = |value: &ValueType| map_size(value, &[], &types(), &RecordOrders::new());
        // |K| = 3, |V| = 2: 1 + 3*2 + 3*4 = 19.
        assert_eq!(size(&map(int(0, 2), ValueType::Boolean, 0, 2)), Some(19));
        // A lower bound drops the smaller entry counts: 6 + 12.
        assert_eq!(size(&map(int(0, 2), ValueType::Boolean, 1, 2)), Some(18));
        // More entries than keys add nothing.
        assert_eq!(size(&map(int(0, 1), ValueType::Boolean, 0, 5)), Some(9));
        // A key or value with no finite domain, or an unbounded map, has no size.
        assert_eq!(
            size(&map(ValueType::String, ValueType::Boolean, 0, 2)),
            None
        );
        assert_eq!(size(&ValueType::Boolean), None);
        // Overflow saturates.
        let wide = ValueType::Int(interval(Integer::from(0_i64), Integer::from(u64::MAX)));
        assert_eq!(size(&map(copy(&wide), wide, 0, 40)), Some(u128::MAX));
        // A declared bound far above the key count costs no more than the keys:
        // 1 + 2*2 + 1*4 = 9 for two Boolean keys and two values.
        let started = std::time::Instant::now();
        for upper in [10_000_000, u64::MAX] {
            assert_eq!(
                size(&map(ValueType::Boolean, ValueType::Boolean, 0, upper)),
                Some(9)
            );
        }
        let wide_keys =
            ValueType::Int(interval(Integer::from(0_i64), Integer::from(9_999_999_i64)));
        assert_eq!(
            size(&map(wide_keys, ValueType::Boolean, 0, u64::MAX)),
            Some(u128::MAX)
        );
        assert!(started.elapsed() < std::time::Duration::from_secs(5));
        // A bound that excludes the large terms does not saturate: 200 keys
        // and one value held to exactly 200 entries is one map, and a lower
        // bound above the key count leaves none.
        let keys200 = ValueType::Int(interval(Integer::from(0_i64), Integer::from(199_i64)));
        let one_value = ValueType::Int(interval(Integer::from(0_i64), Integer::from(0_i64)));
        assert_eq!(
            size(&map(copy(&keys200), copy(&one_value), 200, 200)),
            Some(1)
        );
        assert_eq!(size(&map(keys200, one_value, 201, 300)), Some(0));
    }

    /// FR-190-AC-18: the unranked Text domains use exact profile lengths and
    /// FR-804 prefix-first scalar or UTF-8 byte order.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-18")]
    #[test]
    fn text_domains_unrank_unicode_and_binary_utf8_prefixes() {
        let text = |max, profile| {
            of(
                &ValueType::Text(TextType::new(0, max, profile).expect("Text bounds")),
                &[],
                &types(),
                &RecordOrders::new(),
            )
            .expect("finite Text domain")
        };
        let unicode = text(2, filament_exact::TextProfile::UnicodeScalars);
        assert_eq!(unicode.size(), 1_236_687_452_161);
        let text_at = |domain: &Domain, index| match domain.at(index) {
            Some(Value::Text(text)) => text.retained().to_owned(),
            value => panic!("expected Text at {index}, got {value:?}"),
        };
        assert_eq!(text_at(&unicode, 0), "");
        assert_eq!(text_at(&unicode, 1), "\0");
        assert_eq!(text_at(&unicode, 2), "\0\0");
        assert_eq!(text_at(&unicode, 3), "\0\u{1}");
        assert_eq!(text_at(&unicode, 1_112_066), "\u{1}");
        assert_eq!(text_at(&unicode, 61_492_746_241), "\u{e000}");
        assert_eq!(text_at(&unicode, 1_236_687_452_160), "\u{10ffff}\u{10ffff}");
        assert_eq!(text_at(&unicode, 968_414_557_300), "\u{d51a9}\u{87ac9}");

        let binary = text(3, filament_exact::TextProfile::BinaryUtf8);
        assert_eq!(binary.size(), 2_668_545);
        assert_eq!(text_at(&binary, 18_434), "\u{1}");
        assert_eq!(text_at(&binary, 2_359_425), "\u{80}");
        assert_eq!(text_at(&binary, 2_607_105), "\u{800}");
        assert_eq!(text_at(&binary, 2_668_544), "\u{ffff}");

        let single = |profile| {
            of(
                &ValueType::Text(TextType::new(0, 1, profile).expect("Text bounds")),
                &[],
                &types(),
                &RecordOrders::new(),
            )
            .expect("finite one-scalar Text domain")
        };
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::UnicodeScalars), 193),
            "\u{c0}"
        );
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::Nfc), 193),
            "\u{c0}"
        );
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::Nfd), 193),
            "\u{c6}"
        );
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::Nfc), 161),
            "\u{a0}"
        );
        assert_eq!(
            text_at(&single(filament_exact::TextProfile::Nfkc), 161),
            "\u{a1}"
        );

        let nfc = text(2, filament_exact::TextProfile::Nfc);
        for index in [0, 1, 2, 3, 4, nfc.size() / 2, nfc.size() - 1] {
            let value = text_at(&nfc, index);
            assert!(value.chars().eq(value.chars().nfc()));
        }
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::roomy::{
        clock_reference_paths, environment, of_with_clocks, option_type, Enumerated,
    };
    use super::{enumerable, RecordOrders};
    use filament_exact::{Value, ValueType};
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference carrier is not enumerated by the
    /// ordinary domain; its identities come from the clock-reference domain.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_is_not_ordinarily_enumerable() {
        assert!(!enumerable(&ValueType::ClockReference));
        assert!(!enumerable(&option_type(ValueType::ClockReference)));
    }

    /// The checked ClockReference type ranges over the canonical identities
    /// supplied by the model system and produces kernel ClockReference values.
    #[trace("FR-106-AC-80", "TC-3084")]
    #[test]
    fn kernel_clock_reference_domain_contains_the_supplied_place_values() {
        let Value::ClockReference(expected) = crate::test_clock_reference::clock_reference_of("x")
        else {
            panic!("a clock-reference fixture");
        };
        let types = environment([], []).expect("an empty environment admits");
        let domain = of_with_clocks(
            &ValueType::ClockReference,
            &[],
            std::slice::from_ref(&expected),
            &types,
            &RecordOrders::new(),
        )
        .expect("the model supplies a finite ClockReference domain");
        assert_eq!(domain.size(), 1);
        let Some(Value::ClockReference(actual)) = domain.at(0) else {
            panic!("the candidate is a kernel ClockReference value");
        };
        assert_eq!(actual, expected);
        assert!(domain.at(1).is_none());
        assert_eq!(
            clock_reference_paths(&option_type(ValueType::ClockReference), &types),
            vec![vec![0]],
            "ClockReference remains discoverable through its option wrapper"
        );
    }
}

/// The walks of this module at depth: values and types built in code, each
/// run on a 512 KiB stack, where the recursive walks overflowed.
#[cfg(test)]
mod oracle_tests;

#[cfg(test)]
mod deep_tests {
    use super::roomy::{
        clock_reference_paths, collection_type, composite, composite_values, copy, enumerable_in,
        environment, finite, map_size, map_size_with_clocks, map_type, member as union_member, of,
        option_type, unenumerable_paths, Enumerated,
    };
    use super::*;
    use filament_exact::{CardinalityBound, CollectionType};
    use filament_semantic_value::declaration::FieldDeclaration;
    use ix_trace_rs::trace;

    const DEPTH: usize = 100_000;
    const DROP_DEPTH: usize = 1_000_000;

    fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("no overflow or panic on a 512 KiB stack")
    }

    fn bound(minimum: u64, maximum: u64) -> CardinalityBound {
        CardinalityBound::new(minimum, maximum).expect("a nonempty bound")
    }

    /// `depth` levels over `leaf`, alternating `Option<_>` and a sequence of
    /// zero or one element, so each level adds one value to the domain.
    fn option_and_sequence_chain(depth: usize, leaf: ValueType) -> ValueType {
        (0..depth).fold(leaf, |inner, level| {
            if level % 2 == 0 {
                option_type(inner)
            } else {
                collection_type(CollectionType::new(
                    CollectionKind::Sequence,
                    inner,
                    Some(bound(0, 1)),
                ))
            }
        })
    }

    fn key(at: usize) -> NodeKey {
        crate::test_ids::node_key(u64::try_from(at).expect("fits").to_le_bytes())
    }

    /// Records `R0 .. R{depth - 1}`, each with one required field holding the
    /// next; the last holds one optional field of `leaf`.
    fn record_chain(depth: usize, leaf: ValueType) -> TypeEnvironment {
        let declarations = (0..depth).map(|at| {
            let field = if at + 1 == depth {
                FieldDeclaration::new("leaf", copy(&leaf), Presence::Optional)
            } else {
                FieldDeclaration::new(
                    "next",
                    ValueType::Composite(key(at + 1)),
                    Presence::Required,
                )
            };
            CompositeDeclaration::new(key(at), "R", CompositeShape::Record(vec![field]))
        });
        environment(declarations, []).expect("the declarations admit")
    }

    /// FR-752-AC-9/10 (TC-902): a 100,000-level option and sequence chain
    /// builds its domain, counts it, unranks its deepest value, is classified
    /// enumerable and drops, on a 512 KiB stack.
    #[trace("FR-752-AC-9", "FR-752-AC-10", "TC-902")]
    #[test]
    fn a_deep_option_and_sequence_domain_runs_on_a_small_stack() {
        on_small_stack(|| {
            let types = environment([], []).expect("an empty environment admits");
            let value_type = option_and_sequence_chain(DEPTH, ValueType::Boolean);
            assert!(enumerable(&value_type));
            assert!(finite(&value_type, &types));
            assert!(unenumerable_paths(&value_type, &types).is_empty());
            let domain = of(&value_type, &[], &types, &RecordOrders::new()).expect("a domain");
            let len = domain.size();
            assert_eq!(len, 2 + DEPTH as u128);
            assert!(domain.at(len - 1).is_some(), "the deepest value unranks");
            assert!(domain.at(len).is_none(), "past the end");
            drop(domain);

            let unbounded = option_and_sequence_chain(DEPTH, ValueType::Integer);
            assert!(!enumerable(&unbounded));
            assert!(of(&unbounded, &[], &types, &RecordOrders::new()).is_none());
            assert_eq!(
                unenumerable_paths(&unbounded, &types),
                vec![Vec::<u32>::new()]
            );

            let clocked = option_and_sequence_chain(DEPTH, ValueType::ClockReference);
            assert_eq!(
                clock_reference_paths(&clocked, &types),
                vec![vec![0_u32; DEPTH]]
            );
        });
    }

    /// FR-120-AC-22 (TC-902): a chain of 100,000 records, each holding the
    /// next, builds its space, counts and unranks it, and names the one
    /// unenumerable leaf by its 100,000-step path, on a 512 KiB stack.
    #[trace("FR-120-AC-22", "TC-902")]
    #[test]
    fn a_deep_record_chain_space_runs_on_a_small_stack() {
        on_small_stack(|| {
            let root = ValueType::Composite(key(0));
            let types = record_chain(DEPTH, ValueType::Boolean);
            assert!(enumerable_in(&root, &types));
            assert!(unenumerable_paths(&root, &types).is_empty());
            let domain = of(&root, &[], &types, &RecordOrders::new()).expect("a domain");
            // The optional Boolean leaf: absent, false, true.
            assert_eq!(domain.size(), 3);
            assert!(domain.at(2).is_some());
            assert!(domain.at(3).is_none());
            let values = composite_values::<ModelKeyExpansionError>(
                &root,
                &[],
                &types,
                &RecordOrders::new(),
                || Ok(()),
            )
            .expect("no stop")
            .expect("a finite space");
            assert_eq!(values.len(), 3);
            drop(values);
            drop(domain);

            let types = record_chain(DEPTH, ValueType::Integer);
            assert!(!enumerable_in(&root, &types));
            assert!(of(&root, &[], &types, &RecordOrders::new()).is_none());
            assert_eq!(unenumerable_paths(&root, &types), vec![vec![0_u32; DEPTH]]);
        });
    }

    /// FR-752-AC-9/10 (TC-902): a map whose value type nests maps 100,000
    /// deep is counted without recursion (the count saturates), on a 512 KiB
    /// stack; a one-level map counts its entries exactly.
    #[trace("FR-752-AC-9", "FR-752-AC-10", "TC-902")]
    #[test]
    fn a_deep_map_chain_counts_on_a_small_stack() {
        let map = |values| {
            map_type(
                MapType::new(ValueType::Boolean, values, Some(bound(0, 1))).expect("a leaf key"),
            )
        };
        let types = environment([], []).expect("an empty environment admits");
        // No entry, or one of 2 keys with one of 2 values.
        assert_eq!(
            map_size(&map(ValueType::Boolean), &[], &types, &RecordOrders::new()),
            Some(5)
        );
        // 1 + 2 * 5.
        assert_eq!(
            map_size(
                &map(map(ValueType::Boolean)),
                &[],
                &types,
                &RecordOrders::new()
            ),
            Some(11)
        );
        assert_eq!(
            map_size(
                &map(map(ValueType::Integer)),
                &[],
                &types,
                &RecordOrders::new()
            ),
            None
        );
        on_small_stack(move || {
            let types = environment([], []).expect("an empty environment admits");
            let deep = (0..DEPTH).fold(ValueType::Boolean, |inner, _| map(inner));
            assert_eq!(
                map_size_with_clocks(&deep, &[], &[], &types, &RecordOrders::new()),
                Some(u128::MAX)
            );
        });
    }

    /// FR-356-AC-8: a 1,000,000-deep domain mixing options, plain spaces and
    /// record spaces drops on a 512 KiB stack.
    #[trace("FR-356-AC-8", "TC-902")]
    #[test]
    fn a_million_deep_domain_drops_on_a_small_stack() {
        on_small_stack(|| {
            let declaration = key(0);
            let mut domain = Domain::Boolean;
            for level in 0..DROP_DEPTH {
                domain = match level % 3 {
                    0 => Domain::Option {
                        payload_type: Arc::new(ValueType::Boolean),
                        inner: Box::new(domain),
                    },
                    1 => Domain::Space(Box::new(Space::Plain(domain))),
                    _ => Domain::Space(Box::new(Space::Composite {
                        declaration: declaration.clone(),
                        fields: vec![(false, Space::Plain(domain))],
                        order: vec![0],
                        selectors: None,
                    })),
                };
            }
            drop(domain);
            let mut space = Space::Enum(Vec::new());
            for _ in 0..DROP_DEPTH {
                space = Space::Union(vec![(union_member(&declaration, "Next"), vec![space])]);
            }
            drop(space);
        });
    }

    /// A record that holds an optional value of itself has no finite domain:
    /// the declaration is met again below itself through the option.
    #[test]
    fn a_record_nested_in_itself_through_an_option_has_no_domain() {
        let types = environment(
            [CompositeDeclaration::new(
                key(0),
                "Loop",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "next",
                    option_type(ValueType::Composite(key(0))),
                    Presence::Required,
                )]),
            )],
            [],
        )
        .expect("the declaration admits");
        let root = ValueType::Composite(key(0));
        assert!(of(&root, &[], &types, &RecordOrders::new()).is_none());
        assert!(!enumerable_in(&root, &types));
        assert_eq!(unenumerable_paths(&root, &types), vec![vec![0_u32]]);
    }

    /// The recursive body [`unenumerable_paths`] replaced, as the oracle.
    fn recursive_walk(
        value_type: &ValueType,
        types: &TypeEnvironment,
        path: &mut Vec<u32>,
        visiting: &mut Vec<NodeKey>,
        found: &mut Vec<Vec<u32>>,
    ) {
        match value_type {
            ValueType::Enum(_) => {}
            ValueType::Composite(declaration) => {
                if visiting.contains(declaration) {
                    return;
                }
                let Some(declared) = composite(types, declaration) else {
                    found.push(path.clone());
                    return;
                };
                let members: Vec<&ValueType> = match declared.shape() {
                    CompositeShape::Record(fields) => {
                        fields.iter().map(|field| field.value_type()).collect()
                    }
                    CompositeShape::Tuple(positions) => positions.iter().collect(),
                    CompositeShape::Union(members) => members
                        .iter()
                        .flat_map(UnionMemberDeclaration::positions)
                        .collect(),
                };
                visiting.push(declaration.clone());
                for (index, member) in members.into_iter().enumerate() {
                    let Ok(index) = u32::try_from(index) else {
                        break;
                    };
                    path.push(index);
                    recursive_walk(member, types, path, visiting, found);
                    path.pop();
                }
                visiting.pop();
            }
            other => {
                if of(other, &[], types, &RecordOrders::new()).is_none() {
                    found.push(path.clone());
                }
            }
        }
    }

    fn recursive_paths(value_type: &ValueType, types: &TypeEnvironment) -> Vec<Vec<u32>> {
        let mut found = Vec::new();
        recursive_walk(
            value_type,
            types,
            &mut Vec::new(),
            &mut Vec::new(),
            &mut found,
        );
        if found.is_empty() && !enumerable_in(value_type, types) {
            found.push(Vec::new());
        }
        found
    }

    /// The path-copying loop [`clock_reference_paths`] replaced, as the oracle.
    fn path_copying_clock_reference_paths(
        value_type: &ValueType,
        types: &TypeEnvironment,
    ) -> Vec<Vec<u32>> {
        let mut paths = Vec::new();
        let mut pending = vec![(value_type, Vec::new(), Vec::new())];
        while let Some((value_type, path, mut entered)) = pending.pop() {
            let children: Vec<&ValueType> = match value_type {
                ValueType::ClockReference => {
                    paths.push(path);
                    continue;
                }
                ValueType::Reference(target)
                    if fsl_semantics::model::clock_reference::is_clock_type(target) =>
                {
                    paths.push(path);
                    continue;
                }
                ValueType::Option(payload) => vec![payload],
                ValueType::Collection(collection) => vec![collection.element()],
                ValueType::Map(map) => vec![map.values()],
                ValueType::Composite(key) if !entered.contains(key) => {
                    entered.push(key.clone());
                    match composite(types, key).map(CompositeDeclaration::shape) {
                        Some(CompositeShape::Record(fields)) => {
                            fields.iter().map(|field| field.value_type()).collect()
                        }
                        Some(CompositeShape::Tuple(positions)) => positions.iter().collect(),
                        Some(CompositeShape::Union(members)) => members
                            .iter()
                            .flat_map(|member| member.positions())
                            .collect(),
                        None => Vec::new(),
                    }
                }
                _ => Vec::new(),
            };
            for (at, child) in children.into_iter().enumerate().rev() {
                let Ok(at) = u32::try_from(at) else {
                    continue;
                };
                let mut child_path = path.clone();
                child_path.push(at);
                pending.push((child, child_path, entered.clone()));
            }
        }
        paths
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("fits")).expect("fits")
        }
    }

    /// A random member type: a leaf, an unenumerable leaf, an option, a
    /// declared composite (cycles included) or an undeclared one.
    fn member(rng: &mut Rng, declarations: usize) -> ValueType {
        match rng.below(9) {
            0 => ValueType::Boolean,
            7 => ValueType::ClockReference,
            8 => option_type(ValueType::ClockReference),
            1 => ValueType::Integer,
            2 => option_type(ValueType::Composite(key(rng.below(declarations)))),
            3 => ValueType::Composite(key(declarations + 1)),
            _ => ValueType::Composite(key(rng.below(declarations))),
        }
    }

    /// FR-120-AC-22: on random environments of records, tuples and unions
    /// (with cycles, undeclared composites, unenumerable leaves and clock
    /// references), the unenumerable paths equal the recursive body's and the
    /// clock-reference paths equal the path-copying loop's, in order.
    #[trace("FR-120-AC-22", "TC-902")]
    #[test]
    fn unenumerable_paths_match_the_recursive_body() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let mut nonempty = 0;
        let mut clock_paths = 0;
        for _ in 0..2_000 {
            let declarations = 1 + rng.below(6);
            let declared = (0..declarations).map(|at| {
                let width = rng.below(4);
                let members: Vec<ValueType> =
                    (0..width).map(|_| member(&mut rng, declarations)).collect();
                let shape = match rng.below(3) {
                    0 => CompositeShape::Record(
                        members
                            .into_iter()
                            .enumerate()
                            .map(|(slot, value_type)| {
                                FieldDeclaration::new(
                                    format!("f{slot}"),
                                    value_type,
                                    Presence::Required,
                                )
                            })
                            .collect(),
                    ),
                    1 => CompositeShape::Tuple(members),
                    _ => CompositeShape::Union(vec![
                        UnionMemberDeclaration::from_verified(union_member(&key(at), "A"), members),
                        UnionMemberDeclaration::from_verified(
                            union_member(&key(at), "B"),
                            vec![member(&mut rng, declarations)],
                        ),
                    ]),
                };
                CompositeDeclaration::new(key(at), "T", shape)
            });
            let Ok(types) = environment(declared.collect::<Vec<_>>(), []) else {
                continue;
            };
            let root = member(&mut rng, declarations);
            let expected = recursive_paths(&root, &types);
            nonempty += usize::from(!expected.is_empty());
            assert_eq!(unenumerable_paths(&root, &types), expected);
            let clocks = path_copying_clock_reference_paths(&root, &types);
            clock_paths += usize::from(!clocks.is_empty());
            assert_eq!(clock_reference_paths(&root, &types), clocks);
        }
        assert!(
            nonempty > 200,
            "the generator finds unenumerable leaves: {nonempty}"
        );
        assert!(
            clock_paths > 100,
            "the generator finds clock references: {clock_paths}"
        );
    }
}
