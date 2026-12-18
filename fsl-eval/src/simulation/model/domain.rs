// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "Applications and transition identities": the finite value domain
//! of a declared type, indexed rather than materialized so a caller walks a
//! product of domains one element at a time.

use super::{ModelKeyError, ModelKeyExpansionError};
use filament_exact::{
    from_admitted, from_admitted_slots, ClockPlaceReference, CollectionKind, CollectionType,
    EnumMember, FieldValue, Integer, MapType, NodeKey, ObjectId, ObjectReference, OptionValue,
    Presence, TextType, UnionMember, UnionValue, Value, ValueType,
};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::declaration::{
    CompositeDeclaration, CompositeShape, TypeEnvironment, UnionMemberDeclaration,
};
use filament_walk::drop_children;
use fsl_foundation::walk::{fold, fold_with_funding, Entered, Fold, Kids};
use fsl_semantics::model::object_environment::{
    ReferenceOccurrence, ReferenceOriginProjectionError,
};
use ix_trace_rs::implements;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::convert::Infallible;
use std::marker::PhantomData;
use std::str::FromStr;
use std::sync::Arc;

#[path = "domain/arrangements.rs"]
mod arrangements_impl;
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
mod synthesis;
mod synthesis_text;
pub use synthesis::{finite_record_domain, FiniteRecordDomain};
mod order;
mod tester_quantity;
use order::{ChoiceValues, OrderValues};
pub(super) use tester_quantity::{finite_tester_domain, supports_carried_quantity};
#[cfg(test)]
mod value_tests;
pub(super) mod values;
#[cfg(test)]
mod work_tests;

pub(super) use super::clock_domain::{ClockSelectorMaxima, ClockTuples};

/// The original indexed native choices, with optional diagnostic provenance.
/// Columns are filtered together when a reference domain is constructed.
pub(super) struct ReferenceDomains<'a> {
    objects: &'a [ObjectReference],
    clocks: &'a [ClockPlaceReference],
    populations: Option<&'a [NodeKey]>,
    clock_populations: Option<&'a [NodeKey]>,
    tester_quantities: bool,
    fund: Option<&'a dyn Fn(usize, u64) -> Result<(), ReferenceOriginProjectionError>>,
    stopped: RefCell<Option<ModelKeyExpansionError>>,
    values: RefCell<Option<values::Values<'a>>>,
}

impl<'a> ReferenceDomains<'a> {
    pub(super) fn plain(objects: &'a [ObjectReference], clocks: &'a [ClockPlaceReference]) -> Self {
        Self {
            objects,
            clocks,
            populations: None,
            clock_populations: None,
            tester_quantities: false,
            fund: None,
            stopped: RefCell::new(None),
            values: RefCell::new(None),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    pub(super) fn attributed(
        objects: &'a [ObjectReference],
        populations: &'a [NodeKey],
        clocks: &'a [ClockPlaceReference],
        clock_populations: &'a [NodeKey],
        fund: &'a dyn Fn(usize, u64) -> Result<(), ReferenceOriginProjectionError>,
    ) -> Self {
        Self {
            objects,
            clocks,
            populations: Some(populations),
            clock_populations: Some(clock_populations),
            tester_quantities: false,
            fund: Some(fund),
            stopped: RefCell::new(None),
            values: RefCell::new(None),
        }
    }

    /// Fund the ORIGINAL unattributed domain inputs through the actual caller.
    /// The native initial-state generator supplies no field population column;
    /// an equal reference or its membership never creates one here.
    #[implements("FR-226-AC-13")]
    pub(super) fn unattributed_with_funding(
        objects: &'a [ObjectReference],
        clocks: &'a [ClockPlaceReference],
        fund: &'a dyn Fn(usize, u64) -> Result<(), ReferenceOriginProjectionError>,
    ) -> Self {
        Self {
            fund: Some(fund),
            ..Self::plain(objects, clocks)
        }
    }

    #[implements("FR-226-AC-13")]
    fn charge(&self, bytes: usize, work: u64) -> Option<()> {
        if self.stopped.borrow().is_some() {
            return None;
        }
        if let Some(fund) = self.fund {
            if let Err(error) = fund(bytes, work) {
                *self.stopped.borrow_mut() = Some(ModelKeyError::Origins(error).into());
                return None;
            }
        } else if let Some(values) = self.values.borrow_mut().as_mut() {
            values.work(work)?;
            values.storage(bytes)?;
        }
        Some(())
    }

    #[implements("FR-226-AC-13")]
    fn capacity<T>(&self, len: usize) -> Option<Vec<T>> {
        if self.values.borrow().is_none() && self.fund.is_none() {
            return Some(Vec::with_capacity(len));
        }
        let Some(bytes) = len.checked_mul(std::mem::size_of::<T>()) else {
            return self.stop(ModelKeyError::SizeOverflow.into());
        };
        self.charge(0, 1)?;
        let mut values = Vec::new();
        if len > values.capacity() {
            self.allocation(bytes)?;
            if values.try_reserve_exact(len).is_err() {
                return self.stop(
                    ModelKeyError::Origins(ReferenceOriginProjectionError::Allocation {
                        requested: bytes,
                    })
                    .into(),
                );
            }
        }
        Some(values)
    }

    #[implements("FR-226-AC-13")]
    fn push<T>(&self, values: &mut Vec<T>, ready: T) -> Option<()> {
        if self.values.borrow().is_none() && self.fund.is_none() {
            values.push(ready);
            return Some(());
        }
        self.room(values, 1)?;
        values.push(ready);
        Some(())
    }

    #[implements("FR-226-AC-13")]
    fn stop<T>(&self, original: ModelKeyExpansionError) -> Option<T> {
        let mut stopped = self.stopped.borrow_mut();
        if stopped.is_none() {
            *stopped = Some(original);
        }
        None
    }

    #[implements("FR-226-AC-13")]
    fn allocation(&self, requested: usize) -> Option<()> {
        if self.stopped.borrow().is_some() {
            return None;
        }
        match self.values.borrow_mut().as_mut() {
            Some(values) => values.allocation(requested),
            None if self.fund.is_none() => Some(()),
            None => self.stop(ModelKeyExpansionError::Expansion(super::walk::stop(
                super::BROKEN,
            ))),
        }
    }

    #[implements("FR-226-AC-13")]
    fn field_step(&self, name: &str) -> Option<PathStep> {
        let mut admission = self.values.borrow_mut();
        match (self.fund, admission.as_mut()) {
            (Some(fund), Some(values)) => match copy_origin_field(name, fund, values) {
                Ok(step) => Some(step),
                Err(original) => self.stop(original),
            },
            (None, Some(values)) => values.text(name).map(PathStep::Field),
            // Original ordinary metadata cloning has no diagnostic callbacks.
            // Keep the actual declaration's names for a later paid traversal.
            (None, None) => Some(PathStep::Field(name.to_owned())),
            (Some(_), None) => self.stop(ModelKeyExpansionError::Expansion(super::walk::stop(
                super::BROKEN,
            ))),
        }
    }

    fn value_type_copy(&self, value_type: &ValueType) -> Option<()> {
        if let Some(values) = self.values.borrow_mut().as_mut() {
            values.type_copy(value_type)?;
        }
        Some(())
    }

    fn node_copy_room(&self, node: &NodeKey) -> Option<()> {
        if let Some(values) = self.values.borrow_mut().as_mut() {
            values.node_copy_room(node)?;
        }
        Some(())
    }

    fn composite<'t>(
        &self,
        types: &'t TypeEnvironment,
        key: &NodeKey,
    ) -> Option<&'t CompositeDeclaration> {
        match self.values.borrow_mut().as_mut() {
            Some(values) => values.composite(types, key)?,
            None => types.composite(key.clone()),
        }
    }

    fn is_clock_type(&self, target: &filament_exact::EffectiveId) -> Option<bool> {
        match self.values.borrow_mut().as_mut() {
            Some(values) => values.is_clock_type(target),
            None => Some(fsl_semantics::model::clock_reference::is_clock_type(target)),
        }
    }

    fn conforms(
        &self,
        types: &TypeEnvironment,
        sub: &filament_exact::EffectiveId,
        sup: &filament_exact::EffectiveId,
    ) -> Option<bool> {
        match self.values.borrow_mut().as_mut() {
            Some(values) => values.conforms(types, sub, sup),
            None => Some(types.conforms(sub.clone(), sup.clone())),
        }
    }

    fn union_member_copy(&self, member: &UnionMember) -> Option<UnionMember> {
        if let Some(values) = self.values.borrow_mut().as_mut() {
            values.variant_copy(member.variant())?;
            values.node_copy_room(member.declaration())?;
            values.text_room(member.identifier())?;
        }
        Some(member.clone())
    }

    #[implements("FR-226-AC-13")]
    fn room<T>(&self, values: &mut Vec<T>, additional: usize) -> Option<()> {
        if self.stopped.borrow().is_some() {
            return None;
        }
        let Some(required) = values.len().checked_add(additional) else {
            return self.stop(ModelKeyError::SizeOverflow.into());
        };
        // Keep the original ordinary spare-capacity path and poll policy.
        if self.fund.is_none() && self.values.borrow().is_none() && required <= values.capacity() {
            return Some(());
        }
        if additional == 0 {
            return Some(());
        }
        let Some(initialized) = additional.checked_mul(std::mem::size_of::<T>()) else {
            return self.stop(ModelKeyError::SizeOverflow.into());
        };
        let Some(requested) = required.checked_mul(std::mem::size_of::<T>()) else {
            return self.stop(ModelKeyError::SizeOverflow.into());
        };
        self.charge(initialized, 1)?;
        if required > values.capacity() {
            self.allocation(requested)?;
            if values.try_reserve_exact(additional).is_err() {
                return self.stop(
                    ModelKeyError::Origins(ReferenceOriginProjectionError::Allocation {
                        requested,
                    })
                    .into(),
                );
            }
        }
        Some(())
    }

    #[implements("FR-226-AC-13")]
    fn finish<T>(&self, value: Option<T>) -> Result<Option<T>, ModelKeyExpansionError> {
        match self.stopped.borrow_mut().take() {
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
        self.charge(std::mem::size_of::<Domain>(), 1)?;
        self.allocation(std::mem::size_of::<Domain>())?;
        let inner = Box::new(inner);
        Some(Domain::Attributed {
            inner,
            populations: origins,
        })
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn fold_event(
    values: &mut values::Values<'_>,
    request: filament_exact::ValueFundingRequest,
) -> Result<(), ()> {
    if values.stopped.is_some() {
        return Err(());
    }
    fsl_foundation::budget::admit_value_funding_request(
        request,
        values.budget,
        &mut || ModelKeyError::Denied,
        &mut || ModelKeyError::SizeOverflow,
    )
    .map_err(|original| {
        if values.stopped.is_none() {
            values.stopped = Some(original.into());
        }
    })
}

fn fold_overflow(values: &mut values::Values<'_>) {
    if values.stopped.is_none() {
        values.stopped = Some(ModelKeyError::SizeOverflow.into());
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn fold_native_failure(
    values: &mut values::Values<'_>,
    original: filament_exact::ValueFundingError<()>,
) {
    use filament_exact::ValueFundingError;
    let native = match original {
        ValueFundingError::Policy(()) => {
            debug_assert!(
                values.stopped.is_some(),
                "the original callback stores its error before unwind"
            );
            return;
        }
        ValueFundingError::Allocation { requested } => ValueFundingError::Allocation { requested },
        ValueFundingError::Capacity { requested } => ValueFundingError::Capacity { requested },
    };
    if values.stopped.is_none() {
        // ValueFundingError is the public neutral IdentityCopyError alias.
        values.stopped = Some(values.budget.preserve_identity_copy_failure(native));
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn fold_values<F: Fold>(
    site: &mut F,
    root: F::Node,
    values: &RefCell<&mut values::Values<'_>>,
) -> Option<F::Out> {
    let result = fold_with_funding(
        site,
        root,
        &|request| fold_event(&mut values.borrow_mut(), request),
        &|| fold_overflow(&mut values.borrow_mut()),
    );
    match result {
        Ok(result) => result.ok(),
        Err(original) => {
            fold_native_failure(&mut values.borrow_mut(), original);
            None
        }
    }
}

fn fold_choice<F: Fold>(
    site: &mut F,
    root: F::Node,
    values: &RefCell<ChoiceValues<'_, '_>>,
) -> Option<F::Out> {
    let result = fold_with_funding(
        site,
        root,
        &|request| values.borrow_mut().fold_event(request),
        &|| values.borrow_mut().fold_overflow(),
    );
    match result {
        Ok(result) => result.ok(),
        Err(original) => {
            values.borrow_mut().fold_failure(original);
            None
        }
    }
}

impl ReferenceDomains<'_> {
    fn fold<F: Fold>(&self, site: &mut F, root: F::Node) -> Option<F::Out> {
        if self.values.borrow().is_none() && self.fund.is_none() {
            return fold(site, root).ok();
        }
        if self.values.borrow().is_none() {
            return self.stop(ModelKeyExpansionError::Expansion(super::walk::stop(
                super::BROKEN,
            )));
        }
        let result = fold_with_funding(
            site,
            root,
            &|request| {
                let mut values = self.values.borrow_mut();
                fold_event(
                    values
                        .as_mut()
                        .expect("the constructor installed its actual admission"),
                    request,
                )
            },
            &|| {
                let mut values = self.values.borrow_mut();
                fold_overflow(
                    values
                        .as_mut()
                        .expect("the constructor installed its actual admission"),
                )
            },
        );
        match result {
            Ok(result) => result.ok(),
            Err(original) => {
                let mut values = self.values.borrow_mut();
                fold_native_failure(
                    values
                        .as_mut()
                        .expect("the original constructor admission remains installed"),
                    original,
                );
                None
            }
        }
    }
}

/// Diagnostic paths are produced by the native chooser itself, before the
/// chosen value is available. The ordinary chooser has no collector.
struct ChoiceOrigins<'a, 'b, 'v> {
    path: Vec<PathStep>,
    references: Vec<ReferenceOccurrence>,
    fund: Option<&'a dyn Fn(usize, u64) -> Result<(), ReferenceOriginProjectionError>>,
    stopped: Option<ModelKeyExpansionError>,
    values: &'a RefCell<ChoiceValues<'b, 'v>>,
}

impl<'a, 'b, 'v> ChoiceOrigins<'a, 'b, 'v> {
    #[implements("FR-226-AC-13")]
    fn charge(&mut self, bytes: usize, work: u64) -> Option<()> {
        if self.stopped.is_some() {
            return None;
        }
        let Some(fund) = self.fund else {
            return Some(());
        };
        match fund(bytes, work) {
            Ok(()) => Some(()),
            Err(error) => {
                self.stopped = Some(ModelKeyError::Origins(error).into());
                None
            }
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn reference(&mut self, population: &NodeKey) -> Option<()> {
        let Some(fund) = self.fund else {
            return Some(());
        };
        self.charge(0, 1)?;
        self.charge(0, 1)?;
        let mut funding = self.values.borrow_mut();
        let ChoiceValues::Diagnostic(values) = &mut *funding else {
            return None;
        };
        let mut path = values.capacity(self.path.len())?;
        for step in &self.path {
            values.work(1)?;
            match copy_origin_step(step, fund, values) {
                Ok(step) => values.push(&mut path, step)?,
                Err(error) => {
                    self.stopped = Some(error);
                    return None;
                }
            }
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

fn value_work(origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>, work: u64) -> Option<()> {
    if let Some(mut values) = origins
        .as_deref_mut()
        .map(|origins| origins.values.borrow_mut())
    {
        values.work(work)?;
    }
    Some(())
}

fn value_visit(origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>) -> Option<()> {
    if let Some(origins) = origins.as_deref_mut() {
        origins.values.borrow_mut().visit()?;
    }
    Some(())
}

#[implements("FR-226-AC-13")]
fn value_capacity<T>(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    len: usize,
) -> Option<Vec<T>> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().capacity(len),
        None => Some(Vec::new()),
    }
}

#[implements("FR-226-AC-13")]
fn value_push<T>(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    values: &mut Vec<T>,
    ready: T,
) -> Option<()> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().push(values, ready),
        None => {
            values.push(ready);
            Some(())
        }
    }
}

// The only bulk initializers here are known immediate primitive constants
// (None, zero Integer/u64). No fallible child work follows grant before fill.
#[implements("FR-226-AC-13")]
fn value_bulk_resize<T>(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    values: &mut Vec<T>,
    len: usize,
    ready: fn() -> T,
) -> Option<()> {
    let new = len.saturating_sub(values.len());
    value_work(origins, u64::try_from(new).ok()?)?;
    value_room(origins, values, new)?;
    values.resize_with(len, ready);
    Some(())
}

fn value_payload(origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>) -> Option<()> {
    if let Some(mut values) = origins
        .as_deref_mut()
        .map(|origins| origins.values.borrow_mut())
    {
        values.payload()?;
    }
    Some(())
}

fn value_type_copy(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    value_type: &ValueType,
) -> Option<ValueType> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().copy_type(value_type),
        None => Some(value_type.clone()),
    }
}

fn value_copy(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    value: &Value,
) -> Option<Value> {
    match origins
        .as_deref_mut()
        .map(|origins| origins.values.borrow_mut())
    {
        Some(mut values) => values.copied_value(value),
        None => Some(value.clone()),
    }
}

#[implements("FR-226-AC-13")]
fn value_integer_add(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    left: &Integer,
    right: &Integer,
) -> Option<Integer> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().integer_add(left, right),
        None => Some(left.add(right)),
    }
}

#[implements("FR-226-AC-13")]
fn value_integer_mul(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    left: &Integer,
    right: &Integer,
) -> Option<Integer> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().integer_mul(left, right),
        None => Some(left.mul(right)),
    }
}

#[implements("FR-226-AC-13")]
fn value_integer_sub(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    left: &Integer,
    right: &Integer,
) -> Option<Integer> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().integer_sub(left, right),
        None => Some(left.sub(right)),
    }
}

#[implements("FR-226-AC-13")]
fn value_integer_pow(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    value: &Integer,
    exponent: &Integer,
) -> Option<Integer> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().integer_pow(value, exponent),
        None => Some(value.pow(exponent)),
    }
}

#[implements("FR-226-AC-13")]
fn value_integer_div_mod_floor(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    value: &Integer,
    divisor: filament_exact::NonZeroInteger<'_>,
) -> Option<(Integer, Integer)> {
    match origins.as_deref_mut() {
        Some(origins) => origins
            .values
            .borrow_mut()
            .integer_div_mod_floor(value, divisor),
        None => Some(value.div_mod_floor(divisor)),
    }
}

#[implements("FR-226-AC-13")]
fn value_integer_order(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    left: &Integer,
    right: &Integer,
) -> Option<std::cmp::Ordering> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().integer_order(left, right),
        None => Some(left.cmp(right)),
    }
}

#[implements("FR-226-AC-13")]
fn value_room<T>(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    values: &mut Vec<T>,
    additional: usize,
) -> Option<()> {
    match origins.as_deref_mut() {
        Some(origins) => origins.values.borrow_mut().room(values, additional),
        None => Some(()),
    }
}

fn value_integer_copy(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    value: &Integer,
) -> Option<Integer> {
    match origins
        .as_deref_mut()
        .map(|origins| origins.values.borrow_mut())
    {
        Some(mut values) => values.integer_copy(value),
        None => Some(value.clone()),
    }
}

fn value_push_char(
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
    text: &mut String,
    character: char,
) -> Option<()> {
    match origins
        .as_deref_mut()
        .map(|origins| origins.values.borrow_mut())
    {
        Some(mut values) => values.push_char(text, character),
        None => {
            text.push(character);
            Some(())
        }
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-9")]
fn copy_origin_step(
    step: &PathStep,
    fund: &dyn Fn(usize, u64) -> Result<(), ReferenceOriginProjectionError>,
    values: &mut values::Values<'_>,
) -> Result<PathStep, ModelKeyExpansionError> {
    match step {
        PathStep::Field(name) => copy_origin_field(name, fund, values),
        PathStep::Index(index) => Ok(PathStep::Index(*index)),
        PathStep::OptionValue => Ok(PathStep::OptionValue),
    }
}

#[implements("FR-226-AC-13")]
fn copy_origin_field(
    name: &str,
    fund: &dyn Fn(usize, u64) -> Result<(), ReferenceOriginProjectionError>,
    values: &mut values::Values<'_>,
) -> Result<PathStep, ModelKeyExpansionError> {
    let work = u64::try_from(name.len()).map_err(|_| ModelKeyError::SizeOverflow)?;
    fund(name.len(), work).map_err(ModelKeyError::Origins)?;
    let mut copy = String::new();
    if !name.is_empty() {
        let result = values.allocation(name.len());
        values.required(result)?;
    }
    copy.try_reserve_exact(name.len()).map_err(|_| {
        ModelKeyError::Origins(ReferenceOriginProjectionError::Allocation {
            requested: name.len(),
        })
    })?;
    copy.push_str(name);
    Ok(PathStep::Field(copy))
}

/// Adapt a validated clock-place value to the common Reference domain form.
pub(super) fn clock_reference_as_object(
    reference: &ClockPlaceReference,
) -> Option<ObjectReference> {
    Some(ObjectReference::new(
        reference.universe().clone(),
        fsl_semantics::clock_reference_target(),
        ObjectId::new(reference.text()).ok()?,
    ))
}

/// Each record type's slot indices in declaration order, the first the most
/// significant component of its enumerated domain (FR-120, FR-215). A record
/// it does not list enumerates in slot order.
pub(crate) type RecordOrders = BTreeMap<NodeKey, Vec<usize>>;

/// The slot indices of each record of `types` in the declaration order
/// `declared` names its fields, then any slot it does not name in slot
/// order.
pub(crate) fn record_orders(
    types: &TypeEnvironment,
    declared: &BTreeMap<NodeKey, Vec<String>>,
) -> RecordOrders {
    declared
        .iter()
        .filter_map(|(declaration, names)| {
            let CompositeShape::Record(fields) = types.composite(declaration.clone())?.shape()
            else {
                return None;
            };
            let mut order: Vec<usize> = names
                .iter()
                .filter_map(|name| fields.iter().position(|field| field.name() == name))
                .collect();
            let rest: Vec<usize> = (0..fields.len())
                .filter(|slot| !order.contains(slot))
                .collect();
            order.extend(rest);
            Some((declaration.clone(), order))
        })
        .collect()
}

/// The composite declarations open on a walk's current path, innermost
/// last, with a set for the membership test so a deep path costs no
/// quadratic scan.
#[derive(Default)]
struct OpenDeclarations {
    path: Vec<NodeKey>,
    members: std::collections::BTreeSet<NodeKey>,
}

impl OpenDeclarations {
    fn contains(&self, declaration: &NodeKey) -> bool {
        self.members.contains(declaration)
    }

    fn push(&mut self, declaration: NodeKey) {
        self.members.insert(declaration.clone());
        self.path.push(declaration);
    }

    fn pop(&mut self) {
        if let Some(declaration) = self.path.pop() {
            self.members.remove(&declaration);
        }
    }
}

/// Positions of clock-reference leaves from the SAME original Fold.
pub(super) fn clock_reference_paths(
    value_type: &ValueType,
    types: &TypeEnvironment,
) -> Vec<Vec<u32>> {
    let mut site = ClockReferencePaths {
        types,
        path: Vec::new(),
        entered: OpenDeclarations::default(),
        paths: Vec::new(),
        values: None,
    };
    fold(&mut site, (value_type, None))
        .unwrap_or_else(|_| unreachable!("ordinary path collection has no admission"));
    site.paths
}

pub(super) fn clock_reference_paths_with(
    value_type: &ValueType,
    types: &TypeEnvironment,
    admission: &mut values::Values<'_>,
) -> Option<Vec<Vec<u32>>> {
    let path = admission.capacity(0)?;
    let paths = admission.capacity(0)?;
    let values = RefCell::new(admission);
    let mut site = ClockReferencePaths {
        types,
        path,
        entered: OpenDeclarations::default(),
        paths,
        values: Some(&values),
    };
    fold_values(&mut site, (value_type, None), &values)?;
    Some(site.paths)
}

struct ClockReferencePaths<'t, 'a, 'b, 'v> {
    types: &'t TypeEnvironment,
    path: Vec<u32>,
    entered: OpenDeclarations,
    paths: Vec<Vec<u32>>,
    values: Option<&'a RefCell<&'b mut values::Values<'v>>>,
}

impl ClockReferencePaths<'_, '_, '_, '_> {
    fn work(&self) -> Option<()> {
        match self.values {
            Some(values) => values.borrow_mut().work(1),
            None => Some(()),
        }
    }
    fn push<T>(&self, list: &mut Vec<T>, ready: T) -> Option<()> {
        match self.values {
            Some(values) => values.borrow_mut().push(list, ready),
            None => {
                list.push(ready);
                Some(())
            }
        }
    }
    fn capacity<T>(&self, len: usize) -> Option<Vec<T>> {
        match self.values {
            Some(values) => values.borrow_mut().capacity(len),
            None => Some(Vec::new()),
        }
    }
    fn is_clock(&self, target: &filament_exact::EffectiveId) -> Option<bool> {
        match self.values {
            Some(values) => values.borrow_mut().is_clock_type(target),
            None => Some(fsl_semantics::model::clock_reference::is_clock_type(target)),
        }
    }
    fn open(&self, key: &NodeKey) -> Option<bool> {
        let Some(values) = self.values else {
            return Some(self.entered.contains(key));
        };
        self.work()?;
        let mut prior = self.entered.path.iter();
        loop {
            self.work()?;
            let Some(prior) = prior.next() else {
                return Some(false);
            };
            let mut values = values.borrow_mut();
            let compared =
                prior.compare_with_funding(key, &mut |event| fold_event(&mut values, event));
            match compared {
                Ok(order) if order.is_eq() => return Some(true),
                Ok(_) => {}
                Err(original) => {
                    fold_native_failure(&mut values, original);
                    return None;
                }
            }
        }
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
        self.work().ok_or(NoDomain)?;
        if let Some(index) = index {
            match self.values {
                Some(values) => values
                    .borrow_mut()
                    .push(&mut self.path, index)
                    .ok_or(NoDomain)?,
                None => self.path.push(index),
            }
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
            match self.values {
                Some(values) => values
                    .borrow_mut()
                    .push(&mut self.paths, path)
                    .ok_or(NoDomain)?,
                None => self.paths.push(path),
            }
        }
        let mut composite = false;
        let mut children = self.capacity(0).ok_or(NoDomain)?;
        match value_type {
            ValueType::Option(payload) => self.push(&mut children, &**payload).ok_or(NoDomain)?,
            ValueType::Collection(collection) => self
                .push(&mut children, collection.element())
                .ok_or(NoDomain)?,
            ValueType::Map(map) => self.push(&mut children, map.values()).ok_or(NoDomain)?,
            ValueType::Composite(key) if !self.open(key).ok_or(NoDomain)? => {
                match self.values {
                    Some(values) => {
                        let mut values = values.borrow_mut();
                        values.node_copy_room(key).ok_or(NoDomain)?;
                        let ready = key.clone();
                        values.push(&mut self.entered.path, ready).ok_or(NoDomain)?;
                    }
                    None => self.entered.push(key.clone()),
                }
                composite = true;
                let descriptor = match self.values {
                    Some(values) => values
                        .borrow_mut()
                        .composite(self.types, key)
                        .ok_or(NoDomain)?,
                    None => self.types.composite(key.clone()),
                };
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
        self.work().ok_or(NoDomain)?;
        if composite {
            if self.values.is_some() {
                self.entered.path.pop();
            } else {
                self.entered.pop();
            }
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
    ) -> Option<Self> {
        Self::of_with_clock_references(value_type, objects, &[], types, orders)
    }

    fn of_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        let references = ReferenceDomains::plain(objects, clock_references);
        Self::of_references(value_type, &references, types, orders)
    }

    #[implements("FR-120-AC-22", "FR-120-AC-23", "FR-120-AC-25", "FR-226-AC-9")]
    fn of_references(
        value_type: &ValueType,
        references: &ReferenceDomains<'_>,
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        let mut builder = Builder::new(references, types, orders);
        match references.fold(&mut builder, Want::Space(value_type))? {
            Built::Space(space) => Some(space),
            Built::Domain(_) => None,
        }
    }

    /// The value at `index`; `None` past the end.
    fn nth(&self, index: u128) -> Option<Value> {
        unrank(Ranked::Space(self, index), &mut TextCache::default())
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
        Domain::Boolean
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
    Option(std::borrow::Cow<'t, Arc<ValueType>>),
    /// A bounded collection's domain; its child is the element's domain.
    Collection(&'t CollectionType),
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
    visiting: OpenDeclarations,
}

impl ReferenceDomains<'_> {
    fn paid(&self) -> bool {
        self.fund.is_some() || self.values.borrow().is_some()
    }

    fn node_order(&self, left: &NodeKey, right: &NodeKey) -> Option<std::cmp::Ordering> {
        let mut held = self.values.borrow_mut();
        match held.as_mut() {
            Some(values) => {
                let result =
                    left.compare_with_funding(right, &mut |event| fold_event(values, event));
                match result {
                    Ok(order) => Some(order),
                    Err(original) => {
                        fold_native_failure(values, original);
                        None
                    }
                }
            }
            None if self.fund.is_none() => Some(left.cmp(right)),
            None => self.stop(ModelKeyExpansionError::Expansion(super::walk::stop(
                super::BROKEN,
            ))),
        }
    }

    fn text_order(&self, left: &str, right: &str) -> Option<std::cmp::Ordering> {
        let mut held = self.values.borrow_mut();
        match held.as_mut() {
            Some(values) => {
                let result = filament_exact::compare_bytes_with_funding(
                    left.as_bytes(),
                    right.as_bytes(),
                    &mut |event| fold_event(values, event),
                );
                match result {
                    Ok(order) => Some(order),
                    Err(original) => {
                        fold_native_failure(values, original);
                        None
                    }
                }
            }
            None if self.fund.is_none() => Some(left.cmp(right)),
            None => self.stop(ModelKeyExpansionError::Expansion(super::walk::stop(
                super::BROKEN,
            ))),
        }
    }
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
        }
    }

    fn open(&self, declaration: &NodeKey) -> Option<bool> {
        if !self.references.paid() {
            return Some(self.visiting.contains(declaration));
        }
        self.references.charge(0, 1)?;
        let mut open = self.visiting.path.iter();
        loop {
            self.references.charge(0, 1)?;
            let Some(previous) = open.next() else {
                return Some(false);
            };
            if self.references.node_order(previous, declaration)?.is_eq() {
                return Some(true);
            }
        }
    }

    fn push_open(&mut self, declaration: &NodeKey) -> Option<()> {
        if self.references.paid() {
            self.references.node_copy_room(declaration)?;
            let ready = declaration.clone();
            self.references.push(&mut self.visiting.path, ready)
        } else {
            self.visiting.push(declaration.clone());
            Some(())
        }
    }

    fn pop_open(&mut self) -> Option<()> {
        self.references.charge(0, 1)?;
        if self.references.paid() {
            self.visiting.path.pop();
        } else {
            self.visiting.pop();
        }
        Some(())
    }

    fn boxed<T>(&self, value: T) -> Option<Box<T>> {
        self.references.charge(std::mem::size_of::<T>(), 1)?;
        self.references.allocation(std::mem::size_of::<T>())?;
        Some(Box::new(value))
    }

    fn domain<'t>(
        &mut self,
        value_type: &'t ValueType,
        kids: &mut Kids<'_, '_, Want<'t>>,
    ) -> Result<Entered<Building<'t>, Built>, NoDomain>
    where
        'a: 't,
    {
        self.references.charge(0, 1).ok_or(NoDomain)?;
        let leaf = |domain| Ok(Entered::Done(Built::Domain(domain)));
        match value_type {
            ValueType::Boolean => leaf(Domain::Boolean),
            ValueType::BoundedQuantity(bounds) => leaf(self.references.singleton_quantity(bounds)?),
            ValueType::CarriedQuantity(carried) => leaf(self.carried_quantity(carried)?),
            ValueType::Text(text_type) => leaf(Domain::Text(*text_type)),
            ValueType::Int(interval) => {
                let (span, lower) = match self.references.values.borrow_mut().as_mut() {
                    Some(values) => {
                        let difference = values
                            .integer_sub(interval.upper(), interval.lower())
                            .ok_or(NoDomain)?;
                        (
                            values
                                .integer_add(&difference, &Integer::one())
                                .ok_or(NoDomain)?,
                            values.integer_copy(interval.lower()).ok_or(NoDomain)?,
                        )
                    }
                    None => (
                        interval.upper().sub(interval.lower()).add(&Integer::one()),
                        interval.lower().clone(),
                    ),
                };
                let length = match self.references.values.borrow_mut().as_mut() {
                    Some(values) => values.integer_u64(&span).ok_or(NoDomain)?,
                    None => span.to_u64(),
                };
                leaf(Domain::Int {
                    lower,
                    len: length.map_or(u128::MAX, u128::from),
                })
            }
            ValueType::Option(payload) => {
                let payload_type = if self.references.paid() {
                    self.references
                        .value_type_copy(value_type)
                        .ok_or(NoDomain)?;
                    std::borrow::Cow::Owned(Arc::clone(payload))
                } else {
                    std::borrow::Cow::Borrowed(payload)
                };
                kids.try_push(Want::Domain(payload)).map_err(|_| NoDomain)?;
                Ok(Entered::Open(Building::Option(payload_type)))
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
                        let copied = match self.references.values.borrow_mut().as_mut() {
                            Some(values) => {
                                values.clock_as_object(reference, target).ok_or(NoDomain)?
                            }
                            None => clock_reference_as_object(reference).ok_or(NoDomain)?,
                        };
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
                    self.references.charge(0, 1).ok_or(NoDomain)?;
                    let mut rows = self.references.objects.iter().enumerate();
                    loop {
                        self.references.charge(0, 1).ok_or(NoDomain)?;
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
                        let copied = match self.references.values.borrow_mut().as_mut() {
                            Some(values) => values.reference_copy(object).ok_or(NoDomain)?,
                            None => object.clone(),
                        };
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
                    let copied = match self.references.values.borrow_mut().as_mut() {
                        Some(values) => values.clock_copy(clock).ok_or(NoDomain)?,
                        None => clock.clone(),
                    };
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
            _ => Err(NoDomain),
        }
    }

    fn space<'t>(
        &mut self,
        value_type: &'t ValueType,
        kids: &mut Kids<'_, '_, Want<'t>>,
    ) -> Result<Entered<Building<'t>, Built>, NoDomain>
    where
        'a: 't,
    {
        self.references.charge(0, 1).ok_or(NoDomain)?;
        match value_type {
            ValueType::Enum(shape) => {
                let mut values = self.references.capacity(0).ok_or(NoDomain)?;
                self.references.charge(0, 1).ok_or(NoDomain)?;
                let mut variants = shape.variants();
                let mut rank = 0usize;
                loop {
                    self.references.charge(0, 1).ok_or(NoDomain)?;
                    let Some(variant) = variants.next() else {
                        break;
                    };
                    if let Some(admission) = self.references.values.borrow_mut().as_mut() {
                        admission.variant_copy(variant).ok_or(NoDomain)?;
                    }
                    let admitted_rank = u32::try_from(rank).map_err(|_| NoDomain)?;
                    let ready = Value::Enum(EnumMember::new(variant.clone(), admitted_rank));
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
                        if self.references.paid() {
                            for position in 1..order.len() {
                                let mut at = position;
                                while at > 0
                                    && self
                                        .references
                                        .text_order(
                                            order[at - 1].identifier(),
                                            order[at].identifier(),
                                        )
                                        .ok_or(NoDomain)?
                                        .is_gt()
                                {
                                    self.references.charge(0, 1).ok_or(NoDomain)?;
                                    order.swap(at - 1, at);
                                    at -= 1;
                                }
                            }
                        } else {
                            order.sort_by(|left, right| {
                                left.identifier()
                                    .as_bytes()
                                    .cmp(right.identifier().as_bytes())
                            });
                        }
                        let mut selected = self.references.capacity(order.len()).ok_or(NoDomain)?;
                        for member in order {
                            let member_value = self
                                .references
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
                Built::Domain(Domain::Option {
                    payload_type: payload.into_owned(),
                    inner: self.boxed(inner).ok_or(NoDomain)?,
                })
            }
            Building::Collection(collection) => {
                let element = self
                    .boxed(built_domain(&mut first(kids)?)?)
                    .ok_or(NoDomain)?;
                let bound = collection.bound().ok_or(NoDomain)?;
                self.references
                    .value_type_copy(collection.element())
                    .ok_or(NoDomain)?;
                let (collection, min, max) = (collection.clone(), bound.minimum(), bound.maximum());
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
                let order = if !self.references.paid() {
                    self.orders
                        .get(declaration)
                        .filter(|order| order.len() == fields.len())
                        .cloned()
                        .unwrap_or_else(|| (0..fields.len()).collect())
                } else {
                    let mut chosen = None;
                    self.references.charge(0, 1).ok_or(NoDomain)?;
                    let mut rows = self.orders.iter();
                    loop {
                        self.references.charge(0, 1).ok_or(NoDomain)?;
                        let Some((key, order)) = rows.next() else {
                            break;
                        };
                        if self
                            .references
                            .node_order(key, declaration)
                            .ok_or(NoDomain)?
                            .is_eq()
                        {
                            if order.len() == fields.len() {
                                chosen = Some(order);
                            }
                            break;
                        }
                    }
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
    Sequence { min: u64, max: u64 },
    /// A set or bag of `min..=max` elements.
    Combinations { min: u64, max: u64, repeat: bool },
    /// An ordered set of `min..=max` distinct elements.
    Arrangements { min: u64, max: u64 },
    /// A union: the number of positions of each member, in order.
    Union(Vec<usize>),
    /// A record or tuple: whether each field, in order, is optional.
    Composite(Vec<bool>),
}

/// Counts domains and spaces on the heap stack of the original Fold.
struct Counter<'c, 'd, 'o, 'a, 'b, 'v> {
    cache: &'c mut TextCache,
    counts: &'c mut Counts,
    origins: Option<&'o mut ChoiceOrigins<'a, 'b, 'v>>,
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
        value_work(&mut self.origins, 1).ok_or(NoDomain)?;
        if let Some(held) = self.counts.get_mut(&key) {
            *held = count;
            return Ok(count);
        }
        // The ready primitive key/count owns no buffers. This is the same
        // fixed metadata-map entry unit as CallerKey::add_index; native hash
        // allocation is still the original infallible HashMap contract.
        if let Some(origins) = self.origins.as_deref_mut() {
            origins.values.borrow_mut().storage(256).ok_or(NoDomain)?;
        }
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
        value_visit(&mut self.origins).ok_or(NoDomain)?;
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
                leaf => {
                    let count = match leaf {
                        Domain::Boolean => 2,
                        Domain::SizeInteger { bits } => (1_u128 << (u32::from(*bits) + 1)) - 1,
                        Domain::Int { len, .. } => *len,
                        Domain::CarriedQuantity(domain) => domain.len(&mut self.origins)?,
                        Domain::Reference(objects) => objects.len() as u128,
                        Domain::ClockReference(references) => references.len() as u128,
                        Domain::Listed(values) => values.len() as u128,
                        Domain::Text(text_type) => {
                            let count = text_domain_count_selected(
                                text_type,
                                self.cache,
                                self.origins.as_deref_mut(),
                            );
                            if let Some(origins) = self.origins.as_deref_mut() {
                                let Some(count) = count else {
                                    return Err(NoDomain);
                                };
                                origins
                                    .values
                                    .borrow_mut()
                                    .count_u128(&count)
                                    .ok_or(NoDomain)?
                            } else {
                                count
                                    .and_then(|count| count.to_string().parse().ok())
                                    .unwrap_or(u128::MAX)
                            }
                        }
                        Domain::Attributed { .. }
                        | Domain::Space(_)
                        | Domain::Option { .. }
                        | Domain::Sequence { .. }
                        | Domain::Combinations { .. }
                        | Domain::Arrangements { .. } => unreachable!("non-leaves handled above"),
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
                        value_capacity(&mut self.origins, members.len()).ok_or(NoDomain)?;
                    value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                    for (_, positions) in members {
                        value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                        for space in positions {
                            value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                            kids.try_push(Counted::Space(space)).map_err(|_| NoDomain)?;
                        }
                        value_push(&mut self.origins, &mut lengths, positions.len())
                            .ok_or(NoDomain)?;
                    }
                    Counting::Union(lengths)
                }
                Space::Composite { fields, .. } => {
                    let mut optional =
                        value_capacity(&mut self.origins, fields.len()).ok_or(NoDomain)?;
                    value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                    for (present, space) in fields {
                        value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                        kids.try_push(Counted::Space(space)).map_err(|_| NoDomain)?;
                        value_push(&mut self.origins, &mut optional, *present).ok_or(NoDomain)?;
                    }
                    Counting::Composite(optional)
                }
            },
        };
        Ok(Entered::Open((key, counting)))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn exit(&mut self, (key, counting): Self::Frame, kids: &mut [u128]) -> Result<u128, NoDomain> {
        value_work(&mut self.origins, 1).ok_or(NoDomain)?;
        let first = kids.first().copied().unwrap_or(0);
        let count = match counting {
            Counting::Same => first,
            Counting::Option => first.saturating_add(1),
            Counting::Sequence { min, max } => {
                let mut total = 0u128;
                for length in min..=max {
                    value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                    total = total.saturating_add(
                        power_selected(first, length, &mut self.origins).ok_or(NoDomain)?,
                    );
                }
                total
            }
            Counting::Combinations { min, max, repeat } => {
                let mut total = 0u128;
                for count in min..=max {
                    value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                    total = total.saturating_add(
                        combinations_selected(first, u128::from(count), repeat, &mut self.origins)
                            .ok_or(NoDomain)?,
                    );
                }
                total
            }
            Counting::Arrangements { min, max } => {
                let mut total = 0u128;
                for length in min..=max {
                    value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                    total = total.saturating_add(
                        arrangements_selected(first, u128::from(length), &mut self.origins)
                            .ok_or(NoDomain)?,
                    );
                }
                total
            }
            Counting::Union(members) => {
                let mut total = 0u128;
                let mut kids = kids.iter();
                for positions in members {
                    value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                    let mut product = 1u128;
                    for count in kids.by_ref().take(positions) {
                        value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                        product = product.saturating_mul(*count);
                    }
                    total = total.saturating_add(product);
                }
                total
            }
            Counting::Composite(optional) => {
                let mut total = 1u128;
                for (optional, count) in optional.iter().zip(kids.iter()) {
                    value_work(&mut self.origins, 1).ok_or(NoDomain)?;
                    total = total.saturating_mul(count.saturating_add(u128::from(*optional)));
                }
                total
            }
        };
        self.remember(key, count)
    }
}

fn count(counted: Counted<'_>, cache: &mut TextCache) -> u128 {
    count_with(counted, cache, &mut Counts::new())
}

fn count_with(counted: Counted<'_>, cache: &mut TextCache, counts: &mut Counts) -> u128 {
    match count_selected(counted, cache, counts, None) {
        Some(count) => count,
        None => unreachable!("ordinary counting has no refusal policy"),
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn count_selected(
    counted: Counted<'_>,
    cache: &mut TextCache,
    counts: &mut Counts,
    origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<u128> {
    let funding = origins.as_deref().map(|origins| origins.values);
    let mut counter = Counter {
        cache,
        counts,
        origins,
        counted: PhantomData,
    };
    match funding {
        Some(values) => fold_choice(&mut counter, counted, values),
        None => fold(&mut counter, counted).ok(),
    }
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
    Option(ValueType),
    /// A collection of this type, one child per element in order.
    Collection(&'d CollectionType),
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
    origins: Option<&'o mut ChoiceOrigins<'a, 'b, 'v>>,
}

impl<'d> Unranker<'_, 'd, '_, '_, '_, '_> {
    fn counted(&mut self, counted: Counted<'d>) -> Result<u128, PastEnd> {
        count_selected(
            counted,
            self.cache,
            &mut self.counts,
            self.origins.as_deref_mut(),
        )
        .ok_or(PastEnd)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn enter_path(&mut self, path: RankPath<'d>) -> Result<usize, PastEnd> {
        let Some(origins) = self.origins.as_deref_mut() else {
            return Ok(0);
        };
        let Some(fund) = origins.fund else {
            return Ok(0);
        };
        let mut pushed = 0;
        if let Some(step) = path.step {
            origins.charge(0, 1).ok_or(PastEnd)?;
            let mut funding = origins.values.borrow_mut();
            let ChoiceValues::Diagnostic(values) = &mut *funding else {
                return Err(PastEnd);
            };
            let step = match step {
                RankStep::Borrowed(step) => match copy_origin_step(step, fund, values) {
                    Ok(step) => step,
                    Err(original) => {
                        origins.stopped = Some(original);
                        return Err(PastEnd);
                    }
                },
                RankStep::Index(index) => PathStep::Index(index),
                RankStep::Option => PathStep::OptionValue,
            };
            values.push(&mut origins.path, step).ok_or(PastEnd)?;
            pushed += 1;
        }
        if path.option {
            origins.charge(0, 1).ok_or(PastEnd)?;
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
        if let Some(origins) = self.origins.as_deref_mut() {
            for _ in 0..pushed {
                origins.path.pop();
            }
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
        value_visit(&mut self.origins).ok_or(PastEnd)?;
        match domain {
            Domain::Attributed { inner, populations } => {
                if let Some(origins) = self.origins.as_deref_mut() {
                    origins
                        .reference(populations.get(index_usize()?).ok_or(PastEnd)?)
                        .ok_or(PastEnd)?;
                }
                kids.try_push((Ranked::Domain(inner, index), RankPath::none()))
                    .map_err(|_| PastEnd)?;
                Ok(Entered::Open(Ranking::Same))
            }
            Domain::Boolean => leaf(match index {
                0 => Some(Value::Boolean(false)),
                1 => Some(Value::Boolean(true)),
                _ => None,
            }),
            Domain::SizeInteger { bits } => {
                let value = match self.origins.as_deref_mut() {
                    Some(origins) => size_integer_nth_selected(
                        *bits,
                        index,
                        Some(&mut origins.values.borrow_mut()),
                    ),
                    None => size_integer_nth(*bits, index),
                };
                leaf(value)
            }
            Domain::Int { lower, len } => {
                if index >= *len {
                    return Err(PastEnd);
                }
                let offset = u64::try_from(index).map_err(|_| PastEnd)?;
                leaf(Some(Value::Integer(
                    value_integer_add(&mut self.origins, lower, &Integer::from(offset))
                        .ok_or(PastEnd)?,
                )))
            }
            Domain::CarriedQuantity(domain) => leaf(domain.nth(index, &mut self.origins)),
            Domain::Option {
                payload_type,
                inner,
            } => {
                let payload_type =
                    value_type_copy(&mut self.origins, payload_type).ok_or(PastEnd)?;
                value_payload(&mut self.origins).ok_or(PastEnd)?;
                match index.checked_sub(1) {
                    None => leaf(Some(OptionValue::none(payload_type))),
                    Some(payload) => {
                        kids.try_push((Ranked::Domain(inner, payload), RankPath::option()))
                            .map_err(|_| PastEnd)?;
                        Ok(Entered::Open(Ranking::Option(payload_type)))
                    }
                }
            }
            Domain::Reference(objects) => {
                let original = objects.get(index_usize()?).ok_or(PastEnd)?;
                let copied = match self.origins.as_deref_mut() {
                    Some(origins) => origins.values.borrow_mut().reference_copy(original),
                    None => Some(original.clone()),
                };
                leaf(copied.map(Value::Reference))
            }
            Domain::ClockReference(references) => {
                let original = references.get(index_usize()?).ok_or(PastEnd)?;
                let copied = match self.origins.as_deref_mut() {
                    Some(origins) => origins.values.borrow_mut().clock_copy(original),
                    None => Some(original.clone()),
                };
                leaf(copied.map(Value::ClockReference))
            }
            Domain::Listed(values) => leaf(value_copy(
                &mut self.origins,
                values.get(index_usize()?).ok_or(PastEnd)?,
            )),
            Domain::Space(space) => {
                kids.try_push((Ranked::Space(space, index), RankPath::none()))
                    .map_err(|_| PastEnd)?;
                Ok(Entered::Open(Ranking::Same))
            }
            Domain::Sequence {
                collection,
                element,
                min,
                max,
            } => {
                let base = self.counted(Counted::Domain(element))?;
                let mut remaining = index;
                for length in *min..=*max {
                    value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                    let count = power_selected(base, length, &mut self.origins).ok_or(PastEnd)?;
                    if remaining < count {
                        let mut digits = value_capacity(
                            &mut self.origins,
                            usize::try_from(length).map_err(|_| PastEnd)?,
                        )
                        .ok_or(PastEnd)?;
                        for _ in 0..length {
                            value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                            value_push(&mut self.origins, &mut digits, remaining % base)
                                .ok_or(PastEnd)?;
                            remaining /= base;
                        }
                        value_work(
                            &mut self.origins,
                            u64::try_from(digits.len()).map_err(|_| PastEnd)?,
                        )
                        .ok_or(PastEnd)?;
                        digits.reverse();
                        for (position, digit) in digits.into_iter().enumerate() {
                            value_work(&mut self.origins, 1).ok_or(PastEnd)?;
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
                    value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                    let count = u128::from(count);
                    let total = combinations_selected(base, count, *repeat, &mut self.origins)
                        .ok_or(PastEnd)?;
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    // Unrank the ascending index combination: each position
                    // takes the least index whose completions cover
                    // `remaining`.
                    let mut indices = value_capacity(
                        &mut self.origins,
                        usize::try_from(count).map_err(|_| PastEnd)?,
                    )
                    .ok_or(PastEnd)?;
                    let mut least = 0u128;
                    for position in 0..count {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                        let left = count - position - 1;
                        let mut candidate = least;
                        loop {
                            value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                            if candidate >= base {
                                return Err(PastEnd);
                            }
                            let after = if *repeat { candidate } else { candidate + 1 };
                            let completions = combinations_selected(
                                base - after,
                                left,
                                *repeat,
                                &mut self.origins,
                            )
                            .ok_or(PastEnd)?;
                            if remaining < completions {
                                break;
                            }
                            remaining -= completions;
                            candidate += 1;
                        }
                        value_push(&mut self.origins, &mut indices, candidate).ok_or(PastEnd)?;
                        least = if *repeat { candidate } else { candidate + 1 };
                    }
                    for (position, digit) in indices.into_iter().enumerate() {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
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
                    value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                    let length = u128::from(length);
                    let total =
                        arrangements_selected(base, length, &mut self.origins).ok_or(PastEnd)?;
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    // Each position takes the least unused element whose
                    // completions cover `remaining`.
                    let mut used: Vec<u128> = value_capacity(
                        &mut self.origins,
                        usize::try_from(length).map_err(|_| PastEnd)?,
                    )
                    .ok_or(PastEnd)?;
                    for position in 0..length {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                        let block = arrangements_selected(
                            base - position - 1,
                            length - position - 1,
                            &mut self.origins,
                        )
                        .ok_or(PastEnd)?;
                        // The `rank`-th unused index, counting past the
                        // used ones (kept ascending).
                        let mut digit = remaining / block;
                        remaining %= block;
                        for taken in &used {
                            value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                            if *taken <= digit {
                                digit += 1;
                            }
                        }
                        if self.origins.is_some() {
                            let mut insertion = used.len();
                            while insertion != 0 {
                                value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                                if used[insertion - 1] <= digit {
                                    break;
                                }
                                insertion -= 1;
                            }
                            value_work(
                                &mut self.origins,
                                u64::try_from(used.len() - insertion).map_err(|_| PastEnd)?,
                            )
                            .ok_or(PastEnd)?;
                            value_room(&mut self.origins, &mut used, 1).ok_or(PastEnd)?;
                            used.insert(insertion, digit);
                        } else {
                            used.push(digit);
                            used.sort_unstable();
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
                let index = match self.origins.as_deref_mut() {
                    Some(origins) => origins.values.borrow_mut().index_integer(index),
                    None => Integer::from_str(&index.to_string()).ok(),
                }
                .ok_or(PastEnd)?;
                let text = text_unrank_selected(
                    text_type,
                    &index,
                    self.cache,
                    self.origins.as_deref_mut(),
                )
                .ok_or(PastEnd)?;
                leaf(match self.origins.as_deref_mut() {
                    Some(origins) => origins.values.borrow_mut().admitted_text(text_type, &text),
                    None => admitted_text_value(text_type, &text),
                })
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
        value_visit(&mut self.origins).ok_or(PastEnd)?;
        match space {
            Space::Plain(domain) => {
                kids.try_push((Ranked::Domain(domain, index), RankPath::none()))
                    .map_err(|_| PastEnd)?;
                Ok(Entered::Open(Ranking::Same))
            }
            Space::Enum(values) => value_copy(
                &mut self.origins,
                values
                    .get(usize::try_from(index).map_err(|_| PastEnd)?)
                    .ok_or(PastEnd)?,
            )
            .map(Entered::Done)
            .ok_or(PastEnd),
            Space::Union(members) => {
                let mut remaining = index;
                for (member, positions) in members {
                    value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                    let mut counts =
                        value_capacity(&mut self.origins, positions.len()).ok_or(PastEnd)?;
                    for space in positions {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                        let count = self.counted(Counted::Space(space))?;
                        value_push(&mut self.origins, &mut counts, count).ok_or(PastEnd)?;
                    }
                    let mut total = 1u128;
                    for count in &counts {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                        total = total.saturating_mul(*count);
                    }
                    if remaining >= total {
                        remaining -= total;
                        continue;
                    }
                    let digits =
                        product_digits_selected(remaining, counts.into_iter(), &mut self.origins)
                            .ok_or(PastEnd)?;
                    for (position, (space, digit)) in positions.iter().zip(digits).enumerate() {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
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
                    value_capacity(&mut self.origins, fields.len()).ok_or(PastEnd)?;
                value_bulk_resize(&mut self.origins, &mut slots, fields.len(), || None)
                    .ok_or(PastEnd)?;
                for slot in order.iter().rev() {
                    value_work(&mut self.origins, 1).ok_or(PastEnd)?;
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
                let mut ready_slots =
                    value_capacity(&mut self.origins, slots.len()).ok_or(PastEnd)?;
                for slot in slots {
                    value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                    value_push(&mut self.origins, &mut ready_slots, slot.ok_or(PastEnd)?)
                        .ok_or(PastEnd)?;
                }
                let mut present =
                    value_capacity(&mut self.origins, ready_slots.len()).ok_or(PastEnd)?;
                for (slot, selected) in ready_slots.into_iter().enumerate() {
                    value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                    value_push(&mut self.origins, &mut present, selected.is_some())
                        .ok_or(PastEnd)?;
                    if let Some((space, index)) = selected {
                        let path = if self.origins.is_some() {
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
                    OptionValue::from_admitted(payload_type, Some(values.next().ok_or(PastEnd)?))
                }
                Ranking::Collection(collection) => {
                    let mut elements =
                        value_capacity(&mut self.origins, child_count).ok_or(PastEnd)?;
                    for value in values {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                        value_push(&mut self.origins, &mut elements, value).ok_or(PastEnd)?;
                    }
                    let element =
                        value_type_copy(&mut self.origins, collection.element()).ok_or(PastEnd)?;
                    value_payload(&mut self.origins).ok_or(PastEnd)?;
                    from_admitted(
                        CollectionType::new(collection.kind(), element, collection.bound()),
                        elements,
                    )
                }
                Ranking::Union(member) => {
                    let mut payload =
                        value_capacity(&mut self.origins, child_count).ok_or(PastEnd)?;
                    for value in values {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                        value_push(&mut self.origins, &mut payload, value).ok_or(PastEnd)?;
                    }
                    if let Some(origins) = self.origins.as_deref_mut() {
                        let mut values = origins.values.borrow_mut();
                        values.variant_copy(member.variant()).ok_or(PastEnd)?;
                        values.node_copy_room(member.declaration()).ok_or(PastEnd)?;
                        values.text_room(member.identifier()).ok_or(PastEnd)?;
                    }
                    value_payload(&mut self.origins).ok_or(PastEnd)?;
                    UnionValue::from_admitted(member.clone(), payload)
                }
                Ranking::Composite {
                    declaration,
                    present,
                } => {
                    let mut slots =
                        value_capacity(&mut self.origins, present.len()).ok_or(PastEnd)?;
                    for present in present {
                        value_work(&mut self.origins, 1).ok_or(PastEnd)?;
                        let ready = if present {
                            FieldValue::Present(values.next().ok_or(PastEnd)?)
                        } else {
                            FieldValue::Absent
                        };
                        value_push(&mut self.origins, &mut slots, ready).ok_or(PastEnd)?;
                    }
                    if let Some(origins) = self.origins.as_deref_mut() {
                        origins
                            .values
                            .borrow_mut()
                            .node_copy_room(declaration)
                            .ok_or(PastEnd)?;
                    }
                    value_payload(&mut self.origins).ok_or(PastEnd)?;
                    from_admitted_slots(declaration.clone(), slots.into_boxed_slice())
                }
            })
        })();
        self.leave_path(pushed);
        result
    }
}

fn unrank(ranked: Ranked<'_>, cache: &mut TextCache) -> Option<Value> {
    unrank_selected(ranked, cache, None)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn unrank_selected(
    ranked: Ranked<'_>,
    cache: &mut TextCache,
    origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<Value> {
    let funding = origins.as_deref().map(|origins| origins.values);
    let mut site = Unranker {
        cache,
        counts: Counts::new(),
        ranked: PhantomData,
        origins,
    };
    match funding {
        Some(values) => fold_choice(&mut site, (ranked, RankPath::none()), values),
        None => fold(&mut site, (ranked, RankPath::none())).ok(),
    }
}

/// Whether `value_type` has a finite FR-120 value domain ([`Domain::of`]).
pub(crate) fn finite(value_type: &ValueType, types: &TypeEnvironment) -> bool {
    Domain::of(value_type, &[], types, &RecordOrders::new()).is_some()
}

/// Whether [`composite_values`] and [`Domain`] together enumerate `value_type`:
/// a type FR-120 enumerates, or an enum, record, tuple or union of finite
/// fields (ADR-027 ST-11: the records of a template's attempt type).
pub(crate) fn enumerable_in(value_type: &ValueType, types: &TypeEnvironment) -> bool {
    match value_type {
        ValueType::Composite(_) | ValueType::Enum(_) => {
            Space::of(value_type, &[], types, &RecordOrders::new()).is_some()
        }
        other => enumerable(other),
    }
}

/// The child-index paths (the classifier's: record field, tuple position,
/// flattened union payload position, each from 0) of the leaves of
/// `value_type` this module cannot enumerate; the type's own path when no
/// leaf is to blame.
pub(crate) fn unenumerable_paths(value_type: &ValueType, types: &TypeEnvironment) -> Vec<Vec<u32>> {
    let mut paths = UnenumerablePaths {
        types,
        path: Vec::new(),
        visiting: OpenDeclarations::default(),
        found: Vec::new(),
    };
    let Ok(()) = fold(&mut paths, (value_type, None));
    let mut found = paths.found;
    if found.is_empty() && !enumerable_in(value_type, types) {
        found.push(Vec::new());
    }
    found
}

/// The pre-order walk of [`unenumerable_paths`] on the heap stack of
/// [`fold`]: a node is a member type and its child index in its composite
/// (none for the root); `path` and `visiting` hold the current path.
struct UnenumerablePaths<'t> {
    types: &'t TypeEnvironment,
    path: Vec<u32>,
    visiting: OpenDeclarations,
    found: Vec<Vec<u32>>,
}

impl UnenumerablePaths<'_> {
    /// Leave a node entered at child `index`.
    fn leave(&mut self, index: Option<u32>) {
        if index.is_some() {
            self.path.pop();
        }
    }
}

impl<'t> Fold for UnenumerablePaths<'t> {
    type Node = (&'t ValueType, Option<u32>);
    /// The child index the open composite was entered at.
    type Frame = Option<u32>;
    type Out = ();
    type Err = Infallible;

    fn enter(
        &mut self,
        (value_type, index): (&'t ValueType, Option<u32>),
        kids: &mut Kids<'_, '_, (&'t ValueType, Option<u32>)>,
    ) -> Result<Entered<Option<u32>, ()>, Infallible> {
        if let Some(index) = index {
            self.path.push(index);
        }
        match value_type {
            ValueType::Enum(_) => {}
            ValueType::Composite(declaration) => {
                if self.visiting.contains(declaration) {
                    self.leave(index);
                    return Ok(Entered::Done(()));
                }
                let Some(declared) = self.types.composite(declaration.clone()) else {
                    self.found.push(self.path.clone());
                    self.leave(index);
                    return Ok(Entered::Done(()));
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
                self.visiting.push(declaration.clone());
                for (at, member) in members.into_iter().enumerate() {
                    let Ok(at) = u32::try_from(at) else {
                        break;
                    };
                    kids.push((member, Some(at)));
                }
                return Ok(Entered::Open(index));
            }
            other => {
                if Domain::of(other, &[], self.types, &RecordOrders::new()).is_none() {
                    self.found.push(self.path.clone());
                }
            }
        }
        self.leave(index);
        Ok(Entered::Done(()))
    }

    fn exit(&mut self, index: Option<u32>, _: &mut [()]) -> Result<(), Infallible> {
        self.visiting.pop();
        self.leave(index);
        Ok(())
    }
}

/// Every value of the composite type `value_type`, in index order; `charge`
/// is called once per value. `None` when the type has no finite space.
#[cfg(test)]
pub(super) fn composite_values<E>(
    value_type: &ValueType,
    objects: &[ObjectReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    charge: impl FnMut() -> Result<(), E>,
) -> Result<Option<Vec<Value>>, E> {
    composite_values_with_clock_references(value_type, objects, &[], types, orders, charge)
}

pub(super) fn composite_values_with_clock_references<E>(
    value_type: &ValueType,
    objects: &[ObjectReference],
    clock_references: &[ClockPlaceReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    mut charge: impl FnMut() -> Result<(), E>,
) -> Result<Option<Vec<Value>>, E> {
    let Some(space) =
        Space::of_with_clock_references(value_type, objects, clock_references, types, orders)
    else {
        return Ok(None);
    };
    let mut values = Vec::new();
    let mut index = 0u128;
    while let Some(value) = space.nth(index) {
        charge()?;
        values.push(value);
        index = index.saturating_add(1);
    }
    Ok(Some(values))
}

/// A product's component indices, the last component moving fastest.
#[cfg(test)]
fn product_digits(
    index: u128,
    radices: impl DoubleEndedIterator<Item = u128>,
) -> Option<Vec<u128>> {
    product_digits_selected(index, radices, &mut None)
}

#[implements("FR-226-AC-13")]
fn product_digits_selected(
    mut index: u128,
    radices: impl DoubleEndedIterator<Item = u128>,
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<Vec<u128>> {
    let mut digits = value_capacity(origins, 0)?;
    for radix in radices.rev() {
        value_work(origins, 1)?;
        let ready = index.checked_rem(radix)?;
        value_push(origins, &mut digits, ready)?;
        index = index.checked_div(radix)?;
    }
    if index != 0 {
        return None;
    }
    value_work(origins, u64::try_from(digits.len()).ok()?)?;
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
        collection: CollectionType,
        element: Box<Domain>,
        min: u64,
        max: u64,
    },
    /// A `Set` (`repeat` false) or a `Bag` (`repeat` true) with a declared
    /// maximum (FR-120-AC-26): its values by element count, then each
    /// count's combinations of ascending element indices, the smallest
    /// element most significant.
    Combinations {
        collection: CollectionType,
        element: Box<Domain>,
        min: u64,
        max: u64,
        repeat: bool,
    },
    /// An `OrderedSet` with a declared maximum (FR-120-AC-28): its values by
    /// length, then each length's sequences of distinct elements in
    /// lexicographic element order, the first element most significant.
    Arrangements {
        collection: CollectionType,
        element: Box<Domain>,
        min: u64,
        max: u64,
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
    /// `None` when `value_type` is not [`enumerable`].
    pub(super) fn of(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        Self::of_with_clock_references(value_type, objects, &[], types, orders)
    }

    pub(super) fn of_with_clock_references(
        value_type: &ValueType,
        objects: &[ObjectReference],
        clock_references: &[ClockPlaceReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        let references = ReferenceDomains::plain(objects, clock_references);
        Self::of_references(value_type, &references, types, orders)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn of_references(
        value_type: &ValueType,
        references: &ReferenceDomains<'_>,
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<Self> {
        let mut builder = Builder::new(references, types, orders);
        match references.fold(&mut builder, Want::Domain(value_type))? {
            Built::Domain(domain) => Some(domain),
            Built::Space(_) => None,
        }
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
    ) -> Option<Self> {
        Self::of_bounded_with_references(
            value_type,
            &ReferenceDomains::plain(objects, &[]),
            types,
            orders,
            max_value_bits,
        )
    }

    pub(super) fn of_bounded_with_references(
        value_type: &ValueType,
        references: &ReferenceDomains<'_>,
        types: &TypeEnvironment,
        orders: &RecordOrders,
        max_value_bits: Option<u8>,
    ) -> Option<Self> {
        match value_type {
            ValueType::Integer => Some(Self::SizeInteger {
                bits: max_value_bits?,
            }),
            _ => Self::of_references(value_type, references, types, orders),
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn listed_with_origins(
        support: &super::probabilistic::RandomSupport,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
        record: &dyn Fn(fsl_foundation::budget::DiagnosticStop),
    ) -> Result<Self, crate::simulation::expansion::ExpansionStop> {
        let mut domain = None;
        construct(&mut |meter, _session, budget| {
            let mut admission = values::Values {
                meter,
                budget,
                record,
                stopped: None,
            };
            let selected = (|| {
                let mut values = admission.capacity(support.items.len())?;
                for item in &support.items {
                    let ready = admission.copied_value(&item.value)?;
                    admission.push(&mut values, ready)?;
                }
                Some(Self::Listed(values))
            })();
            if let Some(error) = admission.stopped.take() {
                return Err(error);
            }
            domain = selected;
            Ok(None)
        })?;
        domain.ok_or_else(|| super::walk::stop(super::BROKEN))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    #[implements("FR-226-AC-9")]

    pub(super) fn of_attributed(
        value_type: &ValueType,
        references: &ReferenceDomains<'_>,
        types: &TypeEnvironment,
        orders: &RecordOrders,
        max_value_bits: Option<u8>,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
        record: &dyn Fn(fsl_foundation::budget::DiagnosticStop),
    ) -> Result<Option<Self>, crate::simulation::expansion::ExpansionStop> {
        let mut domain = None;
        construct(&mut |meter, _session, budget| {
            let choices = ReferenceDomains {
                objects: references.objects,
                clocks: references.clocks,
                populations: references.populations,
                clock_populations: references.clock_populations,
                tester_quantities: references.tester_quantities,
                fund: references.fund,
                stopped: RefCell::new(None),
                values: RefCell::new(Some(values::Values {
                    meter,
                    budget,
                    record,
                    stopped: None,
                })),
            };
            let chosen = match value_type {
                ValueType::Integer => max_value_bits.map(|bits| Self::SizeInteger { bits }),
                _ => Self::of_references(value_type, &choices, types, orders),
            };
            if let Some(error) = choices
                .values
                .borrow_mut()
                .as_mut()
                .and_then(|values| values.stopped.take())
            {
                return Err(error);
            }
            match choices.finish(chosen) {
                Ok(chosen) => domain = chosen,
                Err(error) => return Err(error),
            }
            // This stage constructs only the original temporary domain.
            Ok(None)
        })?;
        Ok(domain)
    }

    /// How many values a `Map<K, V>[min, max]` of FR-120 holds without
    /// enumerating them, saturating at `u128::MAX`: a map is a set of
    /// distinct keys each with a value, so with `|K|` keys and `|V|` values it
    /// holds the sum over entry counts `k` from `min` to `max` of
    /// C(`|K|`, `k`) * `|V|`^`k`. Its values order by entry count, then by
    /// keys ascending in `K`'s domain order, then by values in `V`'s. The
    /// value kernel has no map value, so the domain is counted and never
    /// materialized: [`Self::map_size`] is what a limit check reads.
    #[cfg(test)]
    pub(super) fn map_size(
        value_type: &ValueType,
        objects: &[ObjectReference],
        types: &TypeEnvironment,
        orders: &RecordOrders,
    ) -> Option<u128> {
        Self::map_size_with_clock_references(value_type, objects, &[], types, orders)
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
    ) -> Option<u128> {
        let size = |member: &ValueType| {
            Self::of_with_clock_references(member, objects, clock_references, types, orders)
                .map(|domain| domain.len())
        };
        let ValueType::Map(map) = value_type else {
            return None;
        };
        let mut map: &MapType = map;
        // Per map from the outermost: its key count and its entry bound.
        let mut levels = Vec::new();
        let values = loop {
            let bound = map.bound()?;
            levels.push((size(map.key())?, bound.minimum(), bound.maximum()));
            match map.values() {
                ValueType::Map(inner) => map = inner,
                other => break size(other)?,
            }
        };
        Some(
            levels
                .into_iter()
                .rev()
                .fold(values, |values, (keys, min, max)| {
                    entries_size(keys, values, min, max)
                }),
        )
    }

    /// How many values the domain holds, saturating at `u128::MAX`.
    pub(super) fn len(&self) -> u128 {
        self.len_with_cache(&mut TextCache::default())
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn len_with_cache(&self, cache: &mut TextCache) -> u128 {
        count(Counted::Domain(self), cache)
    }

    /// The value at `index`; `None` past the end.
    pub(super) fn nth(&self, index: u128) -> Option<Value> {
        self.nth_with_cache(index, &mut TextCache::default())
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn nth_with_cache(&self, index: u128, cache: &mut TextCache) -> Option<Value> {
        unrank(Ranked::Domain(self, index), cache)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn len_with_origins(
        &self,
        fund: &dyn Fn(usize, u64) -> Result<(), ReferenceOriginProjectionError>,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
        record: &dyn Fn(fsl_foundation::budget::DiagnosticStop),
    ) -> Result<u128, crate::simulation::expansion::ExpansionStop> {
        let mut count = None;
        construct(&mut |meter, _session, budget| {
            let mut admission = values::Values {
                meter,
                budget,
                record,
                stopped: None,
            };
            let (selected, stopped, selected_references) = {
                let values = RefCell::new(ChoiceValues::Diagnostic(&mut admission));
                let mut origins = ChoiceOrigins {
                    path: Vec::new(),
                    references: Vec::new(),
                    fund: Some(fund),
                    stopped: None,
                    values: &values,
                };
                let selected = self.len_selected(&mut TextCache::default(), Some(&mut origins));
                (selected, origins.stopped, origins.references)
            };
            count = selected;
            drop(selected_references);
            if let Some(error) = admission.stopped.take() {
                return Err(error);
            }
            if let Some(error) = stopped {
                return Err(error);
            }
            Ok(None)
        })?;
        count.ok_or_else(|| super::walk::stop(super::BROKEN))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    #[implements("FR-226-AC-9")]
    pub(super) fn nth_with_origins(
        &self,
        index: u128,
        fund: &dyn Fn(usize, u64) -> Result<(), ReferenceOriginProjectionError>,
        construct: &super::walk::DiagnosticValueConstructor<'_>,
        record: &dyn Fn(fsl_foundation::budget::DiagnosticStop),
        _origin_failure: &dyn Fn(
            ReferenceOriginProjectionError,
        ) -> crate::simulation::expansion::ExpansionStop,
    ) -> Result<
        Option<(Value, Vec<ReferenceOccurrence>)>,
        crate::simulation::expansion::ExpansionStop,
    > {
        let mut references = None;
        let value = construct(&mut |meter, _session, budget| {
            let mut admission = values::Values {
                meter,
                budget,
                record,
                stopped: None,
            };
            let (selected, stopped, selected_references) = {
                let values = RefCell::new(ChoiceValues::Diagnostic(&mut admission));
                let mut origins = ChoiceOrigins {
                    path: Vec::new(),
                    references: Vec::new(),
                    fund: Some(fund),
                    stopped: None,
                    values: &values,
                };
                let selected =
                    self.nth_selected(index, &mut TextCache::default(), Some(&mut origins));
                (selected, origins.stopped, origins.references)
            };
            if let Some(error) = admission.stopped.take() {
                return Err(error);
            }
            if let Some(error) = stopped {
                return Err(error);
            }
            references = Some(selected_references);
            Ok(selected)
        })?;
        match value {
            None => Ok(None),
            Some(value) => {
                let references = references.ok_or_else(|| super::walk::stop(super::BROKEN))?;
                Ok(Some((value, references)))
            }
        }
    }

    /// Count the declared domain using the result-order cursor's actual
    /// reference grants, including every nested count and native fold cell.
    pub(super) fn len_for_order(
        &self,
        admission: &mut super::frames::result_order::Admission<'_>,
    ) -> Result<u128, crate::simulation::ExpansionStop> {
        self.with_order_selection(admission, |origins| {
            self.len_selected(&mut TextCache::default(), Some(origins))
        })
    }

    /// Rank the requested value under the same grants as result ordering.
    pub(super) fn nth_for_order(
        &self,
        index: u128,
        admission: &mut super::frames::result_order::Admission<'_>,
    ) -> Result<Value, crate::simulation::ExpansionStop> {
        self.with_order_selection(admission, |origins| {
            self.nth_selected(index, &mut TextCache::default(), Some(origins))
        })
    }

    fn with_order_selection<T>(
        &self,
        admission: &mut super::frames::result_order::Admission<'_>,
        read: impl FnOnce(&mut ChoiceOrigins<'_, '_, '_>) -> Option<T>,
    ) -> Result<T, crate::simulation::ExpansionStop> {
        let values = RefCell::new(ChoiceValues::Order(OrderValues {
            admission,
            stopped: None,
            capacity_remaining: 0,
        }));
        let mut origins = ChoiceOrigins {
            path: Vec::new(),
            references: Vec::new(),
            fund: None,
            stopped: None,
            values: &values,
        };
        let selected = read(&mut origins);
        drop(origins);
        let ChoiceValues::Order(values) = values.into_inner() else {
            return Err(super::walk::stop(super::BROKEN));
        };
        if let Some(stopped) = values.stopped {
            return Err(stopped);
        }
        selected.ok_or_else(|| super::walk::stop(super::BROKEN))
    }

    fn len_selected(
        &self,
        cache: &mut TextCache,
        origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
    ) -> Option<u128> {
        count_selected(Counted::Domain(self), cache, &mut Counts::new(), origins)
    }

    #[implements("FR-226-AC-13", "FR-226-AC-9")]
    fn nth_selected(
        &self,
        index: u128,
        cache: &mut TextCache,
        origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
    ) -> Option<Value> {
        unrank_selected(Ranked::Domain(self, index), cache, origins)
    }

    /// The zero-based FR-120/FR-190 domain index of `value`.
    pub(super) fn index_of(&self, value: &Value) -> Option<u128> {
        self.index_of_with_cache(value, &mut TextCache::default())
    }

    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(super) fn index_of_with_cache(&self, value: &Value, cache: &mut TextCache) -> Option<u128> {
        self.index_of_selected(value, cache, None)
            .expect("ordinary indexing has no diagnostic admission")
    }

    pub(super) fn diagnostic_index_of(
        &self,
        value: &Value,
        walk: &super::walk::Walk<'_, '_>,
    ) -> Result<Option<u128>, crate::simulation::ExpansionStop> {
        self.index_of_selected(value, &mut TextCache::default(), Some(walk))
    }

    #[implements("FR-226-AC-13")]
    fn index_of_selected(
        &self,
        value: &Value,
        cache: &mut TextCache,
        walk: Option<&super::walk::Walk<'_, '_>>,
    ) -> Result<Option<u128>, crate::simulation::ExpansionStop> {
        if let Some(walk) = walk {
            walk.prepare_native_values(&mut |admission| {
                let result = admission.work(1);
                result.ok_or_else(|| {
                    admission.stopped.take().unwrap_or_else(|| {
                        super::ModelKeyExpansionError::Expansion(super::walk::stop(super::BROKEN))
                    })
                })
            })?;
        }
        match (self, value) {
            (Self::Attributed { inner, .. }, value) => inner.index_of_selected(value, cache, walk),
            (Self::CarriedQuantity(domain), Value::Quantity(value)) => domain.index_of(value, walk),
            (Self::Boolean, Value::Boolean(false)) => Ok(Some(0)),
            (Self::Boolean, Value::Boolean(true)) => Ok(Some(1)),
            (Self::Int { lower, len }, Value::Integer(value)) => {
                let offset = match walk {
                    Some(walk) => walk.prepare_native_values(&mut |admission| {
                        let difference = admission.integer_sub(value, lower);
                        let difference = admission.required(difference)?;
                        let text = admission.integer_text(&difference);
                        let text = admission.required(text)?;
                        let work = u64::try_from(text.len())
                            .map_err(|_| super::ModelKeyError::SizeOverflow)?;
                        let ready = admission.work(work);
                        admission.required(ready)?;
                        Ok(text.parse::<u128>().ok())
                    })?,
                    None => value.sub(lower).to_string().parse::<u128>().ok(),
                };
                Ok(offset.filter(|offset| *offset < *len))
            }
            (Self::SizeInteger { bits }, Value::Integer(value)) => {
                let magnitude = match walk {
                    Some(walk) => walk.prepare_native_values(&mut |admission| {
                        let magnitude = admission.integer_abs(value);
                        let magnitude = admission.required(magnitude)?;
                        let magnitude = admission.integer_u64(&magnitude);
                        admission.required(magnitude)
                    })?,
                    None => value.abs().to_u64(),
                };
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
                    let candidate = match walk {
                        Some(walk) => walk.chosen_origins(self, index)?.map(|(value, _)| value),
                        None => self.nth_with_cache(index, cache),
                    };
                    let Some(candidate) = candidate else {
                        return Ok(None);
                    };
                    let equal = match (&candidate, value) {
                        (Value::Quantity(left), Value::Quantity(right)) => {
                            if let Some(walk) = walk {
                                walk.prepare_native_values(&mut |admission| {
                                    let ready =
                                        admission.same_quantity_comparison_work(left, right);
                                    admission.required(ready)
                                })?;
                            }
                            super::probabilistic::same_value(&candidate, value)
                        }
                        _ => super::encode::values_equal_selected(&candidate, value, walk)?,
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
fn text_domain_count(text_type: &TextType, cache: &mut TextCache) -> Option<Integer> {
    text_domain_count_selected(text_type, cache, None)
}

#[implements("FR-226-AC-13")]
fn text_domain_count_selected(
    text_type: &TextType,
    cache: &mut TextCache,
    mut origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<Integer> {
    let min = text_type.min();
    let max = text_type.max();
    let profile = text_type.profile();
    match profile {
        filament_exact::TextProfile::UnicodeScalars => {
            let alphabet = Integer::from(1_112_064_u64);
            let mut total = Integer::zero();
            for length in min..=max {
                value_work(&mut origins, 1)?;
                let power = value_integer_pow(&mut origins, &alphabet, &Integer::from(length))?;
                total = value_integer_add(&mut origins, &total, &power)?;
            }
            Some(total)
        }
        filament_exact::TextProfile::BinaryUtf8 => {
            let max = usize::try_from(max).ok()?;
            let mut weights = value_capacity(&mut origins, max.checked_add(1)?)?;
            for length in 0..=max {
                value_work(&mut origins, 1)?;
                let count = match length {
                    0 => Integer::one(),
                    _ => {
                        let mut total = Integer::zero();
                        for (width, alphabet) in
                            [128_u64, 1_920, 61_440, 1_048_576].into_iter().enumerate()
                        {
                            if let Some(previous) = length.checked_sub(width + 1) {
                                let term = value_integer_mul(
                                    &mut origins,
                                    &Integer::from(alphabet),
                                    &weights[previous],
                                )?;
                                total = value_integer_add(&mut origins, &total, &term)?;
                            }
                        }
                        total
                    }
                };
                {
                    let ready = count;
                    value_push(&mut origins, &mut weights, ready)?;
                };
            }
            let mut total = Integer::zero();
            for length in usize::try_from(min).ok()?..=max {
                value_work(&mut origins, 1)?;
                total = value_integer_add(&mut origins, &total, weights.get(length)?)?;
            }
            Some(total)
        }
        filament_exact::TextProfile::Nfd | filament_exact::TextProfile::Nfkd => {
            let table = nfd_suffix_counts(cache, profile, max, origins.as_deref_mut())?;
            let first = usize::try_from(min).ok()?;
            let last = usize::try_from(max).ok()?;
            let mut total = Integer::zero();
            for length in first..=last {
                value_work(&mut origins, 1)?;
                total = value_integer_add(&mut origins, &total, &table[length][0])?;
            }
            Some(total)
        }
        filament_exact::TextProfile::Nfc | filament_exact::TextProfile::Nfkc => {
            let table = composed_suffix_counts(cache, profile, max, origins.as_deref_mut())?;
            let first = usize::try_from(min).ok()?;
            let last = usize::try_from(max).ok()?;
            let mut total = Integer::zero();
            for length in first..=last {
                value_work(&mut origins, 1)?;
                total = value_integer_add(&mut origins, &total, &table[length][0][0])?;
            }
            Some(total)
        }
    }
}

fn text_unrank(text_type: &TextType, index: &Integer, cache: &mut TextCache) -> Option<String> {
    text_unrank_selected(text_type, index, cache, None)
}

#[implements("FR-226-AC-13")]
fn text_unrank_selected(
    text_type: &TextType,
    index: &Integer,
    cache: &mut TextCache,
    mut origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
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
            value_push_char(&mut origins, &mut text, '\0')?;
        }
        return Some(text);
    }
    let count = text_domain_count_selected(text_type, cache, origins.as_deref_mut())?;
    if value_integer_order(&mut origins, index, &count)?.is_ge() {
        return None;
    }
    match text_type.profile() {
        filament_exact::TextProfile::UnicodeScalars => {
            let mut prefix = String::new();
            let mut remaining = value_integer_copy(&mut origins, index)?;
            loop {
                value_work(&mut origins, 1)?;
                value_work(&mut origins, u64::try_from(prefix.len()).ok()?)?;
                let length = u64::try_from(prefix.chars().count()).ok()?;
                if (text_type.min()..=text_type.max()).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = value_integer_sub(&mut origins, &remaining, &Integer::one())?;
                }
                let child_count = unicode_prefix_count(
                    length.checked_add(1)?,
                    text_type,
                    origins.as_deref_mut(),
                )?;
                let alphabet = Integer::from(1_112_064_u64);
                let scalar_index = value_integer_div_mod_floor(
                    &mut origins,
                    &remaining,
                    filament_exact::NonZeroInteger::try_from(&child_count).ok()?,
                )?;
                let scalar_rank = match origins
                    .as_deref_mut()
                    .map(|origins| origins.values.borrow_mut())
                {
                    Some(mut values) => values.integer_u64(&scalar_index.0)??,
                    None => scalar_index.0.to_u64()?,
                };
                let scalar_rank = u32::try_from(scalar_rank).ok()?;
                if scalar_rank >= 1_112_064 {
                    return None;
                }
                let _ = alphabet;
                remaining = scalar_index.1;
                value_push_char(&mut origins, &mut prefix, scalar_from_rank(scalar_rank)?)?;
            }
        }
        filament_exact::TextProfile::BinaryUtf8 => {
            let mut prefix = String::new();
            let mut remaining = value_integer_copy(&mut origins, index)?;
            let max = usize::try_from(text_type.max()).ok()?;
            let mut weights = value_capacity(&mut origins, max.checked_add(1)?)?;
            for length in 0..=max {
                value_work(&mut origins, 1)?;
                let count = match length {
                    0 => Integer::one(),
                    _ => {
                        let mut total = Integer::zero();
                        for (width, alphabet) in
                            [128_u64, 1_920, 61_440, 1_048_576].into_iter().enumerate()
                        {
                            if let Some(previous) = length.checked_sub(width + 1) {
                                let term = value_integer_mul(
                                    &mut origins,
                                    &Integer::from(alphabet),
                                    &weights[previous],
                                )?;
                                total = value_integer_add(&mut origins, &total, &term)?;
                            }
                        }
                        total
                    }
                };
                {
                    let ready = count;
                    value_push(&mut origins, &mut weights, ready)?;
                };
            }
            loop {
                value_work(&mut origins, 1)?;
                let byte_length = u64::try_from(prefix.len()).ok()?;
                if (text_type.min()..=text_type.max()).contains(&byte_length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = value_integer_sub(&mut origins, &remaining, &Integer::one())?;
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
                        child_count =
                            value_integer_add(&mut origins, &child_count, weights.get(left)?)?;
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
                        value_integer_mul(&mut origins, &child_count, &Integer::from(width_count))?;
                    if value_integer_order(&mut origins, &remaining, &group_count)?.is_ge() {
                        remaining = value_integer_sub(&mut origins, &remaining, &group_count)?;
                        continue;
                    }
                    let (rank, suffix) = value_integer_div_mod_floor(
                        &mut origins,
                        &remaining,
                        filament_exact::NonZeroInteger::try_from(&child_count).ok()?,
                    )?;
                    let rank = match origins
                        .as_deref_mut()
                        .map(|origins| origins.values.borrow_mut())
                    {
                        Some(mut values) => values.integer_u64(&rank)??,
                        None => rank.to_u64()?,
                    };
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
                value_push_char(&mut origins, &mut prefix, character)?;
                remaining = suffix;
            }
        }
        filament_exact::TextProfile::Nfd | filament_exact::TextProfile::Nfkd => {
            let mut prefix = String::new();
            let mut remaining = value_integer_copy(&mut origins, index)?;
            let max = usize::try_from(text_type.max()).ok()?;
            let table = nfd_suffix_counts(
                cache,
                text_type.profile(),
                text_type.max(),
                origins.as_deref_mut(),
            )?;
            let alphabet =
                normalized_scalar_alphabet(cache, text_type.profile(), origins.as_deref_mut())?;
            let mut last_ccc = 0_u8;
            loop {
                value_work(&mut origins, 1)?;
                value_work(&mut origins, u64::try_from(prefix.len()).ok()?)?;
                let length = prefix.chars().count();
                if (usize::try_from(text_type.min()).ok()?..=max).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = value_integer_sub(&mut origins, &remaining, &Integer::one())?;
                }
                if length >= max {
                    return None;
                }
                let mut selected = None;
                for (character, ccc) in alphabet.iter() {
                    value_work(&mut origins, 1)?;
                    if *ccc != 0 && last_ccc > *ccc {
                        continue;
                    }
                    let new_length = length.checked_add(1)?;
                    let first = usize::try_from(text_type.min()).ok()?.max(new_length);
                    let mut child_count = Integer::zero();
                    for target in first..=max {
                        value_work(&mut origins, 1)?;
                        child_count = value_integer_add(
                            &mut origins,
                            &child_count,
                            &table[target - new_length][usize::from(*ccc)],
                        )?;
                    }
                    if child_count.is_zero() {
                        continue;
                    }
                    if value_integer_order(&mut origins, &remaining, &child_count)?.is_lt() {
                        selected = Some((*character, *ccc));
                        break;
                    }
                    remaining = value_integer_sub(&mut origins, &remaining, &child_count)?;
                }
                let (character, ccc) = selected?;
                value_push_char(&mut origins, &mut prefix, character)?;
                last_ccc = ccc;
            }
        }
        filament_exact::TextProfile::Nfc | filament_exact::TextProfile::Nfkc => {
            let table = composed_suffix_counts(
                cache,
                text_type.profile(),
                text_type.max(),
                origins.as_deref_mut(),
            )?;
            let alphabet =
                composed_scalar_alphabet(cache, text_type.profile(), origins.as_deref_mut())?;
            let mut prefix = String::new();
            let mut remaining = value_integer_copy(&mut origins, index)?;
            let mut starter = 0_usize;
            let mut last_ccc = 0_u8;
            let max = usize::try_from(text_type.max()).ok()?;
            loop {
                value_work(&mut origins, 1)?;
                value_work(&mut origins, u64::try_from(prefix.len()).ok()?)?;
                let length = prefix.chars().count();
                if (usize::try_from(text_type.min()).ok()?..=max).contains(&length) {
                    if remaining.is_zero() {
                        return Some(prefix);
                    }
                    remaining = value_integer_sub(&mut origins, &remaining, &Integer::one())?;
                }
                if length >= max {
                    return None;
                }
                let mut selected = None;
                for (character, ccc, next_starter) in &alphabet.alphabet {
                    value_work(&mut origins, 1)?;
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
                        value_work(&mut origins, 1)?;
                        child_count = value_integer_add(
                            &mut origins,
                            &child_count,
                            &table[target - new_length][*next_starter][ccc_index],
                        )?;
                    }
                    if child_count.is_zero() {
                        continue;
                    }
                    if value_integer_order(&mut origins, &remaining, &child_count)?.is_lt() {
                        selected = Some((*character, *ccc, *next_starter));
                        break;
                    }
                    remaining = value_integer_sub(&mut origins, &remaining, &child_count)?;
                }
                let (character, ccc, next_starter) = selected?;
                value_push_char(&mut origins, &mut prefix, character)?;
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
    mut origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<Integer> {
    if prefix_length > text_type.max() {
        return Some(Integer::zero());
    }
    let alphabet = Integer::from(1_112_064_u64);
    let first = prefix_length.max(text_type.min());
    let mut total = Integer::zero();
    for length in first..=text_type.max() {
        value_work(&mut origins, 1)?;
        let power = value_integer_pow(
            &mut origins,
            &alphabet,
            &Integer::from(length - prefix_length),
        )?;
        total = value_integer_add(&mut origins, &total, &power)?;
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
    let Some(form) = profile.normalization() else {
        return true;
    };
    form.apply(text).eq(text.chars())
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
    mut origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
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
        value_work(&mut origins, 1)?;
        let character = scalar_from_rank(rank)?;
        let mut encoded = [0; 4];
        if is_normalized(profile, character.encode_utf8(&mut encoded)) {
            let ready = (
                character,
                unicode_normalization::char::canonical_combining_class(character),
            );
            value_push(&mut origins, &mut alphabet, ready)?;
        }
    }
    value_payload(&mut origins)?;
    let alphabet = Arc::new(alphabet);
    cache.normalized[slot] = Some(Arc::clone(&alphabet));
    Some(alphabet)
}

#[implements("FR-226-AC-13")]
fn nfd_suffix_counts(
    cache: &mut TextCache,
    profile: filament_exact::TextProfile,
    max: u64,
    mut origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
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
    let alphabet = normalized_scalar_alphabet(cache, profile, origins.as_deref_mut())?;
    let mut by_ccc = [0_u64; 256];
    for (_, ccc) in alphabet.iter() {
        value_work(&mut origins, 1)?;
        by_ccc[usize::from(*ccc)] = by_ccc[usize::from(*ccc)].saturating_add(1);
    }
    let mut counts = value_capacity(&mut origins, max.checked_add(1)?)?;
    for _ in 0..=max {
        value_work(&mut origins, 1)?;
        let mut row = value_capacity(&mut origins, 256)?;
        value_bulk_resize(&mut origins, &mut row, 256, Integer::zero)?;
        {
            let ready = row;
            value_push(&mut origins, &mut counts, ready)?;
        };
    }
    value_work(&mut origins, u64::try_from(counts[0].len()).ok()?)?;
    counts[0].fill(Integer::one());
    for remaining in 1..=max {
        value_work(&mut origins, 1)?;
        for previous in 0..=u8::MAX {
            value_work(&mut origins, 1)?;
            let mut total = value_integer_mul(
                &mut origins,
                &Integer::from(by_ccc[0]),
                &counts[remaining - 1][0],
            )?;
            for ccc in 1..=u8::MAX {
                if previous <= ccc {
                    value_work(&mut origins, 1)?;
                    let term = value_integer_mul(
                        &mut origins,
                        &Integer::from(by_ccc[usize::from(ccc)]),
                        &counts[remaining - 1][usize::from(ccc)],
                    )?;
                    total = value_integer_add(&mut origins, &total, &term)?;
                }
            }
            counts[remaining][usize::from(previous)] = total;
        }
    }
    value_payload(&mut origins)?;
    let counts = Arc::new(counts);
    if let Some(mut values) = origins.map(|origins| origins.values.borrow_mut()) {
        values.storage(256)?;
    }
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
    mut origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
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
        value_work(&mut origins, 1)?;
        let character = scalar_from_rank(rank)?;
        let mut encoded = [0; 4];
        if is_normalized(profile, character.encode_utf8(&mut encoded)) {
            let ready = (character, canonical_combining_class(character));
            value_push(&mut origins, &mut alphabet, ready)?;
        }
    }
    let mut compositions = BTreeMap::<char, Vec<char>>::new();
    for (output, _) in &alphabet {
        value_work(&mut origins, 1)?;
        let mut decomposition = Vec::new();
        let mut funded = Some(());
        decompose_canonical(*output, |character| {
            if funded.is_some() {
                funded = value_work(&mut origins, 1)
                    .and_then(|()| value_push(&mut origins, &mut decomposition, character));
            }
        });
        funded?;
        let Some(mut starter) = decomposition.first().copied() else {
            continue;
        };
        for character in decomposition.into_iter().skip(1) {
            value_work(&mut origins, 1)?;
            if let Some(composed) = compose(starter, character) {
                // The scalar alphabet is already in scalar order. The
                // native membership test borrows that same original row.
                let mut first = 0;
                let mut last = alphabet.len();
                let mut member = false;
                while first < last {
                    value_work(&mut origins, 1)?;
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
                    value_work(&mut origins, 1)?;
                    if !compositions.contains_key(&starter) {
                        if let Some(mut values) = origins
                            .as_deref_mut()
                            .map(|origins| origins.values.borrow_mut())
                        {
                            values.storage(256)?;
                        }
                    }
                    let choices = compositions.entry(starter).or_default();
                    value_push(&mut origins, choices, character)?;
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
                value_work(&mut origins, 1)?;
                if candidates[next - 1] <= candidates[next] {
                    break;
                }
                value_work(&mut origins, 1)?;
                candidates.swap(next - 1, next);
                next -= 1;
            }
        }
        let mut kept = 0;
        for read in 0..candidates.len() {
            value_work(&mut origins, 1)?;
            if kept == 0 || candidates[kept - 1] != candidates[read] {
                candidates[kept] = candidates[read];
                kept += 1;
            }
        }
        candidates.truncate(kept);
    }
    // Every inserted row has a genuine composition candidate.
    let mut starters = value_capacity(&mut origins, compositions.len())?;
    for starter in compositions.keys() {
        value_work(&mut origins, 1)?;
        {
            let ready = *starter;
            value_push(&mut origins, &mut starters, ready)?;
        };
    }
    let mut by_ccc = [0_u64; 256];
    let mut by_starter = value_capacity(&mut origins, starters.len().checked_add(1)?)?;
    value_bulk_resize(
        &mut origins,
        &mut by_starter,
        starters.len().checked_add(1)?,
        || 0u64,
    )?;
    let mut attributed = value_capacity(&mut origins, alphabet.len())?;
    for (character, ccc) in alphabet {
        value_work(&mut origins, 1)?;
        by_ccc[usize::from(ccc)] = by_ccc[usize::from(ccc)].saturating_add(1);
        let next_starter = if ccc == 0 {
            text_starter_index(&starters, character, &mut origins)?
        } else {
            0
        };
        if ccc == 0 {
            by_starter[next_starter] = by_starter[next_starter].saturating_add(1);
        }
        {
            let ready = (character, ccc, next_starter);
            value_push(&mut origins, &mut attributed, ready)?;
        };
    }
    let mut ccc_values = Vec::new();
    for ccc in 0..=u8::MAX {
        value_work(&mut origins, 1)?;
        if by_ccc[usize::from(ccc)] > 0 {
            value_push(&mut origins, &mut ccc_values, ccc)?;
        }
    }
    let mut ccc_indexes = [0_usize; 256];
    for (index, ccc) in ccc_values.iter().copied().enumerate() {
        value_work(&mut origins, 1)?;
        ccc_indexes[usize::from(ccc)] = index;
    }
    value_payload(&mut origins)?;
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
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<usize> {
    let mut first = 0;
    let mut last = starters.len();
    while first < last {
        value_work(origins, 1)?;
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
    mut origins: Option<&mut ChoiceOrigins<'_, '_, '_>>,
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
    let tables = composed_scalar_alphabet(cache, profile, origins.as_deref_mut())?;
    let states = tables.starters.len().checked_add(1)?;
    let mut counts = value_capacity(&mut origins, max.checked_add(1)?)?;
    for _ in 0..=max {
        value_work(&mut origins, 1)?;
        let mut row = value_capacity(&mut origins, states)?;
        for _ in 0..states {
            value_work(&mut origins, 1)?;
            let mut values = value_capacity(&mut origins, tables.ccc_values.len())?;
            value_bulk_resize(
                &mut origins,
                &mut values,
                tables.ccc_values.len(),
                Integer::zero,
            )?;
            {
                let ready = values;
                value_push(&mut origins, &mut row, ready)?;
            };
        }
        {
            let ready = row;
            value_push(&mut origins, &mut counts, ready)?;
        };
    }
    for starter in &mut counts[0] {
        value_work(&mut origins, u64::try_from(starter.len()).ok()?)?;
        starter.fill(Integer::one());
    }
    for remaining in 1..=max {
        value_work(&mut origins, 1)?;
        let mut zero_total = Integer::zero();
        for (next_starter, amount) in tables.by_starter.iter().enumerate() {
            value_work(&mut origins, 1)?;
            let term = value_integer_mul(
                &mut origins,
                &Integer::from(*amount),
                &counts[remaining - 1][next_starter][0],
            )?;
            zero_total = value_integer_add(&mut origins, &zero_total, &term)?;
        }
        for starter in 0..states {
            for (previous_index, previous_ccc) in tables.ccc_values.iter().copied().enumerate() {
                value_work(&mut origins, 1)?;
                let mut total = value_integer_copy(&mut origins, &zero_total)?;
                if previous_ccc == 0 && starter > 0 {
                    let character = tables.starters[starter - 1];
                    if let Some(composing) = tables.compositions.get(&character) {
                        for following in composing {
                            if unicode_normalization::char::canonical_combining_class(*following)
                                == 0
                            {
                                let following_starter =
                                    text_starter_index(&tables.starters, *following, &mut origins)?;
                                let ccc_zero = tables.ccc_indexes[0];
                                total = value_integer_sub(
                                    &mut origins,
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
                        &mut origins,
                        &Integer::from(allowed),
                        &counts[remaining - 1][starter][tables.ccc_indexes[usize::from(ccc)]],
                    )?;
                    total = value_integer_add(&mut origins, &total, &term)?;
                }
                counts[remaining][starter][previous_index] = total;
            }
        }
    }
    value_payload(&mut origins)?;
    let counts = Arc::new(counts);
    if let Some(mut values) = origins.map(|origins| origins.values.borrow_mut()) {
        values.storage(256)?;
    }
    cache.composed_counts[slot].insert(max, Arc::clone(&counts));
    Some(counts)
}

pub(super) fn admitted_text_value(text_type: &TextType, text: &str) -> Option<Value> {
    use filament_exact::{admit_text, Meter, Outcome, TextPayload};
    let payload = TextPayload::from_utf8(text.as_bytes()).ok()?;
    let unlimited = filament_exact::ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units: u64::MAX,
        result_units: u64::MAX,
        projection_bytes: u64::MAX,
    };
    match admit_text(&payload, text_type, &mut Meter::new(unlimited)) {
        Outcome::Completed(value) => Some(Value::Text(value)),
        Outcome::Undefined(_) | Outcome::Refused(_) | Outcome::Incomplete(_) => None,
    }
}

fn size_integer_nth(bits: u8, index: u128) -> Option<Value> {
    size_integer_nth_selected(bits, index, None)
}

fn size_integer_nth_selected(
    bits: u8,
    index: u128,
    admission: Option<&mut ChoiceValues<'_, '_>>,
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
        match admission {
            Some(admission) => admission.integer_mul(&magnitude, &Integer::from(-1_i64))?,
            None => magnitude.mul(&Integer::from(-1_i64)),
        }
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
pub(super) struct Odometer {
    radices: Vec<u128>,
    digits: Vec<u128>,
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

    fn advance(&mut self, work: &mut impl FnMut() -> Option<()>) -> Option<bool> {
        if self.exhausted {
            return Some(false);
        }
        if !self.started {
            self.started = true;
            for radix in &self.radices {
                work()?;
                if *radix == 0 {
                    self.exhausted = true;
                    return Some(false);
                }
            }
            return Some(true);
        }
        let mut position = self.digits.len();
        loop {
            work()?;
            let Some(previous) = position.checked_sub(1) else {
                self.exhausted = true;
                return Some(false);
            };
            position = previous;
            self.digits[position] += 1;
            if self.digits[position] < self.radices[position] {
                return Some(true);
            }
            self.digits[position] = 0;
        }
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn new_funded(
        radices: Vec<u128>,
        admission: &mut values::Values<'_>,
    ) -> Option<Self> {
        let mut digits = admission.capacity(radices.len())?;
        for _ in &radices {
            admission.work(1)?;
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
    pub(super) fn next_funded(
        &mut self,
        admission: &mut values::Values<'_>,
    ) -> Option<Option<Vec<u128>>> {
        if !self.advance(&mut || admission.work(1))? {
            return Some(None);
        }
        let mut digits = admission.capacity(self.digits.len())?;
        for digit in &self.digits {
            admission.work(1)?;
            admission.push(&mut digits, *digit)?;
        }
        Some(Some(digits))
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn arrangements_selected(
    base: u128,
    length: u128,
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<u128> {
    match origins {
        Some(_) => arrangements_impl::arrangements_with_work(base, length, &mut || {
            value_work(origins, 1).ok_or(())
        })
        .ok(),
        None => Some(arrangements(base, length)),
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn combinations_selected(
    base: u128,
    count: u128,
    repeat: bool,
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<u128> {
    match origins {
        Some(_) => combinations_impl::combinations_with_work(base, count, repeat, &mut || {
            value_work(origins, 1).ok_or(())
        })
        .ok(),
        None => Some(combinations(base, count, repeat)),
    }
}

/// `base` to the `exponent`, saturating at `u128::MAX`.
#[cfg(test)]
fn power(base: u128, exponent: u64) -> u128 {
    match power_selected(base, exponent, &mut None) {
        Some(value) => value,
        None => unreachable!("ordinary power has no refusal policy"),
    }
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn power_selected(
    base: u128,
    exponent: u64,
    origins: &mut Option<&mut ChoiceOrigins<'_, '_, '_>>,
) -> Option<u128> {
    let mut product = 1u128;
    for _ in 0..exponent {
        value_work(origins, 1)?;
        product = product.saturating_mul(base);
    }
    Some(product)
}

#[cfg(test)]
mod tests {
    use filament_exact::{CardinalityBound, IntegerInterval};
    use ix_trace_rs::trace;
    use unicode_normalization::UnicodeNormalization;

    use super::super::encode::{value_enc, Enc, Typing};
    use super::*;

    fn types() -> TypeEnvironment {
        TypeEnvironment::new([], []).expect("an empty environment admits")
    }

    /// `value`'s typed canonical form over the declarations `types`.
    fn typed(value: &Value, types: &TypeEnvironment) -> Enc {
        value_enc(value, Typing::with_variants(types, &[]))
    }

    fn int(lower: i64, upper: i64) -> ValueType {
        ValueType::Int(
            IntegerInterval::new(Integer::from(lower), Integer::from(upper)).expect("nonempty"),
        )
    }

    fn integer(value: &Value) -> String {
        match value {
            Value::Integer(integer) => integer.to_string(),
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
        let packages = fsl_model_intake::package_input(std::iter::empty::<&[u8]>())
            .expect("source-only package input");
        let models = admit_unit(
            &unit.selections().models,
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect("model selections");
        let graph = fsl_semantics::PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "clock-reference-domain".to_owned(),
            unit,
            models,
            Vec::new(),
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
            graph.scope().types(),
            &packages,
            ModelNormalizationLimits::default(),
        )
        .expect("checked source model");
        let owner_type = model
            .type_key(collection.owner().clone())
            .expect("declared owner type");
        let c1 = model
            .object_reference(owner_type, "c1")
            .expect("first owner");
        let c2 = model
            .object_reference(owner_type, "c2")
            .expect("second owner");
        let references = [c1.clone(), c2.clone()];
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
        let owners_only = Domain::of_with_clock_references(
            &value_type,
            &references,
            &[],
            graph.scope().types(),
            &RecordOrders::new(),
        )
        .expect("a clock reference domain is finite");
        assert_eq!(
            owners_only.len(),
            0,
            "an owner object is never a clock-place identity"
        );
        let clock_places = ["place-a", "place-b"].map(|name| {
            let Value::ClockReference(fixture) =
                crate::test_clock_reference::clock_reference_of(name)
            else {
                panic!("a canonical clock-place fixture")
            };
            ClockPlaceReference::new(
                c1.universe().clone(),
                fixture.text(),
                &mut fsl_foundation::native_allocation::NoQuotaReservation,
            )
            .expect("a supplied canonical clock-place identity")
        });
        let candidates = [c1.clone(), c2.clone()];
        let supplied = Domain::of_with_clock_references(
            &value_type,
            &candidates,
            &clock_places,
            graph.scope().types(),
            &RecordOrders::new(),
        )
        .expect("a clock reference domain is finite");
        assert_eq!(supplied.len(), 2);
        for (index, expected) in [(0, &clock_places[0]), (1, &clock_places[1])] {
            let Some(Value::Reference(actual)) = supplied.nth(index) else {
                panic!("a clock reference candidate");
            };
            assert_eq!(
                actual,
                super::clock_reference_as_object(expected).expect("place adapts")
            );
        }
        assert!(supplied.nth(2).is_none());
        let ordinary = Domain::of(
            &ValueType::Reference(collection.owner().clone()),
            &references,
            graph.scope().types(),
            &RecordOrders::new(),
        )
        .expect("ordinary references remain enumerable");
        assert_eq!(ordinary.len(), 2);
        for (index, expected) in [(0, c1), (1, c2)] {
            let Some(Value::Reference(actual)) = ordinary.nth(index) else {
                panic!("the ordinary reference domain retains both real owners");
            };
            assert_eq!(actual, expected);
        }
        assert!(ordinary.nth(2).is_none());
    }

    /// A supplied clock identity enumerates through optional values, collections,
    /// records, tuples and union cases, and the domain size is exact.
    #[trace("TC-3084", "FR-106-AC-80")]
    #[test]
    fn clock_reference_domains_enumerate_through_nested_carriers() {
        use filament_semantic_value::declaration::{FieldDeclaration, ObjectTypeDeclaration};

        let target = filament_exact::EffectiveId::new(
            None,
            filament_exact::OriginalDeclarationKey::new("filament/native", "Clock"),
        );
        let clock = ValueType::Reference(target.clone());
        let place = ObjectReference::new(
            crate::test_ids::universe_id(b"clock-owner"),
            target.clone(),
            filament_exact::ObjectId::new("place-a").expect("place id"),
        );
        let Value::ClockReference(fixture) =
            crate::test_clock_reference::clock_reference_of("place-a")
        else {
            panic!("a canonical clock-place fixture")
        };
        let clock_place = ClockPlaceReference::new(
            place.universe().clone(),
            fixture.text(),
            &mut fsl_foundation::native_allocation::NoQuotaReservation,
        )
        .expect("a supplied canonical clock-place identity");
        let expected_place = super::clock_reference_as_object(&clock_place).expect("place adapts");
        let record = crate::test_ids::node_key([21]);
        let tuple = crate::test_ids::node_key([22]);
        let union = crate::test_ids::node_key([23]);
        let types = TypeEnvironment::new(
            [
                CompositeDeclaration::new(
                    record.clone(),
                    "Record",
                    CompositeShape::Record(vec![
                        FieldDeclaration::new("clock", clock.clone(), Presence::Optional),
                        FieldDeclaration::new("flag", ValueType::Boolean, Presence::Required),
                    ]),
                ),
                CompositeDeclaration::new(
                    tuple.clone(),
                    "Tuple",
                    CompositeShape::Tuple(vec![ValueType::Boolean, clock.clone()]),
                ),
                CompositeDeclaration::new(
                    union.clone(),
                    "Choice",
                    CompositeShape::Union(vec![
                        UnionMemberDeclaration::from_verified(
                            UnionMember::from_admitted(union.clone(), "Flag").expect("case name"),
                            vec![ValueType::Boolean],
                        ),
                        UnionMemberDeclaration::from_verified(
                            UnionMember::from_admitted(union.clone(), "Clock").expect("case name"),
                            vec![clock.clone()],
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
        let sequence = ValueType::collection(CollectionType::new(
            CollectionKind::Sequence,
            clock.clone(),
            Some(CardinalityBound::new(0, 2).expect("bounded collection")),
        ));
        // One identity: a bare clock holds it, an option adds absence, a
        // sequence of at most two holds the empty and each repetition, a
        // record multiplies its optional clock (2) by its flag (2), a tuple
        // its flag by the clock, and a union sums its two cases.
        for (value_type, size) in [
            (clock.clone(), 1),
            (ValueType::option(clock), 2),
            (ValueType::option(sequence.clone()), 4),
            (sequence, 3),
            (ValueType::Composite(record), 4),
            (ValueType::Composite(tuple), 2),
            (ValueType::Composite(union), 3),
        ] {
            let domain = Domain::of_with_clock_references(
                &value_type,
                &[],
                std::slice::from_ref(&clock_place),
                &types,
                &RecordOrders::new(),
            )
            .unwrap_or_else(|| panic!("a clock domain for {value_type:?}"));
            assert_eq!(domain.len(), size, "domain size of {value_type:?}");
            assert!(domain.nth(size).is_none());
            let mut seen = 0;
            while let Some(value) = domain.nth(seen) {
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
        let domain = Domain::of(&int(-1, 1), &[], &types(), &RecordOrders::new())
            .expect("Int is enumerable");
        let values: Vec<String> = (0..domain.len())
            .map(|index| integer(&domain.nth(index).expect("in range")))
            .collect();
        assert_eq!(values, ["-1", "0", "1"]);
        assert!(domain.nth(3).is_none());

        let option = Domain::of(
            &ValueType::option(int(0, 1)),
            &[],
            &types(),
            &RecordOrders::new(),
        )
        .expect("enumerable");
        assert_eq!(option.len(), 3);
        let Some(Value::Option(none)) = option.nth(0) else {
            panic!("index 0 is an option")
        };
        assert!(none.payload().is_none());
    }

    /// FSpec FR-190's size domain is ordered least-magnitude first and has
    /// exactly `2^(bits + 1) - 1` signed integers.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-9")]
    #[test]
    fn size_bounded_integer_uses_the_pinned_size_order() {
        let domain = Domain::of_bounded(
            &ValueType::Integer,
            &[],
            &types(),
            &RecordOrders::new(),
            Some(3),
        )
        .expect("max_value_bits bounds Integer");
        let values: Vec<String> = (0..domain.len())
            .map(|index| integer(&domain.nth(index).expect("in range")))
            .collect();
        assert_eq!(
            values,
            ["0", "-1", "1", "-3", "-2", "2", "3", "-7", "-6", "-5", "-4", "4", "5", "6", "7"]
        );
        assert_eq!(domain.len(), 15);
        assert!(domain.nth(15).is_none());
    }

    /// FR-120: a sequence with a declared maximum ranges over every length
    /// from its minimum to its maximum; with `Int[0, 1]` elements and bound
    /// `[0, 2]` that is 1 + 2 + 4 sequences.
    #[trace("TC-471", "FR-120-AC-2")]
    #[test]
    fn a_bounded_sequence_ranges_over_every_length() {
        let sequence = ValueType::collection(CollectionType::new(
            CollectionKind::Sequence,
            int(0, 1),
            Some(CardinalityBound::new(0, 2).expect("bound")),
        ));
        let domain =
            Domain::of(&sequence, &[], &types(), &RecordOrders::new()).expect("enumerable");
        assert_eq!(domain.len(), 7);
        let lengths: Vec<usize> = (0..7)
            .map(|index| match domain.nth(index) {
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
        assert!(Domain::of(&ValueType::String, &[], &types(), &RecordOrders::new()).is_none());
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
            TypeEnvironment::new(declarations, []).expect("the declarations admit"),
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
            composite_values::<()>(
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
        use filament_exact::UnionMember;
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([5]);
        let member = |name: &str, _key: u8, positions: Vec<ValueType>| {
            UnionMemberDeclaration::from_verified(
                UnionMember::from_admitted(union.clone(), name).expect("a member name"),
                positions,
            )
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
        let types = TypeEnvironment::new([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(union.clone()), &types));
        let values = composite_values::<()>(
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
        use filament_exact::UnionMember;
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([12]);
        let case = |_byte: u8, name: &str| {
            UnionMember::from_admitted(union.clone(), name).expect("a member name")
        };
        let (zed, alpha) = (case(13, "Zed"), case(14, "Alpha"));
        let declaration = CompositeDeclaration::new(
            union.clone(),
            "Ordered",
            CompositeShape::Union(vec![
                UnionMemberDeclaration::from_verified(zed.clone(), vec![]),
                UnionMemberDeclaration::from_verified(alpha.clone(), vec![]),
            ]),
        );
        let types = TypeEnvironment::new([declaration], []).expect("the declaration admits");
        let domain = Domain::of(
            &ValueType::Composite(union),
            &[],
            &types,
            &RecordOrders::new(),
        )
        .expect("a finite domain");
        let names: Vec<String> = (0..domain.len())
            .map(|index| match domain.nth(index) {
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
        use filament_exact::UnionMember;
        use filament_semantic_value::declaration::UnionMemberDeclaration;
        let union = crate::test_ids::node_key([9]);
        let empty = UnionMember::from_admitted(union.clone(), "Empty").expect("a member name");
        let enabled = UnionMember::from_admitted(union.clone(), "Enabled").expect("a member name");
        let declaration = CompositeDeclaration::new(
            union.clone(),
            "Choice",
            CompositeShape::Union(vec![
                UnionMemberDeclaration::from_verified(empty.clone(), vec![]),
                UnionMemberDeclaration::from_verified(enabled.clone(), vec![ValueType::Boolean]),
            ]),
        );
        let types = TypeEnvironment::new([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(union.clone()), &types));
        let values = composite_values::<()>(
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
        let types = TypeEnvironment::new([declaration], []).expect("the declaration admits");
        assert!(enumerable_in(&ValueType::Composite(tuple.clone()), &types));
        let values = composite_values::<()>(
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
                (*first, second.to_string())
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
        let first = composite_values::<()>(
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
            ValueType::collection(CollectionType::new(
                CollectionKind::OrderedSet,
                element,
                Some(CardinalityBound::new(0, max).expect("bound")),
            ))
        };
        let render = |value_type: &ValueType| -> Vec<String> {
            let domain = Domain::of(value_type, &[], &types(), &RecordOrders::new())
                .expect("a finite domain");
            let values: Vec<String> = (0..domain.len())
                .map(|index| format!("{:?}", domain.nth(index).expect("in range")))
                .collect();
            assert!(domain.nth(domain.len()).is_none());
            values
        };
        let booleans = render(&ordered(ValueType::Boolean, 2));
        assert_eq!(booleans.len(), 5);
        let flags = |value: &str| -> Vec<bool> {
            value
                .match_indices("Boolean(")
                .map(|(at, _)| value[at + 8..].starts_with("true"))
                .collect()
        };
        let shapes: Vec<Vec<bool>> = booleans.iter().map(|value| flags(value)).collect();
        assert_eq!(
            shapes,
            [
                vec![],
                vec![false],
                vec![true],
                vec![false, true],
                vec![true, false]
            ]
        );
        let small = render(&ordered(int(0, 2), 3));
        assert_eq!(small.len(), 16);
        let digits = |value: &str| -> String {
            value
                .match_indices("Integer(Integer(")
                .map(|(at, _)| value[at + 16..].chars().next().unwrap_or('?'))
                .collect()
        };
        let order: Vec<String> = small.iter().map(|value| digits(value)).collect();
        let wide: Vec<String> = render(&ordered(int(0, 2), 5))
            .iter()
            .map(|value| digits(value))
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
        let huge = Integer::from(u64::MAX).add(&Integer::from(u64::MAX));
        let element =
            ValueType::Int(IntegerInterval::new(Integer::from(0_i64), huge).expect("nonempty"));
        let ordered = ValueType::collection(CollectionType::new(
            CollectionKind::OrderedSet,
            element,
            Some(CardinalityBound::new(0, 4).expect("bound")),
        ));
        let domain =
            Domain::of(&ordered, &[], &types(), &RecordOrders::new()).expect("a finite domain");
        assert_eq!(domain.len(), u128::MAX);
        // Within 128 bits the sum is exact: 1 + 3 + 3 * 2 + 3 * 2 * 1.
        let small = ValueType::collection(CollectionType::new(
            CollectionKind::OrderedSet,
            int(0, 2),
            Some(CardinalityBound::new(0, 4).expect("bound")),
        ));
        let exact = Domain::of(&small, &[], &types(), &RecordOrders::new()).expect("finite");
        assert_eq!(exact.len(), 16);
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
            ValueType::map(
                filament_exact::MapType::new(
                    keys,
                    values,
                    Some(CardinalityBound::new(min, max).expect("ordered")),
                )
                .expect("a leaf key"),
            )
        };
        let size = |value: &ValueType| Domain::map_size(value, &[], &types(), &RecordOrders::new());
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
        let wide = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(u64::MAX)).expect("nonempty"),
        );
        assert_eq!(size(&map(wide.clone(), wide, 0, 40)), Some(u128::MAX));
        // A declared bound far above the key count costs no more than the keys:
        // 1 + 2*2 + 1*4 = 9 for two Boolean keys and two values.
        let started = std::time::Instant::now();
        for upper in [10_000_000, u64::MAX] {
            assert_eq!(
                size(&map(ValueType::Boolean, ValueType::Boolean, 0, upper)),
                Some(9)
            );
        }
        let wide_keys = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(9_999_999_i64))
                .expect("nonempty"),
        );
        assert_eq!(
            size(&map(wide_keys, ValueType::Boolean, 0, u64::MAX)),
            Some(u128::MAX)
        );
        assert!(started.elapsed() < std::time::Duration::from_secs(5));
        // A bound that excludes the large terms does not saturate: 200 keys
        // and one value held to exactly 200 entries is one map, and a lower
        // bound above the key count leaves none.
        let keys200 = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(199_i64)).expect("nonempty"),
        );
        let one_value = ValueType::Int(
            IntegerInterval::new(Integer::from(0_i64), Integer::from(0_i64)).expect("nonempty"),
        );
        assert_eq!(
            size(&map(keys200.clone(), one_value.clone(), 200, 200)),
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
            Domain::of(
                &ValueType::Text(TextType::new(0, max, profile).expect("Text bounds")),
                &[],
                &types(),
                &RecordOrders::new(),
            )
            .expect("finite Text domain")
        };
        let unicode = text(2, filament_exact::TextProfile::UnicodeScalars);
        assert_eq!(unicode.len(), 1_236_687_452_161);
        let text_at = |domain: &Domain, index| match domain.nth(index) {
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
        assert_eq!(binary.len(), 2_668_545);
        assert_eq!(text_at(&binary, 18_434), "\u{1}");
        assert_eq!(text_at(&binary, 2_359_425), "\u{80}");
        assert_eq!(text_at(&binary, 2_607_105), "\u{800}");
        assert_eq!(text_at(&binary, 2_668_544), "\u{ffff}");

        let single = |profile| {
            Domain::of(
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
        for index in [0, 1, 2, 3, 4, nfc.len() / 2, nfc.len() - 1] {
            let value = text_at(&nfc, index);
            assert!(value.chars().eq(value.chars().nfc()));
        }
    }
}

#[cfg(test)]
mod clock_reference_tests {
    use super::{clock_reference_paths, enumerable, Domain, RecordOrders};
    use filament_exact::{Value, ValueType};
    use filament_semantic_value::declaration::TypeEnvironment;
    use ix_trace_rs::trace;

    /// FR-230-AC-71: a clock-place reference carrier is not enumerated by the
    /// ordinary domain; its identities come from the clock-reference domain.
    #[trace("FR-230-AC-71", "TC-3084")]
    #[test]
    fn a_clock_reference_is_not_ordinarily_enumerable() {
        assert!(!enumerable(&ValueType::ClockReference));
        assert!(!enumerable(&ValueType::option(ValueType::ClockReference)));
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
        let types = TypeEnvironment::new([], []).expect("an empty environment admits");
        let domain = Domain::of_with_clock_references(
            &ValueType::ClockReference,
            &[],
            std::slice::from_ref(&expected),
            &types,
            &RecordOrders::new(),
        )
        .expect("the model supplies a finite ClockReference domain");
        assert_eq!(domain.len(), 1);
        let Some(Value::ClockReference(actual)) = domain.nth(0) else {
            panic!("the candidate is a kernel ClockReference value");
        };
        assert_eq!(actual, expected);
        assert!(domain.nth(1).is_none());
        assert_eq!(
            clock_reference_paths(&ValueType::option(ValueType::ClockReference), &types),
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
                ValueType::option(inner)
            } else {
                ValueType::Collection(Arc::new(CollectionType::new(
                    CollectionKind::Sequence,
                    inner,
                    Some(bound(0, 1)),
                )))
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
                FieldDeclaration::new("leaf", leaf.clone(), Presence::Optional)
            } else {
                FieldDeclaration::new(
                    "next",
                    ValueType::Composite(key(at + 1)),
                    Presence::Required,
                )
            };
            CompositeDeclaration::new(key(at), "R", CompositeShape::Record(vec![field]))
        });
        TypeEnvironment::new(declarations, []).expect("the declarations admit")
    }

    /// FR-752-AC-9/10 (TC-902): a 100,000-level option and sequence chain
    /// builds its domain, counts it, unranks its deepest value, is classified
    /// enumerable and drops, on a 512 KiB stack.
    #[trace("FR-752-AC-9", "FR-752-AC-10", "TC-902")]
    #[test]
    fn a_deep_option_and_sequence_domain_runs_on_a_small_stack() {
        on_small_stack(|| {
            let types = TypeEnvironment::new([], []).expect("an empty environment admits");
            let value_type = option_and_sequence_chain(DEPTH, ValueType::Boolean);
            assert!(enumerable(&value_type));
            assert!(finite(&value_type, &types));
            assert!(unenumerable_paths(&value_type, &types).is_empty());
            let domain =
                Domain::of(&value_type, &[], &types, &RecordOrders::new()).expect("a domain");
            let len = domain.len();
            assert_eq!(len, 2 + DEPTH as u128);
            assert!(domain.nth(len - 1).is_some(), "the deepest value unranks");
            assert!(domain.nth(len).is_none(), "past the end");
            drop(domain);

            let unbounded = option_and_sequence_chain(DEPTH, ValueType::Integer);
            assert!(!enumerable(&unbounded));
            assert!(Domain::of(&unbounded, &[], &types, &RecordOrders::new()).is_none());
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
            let domain = Domain::of(&root, &[], &types, &RecordOrders::new()).expect("a domain");
            // The optional Boolean leaf: absent, false, true.
            assert_eq!(domain.len(), 3);
            assert!(domain.nth(2).is_some());
            assert!(domain.nth(3).is_none());
            let values =
                composite_values::<()>(&root, &[], &types, &RecordOrders::new(), || Ok(()))
                    .expect("no stop")
                    .expect("a finite space");
            assert_eq!(values.len(), 3);
            drop(values);
            drop(domain);

            let types = record_chain(DEPTH, ValueType::Integer);
            assert!(!enumerable_in(&root, &types));
            assert!(Domain::of(&root, &[], &types, &RecordOrders::new()).is_none());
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
            ValueType::map(
                MapType::new(ValueType::Boolean, values, Some(bound(0, 1))).expect("a leaf key"),
            )
        };
        let types = TypeEnvironment::new([], []).expect("an empty environment admits");
        // No entry, or one of 2 keys with one of 2 values.
        assert_eq!(
            Domain::map_size(&map(ValueType::Boolean), &[], &types, &RecordOrders::new()),
            Some(5)
        );
        // 1 + 2 * 5.
        assert_eq!(
            Domain::map_size(
                &map(map(ValueType::Boolean)),
                &[],
                &types,
                &RecordOrders::new()
            ),
            Some(11)
        );
        assert_eq!(
            Domain::map_size(
                &map(map(ValueType::Integer)),
                &[],
                &types,
                &RecordOrders::new()
            ),
            None
        );
        on_small_stack(move || {
            let types = TypeEnvironment::new([], []).expect("an empty environment admits");
            let deep = (0..DEPTH).fold(ValueType::Boolean, |inner, _| map(inner));
            assert_eq!(
                Domain::map_size_with_clock_references(
                    &deep,
                    &[],
                    &[],
                    &types,
                    &RecordOrders::new()
                ),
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
                space = Space::Union(vec![(
                    UnionMember::from_admitted(declaration.clone(), "Next").expect("a member"),
                    vec![space],
                )]);
            }
            drop(space);
        });
    }

    /// A record that holds an optional value of itself has no finite domain:
    /// the declaration is met again below itself through the option.
    #[test]
    fn a_record_nested_in_itself_through_an_option_has_no_domain() {
        let types = TypeEnvironment::new(
            [CompositeDeclaration::new(
                key(0),
                "Loop",
                CompositeShape::Record(vec![FieldDeclaration::new(
                    "next",
                    ValueType::option(ValueType::Composite(key(0))),
                    Presence::Required,
                )]),
            )],
            [],
        )
        .expect("the declaration admits");
        let root = ValueType::Composite(key(0));
        assert!(Domain::of(&root, &[], &types, &RecordOrders::new()).is_none());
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
                let Some(declared) = types.composite(declaration.clone()) else {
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
                if Domain::of(other, &[], types, &RecordOrders::new()).is_none() {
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
                    match types
                        .composite(key.clone())
                        .map(CompositeDeclaration::shape)
                    {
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
            8 => ValueType::option(ValueType::ClockReference),
            1 => ValueType::Integer,
            2 => ValueType::option(ValueType::Composite(key(rng.below(declarations)))),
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
            let environment = (0..declarations).map(|at| {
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
                        UnionMemberDeclaration::from_verified(
                            UnionMember::from_admitted(key(at), "A").expect("a member"),
                            members,
                        ),
                        UnionMemberDeclaration::from_verified(
                            UnionMember::from_admitted(key(at), "B").expect("a member"),
                            vec![member(&mut rng, declarations)],
                        ),
                    ]),
                };
                CompositeDeclaration::new(key(at), "T", shape)
            });
            let Ok(types) = TypeEnvironment::new(environment.collect::<Vec<_>>(), []) else {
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
