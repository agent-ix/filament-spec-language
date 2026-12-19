// SPDX-License-Identifier: AGPL-3.0-or-later
//! The place-id codec shared by clock-reference evaluation and admission.

use filament_exact::{
    Bounds, EffectiveId, ObjectId, ObjectReference, OriginalDeclarationKey, Stop, StorageBudget,
    Value,
};
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;

mod membership;

/// One row of a clock place's `resolved_path` (FSpec FR-322 "Timed-model
/// nodes"): for one path step, its declaring type, the member it resolves
/// to and that member's declared type, and for a step a slot follows, the
/// collection's kind and bounds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlaceRow {
    /// The declaring object, record, variant or collection type.
    pub declaring_type: String,
    /// The member identity: a field's declaration key, `<type>/union/<case>`
    /// (`<type>/<case>` of a source timed model) or `<collection>[slot]`.
    pub member_identity: String,
    /// The member's declared type, rendered.
    pub member_type: String,
    /// `sequence`, `set`, `bag`, `ordered_set` when a slot step follows,
    /// else `none`.
    pub collection_kind: String,
    /// The collection's minimum when a slot step follows, else empty.
    pub minimum: String,
    /// The collection's maximum (`unbounded` with none) when a slot step
    /// follows, else empty.
    pub maximum: String,
}

/// The package of the native clock target.
const CLOCK_PACKAGE: &str = "filament/native";
/// The declaration node of the native clock target.
const CLOCK_NODE: &str = "Clock";

/// Effective object type identity carried by a canonical clock-place reference.
///
/// # Errors
/// The kernel stop of building the identity under the caller's bounds and
/// storage.
pub fn clock_reference_target(
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<EffectiveId, Stop> {
    let original = OriginalDeclarationKey::construct(
        CLOCK_PACKAGE.to_owned(),
        CLOCK_NODE.to_owned(),
        bounds,
        storage,
    )?;
    EffectiveId::construct(None, original, bounds, storage)
}

/// The kernel type of `Reference<Clock>` (FR-230-AC-71).
pub fn clock_reference_type() -> filament_exact::ValueType {
    filament_exact::ValueType::ClockReference
}

/// Route-neutral declared clock identity and its canonical text grammar.
pub mod identity;
/// Authenticated source declaration spelling shared by emission and clock ids.
pub mod normalization;
/// Normalized typed clock paths shared by the source and admitted routes.
pub mod path;

/// Whether the target type is the native clock reference's exact target,
/// compared on its owner chain without constructing another identity.
#[implements("FR-230-AC-45", "FR-226-AC-13")]
pub fn is_clock_type(target: &EffectiveId) -> bool {
    matches!(
        target.owner_chain(),
        [original] if original.package() == CLOCK_PACKAGE && original.node() == CLOCK_NODE
    )
}

/// The FSL runtime type of an admitted Clock-reference DATA scalar.
/// This is the same canonical native target used by source checking.
pub fn reference_type() -> filament_exact::ValueType {
    clock_reference_type()
}

/// Whether S names an actual object declaration the real owner conforms to.
/// This uses type provenance independently of the remaining Clock paths, so
/// removing the last Clock does not turn a same-scope stale path into a
/// disagreement with the authenticated model scope.
///
/// # Errors
/// The kernel stop of a conformance check under the caller's bounds.
pub fn is_declared_owner_scope(
    scope: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    for declaration in types.object_types() {
        bounds.poll()?;
        let target = declaration.key_ref();
        let original = target.original();
        let key = filament_checked::key::DeclarationKey {
            package: original.package().to_owned(),
            node: original.node().to_owned(),
        };
        if declarations.source_declarations().catalog_scope(&key) == Some(scope)
            && types.conforms(owner.object_type(), target, bounds, storage)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The same owner-scope check with every comparison polling the caller's
/// cancellation, used by the check crate's clock-scope regression.
///
/// # Errors
/// The kernel stop of the caller's bounds or storage.
#[cfg(feature = "test-support")]
pub fn is_declared_owner_scope_with_budget(
    scope: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, identity::IdentityError> {
    membership::Check::new(bounds, storage).owner_scope(scope, owner, declarations, types)
}

/// Checked declaration context retained for the trusted same-run Rust-state
/// seam. This is not admission authority for externally supplied references.
#[derive(Clone, Debug, Default)]
pub struct DeclaredClockPlaces {
    declarations: normalization::ClockDeclarationTable,
}

impl DeclaredClockPlaces {
    /// A context without original declaration provenance cannot validate a
    /// transported v2 identity. Callers with an admitted table attach it below.
    pub fn new() -> Self {
        Self::default()
    }

    /// Retain the exact checked declaration table once for model observations.
    pub fn with_declaration_table(table: &normalization::ClockDeclarationTable) -> Self {
        Self {
            declarations: table.clone(),
        }
    }

    /// Validate a same-run reference, polling the caller's cancellation at
    /// every comparison and reserving the decoded identity against `storage`.
    ///
    /// # Errors
    /// The kernel stop of the caller's bounds or storage, or the native
    /// codec refusal, without replacing it.
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub fn contains_with_budget(
        &self,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, crate::model::observation::ObservationPreparationError> {
        membership::Check::new(bounds, storage)
            .contains(&self.declarations, reference, owner, types)
            .map_err(membership::error)
    }

    /// Check a reference already produced or admitted within this model run.
    /// The caller has the real owner from that run. Population membership of
    /// hostile raw input belongs to raw admission, never to this trusted seam.
    ///
    /// # Errors
    /// The kernel stop of a conformance check under the caller's bounds.
    pub fn contains(
        &self,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &TypeEnvironment,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        if !is_clock_type(reference.object_type()) || reference.universe() != owner.universe() {
            return Ok(false);
        }
        let text = reference.object().as_str();
        let limit = u64::try_from(text.len()).unwrap_or(u64::MAX);
        let Ok(identity) =
            identity::PlaceIdentity::decode(text, filament_canonical::Limits::new(limit))
        else {
            return Ok(false);
        };
        is_declared_identity(
            &identity,
            &identity.population,
            owner,
            &self.declarations,
            types,
            bounds,
            storage,
        )
    }
}

/// Validate a decoded identity against an explicitly authenticated population,
/// real owner and the checked declaration table. This never searches for a
/// population by an owner's type, universe or local key.
///
/// The outer K2 universe and native Clock target are retained by
/// [`encode_identity`]; callers validating an existing typed reference check
/// those outer fields as well. Raw admission obtains them from its real owner.
///
/// # Errors
/// The kernel stop of a conformance check under the caller's bounds.
pub fn is_declared_identity(
    identity: &identity::PlaceIdentity,
    population: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    Ok(is_declared_template(
        identity,
        population,
        owner,
        declarations,
        types,
        bounds,
        storage,
    )? && has_valid_selectors(identity))
}

/// Whether the identity names a declared clock-place template of `owner` in
/// `population`, whatever its selectors (the half of [`is_declared_identity`]
/// whose failure is a dangling place).
///
/// # Errors
/// The kernel stop of a conformance check under the caller's bounds.
pub fn is_declared_template(
    identity: &identity::PlaceIdentity,
    population: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    if &identity.population != population
        || identity.owner != owner.object().as_str()
        || declarations.origin(&identity.template).is_none()
    {
        return Ok(false);
    }
    for (_, place) in declarations.run_places() {
        bounds.poll()?;
        if place.template.as_ref() == &identity.template
            && types.conforms(owner.object_type(), &place.owner, bounds, storage)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Whether the identity's selectors are exactly those the declared template
/// admits: one per collection entry, at its path position, below any declared
/// maximum (the half of [`is_declared_identity`] whose failure is an invalid
/// value, FR-106-AC-80).
pub fn has_valid_selectors(identity: &identity::PlaceIdentity) -> bool {
    let mut indices = identity.indices.iter();
    for (position, step) in identity.template.path.iter().enumerate() {
        let identity::PathEntry::Collection { shape, .. } = step else {
            continue;
        };
        let Some(index) = indices.next() else {
            return false;
        };
        if index.path_position.as_str() != position.to_string() {
            return false;
        }
        if let Some(maximum) = &shape.maximum {
            // Canonical nonnegative decimal metadata orders by digit count,
            // then bytes. No selector is truncated to a machine integer.
            let index = index.index.as_str();
            let maximum = maximum.as_str();
            if (index.len(), index) >= (maximum.len(), maximum) {
                return false;
            }
        }
    }
    indices.next().is_none()
}

/// Native-clock reference leaves in data values, including nested wrappers.
pub(crate) fn references_in<'a>(
    values: impl IntoIterator<Item = &'a Value>,
) -> Vec<&'a ObjectReference> {
    let mut pending: Vec<_> = values.into_iter().collect();
    let mut references = Vec::new();
    while let Some(value) = pending.pop() {
        match value {
            Value::Reference(reference) => {
                if is_clock_type(reference.object_type()) {
                    references.push(reference);
                }
            }
            Value::Option(option) => pending.extend(option.payload()),
            Value::Collection(collection) => pending.extend(collection.elements()),
            Value::Composite(composite) => {
                pending.extend(composite.slots().iter().filter_map(|slot| match slot {
                    filament_exact::FieldValue::Present(value) => Some(value),
                    _ => None,
                }))
            }
            Value::Union(union) => pending.extend(union.payload()),
            Value::Map(map) => {
                for (key, value) in map.entries() {
                    pending.extend([key, value]);
                }
            }
            Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Uuid(_)
            | Value::Timestamp(_)
            | Value::Enum(_)
            // The kernel's clock-place reference is not an `ObjectReference`;
            // this collector gathers only the object-reference identities that
            // the pre-FR-230-AC-71 admission builds (QSL-3002).
            | Value::ClockReference(_)
            | Value::Population(_)
            // This marker carries no reference payload to traverse.
            | Value::UnavailableSequenceOccurrence => {}
        }
    }
    references
}

/// Collect native Clock leaves with cancellation polled at every step and
/// the work stack and result reserved against `storage` before they grow.
///
/// # Errors
/// The kernel stop of the caller's bounds or storage, before the stack or
/// result allocation it refuses.
#[implements("FR-226-AC-13")]
pub(crate) fn references_in_with_budget<'a>(
    values: impl IntoIterator<Item = &'a Value>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<&'a ObjectReference>, crate::model::observation::ObservationPreparationError> {
    use filament_exact::{Needed, PhysicalStop, StorageLease};

    fn push<T>(output: &mut Vec<T>, value: T, lease: &mut StorageLease) -> Result<(), Stop> {
        if output.len() == output.capacity() {
            let unrepresentable = || {
                Stop::Physical(PhysicalStop::Capacity {
                    requested: Needed::Unrepresentable,
                })
            };
            let bytes = u64::try_from(std::mem::size_of::<T>()).map_err(|_| unrepresentable())?;
            let total = lease
                .bytes()
                .checked_add(bytes)
                .ok_or_else(unrepresentable)?;
            lease.resize(total)?;
            output.try_reserve_exact(1).map_err(|_| {
                Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: std::mem::size_of::<T>(),
                })
            })?;
        }
        output.push(value);
        Ok(())
    }
    fn extend<T>(
        output: &mut Vec<T>,
        values: impl IntoIterator<Item = T>,
        bounds: &Bounds,
        lease: &mut StorageLease,
    ) -> Result<(), Stop> {
        for value in values {
            bounds.poll()?;
            push(output, value, lease)?;
        }
        Ok(())
    }
    let mut lease = storage.reserve(0)?;
    let mut pending = Vec::new();
    extend(&mut pending, values, bounds, &mut lease)?;
    let mut references = Vec::new();
    loop {
        bounds.poll()?;
        let Some(value) = pending.pop() else {
            break;
        };
        match value {
            Value::Reference(reference) => {
                if is_clock_type(reference.object_type()) {
                    push(&mut references, reference, &mut lease)?;
                }
            }
            Value::Option(option) => extend(&mut pending, option.payload(), bounds, &mut lease)?,
            Value::Collection(collection) => {
                extend(&mut pending, collection.elements(), bounds, &mut lease)?
            }
            Value::Composite(composite) => extend(
                &mut pending,
                composite.slots().iter().filter_map(|slot| match slot {
                    filament_exact::FieldValue::Present(value) => Some(value),
                    _ => None,
                }),
                bounds,
                &mut lease,
            )?,
            Value::Union(union) => extend(&mut pending, union.payload(), bounds, &mut lease)?,
            Value::Map(map) => {
                for (key, value) in map.entries() {
                    bounds.poll()?;
                    extend(&mut pending, [key, value], bounds, &mut lease)?;
                }
            }
            Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::Text(_)
            | Value::String(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Uuid(_)
            | Value::Timestamp(_)
            | Value::Enum(_)
            | Value::ClockReference(_)
            | Value::Population(_)
            | Value::UnavailableSequenceOccurrence => {}
        }
    }
    Ok(references)
}

/// Materialize a normalized v2 identity in the actual owner's existing K2
/// universe. Declaration and population authentication belong to the caller;
/// this shared encoder neither guesses an owner population nor creates one.
///
/// # Errors
/// The canonical codec's exact refusal, including its caller-supplied byte
/// bound, a malformed identity whose local owner key does not match, or the
/// kernel stop of building the reference under the caller's bounds.
pub fn encode_identity(
    owner: &ObjectReference,
    identity: &identity::PlaceIdentity,
    limits: filament_canonical::Limits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ObjectReference, identity::IdentityError> {
    if identity.owner != owner.object().as_str() {
        return Err(identity::IdentityError::Malformed);
    }
    let encoded = identity.encode(limits)?;
    let object = ObjectId::construct(encoded, bounds, storage)?;
    Ok(ObjectReference::construct(
        owner.universe().clone(),
        clock_reference_target(bounds, storage)?,
        object,
        bounds,
        storage,
    )?)
}

/// Encode the place text for the actual owner with cancellation polled and
/// every temporary and the output reserved against `storage`. The caller
/// retains that owner's K2 universe when constructing a Clock value; this
/// function clones no owner or target identity and does not substitute
/// transport validation.
///
/// # Errors
/// The malformed/canonical identity refusal, or the kernel stop of the
/// caller's bounds or storage.
#[implements("FR-230-AC-43", "FR-226-AC-13")]
pub fn encode_identity_text_with(
    owner: &ObjectReference,
    identity: &identity::PlaceIdentity,
    limits: filament_canonical::Limits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, identity::IdentityError> {
    validate_identity_owner(owner, identity, &mut || Ok(bounds.poll()?))?;
    identity.encode_with_preparation(limits, bounds, storage)
}

#[implements("FR-230-AC-43", "FR-226-AC-13")]
fn validate_identity_owner(
    owner: &ObjectReference,
    identity: &identity::PlaceIdentity,
    work: &mut impl FnMut() -> Result<(), identity::IdentityError>,
) -> Result<(), identity::IdentityError> {
    let (mut authored, mut actual) = (identity.owner.bytes(), owner.object().as_str().bytes());
    loop {
        work()?;
        match (authored.next(), actual.next()) {
            (Some(authored), Some(actual)) if authored == actual => {}
            (None, None) => return Ok(()),
            _ => return Err(identity::IdentityError::Malformed),
        }
    }
}
