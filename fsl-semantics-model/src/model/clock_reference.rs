// SPDX-License-Identifier: AGPL-3.0-or-later
//! The place-id codec shared by clock-reference evaluation and admission.

use filament_exact::{ObjectId, ObjectReference, Value};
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

/// Effective object type identity carried by a canonical clock-place reference.
pub fn clock_reference_target() -> filament_exact::EffectiveId {
    filament_exact::EffectiveId::new(
        None,
        filament_exact::OriginalDeclarationKey::new("filament/native", "Clock"),
    )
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

/// Whether the target type is the native clock reference's exact target.
pub fn is_clock_type(target: &filament_exact::EffectiveId) -> bool {
    target == &clock_reference_target()
}

/// Compare the canonical native target without constructing another identity.
///
/// # Errors
/// The caller refuses an actual inspection or text comparison.
#[implements("FR-230-AC-45", "FR-226-AC-13")]
pub fn is_clock_type_with(
    target: &filament_exact::EffectiveId,
    budget: &mut (impl filament_exact::IntegerDecimalBudget + ?Sized),
) -> Result<bool, filament_exact::ReservationDenied> {
    budget.work(1)?;
    let [original] = target.owner_chain() else {
        return Ok(false);
    };
    Ok(
        crate::model::key::text_equal_with_work(original.package(), "filament/native", &mut |n| {
            budget.work(n)
        })? && crate::model::key::text_equal_with_work(original.node(), "Clock", &mut |n| {
            budget.work(n)
        })?,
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
pub fn is_declared_owner_scope(
    scope: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> bool {
    types.object_types().any(|declaration| {
        let target = declaration.key();
        let original = target.original();
        let key = filament_checked::key::DeclarationKey {
            package: original.package().to_owned(),
            node: original.node().to_owned(),
        };
        declarations.source_declarations().catalog_scope(&key) == Some(scope)
            && types.conforms(owner.object_type().clone(), target)
    })
}

/// Budgeted counterpart used by the check crate's clock-scope regression.
#[cfg(feature = "test-support")]
pub fn is_declared_owner_scope_with_budget<B>(
    scope: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    budget: &mut B,
) -> Result<
    bool,
    identity::IdentityError<crate::model::object_environment::ReferenceOriginProjectionError>,
>
where
    B: fsl_foundation::budget::DiagnosticPreparationBudget
        + crate::model::footprint::FootprintBudget
        + ?Sized,
{
    membership::Check::new(Some(budget)).owner_scope(scope, owner, declarations, types)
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
    pub fn with_declaration_table(
        table: &normalization::ClockDeclarationTable,
    ) -> Self {
        Self {
            declarations: table.clone(),
        }
    }

    /// Validate a same-run reference with the original preparation owner.
    ///
    /// # Errors
    /// The first caller admission or native codec refusal, without replacing it.
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub fn contains_with_budget<B>(
        &self,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        budget: &mut B,
    ) -> Result<bool, crate::model::observation::ObservationPreparationError>
    where
        B: fsl_foundation::budget::DiagnosticPreparationBudget
            + crate::model::footprint::FootprintBudget
            + ?Sized,
    {
        membership::Check::new(Some(budget))
            .contains(&self.declarations, reference, owner, types)
            .map_err(membership::error)
    }

    /// Check a reference already produced or admitted within this model run.
    /// The caller has the real owner from that run. Population membership of
    /// hostile raw input belongs to raw admission, never to this trusted seam.
    pub fn contains(
        &self,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &filament_semantic_value::declaration::TypeEnvironment,
    ) -> bool {
        if !is_clock_type(reference.object_type()) || reference.universe() != owner.universe() {
            return false;
        }
        let text = reference.object().as_str();
        let limit = u64::try_from(text.len()).unwrap_or(u64::MAX);
        let Ok(identity) =
            identity::PlaceIdentity::decode(text, filament_canonical::Limits::new(limit))
        else {
            return false;
        };
        is_declared_identity(
            &identity,
            &identity.population,
            owner,
            &self.declarations,
            types,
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
pub fn is_declared_identity(
    identity: &identity::PlaceIdentity,
    population: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> bool {
    is_declared_template(identity, population, owner, declarations, types)
        && has_valid_selectors(identity)
}

/// Whether the identity names a declared clock-place template of `owner` in
/// `population`, whatever its selectors (the half of [`is_declared_identity`]
/// whose failure is a dangling place).
pub fn is_declared_template(
    identity: &identity::PlaceIdentity,
    population: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> bool {
    if &identity.population != population
        || identity.owner != owner.object().as_str()
        || declarations.origin(&identity.template).is_none()
    {
        return false;
    }
    declarations.run_places().any(|(_, place)| {
        place.template.as_ref() == &identity.template
            && types.conforms(owner.object_type().clone(), place.owner.clone())
    })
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

/// Collect native Clock leaves under the original caller's admission policy.
///
/// # Errors
/// The first refusal occurs before its stack/result allocation or inspection.
#[implements("FR-226-AC-13")]
pub(crate) fn references_in_with_budget<'a, B>(
    values: impl IntoIterator<Item = &'a Value>,
    budget: &mut B,
) -> Result<Vec<&'a ObjectReference>, crate::model::observation::ObservationPreparationError>
where
    B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized,
{
    use crate::model::observation::ObservationPreparationError as Error;
    fn push<T, B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized>(
        output: &mut Vec<T>,
        value: T,
        budget: &mut B,
    ) -> Result<(), Error> {
        budget
            .reserve(std::mem::size_of::<T>())
            .map_err(|_| Error::Denied)?;
        if output.len() == output.capacity() {
            let requested = output
                .len()
                .checked_add(1)
                .and_then(|n| n.checked_mul(std::mem::size_of::<T>()))
                .ok_or(Error::SizeOverflow)?;
            budget
                .permit_allocation(requested)
                .map_err(|_| Error::Denied)?;
            output
                .try_reserve_exact(1)
                .map_err(|_| Error::Allocation { requested })?;
        }
        output.push(value);
        Ok(())
    }
    fn extend<T, B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized>(
        output: &mut Vec<T>,
        values: impl IntoIterator<Item = T>,
        budget: &mut B,
    ) -> Result<(), Error> {
        let mut input = values.into_iter();
        loop {
            budget.work(1).map_err(|_| Error::Denied)?;
            let Some(value) = input.next() else {
                return Ok(());
            };
            push(output, value, budget)?;
        }
    }
    let mut pending = Vec::new();
    extend(&mut pending, values, budget)?;
    let mut references = Vec::new();
    loop {
        budget.work(1).map_err(|_| Error::Denied)?;
        let Some(value) = pending.pop() else {
            break;
        };
        match value {
            Value::Reference(reference) => {
                if is_clock_type_with(reference.object_type(), budget).map_err(|_| Error::Denied)? {
                    push(&mut references, reference, budget)?;
                }
            }
            Value::Option(option) => extend(&mut pending, option.payload(), budget)?,
            Value::Collection(collection) => extend(&mut pending, collection.elements(), budget)?,
            Value::Composite(composite) => {
                let mut slots = composite.slots().iter();
                loop {
                    budget.work(1).map_err(|_| Error::Denied)?;
                    let Some(slot) = slots.next() else {
                        break;
                    };
                    if let filament_exact::FieldValue::Present(value) = slot {
                        push(&mut pending, value, budget)?;
                    }
                }
            }
            Value::Union(union) => extend(&mut pending, union.payload(), budget)?,
            Value::Map(map) => {
                let mut entries = map.entries().iter();
                loop {
                    budget.work(1).map_err(|_| Error::Denied)?;
                    let Some((key, value)) = entries.next() else {
                        break;
                    };
                    extend(&mut pending, [key, value], budget)?;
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
/// bound, or a malformed identity whose local owner key does not match.
pub fn encode_identity(
    owner: &ObjectReference,
    identity: &identity::PlaceIdentity,
    limits: filament_canonical::Limits,
) -> Result<ObjectReference, identity::IdentityError> {
    if identity.owner != owner.object().as_str() {
        return Err(identity::IdentityError::Malformed);
    }
    let encoded = identity.encode(limits)?;
    let object = ObjectId::new(encoded).map_err(|_| identity::IdentityError::Malformed)?;
    Ok(ObjectReference::new(
        owner.universe().clone(),
        clock_reference_target(),
        object,
    ))
}

/// Encode the original place text for the actual owner using the caller's
/// existing work/storage admission. The caller retains that owner's K2
/// universe when constructing a Clock value; this function clones no owner
/// or target identity and does not substitute transport validation.
///
/// # Errors
/// The original malformed/canonical identity refusal, including a caller
/// denial. Native work and initialized lengths use their original native
/// events; physical-capacity permission is not a logical retained debit.
#[implements("FR-230-AC-43", "FR-226-AC-13")]
pub fn encode_identity_text_with(
    owner: &ObjectReference,
    identity: &identity::PlaceIdentity,
    limits: filament_canonical::Limits,
    budget: &mut (impl fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized),
) -> Result<String, identity::IdentityError> {
    validate_identity_owner(owner, identity, &mut || {
        budget.work(1).map_err(|_| {
            identity::IdentityError::Canonical(filament_canonical::Error::ReservationDenied {
                requested: 0,
            })
        })
    })?;
    identity.encode_with_preparation(limits, budget)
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
