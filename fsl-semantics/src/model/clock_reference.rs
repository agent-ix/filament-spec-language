// SPDX-License-Identifier: AGPL-3.0-or-later
//! The place-id codec shared by clock-reference evaluation and admission.

use filament_exact::{ObjectId, ObjectReference, Value};
use ix_trace_rs::implements;

/// Route-neutral declared clock identity and its canonical text grammar.
pub mod identity;
/// Authenticated source declaration spelling shared by emission and clock ids.
pub mod normalization;
/// Normalized typed clock paths shared by the source and admitted routes.
pub mod path;

mod membership;

/// Whether the target type is the native clock reference's exact target.
pub fn is_clock_type(target: &filament_exact::EffectiveId) -> bool {
    match is_clock_type_using(target, &mut || Ok::<_, core::convert::Infallible>(())) {
        Ok(is_clock) => is_clock,
        Err(never) => match never {},
    }
}

/// The native Clock target test with caller-funded comparison work.
/// This borrows the original admitted effective identity; it constructs no
/// temporary identity merely to compare it to the native target recipe.
///
/// # Errors
/// Returns the caller's original admission denial.
pub fn is_clock_type_with(
    target: &filament_exact::EffectiveId,
    budget: &mut (impl filament_exact::IntegerDecimalBudget + ?Sized),
) -> Result<bool, filament_exact::ReservationDenied> {
    is_clock_type_using(target, &mut || budget.work(1))
}

fn is_clock_type_using<E>(
    target: &filament_exact::EffectiveId,
    work: &mut impl FnMut() -> Result<(), E>,
) -> Result<bool, E> {
    work()?;
    let [original] = target.owner_chain() else {
        return Ok(false);
    };
    for (actual, native) in [
        (original.package(), crate::check::CLOCK_REFERENCE_PACKAGE),
        (original.node(), crate::check::CLOCK_REFERENCE_NODE),
    ] {
        let (mut actual, mut native) = (actual.bytes(), native.bytes());
        loop {
            work()?;
            match (actual.next(), native.next()) {
                (Some(actual), Some(native)) if actual == native => {}
                (None, None) => break,
                _ => return Ok(false),
            }
        }
    }
    Ok(true)
}

/// The FSL runtime type of an admitted Clock-reference DATA scalar.
/// This is the same canonical native target used by source checking.
pub fn reference_type() -> filament_exact::ValueType {
    crate::check::clock_reference_type()
}

/// Whether S names an actual object declaration the real owner conforms to.
/// This uses type provenance independently of the remaining Clock paths, so
/// removing the last Clock does not turn a same-scope stale path into a
/// disagreement with the authenticated model scope.
#[implements("FR-1040-AC-9")]
pub fn is_declared_owner_scope(
    scope: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> bool {
    membership::Check::<dyn membership::ClockBudget>::new(None)
        .owner_scope(scope, owner, declarations, types)
        .expect("ordinary declaration lookup has no preparation owner")
}

/// The SAME declared-owner query under the actual preparation owner.
/// Borrow original descriptor keys and catalog parts before native lookup.
///
/// # Errors
/// Preserves actual owner denial, allocation failure, size overflow and any
/// original native identity error; a nondeclared scope is `Ok(false)`.
#[implements("FR-1040-AC-9", "FR-226-AC-13")]
pub fn is_declared_owner_scope_with_budget(
    scope: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    budget: &mut (impl fsl_foundation::budget::DiagnosticPreparationBudget
              + crate::source::footprint::FootprintBudget
              + ?Sized),
) -> Result<bool, super::observation::ObservationPreparationError> {
    membership::Check::new(Some(budget))
        .owner_scope(scope, owner, declarations, types)
        .map_err(membership::error)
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
    pub fn new(_models: &[crate::check::TimedModel]) -> Self {
        Self::default()
    }

    /// Retain the exact checked declaration table once for model observations.
    pub fn with_declaration_table(
        _models: &[crate::check::TimedModel],
        table: &normalization::ClockDeclarationTable,
    ) -> Self {
        Self {
            declarations: table.clone(),
        }
    }

    /// Check a reference already produced or admitted within this model run.
    /// The caller has the real owner from that run. Population membership of
    /// hostile raw input belongs to raw admission, never to this trusted seam.
    #[implements("FR-230-AC-45")]
    pub fn contains(
        &self,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &filament_semantic_value::declaration::TypeEnvironment,
    ) -> bool {
        membership::Check::<dyn membership::ClockBudget>::new(None)
            .contains(&self.declarations, reference, owner, types)
            .expect("ordinary trusted membership has no preparation owner")
    }

    /// Validate the SAME trusted same-run reference using full native decode,
    /// template and selector checks under the caller's actual owner.
    ///
    /// # Errors
    /// Preserves preparation and original native resource failures. Original
    /// malformed/nondeclared identities retain the trusted seam's `false` policy.
    #[implements("FR-230-AC-45", "FR-226-AC-13")]
    pub fn contains_with_budget(
        &self,
        reference: &ObjectReference,
        owner: &ObjectReference,
        types: &filament_semantic_value::declaration::TypeEnvironment,
        budget: &mut (impl fsl_foundation::budget::DiagnosticPreparationBudget
                  + crate::source::footprint::FootprintBudget
                  + ?Sized),
    ) -> Result<bool, super::observation::ObservationPreparationError> {
        membership::Check::new(Some(budget))
            .contains(&self.declarations, reference, owner, types)
            .map_err(membership::error)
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
#[implements("FR-230-AC-45")]
pub fn is_declared_template(
    identity: &identity::PlaceIdentity,
    population: &identity::DeclarationScope,
    owner: &ObjectReference,
    declarations: &normalization::ClockDeclarationTable,
    types: &filament_semantic_value::declaration::TypeEnvironment,
) -> bool {
    membership::Check::<dyn membership::ClockBudget>::new(None)
        .declared_template(identity, population, owner, declarations, types)
        .expect("ordinary template lookup has no preparation owner")
}

/// Whether the identity's selectors are exactly those the declared template
/// admits: one per collection entry, at its path position, below any declared
/// maximum (the half of [`is_declared_identity`] whose failure is an invalid
/// value, FR-106-AC-80).
#[implements("FR-230-AC-45")]
pub fn has_valid_selectors(identity: &identity::PlaceIdentity) -> bool {
    membership::Check::<dyn membership::ClockBudget>::new(None)
        .selectors(identity)
        .expect("ordinary selector checks have no preparation owner")
}

/// Native-clock reference leaves in data values, including nested wrappers.
#[implements("FR-226-AC-13")]
pub(crate) fn references_in<'a>(
    values: impl IntoIterator<Item = &'a Value>,
) -> Vec<&'a ObjectReference> {
    match references_in_using(values, &mut ReferenceCollectionLegacy) {
        Ok(references) => references,
        Err(never) => match never {},
    }
}

/// The same original Clock-reference walk with the actual caller admitting
/// each visit and initialized pointer slot before work or list growth.
/// This borrows native Values and never copies their payload or identities.
#[implements("FR-226-AC-13")]
pub(crate) fn references_in_with_budget<'a>(
    values: impl IntoIterator<Item = &'a Value>,
    budget: &mut (impl fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized),
) -> Result<Vec<&'a ObjectReference>, super::observation::ObservationPreparationError> {
    references_in_using(values, &mut ReferenceCollectionCaller { budget })
}

#[implements("FR-226-AC-13")]

fn references_in_using<'a, P: ReferenceCollectionProvision>(
    values: impl IntoIterator<Item = &'a Value>,
    provision: &mut P,
) -> Result<Vec<&'a ObjectReference>, P::Error> {
    let mut pending = Vec::new();
    provision.append(&mut pending, values)?;
    let mut references = Vec::new();
    loop {
        provision.step()?;
        let Some(value) = pending.pop() else { break };
        match value {
            Value::Reference(reference) => {
                if provision.is_clock_type(reference.object_type())? {
                    provision.push(&mut references, reference)?;
                }
            }
            Value::Option(option) => provision.append(&mut pending, option.payload())?,
            Value::Collection(collection) => provision.append(&mut pending, collection.elements())?,
            Value::Composite(composite) => {
                provision.append(&mut pending, composite.slots().iter().filter_map(|slot| match slot {
                    filament_exact::FieldValue::Present(value) => Some(value),
                    _ => None,
                }))?
            }
            Value::Union(union) => provision.append(&mut pending, union.payload())?,
            Value::Map(map) => {
                provision.step()?;
                let mut entries = map.entries().iter();
                loop {
                    provision.step()?;
                    let Some((key, value)) = entries.next() else { break };
                    provision.append(&mut pending, [key, value])?;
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
    Ok(references)
}

trait ReferenceCollectionProvision {
    type Error;
    fn step(&mut self) -> Result<(), Self::Error>;
    fn is_clock_type(&mut self, value: &filament_exact::EffectiveId) -> Result<bool, Self::Error>;
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error>;

    #[implements("FR-226-AC-13")]

    fn append<T>(
        &mut self,
        values: &mut Vec<T>,
        source: impl IntoIterator<Item = T>,
    ) -> Result<(), Self::Error> {
        self.step()?;
        let mut source = source.into_iter();
        loop {
            self.step()?;
            let Some(value) = source.next() else {
                return Ok(());
            };
            self.push(values, value)?;
        }
    }
}

struct ReferenceCollectionLegacy;

impl ReferenceCollectionProvision for ReferenceCollectionLegacy {
    type Error = std::convert::Infallible;
    fn is_clock_type(&mut self, value: &filament_exact::EffectiveId) -> Result<bool, Self::Error> {
        Ok(is_clock_type(value))
    }
    fn step(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        values.push(value);
        Ok(())
    }
}

struct ReferenceCollectionCaller<'a, B: ?Sized> {
    budget: &'a mut B,
}

impl<B: fsl_foundation::budget::DiagnosticPreparationBudget + ?Sized> ReferenceCollectionProvision
    for ReferenceCollectionCaller<'_, B>
{
    type Error = super::observation::ObservationPreparationError;

    #[implements("FR-226-AC-13")]

    fn is_clock_type(&mut self, value: &filament_exact::EffectiveId) -> Result<bool, Self::Error> {
        is_clock_type_with(value, self.budget).map_err(|_| Self::Error::Denied)
    }

    #[implements("FR-226-AC-13")]

    fn step(&mut self) -> Result<(), Self::Error> {
        self.budget.work(1).map_err(|_| Self::Error::Denied)
    }

    #[implements("FR-226-AC-13")]

    fn push<T>(&mut self, values: &mut Vec<T>, value: T) -> Result<(), Self::Error> {
        // These lists contain borrowed native references: one logical8-byte
        // reference is initialized per push, including spare-capacity pushes.
        self.budget.reserve(8).map_err(|_| Self::Error::Denied)?;
        if values.len() == values.capacity() {
            let requested = values
                .len()
                .checked_add(1)
                .and_then(|length| length.checked_mul(std::mem::size_of::<T>()))
                .ok_or(Self::Error::SizeOverflow)?;
            self.budget
                .permit_allocation(requested)
                .map_err(|_| Self::Error::Denied)?;
            values
                .try_reserve_exact(1)
                .map_err(|_| Self::Error::Allocation { requested })?;
        }
        values.push(value);
        Ok(())
    }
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
    validate_identity_owner(owner, identity, &mut || Ok(()))?;
    let encoded = identity.encode(limits)?;
    let object = ObjectId::new(encoded).map_err(|_| identity::IdentityError::Malformed)?;
    Ok(ObjectReference::new(
        owner.universe().clone(),
        crate::check::clock_reference_target(),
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
