// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned record/tuple construction and optional-field projection.

use super::bare_cursor::World;
use super::stop::{fault, Halt};
use fsl_eval::value::composite::{ConstructionSite, FieldRead};
use ix_trace_rs::implements;

use filament_checked::node::{RecordField, RecordSlot};
use filament_exact::{
    Bounds, FieldValue, NodeKey, OptionValue, Stop, StorageBudget, Value, ValueType,
};
use filament_semantic_value::declaration::{
    CompositeShape, ConstructionError, EnvironmentError, TypeEnvironment,
};
use fsl_eval::value::stop::into_stop;

/// The fault identifier of a refused tuple or record construction.
pub(super) const fn construction_fault_identifier(site: ConstructionSite) -> &'static str {
    match site {
        ConstructionSite::Tuple => "tuple-construction-rejected",
        ConstructionSite::Record => "record-construction-rejected",
    }
}

/// Why the checker does not construct a composite value or read a field.
///
/// A kernel stop of the construction or admission is carried in
/// [`Self::Stopped`] and becomes [`Halt::Stop`], never a fault.
pub(super) enum CheckedCompositeFault {
    /// A kernel stop while constructing or admitting.
    Stopped(Stop),
    /// A tuple or record construction was refused.
    Construction(ConstructionSite),
    /// `record-declaration-unresolved`.
    RecordDeclarationUnresolved,
    /// `record-present-value-missing`.
    RecordPresentValueMissing,
    /// `field-composite-value-expected`.
    FieldCompositeValueExpected,
    /// `field-slot-unresolved`.
    FieldSlotUnresolved,
    /// `field-option-payload-rejected`.
    FieldOptionPayloadRejected,
    /// `field-option-payload-admission-contract-broken`.
    FieldOptionPayloadAdmissionContractBroken,
    /// `field-projection-shape-invalid`.
    FieldProjectionShapeInvalid,
}

impl CheckedCompositeFault {
    fn construction(site: ConstructionSite, error: ConstructionError) -> Self {
        match error {
            ConstructionError::Refused(_) => Self::Construction(site),
            ConstructionError::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

impl From<CheckedCompositeFault> for Halt {
    fn from(error: CheckedCompositeFault) -> Self {
        use CheckedCompositeFault as F;
        fault(match error {
            F::Stopped(stop) => return Self::Stop(stop),
            F::Construction(site) => construction_fault_identifier(site),
            F::RecordDeclarationUnresolved => "record-declaration-unresolved",
            F::RecordPresentValueMissing => "record-present-value-missing",
            F::FieldCompositeValueExpected => "field-composite-value-expected",
            F::FieldSlotUnresolved => "field-slot-unresolved",
            F::FieldOptionPayloadRejected => "field-option-payload-rejected",
            F::FieldOptionPayloadAdmissionContractBroken => {
                "field-option-payload-admission-contract-broken"
            }
            F::FieldProjectionShapeInvalid => "field-projection-shape-invalid",
        })
    }
}

/// The tuple of `declaration` over `arguments`, or why it was not built.
///
/// # Errors
/// The stop or the refused construction.
pub(super) fn construct_tuple(
    types: &TypeEnvironment,
    declaration: &NodeKey,
    arguments: Vec<Value>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, CheckedCompositeFault> {
    types
        .tuple(declaration.clone(), arguments, bounds, storage)
        .map_err(|error| CheckedCompositeFault::construction(ConstructionSite::Tuple, error))
}

/// The number of `slots` that hold an operand value.
pub(super) fn present_slots<C>(slots: &[RecordSlot<C>]) -> usize {
    slots
        .iter()
        .filter(|slot| matches!(slot, RecordSlot::Present(_)))
        .count()
}

/// The record of `declaration` whose slots are `slots`, the present ones
/// taking `values` in order, or the fault identifier of its refused
/// construction. The caller retains the result.
///
/// # Errors
/// The fault identifier of an unresolved declaration, a missing value or a
/// refused construction.
pub(super) fn construct_record<C>(
    types: &TypeEnvironment,
    declaration: &NodeKey,
    slots: &[RecordSlot<C>],
    values: Vec<Value>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, CheckedCompositeFault> {
    let mut values = values.into_iter();
    let Some(CompositeShape::Record(declared)) = types
        .composite(declaration, bounds, storage)
        .map_err(CheckedCompositeFault::Stopped)?
        .map(|declaration| declaration.shape())
    else {
        return Err(CheckedCompositeFault::RecordDeclarationUnresolved);
    };
    let mut fields = Vec::with_capacity(slots.len());
    for (slot, field) in slots.iter().zip(declared) {
        let value = match slot {
            RecordSlot::Absent => FieldValue::Absent,
            RecordSlot::Null => FieldValue::Null,
            RecordSlot::Present(_) => FieldValue::Present(
                values
                    .next()
                    .ok_or(CheckedCompositeFault::RecordPresentValueMissing)?,
            ),
        };
        fields.push((field.name(), value));
    }
    types
        .record(declaration.clone(), fields, bounds, storage)
        .map_err(|error| CheckedCompositeFault::construction(ConstructionSite::Record, error))
}

/// Read `field` of `record`: the slot is found in the value's own
/// declaration by the field's identity (FR-359 item 2) in the actual checked
/// scope, and projected to `value_type`.
///
/// # Errors
/// The stop, or the fault of a value that is no record, an unresolved slot or
/// a slot of the wrong shape.
#[implements("FR-359-AC-1", "FR-359-AC-2")]
pub(super) fn read_field(
    types: &TypeEnvironment,
    record: Value,
    field: &RecordField,
    scope: World<'_>,
    optional: bool,
    value_type: &ValueType,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<FieldRead, CheckedCompositeFault> {
    let Value::Composite(composite) = record else {
        return Err(CheckedCompositeFault::FieldCompositeValueExpected);
    };
    let index = scope
        .record_slot(composite.declaration(), field, bounds, storage)
        .map_err(CheckedCompositeFault::Stopped)?
        .ok_or(CheckedCompositeFault::FieldSlotUnresolved)?;
    let slot = composite
        .slots()
        .get(index)
        .ok_or(CheckedCompositeFault::FieldSlotUnresolved)?;
    let value = project(types, slot, optional, value_type, false, (bounds, storage))?;
    Ok(FieldRead {
        composite,
        index,
        value,
    })
}

/// The value a read of the stored `slot` gives.
///
/// `witnessed`: the slot holds a value FR-106 check 6.5 admitted outside its
/// declared range, which an optional slot's checked construction would
/// refuse. Every other slot is checked as before.
///
/// # Errors
/// The stop, or the fault of a slot of the wrong shape or a payload the
/// environment cannot admit.
pub(super) fn project(
    types: &TypeEnvironment,
    slot: &FieldValue,
    optional: bool,
    value_type: &ValueType,
    witnessed: bool,
    (bounds, storage): (&Bounds, &StorageBudget),
) -> Result<Value, CheckedCompositeFault> {
    let present = |payload: &ValueType, value: Option<&Value>| {
        let payload_type = payload.checked_copy(bounds, storage)?;
        let value = value
            .map(|value| value.checked_copy(bounds, storage))
            .transpose()?;
        into_stop(OptionValue::construct_admitted(
            payload_type,
            value,
            bounds,
            storage,
        ))
    };
    match (slot, optional, value_type) {
        (FieldValue::Present(value), false, _) => value
            .checked_copy(bounds, storage)
            .map_err(CheckedCompositeFault::Stopped),
        (FieldValue::Present(value), true, ValueType::Option(payload)) if witnessed => {
            present(payload, Some(value)).map_err(CheckedCompositeFault::Stopped)
        }
        // FR-359 item 5: the payload is admitted by conformance under the
        // type environment, so a child of the payload's record keeps its own
        // identity in the `Option`. A stop of the admission walk is the
        // kernel's stop, and an undecided admission is never read as
        // "rejected".
        (FieldValue::Present(value), true, ValueType::Option(payload)) => {
            match types.admits(payload, value, bounds, storage) {
                Ok(true) => present(payload, Some(value)).map_err(CheckedCompositeFault::Stopped),
                Ok(false) => Err(CheckedCompositeFault::FieldOptionPayloadRejected),
                Err(EnvironmentError::Stopped(stop)) => Err(CheckedCompositeFault::Stopped(stop)),
                Err(EnvironmentError::Failure(_)) => {
                    Err(CheckedCompositeFault::FieldOptionPayloadAdmissionContractBroken)
                }
            }
        }
        (FieldValue::Absent | FieldValue::Null, true, ValueType::Option(payload)) => {
            present(payload, None).map_err(CheckedCompositeFault::Stopped)
        }
        _ => Err(CheckedCompositeFault::FieldProjectionShapeInvalid),
    }
}
