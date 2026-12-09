// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned record/tuple construction and optional-field projection.

use super::bare_cursor::World;
use fsl_eval::value::composite::{ConstructionSite, FieldRead};
use ix_trace_rs::implements;

use filament_checked::node::{RecordField, RecordSlot};
use filament_exact::{CompositeValue, FieldValue, NodeKey, OptionValue, Value, ValueType};
use filament_semantic_value::declaration::{
    CompositeShape, ConstructionCause, ConstructionRefusal, EnvironmentFailure, TypeEnvironment,
};

/// The fault identifier of a refused tuple or record construction: a storage
/// failure of the admission worklist has its own identifier and is never read
/// as a rejected construction.
pub(super) fn construction_fault_identifier(
    site: ConstructionSite,
    refusal: &ConstructionRefusal,
) -> &'static str {
    use ConstructionCause::{StorageCapacity, StorageDenied};
    match (site, &refusal.cause) {
        (ConstructionSite::Tuple, StorageDenied(_)) => {
            "tuple-construction-admission-allocation-denied"
        }
        (ConstructionSite::Tuple, StorageCapacity(_)) => {
            "tuple-construction-admission-capacity-overflow"
        }
        (ConstructionSite::Record, StorageDenied(_)) => {
            "record-construction-admission-allocation-denied"
        }
        (ConstructionSite::Record, StorageCapacity(_)) => {
            "record-construction-admission-capacity-overflow"
        }
        (ConstructionSite::Tuple, _) => "tuple-construction-rejected",
        (ConstructionSite::Record, _) => "record-construction-rejected",
    }
}

/// Why the checker does not construct a composite value or read a field.
#[derive(Debug, thiserror::Error)]
#[error("{}", self.invariant())]
pub(super) enum CheckedCompositeFault {
    /// A tuple or record construction was refused.
    Construction {
        /// Which construction.
        site: ConstructionSite,
        /// Why it was refused.
        refusal: Box<ConstructionRefusal>,
    },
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
    /// `field-option-payload-admission-allocation-denied`.
    FieldOptionPayloadAdmissionAllocationDenied,
    /// `field-option-payload-admission-capacity-overflow`.
    FieldOptionPayloadAdmissionCapacityOverflow,
    /// `field-option-payload-admission-contract-broken`.
    FieldOptionPayloadAdmissionContractBroken,
    /// `field-projection-shape-invalid`.
    FieldProjectionShapeInvalid,
}

impl CheckedCompositeFault {
    /// The fault identifier.
    #[must_use]
    pub(super) fn invariant(&self) -> &'static str {
        match self {
            Self::Construction { site, refusal } => construction_fault_identifier(*site, refusal),
            Self::RecordDeclarationUnresolved => "record-declaration-unresolved",
            Self::RecordPresentValueMissing => "record-present-value-missing",
            Self::FieldCompositeValueExpected => "field-composite-value-expected",
            Self::FieldSlotUnresolved => "field-slot-unresolved",
            Self::FieldOptionPayloadRejected => "field-option-payload-rejected",
            Self::FieldOptionPayloadAdmissionAllocationDenied => {
                "field-option-payload-admission-allocation-denied"
            }
            Self::FieldOptionPayloadAdmissionCapacityOverflow => {
                "field-option-payload-admission-capacity-overflow"
            }
            Self::FieldOptionPayloadAdmissionContractBroken => {
                "field-option-payload-admission-contract-broken"
            }
            Self::FieldProjectionShapeInvalid => "field-projection-shape-invalid",
        }
    }
}

/// The tuple of `declaration` over `arguments`, or the fault identifier of
/// its refused construction. The caller retains the result.
///
/// # Errors
/// The fault identifier of a refused construction.
pub(super) fn construct_tuple(
    types: &TypeEnvironment,
    declaration: &NodeKey,
    arguments: Vec<Value>,
) -> Result<Value, CheckedCompositeFault> {
    types
        .tuple(declaration.clone(), arguments)
        .map_err(|refusal| CheckedCompositeFault::Construction {
            site: ConstructionSite::Tuple,
            refusal: Box::new(refusal),
        })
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
) -> Result<Value, CheckedCompositeFault> {
    let mut values = values.into_iter();
    let Some(CompositeShape::Record(declared)) = types
        .composite(declaration.clone())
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
        .record(declaration.clone(), fields)
        .map_err(|refusal| CheckedCompositeFault::Construction {
            site: ConstructionSite::Record,
            refusal: Box::new(refusal),
        })
}

/// Read `field` of `record`: the slot is found in the value's own
/// declaration by the field's identity (FR-359 item 2) in the actual checked
/// scope, and projected to `value_type`.
///
/// # Errors
/// The fault identifier of a value that is no record, an unresolved slot or
/// a slot of the wrong shape.
#[implements("FR-359-AC-1", "FR-359-AC-2")]
pub(super) fn read_field(
    types: &TypeEnvironment,
    record: Value,
    field: &RecordField,
    scope: World<'_>,
    optional: bool,
    value_type: &ValueType,
) -> Result<FieldRead, CheckedCompositeFault> {
    let Value::Composite(composite) = record else {
        return Err(CheckedCompositeFault::FieldCompositeValueExpected);
    };
    let index = scope
        .record_slot(composite.declaration(), field)
        .ok_or(CheckedCompositeFault::FieldSlotUnresolved)?;
    let slot = composite
        .slots()
        .get(index)
        .ok_or(CheckedCompositeFault::FieldSlotUnresolved)?;
    let value = project(types, slot, optional, value_type, false)?;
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
/// The fault identifier of a slot of the wrong shape or a payload the
/// environment cannot admit.
pub(super) fn project(
    types: &TypeEnvironment,
    slot: &FieldValue,
    optional: bool,
    value_type: &ValueType,
    witnessed: bool,
) -> Result<Value, CheckedCompositeFault> {
    match (slot, optional, value_type) {
        (FieldValue::Present(value), false, _) => Ok(value.clone()),
        (FieldValue::Present(value), true, ValueType::Option(payload)) if witnessed => Ok(
            OptionValue::from_admitted((**payload).clone(), Some(value.clone())),
        ),
        // FR-359 item 5: the payload is admitted by conformance under the
        // type environment, so a child of the payload's record keeps its own
        // identity in the `Option`. `OptionValue::present` is exact.
        (FieldValue::Present(value), true, ValueType::Option(payload)) => {
            // The evaluator's stop channel is the kernel `Stop`, which has no
            // storage variant, so an undecided admission is its own fault
            // identifier and is never read as "rejected".
            match types.admits(payload, value) {
                Ok(true) => Ok(OptionValue::from_admitted(
                    (**payload).clone(),
                    Some(value.clone()),
                )),
                Ok(false) => Err(CheckedCompositeFault::FieldOptionPayloadRejected),
                Err(EnvironmentFailure::Allocation(_)) => {
                    Err(CheckedCompositeFault::FieldOptionPayloadAdmissionAllocationDenied)
                }
                Err(EnvironmentFailure::Capacity(_)) => {
                    Err(CheckedCompositeFault::FieldOptionPayloadAdmissionCapacityOverflow)
                }
                Err(EnvironmentFailure::Limit(_) | EnvironmentFailure::Refused(_)) => {
                    Err(CheckedCompositeFault::FieldOptionPayloadAdmissionContractBroken)
                }
            }
        }
        (FieldValue::Absent | FieldValue::Null, true, ValueType::Option(payload)) => {
            Ok(OptionValue::none((**payload).clone()))
        }
        _ => Err(CheckedCompositeFault::FieldProjectionShapeInvalid),
    }
}
