// SPDX-License-Identifier: AGPL-3.0-or-later
//! The record and tuple operations the S6a evaluator and `fsl-jit` share:
//! the construction of a composite from its operand values, the faults of a
//! refused construction, a field read, and the projection of a stored slot
//! to the value a read gives.
//!
//! Both backends call these functions, so a record is built, a field read and
//! a refused construction faulted by one body of code; each backend only
//! decides where the operand values come from and wraps the fault
//! identifier in its own fault type. A kernel stop (cancellation, a value
//! limit or a storage bound) is never a fault: it is carried as it is in
//! [`CompositeHalt::Stop`].

use filament_checked::node::{RecordField, RecordSlot};
use filament_exact::{
    Bounds, CompositeValue, FieldValue, NodeKey, OptionValue, Stop, StorageBudget, Value, ValueArc,
    ValueType,
};
use filament_semantic_value::declaration::{
    CompositeShape, ConstructionError, EnvironmentError, TypeEnvironment,
};
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::value::stop::into_stop;

/// Resolve a field by its admitted name on the record's actual declaration.
#[implements("FR-940-AC-78")]
pub fn record_slot_by_name(
    types: &TypeEnvironment,
    declaration: &NodeKey,
    field: &RecordField,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<usize>, Stop> {
    let Some(composite) = types.composite(declaration, bounds, storage)? else {
        return Ok(None);
    };
    let CompositeShape::Record(fields) = composite.shape() else {
        return Ok(None);
    };
    Ok(fields
        .iter()
        .position(|candidate| candidate.name() == field.name()))
}

/// Which composite constructor refused.
#[derive(Clone, Copy, Debug)]
pub enum ConstructionSite {
    /// A tuple.
    Tuple,
    /// A record.
    Record,
}

/// Why a composite value is not constructed or a field not read: the kernel
/// stopped, or an invariant broke.
#[derive(Debug)]
pub enum CompositeHalt {
    /// The kernel's own stop, unchanged.
    Stop(Stop),
    /// A broken invariant, by identifier.
    Fault(CompositeFault),
}

impl From<Stop> for CompositeHalt {
    fn from(stop: Stop) -> Self {
        Self::Stop(stop)
    }
}

impl From<CompositeFault> for CompositeHalt {
    fn from(fault: CompositeFault) -> Self {
        Self::Fault(fault)
    }
}

/// The fault of a composite operation that broke an invariant.
#[derive(Debug, thiserror::Error)]
#[error("{}", self.invariant())]
pub struct CompositeFault(CompositeFaultKind);

#[derive(Debug)]
enum CompositeFaultKind {
    /// A tuple or record construction was refused.
    Construction {
        /// Which construction.
        site: ConstructionSite,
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
    /// `field-option-payload-admission-contract-broken`.
    FieldOptionPayloadAdmissionContractBroken,
    /// `field-projection-shape-invalid`.
    FieldProjectionShapeInvalid,
}

impl CompositeFault {
    fn new(kind: CompositeFaultKind) -> Self {
        Self(kind)
    }

    /// The fault identifier.
    #[must_use]
    pub fn invariant(&self) -> &'static str {
        match self {
            Self(CompositeFaultKind::Construction {
                site: ConstructionSite::Tuple,
                ..
            }) => "tuple-construction-rejected",
            Self(CompositeFaultKind::Construction {
                site: ConstructionSite::Record,
                ..
            }) => "record-construction-rejected",
            Self(CompositeFaultKind::RecordDeclarationUnresolved) => {
                "record-declaration-unresolved"
            }
            Self(CompositeFaultKind::RecordPresentValueMissing) => "record-present-value-missing",
            Self(CompositeFaultKind::FieldCompositeValueExpected) => {
                "field-composite-value-expected"
            }
            Self(CompositeFaultKind::FieldSlotUnresolved) => "field-slot-unresolved",
            Self(CompositeFaultKind::FieldOptionPayloadRejected) => "field-option-payload-rejected",
            Self(CompositeFaultKind::FieldOptionPayloadAdmissionContractBroken) => {
                "field-option-payload-admission-contract-broken"
            }
            Self(CompositeFaultKind::FieldProjectionShapeInvalid) => {
                "field-projection-shape-invalid"
            }
        }
    }
}

impl From<CompositeFault> for &'static str {
    fn from(fault: CompositeFault) -> Self {
        fault.invariant()
    }
}

/// A construction that did not produce a value: its refusal is a fault of the
/// construction site, its stop is the kernel's.
fn construction_halt(site: ConstructionSite, error: ConstructionError) -> CompositeHalt {
    match error {
        ConstructionError::Refused(_) => {
            CompositeHalt::Fault(CompositeFault::new(CompositeFaultKind::Construction {
                site,
            }))
        }
        ConstructionError::Stopped(stop) => CompositeHalt::Stop(stop),
    }
}

/// The tuple of `declaration` over `arguments`, or the fault identifier of
/// its refused construction. The caller retains the result.
///
/// # Errors
/// The kernel's stop, or the fault identifier of a refused construction.
pub fn construct_tuple(
    types: &TypeEnvironment,
    declaration: &NodeKey,
    arguments: Vec<Value>,
    ctx: &EvalContext<'_>,
) -> Result<Value, CompositeHalt> {
    types
        .tuple(declaration.clone(), arguments, ctx.bounds(), ctx.builder())
        .map_err(|error| construction_halt(ConstructionSite::Tuple, error))
}

/// The number of `slots` that hold an operand value.
#[must_use]
pub fn present_slots<C>(slots: &[RecordSlot<C>]) -> usize {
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
/// The kernel's stop, or the fault identifier of an unresolved declaration, a
/// missing value or a refused construction.
pub fn construct_record<C>(
    types: &TypeEnvironment,
    declaration: &NodeKey,
    slots: &[RecordSlot<C>],
    values: Vec<Value>,
    ctx: &EvalContext<'_>,
) -> Result<Value, CompositeHalt> {
    let mut values = values.into_iter();
    let Some(CompositeShape::Record(declared)) = types
        .composite(declaration, ctx.bounds(), ctx.builder())?
        .map(|declaration| declaration.shape())
    else {
        return Err(CompositeFault::new(CompositeFaultKind::RecordDeclarationUnresolved).into());
    };
    let mut fields = Vec::with_capacity(slots.len());
    for (slot, field) in slots.iter().zip(declared) {
        let value = match slot {
            RecordSlot::Absent => FieldValue::Absent,
            RecordSlot::Null => FieldValue::Null,
            RecordSlot::Present(_) => FieldValue::Present(values.next().ok_or(
                CompositeFault::new(CompositeFaultKind::RecordPresentValueMissing),
            )?),
        };
        fields.push((field.name(), value));
    }
    types
        .record(declaration.clone(), fields, ctx.bounds(), ctx.builder())
        .map_err(|error| construction_halt(ConstructionSite::Record, error))
}

/// A field read: the record read, the slot position and the value the read
/// gives.
pub struct FieldRead {
    /// The record the field was read from.
    pub composite: ValueArc<CompositeValue>,
    /// The position of the field among the record's own fields.
    pub index: usize,
    /// The value the read gives.
    pub value: Value,
}

/// Read `field` of `record`: the slot is found in the value's own
/// declaration by the field's identity (FR-359 item 2), through `slot_of`
/// (the package's `record_slot`), and projected to `value_type`.
///
/// # Errors
/// The kernel's stop, or the fault identifier of a value that is no record,
/// an unresolved slot or a slot of the wrong shape.
pub fn read_field(
    types: &TypeEnvironment,
    record: Value,
    field: &RecordField,
    slot_of: impl FnOnce(NodeKey, &RecordField) -> Result<Option<usize>, Stop>,
    optional: bool,
    value_type: &ValueType,
    ctx: &EvalContext<'_>,
) -> Result<FieldRead, CompositeHalt> {
    let Value::Composite(composite) = record else {
        return Err(CompositeFault::new(CompositeFaultKind::FieldCompositeValueExpected).into());
    };
    let index = slot_of(composite.declaration().clone(), field)?
        .ok_or(CompositeFault::new(CompositeFaultKind::FieldSlotUnresolved))?;
    let slot = composite
        .slots()
        .get(index)
        .ok_or(CompositeFault::new(CompositeFaultKind::FieldSlotUnresolved))?;
    let value = project(types, slot, optional, value_type, false, ctx)?;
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
/// The kernel's stop, or the fault identifier of a slot of the wrong shape or
/// a payload the environment cannot admit.
pub fn project(
    types: &TypeEnvironment,
    slot: &FieldValue,
    optional: bool,
    value_type: &ValueType,
    witnessed: bool,
    ctx: &EvalContext<'_>,
) -> Result<Value, CompositeHalt> {
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    match (slot, optional, value_type) {
        (FieldValue::Present(value), false, _) => Ok(value.checked_copy(bounds, storage)?),
        (FieldValue::Present(value), true, ValueType::Option(payload)) if witnessed => {
            let payload_type = payload.checked_copy(bounds, storage)?;
            let value = value.checked_copy(bounds, storage)?;
            Ok(into_stop(OptionValue::construct_admitted(
                payload_type,
                Some(value),
                bounds,
                storage,
            ))?)
        }
        // FR-359 item 5: the payload is admitted by conformance under the
        // type environment, so a child of the payload's record keeps its own
        // identity in the `Option`. A stop of the admission walk is the
        // kernel's stop, and an undecided admission is never read as
        // "rejected".
        (FieldValue::Present(value), true, ValueType::Option(payload)) => {
            match types.admits(payload, value, bounds, storage) {
                Ok(true) => {
                    let payload_type = payload.checked_copy(bounds, storage)?;
                    let value = value.checked_copy(bounds, storage)?;
                    Ok(into_stop(OptionValue::construct_admitted(
                        payload_type,
                        Some(value),
                        bounds,
                        storage,
                    ))?)
                }
                Ok(false) => {
                    Err(CompositeFault::new(CompositeFaultKind::FieldOptionPayloadRejected).into())
                }
                Err(EnvironmentError::Stopped(stop)) => Err(stop.into()),
                Err(EnvironmentError::Failure(_)) => Err(CompositeFault::new(
                    CompositeFaultKind::FieldOptionPayloadAdmissionContractBroken,
                )
                .into()),
            }
        }
        (FieldValue::Absent | FieldValue::Null, true, ValueType::Option(payload)) => {
            let payload_type = payload.checked_copy(bounds, storage)?;
            Ok(into_stop(OptionValue::construct_admitted(
                payload_type,
                None,
                bounds,
                storage,
            ))?)
        }
        _ => Err(CompositeFault::new(CompositeFaultKind::FieldProjectionShapeInvalid).into()),
    }
}
