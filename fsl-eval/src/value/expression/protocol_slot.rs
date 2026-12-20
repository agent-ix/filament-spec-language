// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-390's checked protocol-slot selection and caller-supplied inputs.

use filament_eval::Evaluation;
use filament_exact::{Bounds, NodeKey, Stop, StorageBudget, Value};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::location::ExpressionLocation as Location;

use filament_semantic_value::admission::{ObservationAdmission, PathStep};
use filament_semantic_value::declaration::{CompositeDeclaration, CompositeShape, TypeEnvironment};
use fsl_package_read::evaluation_view::AdmittedProtocolObservation;
use ix_trace_rs::implements;

pub(crate) mod resolve;

/// Caller-constructible selector for one expression member of an emitted
/// protocol node (FR-390). The fields intentionally stay public; admission
/// checks that the selected node, member and index identify a slot in the
/// checked package before evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProtocolSlot {
    /// The selected protocol node's identity.
    pub node: NodeKey,
    /// The exact member name that holds the expression.
    pub member: String,
    /// The list position for a list-valued member, absent for a single slot.
    pub index: Option<usize>,
}

/// One caller-supplied binder value or a source the caller cannot provide.
#[derive(Debug)]
pub enum SuppliedValue {
    /// The binder's supplied runtime value.
    Value(Value),
    /// The binder exists, but the caller's protocol state has no value for it.
    Unavailable(CatalogCode),
}

/// The model-owned occurrence carrier, also used by raw value admission.
pub use fsl_semantics::model::object_environment::ReferenceOccurrence as ProtocolReferenceOccurrence;

/// One binder value with explicit population provenance for every reference.
#[derive(Debug)]
pub struct ProtocolSuppliedValue {
    /// The value or unavailable source supplied for the binder.
    pub value: SuppliedValue,
    /// The reference occurrences in FR-106 value-walk order.
    pub references: Vec<ProtocolReferenceOccurrence>,
}

impl From<SuppliedValue> for ProtocolSuppliedValue {
    fn from(value: SuppliedValue) -> Self {
        Self {
            value,
            references: Vec::new(),
        }
    }
}

/// The values supplied for one protocol-slot evaluation (FR-390).
#[derive(Debug)]
pub struct ProtocolSupply<'a> {
    /// Binder identities and values. A sequence preserves duplicates so
    /// admission can report them before checking for missing binders.
    pub binders: Vec<(NodeKey, ProtocolSuppliedValue)>,
    /// The current admitted observation, required only when a value names an
    /// object reference.
    pub observation: Option<&'a ObservationAdmission<AdmittedProtocolObservation<'a>>>,
}

/// The result of evaluating a checked protocol slot (FR-390).
///
/// No result is coerced to a Boolean (FR-520-AC-12): neither this type nor
/// the S6a `Evaluation` it carries has an `as_bool` method or an
/// `Into<bool>` conversion.
///
/// The doctests below pin that each coercion fails to compile. On stable
/// rustdoc the error code after `compile_fail` is not enforced, so a doctest
/// broken for another reason would also pass; the `no_run` control at the end
/// shows only that the type paths resolve.
///
/// ```compile_fail,E0599
/// fn coerce(result: fsl_eval::value::ProtocolSlotEvaluation) -> bool {
///     result.as_bool()
/// }
/// ```
///
/// ```compile_fail,E0599
/// fn coerce(result: filament_eval::Evaluation) -> bool {
///     result.as_bool()
/// }
/// ```
///
/// ```compile_fail,E0277
/// fn coerce(result: fsl_eval::value::ProtocolSlotEvaluation) -> bool {
///     result.into()
/// }
/// ```
///
/// ```compile_fail,E0277
/// fn coerce(result: filament_eval::Evaluation) -> bool {
///     result.into()
/// }
/// ```
///
/// ```no_run
/// fn unavailable(result: &fsl_eval::value::ProtocolSlotEvaluation) -> bool {
///     matches!(result, fsl_eval::value::ProtocolSlotEvaluation::Unavailable { .. })
/// }
/// fn evaluated(result: &filament_eval::Evaluation) -> bool {
///     format!("{result:?}").is_empty()
/// }
/// ```
#[derive(Debug)]
pub enum ProtocolSlotEvaluation {
    /// The shared S6a evaluator's result.
    Evaluated(Evaluation),
    /// A supplied binder was unavailable and the expression read it.
    Unavailable {
        /// The binder that was unavailable.
        binder: NodeKey,
        /// The caller-provided reason it was unavailable.
        cause: CatalogCode,
        /// The checked expression read that encountered the binder; `None`
        /// for a reader-backed view, whose admitted wire carries no leaf
        /// location yet and which never takes one from the source package.
        location: Option<Location>,
    },
}

pub(crate) fn foreign_to_observation(
    reference: &filament_exact::ObjectReference,
    observation: &AdmittedProtocolObservation<'_>,
) -> bool {
    let references = observation.environment().references();
    !references.is_empty()
        && references
            .iter()
            .all(|held| held.universe() != reference.universe())
}

/// Why a value's occurrences could not be listed.
#[derive(Debug)]
pub(crate) enum OccurrenceWalkFailure {
    /// A map value or a tuple with an absent position: `PathStep` has no
    /// coordinate for it.
    Unsupported,
    /// Reading a composite declaration stopped.
    Stopped(Stop),
}

/// Reference occurrences in one value, preserving their typed field, option
/// and sequence paths in deterministic depth-first order.
pub(crate) fn reference_occurrences(
    value: &Value,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(Vec<PathStep>, filament_exact::ObjectReference)>, OccurrenceWalkFailure> {
    let mut references = Vec::new();
    let mut pending = vec![(value, Vec::new())];
    while let Some((value, path)) = pending.pop() {
        match value {
            Value::Reference(reference) => references.push((path, reference.clone())),
            Value::Option(option) => {
                if let Some(value) = option.payload() {
                    let mut nested = path;
                    nested.push(PathStep::OptionValue);
                    pending.push((value, nested));
                }
            }
            Value::Composite(composite) => {
                match types
                    .composite(composite.declaration(), bounds, storage)
                    .map_err(OccurrenceWalkFailure::Stopped)?
                    .map(CompositeDeclaration::shape)
                {
                    Some(CompositeShape::Record(fields)) => {
                        for (field, slot) in fields.iter().zip(composite.slots()).rev() {
                            if let filament_exact::FieldValue::Present(value) = slot {
                                let mut nested = path.clone();
                                nested.push(PathStep::Field(field.name().to_owned()));
                                if field.presence() == filament_exact::Presence::Optional {
                                    nested.push(PathStep::OptionValue);
                                }
                                pending.push((value, nested));
                            }
                        }
                    }
                    Some(CompositeShape::Tuple(_)) => {
                        for (position, slot) in composite.slots().iter().enumerate().rev() {
                            let filament_exact::FieldValue::Present(value) = slot else {
                                return Err(OccurrenceWalkFailure::Unsupported);
                            };
                            let mut nested = path.clone();
                            nested.push(PathStep::Index(position));
                            pending.push((value, nested));
                        }
                    }
                    Some(CompositeShape::Union(_)) | None => {}
                }
            }
            Value::Collection(collection) => {
                for (index, value) in collection.elements().iter().enumerate().rev() {
                    let mut nested = path.clone();
                    nested.push(PathStep::Index(index));
                    pending.push((value, nested));
                }
            }
            // `PathStep` has no map-value coordinate, so refusing preserves
            // the checked reference occurrence's required typed path.
            Value::Map(_) => return Err(OccurrenceWalkFailure::Unsupported),
            Value::Union(union) => {
                pending.extend(
                    union
                        .payload()
                        .iter()
                        .rev()
                        .map(|value| (value, path.clone())),
                );
            }
            Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::String(_)
            | Value::Text(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Enum(_)
            | Value::ClockReference(_)
            | Value::Population(_)
            | Value::UnavailableSequenceOccurrence
            | Value::Uuid(_)
            | Value::Timestamp(_) => {}
        }
    }
    Ok(references)
}

/// Clock-place occurrences in the same deterministic typed paths used for
/// ordinary object-reference admission.
#[implements("FR-390-AC-6")]
pub(crate) fn clock_reference_occurrences(
    value: &Value,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(Vec<PathStep>, filament_exact::ClockPlaceReference)>, OccurrenceWalkFailure> {
    let mut references = Vec::new();
    let mut pending = vec![(value, Vec::new())];
    while let Some((value, path)) = pending.pop() {
        match value {
            Value::ClockReference(reference) => references.push((
                path,
                reference
                    .checked_copy(bounds, storage)
                    .map_err(OccurrenceWalkFailure::Stopped)?,
            )),
            Value::Option(option) => {
                if let Some(value) = option.payload() {
                    let mut nested = path;
                    nested.push(PathStep::OptionValue);
                    pending.push((value, nested));
                }
            }
            Value::Composite(composite) => {
                match types
                    .composite(composite.declaration(), bounds, storage)
                    .map_err(OccurrenceWalkFailure::Stopped)?
                    .map(CompositeDeclaration::shape)
                {
                    Some(CompositeShape::Record(fields)) => {
                        for (field, slot) in fields.iter().zip(composite.slots()).rev() {
                            if let filament_exact::FieldValue::Present(value) = slot {
                                let mut nested = path.clone();
                                nested.push(PathStep::Field(field.name().to_owned()));
                                if field.presence() == filament_exact::Presence::Optional {
                                    nested.push(PathStep::OptionValue);
                                }
                                pending.push((value, nested));
                            }
                        }
                    }
                    Some(CompositeShape::Tuple(_)) => {
                        for (position, slot) in composite.slots().iter().enumerate().rev() {
                            let filament_exact::FieldValue::Present(value) = slot else {
                                return Err(OccurrenceWalkFailure::Unsupported);
                            };
                            let mut nested = path.clone();
                            nested.push(PathStep::Index(position));
                            pending.push((value, nested));
                        }
                    }
                    Some(CompositeShape::Union(_)) | None => {}
                }
            }
            Value::Collection(collection) => {
                for (index, value) in collection.elements().iter().enumerate().rev() {
                    let mut nested = path.clone();
                    nested.push(PathStep::Index(index));
                    pending.push((value, nested));
                }
            }
            Value::Map(_) => return Err(OccurrenceWalkFailure::Unsupported),
            Value::Union(union) => pending.extend(
                union
                    .payload()
                    .iter()
                    .rev()
                    .map(|value| (value, path.clone())),
            ),
            Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::String(_)
            | Value::Text(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Enum(_)
            | Value::Population(_)
            | Value::UnavailableSequenceOccurrence
            | Value::Uuid(_)
            | Value::Timestamp(_)
            | Value::Reference(_) => {}
        }
    }
    Ok(references)
}

/// Whether a nested Clock-place value carries a universe outside the
/// admitted observation. External membership is not yet enumerable, but a
/// foreign outer universe remains an invalid input independently of that
/// deferred membership check.
#[implements("FR-230-AC-45")]
pub(crate) fn contains_foreign_clock_reference(
    value: &Value,
    environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
) -> bool {
    let mut pending = vec![value];
    while let Some(value) = pending.pop() {
        match value {
            Value::ClockReference(reference) => {
                if !environment.has_population_universe(reference.universe()) {
                    return true;
                }
            }
            Value::Option(option) => pending.extend(option.payload()),
            Value::Composite(composite) => {
                pending.extend(composite.slots().iter().filter_map(|slot| match slot {
                    filament_exact::FieldValue::Present(value) => Some(value),
                    filament_exact::FieldValue::Absent | filament_exact::FieldValue::Null => None,
                }));
            }
            Value::Collection(collection) => pending.extend(collection.elements()),
            Value::Map(map) => {
                for (key, value) in map.entries() {
                    pending.push(key);
                    pending.push(value);
                }
            }
            Value::Union(union) => pending.extend(union.payload()),
            Value::Reference(_)
            | Value::Boolean(_)
            | Value::Integer(_)
            | Value::Rational(_)
            | Value::Decimal(_)
            | Value::Float(_)
            | Value::Quantity(_)
            | Value::String(_)
            | Value::Text(_)
            | Value::Bytes(_)
            | Value::JsonObject(_)
            | Value::Enum(_)
            | Value::Population(_)
            | Value::UnavailableSequenceOccurrence
            | Value::Uuid(_)
            | Value::Timestamp(_) => {}
        }
    }
    false
}
