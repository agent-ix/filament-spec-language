// SPDX-License-Identifier: AGPL-3.0-or-later
//! Class S over the tester's original generation domains.

use std::sync::atomic::Ordering;

use filament_exact::{NodeKey, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use ix_trace_rs::implements;

use super::super::{MemberDomainView, ModelSystem};
use super::ModelBasedTestError;

/// Whether any of the supplied generation types belongs to FR-190 class S.
///
/// # Errors
/// Returns the original type-owner fault if an admitted composite is absent.
#[implements("FR-1038-AC-4", "FSpec-FR-824-AC-7")]
pub fn model_based_test_types_need_value_bits(
    roots: Vec<ValueType>,
    types: &TypeEnvironment,
) -> Result<bool, InternalFault> {
    for root in &roots {
        if class_s(root, types)? {
            return Ok(true);
        }
    }
    Ok(false)
}

#[derive(Default)]
struct ValueBounds {
    required: bool,
    unsupported: Option<(NodeKey, Vec<u32>)>,
}

impl ModelSystem<'_> {
    /// Whether this state-model tester needs a value bound before applying it.
    ///
    /// # Errors
    /// Returns the original type-owner fault if an admitted composite is absent.
    #[implements("FR-1038-AC-4", "FSpec-FR-824-AC-7")]
    pub fn model_based_test_needs_value_bits(&self) -> Result<bool, InternalFault> {
        Ok(self.model_based_test_value_bounds()?.required)
    }

    fn model_based_test_value_bounds(&self) -> Result<ValueBounds, InternalFault> {
        let mut bounds = ValueBounds::default();
        for (node, path, value_type) in self.member_domains(MemberDomainView::ModelBasedTest) {
            if class_s(&value_type, self.types)? {
                bounds.required = true;
                if !matches!(value_type, ValueType::Integer) {
                    bounds.unsupported = Some((node, path));
                    break;
                }
            }
        }
        Ok(bounds)
    }
}

pub(super) struct ValueBitsGuard<'a> {
    system: &'a ModelSystem<'a>,
    previous: u8,
}

impl Drop for ValueBitsGuard<'_> {
    fn drop(&mut self) {
        self.system
            .max_value_bits
            .store(self.previous, Ordering::Relaxed);
    }
}

pub(super) fn install_value_bits<'a>(
    system: &'a ModelSystem<'a>,
    requested: Option<u64>,
    additional_roots: &[ValueType],
    include_model_roots: bool,
) -> Result<ValueBitsGuard<'a>, ModelBasedTestError> {
    if requested.is_some_and(|bits| !(1..=64).contains(&bits)) {
        return Err(ModelBasedTestError::InvalidLimit {
            member: "max_value_bits",
        });
    }
    let bounds = if include_model_roots {
        system
            .model_based_test_value_bounds()
            .map_err(ModelBasedTestError::Fault)?
    } else {
        ValueBounds::default()
    };
    let needs_bound = bounds.required
        || additional_roots
            .iter()
            .any(|value_type| matches!(value_type, ValueType::Integer));
    match (needs_bound, requested) {
        (true, None) => return Err(ModelBasedTestError::MissingValueBits),
        (false, Some(_)) => return Err(ModelBasedTestError::UnknownValueBits),
        _ => {}
    }
    if let Some((node, path)) = bounds.unsupported {
        return Err(ModelBasedTestError::UnsupportedValueBound { node, path });
    }
    let bits =
        u8::try_from(requested.unwrap_or(0)).map_err(|_| ModelBasedTestError::InvalidLimit {
            member: "max_value_bits",
        })?;
    let previous = system.max_value_bits.swap(bits, Ordering::Relaxed);
    Ok(ValueBitsGuard { system, previous })
}

fn class_s(root: &ValueType, types: &TypeEnvironment) -> Result<bool, InternalFault> {
    let mut pending = vec![(root, Vec::new())];
    let mut unbounded = false;
    while let Some((value_type, mut ancestors)) = pending.pop() {
        match value_type {
            ValueType::Integer
            | ValueType::Quantity(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject => unbounded = true,
            ValueType::BoundedQuantity(quantity) => {
                unbounded |= quantity.min().is_none() || quantity.max().is_none();
            }
            // Clock-bearing roots belong to E or C, even if an enclosing
            // collection has no declared maximum.
            ValueType::ClockReference => return Ok(false),
            ValueType::Option(element) => pending.push((element, ancestors)),
            ValueType::Collection(collection) => {
                unbounded |= collection.bound().is_none();
                pending.push((collection.element(), ancestors));
            }
            ValueType::Map(map) => {
                unbounded |= map.bound().is_none();
                pending.push((map.key(), ancestors.clone()));
                pending.push((map.values(), ancestors));
            }
            ValueType::Composite(key) => {
                if ancestors.contains(key) {
                    unbounded = true;
                    continue;
                }
                ancestors.push(key.clone());
                let declaration = types.composite(key.clone()).ok_or_else(|| {
                    InternalFault::new("model-based-test", "generation-composite-missing")
                })?;
                let members: Vec<_> = match declaration.shape() {
                    CompositeShape::Record(fields) => {
                        fields.iter().map(|field| field.value_type()).collect()
                    }
                    CompositeShape::Tuple(positions) => positions.iter().collect(),
                    CompositeShape::Union(members) => members
                        .iter()
                        .flat_map(|member| member.positions().iter())
                        .collect(),
                };
                pending.extend(
                    members
                        .into_iter()
                        .map(|member| (member, ancestors.clone())),
                );
            }
            ValueType::Boolean
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Text(_)
            | ValueType::CarriedQuantity(_)
            | ValueType::Uuid
            | ValueType::Timestamp
            | ValueType::Enum(_)
            | ValueType::Reference(_)
            | ValueType::Population(_) => {}
        }
    }
    Ok(unbounded)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{
        BoundedQuantityType, CollectionKind, CollectionType, Integer, Quantity, Rational, UnitId,
    };
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-824-AC-7")]
    fn finite_quantity_and_clock_roots_do_not_consume_the_string_value_bound() {
        let types = TypeEnvironment::new([], []).expect("an empty environment admits");
        let unit = UnitId::compound(Vec::new());
        let quantity = |integer| Quantity::new(Rational::from_integer(integer), unit.clone());
        let finite_quantity = ValueType::BoundedQuantity(
            BoundedQuantityType::new(
                unit.clone(),
                Some(quantity(Integer::zero())),
                Some(quantity(Integer::one())),
            )
            .expect("finite quantity bounds")
            .into(),
        );
        let clocks = ValueType::Collection(
            CollectionType::new(CollectionKind::Set, ValueType::ClockReference, None).into(),
        );
        assert!(
            !model_based_test_types_need_value_bits(vec![finite_quantity, clocks], &types)
                .expect("finite quantity and clock classification")
        );
        assert!(
            model_based_test_types_need_value_bits(vec![ValueType::String], &types)
                .expect("String is class S")
        );
    }
}
