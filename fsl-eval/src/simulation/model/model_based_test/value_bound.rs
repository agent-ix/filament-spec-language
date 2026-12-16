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
        if classify(root, types)?.class_s {
            return Ok(true);
        }
    }
    Ok(false)
}

#[derive(Default)]
struct ValueBounds {
    required: bool,
    unsupported: Option<(NodeKey, Vec<u32>)>,
    dense_quantity: Option<(NodeKey, Vec<u32>)>,
}

/// Admission of `max_value_bits` for a selected state tester.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModelBasedTestValueBits {
    /// No root consumes the bound.
    Unused,
    /// A class-S root needs the bound.
    Required,
    /// Presence or absence leads to the same unsupported generation domain.
    Optional,
}

impl ModelSystem<'_> {
    /// How this state-model tester admits a value bound before applying it.
    ///
    /// # Errors
    /// Returns the original type-owner fault if an admitted composite is absent.
    #[implements("FR-1038-AC-4", "FSpec-FR-824-AC-7")]
    pub fn model_based_test_value_bits(&self) -> Result<ModelBasedTestValueBits, InternalFault> {
        let bounds = self.model_based_test_value_bounds()?;
        Ok(if bounds.dense_quantity.is_some() {
            ModelBasedTestValueBits::Optional
        } else if bounds.required {
            ModelBasedTestValueBits::Required
        } else {
            ModelBasedTestValueBits::Unused
        })
    }

    fn model_based_test_value_bounds(&self) -> Result<ValueBounds, InternalFault> {
        let mut bounds = ValueBounds::default();
        for (node, path, value_type) in self.member_domains(MemberDomainView::ModelBasedTest) {
            let kind = classify(&value_type, self.types)?;
            if kind.dense_quantity {
                bounds.dense_quantity = Some((node, path));
                break;
            }
            if kind.class_s {
                bounds.required = true;
                if bounds.unsupported.is_none() && !matches!(value_type, ValueType::Integer) {
                    bounds.unsupported = Some((node, path));
                }
            }
        }
        Ok(bounds)
    }
}

pub(super) struct ValueBitsGuard<'a> {
    system: &'a ModelSystem<'a>,
    previous: u8,
    previous_tester_quantities: Option<bool>,
}

impl Drop for ValueBitsGuard<'_> {
    fn drop(&mut self) {
        self.system
            .max_value_bits
            .store(self.previous, Ordering::Relaxed);
        if let Some(previous) = self.previous_tester_quantities {
            self.system
                .tester_quantities
                .store(previous, Ordering::Relaxed);
        }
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
    if let Some((node, path)) = bounds.dense_quantity {
        return Err(ModelBasedTestError::UnsupportedValueBound { node, path });
    }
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
    let previous_tester_quantities =
        include_model_roots.then(|| system.tester_quantities.swap(true, Ordering::Relaxed));
    Ok(ValueBitsGuard {
        system,
        previous,
        previous_tester_quantities,
    })
}

#[derive(Default)]
struct GenerationKind {
    class_s: bool,
    dense_quantity: bool,
}

fn classify(root: &ValueType, types: &TypeEnvironment) -> Result<GenerationKind, InternalFault> {
    let mut pending = vec![(root, Vec::new())];
    let mut kind = GenerationKind::default();
    let mut clock = false;
    while let Some((value_type, mut ancestors)) = pending.pop() {
        match value_type {
            ValueType::Integer
            | ValueType::Quantity(_)
            | ValueType::String
            | ValueType::Bytes
            | ValueType::JsonObject => kind.class_s = true,
            ValueType::BoundedQuantity(quantity) => {
                if let Some((lower, upper)) = quantity.min().zip(quantity.max()) {
                    // An interval of distinct exact rational magnitudes has no
                    // finite enumeration under an integer size bound.
                    kind.dense_quantity |= lower != upper;
                } else {
                    kind.class_s = true;
                }
            }
            // Clock-bearing roots belong to E or C, even if an enclosing
            // collection has no declared maximum.
            ValueType::ClockReference => clock = true,
            ValueType::Option(element) => pending.push((element, ancestors)),
            ValueType::Collection(collection) => {
                kind.class_s |= collection.bound().is_none();
                pending.push((collection.element(), ancestors));
            }
            ValueType::Map(map) => {
                kind.class_s |= map.bound().is_none();
                pending.push((map.key(), ancestors.clone()));
                pending.push((map.values(), ancestors));
            }
            ValueType::Composite(key) => {
                if ancestors.contains(key) {
                    kind.class_s = true;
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
    kind.class_s &= !clock;
    Ok(kind)
}
