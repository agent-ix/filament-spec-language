// SPDX-License-Identifier: AGPL-3.0-or-later
//! Class S over the tester's original generation domains.

use std::collections::HashMap;
use std::sync::atomic::Ordering;

use filament_exact::{Bounds, NodeKey, StorageBudget, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use ix_trace_rs::implements;

use super::super::domain::supports_carried_quantity;
use super::super::{MemberDomainView, ModelSystem};
use super::ModelBasedTestError;
use crate::context::EvalContext;

/// Whether any of the supplied generation types belongs to FR-190 class S.
///
/// # Errors
/// Returns the original type-owner fault if an admitted composite is absent,
/// or the stop of the caller's bounds.
#[implements("FR-1038-AC-4", "FSpec-FR-824-AC-7")]
pub fn model_based_test_types_need_value_bits(
    roots: Vec<ValueType>,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, ModelBasedTestError> {
    for root in &roots {
        if classify(root, types, bounds, storage)?.class_s {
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

/// Admission of `max_value_bits` for a selected state tester.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModelBasedTestValueBits {
    /// No root consumes the bound.
    Unused,
    /// A class-S root needs the bound.
    Required,
    /// The generation domain is unsupported independently of the bound.
    Unsupported,
}

impl ModelSystem<'_> {
    /// How this state-model tester admits a value bound before applying it.
    ///
    /// # Errors
    /// Returns the original type-owner fault if an admitted composite is absent,
    /// or the stop of the caller's bounds.
    #[implements("FR-1038-AC-4", "FSpec-FR-824-AC-7")]
    pub fn model_based_test_value_bits(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<ModelBasedTestValueBits, ModelBasedTestError> {
        let bounds = self.model_based_test_value_bounds(ctx)?;
        Ok(if bounds.unsupported.is_some() {
            ModelBasedTestValueBits::Unsupported
        } else if bounds.required {
            ModelBasedTestValueBits::Required
        } else {
            ModelBasedTestValueBits::Unused
        })
    }

    fn model_based_test_value_bounds(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<ValueBounds, ModelBasedTestError> {
        let mut bounds = ValueBounds::default();
        for (node, path, value_type) in
            self.member_domains(MemberDomainView::ModelBasedTest, ctx)?
        {
            let kind = classify(&value_type, self.types, ctx.bounds(), ctx.builder())?;
            if kind.unsupported_quantity
                || (kind.class_s && !matches!(value_type, ValueType::Integer))
            {
                bounds.unsupported = Some((node, path));
                break;
            }
            bounds.required |= kind.class_s;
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
        self.system.forget_bounded_expansions();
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
    ctx: &EvalContext<'_>,
) -> Result<ValueBitsGuard<'a>, ModelBasedTestError> {
    if requested.is_some_and(|bits| !(1..=64).contains(&bits)) {
        return Err(ModelBasedTestError::InvalidLimit {
            member: "max_value_bits",
        });
    }
    let bounds = if include_model_roots {
        system.model_based_test_value_bounds(ctx)?
    } else {
        ValueBounds::default()
    };
    if let Some((node, path)) = bounds.unsupported {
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
    let bits =
        u8::try_from(requested.unwrap_or(0)).map_err(|_| ModelBasedTestError::InvalidLimit {
            member: "max_value_bits",
        })?;
    let previous = system.max_value_bits.swap(bits, Ordering::Relaxed);
    let previous_tester_quantities =
        include_model_roots.then(|| system.tester_quantities.swap(true, Ordering::Relaxed));
    system.forget_bounded_expansions();
    Ok(ValueBitsGuard {
        system,
        previous,
        previous_tester_quantities,
    })
}

#[derive(Default)]
struct GenerationKind {
    class_s: bool,
    unsupported_quantity: bool,
}

/// A step of [`classify`]'s walk.
enum Classifying<'t> {
    Type(&'t ValueType),
    /// Every member of the declaration has been classified.
    Close(&'t NodeKey),
}

/// Whether a declaration [`classify`] has met is still being walked.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Declared {
    Open,
    Classified,
}

/// The kind of every type reachable from `root`. Each declaration's members
/// are classified once: a second use adds nothing, and a use below itself
/// makes the type recursive, which is class S.
fn classify(
    root: &ValueType,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<GenerationKind, ModelBasedTestError> {
    let mut pending = vec![Classifying::Type(root)];
    let mut met = HashMap::new();
    let mut kind = GenerationKind::default();
    let mut clock = false;
    while let Some(step) = pending.pop() {
        let value_type = match step {
            Classifying::Type(value_type) => value_type,
            Classifying::Close(key) => {
                met.insert(key, Declared::Classified);
                continue;
            }
        };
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
                    kind.unsupported_quantity |= lower != upper;
                } else {
                    kind.class_s = true;
                }
            }
            // Clock-bearing roots belong to E or C, even if an enclosing
            // collection has no declared maximum.
            ValueType::ClockReference => clock = true,
            ValueType::Option(element) => pending.push(Classifying::Type(element)),
            ValueType::Collection(collection) => {
                kind.class_s |= collection.bound().is_none();
                pending.push(Classifying::Type(collection.element()));
            }
            ValueType::Map(map) => {
                kind.class_s |= map.bound().is_none();
                pending.push(Classifying::Type(map.key()));
                pending.push(Classifying::Type(map.values()));
            }
            ValueType::Composite(key) => {
                if let Some(declared) = met.get(key) {
                    kind.class_s |= *declared == Declared::Open;
                    continue;
                }
                met.insert(key, Declared::Open);
                pending.push(Classifying::Close(key));
                let declaration = types.composite(key, bounds, storage)?.ok_or_else(|| {
                    ModelBasedTestError::Fault(InternalFault::new(
                        "model-based-test",
                        "generation-composite-missing",
                    ))
                })?;
                match declaration.shape() {
                    CompositeShape::Record(fields) => pending.extend(
                        fields
                            .iter()
                            .map(|field| Classifying::Type(field.value_type())),
                    ),
                    CompositeShape::Tuple(positions) => {
                        pending.extend(positions.iter().map(Classifying::Type));
                    }
                    CompositeShape::Union(members) => pending.extend(
                        members
                            .iter()
                            .flat_map(|member| member.positions().iter())
                            .map(Classifying::Type),
                    ),
                }
            }
            ValueType::CarriedQuantity(carried) => {
                kind.unsupported_quantity |= !supports_carried_quantity(carried);
            }
            ValueType::Boolean
            | ValueType::Int(_)
            | ValueType::Rational(_)
            | ValueType::Decimal(_)
            | ValueType::Float(_)
            | ValueType::Text(_)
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

#[cfg(test)]
mod tests {
    use filament_exact::StorageClass;
    use filament_semantic_value::declaration::{
        CompositeDeclaration, FieldDeclaration, TypeEnvironmentLimits,
    };
    use ix_trace_rs::trace;

    use super::*;

    fn key(at: usize) -> NodeKey {
        crate::test_ids::node_key(at.to_le_bytes())
    }

    /// Whether `R0` needs a value bound, `R{at}` holding a field of each type
    /// `members` gives for `at`.
    fn needs_bits(count: usize, members: impl Fn(usize) -> Vec<ValueType>) -> bool {
        let bounds = crate::test_support::context().0;
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 30);
        let declarations = (0..count).map(|at| {
            let fields = members(at)
                .into_iter()
                .enumerate()
                .map(|(index, member)| {
                    FieldDeclaration::new(
                        format!("f{index}"),
                        member,
                        filament_exact::Presence::Optional,
                    )
                })
                .collect();
            CompositeDeclaration::new(key(at), "R", CompositeShape::Record(fields))
        });
        let types = TypeEnvironment::bounded(
            declarations,
            [],
            TypeEnvironmentLimits::default(),
            &bounds,
            &storage,
        )
        .expect("the declarations admit");
        model_based_test_types_need_value_bits(
            vec![ValueType::Composite(key(0))],
            &types,
            &bounds,
            &storage,
        )
        .expect("every declaration is present")
    }

    /// FR-1038-AC-4: only a record that holds itself is recursive. One used
    /// twice is not, and a class-S leaf is found below 20,000 records.
    #[trace("FR-1038-AC-4")]
    #[test]
    fn a_shared_record_is_not_recursive_and_a_deep_one_is_classified() {
        let record = |at| ValueType::Composite(key(at));
        assert!(!needs_bits(3, |at| match at {
            0 => vec![record(1), record(2)],
            1 => vec![record(2)],
            _ => vec![ValueType::Boolean],
        }));
        assert!(needs_bits(3, |at| vec![record((at + 1) % 3)]));
        for needs in [false, true] {
            let found = needs_bits(20_000, |at| match at {
                19_999 if needs => vec![ValueType::Integer],
                19_999 => vec![ValueType::Boolean],
                _ => vec![record(at + 1)],
            });
            assert_eq!(found, needs);
        }
    }
}
