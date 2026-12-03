// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conservative storage admission for optional task-source expansion reuse.

use std::alloc::Layout;
use std::mem::size_of;
use std::sync::{atomic::AtomicUsize, Arc};

use filament_checked::key::DeclarationKey;
use filament_exact::{Integer, ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::state::{ModelState, StateObject, StateObjects};
use ix_trace_rs::implements;

use super::{StepEffect, WrittenSlots};
use crate::value::Provenance;

pub(super) fn vector<T>(values: &Vec<T>) -> usize {
    size_of::<Vec<T>>().saturating_add(values.capacity().saturating_mul(size_of::<T>()))
}

pub(super) fn map<K, V>(len: usize) -> usize {
    // Charge a complete branching node per entry, including unused slots,
    // pointers and allocator overhead, rather than just live key/value pairs.
    size_of::<std::collections::BTreeMap<K, V>>().saturating_add(
        len.saturating_mul(size_of::<(K, V)>().saturating_mul(16).saturating_add(256)),
    )
}

pub(super) fn declaration(key: &DeclarationKey) -> usize {
    size_of::<DeclarationKey>()
        .saturating_add(key.package.capacity())
        .saturating_add(key.node.capacity())
}

pub(super) fn reference(reference: &ObjectReference) -> usize {
    Value::Reference(reference.clone()).retained_bytes()
}

pub(super) fn rational(value: &Rational) -> usize {
    numeric_value(&Value::Rational(value.clone()))
}

fn image_control_size<T>(_: for<'a> fn(&'a Integer) -> &'a T) -> usize {
    size_of::<Box<T>>().saturating_add(size_of::<T>())
}

fn numeric_value(value: &Value) -> usize {
    // For each native Integer, cold storage includes inline I and limb
    // capacity L. A future immutable BigInt image adds at most C + L + 16:
    // C is Box<BigInt> + BigInt control storage; Small128 needs <=16 digit
    // bytes, and conversion of n u32 limbs needs <=4n+4 bytes on u64 digits.
    // k=ceil((C+16)/I), k>=1, therefore bounds the final total by
    // (k+1)*(I+L). Value::retained_bytes includes all such inline storage
    // and limbs, including ValueType bounds, occurrence counters and unit
    // exponents in shared Arc subgraphs, counted at every occurrence.
    let Some(extra) = image_control_size(Integer::as_big).checked_add(16) else {
        return usize::MAX;
    };
    let inline = size_of::<Integer>();
    let Some(factor) = extra.checked_div(inline).and_then(|whole| {
        whole
            .checked_add(usize::from(extra.checked_rem(inline)? != 0))?
            .checked_add(1)
    }) else {
        return usize::MAX;
    };
    value.retained_bytes().saturating_mul(factor)
}

pub(super) fn transition(transition: &ModelTransition) -> usize {
    size_of::<ModelTransition>().saturating_add(transition.retained_bytes())
}

#[implements("FR-277-AC-1")]
pub(super) fn arc_allocation<T: ?Sized>(payload: &T) -> usize {
    // ArcInner has its strong/weak atomic counters before the payload.
    // Include both the payload alignment gap and the allocation's tail pad.
    Layout::new::<[AtomicUsize; 2]>()
        .extend(Layout::for_value(payload))
        .map(|(layout, _)| layout.pad_to_align().size())
        .unwrap_or(usize::MAX)
}

#[implements("FR-277-AC-1")]
pub(super) fn model(state: &ModelState) -> usize {
    let mut bytes = size_of::<ModelState>()
        .saturating_add(map::<DeclarationKey, Arc<StateObjects>>(
            state.populations.len(),
        ))
        .saturating_add(vector(&state.extents));
    for (population, objects) in &state.populations {
        bytes = bytes
            .saturating_add(declaration(population))
            .saturating_add(arc_allocation(objects.as_ref()))
            .saturating_add(map::<Arc<str>, Arc<StateObject>>(objects.len()));
        // Shared allocations are conservatively charged at every occurrence.
        for (name, object) in objects.iter() {
            bytes = bytes
                .saturating_add(arc_allocation(name.as_ref()))
                .saturating_add(arc_allocation(object.as_ref()))
                .saturating_add(declaration(&object.type_identity))
                .saturating_add(map::<DeclarationKey, Value>(object.fields.len()));
            for (field, value) in &object.fields {
                bytes = bytes
                    .saturating_add(declaration(field))
                    .saturating_add(numeric_value(value));
            }
        }
    }
    for extent in &state.extents {
        bytes = bytes
            .saturating_add(declaration(&extent.relationship))
            .saturating_add(vector(&extent.instances));
        for instance in &extent.instances {
            bytes = bytes
                .saturating_add(reference(&instance.source))
                .saturating_add(reference(&instance.target));
        }
    }
    bytes
}

pub(super) fn effect(effect: &StepEffect) -> usize {
    let mut bytes = size_of::<StepEffect>()
        .saturating_add(vector(&effect.created))
        .saturating_add(vector(&effect.deleted))
        .saturating_add(vector(&effect.changed))
        .saturating_add(vector(&effect.written))
        .saturating_add(effect.result.as_ref().map_or(0, String::capacity));
    for object in effect.created.iter().chain(&effect.deleted) {
        bytes = bytes.saturating_add(reference(object));
    }
    for field in &effect.changed {
        bytes = bytes
            .saturating_add(reference(&field.object))
            .saturating_add(field.field.capacity())
            .saturating_add(field.pre.as_ref().map_or(0, String::capacity))
            .saturating_add(field.post.as_ref().map_or(0, String::capacity));
    }
    for WrittenSlots { field, provenance } in &effect.written {
        bytes = bytes
            .saturating_add(field.capacity())
            .saturating_add(vector(provenance));
        for origin in provenance {
            match origin {
                Provenance::Carried { field, .. } => bytes = bytes.saturating_add(field.capacity()),
                Provenance::Fresh(clocks) => {
                    bytes = bytes.saturating_add(vector(clocks));
                    for (_, value) in clocks {
                        bytes = bytes.saturating_add(rational(value));
                    }
                }
            }
        }
    }
    bytes
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{OptionValue, ValueType};
    use ix_trace_rs::trace;

    #[trace("FR-277-AC-1")]
    #[test]
    fn nested_values_and_spare_capacity_are_counted_for_retention() {
        let key = |name: &str| DeclarationKey {
            package: "retained".to_owned(),
            node: name.to_owned(),
        };
        let mut text = String::with_capacity(32_768);
        text.push_str("leaf");
        let capacity = text.capacity();
        let nested =
            OptionValue::present(ValueType::String, Value::String(text)).expect("typed option");
        let state = ModelState {
            populations: std::collections::BTreeMap::from([(
                key("objects"),
                Arc::new(std::collections::BTreeMap::from([(
                    Arc::<str>::from("one"),
                    Arc::new(StateObject {
                        type_identity: key("Object"),
                        fields: std::collections::BTreeMap::from([(key("value"), nested)]),
                    }),
                )])),
            )]),
            extents: Vec::with_capacity(16),
        };
        let bytes = model(&state);
        assert!(
            bytes >= capacity + vector(&state.extents),
            "{bytes} must count the nested payload and empty vector's spare allocation"
        );
        let compact = ModelState {
            populations: state.populations.clone(),
            extents: Vec::new(),
        };
        assert!(
            bytes > model(&compact),
            "unused extent capacity is retained too"
        );

        let text = |canonical: &str, capacity| {
            let mut text = String::with_capacity(capacity);
            text.push_str(canonical);
            text
        };
        let operation = text("\"op\"", 32_768);
        let receiver = text("\"receiver\"", 4_096);
        let argument = text("0", 8_192);
        let text_capacity = operation.capacity() + receiver.capacity() + argument.capacity();
        let mut arguments = Vec::with_capacity(16);
        arguments.push(argument);
        let argument_slots = arguments.capacity() * size_of::<String>();
        let applied = ModelTransition::new(
            operation,
            Some(receiver),
            arguments,
            quire_canonical::Limits::new(1 << 16),
        )
        .expect("the texts are canonical JSON and retain their input capacity");
        assert!(
            transition(&applied) >= size_of::<ModelTransition>() + text_capacity + argument_slots,
            "transition text and argument spare capacities are retained too"
        );
    }

    #[trace("FR-277-AC-1")]
    #[test]
    fn shared_state_allocations_include_padding_and_survive_a_detached_write() {
        #[repr(align(64))]
        struct Aligned;
        assert_eq!(arc_allocation(&Aligned), 64);
        let atomic = size_of::<AtomicUsize>();
        let text = "x".repeat(17);
        let padded = (2 * atomic + text.len()).next_multiple_of(atomic);
        assert_eq!(arc_allocation(text.as_str()), padded);

        let key = |name: &str| DeclarationKey {
            package: "retained".to_owned(),
            node: name.to_owned(),
        };
        let population = key("objects");
        let name = Arc::<str>::from("x".repeat(65_537));
        let object = Arc::new(StateObject {
            type_identity: key("Object"),
            fields: std::collections::BTreeMap::new(),
        });
        let objects = Arc::new(std::collections::BTreeMap::from([(
            name.clone(),
            object.clone(),
        )]));
        let parent = ModelState {
            populations: std::collections::BTreeMap::from([(population.clone(), objects.clone())]),
            extents: Vec::new(),
        };
        let admitted = model(&parent);
        assert!(
            admitted
                >= arc_allocation(objects.as_ref())
                    + arc_allocation(name.as_ref())
                    + arc_allocation(object.as_ref())
        );
        let mut returned = parent.clone();
        assert!(Arc::ptr_eq(&returned.populations[&population], &objects));
        returned
            .object_mut(&population, name.as_ref())
            .expect("held object")
            .fields
            .insert(key("new"), Value::String(String::with_capacity(1 << 17)));
        assert_eq!(
            model(&parent),
            admitted,
            "retained shared storage stays fixed"
        );
        assert!(
            model(&returned) > admitted,
            "the writer owns its new payload"
        );
    }

    #[trace("FR-277-AC-1")]
    #[test]
    fn lazy_numeric_images_in_shared_payloads_and_types_fit_the_bound() {
        use filament_exact::{IntegerInterval, RationalDomain};
        let big: Integer = format!("1{}7", "0".repeat(1024))
            .parse()
            .expect("large native integer");
        let rational = Rational::new(big.clone(), big.add(&Integer::one())).expect("rational");
        let domain = RationalDomain::new(
            IntegerInterval::new(rational.numerator().clone(), rational.numerator().clone())
                .expect("numerator"),
            IntegerInterval::new(
                rational.denominator().clone(),
                rational.denominator().clone(),
            )
            .expect("denominator"),
        )
        .expect("positive denominator");
        for (payload, payload_type) in [
            (Value::Integer(Integer::from(i128::MAX)), ValueType::Integer),
            (Value::Integer(big.clone()), ValueType::Integer),
            (
                Value::Rational(rational.clone()),
                ValueType::Rational(domain),
            ),
        ] {
            let nested = OptionValue::present(payload_type, payload).expect("shared payload");
            let before = nested.retained_bytes();
            let admitted = numeric_value(&nested);
            let Value::Option(option) = &nested else {
                panic!("shared option");
            };
            if let ValueType::Rational(domain) = option.payload_type() {
                let _ = domain.numerator().lower().as_big();
                let _ = domain.numerator().upper().as_big();
                let _ = domain.denominator().lower().as_big();
                let _ = domain.denominator().upper().as_big();
            }
            match option.payload().expect("present") {
                Value::Integer(value) => {
                    let _ = value.as_big();
                }
                Value::Rational(value) => {
                    let _ = value.numerator().as_big();
                    let _ = value.denominator().as_big();
                }
                _ => panic!("numeric payload"),
            }
            let after = nested.retained_bytes();
            assert!(
                after > before,
                "the regression must actually materialize shared images"
            );
            assert!(
                after <= admitted,
                "post-warm storage {after} exceeds admitted {admitted}"
            );
        }
    }

    #[trace("FR-277-AC-1", "FR-120-AC-16")]
    #[test]
    fn scalar_equality_keeps_cold_numeric_storage_within_its_admitted_bound() {
        let large = format!("1{}7", "0".repeat(1024));
        for integer in [
            Integer::from(i64::MAX),
            Integer::from(i128::MAX),
            large.parse().expect("positive heap integer"),
            format!("-{large}").parse().expect("negative heap integer"),
        ] {
            let right = Value::Integer(integer.try_clone().expect("separate integer storage"));
            let left = Value::Integer(integer);
            let cold = left.retained_bytes() + right.retained_bytes();
            let admitted = numeric_value(&left) + numeric_value(&right);
            assert!(super::super::encode::values_equal(&left, &right));
            assert_eq!(left.retained_bytes() + right.retained_bytes(), cold);

            for value in [&left, &right] {
                let Value::Integer(value) = value else {
                    panic!("integer fixture");
                };
                let _ = value.as_big();
            }
            let warm = left.retained_bytes() + right.retained_bytes();
            assert!(warm > cold, "the fixture must materialize native images");
            assert!(warm <= admitted, "{warm} exceeds the cold bound {admitted}");
            assert!(super::super::encode::values_equal(&left, &right));
            assert_eq!(left.retained_bytes() + right.retained_bytes(), warm);
        }
    }
}
