// SPDX-License-Identifier: AGPL-3.0-or-later
//! Conservative storage admission for optional task-source expansion reuse.

use std::mem::size_of;

use filament_checked::key::DeclarationKey;
use filament_exact::{ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::state::{ModelState, StateObject};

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
    Value::Rational(value.clone()).retained_bytes()
}

pub(super) fn transition(transition: &ModelTransition) -> usize {
    size_of::<ModelTransition>()
        .saturating_add(transition.operation().len())
        .saturating_add(transition.receiver().map_or(0, str::len))
        .saturating_add(
            transition
                .arguments()
                .len()
                .saturating_mul(size_of::<String>()),
        )
        .saturating_add(
            transition
                .arguments()
                .iter()
                .map(String::len)
                .fold(0, usize::saturating_add),
        )
}

pub(super) fn model(state: &ModelState) -> usize {
    let mut bytes = size_of::<ModelState>()
        .saturating_add(map::<
            DeclarationKey,
            std::collections::BTreeMap<String, StateObject>,
        >(state.populations.len()))
        .saturating_add(vector(&state.extents));
    for (population, objects) in &state.populations {
        bytes = bytes
            .saturating_add(declaration(population))
            .saturating_add(map::<String, StateObject>(objects.len()));
        for (name, object) in objects {
            bytes = bytes
                .saturating_add(name.capacity())
                .saturating_add(declaration(&object.type_identity))
                .saturating_add(map::<DeclarationKey, Value>(object.fields.len()));
            for (field, value) in &object.fields {
                bytes = bytes
                    .saturating_add(declaration(field))
                    .saturating_add(value.retained_bytes());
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
                std::collections::BTreeMap::from([(
                    "one".to_owned(),
                    StateObject {
                        type_identity: key("Object"),
                        fields: std::collections::BTreeMap::from([(key("value"), nested)]),
                    },
                )]),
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
    }
}
