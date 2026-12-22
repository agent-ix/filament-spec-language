// SPDX-License-Identifier: AGPL-3.0-or-later
//! Select canonical refusal evidence when the frame has already encoded the
//! varying fields of a fixed record.

use std::cmp::Ordering;

use filament_exact::ValueType;
use fsl_semantics::model::state::StateField;
use ix_trace_rs::implements;

use super::super::key_budget::{self, KeyPolicy};
use super::super::{FieldChange, ModelSimState, ModelSystem, BROKEN};
use super::{stop, Draw, ExpansionFailure, ScheduledIdentity, StateKey};

impl ModelSystem<'_> {
    /// A native scalar record shares its entire state encoding outside its
    /// attribute values, provided the step keeps its one object in place.
    /// The frame records those changed values using the same canonical
    /// projection as the raw state key. Compare the fragments already present
    /// in those effects and fund full keys only for the selected evidence.
    #[implements("FR-187-AC-3", "FSpec-FR-406-AC-2")]
    pub(super) fn not_markov_record_keys(
        &self,
        state: &ModelSimState,
        identity: &ScheduledIdentity,
        draw: &Draw,
        policy: &dyn KeyPolicy,
    ) -> Result<Option<Vec<StateKey>>, ExpansionFailure> {
        if !self.clock_counts.is_empty()
            || !self.clock_bits.is_empty()
            || !self.clock_size_places.is_empty()
            || state.state().populations.len() != 1
        {
            return Ok(None);
        }
        let Some(objects) = state.state().populations.values().next() else {
            return Ok(None);
        };
        if objects.len() != 1 {
            return Ok(None);
        }
        let object = objects.values().next().ok_or_else(|| stop(BROKEN))?;
        let applications = self
            .applications
            .get(identity.receiver.object_type())
            .ok_or_else(|| stop(BROKEN))?;
        let mut frame = None;
        for application in applications {
            if policy
                .compare(application.text.as_bytes(), identity.operation.as_bytes())?
                .is_eq()
            {
                frame = Some(application.declaration.effect());
                break;
            }
        }
        let frame = frame.ok_or_else(|| stop(BROKEN))?;
        if !frame.creates.is_empty()
            || !frame.deletes.is_empty()
            || frame.deletes_receiver
            || !frame.deletes_arguments.is_empty()
        {
            return Ok(None);
        }
        let fields = self
            .fields
            .get(&object.type_identity)
            .ok_or_else(|| stop(BROKEN))?;
        for field in fields.iter() {
            policy.poll()?;
            if !matches!(
                &*field.value_type,
                ValueType::Boolean | ValueType::Integer | ValueType::Int(_) | ValueType::Enum(_)
            ) {
                return Ok(None);
            }
        }

        let mut examples = [None, None];
        for (_, post) in &draw.successors {
            policy.poll()?;
            let effect = post.reached_by().ok_or_else(|| stop(BROKEN))?;
            keep_first_two(
                &mut examples,
                (post, effect.changed.as_slice()),
                |left, right| compare_fields(left.1, right.1, fields, policy),
            )?;
        }

        let mut keys = Vec::new();
        key_budget::reserve(Some(policy), &mut keys, draw.successors.len().min(2))?;
        for (post, _) in examples.into_iter().flatten() {
            keys.push(policy.key(self, post.state())?);
        }
        Ok(Some(keys))
    }
}

/// Keep the two least examples in canonical order. A candidate larger than
/// the second needs no comparison with the first.
pub(super) fn keep_first_two<T>(
    [first, second]: &mut [Option<T>; 2],
    next: T,
    compare: impl Fn(&T, &T) -> Result<Ordering, ExpansionFailure>,
) -> Result<(), ExpansionFailure> {
    if let Some(second) = second.as_ref() {
        match compare(&next, second)? {
            Ordering::Greater => return Ok(()),
            Ordering::Equal => return Err(stop(BROKEN)),
            Ordering::Less => {}
        }
    }
    if let Some(previous) = first.as_ref() {
        match compare(&next, previous)? {
            Ordering::Greater => {
                *second = Some(next);
                return Ok(());
            }
            Ordering::Equal => return Err(stop(BROKEN)),
            Ordering::Less => {}
        }
    }
    *second = first.replace(next);
    Ok(())
}

/// Keep the two least complete keys while preserving the fallback's original
/// first-before-second comparison order and its funded work boundary.
#[implements("FR-187-AC-3", "FSpec-FR-406-AC-2")]
pub(super) fn keep_first_two_in_order<T>(
    [first, second]: &mut [Option<T>; 2],
    next: T,
    mut compare: impl FnMut(&T, &T) -> Result<Ordering, ExpansionFailure>,
) -> Result<(), ExpansionFailure> {
    let Some(previous_first) = first.as_ref() else {
        *first = Some(next);
        return Ok(());
    };
    match compare(&next, previous_first)? {
        Ordering::Less => {
            if let Some(previous_first) = first.replace(next) {
                *second = Some(previous_first);
                return Ok(());
            }
            return Err(stop(BROKEN));
        }
        Ordering::Equal => return Err(stop(BROKEN)),
        Ordering::Greater => {}
    }

    if let Some(previous_second) = second.as_ref() {
        match compare(&next, previous_second)? {
            Ordering::Less => *second = Some(next),
            Ordering::Equal => return Err(stop(BROKEN)),
            Ordering::Greater => {}
        }
    } else {
        *second = Some(next);
    }
    Ok(())
}

/// State keys write the attribute values in effective field order. A field
/// missing from one effect has the common predecessor value recorded by the
/// other effect. The supported values project to complete JSON objects or
/// `null`, so none can be a prefix of a different value's spelling.
fn compare_fields(
    left: &[FieldChange],
    right: &[FieldChange],
    fields: &[StateField],
    policy: &dyn KeyPolicy,
) -> Result<Ordering, ExpansionFailure> {
    let mut left = left.iter().peekable();
    let mut right = right.iter().peekable();
    for field in fields {
        let left = next_field(&mut left, field, policy)?;
        let right = next_field(&mut right, field, policy)?;
        let (left, right) = match (left, right) {
            (Some(left), Some(right)) => (&left.post, &right.post),
            (Some(left), None) => (&left.post, &left.pre),
            (None, Some(right)) => (&right.pre, &right.post),
            (None, None) => continue,
        };
        let order = policy.compare(
            left.as_deref().unwrap_or("null").as_bytes(),
            right.as_deref().unwrap_or("null").as_bytes(),
        )?;
        if !order.is_eq() {
            return Ok(order);
        }
    }
    Ok(Ordering::Equal)
}

fn next_field<'a>(
    changes: &mut std::iter::Peekable<std::slice::Iter<'a, FieldChange>>,
    field: &StateField,
    policy: &dyn KeyPolicy,
) -> Result<Option<&'a FieldChange>, ExpansionFailure> {
    let Some(change) = changes.peek() else {
        return Ok(None);
    };
    if policy
        .compare(change.field.as_bytes(), field.name.as_bytes())?
        .is_eq()
    {
        Ok(changes.next())
    } else {
        Ok(None)
    }
}
