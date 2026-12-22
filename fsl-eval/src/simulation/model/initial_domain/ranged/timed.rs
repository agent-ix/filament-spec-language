// SPDX-License-Identifier: AGPL-3.0-or-later
//! The snapshot stages left by nested count generation are presence bits.
//! Pull the holder odometer under the caller's key policy.
use super::{staged, DeclarationKey, ExpansionFailure, ModelSimState, ModelSystem, Pick};
use crate::context::EvalContext;
use crate::simulation::model::{
    domain::Domain,
    key_budget::{self, reserve, KeyPolicy},
    walk::stop,
    ModelKeyError, BROKEN,
};
use filament_exact::{Outcome, StorageBox, Value};
use ix_trace_rs::implements;

/// Preserve the original sequence domain's length order and most significant
/// bit first. A single rank never requires constructing a preceding choice.
#[implements("FR-230-AC-78")]
fn bit_count(length: u64) -> u128 {
    if length >= 128 {
        u128::MAX
    } else {
        1_u128 << length
    }
}

/// The `digit`-th presence value of a boolean or boolean-sequence domain.
#[implements("FR-230-AC-78")]
pub(super) fn presence(
    domain: &Domain,
    mut digit: u128,
    policy: &dyn KeyPolicy,
    ctx: &EvalContext<'_>,
) -> Result<Value, ExpansionFailure> {
    match domain {
        Domain::Boolean => Ok(Value::Boolean(digit != 0)),
        Domain::Sequence {
            collection,
            element,
            min,
            max,
        } if matches!(element.as_ref(), Domain::Boolean) => {
            for length in *min..=*max {
                policy.poll()?;
                let count = bit_count(length);
                if digit >= count {
                    digit -= count;
                    continue;
                }
                let mut bits = Vec::new();
                let len = usize::try_from(length)
                    .map_err(|_| policy.fail(ModelKeyError::SizeOverflow))?;
                reserve(Some(policy), &mut bits, len)?;
                for bit in (0..length).rev() {
                    policy.poll()?;
                    bits.push(Value::Boolean(bit < 128 && digit & (1_u128 << bit) != 0));
                }
                return match filament_exact::form(collection, bits, ctx.bounds(), ctx.builder()) {
                    Outcome::Completed(value) => Ok(value),
                    Outcome::Stopped(stop) => Err(policy.fail(ModelKeyError::Stopped(stop))),
                };
            }
            Err(stop(BROKEN))
        }
        _ => Err(stop(BROKEN)),
    }
}

/// How many presence values a boolean or boolean-sequence domain holds,
/// saturating at `u128::MAX`.
#[implements("FR-230-AC-78")]
pub(super) fn cardinality(
    domain: &Domain,
    policy: &dyn KeyPolicy,
) -> Result<u128, ExpansionFailure> {
    match domain {
        Domain::Boolean => Ok(2),
        Domain::Sequence {
            min, max, element, ..
        } if matches!(element.as_ref(), Domain::Boolean) => {
            let mut total = 0_u128;
            for n in *min..=*max {
                policy.poll()?;
                total = total.saturating_add(bit_count(n));
                if total == u128::MAX {
                    break;
                }
            }
            Ok(total)
        }
        _ => Err(stop(BROKEN)),
    }
}

/// A synthetic write also records the exact population, object and field in
/// the snapshot's origin mask. A staged clone can share the previous mask.
#[implements("FR-230-AC-78")]
pub(in crate::simulation::model) fn write_clock_field(
    state: &mut ModelSimState,
    population: &DeclarationKey,
    key: &str,
    field: &DeclarationKey,
    value: Value,
    policy: &dyn KeyPolicy,
) -> Result<(), ExpansionFailure> {
    use crate::simulation::model::retained;
    use fsl_semantics::model::object_environment::ReferenceOriginWrites;
    use std::sync::Arc;
    let p = Some(policy);
    key_budget::admit_object_mut(state, population, key, field, p)?;
    key_budget::admit_declaration_clone(field, p)?;
    if let Some((_, writes)) = state.origin_custody() {
        let row = |owner: &DeclarationKey, object: &str, member: &DeclarationKey| {
            policy.poll()?;
            key_budget::admit_declaration_clone(owner, p)?;
            key_budget::admit_text_clone(object, p)?;
            key_budget::admit_declaration_clone(member, p)
        };
        let mut entries = 1;
        if let Some(writes) = writes {
            if Arc::strong_count(writes) > 1 || Arc::weak_count(writes) > 0 {
                policy.admit(retained::arc_allocation(writes.as_ref()))?;
            }
            if Arc::strong_count(writes) > 1 {
                entries = writes
                    .len()
                    .checked_add(1)
                    .ok_or_else(|| policy.fail(ModelKeyError::SizeOverflow))?;
                for (owner, object, member) in writes.iter() {
                    row(owner, object, member)?;
                }
            }
            policy.poll()?;
        } else {
            policy.admit(retained::arc_allocation(&ReferenceOriginWrites::new()))?;
        }
        row(population, key, field)?;
        policy.admit(retained::map::<(DeclarationKey, String, DeclarationKey), ()>(entries))?;
    }
    let value = StorageBox::admitted(value, policy.bounds(), policy.storage())
        .map_err(|stop| policy.fail(ModelKeyError::Stopped(stop)))?;
    state
        .write_field(population, key, field, Some(value))
        .ok_or_else(|| stop(BROKEN))
}

/// Every timed snapshot's presence-bit combinations under `policy`, until
/// `accept` is done.
#[implements("FR-230-AC-78")]
pub(in crate::simulation::model) fn visit_staged<E>(
    system: &ModelSystem<'_>,
    policy: &dyn KeyPolicy,
    ctx: &EvalContext<'_>,
    accept: &mut impl FnMut(&ModelSimState) -> Result<Result<(), E>, ExpansionFailure>,
) -> Result<Result<(), E>, ExpansionFailure> {
    staged(
        system,
        Pick::Presence,
        policy,
        ctx,
        &mut |_| Ok(()),
        &mut |_, state| accept(state),
    )
}
