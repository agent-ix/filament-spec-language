// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ownership and resident accounting for checked finite rank domains.

use super::super::super::domain::Space;
use super::*;
use filament_exact::StorageLease;
use filament_semantic_value::admission::PathStep;
use std::{alloc::Layout, sync::atomic::AtomicUsize};
use triomphe::Arc as TicketArc;

pub(super) enum FixedDomain {
    Inline(Domain),
    Shared(TicketArc<SharedDomain>),
}

pub(super) struct SharedDomain {
    pub(super) domain: Domain,
    _lease: StorageLease,
}

impl Deref for FixedDomain {
    type Target = Domain;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Inline(domain) => domain,
            Self::Shared(owner) => &owner.domain,
        }
    }
}

impl FixedDomain {
    pub(super) fn new(domain: Domain, eval: &EvalContext<'_>) -> Result<Self, ExpansionFailure> {
        let Some(bytes) = footprint(&domain, 0)
            .filter(|&bytes| bytes != 0)
            .and_then(|bytes| {
                // triomphe's Arc inner places an atomic count before its
                // aligned payload. Include the padding of that allocation.
                let (layout, _) = Layout::new::<AtomicUsize>()
                    .extend(Layout::new::<SharedDomain>())
                    .ok()?;
                bytes.checked_add(layout.pad_to_align().size())
            })
        else {
            return Ok(Self::Inline(domain));
        };
        // Sharing needs a retained storage reservation. An inline domain
        // still serves the original frame if sharing cannot be admitted.
        let Ok(lease) = eval.builder().reserve(bytes as u64) else {
            return Ok(Self::Inline(domain));
        };
        let owner = TicketArc::try_new(SharedDomain {
            domain,
            _lease: lease,
        })
        .map_err(|_| allocation::<SharedDomain>())?;
        Ok(Self::Shared(owner))
    }
}

pub(super) fn reserve_selected(
    domain: &Domain,
    capacity: &mut StageCapacity<'_>,
    eval: &EvalContext<'_>,
) -> Result<Option<StorageLease>, ExpansionFailure> {
    let Some(bytes) = footprint(domain, 0) else {
        return Ok(None);
    };
    capacity.add(0, bytes as u128)?;
    eval.builder()
        .reserve(bytes as u64)
        .map(Some)
        .map_err(ExpansionFailure::from_stop)
}

// Count owned descriptor arrays and nested boxes. Node keys, reference
// identities and admitted type links share their own backing.
fn footprint(domain: &Domain, depth: usize) -> Option<usize> {
    if depth >= 64 {
        return None;
    }
    match domain {
        Domain::Boolean | Domain::Binary64 | Domain::SizeInteger { .. } | Domain::Text(_) => {
            Some(0)
        }
        Domain::Int { lower, .. } => Some(lower.copy_footprint().bytes),
        Domain::Reference(references) => array_bytes(references),
        Domain::Option { inner, .. } => {
            std::mem::size_of::<Domain>().checked_add(footprint(inner, depth + 1)?)
        }
        Domain::Sequence {
            collection,
            element,
            ..
        }
        | Domain::Combinations {
            collection,
            element,
            ..
        }
        | Domain::Arrangements {
            collection,
            element,
            ..
        } => std::mem::size_of_val(collection.as_ref())
            .checked_add(type_footprint(collection.element())?)?
            .checked_add(boxed_domain_footprint(element, depth + 1)?),
        Domain::Map {
            map, keys, values, ..
        } => std::mem::size_of_val(map.as_ref())
            .checked_add(type_footprint(map.key())?)?
            .checked_add(type_footprint(map.values())?)?
            .checked_add(boxed_domain_footprint(keys, depth + 1)?)?
            .checked_add(boxed_domain_footprint(values, depth + 1)?),
        Domain::Listed(values) => listed(values),
        Domain::Space(space) => {
            std::mem::size_of::<Space>().checked_add(space_footprint(space, depth + 1)?)
        }
        _ => None,
    }
}

fn space_footprint(space: &Space, depth: usize) -> Option<usize> {
    if depth >= 64 {
        return None;
    }
    match space {
        Space::Plain(domain) => footprint(domain, depth + 1),
        Space::Enum(values) => listed(values),
        Space::Composite {
            fields,
            order,
            selectors,
            ..
        } => {
            let mut bytes = array_bytes(fields)?.checked_add(array_bytes(order)?)?;
            if let Some(selectors) = selectors {
                bytes = bytes.checked_add(array_bytes(selectors)?)?;
                for selector in selectors {
                    if let PathStep::Field(name) = selector {
                        bytes = bytes.checked_add(name.capacity())?;
                    }
                }
            }
            fields.iter().try_fold(bytes, |bytes, (_, child)| {
                bytes.checked_add(space_footprint(child, depth + 1)?)
            })
        }
        Space::Union(members) => {
            // The member's declaration and variant identities share backing.
            // Each payload vector and its nested domains belong to the space.
            members
                .iter()
                .try_fold(array_bytes(members)?, |bytes, (_, payloads)| {
                    payloads.iter().try_fold(
                        bytes.checked_add(array_bytes(payloads)?)?,
                        |bytes, payload| bytes.checked_add(space_footprint(payload, depth + 1)?),
                    )
                })
        }
    }
}

fn boxed_domain_footprint(domain: &Domain, depth: usize) -> Option<usize> {
    std::mem::size_of::<Domain>().checked_add(footprint(domain, depth)?)
}

fn type_footprint(ty: &ValueType) -> Option<usize> {
    match ty {
        ValueType::Boolean
        | ValueType::Integer
        | ValueType::Float(_)
        | ValueType::Text(_)
        | ValueType::Enum(_)
        | ValueType::Composite(_)
        | ValueType::Reference(_)
        | ValueType::Option(_)
        | ValueType::Collection(_)
        | ValueType::Map(_) => Some(0),
        ValueType::Int(interval) => interval
            .lower()
            .copy_footprint()
            .bytes
            .checked_add(interval.upper().copy_footprint().bytes),
        _ => None,
    }
}

fn listed(values: &Vec<Value>) -> Option<usize> {
    values
        .iter()
        .try_fold(array_bytes(values)?, |bytes, value| {
            let payload = match value {
                Value::Boolean(_) | Value::Float(_) | Value::Enum(_) | Value::Reference(_) => 0,
                Value::Integer(value) => value.copy_footprint().bytes,
                _ => return None,
            };
            bytes.checked_add(payload)
        })
}

fn array_bytes<T>(values: &Vec<T>) -> Option<usize> {
    values.capacity().checked_mul(std::mem::size_of::<T>())
}
