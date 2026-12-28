// SPDX-License-Identifier: AGPL-3.0-or-later
//! Charge shared Program allocations before growing their backing storage.

use filament_exact::{Bounds, Needed, PhysicalStop, Stop, StorageBudget, StorageLease};

fn capacity() -> Stop {
    Stop::Physical(PhysicalStop::Capacity {
        requested: Needed::Unrepresentable,
    })
}

fn bytes<T>(count: usize) -> Result<usize, Stop> {
    count
        .checked_mul(std::mem::size_of::<T>())
        .ok_or_else(capacity)
}

/// Reserve enough space for additional ordered entries, covering both buffers
/// during a reallocation and retiring the previous allocation afterward.
pub(crate) fn reserve<T>(
    items: &mut Vec<T>,
    additional: usize,
    held: &mut StorageLease,
    storage: &StorageBudget,
) -> Result<(), Stop> {
    let required = items.len().checked_add(additional).ok_or_else(capacity)?;
    let previous = items.capacity();
    if required <= previous {
        return Ok(());
    }
    let count = previous.saturating_mul(2).max(4).max(required);
    let requested = bytes::<T>(count)?;
    let next = storage.reserve(u64::try_from(requested).map_err(|_| capacity())?)?;
    items.try_reserve_exact(count - items.len()).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: requested,
        })
    })?;
    held.merge(next).expect("one Program storage owner");
    held.resize(held.bytes() - u64::try_from(bytes::<T>(previous)?).map_err(|_| capacity())?)?;
    Ok(())
}

pub(crate) fn push<T>(
    items: &mut Vec<T>,
    value: T,
    held: &mut StorageLease,
    storage: &StorageBudget,
) -> Result<(), Stop> {
    reserve(items, 1, held, storage)?;
    items.push(value);
    Ok(())
}

pub(super) fn marks(
    count: usize,
    bounds: &Bounds,
    held: &mut StorageLease,
    storage: &StorageBudget,
) -> Result<Vec<bool>, Stop> {
    let mut marks = Vec::new();
    reserve(&mut marks, count, held, storage)?;
    for _ in 0..count {
        bounds.poll()?;
        marks.push(false);
    }
    Ok(marks)
}

/// Move the completed arena entries while charging the overlap with the draft.
pub(super) fn seal<T>(
    draft: Vec<Option<T>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<(Box<[T]>, StorageLease)>, Stop> {
    let count = draft.len();
    let requested = bytes::<T>(count)?;
    let lease = storage.reserve(u64::try_from(requested).map_err(|_| capacity())?)?;
    let mut entries = Vec::new();
    entries.try_reserve_exact(count).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: requested,
        })
    })?;
    for entry in draft {
        bounds.poll()?;
        let Some(entry) = entry else {
            return Ok(None);
        };
        entries.push(entry);
    }
    Ok(Some((entries.into_boxed_slice(), lease)))
}

/// Retain exactly the checked entries of a fixed instruction operand list.
pub(crate) fn boxed<T>(
    values: impl ExactSizeIterator<Item = T>,
    held: &mut StorageLease,
    storage: &StorageBudget,
) -> Result<Box<[T]>, Stop> {
    let count = values.len();
    let requested = bytes::<T>(count)?;
    let lease = storage.reserve(u64::try_from(requested).map_err(|_| capacity())?)?;
    let mut boxed = Vec::new();
    boxed.try_reserve_exact(count).map_err(|_| {
        Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: requested,
        })
    })?;
    boxed.extend(values);
    held.merge(lease).expect("one Program storage owner");
    Ok(boxed.into_boxed_slice())
}
