// SPDX-License-Identifier: AGPL-3.0-or-later
//! Growth of the lists a projection fills, paid before it is allocated.

use std::collections::TryReserveError;

use ix_trace_rs::implements;

/// The entries a list grows by when it first needs room.
const FIRST_ENTRIES: usize = 4;

/// Make room for one more entry of `list`. A full list grows by its own
/// length, so filling it copies each entry a bounded number of times. `admit`
/// receives the bytes of the whole added capacity before any is allocated; a
/// list that has room admits nothing. The inner result is the allocator's.
#[implements("NFR-130-AC-1", "NFR-011-AC-5")]
pub(crate) fn list_room<T, E>(
    list: &mut Vec<T>,
    admit: impl FnOnce(usize) -> Result<(), E>,
) -> Result<Result<(), TryReserveError>, E> {
    if list.len() < list.capacity() {
        return Ok(Ok(()));
    }
    let added = list.len().max(FIRST_ENTRIES);
    admit(added.saturating_mul(std::mem::size_of::<T>()))?;
    Ok(list.try_reserve_exact(added))
}

#[cfg(test)]
mod tests;
