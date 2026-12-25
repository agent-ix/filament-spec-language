// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fallible growth of an ordinary native buffer.

use alloc::vec::Vec;
use core::alloc::Layout;
use filament_exact::{Needed, PhysicalStop};
use ix_trace_rs::implements;

/// Ensure room for more entries in an ordinary native buffer.
///
/// Establish the requested layout before attempting the actual allocation.
/// A valid larger layout may be used for amortized growth.
///
/// # Errors
/// Returns the unrepresentable capacity or the failed physical request.
#[implements("FR-286-AC-43")]
pub fn try_grow_vec<T>(output: &mut Vec<T>, additional: usize) -> Result<(), PhysicalStop> {
    let needed = output
        .len()
        .checked_add(additional)
        .ok_or(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        })?;
    if needed <= output.capacity() {
        return Ok(());
    }
    let Ok(minimum) = Layout::array::<T>(needed) else {
        return Err(PhysicalStop::Capacity {
            requested: Needed::from_size(
                u128::try_from(needed).unwrap_or(u128::MAX) * size_of::<T>() as u128,
            ),
        });
    };
    let doubled = output.capacity().saturating_mul(2);
    let (target, layout) = match Layout::array::<T>(doubled) {
        Ok(layout) if doubled > needed => (doubled, layout),
        _ => (needed, minimum),
    };
    if output.try_reserve_exact(target - output.len()).is_err() {
        return Err(PhysicalStop::Allocation {
            requested_bytes: layout.size(),
        });
    }
    Ok(())
}
