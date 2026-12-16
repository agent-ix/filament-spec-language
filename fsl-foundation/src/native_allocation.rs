// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ordinary operation's no-quota native allocation policy.

use filament_exact::{IdentityCopyError, Reservation, ReservationDenied};
use ix_trace_rs::implements;
use std::alloc::Layout;
use std::convert::Infallible;

/// Permit the original native constructor's allocation without a byte quota.
///
/// The owning ordinary operation lends this stateless capability; it grants
/// no numeric allowance and retains no usage. The native constructor still
/// performs its own fallible allocation and returns its original typed error.
/// Existing scalar, live-occurrence, admission and exploration limits retain
/// their own owners and charge schedules.
pub struct NoQuotaReservation;

impl Reservation for NoQuotaReservation {
    #[implements("FR-1040-AC-13", "FR-262-AC-14")]
    fn reserve(&mut self, _bytes: usize) -> Result<(), ReservationDenied> {
        Ok(())
    }
}

/// Ensure room for more entries in an ordinary native buffer.
///
/// Establish the requested layout before attempting the actual allocation.
/// A valid larger layout may be used for amortized growth.
///
/// # Errors
/// Returns the unrepresentable capacity or the original physical request.
#[implements("FR-286-AC-43")]
pub fn try_grow_vec<T>(
    output: &mut Vec<T>,
    additional: usize,
) -> Result<(), IdentityCopyError<Infallible>> {
    let needed = output
        .len()
        .checked_add(additional)
        .ok_or(IdentityCopyError::Capacity {
            requested: usize::MAX,
        })?;
    if needed <= output.capacity() {
        return Ok(());
    }
    let Ok(minimum) = Layout::array::<T>(needed) else {
        return Err(IdentityCopyError::Capacity {
            requested: needed.saturating_mul(std::mem::size_of::<T>()),
        });
    };
    let doubled = output.capacity().saturating_mul(2);
    let (target, layout) = match Layout::array::<T>(doubled) {
        Ok(layout) if doubled > needed => (doubled, layout),
        _ => (needed, minimum),
    };
    if output.try_reserve_exact(target - output.len()).is_err() {
        return Err(IdentityCopyError::Allocation { requested: layout.size() });
    }
    Ok(())
}
