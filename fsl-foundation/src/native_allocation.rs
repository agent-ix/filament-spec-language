// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ordinary operation's no-quota native allocation policy.

use filament_exact::{Reservation, ReservationDenied};

/// Permit the original native constructor's allocation without a byte quota.
///
/// The owning ordinary operation lends this stateless capability; it grants
/// no numeric allowance and retains no usage. The native constructor still
/// performs its own fallible allocation and returns its original typed error.
/// Existing scalar, live-occurrence, admission and exploration limits retain
/// their own owners and charge schedules.
pub struct NoQuotaReservation;

impl Reservation for NoQuotaReservation {
    fn reserve(&mut self, _bytes: usize) -> Result<(), ReservationDenied> {
        Ok(())
    }
}
