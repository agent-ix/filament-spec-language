// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only allocator observation at the ordinary history-update reservation.

use std::cell::Cell;

use filament_exact::{Reservation, ReservationDenied};
use fsl_foundation::native_allocation::NoQuotaReservation;

thread_local! {
    static ACTIVE: Cell<Option<fn(usize)>> = const { Cell::new(None) };
}

/// Observe the native allocation requests made by history updates during
/// `run` on this thread. The probe runs after the ordinary reservation and
/// immediately before the physical allocation.
pub fn with_history_update_allocation_probe<R>(probe: fn(usize), run: impl FnOnce() -> R) -> R {
    struct Restore(Option<fn(usize)>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.set(self.0);
        }
    }

    let _restore = Restore(ACTIVE.replace(Some(probe)));
    run()
}

pub(super) struct Probe(fn(usize));

impl Reservation for Probe {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        NoQuotaReservation.reserve(bytes)?;
        (self.0)(bytes);
        Ok(())
    }
}

pub(super) fn reservation() -> Option<Probe> {
    ACTIVE.get().map(Probe)
}
