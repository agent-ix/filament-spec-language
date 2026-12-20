// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's byte owner: retained and working bytes reserved against
//! `storage.checker_bytes` before they grow.
//!
//! One checking stage keeps one lease. Each growth is reserved as its own
//! lease first and merged into the kept lease only after the allocation it
//! covers has succeeded, so a refused allocation or a cancellation observed
//! in between releases it again. Dropping the owner releases everything it
//! kept, on success, failure and cancellation alike.

use core::cell::RefCell;

use filament_exact::{length_amount, StorageBudget, StorageClass, StorageLease};
use fsl_foundation::exec::{Exec, StorageOwner};
use fsl_foundation::stop_record::{NotAStop, StopRecord};
use fsl_foundation::Setting;
use ix_trace_rs::implements;

/// The mandatory checker storage owner with a live bound of `bound` bytes.
#[must_use]
pub fn checker_storage(bound: u64) -> StorageOwner {
    StorageOwner::new(
        StorageBudget::new(StorageClass::Retained, bound),
        Setting::StorageCheckerBytes.name(),
    )
}

/// The value bounds of a checker route's context over the caller's `cancel`.
/// The checker polls their cancellation and reserves on the context's storage
/// owner; it builds no value under them, so they impose no value limit.
#[must_use]
pub fn checker_bounds(cancel: &filament_exact::Cancel) -> filament_exact::Bounds {
    filament_exact::Bounds::new(
        fsl_semantics::value::limits::VALUE_LIMITS_UNLIMITED,
        cancel.clone(),
    )
}

/// Why the checker's byte owner refused a growth.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum BytesRefusal {
    /// A storage-limit, deadline or cancel stop at the route's context.
    Stopped(Box<StopRecord>),
    /// The kernel refused for a reason that is not a bound stop, which a
    /// byte reservation never does.
    NotAStop,
}

impl From<Box<StopRecord>> for BytesRefusal {
    fn from(record: Box<StopRecord>) -> Self {
        Self::Stopped(record)
    }
}

/// Live bytes one checking stage holds against its route's storage owner.
pub(crate) struct CheckerBytes<'e> {
    exec: &'e Exec<'e>,
    kept: RefCell<StorageLease>,
}

/// Bytes reserved for one growth that is not yet kept. Dropping it releases
/// the bytes, which rolls the growth back.
#[must_use]
pub(crate) struct Growth<'b, 'e> {
    owner: &'b CheckerBytes<'e>,
    lease: StorageLease,
}

impl<'e> CheckerBytes<'e> {
    /// Start an empty holding against the route's storage owner.
    pub(crate) fn new(exec: &'e Exec<'e>) -> Result<Self, BytesRefusal> {
        let kept = exec
            .storage()
            .budget()
            .reserve(0)
            .map_err(|stop| refusal(exec, stop))?;
        Ok(Self {
            exec,
            kept: RefCell::new(kept),
        })
    }

    /// Bytes this stage keeps.
    pub(crate) fn kept(&self) -> u64 {
        self.kept.borrow().bytes()
    }

    /// Reserve `bytes` before the growth they cover.
    ///
    /// # Errors
    /// A cancellation observed first, or a `storage-limit` stop whose `needed`
    /// is the owner's live total plus `bytes`. Nothing is reserved on error.
    #[implements("FR-255-AC-74", "NFR-130-AC-1")]
    pub(crate) fn reserve(&self, bytes: usize) -> Result<Growth<'_, 'e>, BytesRefusal> {
        self.exec.poll()?;
        let lease = self
            .exec
            .storage()
            .budget()
            .reserve(length_amount(bytes))
            .map_err(|stop| refusal(self.exec, stop))?;
        Ok(Growth { owner: self, lease })
    }

    /// Reserve and keep `bytes` for data that is already in place.
    ///
    /// # Errors
    /// As [`Self::reserve`] and [`Growth::keep`].
    #[implements("FR-255-AC-74", "NFR-130-AC-1")]
    pub(crate) fn retain(&self, bytes: usize) -> Result<(), BytesRefusal> {
        self.reserve(bytes)?.keep()
    }
}

impl Growth<'_, '_> {
    /// Keep the reserved bytes once the growth they cover is in place.
    ///
    /// # Errors
    /// A cancellation observed before keeping; the bytes are released.
    #[implements("FR-255-AC-74")]
    pub(crate) fn keep(self) -> Result<(), BytesRefusal> {
        self.owner.exec.poll()?;
        // Both leases belong to one owner whose live total, their sum
        // included, never exceeds its u64 bound.
        self.owner
            .kept
            .borrow_mut()
            .merge(self.lease)
            .expect("leases of one owner merge");
        Ok(())
    }
}

fn refusal(exec: &Exec<'_>, stop: filament_exact::Stop) -> BytesRefusal {
    match exec.stop_record(stop) {
        Ok(record) => BytesRefusal::Stopped(record),
        Err(NotAStop(_)) => BytesRefusal::NotAStop,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Bounds, Cancel, CancelCause, Needed, ValueLimits};
    use fsl_foundation::stop_record::{StopCause, StopNeeded, StopUnit};
    use ix_trace_rs::trace;

    fn bounds(cancel: Cancel) -> Bounds {
        Bounds::new(
            ValueLimits {
                integer_bits: 4096,
                decimal_digits: 1000,
                scale_expansion: 1000,
                text_input_bytes: 1000,
                text_scalars: 1000,
                normalized_scalars: 1000,
                unit_edges: 100,
                value_occurrences: 1000,
            },
            cancel,
        )
    }

    fn storage_stop(refusal: BytesRefusal) -> Box<StopRecord> {
        match refusal {
            BytesRefusal::Stopped(record) => record,
            BytesRefusal::NotAStop => panic!("not a storage stop"),
        }
    }

    fn expect_limit(refusal: BytesRefusal, bound: u64, needed: u64) {
        let record = storage_stop(refusal);
        assert_eq!(record.cause, StopCause::StorageLimit);
        assert_eq!(record.setting, Some("storage.checker_bytes"));
        assert_eq!(record.bound, Some(bound));
        assert_eq!(
            record.needed,
            Some(StopNeeded {
                amount: Needed::Exact(needed),
                unit: StopUnit::Bytes,
            })
        );
    }

    #[trace("TC-3312", "FR-255-AC-74", "NFR-130-AC-1")]
    #[test]
    fn a_large_leaf_fits_exactly_at_the_bound_and_one_byte_more_stops() {
        let bounds = bounds(Cancel::new());
        let storage = checker_storage(4096);
        let exec = Exec::route_root(&bounds, storage.clone());
        let bytes = CheckerBytes::new(&exec).expect("empty holding");
        bytes.retain(4096).expect("exactly the bound");
        assert_eq!(bytes.kept(), 4096);
        drop(bytes);
        assert_eq!(storage.budget().live(), 0);

        let bytes = CheckerBytes::new(&exec).expect("empty holding");
        expect_limit(bytes.retain(4097).expect_err("one byte over"), 4096, 4097);
        assert_eq!(bytes.kept(), 0);
        assert_eq!(storage.budget().live(), 0);
    }

    #[trace("TC-3312", "FR-255-AC-74", "NFR-130-AC-1")]
    #[test]
    fn a_deep_pending_list_stops_at_the_first_entry_past_the_bound() {
        const ENTRY: usize = 24;
        let bounds = bounds(Cancel::new());
        let storage = checker_storage(10 * 24);
        let exec = Exec::route_root(&bounds, storage.clone());
        let bytes = CheckerBytes::new(&exec).expect("empty holding");
        let mut pending: Vec<u64> = Vec::new();
        let refusal = loop {
            let growth = match bytes.reserve(ENTRY) {
                Ok(growth) => growth,
                Err(refusal) => break refusal,
            };
            pending.push(0);
            growth.keep().expect("kept");
        };
        assert_eq!(pending.len(), 10);
        expect_limit(refusal, 240, 264);
        assert_eq!(bytes.kept(), 240);
        drop(bytes);
        assert_eq!(storage.budget().live(), 0);
    }

    #[trace("TC-3312", "FR-255-AC-74", "NFR-130-AC-1")]
    #[test]
    fn released_bytes_are_reused_by_the_next_stage() {
        let bounds = bounds(Cancel::new());
        let storage = checker_storage(100);
        let exec = Exec::route_root(&bounds, storage.clone());
        for _ in 0..3 {
            let bytes = CheckerBytes::new(&exec).expect("empty holding");
            bytes.retain(60).expect("first");
            bytes.retain(40).expect("to the bound");
            expect_limit(bytes.retain(1).expect_err("full"), 100, 101);
            assert_eq!(storage.budget().live(), 100);
        }
        assert_eq!(storage.budget().live(), 0);
    }

    #[trace("TC-3312", "FR-255-AC-74", "NFR-130-AC-4")]
    #[test]
    fn an_unkept_growth_rolls_back_after_a_refused_allocation() {
        let bounds = bounds(Cancel::new());
        let storage = checker_storage(64);
        let exec = Exec::route_root(&bounds, storage.clone());
        let bytes = CheckerBytes::new(&exec).expect("empty holding");
        bytes.retain(16).expect("kept");
        let growth = bytes.reserve(48).expect("reserved");
        assert_eq!(storage.budget().live(), 64);
        drop(growth);
        assert_eq!(bytes.kept(), 16);
        assert_eq!(storage.budget().live(), 16);
        bytes
            .retain(48)
            .expect("the rolled-back bytes are free again");
    }

    #[trace("TC-3312", "FR-255-AC-74")]
    #[test]
    fn cancellation_rolls_back_the_pending_growth_and_reserves_nothing_more() {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let bounds = bounds(cancel.clone());
            let storage = checker_storage(64);
            let exec = Exec::route_root(&bounds, storage.clone());
            let bytes = CheckerBytes::new(&exec).expect("empty holding");
            bytes.retain(8).expect("kept");
            let growth = bytes.reserve(8).expect("reserved");
            cancel.cancel(cause);
            let record = storage_stop(growth.keep().expect_err("cancelled"));
            assert_eq!(record.cause, StopCause::from(cause));
            assert_eq!(bytes.kept(), 8);
            assert_eq!(storage.budget().live(), 8);
            let record = storage_stop(bytes.reserve(1).err().expect("still cancelled"));
            assert_eq!(record.cause, StopCause::from(cause));
            assert_eq!(storage.budget().live(), 8);
            drop(bytes);
            assert_eq!(storage.budget().live(), 0);
        }
    }

    #[trace("TC-3312", "FR-255-AC-74")]
    #[test]
    fn a_zero_bound_stops_at_the_first_positive_reservation() {
        let bounds = bounds(Cancel::new());
        let exec = Exec::route_root(&bounds, checker_storage(0));
        let bytes = CheckerBytes::new(&exec).expect("an empty holding fits");
        bytes.retain(0).expect("nothing to keep");
        expect_limit(bytes.retain(1).expect_err("positive"), 0, 1);
    }
}
