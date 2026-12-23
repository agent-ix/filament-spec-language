// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test support: a check's storage owner is the byte bound of its allocations.

use super::{Error, ProbabilityCheck};
use fsl_foundation::stop_record::{StopCause, StopRecord};

/// Hold all but `headroom` free bytes of the check's storage owner.
pub(super) fn leave(check: &ProbabilityCheck<'_>, headroom: u64) -> filament_exact::StorageLease {
    let owner = check.storage();
    owner
        .reserve(owner.bound() - owner.live() - headroom)
        .expect("the fill fits the owner")
}

/// The stop record of a request the check's storage owner refused.
pub(super) fn stop<T>(check: &ProbabilityCheck<'_>, result: Result<T, Error>) -> Box<StopRecord> {
    let Err(Error::Stopped(record)) = result else {
        panic!("the owner byte bound stops the request");
    };
    assert_eq!(record.cause, StopCause::StorageLimit);
    assert_eq!(record.setting, Some("exact_prob.storage_bytes"));
    assert_eq!(record.bound, Some(check.storage().bound()));
    record
}

/// The exact total a refused request needed.
pub(super) fn needed(record: &StopRecord) -> Option<u64> {
    match record.needed?.amount {
        filament_exact::Needed::Exact(bytes) => Some(bytes),
        _ => None,
    }
}
