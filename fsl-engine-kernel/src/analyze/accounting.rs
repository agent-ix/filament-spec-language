// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capture native item accounting from original reports before output projection.

use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay_base::result::terminal_data::ModelCheckLimit;
use ix_trace_rs::implements;

/// Apply a fallible change to an accounting record while preserving its first error.
pub fn update(
    accounting: &mut Result<ItemAccounting, AccountingError>,
    apply: impl FnOnce(&mut ItemAccounting) -> Result<(), AccountingError>,
) {
    if let Ok(record) = accounting {
        if let Err(error) = apply(record) {
            *accounting = Err(error);
        }
    }
}

#[implements("FR-621-AC-37")]
/// Record a bounded stop and mark its setting as reached when it was reported.
pub fn reached(
    accounting: &mut ItemAccounting,
    reached: Option<StopRecord>,
) -> Result<(), AccountingError> {
    if let Some(reached) = reached {
        // Accounting names a limit by its short name, not its setting; a stop
        // at no run limit has no accounting row.
        let limit = reached
            .setting
            .and_then(ModelCheckLimit::from_setting_name);
        if let (Some(limit), Some(bound)) = (limit, reached.bound) {
            accounting.set_limit(limit.as_str(), bound)?;
            accounting.mark_reached(limit.as_str())?;
        }
    }
    Ok(())
}

#[implements("FR-621-AC-37")]
/// Record the three certificate-check limits used by the zone checker.
pub fn zone_checker(
    accounting: &mut ItemAccounting,
    limits: fsl_replay_base::limits::CertificateCheckLimits,
) -> Result<(), AccountingError> {
    for (name, value) in [
        ("max_certificate_edges", limits.max_certificate_edges),
        ("max_certificate_bytes", limits.max_certificate_bytes),
        ("max_check_work", limits.max_check_work),
    ] {
        accounting.set_limit(name, value)?;
    }
    Ok(())
}

#[implements("FR-621-AC-37")]
/// Record a typed stop's named bound, if it has one.
pub fn incomplete_stop(
    accounting: &mut ItemAccounting,
    stop: &StopRecord,
) -> Result<(), AccountingError> {
    reached(accounting, Some(stop.clone()))
}
