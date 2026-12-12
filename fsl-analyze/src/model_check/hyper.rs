// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176 and FR-177 native hyper checking with analyzer-owned instance combination.

use std::cell::Cell;
use std::num::NonZeroUsize;

use filament_exact::Cancel;
use fsl_engine_kernel::instance_records::InstanceFold;
use fsl_replay::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay::{Combined, HyperOutcome, InstanceRecordStep, InstanceVerdict};
use ix_trace_rs::implements;

use super::{HyperCheckRequest, ModelCheckRefusal};

/// Decide a hyper item, combining its native instance verdicts in order.
///
/// # Errors
///
/// Returns the native engine's refusal without settling an outcome.
pub fn check_hyper(
    request: HyperCheckRequest<'_>,
    cancel: &Cancel,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    fsl_engine_explicit::model_check::check_hyper(request, cancel, combine_instances)
}

pub(crate) fn check_hyper_capturing_reductions(
    request: HyperCheckRequest<'_>,
    cancel: &Cancel,
    used: &Cell<bool>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    fsl_engine_explicit::model_check::check_hyper_capturing_reductions(
        request,
        cancel,
        used,
        accounting,
        combine_instances,
    )
}

#[implements("FR-176-AC-8", "FR-177-AC-11", "FR-177-AC-12")]
fn combine_instances(
    count: NonZeroUsize,
    next: &mut dyn FnMut() -> Result<
        Option<InstanceVerdict<Option<HyperOutcome>>>,
        ModelCheckRefusal,
    >,
) -> Result<Option<Combined<Option<HyperOutcome>>>, ModelCheckRefusal> {
    let mut fold = InstanceFold::new(count);
    while let Some(verdict) = next()? {
        if fold.push(verdict) == InstanceRecordStep::Stop {
            break;
        }
    }
    Ok(fold.finish().ok())
}
