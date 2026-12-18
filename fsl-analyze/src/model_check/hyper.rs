// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-176 and FR-177 native hyper checking with analyzer-owned instance combination.

use std::cell::Cell;
use std::num::NonZeroUsize;

use filament_exact::Cancel;
use filament_semantic_value::identity_limits::IdentityLimits;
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
    fsl_engine_explicit::model_check::check_hyper(
        request,
        cancel,
        combine_instances,
        encode_product_key,
    )
}

/// Decide a hyper item under the caller's shared W/S admission owner.
#[implements("FR-255-AC-43")]
pub fn check_hyper_with_owner(
    request: HyperCheckRequest<'_>,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    accounting: &mut Result<ItemAccounting, AccountingError>,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    fsl_engine_explicit::model_check::check_hyper_capturing_reductions(
        request,
        cancel,
        output_owner,
        &Cell::new(false),
        accounting,
        combine_instances,
        encode_product_key,
    )
}

pub(crate) fn check_hyper_capturing_reductions(
    request: HyperCheckRequest<'_>,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    used: &Cell<bool>,
    accounting: &mut Result<ItemAccounting, AccountingError>,
) -> Result<HyperOutcome, ModelCheckRefusal> {
    fsl_engine_explicit::model_check::check_hyper_capturing_reductions(
        request,
        cancel,
        output_owner,
        used,
        accounting,
        combine_instances,
        encode_product_key,
    )
}

#[implements("FR-255-AC-1")]
fn encode_product_key(
    key: &fsl_eval::hyper::HyperKey,
    identity: IdentityLimits,
) -> Result<fsl_replay::ProductStateKey, ModelCheckRefusal> {
    fsl_replay::product_state_key(key, identity).map_err(|refusal| match refusal {
        fsl_replay::ProductClosureRefusal::Identity(error) => ModelCheckRefusal::Encoding(error),
        _ => fsl_engine_kernel::model_check::refusal::fault("hyper-product-certificate-key"),
    })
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
