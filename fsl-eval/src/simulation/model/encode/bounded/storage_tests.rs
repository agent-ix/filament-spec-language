// SPDX-License-Identifier: AGPL-3.0-or-later
//! Identity-size limits and cancellation still apply during key construction.

use super::*;
use crate::simulation::model::key_budget::test_route;
use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop};
use ix_trace_rs::trace;

#[trace("FR-226-AC-13")]
#[test]
fn scope_identity_ceiling_is_reported_before_output_growth() {
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 20);
    let scope = Scope::admitted(IdentityLimits { input_bytes: 4 }, &ctx);
    let mut output = Vec::new();
    assert!(matches!(
        scope.append(&mut output, b"0123456789"),
        Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
    ));
}

#[trace("FR-226-AC-13")]
#[test]
fn scope_reports_cancellation_before_output_growth() {
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let bounds = test_route::bounds(cancel);
    let ctx = test_route::context(&bounds, 1 << 20);
    let scope = Scope::admitted(IdentityLimits::default(), &ctx);
    let mut output = Vec::new();
    assert!(matches!(
        scope.append(&mut output, b"x"),
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

#[trace("FR-120-AC-42")]
#[test]
fn decimal_text_obeys_the_identity_ceiling_with_its_offset() {
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 20);
    let scope = Scope::admitted(IdentityLimits { input_bytes: 6 }, &ctx);
    let value = Integer::from(12345_u64);
    assert_eq!(&*scope.decimal(&value, 1).unwrap(), "12345");
    assert!(matches!(
        scope.decimal(&value, 2),
        Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
    ));
}
