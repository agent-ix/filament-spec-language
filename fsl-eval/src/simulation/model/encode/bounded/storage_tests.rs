// SPDX-License-Identifier: AGPL-3.0-or-later
//! Builder reservation of the bounded scope: growth is reserved before the
//! buffer grows, a refusal names the real stop, and the reservation ends with
//! the scope.

use super::*;
use crate::simulation::model::key_budget::test_route;
use filament_exact::{Cancel, CancelCause, PhysicalStop, Stop};
use ix_trace_rs::trace;

#[trace("FR-226-AC-13")]
#[test]
fn scope_output_reserves_its_growth_and_releases_it_with_the_scope() {
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 20);
    {
        let scope = Scope::admitted(IdentityLimits::default(), &ctx);
        let mut output = Vec::new();
        scope.append(&mut output, b"0123456789").unwrap();
        assert_eq!(output, b"0123456789");
        assert!(
            ctx.builder().live() >= 10,
            "the buffer's bytes are reserved"
        );
    }
    assert_eq!(ctx.builder().live(), 0);
}

#[trace("FR-226-AC-13")]
#[test]
fn scope_output_stops_on_the_builder_bound_before_growing() {
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 4);
    let scope = Scope::admitted(IdentityLimits::default(), &ctx);
    let mut output = Vec::new();
    let result = scope.append(&mut output, b"0123456789");
    assert!(matches!(
        result,
        Err(ModelKeyError::Stopped(record))
            if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
    ));
    assert_eq!(output.capacity(), 0, "the refused growth allocated nothing");
}

#[trace("FR-226-AC-13")]
#[test]
fn scope_output_holds_zero_data_for_free() {
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 0);
    let scope = Scope::admitted(IdentityLimits::default(), &ctx);
    let mut output = Vec::new();
    scope.append(&mut output, b"").unwrap();
    assert_eq!(ctx.builder().live(), 0);
}

#[trace("FR-226-AC-13")]
#[test]
fn scope_identity_ceiling_is_reported_before_any_reservation() {
    let bounds = test_route::bounds(Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 20);
    let scope = Scope::admitted(IdentityLimits { input_bytes: 4 }, &ctx);
    let mut output = Vec::new();
    assert!(matches!(
        scope.append(&mut output, b"0123456789"),
        Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
    ));
    assert_eq!(ctx.builder().live(), 0);
}

#[trace("FR-226-AC-13")]
#[test]
fn scope_reports_cancellation_before_reserving() {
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
    assert_eq!(ctx.builder().live(), 0);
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
