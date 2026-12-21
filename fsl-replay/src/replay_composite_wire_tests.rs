// SPDX-License-Identifier: AGPL-3.0-or-later
//! Executor value bounds and the complete settlement wire row.

use crate::replay_composite::{fixture, int};
use crate::replay_jobs::replay;
use crate::settle::replay_result_function_json;
use crate::ReplayLimits;
use filament_semantic_value::catalog::Category;
use filament_exact::Needed;
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopUnit};
use ix_trace_rs::trace;
/// TC-921: after the one input node is admitted, a value stage limit the
/// request names stops the function's evaluation as an incomplete no-value
/// result carrying the stop's cause, bound and setting.
#[trace("TC-921", "FR-263-AC-5")]
#[test]
fn tc_921_an_accounting_stage_limit_stops_execution_without_a_value() {
    let fixture = fixture(
        "function p using v(x: Int[0, 9]): Boolean pure { \
         x < 5 and x >= 0 and x != 8 }",
    );
    let mut wire = fixture.input("p", int(3));
    wire.value_limits.integer_bits = 10_000;
    // The argument 3 fits two bits; the literal 5 does not.
    wire.stage_limits
        .insert("value.integer_bits".to_owned(), 2);
    let request = fsl_replay_certificate_check::request::decoder::decode(
        wire.fixture_copy(),
        ReplayLimits::default(),
    )
    .expect("decodes");
    assert_eq!(request.value_limits().integer_bits, 2);
    let result = replay(wire, ReplayLimits::default()).expect("the request is admitted");

    assert!(
        result.pre_call_limit().is_none(),
        "the integer argument is admitted"
    );
    assert_eq!(result.category(), Category::Incomplete);
    assert!(matches!(
        result.disagreement(),
        Some(fsl_replay_base::result::DisagreementCause::NoValue { .. })
    ));
    let stop = result.stop().expect("evaluation records its stop");
    assert_eq!(stop.cause, StopCause::ValueLimit);
    assert_eq!(stop.setting, Some("value.integer_bits"));
    assert_eq!(stop.bound, Some(2));
    assert_eq!(
        stop.needed,
        Some(StopNeeded {
            amount: Needed::Exact(3),
            unit: StopUnit::Bits,
        })
    );

    let wire_limits = fsl_foundation::identity_text::WireLimits::new(
        crate::test_support::fixture_bounds(),
        crate::test_support::fixture_storage(),
    );
    let wire: serde_json::Value = serde_json::from_str(
        &replay_result_function_json(&result, None, &wire_limits)
            .expect("the incomplete result serializes"),
    )
    .expect("the result is JSON");
    assert_eq!(wire["arm"], "input");
    assert_eq!(wire["category"], "incomplete");
    assert_eq!(wire["value"], serde_json::Value::Null);
    assert_eq!(wire["limit"]["kind"], "value-limit");
    assert_eq!(wire["limit"]["bound"], "2");
    assert_eq!(wire["limit"]["setting"], "value.integer_bits");
    assert_eq!(wire["limit"]["field"], "value.integer_bits");
}
