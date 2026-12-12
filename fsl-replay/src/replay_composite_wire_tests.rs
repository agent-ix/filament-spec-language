// SPDX-License-Identifier: AGPL-3.0-or-later
//! Executor accounting and the complete settlement wire row.

use crate::replay_composite::{fixture, int};
use crate::replay_jobs::replay;
use crate::settle::replay_result_function_json;
use crate::ReplayLimits;
use filament_exact::Integer;
use filament_semantic_value::catalog::Category;
use ix_trace_rs::trace;
/// TC-921: after the one input node is admitted, the same
/// accounting entry denies the function's next evaluation charge as an
/// incomplete no-value result with the literal work-unit limit.
#[trace("TC-921")]
#[test]
fn tc_921_an_accounting_stage_limit_stops_execution_without_a_value() {
    let fixture = fixture(
        "function p using v(x: Int[0, 9]): Boolean pure { \
         x < 5 and x >= 0 and x != 8 }",
    );
    let mut wire = fixture.input("p", int(3));
    wire.accounting_limits.work_units = 10_000;
    wire.stage_limits
        .insert("accounting.work_units".to_owned(), 1);
    let request = fsl_replay_certificate_check::request::decoder::decode(
        wire.clone(),
        ReplayLimits::default(),
    )
    .expect("decodes");
    assert_eq!(request.accounting_limits().work_units, 1);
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
    let limit = result
        .limit()
        .expect("evaluation records its denied charge");
    assert_eq!(limit.limit_kind, filament_exact::LimitKind::WorkUnits);
    assert_eq!(limit.limit, 1);
    assert_eq!(limit.consumed, 1);
    assert_eq!(limit.next_charge, Integer::from(1_i64));
    assert_eq!(
        limit.charge_point,
        filament_exact::ChargePoint::OrderingOperands
    );

    let wire: serde_json::Value = serde_json::from_str(
        &replay_result_function_json(&result, None).expect("the incomplete result serializes"),
    )
    .expect("the result is JSON");
    assert_eq!(wire["arm"], "input");
    assert_eq!(wire["category"], "incomplete");
    assert_eq!(wire["value"], serde_json::Value::Null);
    assert_eq!(
        wire["limit"],
        serde_json::json!({
            "kind": "work_units",
            "bound": "1",
            "counter": "2",
            "field": "work_units",
            "setting": "accounting.work_units",
            "consumed": "1",
            "next_charge": "1",
            "charge_point": "ordering.operands"
        })
    );
}
