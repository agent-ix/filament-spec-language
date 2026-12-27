// SPDX-License-Identifier: AGPL-3.0-or-later

use super::package_read_stop_details;
use ix_trace_rs::trace;

#[trace("FR-286-AC-42")]
#[test]
fn a_package_read_stop_retains_only_the_common_stop_and_its_pointer() {
    use fsl_foundation::stop_record::{CallFrame, RoutePosition, StopCause, StopRecord, StopUnit};
    let mut stop = StopRecord::named_limit(
        StopCause::StorageLimit,
        fsl_foundation::Setting::I2ReadStorageBytes.name(),
        10,
        11,
        StopUnit::Bytes,
    )
    .expect("a configured package read limit");
    stop.call_stack.push(CallFrame {
        callee: "read".to_owned(),
        location: None,
    });
    stop.position = Some(RoutePosition {
        kind: "step",
        index: 1,
    });
    stop.steps = Some(2);
    let details = package_read_stop_details(&stop, Some("/values/0"));
    assert_eq!(details.len(), 1);
    assert_eq!(
        details["stop"],
        serde_json::json!({
            "cause": "storage-limit", "setting": "i2.read_storage_bytes", "bound": "10",
            "needed": {"kind": "exact", "amount": "11", "unit": "bytes"},
            "location": "/values/0", "call_stack": [{"callee": "read", "location": null}],
            "position": {"kind": "step", "index": "1"}, "steps": "2"
        })
    );
}
