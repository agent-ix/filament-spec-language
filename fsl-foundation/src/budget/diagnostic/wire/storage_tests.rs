// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original public native request transport. Supplied records are not an
//! allocator injection, native H production or whole consumer acceptance claim.

use alloc::format;
use filament_semantic_value::declaration::{StorageRequest, StorageUnit};
use ix_trace_rs::trace;
use serde_json::json;

use super::DiagnosticCause;
use crate::budget::{DiagnosticGrant, DiagnosticStop};

fn grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: 0,
        scalar_limits: filament_exact::ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
            projection_bytes: 0,
        },
        max_candidates: 0,
    }
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
#[test]
fn native_request_units_and_capacity_reason_survive_shared_carrier_and_wire() {
    for (unit, name) in [
        (StorageUnit::Bytes, "bytes"),
        (StorageUnit::AdditionalElements, "additional-elements"),
    ] {
        for amount in [0, 1, 17, usize::MAX] {
            let request = StorageRequest::new(amount, unit);
            for capacity in [false, true] {
                let projected = if capacity {
                    DiagnosticCause::<()>::from_native(
                        DiagnosticStop::StorageCapacity(request),
                        None,
                        &grant(),
                    )
                } else {
                    DiagnosticCause::<()>::from_native(
                        DiagnosticStop::StorageAllocation(request),
                        None,
                        &grant(),
                    )
                };
                let projected = projected.expect(
                    "original native request needs no payload rendering to construct cause",
                );
                assert!(
                    matches!(
                        (capacity, projected.native_stop()),
                        (true, Some(DiagnosticStop::StorageCapacity(found))) if *found == request
                    ) || matches!(
                        (capacity, projected.native_stop()),
                        (false, Some(DiagnosticStop::StorageAllocation(found))) if *found == request
                    )
                );
                assert!(projected.is_fixed_storage());
                let (cause, field) = if capacity {
                    ("reservation-size-overflow", "upstream")
                } else {
                    ("allocation-failed", "requested")
                };
                assert_eq!(
                    projected.catalog_pair(),
                    Some(("resource_exhausted", cause))
                );
                assert!(projected.catalog_detail_is_text(field));
                assert!(!projected.catalog_detail_is_text("site"));
                let wire =
                    serde_json::to_value(&projected).expect("borrowed original native fields");
                assert_eq!(wire["type"], "native-stopped");
                assert_eq!(wire["outcome"], "stopped");
                assert_eq!(wire["diagnostic"]["cause"], cause);
                assert_eq!(
                    wire["diagnostic"]["detail"][field],
                    format!("{name}:{amount}")
                );
                assert_eq!(wire["diagnostic"]["detail"].as_object().unwrap().len(), 1);
                let read: DiagnosticCause<()> = serde_json::from_value(wire.clone())
                    .expect("strict shared reader accepts original unit without byte conversion");
                assert!(
                    read.native_stop().is_none(),
                    "read does not fabricate a native cause"
                );
                assert_eq!(serde_json::to_value(read).unwrap(), wire);
            }
        }
    }
}

#[trace("FSpec-FR-331-AC-80")]
#[test]
fn native_storage_wire_rejects_unknown_units_and_noncanonical_amounts() {
    for amount in [
        "bytes:",
        "bytes:-1",
        "bytes:+1",
        "bytes:00",
        "bytes:01",
        "bytes:1.0",
        "bytes: 1",
        "bytes:1:2",
        "bytes:١",
        "Bytes:1",
        "elements:1",
        "additional-elements:01",
        "additional-elements:-1",
        "additional-elements:",
    ] {
        for (cause, field) in [
            ("allocation-failed", "requested"),
            ("reservation-size-overflow", "upstream"),
        ] {
            let mut detail = serde_json::Map::new();
            detail.insert(field.into(), json!(amount));
            let wire = json!({
                "type":"native-stopped", "outcome":"stopped",
                "diagnostic":{"code":"resource_exhausted", "cause":cause, "detail":detail}
            });
            assert!(
                serde_json::from_value::<DiagnosticCause<()>>(wire).is_err(),
                "{cause}: {amount}"
            );
        }
    }
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
#[test]
fn known_byte_allocation_and_unmeasured_size_overflow_keep_original_legacy_paths() {
    let allocated = DiagnosticCause::<()>::from_native(
        DiagnosticStop::Allocation { requested: 257 },
        None,
        &grant(),
    )
    .unwrap();
    let wire = serde_json::to_value(&allocated).unwrap();
    assert_eq!(wire["diagnostic"]["detail"], json!({"requested":"257"}));
    let read: DiagnosticCause<()> = serde_json::from_value(wire.clone()).unwrap();
    assert_eq!(serde_json::to_value(read).unwrap(), wire);

    let overflow =
        DiagnosticCause::<()>::from_native(DiagnosticStop::SizeOverflow, None, &grant()).unwrap();
    let wire = serde_json::to_value(&overflow).unwrap();
    assert!(wire["diagnostic"].get("detail").is_none());
    let read: DiagnosticCause<()> = serde_json::from_value(wire.clone()).unwrap();
    assert_eq!(serde_json::to_value(read).unwrap(), wire);
}

/// Supplied original native errors, not a claim that this control executes a
/// formed-unit seed or observes an allocator denial inside the SDK.
#[trace("FR-226-AC-13", "FSpec-FR-331-AC-80")]
#[test]
fn native_identity_copy_keeps_original_record_and_byte_capacity_sentinel() {
    let originals: [filament_exact::IdentityCopyError<std::convert::Infallible>; 3] = [
        filament_exact::IdentityCopyError::Allocation { requested: 20 },
        filament_exact::IdentityCopyError::Capacity { requested: 24 },
        filament_exact::IdentityCopyError::Capacity {
            requested: usize::MAX,
        },
    ];
    for original in originals {
        let (cause, field, amount, allocation, original) = match original {
            filament_exact::IdentityCopyError::Policy(never) => match never {},
            filament_exact::IdentityCopyError::Allocation { requested } => {
                (
                    "allocation-failed",
                    "requested",
                    requested,
                    true,
                    filament_exact::IdentityCopyError::Allocation { requested },
                )
            }
            filament_exact::IdentityCopyError::Capacity { requested } => {
                (
                    "reservation-size-overflow",
                    "upstream",
                    requested,
                    false,
                    filament_exact::IdentityCopyError::Capacity { requested },
                )
            }
        };
        let stop = DiagnosticStop::IdentityCopy(original);
        let projected = DiagnosticCause::<()>::from_native(stop, None, &grant()).unwrap();
        assert!(
            matches!(
                projected.native_stop(),
                Some(DiagnosticStop::IdentityCopy(
                    filament_exact::IdentityCopyError::Allocation { requested }
                )) if allocation && *requested == amount
            ) || matches!(
                projected.native_stop(),
                Some(DiagnosticStop::IdentityCopy(
                    filament_exact::IdentityCopyError::Capacity { requested }
                )) if !allocation && *requested == amount
            )
        );
        assert!(projected.is_fixed_storage());
        assert!(projected.catalog_detail_is_text(field));
        let wire = serde_json::to_value(&projected).unwrap();
        assert_eq!(wire["diagnostic"]["cause"], cause);
        assert_eq!(
            wire["diagnostic"]["detail"][field],
            format!("bytes:{amount}")
        );
        assert_eq!(wire["diagnostic"]["detail"].as_object().unwrap().len(), 1);
        let read: DiagnosticCause<()> = serde_json::from_value(wire.clone()).unwrap();
        assert_eq!(serde_json::to_value(read).unwrap(), wire);
    }
}
