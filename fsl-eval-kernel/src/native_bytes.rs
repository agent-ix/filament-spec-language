// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded ownership of native byte results.

use filament_eval::bytes::{concat, ConcatFailure};
use filament_exact::{Bounds, LimitKind, Needed, PhysicalStop, Stop, StorageBudget, Value};
use ix_trace_rs::implements;

/// Join the original octets under the caller's value and temporary storage limits.
#[implements("FSpec-FR-322-AC-103", "FSpec-FR-840-AC-6")]
pub fn concat_bounded(
    left: &[u8],
    right: &[u8],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Value, Stop> {
    let capacity = || {
        Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        })
    };
    bounds.poll()?;
    let length = left.len().checked_add(right.len()).ok_or_else(capacity)?;
    let bytes = u64::try_from(length).map_err(|_| capacity())?;
    bounds.check(LimitKind::TextInputBytes, bytes)?;
    bounds.check(LimitKind::ValueOccurrences, 1)?;
    let _temporary = storage.reserve(bytes)?;
    let joined = concat(left, right).map_err(|error| match error {
        ConcatFailure::LengthOverflow => capacity(),
        ConcatFailure::AllocationFailed => Stop::Physical(PhysicalStop::Allocation {
            requested_bytes: length,
        }),
    })?;
    Value::bytes(&joined, bounds, storage)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, StorageClass, ValueLimits};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FSpec-FR-322-AC-103", "FSpec-FR-840-AC-6")]
    fn bounded_concat_keeps_order_and_checks_length_before_storage() {
        let bounds = Bounds::new(
            ValueLimits {
                integer_bits: 64,
                decimal_digits: 64,
                scale_expansion: 64,
                text_input_bytes: 3,
                text_scalars: 3,
                normalized_scalars: 3,
                unit_edges: 1,
                value_occurrences: 1,
            },
            Cancel::default(),
        );
        let room = StorageBudget::new(StorageClass::Workspace, 1024);
        let joined = concat_bounded(&[0x00, 0x80], &[0xff], &bounds, &room).unwrap();
        assert!(matches!(joined, Value::Bytes(bytes) if bytes.as_slice() == [0x00, 0x80, 0xff]));

        let no_storage = StorageBudget::new(StorageClass::Workspace, 0);
        assert!(matches!(
            concat_bounded(&[0; 2], &[0xff; 2], &bounds, &no_storage),
            Err(Stop::ValueLimit {
                limit: LimitKind::TextInputBytes,
                bound: 3,
                needed: Needed::Exact(4)
            })
        ));
        assert!(matches!(
            concat_bounded(&[0x00], &[0xff], &bounds, &no_storage),
            Err(Stop::Physical(PhysicalStop::WorkspaceLimit { .. }))
        ));
    }
}
