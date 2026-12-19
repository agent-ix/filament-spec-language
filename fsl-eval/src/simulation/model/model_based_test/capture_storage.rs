// SPDX-License-Identifier: AGPL-3.0-or-later
//! Capture-position metadata admitted on the letter reader's original meter.

use crate::temporal::LetterStop;
use filament_exact::{Charge, ChargePoint, Integer, Meter, Value};
use filament_semantic_value::catalog::InternalFault;
use ix_trace_rs::implements;

fn size_failure() -> LetterStop {
    LetterStop::Fault(InternalFault::new(
        "model-based-test",
        "capture-storage-size-fits",
    ))
}

/// Find the actual activation identity, charging each inspected position.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub(super) fn find_capture(
    values: &[(u64, Vec<Value>)],
    position: u64,
    meter: &mut Meter,
) -> Result<Result<usize, usize>, LetterStop> {
    let mut lower = 0;
    let mut upper = values.len();
    while lower < upper {
        meter.charge(Charge::new(ChargePoint::ModelCandidate))?;
        let middle = lower + (upper - lower) / 2;
        match values[middle].0.cmp(&position) {
            std::cmp::Ordering::Equal => return Ok(Ok(middle)),
            std::cmp::Ordering::Less => lower = middle + 1,
            std::cmp::Ordering::Greater => upper = middle,
        }
    }
    Ok(Err(lower))
}

/// Retain an original fixed capture vector under its actual activation key.
/// The native value owner has already admitted `captured`; this admits only
/// this reader's new position slots, growth and movement before retaining it.
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub(super) fn retain_capture(
    values: &mut Vec<(u64, Vec<Value>)>,
    position: u64,
    captured: Vec<Value>,
    meter: &mut Meter,
) -> Result<(), LetterStop> {
    let insert = match find_capture(values, position, meter)? {
        Ok(index) => {
            values[index].1 = captured;
            return Ok(());
        }
        Err(insert) => insert,
    };
    let needed = values.len().checked_add(1).ok_or_else(size_failure)?;
    if needed > values.capacity() {
        let bytes = needed
            .checked_mul(std::mem::size_of::<(u64, Vec<Value>)>())
            .ok_or_else(size_failure)?;
        let Ok(admitted_bytes) = u64::try_from(bytes) else {
            return Err(size_failure());
        };
        meter.charge(
            Charge::new(ChargePoint::ModelCandidate)
                .work(Integer::zero())
                .results(admitted_bytes),
        )?;
        if values.try_reserve_exact(1).is_err() {
            return Err(LetterStop::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested: bytes },
            ));
        }
    }
    meter.charge(
        Charge::new(ChargePoint::ModelCandidate).work(Integer::from(values.len() - insert)),
    )?;
    values.insert(insert, (position, captured));
    Ok(())
}
