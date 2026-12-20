// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary controls for the range-inference interval kernel.

use super::{End, Exact, Integer};
use crate::check::stage_exec::StageExec;
use ix_trace_rs::trace;

#[trace("FR-065-AC-10", "FR-065-AC-11")]
#[test]
fn end_add_respects_lower_for_opposite_infinities() {
    let exec = StageExec::roomy();
    let exact = Exact::new(exec.bounds(), exec.storage());
    let negative = End::<Integer>::NegativeInfinity;
    let positive = End::PositiveInfinity;

    assert_eq!(
        negative.add(&positive, true, &exact),
        Ok(End::NegativeInfinity)
    );
    assert_eq!(
        negative.add(&positive, false, &exact),
        Ok(End::PositiveInfinity)
    );
}
