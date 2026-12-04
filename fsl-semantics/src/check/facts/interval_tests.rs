// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordinary controls for the range-inference interval kernel.

use super::{End, Integer};

#[test]
fn end_add_respects_lower_for_opposite_infinities() {
    let negative = End::<Integer>::NegativeInfinity;
    let positive = End::PositiveInfinity;

    assert_eq!(negative.add(&positive, true), End::NegativeInfinity);
    assert_eq!(negative.add(&positive, false), End::PositiveInfinity);
}
