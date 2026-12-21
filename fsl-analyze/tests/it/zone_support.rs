// SPDX-License-Identifier: AGPL-3.0-or-later
//! Small shared helpers for timed test targets.

use filament_exact::Rational;
use fsl_replay_base::test_support::prelude::*;

pub(crate) fn exact(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}
