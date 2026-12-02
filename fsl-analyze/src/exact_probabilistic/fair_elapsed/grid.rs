// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original scale, live-coordinate map and integral source-law boundaries.

use filament_exact::{Charge, ChargePoint, Integer, LimitKind, Rational, RationalArithmetic};
use fsl_eval::simulation::model::ClauseOutcome;
use ix_trace_rs::implements;

use super::fault;
use super::proper::Context;
use crate::exact_probabilistic::{ProductRefusal, ProductStop};

/// Source-authenticated geometry, in original place and root order. The
/// intake owner funds each vector and preserves the original declared LCD.
pub(super) struct Grid {
    pub(super) scale: u64,
    pub(super) parts: u64,
    pub(super) caps: Vec<u64>,
    pub(super) active: Vec<usize>,
    pub(super) identities: Vec<Vec<u8>>,
    pub(super) waits: Vec<Option<(u64, bool)>>,
    pub(super) trackers: Vec<Option<usize>>,
    pub(super) laws: Vec<Vec<(u64, u64)>>,
}

/// Admit the bounded u64 source operands before making normalized arithmetic
/// inputs. The exact kernel then funds division and its reduced result.
#[implements("FR-198-AC-15", "FR-922-AC-15")]
pub(super) fn ratio(
    numerator: u64,
    denominator: u64,
    cx: &mut Context<'_>,
) -> Result<Rational, ProductRefusal> {
    cx.reserve::<u64>(32)?;
    if denominator == 0 {
        return Err(fault("corner-grid-positive-scale"));
    }
    let bits = u64::from(
        (u64::BITS - numerator.leading_zeros()).max(u64::BITS - denominator.leading_zeros()),
    );
    cx.meter
        .charge(Charge::new(ChargePoint::GraphResultRetain).size(LimitKind::IntegerBits, bits))
        .map_err(|error| match cx.cancel.tripped() {
            Some(cause) => ProductRefusal::Stopped(ProductStop::Cancelled(cause)),
            None => ProductRefusal::PredicateRefused(ClauseOutcome::Incomplete(error)),
        })?;
    let left = Rational::from_integer(Integer::from(numerator));
    let right = Rational::from_integer(Integer::from(denominator));
    cx.arithmetic(RationalArithmetic::Divide(&left, &right))
}
