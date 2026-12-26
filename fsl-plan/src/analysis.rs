// SPDX-License-Identifier: AGPL-3.0-or-later
//! Representation conversions between exact integers and machine registers.
//!
//! These are not language operations: every value they read was admitted
//! under the execution's own bounds, and the translator reads literals and
//! interval endpoints at prepare, where no execution exists. They run under a
//! small fixed [`Analysis`] context instead, with finite limits wide enough for
//! any 128-bit register image, so an oversized value is "not a register
//! value" and never an unlimited computation.

use std::sync::LazyLock;

use filament_exact::{
    evaluate_integer_arithmetic, Bounds, Cancel, Integer, IntegerArithmetic, Outcome,
    StorageBudget, StorageClass, ValueLimits,
};

const ANALYSIS_LIMITS: ValueLimits = ValueLimits {
    integer_bits: 1024,
    decimal_digits: 1024,
    scale_expansion: 1024,
    text_input_bytes: 1024,
    text_scalars: 1024,
    normalized_scalars: 1024,
    unit_edges: 16,
    value_occurrences: 16,
};

const ANALYSIS_WORKSPACE_BYTES: u64 = 1 << 20;

/// The fixed bounds and workspace of the representation conversions. Its
/// handle is never cancelled: a conversion has no loop that depends on a
/// value's size beyond the fixed limits above, and it holds no lease past the
/// conversion.
pub struct Analysis {
    bounds: Bounds,
    storage: StorageBudget,
}

static ANALYSIS: LazyLock<Analysis> = LazyLock::new(|| Analysis {
    bounds: Bounds::new(ANALYSIS_LIMITS, Cancel::new()),
    storage: StorageBudget::new(StorageClass::Workspace, ANALYSIS_WORKSPACE_BYTES),
});

/// The representation-conversion context, shared by every prepare and call.
pub fn analysis() -> &'static Analysis {
    &ANALYSIS
}

impl Analysis {
    /// Exact conversion bounds for prepare-time representation decisions.
    pub fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    /// Workspace shared by prepare-time representation decisions.
    pub fn storage(&self) -> &StorageBudget {
        &self.storage
    }

    /// `value` as a signed 128-bit integer, when it fits.
    pub fn to_i128(&self, value: &Integer) -> Option<i128> {
        if !value.is_negative() {
            return value.to_u64().map(i128::from).or_else(|| self.parse(value));
        }
        self.parse(value)
    }

    /// `value` as a signed 64-bit integer, when it fits.
    pub fn to_i64(&self, value: &Integer) -> Option<i64> {
        if let Some(magnitude) = value.to_u64() {
            return i64::try_from(magnitude).ok();
        }
        if !value.is_negative() {
            return None;
        }
        let Outcome::Completed(magnitude) = evaluate_integer_arithmetic(
            IntegerArithmetic::Negate(value),
            None,
            &self.bounds,
            &self.storage,
        ) else {
            return None;
        };
        let magnitude = magnitude.to_u64()?;
        i64::try_from(-i128::from(magnitude)).ok()
    }

    fn parse(&self, value: &Integer) -> Option<i128> {
        let text = value.to_decimal_text(&self.bounds, &self.storage).ok()?;
        text.as_str().parse().ok()
    }
}
