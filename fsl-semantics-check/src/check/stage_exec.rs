// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checking stage's execution context: the kernel's immutable [`Bounds`]
//! and live [`StorageBudget`] its exact operations run under.
//!
//! Cancellation is observed through the bounds; the sizes of values are
//! bounded by the value limits and the storage budget.

use super::refusal::{
    CheckCause, CheckingLimitKind, CheckingStage, SemanticCheckRefusal, StageLimitCause,
};
use filament_exact::{
    Bounds, Cancel, LimitKind, Needed, Stop, StorageBudget, StorageClass, ValueLimits,
};
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::ExpressionLocation;

/// A value limit no checker input reaches: the checker bounds source literals
/// by its own input and node limits, so it sets no further value limit.
const UNREACHED: u64 = u32::MAX as u64;

/// The live byte bound of the checking stage's construction storage.
pub(crate) const CHECK_STORAGE_BYTES: u64 = 256 * 1024 * 1024;

/// The context of one check. It is created where a check starts and borrowed
/// by every stage after it.
#[derive(Debug)]
pub(crate) struct StageExec {
    bounds: Bounds,
    storage: StorageBudget,
    /// The integer-size cap of a rational conversion site.
    rational_bits: u64,
}

impl StageExec {
    /// A context over `limits`, observing `cancel`; its rational conversion
    /// sites keep `limits`' integer size.
    pub(crate) fn new(limits: ValueLimits, cancel: Cancel) -> Self {
        Self {
            rational_bits: limits.integer_bits,
            bounds: Bounds::new(limits, cancel),
            storage: StorageBudget::new(StorageClass::Builder, CHECK_STORAGE_BYTES),
        }
    }

    /// The immutable value limits and cancellation handle.
    pub(crate) const fn bounds(&self) -> &Bounds {
        &self.bounds
    }

    /// The live byte owner of values built under these bounds.
    pub(crate) const fn storage(&self) -> &StorageBudget {
        &self.storage
    }

    /// The byte limit of the canonical encodings an identity is minted from:
    /// what the stage's construction storage can hold.
    pub(crate) fn canonical_limits(&self) -> filament_canonical::Limits {
        filament_canonical::Limits::new(self.storage.bound())
    }

    /// The context of a check under `limits`, observing `cancel`. No value
    /// limit is a checker setting: the sizes of source literals bound them.
    /// `s3.rational_bits` caps only the rational conversion sites, each under
    /// its own [`super::exact_ops::rational_bounds`].
    pub(crate) fn checking(limits: &CheckingLimits, cancel: Cancel) -> Self {
        Self {
            rational_bits: limits.rational_bits(),
            ..Self::observing(cancel)
        }
    }

    /// A check whose value and construction bounds belong to its route.
    pub(crate) fn checking_in_context(
        limits: &CheckingLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Self {
        Self {
            rational_bits: limits.rational_bits(),
            bounds: bounds.clone(),
            storage: storage.clone(),
        }
    }

    /// The bounds of a rational conversion site of this check: integers
    /// capped at its `s3.rational_bits`.
    pub(crate) fn rational_bounds(&self) -> Bounds {
        super::exact_ops::rational_bounds(&self.bounds, self.rational_bits)
    }

    /// The refusal of a rational conversion under [`Self::rational_bounds`].
    /// The stage setting controls only when it is tighter than the caller's
    /// integer limit. Equal bounds retain the caller's value-limit stop.
    pub(crate) fn rational_stop_refusal(
        &self,
        location: &ExpressionLocation,
        stop: &Stop,
    ) -> SemanticCheckRefusal {
        match stop {
            Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound,
                needed,
            } if *bound == self.rational_bits
                && self.rational_bits < self.bounds.limits().integer_bits =>
            {
                SemanticCheckRefusal {
                    location: location.clone(),
                    cause: Box::new(CheckCause::ResourceExhausted(Box::new(StageLimitCause {
                        stage: CheckingStage::Typing,
                        kind: CheckingLimitKind::RationalBits,
                        limit: *bound,
                        actual: match needed {
                            Needed::Exact(size) | Needed::AtLeast(size) => u128::from(*size),
                            Needed::Unrepresentable => u128::MAX,
                        },
                        region: None,
                    }))),
                }
            }
            _ => stop_refusal(location, stop),
        }
    }

    /// A context whose value limits no source literal reaches, observing
    /// `cancel`.
    pub(crate) fn observing(cancel: Cancel) -> Self {
        Self::new(Self::uniform(UNREACHED), cancel)
    }

    /// A context whose value limits no source literal reaches, for the sites
    /// that fold values a literal already bounded.
    pub(crate) fn roomy() -> Self {
        Self::new(Self::uniform(UNREACHED), Cancel::new())
    }

    const fn uniform(limit: u64) -> ValueLimits {
        ValueLimits {
            integer_bits: limit,
            decimal_digits: limit,
            scale_expansion: limit,
            text_input_bytes: limit,
            text_scalars: limit,
            normalized_scalars: limit,
            unit_edges: limit,
            value_occurrences: limit,
        }
    }
}

/// The refusal of a kernel operation the checker ran and the kernel stopped.
///
/// Preserve the caller's value, storage and cancellation stops. Rational
/// conversion sites use [`StageExec::rational_stop_refusal`] to identify the
/// stage's own tighter rational limit.
pub(crate) fn stop_refusal(
    location: &ExpressionLocation,
    stop: &Stop,
) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::Stopped(stop.clone())),
    }
}

/// The model stage stopped with its common FR-286 record.
pub(crate) fn model_stop_refusal(
    location: &ExpressionLocation,
    stop: &fsl_foundation::stop_record::StopRecord,
) -> SemanticCheckRefusal {
    SemanticCheckRefusal {
        location: location.clone(),
        cause: Box::new(CheckCause::ModelIncomplete(stop.clone())),
    }
}

