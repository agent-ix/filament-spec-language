// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checking stage's execution context: the kernel's immutable [`Bounds`]
//! and live [`StorageBudget`] its exact operations run under, and the stage's
//! own count of discrete work (`s3.work_units`).
//!
//! The work count prices no kernel operation. It counts steps the checker
//! takes (each node built, each group keyed); the sizes of values are bounded
//! by the value limits and the storage budget.

use super::refusal::{
    CheckCause, CheckingLimitKind, CheckingStage, KeyFault, SemanticCheckRefusal, StageLimitCause,
};
use filament_exact::{
    Bounds, Cancel, LimitKind, Needed, Stop, StorageBudget, StorageClass, ValueLimits,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::location::ExpressionLocation;

/// A value limit no checker input reaches: the checker bounds source literals
/// by its own input and node limits, so it sets no further value limit.
const UNREACHED: u64 = u32::MAX as u64;

/// The live byte bound of the checking stage's construction storage.
pub(crate) const CHECK_STORAGE_BYTES: u64 = 256 * 1024 * 1024;

/// A charge that would take the stage past its work budget.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct WorkDenied {
    /// The configured budget.
    pub(crate) limit: u64,
    /// What the stage would have used had the charge been taken.
    pub(crate) actual: u128,
}

/// The context of one check. It is created where a check starts and borrowed
/// by every stage after it.
#[derive(Debug)]
pub(crate) struct StageExec {
    bounds: Bounds,
    storage: StorageBudget,
    work_limit: u64,
    work_used: u64,
}

impl StageExec {
    /// A context over `limits`, observing `cancel`, whose discrete work is
    /// bounded by `work_limit`.
    pub(crate) fn new(limits: ValueLimits, cancel: Cancel, work_limit: u64) -> Self {
        Self {
            bounds: Bounds::new(limits, cancel),
            storage: StorageBudget::new(StorageClass::Builder, CHECK_STORAGE_BYTES),
            work_limit,
            work_used: 0,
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
    pub(crate) const fn canonical_limits(&self) -> filament_canonical::Limits {
        filament_canonical::Limits::new(self.storage.bound())
    }

    /// Take `units` of discrete work, or refuse naming the budget and the
    /// count that was needed. A refused charge is not taken.
    pub(crate) fn charge_work(&mut self, units: u64) -> Result<(), WorkDenied> {
        let needed = u128::from(self.work_used) + u128::from(units);
        if needed > u128::from(self.work_limit) {
            return Err(WorkDenied {
                limit: self.work_limit,
                actual: needed,
            });
        }
        self.work_used += units;
        Ok(())
    }

    /// The discrete work taken so far (test assertions).
    #[cfg(test)]
    pub(crate) const fn work_used(&self) -> u64 {
        self.work_used
    }

    /// The context of a check under `limits`: integers admit `s3.rational_bits`
    /// bits and the stage's work count `s3.work_units`. No other value limit
    /// is a checker setting; the sizes of source literals bound them.
    pub(crate) fn checking(limits: &CheckingLimits, cancel: Cancel) -> Self {
        let mut value_limits = Self::uniform(UNREACHED);
        value_limits.integer_bits = limits.rational_bits();
        Self::new(value_limits, cancel, limits.work_budget())
    }
    /// A context under which no operation computes anything: every value
    /// limit is zero, so the first operation is refused (`Typer::power`
    /// types its unit without evaluating a power).
    pub(crate) fn admitting_nothing() -> Self {
        Self::new(Self::uniform(0), Cancel::new(), u64::MAX)
    }

    /// A context whose value limits no source literal reaches, observing
    /// `cancel`.
    pub(crate) fn observing(cancel: Cancel) -> Self {
        Self::new(Self::uniform(UNREACHED), cancel, u64::MAX)
    }

    /// A context whose value limits no source literal reaches, for the sites
    /// that fold values a literal already bounded.
    pub(crate) fn roomy() -> Self {
        Self::new(Self::uniform(UNREACHED), Cancel::new(), u64::MAX)
    }

    /// A context whose value limits no fixture reaches and whose work count
    /// is `work_limit` (test fixtures).
    #[cfg(test)]
    pub(crate) fn roomy_with_work(work_limit: u64) -> Self {
        Self::new(Self::uniform(UNREACHED), Cancel::new(), work_limit)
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

    /// The same context with the value limits `limits` (test fixtures).
    #[cfg(test)]
    pub(crate) fn with_limits(limits: ValueLimits, work_limit: u64) -> Self {
        Self::new(limits, Cancel::new(), work_limit)
    }
}

/// The refusal of a kernel operation the checker ran and the kernel stopped.
///
/// An integer-size stop is the checker's `s3.rational_bits` limit; a
/// cancellation is reported by the owner of the handle; any other stop is
/// not a limit of the checker, so it is a fault of `invariant`.
pub(crate) fn stop_refusal(
    location: &ExpressionLocation,
    stop: &Stop,
    invariant: &'static str,
) -> SemanticCheckRefusal {
    match stop {
        Stop::ValueLimit {
            limit: LimitKind::IntegerBits,
            bound,
            needed,
        } => SemanticCheckRefusal {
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
        },
        Stop::Cancelled { .. } => super::check::cancelled_refusal(location),
        _ => SemanticCheckRefusal {
            location: location.clone(),
            cause: Box::new(CheckCause::InternalFault(Box::new(KeyFault::StageFault(
                InternalFault::new("S3", invariant),
            )))),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_charge_over_the_budget_is_refused_and_not_taken() {
        let mut exec = StageExec::new(StageExec::uniform(8), Cancel::new(), 5);
        exec.charge_work(3).expect("within the budget");
        let denied = WorkDenied {
            limit: 5,
            actual: 6,
        };
        assert_eq!(exec.charge_work(3), Err(denied));
        exec.charge_work(2)
            .expect("the refused charge was not taken");
        assert_eq!(exec.charge_work(1), Err(denied));
    }
}
