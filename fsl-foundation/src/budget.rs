// SPDX-License-Identifier: AGPL-3.0-or-later
//! One allowance of the FR-255 limits, shared by every clone.
//!
//! A `Budget` holds a bound and a consumed total for every [`crate::setting::Setting`]
//! except `i2.work_units` and `i2.native_join_storage`, which the caller's
//! `NativeJoinBudget` owns, and
//! kernel value bounds, which `filament_exact::Bounds` owns. A caller charges before the step it pays
//! for; a charge the bound cannot cover returns a [`BudgetStop`] and changes
//! nothing, so the step is never taken.
//!
//! The shared counter owner requires 64-bit atomics. Plain diagnostic data
//! and request-owned output admission are also available without them.

use crate::diagnostic::LimitExceeded;
#[cfg(target_has_atomic = "64")]
use crate::setting::{Setting, SettingLimits};
#[cfg(target_has_atomic = "64")]
use alloc::sync::Arc;
#[cfg(target_has_atomic = "64")]
use core::sync::atomic::{AtomicU64, Ordering};
#[cfg(target_has_atomic = "64")]
use filament_exact::{Cancel, CancelCause, Stop};
#[cfg(target_has_atomic = "64")]
use ix_trace_rs::implements;

mod diagnostic;
mod output;
pub use diagnostic::{
    identity_code, identity_details, transition_code, transition_details,
    DiagnosticCause, DiagnosticContextUnavailable, DiagnosticGrant, DiagnosticItemContext,
    DiagnosticMeasurement, DiagnosticProjectionError,
    DiagnosticReadContext, DiagnosticStop, DiagnosticUsage, DiagnosticWarningStream,
    DiagnosticWireError, RequestDiagnostics, VerdictCancellation,
};
#[cfg(target_has_atomic = "64")]
pub use diagnostic::DiagnosticBudget;
pub use output::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};

/// Why a `Budget` refused a charge.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BudgetStop {
    /// A setting's bound cannot cover the charge.
    Limit(LimitExceeded),
    /// A kernel operation refused: a value limit, a storage bound, or a
    /// semantic or physical failure. Cancellation is [`Self::Cancelled`].
    Kernel(Stop),
    /// The caller's handle was cancelled, or its deadline passed.
    Cancelled(CancelCause),
    /// The budget holds no row for the setting: `i2.work_units` and
    /// `i2.native_join_storage` belong to `NativeJoinBudget`. Production never
    /// reaches this: every production charge names a fixed setting the budget
    /// holds. The plan search and plan certificate meters map it to their
    /// `limit_reached` arm with their other stops; every other caller maps it
    /// to its internal-fault path.
    NotHeld(crate::setting::Setting),
}

impl From<LimitExceeded> for BudgetStop {
    fn from(limit: LimitExceeded) -> Self {
        Self::Limit(limit)
    }
}

impl From<Stop> for BudgetStop {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Cancelled { cause } => Self::Cancelled(cause),
            other @ (Stop::ValueLimit { .. } | Stop::Semantic(_) | Stop::Physical(_)) => {
                Self::Kernel(other)
            }
        }
    }
}

/// The allowance of one unit of work, such as one analysis item.
///
/// Clones share every total, so a producer, its checker and parallel workers
/// draw on one allowance. A row with no published default and no caller value
/// has bound 0 and admits nothing.
#[derive(Clone, Debug)]
#[cfg(target_has_atomic = "64")]
pub struct Budget {
    cancel: Cancel,
    counters: Arc<Counters>,
}

#[derive(Debug)]
#[cfg(target_has_atomic = "64")]
struct Counters {
    bounds: [u64; ROWS],
    consumed: [AtomicU64; ROWS],
}

/// How many settings a `Budget` holds a row for: every setting but the two
/// that `NativeJoinBudget` owns.
#[cfg(target_has_atomic = "64")]
const ROWS: usize = Setting::COUNT - 2;

/// The `Budget` row of `setting`, or `None` for `i2.work_units` and
/// `i2.native_join_storage`. The caller's `NativeJoinBudget` owns the I2
/// native-join work and storage allowance, configured from those two
/// settings; a `Budget` holds no row for them.
#[cfg(target_has_atomic = "64")]
#[implements("FR-255-AC-66")]
const fn row(setting: Setting) -> Option<usize> {
    let index = setting.index();
    let work = Setting::I2WorkUnits.index();
    let storage = Setting::I2NativeJoinStorage.index();
    if index == work || index == storage {
        return None;
    }
    Some(index - (index > work) as usize - (index > storage) as usize)
}

/// The [`HeldSetting`](crate::budget::HeldSetting) of a fixed setting,
/// evaluated at compile time: a setting a `Budget` holds no row for
/// (`i2.work_units`, `i2.native_join_storage`) fails the build.
#[macro_export]
macro_rules! held_setting {
    ($setting:expr) => {
        const {
            match $crate::budget::HeldSetting::new($setting) {
                Some(held) => held,
                None => panic!("the setting has no Budget row"),
            }
        }
    };
}

/// A setting a [`Budget`] holds a row for: every setting but `i2.work_units`
/// and `i2.native_join_storage`. A caller whose setting is fixed names it
/// with [`held_setting!`](crate::held_setting), which checks it at compile
/// time.
///
/// ```
/// use fsl_foundation::budget::HeldSetting;
/// use fsl_foundation::Setting;
/// let _retained = fsl_foundation::held_setting!(Setting::AnalysisRetainedBytes);
/// assert!(HeldSetting::new(Setting::I2WorkUnits).is_none());
/// ```
///
/// ```compile_fail
/// use fsl_foundation::Setting;
/// let _ = fsl_foundation::held_setting!(Setting::I2WorkUnits);
/// ```
#[cfg(target_has_atomic = "64")]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeldSetting {
    row: usize,
}

#[cfg(target_has_atomic = "64")]
impl HeldSetting {
    /// `setting` when a `Budget` holds a row for it, else `None`.
    #[must_use]
    #[implements("FR-255-AC-66")]
    pub const fn new(setting: Setting) -> Option<Self> {
        match row(setting) {
            Some(row) => Some(Self { row }),
            None => None,
        }
    }
}

#[cfg(target_has_atomic = "64")]
impl Budget {
    /// The bound in force for a setting this budget holds.
    #[must_use]
    pub fn held_bound(&self, held: HeldSetting) -> u64 {
        self.counters.bounds[held.row]
    }

    /// What has been charged to a setting this budget holds, as
    /// [`Self::consumed`].
    #[must_use]
    pub fn held_consumed(&self, held: HeldSetting) -> u64 {
        self.counters.consumed[held.row].load(Ordering::Relaxed)
    }
    /// A budget with nothing consumed. Each setting takes the value `limits`
    /// reports for it, else its published default; `cancel` is polled at every
    /// charge.
    #[must_use]
    #[implements("FR-255-AC-66")]
    pub fn from_settings(
        limits: &dyn SettingLimits,
        cancel: &Cancel,
    ) -> Self {
        let mut bounds = [0; ROWS];
        for &setting in Setting::ALL {
            if let Some(row) = row(setting) {
                bounds[row] = setting.default_bound().unwrap_or(0);
            }
        }
        for (setting, bound) in limits.bounds() {
            if let Some(row) = row(setting) {
                bounds[row] = bound;
            }
        }
        Self {
            cancel: cancel.clone(),
            counters: Arc::new(Counters {
                bounds,
                consumed: core::array::from_fn(|_| AtomicU64::new(0)),
            }),
        }
    }

    /// The bound in force for `setting`, or `None` when this budget holds no
    /// row for it (`i2.work_units` and `i2.native_join_storage`, which
    /// `NativeJoinBudget` owns).
    #[must_use]
    #[implements("FR-255-AC-66")]
    pub fn bound(&self, setting: Setting) -> Option<u64> {
        row(setting).map(|row| self.counters.bounds[row])
    }

    /// What has been charged to `setting`: the total of a cumulative row, or
    /// the largest size admitted under a size row. `None` when this budget
    /// holds no row for it, as for [`Self::bound`].
    #[must_use]
    #[implements("FR-255-AC-66")]
    pub fn consumed(&self, setting: Setting) -> Option<u64> {
        row(setting).map(|row| self.counters.consumed[row].load(Ordering::Relaxed))
    }

    /// Add `amount` (a count, work units or bytes) to `setting`'s total,
    /// before the step it pays for.
    ///
    /// # Errors
    ///
    /// [`BudgetStop::Cancelled`] for a cancelled handle,
    /// [`BudgetStop::NotHeld`] for a setting this budget holds no row for, and
    /// [`BudgetStop::Limit`] naming the setting, its bound and the total the
    /// charge would have reached when that total exceeds the bound. A refused
    /// charge adds nothing.
    #[implements("FR-255-AC-28", "FR-255-AC-66")]
    pub fn charge(&self, setting: Setting, amount: u64) -> Result<(), BudgetStop> {
        self.poll()?;
        let (row, bound) = self.held(setting)?;
        self.counters.consumed[row]
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |used| {
                used.checked_add(amount).filter(|total| *total <= bound)
            })
            .map(drop)
            .map_err(|used| {
                let actual = u128::from(used) + u128::from(amount);
                LimitExceeded::new(setting, bound, actual).into()
            })
    }

    /// Admit one item of `size` under a setting that bounds each item rather
    /// than their total, such as a key length.
    ///
    /// # Errors
    ///
    /// As [`Self::charge`], with the refused size as the count reached.
    #[implements("FR-255-AC-66")]
    pub fn admit_size(&self, setting: Setting, size: u64) -> Result<(), BudgetStop> {
        self.poll()?;
        let (row, bound) = self.held(setting)?;
        if size > bound {
            return Err(LimitExceeded::new(setting, bound, u128::from(size)).into());
        }
        self.counters.consumed[row].fetch_max(size, Ordering::Relaxed);
        Ok(())
    }

    /// Record the size of an item that has already completed.
    ///
    /// Unlike [`Self::admit_size`], this does not poll cancellation: a
    /// completed item is recorded before cancellation stops later work. The
    /// size bound still applies, and the largest admitted size is retained.
    ///
    /// # Errors
    ///
    /// [`BudgetStop::NotHeld`] for a setting this budget holds no row for, and
    /// [`BudgetStop::Limit`] when `size` exceeds the setting's bound.
    #[implements("FR-191-AC-8", "FR-255-AC-66")]
    pub fn admit_completed_size(&self, setting: Setting, size: u64) -> Result<(), BudgetStop> {
        let (row, bound) = self.held(setting)?;
        if size > bound {
            return Err(LimitExceeded::new(setting, bound, u128::from(size)).into());
        }
        self.counters.consumed[row].fetch_max(size, Ordering::Relaxed);
        Ok(())
    }

    /// The row and bound of a setting this budget holds.
    #[implements("FR-255-AC-66")]
    fn held(&self, setting: Setting) -> Result<(usize, u64), BudgetStop> {
        row(setting)
            .map(|row| (row, self.counters.bounds[row]))
            .ok_or(BudgetStop::NotHeld(setting))
    }

    fn poll(&self) -> Result<(), BudgetStop> {
        match self.cancel.poll().then(|| self.cancel.cause()).flatten() {
            Some(cause) => Err(BudgetStop::Cancelled(cause)),
            None => Ok(()),
        }
    }
}

#[cfg(all(test, target_has_atomic = "64"))]
mod tests {
    use super::{Budget, BudgetStop};
    use crate::diagnostic::LimitExceeded;
    use crate::setting::{Setting, SettingLimits};
    use alloc::{vec, vec::Vec};
    use filament_exact::{Cancel, CancelCause};
    use ix_trace_rs::trace;

    struct Caller(Vec<(Setting, u64)>);

    impl SettingLimits for Caller {
        fn bounds(&self) -> Vec<(Setting, u64)> {
            self.0.clone()
        }

        fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
            self.0.push((setting, bound));
            true
        }
    }

    fn budget(bounds: Vec<(Setting, u64)>) -> Budget {
        Budget::from_settings(&Caller(bounds), &Cancel::new())
    }

    fn reached(setting: Setting, bound: u64, actual: u128) -> BudgetStop {
        BudgetStop::Limit(LimitExceeded::new(setting, bound, actual))
    }

    #[trace("FR-255-AC-28")]
    #[test]
    fn two_parts_sharing_an_allowance_admit_exactly_the_bound() {
        let candidates = Setting::ExpansionMaxCandidates;
        let producer = budget(vec![(candidates, 3)]);
        let checker = producer.clone();
        let mut steps = 0;
        let mut step = |part: &Budget| part.charge(candidates, 1).map(|()| steps += 1);
        for part in [&producer, &checker, &producer] {
            step(part).expect("within the shared bound");
        }
        assert_eq!(step(&checker), Err(reached(candidates, 3, 4)));
        assert_eq!(steps, 3);
        assert_eq!(producer.consumed(candidates), Some(3));
    }

    #[trace("FR-255-AC-6")]
    #[test]
    fn an_unset_row_takes_its_default_and_a_required_row_admits_nothing() {
        let budget = budget(vec![(Setting::S3Nodes, 4)]);
        assert_eq!(budget.bound(Setting::S3Nodes), Some(4));
        assert_eq!(budget.bound(Setting::ExpansionMaxCandidates), Some(200_000));
        let required = Setting::MonitorMaxActivations;
        assert_eq!(budget.charge(required, 1), Err(reached(required, 0, 1)));
    }

    #[trace("FR-255-AC-1")]
    #[test]
    fn a_size_bound_is_per_item_and_records_the_largest() {
        let bytes = Setting::IdentityInputBytes;
        let budget = budget(vec![(bytes, 10)]);
        for size in [7, 10, 3] {
            budget.admit_size(bytes, size).expect("each item fits");
        }
        assert_eq!(budget.consumed(bytes), Some(10));
        assert_eq!(budget.admit_size(bytes, 11), Err(reached(bytes, 10, 11)));
    }

    #[trace("FR-191-AC-8")]
    #[test]
    fn a_completed_size_is_recorded_after_cancellation() {
        let setting = Setting::StatisticalMaxDraws;
        let cancel = Cancel::new();
        let budget = Budget::from_settings(&Caller(vec![(setting, 10)]), &cancel);
        cancel.cancel(CancelCause::Requested);

        budget
            .admit_completed_size(setting, 7)
            .expect("completed work remains in the ordered prefix");

        assert_eq!(budget.consumed(setting), Some(7));
        assert_eq!(
            budget.admit_completed_size(setting, 11),
            Err(reached(setting, 10, 11))
        );
        assert_eq!(budget.consumed(setting), Some(7));
    }

    #[test]
    fn a_cancelled_handle_stops_the_next_charge() {
        let cancel = Cancel::new();
        let budget = Budget::from_settings(&Caller(Vec::new()), &cancel);
        cancel.cancel(CancelCause::Deadline);
        assert_eq!(
            budget.charge(Setting::S3Nodes, 1),
            Err(BudgetStop::Cancelled(CancelCause::Deadline))
        );
        assert_eq!(budget.consumed(Setting::S3Nodes), Some(0));
    }

    #[trace("FR-255-AC-66")]
    #[test]
    fn the_native_join_settings_have_no_budget_row() {
        let cancel = Cancel::new();
        let budget = Budget::from_settings(
            &Caller(vec![
                (Setting::I2WorkUnits, 9),
                (Setting::I2NativeJoinStorage, 9),
            ]),
            &cancel,
        );
        let counting = cancel.count_charges();
        for setting in [Setting::I2WorkUnits, Setting::I2NativeJoinStorage] {
            assert_eq!(budget.bound(setting), None);
            assert_eq!(budget.consumed(setting), None);
            for refused in [
                budget.charge(setting, 1),
                budget.admit_size(setting, 1),
                budget.admit_completed_size(setting, 1),
            ] {
                assert_eq!(refused, Err(BudgetStop::NotHeld(setting)));
            }
        }
        // `charge` and `admit_size` poll once each; `admit_completed_size` never polls.
        assert_eq!(cancel.charges(), 4);
        drop(counting);
        assert_eq!(budget.bound(Setting::I2ReadStorageBytes), Some(16_777_216));
        let held = budget.consumed(Setting::S3Nodes);
        assert_eq!(held, Some(0));
    }
}
