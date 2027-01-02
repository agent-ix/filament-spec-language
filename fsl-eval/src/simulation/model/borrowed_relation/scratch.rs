// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reusable traversal storage charged to the caller before allocation.

use std::ops::Deref;

use filament_exact::StorageLease;
use ix_trace_rs::implements;

use super::{EvalContext, ExpansionFailure};

pub(super) struct Scratch<T> {
    values: Vec<T>,
    lease: Option<StorageLease>,
}

impl<T> Default for Scratch<T> {
    fn default() -> Self {
        Self {
            values: Vec::new(),
            lease: None,
        }
    }
}

impl<T> Deref for Scratch<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.values
    }
}

impl<T> Scratch<T> {
    /// Allocate a replacement under an already admitted resident peak.
    /// The old buffer keeps its builder lease until the replacement succeeds.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn with_exact_capacity(
        capacity: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, ExpansionFailure> {
        if capacity == 0 {
            return Ok(Self::default());
        }
        let requested = storage_bytes::<T>(capacity)?;
        let lease = ctx
            .builder()
            .reserve(requested)
            .map_err(ExpansionFailure::from_stop)?;
        let mut values = Vec::new();
        values
            .try_reserve_exact(capacity)
            .map_err(|_| ExpansionFailure::allocation(requested as usize))?;
        Ok(Self {
            values,
            lease: Some(lease),
        })
    }

    pub(super) fn retained_bytes(&self) -> u64 {
        self.lease.as_ref().map_or(0, StorageLease::bytes)
    }

    pub(super) fn as_mut_slice(&mut self) -> &mut [T] {
        &mut self.values
    }

    pub(super) fn clear(&mut self) {
        self.values.clear();
    }

    pub(super) fn drain(&mut self) -> impl Iterator<Item = T> + '_ {
        self.values.drain(..)
    }

    pub(super) fn resize(
        &mut self,
        len: usize,
        value: T,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure>
    where
        T: Copy,
    {
        self.reserve(len, ctx)?;
        self.values.resize(len, value);
        Ok(())
    }

    pub(super) fn replace(
        &mut self,
        values: impl IntoIterator<Item = T>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        self.clear();
        for value in values {
            self.push(value, ctx)?;
        }
        Ok(())
    }

    pub(super) fn push(&mut self, value: T, ctx: &EvalContext<'_>) -> Result<(), ExpansionFailure> {
        let needed = self.values.len().checked_add(1).ok_or_else(size_failure)?;
        self.reserve(needed, ctx)?;
        self.values.push(value);
        Ok(())
    }

    #[implements("FR-1097-AC-9")]
    pub(super) fn reserve(
        &mut self,
        needed: usize,
        ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        self.reserve_admitted(needed, ctx, |_| Ok(()))
    }

    /// Admit the complete replacement while the previous vector is still live.
    #[implements("FR-1070-AC-14", "FR-1097-AC-9")]
    pub(super) fn reserve_admitted(
        &mut self,
        needed: usize,
        ctx: &EvalContext<'_>,
        admit: impl FnOnce(u64) -> Result<(), ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        let capacity = self.values.capacity();
        if needed <= capacity {
            return Ok(());
        }
        let capacity = capacity.saturating_mul(2).max(needed).max(4);
        let requested = storage_bytes::<T>(capacity)?;
        admit(requested)?;
        let previous = self.lease.as_ref().map_or(0, StorageLease::bytes);
        let peak = previous.checked_add(requested).ok_or_else(size_failure)?;
        let lease = match &mut self.lease {
            Some(lease) => {
                lease.resize(peak).map_err(ExpansionFailure::from_stop)?;
                lease
            }
            slot @ None => slot.insert(
                ctx.builder()
                    .reserve(peak)
                    .map_err(ExpansionFailure::from_stop)?,
            ),
        };
        if self
            .values
            .try_reserve_exact(capacity - self.values.len())
            .is_err()
        {
            lease
                .resize(previous)
                .map_err(ExpansionFailure::from_stop)?;
            return Err(ExpansionFailure::allocation(
                usize::try_from(requested).unwrap_or(usize::MAX),
            ));
        }
        lease
            .resize(storage_bytes::<T>(self.values.capacity())?)
            .map_err(ExpansionFailure::from_stop)
    }
}

fn storage_bytes<T>(capacity: usize) -> Result<u64, ExpansionFailure> {
    capacity
        .checked_mul(std::mem::size_of::<T>())
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or_else(size_failure)
}

fn size_failure() -> ExpansionFailure {
    ExpansionFailure::allocation(usize::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{StorageBudget, StorageClass};
    use fsl_foundation::stop_record::StopCause;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-9")]
    fn borrowed_scratch_reuses_capacity_and_refuses_unfunded_growth() {
        let bounds = crate::simulation::test_route::bounds();
        let storage = StorageBudget::new(StorageClass::Builder, 64);
        let ctx = EvalContext::route_root_with_owner(&bounds, storage);
        let mut scratch = Scratch::default();
        scratch.replace([1_u128, 2, 3, 4], &ctx).unwrap();
        assert!(matches!(
            scratch.push(5, &ctx),
            Err(ExpansionFailure::Stopped(record)) if record.cause == StopCause::StorageLimit
        ));
        assert_eq!(&*scratch, [1, 2, 3, 4]);
        scratch.replace([6, 7, 8, 9], &ctx).unwrap();
        assert_eq!(&*scratch, [6, 7, 8, 9]);
    }

    #[test]
    #[trace("FR-1097-AC-9")]
    fn borrowed_odometer_advances_the_last_digit_first() {
        use super::super::super::domain::Odometer;

        crate::simulation::test_route::with_ctx(|ctx| {
            let mut digits = Scratch::default();
            digits.resize(2, 0, ctx).unwrap();
            let mut choices = Odometer::borrowed(&[2, 3], digits.as_mut_slice());
            for expected in [[0, 0], [0, 1], [0, 2], [1, 0], [1, 1], [1, 2]] {
                assert_eq!(choices.next_borrowed(), Some(expected.as_slice()));
            }
            assert!(choices.next_borrowed().is_none());
        });
    }
}
