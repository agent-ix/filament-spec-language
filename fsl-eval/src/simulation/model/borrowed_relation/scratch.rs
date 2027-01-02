// SPDX-License-Identifier: AGPL-3.0-or-later
//! Reusable traversal storage with fallible allocation.

use std::ops::Deref;

use ix_trace_rs::implements;

use super::{EvalContext, ExpansionFailure};

pub(super) struct Scratch<T> {
    values: Vec<T>,
}

impl<T> Default for Scratch<T> {
    fn default() -> Self {
        Self { values: Vec::new() }
    }
}

impl<T> Deref for Scratch<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        &self.values
    }
}

impl<T> Scratch<T> {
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
        _ctx: &EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        if needed <= self.values.capacity() {
            return Ok(());
        }
        self.values
            .try_reserve_exact(needed.saturating_sub(self.values.len()))
            .map_err(|_| {
                ExpansionFailure::allocation(needed.saturating_mul(std::mem::size_of::<T>()))
            })
    }
}

fn size_failure() -> ExpansionFailure {
    ExpansionFailure::allocation(usize::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-9")]
    fn borrowed_scratch_reuses_capacity_and_grows_with_fallible_allocation() {
        crate::simulation::test_route::with_ctx(|ctx| {
            let mut scratch = Scratch::default();
            scratch.replace([1_u128, 2, 3, 4], ctx).unwrap();
            scratch.push(5, ctx).unwrap();
            assert_eq!(&*scratch, [1, 2, 3, 4, 5]);
            scratch.replace([6, 7, 8, 9], ctx).unwrap();
            assert_eq!(&*scratch, [6, 7, 8, 9]);
        });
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
