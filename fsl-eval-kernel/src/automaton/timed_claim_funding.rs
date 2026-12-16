// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funding for the native timed claim's own allocations and Exact operations.

use filament_exact::{
    Charge, ChargePoint, IdentityCopyError, Incomplete, Integer, IntegerDecimalBudget,
    IntegerReserveError, LimitKind, Rational, Reservation, ReservationDenied, ValueFundingRequest,
};

use crate::automaton::error::AutomatonError;
use crate::policy_budget::{Budget, PolicyBudgetFailure};

/// The native timed translation's original refusal, including funded work.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum TimedClaimError {
    /// The original timed translation or state-numbering refusal.
    #[error(transparent)]
    Automaton(#[from] AutomatonError),
    /// The original scalar meter denial before native work.
    #[error("native timed claim accounting was denied")]
    Accounting(Incomplete),
    /// The native allocator or collection capacity refused requested storage.
    #[error("native timed claim storage request failed: {0:?}")]
    Storage(IdentityCopyError<std::convert::Infallible>),
}

impl PolicyBudgetFailure for TimedClaimError {
    fn invalid() -> Self {
        Self::Storage(IdentityCopyError::Capacity {
            requested: usize::MAX,
        })
    }

    fn cancelled(cause: filament_exact::CancelCause) -> Self {
        Self::Automaton(AutomatonError::Cancelled(cause))
    }

    fn accounting(incomplete: Incomplete) -> Self {
        Self::Accounting(incomplete)
    }

    fn encoding(error: filament_canonical::Error) -> Self {
        match error {
            filament_canonical::Error::Allocation { requested } => {
                Self::Storage(IdentityCopyError::Allocation { requested })
            }
            _ => Self::invalid(),
        }
    }
}

impl From<IdentityCopyError<Self>> for TimedClaimError {
    fn from(original: IdentityCopyError<Self>) -> Self {
        match original {
            IdentityCopyError::Policy(original) => original,
            IdentityCopyError::Capacity { requested } => {
                Self::Storage(IdentityCopyError::Capacity { requested })
            }
            IdentityCopyError::Allocation { requested } => {
                Self::Storage(IdentityCopyError::Allocation { requested })
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Funding<'a, 'm>(Option<&'a Budget<'m, TimedClaimError>>);

impl<'a, 'm> Funding<'a, 'm> {
    pub(super) fn metered(budget: &'a Budget<'m, TimedClaimError>) -> Self {
        Self(Some(budget))
    }

    pub(super) fn ordinary() -> Self {
        Self(None)
    }

    pub(super) fn is_metered(&self) -> bool {
        self.0.is_some()
    }

    pub(super) fn work(&self, units: usize) -> Result<(), TimedClaimError> {
        match self.0 {
            Some(budget) => budget.work(units),
            None => Ok(()),
        }
    }

    pub(super) fn push<T>(&self, entries: &mut Vec<T>, entry: T) -> Result<(), TimedClaimError> {
        self.push_permit(entries)?;
        entries.push(entry);
        Ok(())
    }

    pub(super) fn push_permit<T>(&self, entries: &mut Vec<T>) -> Result<(), TimedClaimError> {
        self.work(1)?;
        if let Some(budget) = self.0 {
            budget.growth(entries, 1)?;
        }
        Ok(())
    }

    pub(super) fn extend<T>(
        &self,
        storage: &mut Vec<T>,
        source: impl IntoIterator<Item = T>,
    ) -> Result<(), TimedClaimError> {
        for value in source {
            self.push(storage, value)?;
        }
        Ok(())
    }

    pub(super) fn fill<T: Clone>(
        &self,
        size: usize,
        element: T,
    ) -> Result<Vec<T>, TimedClaimError> {
        let mut storage = Vec::new();
        self.work(size)?;
        if let Some(budget) = self.0 {
            budget.growth(&mut storage, size)?;
        }
        storage.resize(size, element);
        Ok(storage)
    }

    pub(super) fn copy<T: Copy>(&self, source: &[T]) -> Result<Vec<T>, TimedClaimError> {
        let mut storage = Vec::new();
        self.work(source.len())?;
        if let Some(budget) = self.0 {
            budget.growth(&mut storage, source.len())?;
        }
        storage.extend_from_slice(source);
        Ok(storage)
    }

    pub(super) fn boxed<T>(&self, value: T) -> Result<Box<T>, TimedClaimError> {
        let Some(budget) = self.0 else {
            return Ok(Box::new(value));
        };
        let requested = std::mem::size_of::<T>();
        budget.work(1)?;
        budget.reserve(requested)?;
        trybox::or_drop(value)
            .map_err(|_| TimedClaimError::Storage(IdentityCopyError::Allocation { requested }))
    }

    pub(super) fn insert<T>(
        &self,
        storage: &mut Vec<T>,
        position: usize,
        element: T,
    ) -> Result<(), TimedClaimError> {
        self.insert_permit(storage, position)?;
        storage.insert(position, element);
        Ok(())
    }

    pub(super) fn insert_permit<T>(
        &self,
        storage: &mut Vec<T>,
        position: usize,
    ) -> Result<(), TimedClaimError> {
        self.work(storage.len() - position)?;
        self.push_permit(storage)
    }

    pub(super) fn locate<T>(
        &self,
        items: &[T],
        mut compare: impl FnMut(&T) -> Result<std::cmp::Ordering, TimedClaimError>,
    ) -> Result<Result<usize, usize>, TimedClaimError> {
        use std::cmp::Ordering;
        let (mut start, mut end) = (0, items.len());
        while start < end {
            let middle = start + (end - start) / 2;
            self.work(1)?;
            match compare(&items[middle])? {
                Ordering::Less => start = middle + 1,
                Ordering::Greater => end = middle,
                Ordering::Equal => return Ok(Ok(middle)),
            }
        }
        Ok(Err(start))
    }

    pub(super) fn contains(
        &self,
        sorted: &[usize],
        target: usize,
    ) -> Result<bool, TimedClaimError> {
        Ok(self.locate(sorted, |known| Ok(known.cmp(&target)))?.is_ok())
    }

    pub(super) fn include(
        &self,
        sorted: &mut Vec<usize>,
        target: usize,
    ) -> Result<bool, TimedClaimError> {
        match self.locate(sorted, |known| Ok(known.cmp(&target)))? {
            Ok(_) => Ok(false),
            Err(position) => {
                self.insert(sorted, position, target)?;
                Ok(true)
            }
        }
    }

    pub(super) fn slots<'slots>(
        &self,
        rows: &'slots [(usize, Vec<usize>)],
        target: usize,
    ) -> Result<&'slots [usize], TimedClaimError> {
        Ok(self
            .locate(rows, |(known, _)| Ok(known.cmp(&target)))?
            .map_or(&[][..], |position| rows[position].1.as_slice()))
    }

    pub(super) fn keep_slot(
        &self,
        rows: &mut Vec<(usize, Vec<usize>)>,
        target: usize,
        slot: usize,
    ) -> Result<(), TimedClaimError> {
        match self.locate(rows, |(known, _)| Ok(known.cmp(&target)))? {
            Ok(position) => self.push(&mut rows[position].1, slot),
            Err(position) => {
                let mut slots = Vec::new();
                self.push(&mut slots, slot)?;
                self.insert(rows, position, (target, slots))
            }
        }
    }

    pub(super) fn order<T: Ord>(
        &self,
        left: &[T],
        right: &[T],
    ) -> Result<std::cmp::Ordering, TimedClaimError> {
        self.order_by(left, right, |first, second| Ok(first.cmp(second)))
    }

    pub(super) fn order_by<T>(
        &self,
        left: &[T],
        right: &[T],
        mut compare: impl FnMut(&T, &T) -> Result<std::cmp::Ordering, TimedClaimError>,
    ) -> Result<std::cmp::Ordering, TimedClaimError> {
        for (first, second) in left.iter().zip(right) {
            self.work(1)?;
            let order = compare(first, second)?;
            if !order.is_eq() {
                return Ok(order);
            }
        }
        self.work(1)?;
        Ok(left.len().cmp(&right.len()))
    }

    pub(super) fn sort_unique<T: Ord>(
        &self,
        values: &mut Vec<T>,
        mut compare: impl FnMut(&T, &T) -> Result<std::cmp::Ordering, TimedClaimError>,
    ) -> Result<(), TimedClaimError> {
        if !self.is_metered() {
            values.sort();
            values.dedup();
            return Ok(());
        }
        for index in 1..values.len() {
            let place = match self.locate(&values[..index], |item| compare(item, &values[index]))? {
                Ok(equal) => equal,
                Err(insertion) => insertion,
            };
            self.work(index - place + 1)?;
            values[place..=index].rotate_right(1);
        }
        let mut kept = usize::from(!values.is_empty());
        for read in 1..values.len() {
            self.work(1)?;
            if !compare(&values[kept - 1], &values[read])?.is_eq() {
                values.swap(kept, read);
                kept += 1;
            }
        }
        values.truncate(kept);
        Ok(())
    }

    pub(super) fn event(&self, request: ValueFundingRequest) -> Result<(), TimedClaimError> {
        let Some(budget) = self.0 else { return Ok(()) };
        fsl_foundation::budget::admit_value_funding_request_using(
            request,
            &mut |units| {
                budget.pay(Charge::new(ChargePoint::ModelCandidate).work(Integer::from(units)))
            },
            &mut |_initialized| Ok(()),
            &mut |bytes| budget.reserve(bytes),
            &mut TimedClaimError::invalid,
        )
    }

    pub(super) fn ratio_size(&self, value: &Rational) -> Result<(), TimedClaimError> {
        if let Some(budget) = self.0 {
            for integer in [value.numerator(), value.denominator()] {
                budget.pay(
                    Charge::new(ChargePoint::ModelCandidate)
                        .size(LimitKind::IntegerBits, integer.magnitude_bits()),
                )?;
            }
        }
        Ok(())
    }

    pub(super) fn copy_ratio(&self, value: &Rational) -> Result<Rational, TimedClaimError> {
        if self.0.is_none() {
            return Ok(value.clone());
        }
        self.ratio_size(value)?;
        let mut reserve = ExactReservation {
            funding: *self,
            original: None,
        };
        let result = value.try_clone_with_budget(&mut reserve);
        reserve.finish(result)
    }

    pub(super) fn divide_floor(
        &self,
        numerator: &Integer,
        denominator: filament_exact::NonZeroInteger<'_>,
    ) -> Result<(Integer, Integer), TimedClaimError> {
        if self.0.is_none() {
            return Ok(numerator.div_mod_floor(denominator));
        }
        let mut reserve = ExactReservation {
            funding: *self,
            original: None,
        };
        let result = numerator.div_mod_floor_reserved(denominator, &mut reserve);
        reserve.finish(result)
    }

    pub(super) fn walk<F: fsl_foundation::walk::Fold<Err = TimedClaimError>>(
        &self,
        fold: &mut F,
        root: F::Node,
    ) -> Result<F::Out, TimedClaimError> {
        if self.0.is_none() {
            return fsl_foundation::walk::fold(fold, root);
        }
        fsl_foundation::walk::fold_with_funding(
            fold,
            root,
            &|event| self.event(event),
            &TimedClaimError::invalid,
        )?
    }
}

struct ExactReservation<'a, 'm> {
    funding: Funding<'a, 'm>,
    original: Option<TimedClaimError>,
}

impl ExactReservation<'_, '_> {
    fn event(&mut self, request: ValueFundingRequest) -> Result<(), ReservationDenied> {
        if self.original.is_some() {
            return Err(ReservationDenied);
        }
        self.funding.event(request).map_err(|original| {
            self.original = Some(original);
            ReservationDenied
        })
    }

    fn finish<T>(self, result: Result<T, IntegerReserveError>) -> Result<T, TimedClaimError> {
        if let Some(original) = self.original {
            return Err(original);
        }
        result.map_err(|original| match original {
            IntegerReserveError::Denied => TimedClaimError::invalid(),
            IntegerReserveError::Allocation { requested } => {
                TimedClaimError::Storage(IdentityCopyError::Allocation { requested })
            }
        })
    }
}

impl Reservation for ExactReservation<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.event(ValueFundingRequest::Reserve { bytes })
    }

    fn mechanical_work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.event(ValueFundingRequest::Work { units })
    }

    fn initialize_integer(
        &mut self,
        previous_limbs32: usize,
        initialized_limbs32: usize,
    ) -> Result<(), ReservationDenied> {
        self.event(ValueFundingRequest::InitializeInteger {
            previous_limbs32,
            initialized_limbs32,
        })
    }
}

impl IntegerDecimalBudget for ExactReservation<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.mechanical_work(units)
    }
}
