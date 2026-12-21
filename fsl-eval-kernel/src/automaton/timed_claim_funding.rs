// SPDX-License-Identifier: AGPL-3.0-or-later
//! Funding for the native timed claim's own allocations and Exact operations,
//! over the caller's [`Bounds`] and storage owner.

use std::cmp::Ordering;

use filament_exact::{
    divide, evaluate_rational_arithmetic, order_numbers, Bounds, DivisionMember, DivisionProfile,
    Integer, IntegerDomain, Needed, OrderedOperands, OrderingOperator, Outcome, PhysicalStop,
    Rational, RationalArithmetic, SemanticStop, Stop, StorageBox, StorageBudget, StorageLease,
    Undefined,
};
use fsl_foundation::walk::StorageReservation;

use crate::automaton::error::AutomatonError;
use crate::policy_budget::{Budget, PolicyBudgetFailure};

/// The native timed translation's refusal, including a kernel stop.
#[derive(Debug, PartialEq, Eq, thiserror::Error)]
pub enum TimedClaimError {
    /// The original timed translation or state-numbering refusal.
    #[error(transparent)]
    Automaton(#[from] AutomatonError),
    /// A kernel bound, storage or physical stop other than cancellation,
    /// which is [`AutomatonError::Cancelled`].
    #[error("native timed claim stopped: {0:?}")]
    Stopped(Stop),
}

impl PolicyBudgetFailure for TimedClaimError {
    fn invalid() -> Self {
        Self::Stopped(Stop::Physical(PhysicalStop::Capacity {
            requested: Needed::Unrepresentable,
        }))
    }

    fn cancelled(cause: filament_exact::CancelCause) -> Self {
        Self::Automaton(AutomatonError::Cancelled(cause))
    }

    fn stopped(stop: Stop) -> Self {
        Self::Stopped(stop)
    }

    fn encoding(error: filament_canonical::Error) -> Self {
        match error {
            filament_canonical::Error::Allocation { requested } => {
                Self::Stopped(Stop::Physical(PhysicalStop::Allocation {
                    requested_bytes: requested,
                }))
            }
            _ => Self::invalid(),
        }
    }
}

impl From<Stop> for TimedClaimError {
    fn from(stop: Stop) -> Self {
        Budget::<Self>::stop(stop)
    }
}

type Claim<'a, 'm> = &'a Budget<'m, TimedClaimError>;

/// The claim's funding: every allocation, ordering and exact operation runs
/// under the caller's bounds and storage owner.
#[derive(Clone, Copy)]
pub(super) struct Funding<'a, 'm>(Claim<'a, 'm>);

impl<'a, 'm> Funding<'a, 'm> {
    pub(super) fn new(budget: Claim<'a, 'm>) -> Self {
        Self(budget)
    }

    pub(super) fn bounds(&self) -> &'a Bounds {
        self.0.bounds()
    }

    pub(super) fn storage(&self) -> &'a StorageBudget {
        self.0.storage()
    }

    /// Every lease the ledger holds, for a claim that keeps what it built.
    pub(super) fn take_all(&self) -> Vec<StorageLease> {
        self.0.take_all()
    }

    /// The leases of retained growth, for a claim that keeps them.
    pub(super) fn take_retained(&self) -> Vec<StorageLease> {
        self.0.take_retained()
    }

    pub(super) fn work(&self, units: usize) -> Result<(), TimedClaimError> {
        self.0.work(units)
    }

    pub(super) fn push<T>(&self, entries: &mut Vec<T>, entry: T) -> Result<(), TimedClaimError> {
        self.push_permit(entries)?;
        entries.push(entry);
        Ok(())
    }

    pub(super) fn push_permit<T>(&self, entries: &mut Vec<T>) -> Result<(), TimedClaimError> {
        self.work(1)?;
        self.0.growth(entries, 1)
    }

    /// Growth of a vector the claim keeps.
    pub(super) fn push_permit_retained<T>(
        &self,
        entries: &mut Vec<T>,
    ) -> Result<(), TimedClaimError> {
        self.work(1)?;
        self.0.growth_retained(entries, 1)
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
        self.0.growth(&mut storage, size)?;
        storage.resize(size, element);
        Ok(storage)
    }

    pub(super) fn copy<T: Copy>(&self, source: &[T]) -> Result<Vec<T>, TimedClaimError> {
        let mut storage = Vec::new();
        self.work(source.len())?;
        self.0.growth(&mut storage, source.len())?;
        storage.extend_from_slice(source);
        Ok(storage)
    }

    pub(super) fn boxed<T>(&self, value: T) -> Result<Box<T>, TimedClaimError> {
        let requested = std::mem::size_of::<T>();
        self.work(1)?;
        self.0.reserve(requested)?;
        trybox::or_drop(value).map_err(|_| {
            TimedClaimError::Stopped(Stop::Physical(PhysicalStop::Allocation {
                requested_bytes: requested,
            }))
        })
    }

    /// Admit `value` as a shared payload whose clones share it and its lease.
    pub(super) fn share<T>(&self, value: T) -> Result<StorageBox<T>, TimedClaimError> {
        Ok(StorageBox::admitted(value, self.bounds(), self.storage())?)
    }

    /// Reserve `bytes` the claim keeps past this ledger.
    pub(super) fn retain(&self, bytes: usize) -> Result<(), TimedClaimError> {
        self.0.reserve_retained(bytes)
    }

    /// Admit `values` as a shared payload: the elements' buffer is reserved
    /// as retained storage, and clones of the result share it.
    pub(super) fn share_vec<T>(
        &self,
        values: Vec<T>,
    ) -> Result<StorageBox<Vec<T>>, TimedClaimError> {
        self.retain(values.capacity().saturating_mul(std::mem::size_of::<T>()))?;
        self.share(values)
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

    pub(super) fn insert_permit_retained<T>(
        &self,
        storage: &mut Vec<T>,
        position: usize,
    ) -> Result<(), TimedClaimError> {
        self.work(storage.len() - position)?;
        self.push_permit_retained(storage)
    }

    pub(super) fn locate<T>(
        &self,
        items: &[T],
        mut compare: impl FnMut(&T) -> Result<Ordering, TimedClaimError>,
    ) -> Result<Result<usize, usize>, TimedClaimError> {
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
    ) -> Result<Ordering, TimedClaimError> {
        self.order_by(left, right, |first, second| Ok(first.cmp(second)))
    }

    pub(super) fn order_by<T>(
        &self,
        left: &[T],
        right: &[T],
        mut compare: impl FnMut(&T, &T) -> Result<Ordering, TimedClaimError>,
    ) -> Result<Ordering, TimedClaimError> {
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

    /// Sort by insertion and drop equal neighbours, polling at every step.
    pub(super) fn sort_unique<T>(
        &self,
        values: &mut Vec<T>,
        mut compare: impl FnMut(&T, &T) -> Result<Ordering, TimedClaimError>,
    ) -> Result<(), TimedClaimError> {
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

    fn arithmetic(&self, operation: RationalArithmetic<'_>) -> Result<Rational, Stop> {
        match evaluate_rational_arithmetic(operation, None, self.bounds(), self.storage()) {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(stop),
        }
    }

    fn holds(
        &self,
        operator: OrderingOperator,
        left: &Rational,
        right: &Rational,
    ) -> Result<bool, TimedClaimError> {
        match order_numbers(
            operator,
            OrderedOperands::Rationals(left, right),
            self.bounds(),
            self.storage(),
        ) {
            Outcome::Completed(holds) => Ok(holds),
            Outcome::Stopped(stop) => Err(stop.into()),
        }
    }

    pub(super) fn ratio_order(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Ordering, TimedClaimError> {
        if self.holds(OrderingOperator::Less, left, right)? {
            Ok(Ordering::Less)
        } else if self.holds(OrderingOperator::Greater, left, right)? {
            Ok(Ordering::Greater)
        } else {
            Ok(Ordering::Equal)
        }
    }

    pub(super) fn ratio_equal(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<bool, TimedClaimError> {
        Ok(self.ratio_order(left, right)?.is_eq())
    }

    pub(super) fn copy_ratio(&self, value: &Rational) -> Result<Rational, TimedClaimError> {
        Ok(value.checked_copy(self.bounds(), self.storage())?)
    }

    pub(super) fn subtract(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Rational, TimedClaimError> {
        Ok(self.arithmetic(RationalArithmetic::Subtract(left, right))?)
    }

    pub(super) fn add(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Rational, TimedClaimError> {
        Ok(self.arithmetic(RationalArithmetic::Add(left, right))?)
    }

    /// `left / right`, or `None` for a zero divisor.
    pub(super) fn divide_ratio(
        &self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Option<Rational>, TimedClaimError> {
        match self.arithmetic(RationalArithmetic::Divide(left, right)) {
            Ok(value) => Ok(Some(value)),
            Err(Stop::Semantic(SemanticStop::Undefined(Undefined::DivisionByZero))) => Ok(None),
            Err(stop) => Err(stop.into()),
        }
    }

    pub(super) fn divide_floor(
        &self,
        numerator: &Integer,
        denominator: &Integer,
    ) -> Result<(Integer, Integer), TimedClaimError> {
        let member = |member| match divide(
            DivisionProfile::Floor,
            member,
            numerator,
            denominator,
            &IntegerDomain::Mathematical,
            self.bounds(),
            self.storage(),
        ) {
            Outcome::Completed(value) => Ok(value),
            Outcome::Stopped(stop) => Err(TimedClaimError::from(stop)),
        };
        Ok((
            member(DivisionMember::Quotient)?,
            member(DivisionMember::Remainder)?,
        ))
    }

    pub(super) fn walk<F: fsl_foundation::walk::Fold>(
        &self,
        fold: &mut F,
        root: F::Node,
    ) -> Result<F::Out, F::Err>
    where
        F::Err: From<TimedClaimError>,
    {
        let mut reservation = StorageReservation::new(self.bounds(), self.storage());
        match fsl_foundation::walk::fold_reserved(fold, root, &mut reservation) {
            Ok(result) => result,
            Err(_) => Err(reservation
                .take_stop()
                .map_or_else(TimedClaimError::invalid, TimedClaimError::from)
                .into()),
        }
    }
}
