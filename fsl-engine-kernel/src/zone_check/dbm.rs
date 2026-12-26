// SPDX-License-Identifier: AGPL-3.0-or-later
//! Zones as difference-bound matrices in exact integer arithmetic (ADR-026
//! EZ-2, FR-238; Bengtsson and Yi).
//!
//! A [`Dbm`] of dimension `dim` constrains the reference clock (index 0,
//! fixed at 0) and `dim - 1` clocks; entry `(i, j)` bounds `x_i - x_j`.
//! Bounds are [`BigInt`]s, so no constant is too large and no sum
//! overflows. Every operation takes a canonical matrix and leaves it
//! canonical, or empty; an empty matrix holds the one empty form, every
//! entry `(0, <)`.

use core::cmp::Ordering;

use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_traits::Zero;

#[cfg(target_pointer_width = "64")]
const DIGIT_BYTES: usize = 8;
#[cfg(not(target_pointer_width = "64"))]
const DIGIT_BYTES: usize = 4;

#[implements("FR-1011-AC-2")]
fn digit_count(bits: u64) -> u64 {
    bits.div_ceil((DIGIT_BYTES * 8) as u64)
}

#[implements("FR-1011-AC-2")]
fn digit_storage(digits: u64) -> Option<usize> {
    if digits <= 1 {
        Some(0)
    } else {
        usize::try_from(digits).ok()?.checked_mul(DIGIT_BYTES)
    }
}

/// A bound on a clock difference: `(value, <)`, `(value, <=)` or `∞`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Bound {
    /// `x_i - x_j < value` when `strict`, `x_i - x_j <= value` otherwise.
    Finite {
        /// The constant.
        value: BigInt,
        /// `<` rather than `<=`.
        strict: bool,
    },
    /// No bound.
    Infinite,
}

impl Bound {
    /// `(value, <=)`.
    pub fn le(value: BigInt) -> Self {
        Self::Finite {
            value,
            strict: false,
        }
    }

    /// `(value, <)`.
    pub fn lt(value: BigInt) -> Self {
        Self::Finite {
            value,
            strict: true,
        }
    }

    /// Additional owned storage requested by a normalized bound clone.
    /// BigInt keeps zero and one native digit inline; larger clones copy
    /// exactly the normalized digit slice, independently of spare capacity.
    #[implements("FR-204-AC-45")]
    pub fn copy_storage_bytes(&self) -> Option<usize> {
        let Self::Finite { value, .. } = self else {
            return Some(0);
        };
        digit_storage(digit_count(value.bits()))
    }

    fn zero_le() -> Self {
        Self::le(BigInt::zero())
    }

    /// The bound on `a + b` given bounds on `a` and `b`: values add, and
    /// the sum is strict when either is.
    fn sum(&self, other: &Self) -> Self {
        match (self, other) {
            (
                Self::Finite {
                    value: a,
                    strict: sa,
                },
                Self::Finite {
                    value: b,
                    strict: sb,
                },
            ) => Self::Finite {
                value: a + b,
                strict: *sa || *sb,
            },
            _ => Self::Infinite,
        }
    }
}

/// Shift a finite DBM bound by a constant without changing its strictness.
fn shift(bound: &Bound, amount: &BigInt) -> Bound {
    match bound {
        Bound::Finite { value, strict } => Bound::Finite {
            value: value + amount,
            strict: *strict,
        },
        Bound::Infinite => Bound::Infinite,
    }
}

/// Whether the finite value satisfies a DBM bound.
fn contains(value: &BigInt, bound: &Bound) -> bool {
    match bound {
        Bound::Finite {
            value: upper,
            strict,
        } => {
            if *strict {
                value < upper
            } else {
                value <= upper
            }
        }
        Bound::Infinite => true,
    }
}

impl Ord for Bound {
    /// Tighter is smaller: `(c, <)` before `(c, <=)`, `∞` last.
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Infinite, Self::Infinite) => Ordering::Equal,
            (Self::Infinite, Self::Finite { .. }) => Ordering::Greater,
            (Self::Finite { .. }, Self::Infinite) => Ordering::Less,
            (
                Self::Finite {
                    value: a,
                    strict: sa,
                },
                Self::Finite {
                    value: b,
                    strict: sb,
                },
            ) => a.cmp(b).then_with(|| sb.cmp(sa)),
        }
    }
}

impl PartialOrd for Bound {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// A DBM operation named an index or shape the matrix does not have.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum DbmError {
    /// A clock index at or above the matrix's dimension.
    #[error("clock {clock} is outside a DBM of dimension {dim}")]
    ClockOutOfRange {
        /// The index named.
        clock: usize,
        /// The matrix's dimension.
        dim: usize,
    },
    /// A reset of the reference clock, which is fixed at 0.
    #[error("the reference clock cannot be reset")]
    ResetReferenceClock,
    /// A renaming mapped two clocks to one, so it is no permutation.
    #[error("the renaming maps clocks {first} and {second} to one clock")]
    NotAPermutation {
        /// The lower clock mapped twice.
        first: usize,
        /// The higher.
        second: usize,
    },
    /// A clock reindexing omitted the reference clock.
    #[error("clock reindexing must start with the reference clock")]
    MissingReferenceClock,
    /// A carry or reset assignment to the reference clock.
    #[error("the reference clock cannot be reassigned")]
    ReassignReferenceClock,
    /// A clock is assigned more than once by one simultaneous update.
    #[error("clock {clock} is assigned more than once")]
    DuplicateAssignment {
        /// The clock assigned more than once.
        clock: usize,
    },
    /// A bounded subtraction used a negative amount, a non-positive ceiling,
    /// or an amount above its ceiling.
    #[error("bounded subtraction amount {amount} and ceiling {ceiling} are not a valid range")]
    InvalidSubtractionRange {
        /// The amount to subtract.
        amount: BigInt,
        /// The declared upper ceiling.
        ceiling: BigInt,
    },
    /// The reference clock, which is fixed at zero, was selected for bounded
    /// subtraction.
    #[error("the reference clock cannot be subtracted")]
    SubtractReferenceClock,
    /// Two matrices of different dimensions were compared.
    #[error("DBMs of dimension {left} and {right} cannot be compared")]
    DimensionMismatch {
        /// The receiver's dimension.
        left: usize,
        /// The argument's dimension.
        right: usize,
    },
}

/// A zone: a conjunction of `x_i - x_j ≺ c` over the reference clock and
/// `dim - 1` clocks.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Dbm {
    dim: usize,
    bounds: Vec<Bound>,
}

/// The effect of intersecting a closed matrix with one constraint.
pub enum ConstraintEffect {
    /// The existing matrix already entails the constraint.
    Implied,
    /// The constraint makes the zone empty.
    Empty,
    /// The constraint tightens at least one matrix bound.
    Tightens,
}

impl Dbm {
    /// Requested layout of one matrix buffer, excluding each bound's owned limbs.
    #[implements("FR-204-AC-45")]
    pub fn buffer_storage_bytes(dim: usize) -> Option<usize> {
        dim.checked_mul(dim)?
            .checked_mul(core::mem::size_of::<Bound>())
    }

    /// The zone holding only the valuation with every clock 0; `dim`
    /// counts the reference clock.
    pub fn zero(dim: usize) -> Self {
        Self {
            dim,
            bounds: vec![Bound::zero_le(); dim * dim],
        }
    }

    /// The dimension: the clock count plus the reference clock.
    pub fn dim(&self) -> usize {
        self.dim
    }

    /// Initialize an already reserved matrix with the nonnegative universe.
    /// Returns `None` when the reserved buffer cannot hold it.
    pub fn admitted_universe(dim: usize, mut bounds: Vec<Bound>) -> Option<Self> {
        let count = dim.checked_mul(dim)?;
        if bounds.capacity() < count {
            return None;
        }
        bounds.resize(count, Bound::Infinite);
        for k in 0..dim {
            bounds[k * dim + k] = Bound::zero_le();
            bounds[k] = Bound::zero_le();
        }
        Some(Self { dim, bounds })
    }

    /// Copy a closed matrix, using the caller's reserved original buffer and
    /// admitting the limbs of each bound before its clone.
    pub fn copy_admitted<E>(
        &self,
        mut storage: Vec<Bound>,
        mut copy: impl FnMut(&Bound) -> Result<Bound, E>,
    ) -> Result<Option<Self>, E> {
        if storage.capacity() < self.bounds.len() {
            return Ok(None);
        }
        storage.clear();
        for bound in &self.bounds {
            storage.push(copy(bound)?);
        }
        Ok(Some(Self {
            dim: self.dim,
            bounds: storage,
        }))
    }

    /// Extend this canonical matrix by a fresh nonnegative timestamp. The
    /// old difference constraints are kept and the new upper constraints
    /// implied by that clock's nonnegativity are copied from the zero column.
    ///
    /// # Errors
    /// The original scalar-copy denial. None means the supplied storage
    /// cannot hold the extended matrix.
    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
    pub fn append_admitted_timestamp<E>(
        &self,
        mut storage: Vec<Bound>,
        mut copy: impl FnMut(&Bound) -> Result<Bound, E>,
    ) -> Result<Option<Self>, E> {
        let Some(dim) = self.dim.checked_add(1) else {
            return Ok(None);
        };
        if dim
            .checked_mul(dim)
            .is_none_or(|count| count > storage.capacity())
        {
            return Ok(None);
        }
        storage.clear();
        for left in 0..self.dim {
            for right in 0..self.dim {
                storage.push(copy(self.at(left, right))?);
            }
            storage.push(copy(self.at(left, 0))?);
        }
        storage.extend(std::iter::repeat_n(Bound::Infinite, self.dim));
        storage.push(Bound::zero_le());
        let mut extended = Self {
            dim,
            bounds: storage,
        };
        if self.is_empty() {
            extended.set_empty();
        }
        Ok(Some(extended))
    }

    /// Close a nonempty canonical cell without changing its numerical bounds.
    /// Empty strict cells have no closure edge. The caller reserves the whole
    /// destination matrix, then `admit` checks each scalar before copying it.
    #[implements("FR-196-AC-29", "FR-203-AC-29")]
    pub fn closed_nonempty<E>(
        &self,
        mut admit: impl FnMut(&Bound) -> Result<(), E>,
    ) -> Result<Option<Self>, E> {
        if self.is_empty() {
            return Ok(None);
        }
        let mut bounds = Vec::with_capacity(self.bounds.len());
        for bound in &self.bounds {
            admit(bound)?;
            bounds.push(match bound {
                Bound::Finite { value, .. } => Bound::le(value.clone()),
                Bound::Infinite => Bound::Infinite,
            });
        }
        Ok(Some(Self {
            dim: self.dim,
            bounds,
        }))
    }

    /// Reindex this closed zone to a list of clocks in the old zone. The
    /// reference clock must remain first; repeated indices deliberately
    /// identify clocks that have the same valuation in the resulting zone.
    pub fn reindex(&self, clocks: &[usize]) -> Result<Self, DbmError> {
        if clocks.first() != Some(&0) {
            return Err(DbmError::MissingReferenceClock);
        }
        for &clock in clocks {
            self.in_range(clock)?;
        }
        let dim = clocks.len();
        let mut result = Self {
            dim,
            bounds: vec![Bound::Infinite; dim * dim],
        };
        if self.is_empty() {
            result.set_empty();
            return Ok(result);
        }
        for (i, &old_i) in clocks.iter().enumerate() {
            for (j, &old_j) in clocks.iter().enumerate() {
                let bound = if old_i == old_j {
                    Bound::zero_le()
                } else {
                    self.at(old_i, old_j).clone()
                };
                result.set(i, j, bound);
            }
        }
        Ok(result)
    }

    /// Add clocks fixed at zero, preserving every existing relation.
    pub fn append_zero_clocks(&self, count: usize) -> Self {
        let mut clocks: Vec<_> = (0..self.dim).collect();
        clocks.extend(std::iter::repeat_n(0, count));
        self.reindex(&clocks)
            .expect("the generated clock indices belong to this DBM")
    }

    /// Translate selected clocks by one shared amount, preserving all
    /// difference relations exactly.
    pub fn translate_clocks(&mut self, clocks: &[usize], amount: &BigInt) -> Result<(), DbmError> {
        let mut selected = vec![false; self.dim];
        for &clock in clocks {
            self.in_range(clock)?;
            if clock == 0 {
                return Err(DbmError::ReassignReferenceClock);
            }
            selected[clock] = true;
        }
        let before = self.clone();
        for i in 0..self.dim {
            for j in 0..self.dim {
                let delta = match (selected[i], selected[j]) {
                    (true, false) => amount.clone(),
                    (false, true) => -amount,
                    _ => BigInt::zero(),
                };
                self.set(i, j, shift(before.at(i, j), &delta));
            }
        }
        Ok(())
    }

    /// Let the selected clocks elapse together while all other clocks stay
    /// fixed, retaining their exact cross-clock correlation.
    pub fn up_clocks(&mut self, clocks: &[usize]) -> Result<(), DbmError> {
        let mut selected = vec![false; self.dim];
        for &clock in clocks {
            self.in_range(clock)?;
            if clock == 0 {
                return Err(DbmError::SubtractReferenceClock);
            }
            selected[clock] = true;
        }
        for i in 0..self.dim {
            if !selected[i] {
                continue;
            }
            self.set(i, 0, Bound::Infinite);
            for (j, is_selected) in selected.iter().enumerate() {
                if !is_selected {
                    self.set(i, j, Bound::Infinite);
                }
            }
        }
        self.close();
        Ok(())
    }

    /// The bound on `x_i - x_j`.
    pub fn bound(&self, i: usize, j: usize) -> Result<&Bound, DbmError> {
        self.in_range(i)?;
        self.in_range(j)?;
        Ok(self.at(i, j))
    }

    fn at(&self, i: usize, j: usize) -> &Bound {
        &self.bounds[i * self.dim + j]
    }

    fn set(&mut self, i: usize, j: usize, bound: Bound) {
        self.bounds[i * self.dim + j] = bound;
    }

    fn in_range(&self, clock: usize) -> Result<(), DbmError> {
        if clock < self.dim {
            Ok(())
        } else {
            Err(DbmError::ClockOutOfRange {
                clock,
                dim: self.dim,
            })
        }
    }

    fn set_empty(&mut self) {
        let empty = Bound::lt(BigInt::zero());
        for bound in &mut self.bounds {
            bound.clone_from(&empty);
        }
    }

    /// Lower `(i, j)` to the path through `k` where that is tighter.
    fn relax(&mut self, i: usize, k: usize, j: usize) {
        let through = self.at(i, k).sum(self.at(k, j));
        if through < *self.at(i, j) {
            self.set(i, j, through);
        }
    }

    /// Canonical form by shortest-path closure (Floyd-Warshall); a matrix
    /// with a negative cycle takes the empty form.
    pub fn close(&mut self) {
        let zero = Bound::zero_le();
        for k in 0..self.dim {
            if *self.at(k, k) > zero {
                self.set(k, k, zero.clone());
            }
        }
        for k in 0..self.dim {
            for i in 0..self.dim {
                for j in 0..self.dim {
                    self.relax(i, k, j);
                }
                if *self.at(i, i) < zero {
                    self.set_empty();
                    return;
                }
            }
        }
    }

    /// Whether the zone is empty: some diagonal entry is tighter than
    /// `(0, <=)`, a negative cycle in the closed matrix.
    #[implements("FR-238-AC-2", "FR-238-AC-3")]
    pub fn is_empty(&self) -> bool {
        let zero = Bound::zero_le();
        (0..self.dim).any(|k| *self.at(k, k) < zero)
    }

    /// Intersect with `x_i - x_j ≺ b`.
    #[implements("FR-238-AC-2", "FR-238-AC-3")]
    pub fn constrain(&mut self, i: usize, j: usize, b: Bound) -> Result<(), DbmError> {
        self.in_range(i)?;
        self.in_range(j)?;
        self.constrain_in_range(i, j, b, |a, b| Ok(a.sum(b)))
    }

    /// Intersect as in [`Self::constrain`], admitting each finite sum before
    /// it runs. The original caller receives the bit ceiling, limb work and
    /// owned byte request for the sum. Discard the matrix on a stopped closure.
    ///
    /// # Errors
    /// A clock index is out of range or the caller denies a scalar operation.
    #[implements("FR-1011-AC-2", "FR-238-AC-2", "FR-238-AC-3")]
    pub fn constrain_admitted<E>(
        &mut self,
        i: usize,
        j: usize,
        b: Bound,
        mut admit: impl FnMut(u64, u64, Option<usize>) -> Result<(), E>,
        shape: impl FnOnce(DbmError) -> E,
    ) -> Result<(), E> {
        self.in_range(i)
            .and_then(|()| self.in_range(j))
            .map_err(shape)?;
        self.constrain_in_range(i, j, b, |left, right| {
            if let (Bound::Finite { value: a, .. }, Bound::Finite { value: b, .. }) = (left, right)
            {
                let width = a.bits().max(b.bits());
                let growth = a.sign() == b.sign() && width != 0;
                let storage_bits = width.saturating_add(u64::from(growth));
                let digits = digit_count(width);
                let result_digits = digit_count(storage_bits);
                let storage = if digits > 1 && result_digits > digits {
                    // BigUint first copies the longer operand, then grows its
                    // digit vector for a carry across the native digit boundary.
                    digit_storage(digits).and_then(|copy| {
                        digit_storage(digits.checked_mul(2)?)
                            .and_then(|grow| copy.checked_add(grow))
                    })
                } else {
                    digit_storage(result_digits)
                };
                // Opposite signs can avoid a carry in storage. The named
                // addition event still admits max(bits(a), bits(b)) + 1.
                let arithmetic_bits = width.max(1).saturating_add(1);
                admit(arithmetic_bits, width.div_ceil(32).max(1), storage)?;
            }
            Ok(left.sum(right))
        })
    }

    #[implements("FR-238-AC-2", "FR-238-AC-3")]
    fn constrain_in_range<E>(
        &mut self,
        i: usize,
        j: usize,
        b: Bound,
        mut sum: impl FnMut(&Bound, &Bound) -> Result<Bound, E>,
    ) -> Result<(), E> {
        match self.effect_in_range(i, j, &b, &mut sum)? {
            ConstraintEffect::Implied => return Ok(()),
            ConstraintEffect::Empty => {
                self.set_empty();
                return Ok(());
            }
            ConstraintEffect::Tightens => {}
        }
        self.set(i, j, b);
        // Only paths through the new edge can shorten, so closing over its
        // two endpoints restores canonical form.
        for k in [i, j] {
            for a in 0..self.dim {
                for c in 0..self.dim {
                    let through = sum(self.at(a, k), self.at(k, c))?;
                    if through < *self.at(a, c) {
                        self.set(a, c, through);
                    }
                }
            }
        }
        Ok(())
    }

    /// Classify a constraint before an optional matrix copy. An already
    /// empty matrix stays unchanged, as it does in `constrain`.
    #[implements("FR-238-AC-2", "FR-238-AC-3")]
    pub fn constraint_effect(
        &self,
        i: usize,
        j: usize,
        b: &Bound,
    ) -> Result<ConstraintEffect, DbmError> {
        self.in_range(i)?;
        self.in_range(j)?;
        self.effect_in_range(i, j, b, |a, b| Ok(a.sum(b)))
    }

    #[implements("FR-238-AC-2", "FR-238-AC-3")]
    fn effect_in_range<E>(
        &self,
        i: usize,
        j: usize,
        b: &Bound,
        mut sum: impl FnMut(&Bound, &Bound) -> Result<Bound, E>,
    ) -> Result<ConstraintEffect, E> {
        if self.is_empty() || b >= self.at(i, j) {
            return Ok(ConstraintEffect::Implied);
        }
        if sum(b, self.at(j, i))? < Bound::zero_le() {
            return Ok(ConstraintEffect::Empty);
        }
        Ok(ConstraintEffect::Tightens)
    }

    /// The zone with clock `i` renamed to `image[i - 1] + 1` for each `i`
    /// that `image` covers, every other clock (the reference clock first)
    /// kept: FSpec FR-430's move of an object's clock indices to those of
    /// the object a permutation maps it to. A permutation of the clocks
    /// keeps the canonical form.
    ///
    /// # Errors
    ///
    /// [`DbmError::ClockOutOfRange`] when an image is outside the matrix,
    /// and [`DbmError::NotAPermutation`] when two clocks have one image, so
    /// that no row is overwritten.
    pub fn renamed(&self, image: &[usize]) -> Result<Self, DbmError> {
        let to = |clock: usize| match clock.checked_sub(1).and_then(|place| image.get(place)) {
            Some(place) => place + 1,
            None => clock,
        };
        let mut from = vec![None; self.dim];
        for clock in 0..self.dim {
            let target = to(clock);
            self.in_range(target)?;
            if let Some(first) = from[target].replace(clock) {
                return Err(DbmError::NotAPermutation {
                    first,
                    second: clock,
                });
            }
        }
        let mut renamed = self.clone();
        for i in 0..self.dim {
            for j in 0..self.dim {
                renamed.set(to(i), to(j), self.at(i, j).clone());
            }
        }
        Ok(renamed)
    }

    /// Reset `clock` to `value`.
    pub fn reset(&mut self, clock: usize, value: &BigInt) -> Result<(), DbmError> {
        self.in_range(clock)?;
        if clock == 0 {
            return Err(DbmError::ResetReferenceClock);
        }
        if self.is_empty() {
            return Ok(());
        }
        let to = Bound::le(value.clone());
        let from = Bound::le(-value);
        for k in (0..self.dim).filter(|&k| k != clock) {
            self.set(clock, k, to.sum(self.at(0, k)));
            self.set(k, clock, self.at(k, 0).sum(&from));
        }
        Ok(())
    }

    /// Apply the task-product bounded subtraction `clock := clock - amount`
    /// under the guard `amount <= clock <= ceiling`.
    ///
    /// The input zone is first intersected with the guard, so valuations
    /// outside the bounded update are excluded from its successor. The
    /// selected clock's row is shifted down by `amount`, its column is shifted
    /// up by `amount`, and the result is closed again. Other clocks and all
    /// diagonal differences between unmodified clocks are preserved.
    ///
    /// # Errors
    ///
    /// [`DbmError::ClockOutOfRange`] when `clock` is outside this DBM,
    /// [`DbmError::SubtractReferenceClock`] when it is the fixed reference
    /// clock, and [`DbmError::InvalidSubtractionRange`] when `amount` is
    /// negative, `ceiling` is non-positive, or `amount > ceiling`. On error,
    /// this DBM is unchanged.
    pub fn subtract_bounded(
        &mut self,
        clock: usize,
        amount: &BigInt,
        ceiling: &BigInt,
    ) -> Result<(), DbmError> {
        self.in_range(clock)?;
        if clock == 0 {
            return Err(DbmError::SubtractReferenceClock);
        }
        if amount < &BigInt::zero() || ceiling <= &BigInt::zero() || amount > ceiling {
            return Err(DbmError::InvalidSubtractionRange {
                amount: amount.clone(),
                ceiling: ceiling.clone(),
            });
        }
        if self.is_empty() {
            return Ok(());
        }

        // Only the valuations satisfying the task product's bounded update
        // have successors. Constraining a copy keeps errors transactional.
        let mut enabled = self.clone();
        enabled.constrain(0, clock, Bound::le(-amount))?;
        enabled.constrain(clock, 0, Bound::le(ceiling.clone()))?;
        if enabled.is_empty() {
            *self = enabled;
            return Ok(());
        }

        let before = enabled.clone();
        let negative_amount = -amount;
        for i in 0..self.dim {
            for j in 0..self.dim {
                let shifted = match (i == clock, j == clock) {
                    (true, false) => shift(before.at(i, j), &negative_amount),
                    (false, true) => shift(before.at(i, j), amount),
                    _ => before.at(i, j).clone(),
                };
                enabled.set(i, j, shifted);
            }
        }
        enabled.close();
        *self = enabled;
        Ok(())
    }

    /// Apply simultaneous carried-clock copies and constant resets.
    /// `carries` contains `(target, source)` DBM clock indices; `resets`
    /// contains `(target, value)` pairs. Unassigned clocks retain their
    /// value. All sources are read from the pre-update zone.
    pub fn assign_clocks(
        &mut self,
        carries: &[(usize, usize)],
        resets: &[(usize, BigInt)],
    ) -> Result<(), DbmError> {
        #[derive(Clone)]
        enum Value {
            Clock(usize),
            Constant(BigInt),
        }

        let mut values: Vec<Value> = (0..self.dim).map(Value::Clock).collect();
        let mut assigned = vec![false; self.dim];
        for &(target, source) in carries {
            self.in_range(target)?;
            self.in_range(source)?;
            if target == 0 {
                return Err(DbmError::ReassignReferenceClock);
            }
            if assigned[target] {
                return Err(DbmError::DuplicateAssignment { clock: target });
            }
            assigned[target] = true;
            values[target] = Value::Clock(source);
        }
        for (target, value) in resets {
            self.in_range(*target)?;
            if *target == 0 {
                return Err(DbmError::ReassignReferenceClock);
            }
            if assigned[*target] {
                return Err(DbmError::DuplicateAssignment { clock: *target });
            }
            assigned[*target] = true;
            values[*target] = Value::Constant(value.clone());
        }
        if self.is_empty() {
            return Ok(());
        }

        let before = self.clone();
        for i in 0..self.dim {
            for j in 0..self.dim {
                let bound = match (&values[i], &values[j]) {
                    (Value::Clock(a), Value::Clock(b)) => before.at(*a, *b).clone(),
                    (Value::Clock(a), Value::Constant(b)) => before.at(*a, 0).sum(&Bound::le(-b)),
                    (Value::Constant(a), Value::Clock(b)) => {
                        Bound::le(a.clone()).sum(before.at(0, *b))
                    }
                    (Value::Constant(a), Value::Constant(b)) => Bound::le(a - b),
                };
                self.set(i, j, bound);
            }
        }
        self.close();
        Ok(())
    }

    /// The preimage of this zone under simultaneous carried-clock copies and
    /// constant resets. Assignment sources are read from the pre-state;
    /// unassigned clocks retain their value.
    pub fn preimage_clocks(
        &self,
        carries: &[(usize, usize)],
        resets: &[(usize, BigInt)],
    ) -> Result<Self, DbmError> {
        #[derive(Clone)]
        enum Value {
            Clock(usize),
            Constant(BigInt),
        }

        let mut values: Vec<Value> = (0..self.dim).map(Value::Clock).collect();
        let mut assigned = vec![false; self.dim];
        for &(target, source) in carries {
            self.in_range(target)?;
            self.in_range(source)?;
            if target == 0 {
                return Err(DbmError::ReassignReferenceClock);
            }
            if assigned[target] {
                return Err(DbmError::DuplicateAssignment { clock: target });
            }
            assigned[target] = true;
            values[target] = Value::Clock(source);
        }
        for (target, value) in resets {
            self.in_range(*target)?;
            if *target == 0 {
                return Err(DbmError::ReassignReferenceClock);
            }
            if assigned[*target] {
                return Err(DbmError::DuplicateAssignment { clock: *target });
            }
            assigned[*target] = true;
            values[*target] = Value::Constant(value.clone());
        }
        if self.is_empty() {
            return Ok(self.clone());
        }

        let mut preimage = Self::universe(self.dim);
        for i in 0..self.dim {
            for j in 0..self.dim {
                let bound = self.at(i, j);
                if matches!(bound, Bound::Infinite) {
                    continue;
                }
                match (&values[i], &values[j]) {
                    (Value::Clock(a), Value::Clock(b)) => {
                        preimage.constrain(*a, *b, bound.clone())?;
                    }
                    (Value::Clock(a), Value::Constant(b)) => {
                        preimage.constrain(*a, 0, shift(bound, b))?;
                    }
                    (Value::Constant(a), Value::Clock(b)) => {
                        preimage.constrain(0, *b, shift(bound, &-a))?;
                    }
                    (Value::Constant(a), Value::Constant(b)) => {
                        if !contains(&(a - b), bound) {
                            preimage.set_empty();
                            return Ok(preimage);
                        }
                    }
                }
            }
        }
        Ok(preimage)
    }

    /// Let time elapse: every clock's upper bound against the reference
    /// clock becomes `∞`.
    pub fn up(&mut self) {
        if self.is_empty() {
            return;
        }
        for k in 1..self.dim {
            self.set(k, 0, Bound::Infinite);
        }
    }

    /// Whether this zone includes `other`.
    pub fn includes(&self, other: &Self) -> Result<bool, DbmError> {
        if self.dim != other.dim {
            return Err(DbmError::DimensionMismatch {
                left: self.dim,
                right: other.dim,
            });
        }
        if other.is_empty() {
            return Ok(true);
        }
        if self.is_empty() {
            return Ok(false);
        }
        Ok(self
            .bounds
            .iter()
            .zip(&other.bounds)
            .all(|(mine, theirs)| theirs <= mine))
    }
}

impl Dbm {
    /// The zone of every valuation: each clock at least 0, nothing else.
    pub fn universe(dim: usize) -> Self {
        let mut bounds = vec![Bound::Infinite; dim * dim];
        for k in 0..dim {
            bounds[k * dim + k] = Bound::zero_le();
            bounds[k] = Bound::zero_le();
        }
        Self { dim, bounds }
    }

    /// This zone over `dim >= self.dim()` clocks, the added clocks
    /// unconstrained but for `x >= 0`.
    #[must_use]
    pub fn widened(&self, dim: usize) -> Self {
        let mut wide = Self::universe(dim.max(self.dim));
        for i in 0..self.dim {
            for j in 0..self.dim {
                wide.bounds[i * wide.dim + j] = self.at(i, j).clone();
            }
        }
        wide.close();
        if self.is_empty() {
            wide.set_empty();
        }
        wide
    }

    /// Every finite bound multiplied by `factor > 0`: the same zone in units
    /// `factor` times finer.
    pub fn scale_by(&mut self, factor: &BigInt) {
        for bound in &mut self.bounds {
            if let Bound::Finite { value, .. } = bound {
                *value *= factor;
            }
        }
    }

    /// Double each finite coordinate, admitting its new bit width, limb work
    /// and potential native digit-vector growth before shifting the bound.
    /// Discard the matrix if the caller refuses a charge.
    ///
    /// # Errors
    /// The original caller's refusal to admit a finite coordinate.
    #[implements("FR-1011-AC-2", "FR-1012-AC-19")]
    pub fn double_admitted<E>(
        &mut self,
        mut admit: impl FnMut(u64, u64, Option<usize>) -> Result<(), E>,
    ) -> Result<(), E> {
        for bound in &mut self.bounds {
            if let Bound::Finite { value, .. } = bound {
                let width = value.bits();
                let bits = width.saturating_add(1);
                let digits = digit_count(width);
                let bytes = if digit_count(bits) > digits && digits > 1 {
                    digits.checked_mul(2).and_then(digit_storage)
                } else if digit_count(bits) > digits {
                    digit_storage(digit_count(bits))
                } else {
                    Some(0)
                };
                admit(bits, width.div_ceil(32).max(1), bytes)?;
                *value <<= 1_u8;
            }
        }
        Ok(())
    }

    /// This zone with one more clock, the last, equal to 0.
    #[must_use]
    pub fn with_clock_at_zero(&self) -> Self {
        let dim = self.dim + 1;
        let mut bounds = vec![Bound::zero_le(); dim * dim];
        for i in 0..dim {
            for j in 0..dim {
                // The new clock reads as the reference clock.
                let at = |k: usize| if k == self.dim { 0 } else { k };
                bounds[i * dim + j] = self.at(at(i), at(j)).clone();
            }
        }
        Self { dim, bounds }
    }

    /// This zone with its last clock projected away: the valuations of the
    /// other clocks some value of it extends into the zone. A closed matrix
    /// projects by dropping the clock's row and column.
    #[must_use]
    pub fn without_last_clock(&self) -> Self {
        let dim = self.dim.saturating_sub(1);
        let mut bounds = Vec::with_capacity(dim * dim);
        for i in 0..dim {
            for j in 0..dim {
                bounds.push(self.at(i, j).clone());
            }
        }
        let mut projected = Self { dim, bounds };
        if self.is_empty() {
            projected.set_empty();
        }
        projected
    }

    /// Free `clock`: drop every constraint on it but `clock >= 0`, the
    /// inverse image of a reset once the reset value is constrained.
    ///
    /// # Errors
    ///
    /// [`DbmError::ClockOutOfRange`] or [`DbmError::ResetReferenceClock`].
    pub fn free(&mut self, clock: usize) -> Result<(), DbmError> {
        self.in_range(clock)?;
        if clock == 0 {
            return Err(DbmError::ResetReferenceClock);
        }
        if self.is_empty() {
            return Ok(());
        }
        for k in (0..self.dim).filter(|&k| k != clock) {
            self.set(clock, k, Bound::Infinite);
            let lower = self.at(k, 0).clone();
            self.set(k, clock, lower);
        }
        self.set(0, clock, Bound::zero_le());
        Ok(())
    }

    /// The time predecessors: every valuation from which a delay reaches
    /// the zone. Each clock's lower bound against the reference clock is
    /// relaxed to the tightest one other clocks still imply.
    pub fn down(&mut self) {
        if self.is_empty() {
            return;
        }
        for i in 1..self.dim {
            let mut lower = Bound::zero_le();
            for j in 1..self.dim {
                if *self.at(j, i) < lower {
                    lower = self.at(j, i).clone();
                }
            }
            self.set(0, i, lower);
        }
    }

    /// Whether this zone is covered by `target` under the aLU simulation:
    /// `self ⊆ aLU(target)` (Herbreteau, Srivathsan and Walukiewicz). `lower`
    /// and `upper` give each clock's `L` and `U`, `None` for `-∞`. It fails
    /// exactly when some clocks `x != y` have `self[0][x] >= (-U_x, <=)`,
    /// `target[y][x] < self[y][x]` and `target[y][x] + (-L_y, <) <
    /// self[0][x]`.
    ///
    /// # Errors
    ///
    /// [`DbmError::DimensionMismatch`] when the matrices or the bounds do not
    /// have one clock count.
    pub fn alu_covered_by(
        &self,
        target: &Self,
        lower: &[Option<BigInt>],
        upper: &[Option<BigInt>],
    ) -> Result<bool, DbmError> {
        let clocks = self.dim.saturating_sub(1);
        if self.dim != target.dim || lower.len() != clocks || upper.len() != clocks {
            return Err(DbmError::DimensionMismatch {
                left: self.dim,
                right: target.dim,
            });
        }
        if self.is_empty() {
            return Ok(true);
        }
        if target.is_empty() {
            return Ok(false);
        }
        // `(-c, ≺)` for clock `k`'s bound `c`, `∞` for `-∞`; the reference
        // clock's bound is 0.
        let negated = |bounds: &[Option<BigInt>], k: usize, strict: bool| -> Bound {
            let value = if k == 0 {
                Some(BigInt::zero())
            } else {
                bounds[k - 1].as_ref().map(|c| -c)
            };
            match value {
                Some(value) => Bound::Finite { value, strict },
                None => Bound::Infinite,
            }
        };
        for x in 0..self.dim {
            if *self.at(0, x) < negated(upper, x, false) {
                continue;
            }
            for y in (0..self.dim).filter(|&y| y != x) {
                if *target.at(y, x) < *self.at(y, x)
                    && target.at(y, x).sum(&negated(lower, y, true)) < *self.at(0, x)
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests;
