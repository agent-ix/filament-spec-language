// SPDX-License-Identifier: AGPL-3.0-or-later
//! The zone certificate checker's own difference-bound matrices (ADR-026
//! CF-3, CF-6; FR-245).
//!
//! The checker recomputes every successor of every certificate node with
//! this code, never with the zone engine's DBM in `fsl-engine-kernel`. The two
//! share no implementation: this module holds its own bound encoding, its
//! own closure, its own operations and the aLU coverage test, so a fault in
//! the engine's DBM cannot be masked by the same fault here. It is kept
//! small on purpose; its Kani harnesses (`proofs`) check the matrix
//! operations they name for overflow freedom and for agreement with a
//! reference implementation. The task-product operations (`subtract_bounded`,
//! `constrain_diagonal`, `region_normalize`, `region_covers`) are not Kani
//! harnessed; they are tested against hand-computed vectors and point-wise
//! definitions (`region_tests`).
//!
//! # Encoding
//!
//! A bound on `x_i - x_j` is held as one exact integer: `(c, <)` is `2c`
//! and `(c, <=)` is `2c + 1`, so a tighter bound is a smaller integer and
//! `None` is `∞`. A matrix of dimension `dim` covers the reference clock
//! (index 0, fixed at 0) and `dim - 1` clocks.
//!
//! The checker holds bounds in [`filament_exact::Integer`], so no bound is too
//! large. The matrix code is written once over [`Exact`], and the Kani
//! harnesses run that same code over a machine integer, where every
//! addition is checked for overflow.

pub use super::zone_certificate::vocabulary::LuBounds;
use filament_exact::{Integer, NonZeroInteger};
use fsl_replay_base::reference_codec::ReferenceScopeExt as _;
use ix_trace_rs::implements;

/// Seals [`Exact`]: only this module chooses the integers a zone may hold.
mod sealed {
    /// The private supertrait of [`super::Exact`].
    pub trait Sealed {}

    impl Sealed for filament_exact::Integer {}

    #[cfg(kani)]
    impl Sealed for i64 {}
}

/// The exact integers a zone holds its encoded bounds in: [`Integer`] for
/// the checker, a machine integer only in the Kani harnesses. Sealed: no
/// other crate or module can add one.
pub trait Exact: sealed::Sealed + Clone + Ord + core::fmt::Debug {
    /// The integer `value`.
    fn of(value: i64) -> Self;
    /// `self + other`.
    fn plus(&self, other: &Self) -> Self;
    /// `self - other`.
    fn minus(&self, other: &Self) -> Self;
    /// `-self`.
    fn negated(&self) -> Self;
    /// Whether `self` is even.
    fn even(&self) -> bool;
    /// `self / 2`, for an even `self`.
    fn halved(&self) -> Self;
}

impl Exact for Integer {
    fn of(value: i64) -> Self {
        Integer::from(value)
    }

    fn plus(&self, other: &Self) -> Self {
        self.add(other)
    }

    fn minus(&self, other: &Self) -> Self {
        self.sub(other)
    }

    fn negated(&self) -> Self {
        self.neg()
    }

    fn even(&self) -> bool {
        self.is_even()
    }

    fn halved(&self) -> Self {
        let two = Integer::from(2_i64);
        let divisor = NonZeroInteger::try_from(&two).expect("the literal two is nonzero");
        self.div_mod_floor(divisor).0
    }
}

/// The machine integer the Kani harnesses run the matrix code over; `+`
/// and `-` are checked for overflow by Kani.
#[cfg(kani)]
impl Exact for i64 {
    fn of(value: i64) -> Self {
        value
    }

    fn plus(&self, other: &Self) -> Self {
        self + other
    }

    fn minus(&self, other: &Self) -> Self {
        self - other
    }

    fn negated(&self) -> Self {
        -self
    }

    fn even(&self) -> bool {
        self % 2 == 0
    }

    fn halved(&self) -> Self {
        self / 2
    }
}

/// One encoded bound: `Some(2c)` is `(c, <)`, `Some(2c + 1)` is `(c, <=)`,
/// `None` is `∞`.
type Cell<W> = Option<W>;

impl Zone<Integer> {
    pub(crate) fn same_dense_zone(
        &self,
        other: &Self,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<bool, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        budget.work(1)?;
        if self.dim != other.dim {
            return Ok(false);
        }
        for (left, right) in self.cells.iter().zip(&other.cells) {
            cancel.poll();
            if let Some(cause) = cancel.tripped() {
                return Err(ModelKeyError::Cancelled(cause));
            }
            if tighter_integer(left, right, budget)? || tighter_integer(right, left, budget)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Refine the integral scale by two, keeping strict inequalities strict.
    /// The original admission covers each scalar before its operation.
    pub(crate) fn double_scale(
        &mut self,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        for cell in &mut self.cells {
            budget.work(1)?;
            if let Some(encoded) = cell {
                let doubled = sum_integer(encoded, encoded, false, budget, cancel)?;
                *encoded = if encoded.is_even() {
                    doubled
                } else {
                    sum_integer(&doubled, &Integer::one(), true, budget, cancel)?
                };
            }
        }
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    fn copy_bound(
        value: &Integer,
        scope: &crate::product_action::key_scope::ModelKeyScope<'_>,
    ) -> Result<Integer, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        scope.integer(value)?;
        let footprint = value.copy_footprint();
        scope.work(
            footprint
                .limbs
                .checked_add(1)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        scope.reserve(footprint.bytes)?;
        value.try_clone().map_err(|error| match error {
            filament_exact::IntegerCopyError::Allocation { requested } => {
                ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested,
                })
            }
        })
    }

    /// Copy the existing encoded cells under the caller's original admission.
    /// Inline integers have no heap payload; large integers reserve their actual
    /// owned limbs before the fallible copy. This does not fund zone arithmetic.
    #[implements("FR-204-AC-45")]
    pub(crate) fn clone_with_budget(
        &self,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(self.cells.len())?;
        let mut cells = scope.vector(self.cells.len())?;
        for cell in &self.cells {
            cells.push(match cell {
                None => None,
                Some(value) => Some(Self::copy_bound(value, &scope)?),
            });
        }
        Ok(Self {
            dim: self.dim,
            cells,
        })
    }

    /// Append one free nonnegative timestamp to the checker-owned canonical
    /// matrix, preserving the independently derived old constraints.
    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-18", "FR-1012-AC-19")]
    pub(crate) fn append_timestamp_with_budget(
        &self,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let dim = self.dim.checked_add(1).ok_or(ModelKeyError::SizeOverflow)?;
        let count = dim.checked_mul(dim).ok_or(ModelKeyError::SizeOverflow)?;
        let scope = crate::product_action::key_scope::ModelKeyScope::new(identity, budget, cancel);
        scope.work(count)?;
        let mut cells = scope.vector(count)?;
        for left in 0..self.dim {
            for right in 0..self.dim {
                cells.push(match self.cell(left, right) {
                    Some(value) => Some(Self::copy_bound(value, &scope)?),
                    None => None,
                });
            }
            cells.push(match self.cell(left, 0) {
                Some(value) => Some(Self::copy_bound(value, &scope)?),
                None => None,
            });
        }
        let last = count.checked_sub(1).ok_or(ModelKeyError::SizeOverflow)?;
        cells.resize(last, None);
        cells.push(Some(Integer::one()));
        let mut extended = Self { dim, cells };
        if self.is_empty() {
            extended.make_empty();
        }
        Ok(extended)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    pub(crate) fn universe_with_budget(
        dim: usize,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        Self::universe_domains_with_budget(dim, 0, budget, cancel)
    }

    /// The same admitted universe, with only source origins `1..source_end`
    /// permitted to be signed. Proposals and the winner remain nonnegative.
    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    pub(crate) fn universe_with_signed_origins_with_budget(
        dim: usize,
        source_end: usize,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        if source_end > dim {
            return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "source origin domain",
            ));
        }
        Self::universe_domains_with_budget(dim, source_end, budget, cancel)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn universe_domains_with_budget(
        dim: usize,
        source_end: usize,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let count = dim.checked_mul(dim).ok_or(ModelKeyError::SizeOverflow)?;
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(count.checked_add(dim).ok_or(ModelKeyError::SizeOverflow)?)?;
        if dim != 0 {
            scope.integer(&Integer::one())?;
        }
        let mut cells = scope.vector(count)?;
        cells.resize(count, None);
        Ok(Self::universe_in(dim, cells, source_end))
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    pub(crate) fn reindex_with_budget(
        &self,
        clocks: &[usize],
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Result<Self, ZoneError>, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.integer(&Integer::one())?;
        scope.work(self.dim)?;
        for index in 0..self.dim {
            if let Some(value) = self.cell(index, index) {
                scope.integer(value)?;
            }
        }
        self.reindex_in(
            clocks,
            |dim| scope.vector(dim.checked_mul(dim).ok_or(ModelKeyError::SizeOverflow)?),
            |value| Self::copy_bound(value, &scope),
            |amount| scope.work(amount),
        )
    }

    /// Forget strictness in a nonempty canonical DBM. Its numerical bounds
    /// already satisfy every triangle inequality, which remains true after
    /// strictness is forgotten; another shortest-path closure is unnecessary.
    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(crate) fn nonempty_closed_hull(
        &self,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<Option<Self>, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            budget,
            cancel,
        );
        scope.work(self.dim)?;
        let one = Integer::one();
        scope.integer(&one)?;
        for index in 0..self.dim {
            if let Some(value) = self.cell(index, index) {
                scope.integer(value)?;
            }
        }
        if self.is_empty() {
            return Ok(None);
        }
        let mut cells = scope.vector(self.cells.len())?;
        for cell in &self.cells {
            scope.work(1)?;
            cells.push(match cell {
                None => None,
                Some(value) if value.is_even() => {
                    scope.integer(value)?;
                    // An even e has bits(e + 1) <= max(bits(e), 1), including
                    // negative e. Both input policies are admitted above.
                    let limbs = value.magnitude_bits().div_ceil(32).max(1);
                    scope.work(
                        usize::try_from(limbs.checked_mul(4).ok_or(ModelKeyError::SizeOverflow)?)
                            .map_err(|_| ModelKeyError::SizeOverflow)?,
                    )?;
                    let result = value.add_reserved(&one, &mut scope.exact_reservation());
                    scope.poll()?;
                    let value = result.map_err(|error| match error {
                        filament_exact::IntegerReserveError::Denied => ModelKeyError::Denied,
                        filament_exact::IntegerReserveError::Allocation { requested } => {
                            ModelKeyError::Encoding(
                                fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                    requested,
                                },
                            )
                        }
                    })?;
                    scope.integer(&value)?;
                    Some(value)
                }
                Some(value) => Some(Self::copy_bound(value, &scope)?),
            });
        }
        Ok(Some(Self {
            dim: self.dim,
            cells,
        }))
    }
    /// Decode the same encoded bound under an original model-key caller.
    /// The reserved Exact primitives allocate their own actual output blocks;
    /// no intermediate owned integer is copied before its admission.
    #[implements("FR-204-AC-45")]
    pub(crate) fn bound_with_budget(
        &self,
        i: usize,
        j: usize,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<
        Result<Option<(Integer, bool)>, ZoneError>,
        fsl_eval::simulation::model::ModelKeyError,
    > {
        use fsl_eval::simulation::model::ModelKeyError;
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        {
            let scope =
                crate::product_action::key_scope::ModelKeyScope::new(identity, budget, cancel);
            scope.work(1)?;
        }
        if let Err(error) = self.check_clock(i).and_then(|()| self.check_clock(j)) {
            return Ok(Err(error));
        }
        let Some(encoded) = self.cell(i, j) else {
            return Ok(Ok(None));
        };
        let reserved = |error| match error {
            filament_exact::IntegerReserveError::Denied => ModelKeyError::Denied,
            filament_exact::IntegerReserveError::Allocation { requested } => {
                ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested,
                })
            }
        };
        let is_strict = {
            let scope =
                crate::product_action::key_scope::ModelKeyScope::new(identity, budget, cancel);
            scope.integer(encoded)?;
            encoded.is_even()
        };
        let adjusted = if is_strict {
            None
        } else {
            let minus_one = Integer::from(-1_i64);
            {
                let scope =
                    crate::product_action::key_scope::ModelKeyScope::new(identity, budget, cancel);
                scope.integer(&minus_one)?;
                let limbs = encoded.magnitude_bits().div_ceil(32).max(1);
                scope.work(
                    usize::try_from(limbs.checked_mul(4).ok_or(ModelKeyError::SizeOverflow)?)
                        .map_err(|_| ModelKeyError::SizeOverflow)?,
                )?;
            }
            Some(
                encoded
                    .add_reserved(&minus_one, budget)
                    .map_err(&reserved)?,
            )
        };
        let twice = adjusted.as_ref().unwrap_or(encoded);
        let two = Integer::from(2_u64);
        {
            let scope =
                crate::product_action::key_scope::ModelKeyScope::new(identity, budget, cancel);
            scope.integer(twice)?;
            scope.integer(&two)?;
            let limbs = twice.magnitude_bits().div_ceil(32).max(1);
            scope.work(
                usize::try_from(limbs.checked_mul(4).ok_or(ModelKeyError::SizeOverflow)?)
                    .map_err(|_| ModelKeyError::SizeOverflow)?,
            )?;
        }
        let divisor = filament_exact::NonZeroInteger::try_from(&two).expect("two is nonzero");
        let value = twice
            .exact_div_reserved(divisor, budget)
            .map_err(reserved)?;
        {
            let scope =
                crate::product_action::key_scope::ModelKeyScope::new(identity, budget, cancel);
            scope.integer(&value)?;
            scope.poll()?;
        }
        Ok(Ok(Some((value, is_strict))))
    }

    /// The existing bound decoding through reserved owner integer operations.
    pub(crate) fn bound_with<E: From<crate::ReferenceCodecError>>(
        &self,
        i: usize,
        j: usize,
        resources: &mut crate::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(ZoneError) -> E,
    ) -> Result<Option<(Integer, bool)>, E> {
        resources.resource_work(1)?;
        self.check_clock(i).map_err(&shape)?;
        self.check_clock(j).map_err(&shape)?;
        let Some(encoded) = self.cell(i, j) else {
            return Ok(None);
        };
        let is_strict = encoded.is_even();
        let value = if is_strict {
            resources.resource_half(encoded)?
        } else {
            let twice = resources.resource_add(encoded, &Integer::from(-1_i64))?;
            resources.resource_half(&twice)?
        };
        Ok(Some((value, is_strict)))
    }

    /// The same encoded matrix and shortest-path closure as `from_matrix`,
    /// with each integer helper and cell visit admitted by the original scope.
    pub(crate) fn from_matrix_with<E: From<crate::ReferenceCodecError>>(
        dim: usize,
        bounds: Vec<Option<(Integer, bool)>>,
        resources: &mut crate::ReferenceScope<'_, '_, '_, '_>,
        shape: impl Fn(ZoneError) -> E,
    ) -> Result<Self, E> {
        let count = dim
            .checked_mul(dim)
            .ok_or_else(|| resources.resource_overflow())?;
        if bounds.len() != count {
            return Err(shape(ZoneError::MatrixShape {
                cells: bounds.len(),
                dim,
            }));
        }
        let mut cells = resources.resource_vec(count)?;
        for bound in bounds {
            resources.resource_work(1)?;
            cells.push(match bound {
                None => None,
                Some((value, strict)) => {
                    let doubled = resources.resource_add(&value, &value)?;
                    Some(if strict {
                        doubled
                    } else {
                        resources.resource_add(&doubled, &Integer::one())?
                    })
                }
            });
        }
        let mut zone = Self { dim, cells };
        for k in 0..dim {
            resources.resource_work(1)?;
            let index = k * dim + k;
            let tighter = match &zone.cells[index] {
                None => true,
                Some(bound) => resources.resource_compare(&Integer::one(), bound)?.is_lt(),
            };
            if tighter {
                zone.cells[index] = Some(Integer::one());
            }
        }
        for k in 0..dim {
            for i in 0..dim {
                for j in 0..dim {
                    resources.resource_work(1)?;
                    let via = match (zone.cell(i, k), zone.cell(k, j)) {
                        (Some(left), Some(right)) => {
                            let sum = resources.resource_add(left, right)?;
                            Some(if !left.is_even() || !right.is_even() {
                                resources.resource_add(&sum, &Integer::from(-1_i64))?
                            } else {
                                sum
                            })
                        }
                        _ => None,
                    };
                    let tighter = match (&via, zone.cell(i, j)) {
                        (Some(left), Some(right)) => {
                            resources.resource_compare(left, right)?.is_lt()
                        }
                        (Some(_), None) => true,
                        _ => false,
                    };
                    if tighter {
                        zone.cells[i * dim + j] = via;
                    }
                }
            }
        }
        let mut empty = false;
        for k in 0..dim {
            resources.resource_work(1)?;
            if let Some(bound) = zone.cell(k, k) {
                if resources.resource_compare(bound, &Integer::one())?.is_lt() {
                    empty = true;
                    break;
                }
            }
        }
        if empty {
            for cell in &mut zone.cells {
                resources.resource_work(1)?;
                *cell = Some(Integer::zero());
            }
        }
        Ok(zone)
    }
}

/// A zone: a conjunction of `x_i - x_j ≺ c` over the reference clock and
/// `dim - 1` clocks, as an encoded difference-bound matrix. Its order is an
/// arbitrary total one, for keying.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Zone<W: Exact = Integer> {
    dim: usize,
    cells: Vec<Cell<W>>,
}

/// A zone operation named an index or shape the zone does not have.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ZoneError {
    /// A clock index at or above the zone's dimension.
    #[error("clock {clock} is outside a zone of dimension {dim}")]
    ClockOutOfRange {
        /// The index named.
        clock: usize,
        /// The zone's dimension.
        dim: usize,
    },
    /// A clock reindexing omitted the reference clock.
    #[error("clock reindexing must start with the reference clock")]
    MissingReferenceClock,
    /// A reset of the reference clock, which is fixed at 0.
    #[error("the reference clock cannot be reset")]
    ResetReferenceClock,
    /// A carry or reset assignment to the reference clock.
    #[error("the reference clock cannot be reassigned")]
    ReassignReferenceClock,
    /// A clock is assigned more than once by one simultaneous update.
    #[error("clock {clock} is assigned more than once")]
    DuplicateAssignment {
        /// The clock assigned more than once.
        clock: usize,
    },
    /// Two zones of different dimensions were compared.
    #[error("zones of dimension {left} and {right} cannot be compared")]
    DimensionMismatch {
        /// The receiver's dimension.
        left: usize,
        /// The argument's dimension.
        right: usize,
    },
    /// Extrapolation constants whose length is not the zone's clock count.
    #[error("extrapolation constants for {max} clocks over {clocks} clocks")]
    ExtrapolationLength {
        /// Clocks named by the constants.
        max: usize,
        /// The zone's clock count.
        clocks: usize,
    },
    /// A bounded subtraction of the reference clock, which is fixed at 0.
    #[error("the reference clock cannot be subtracted from")]
    SubtractReferenceClock,
    /// A bounded subtraction whose amount is negative, whose ceiling is not
    /// positive, or whose amount is above its ceiling.
    #[error("a bounded subtraction needs 0 <= amount <= ceiling and 0 < ceiling")]
    InvalidSubtractionRange,
    /// A diagonal over the reference clock or over one clock twice.
    #[error("x{left} - x{right} is not a diagonal of two distinct clocks")]
    NotDiagonal {
        /// The clock on the left.
        left: usize,
        /// The clock on the right.
        right: usize,
    },
    /// A negative refined-region ceiling.
    #[error("clock {clock} has a negative ceiling")]
    NegativeCeiling {
        /// The clock whose ceiling is negative.
        clock: usize,
    },
    /// A zone that admits a negative clock value, which refined regions
    /// (over non-negative valuations) do not cover.
    #[error("clock {clock} may be negative in a zone read as non-negative")]
    NegativeClockValue {
        /// The clock that may be negative.
        clock: usize,
    },
    /// A matrix whose cell count is not its dimension squared.
    #[error("{cells} bounds cannot form a zone of dimension {dim}")]
    MatrixShape {
        /// The bounds given.
        cells: usize,
        /// The dimension named.
        dim: usize,
    },
    /// LU bounds whose length is not the zone's clock count.
    #[error("LU bounds for {lower} lower and {upper} upper clocks over {clocks} clocks")]
    LuLength {
        /// Clocks named by the lower bounds.
        lower: usize,
        /// Clocks named by the upper bounds.
        upper: usize,
        /// The zone's clock count.
        clocks: usize,
    },
}

/// `(c, <=)` encoded.
fn non_strict<W: Exact>(c: &W) -> W {
    c.plus(c).plus(&W::of(1))
}

/// `(c, <)` encoded.
fn strict<W: Exact>(c: &W) -> W {
    c.plus(c)
}

/// `(0, <=)`, the bound every diagonal entry of a non-empty zone holds.
fn zero_le<W: Exact>() -> Cell<W> {
    Some(W::of(1))
}

/// The sum of two bounds: values add, and the sum is strict when either
/// is. With `e = 2c + n` (`n` 1 for `<=`), `e1 + e2 - (n1 | n2)`.
fn plus<W: Exact>(a: &Cell<W>, b: &Cell<W>) -> Cell<W> {
    let (Some(a), Some(b)) = (a, b) else {
        return None;
    };
    let either_non_strict = !a.even() || !b.even();
    let sum = a.plus(b);
    Some(if either_non_strict {
        sum.minus(&W::of(1))
    } else {
        sum
    })
}

/// Whether `a` is strictly tighter than `b`.
fn tighter<W: Exact>(a: &Cell<W>, b: &Cell<W>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a < b,
        (Some(_), None) => true,
        (None, _) => false,
    }
}

impl<W: Exact> Zone<W> {
    /// The zone holding only the valuation with every clock 0.
    pub fn zero(dim: usize) -> Self {
        Self {
            dim,
            cells: vec![zero_le(); dim * dim],
        }
    }

    /// The zone of every valuation with every clock non-negative.
    #[implements("FSpec-FR-725-AC-16")]
    pub fn universe(dim: usize) -> Self {
        Self::universe_in(dim, vec![None; dim * dim], 0)
    }

    #[implements("FSpec-FR-725-AC-16")]
    fn universe_in(dim: usize, cells: Vec<Cell<W>>, source_end: usize) -> Self {
        let mut zone = Self { dim, cells };
        for k in 0..dim {
            zone.cells[k * dim + k] = zero_le();
            if k == 0 || k >= source_end {
                zone.cells[k] = zero_le();
            }
        }
        zone
    }

    /// The zone of the matrix `bounds`, row-major, each `x_i - x_j ≺ c` as
    /// `Some((c, strict))` or `None` for `∞`, closed to canonical form: how
    /// a certificate written by another DBM implementation is read.
    ///
    /// # Errors
    ///
    /// [`ZoneError::MatrixShape`] when there are not `dim * dim` bounds.
    pub fn from_matrix(
        dim: usize,
        bounds: impl IntoIterator<Item = Option<(W, bool)>>,
    ) -> Result<Self, ZoneError> {
        let cells: Vec<Cell<W>> = bounds
            .into_iter()
            .map(|bound| {
                bound.map(|(value, is_strict)| {
                    if is_strict {
                        strict(&value)
                    } else {
                        non_strict(&value)
                    }
                })
            })
            .collect();
        if cells.len() != dim.saturating_mul(dim) {
            return Err(ZoneError::MatrixShape {
                cells: cells.len(),
                dim,
            });
        }
        let mut zone = Self { dim, cells };
        zone.close();
        Ok(zone)
    }

    /// A zone that stores `bounds` as given, `Some((c, strict))` or `None` for
    /// `∞`, in this type's `2c` and `2c + 1` encoding. Nothing is derived: no
    /// closure runs, so the matrix is canonical only when the caller supplied
    /// it closed (see [`Self::is_canonical`]).
    ///
    /// # Errors
    ///
    /// [`ZoneError::MatrixShape`] when there are not `dim * dim` bounds.
    pub fn from_stored_bounds(
        dim: usize,
        bounds: impl IntoIterator<Item = Option<(W, bool)>>,
    ) -> Result<Self, ZoneError> {
        let cells: Vec<Cell<W>> = bounds
            .into_iter()
            .map(|bound| {
                bound.map(|(value, is_strict)| {
                    if is_strict {
                        strict(&value)
                    } else {
                        non_strict(&value)
                    }
                })
            })
            .collect();
        if cells.len() != dim.saturating_mul(dim) {
            return Err(ZoneError::MatrixShape {
                cells: cells.len(),
                dim,
            });
        }
        Ok(Self { dim, cells })
    }

    /// Whether the stored matrix has `dim * dim` cells and is its own
    /// shortest-path closure, as every zone made by this type's operations is.
    /// A certificate checker refuses a node zone that is not.
    pub fn is_canonical(&self) -> bool {
        if self.cells.len() != self.dim.saturating_mul(self.dim) {
            return false;
        }
        let mut closed = self.clone();
        closed.close();
        closed == *self
    }

    /// The dimension: the clock count plus the reference clock.
    pub fn dim(&self) -> usize {
        self.dim
    }

    /// Reindex a closed zone to a list of clocks in the old zone. The
    /// reference clock stays first; repeated indices intentionally alias
    /// one valuation in the resulting product.
    #[implements("FSpec-FR-725-AC-16")]
    pub fn reindex(&self, clocks: &[usize]) -> Result<Self, ZoneError> {
        let result = self.reindex_in::<std::convert::Infallible>(
            clocks,
            |dim| Ok(Vec::with_capacity(dim * dim)),
            |value| Ok(value.clone()),
            |_| Ok(()),
        );
        match result {
            Ok(result) => result,
            Err(never) => match never {},
        }
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn reindex_in<E>(
        &self,
        clocks: &[usize],
        mut vector: impl FnMut(usize) -> Result<Vec<Cell<W>>, E>,
        mut copy: impl FnMut(&W) -> Result<W, E>,
        mut work: impl FnMut(usize) -> Result<(), E>,
    ) -> Result<Result<Self, ZoneError>, E> {
        work(clocks.len())?;
        if clocks.first() != Some(&0) {
            return Ok(Err(ZoneError::MissingReferenceClock));
        }
        for &clock in clocks {
            if let Err(error) = self.check_clock(clock) {
                return Ok(Err(error));
            }
        }
        let dim = clocks.len();
        let mut cells = vector(dim)?;
        work(self.dim)?;
        let empty = self.is_empty();
        for &old_i in clocks {
            for &old_j in clocks {
                work(1)?;
                cells.push(if empty {
                    Some(copy(&W::of(-2))?)
                } else if old_i == old_j {
                    Some(copy(&W::of(1))?)
                } else {
                    self.cell(old_i, old_j)
                        .as_ref()
                        .map(&mut copy)
                        .transpose()?
                });
            }
        }
        Ok(Ok(Self { dim, cells }))
    }

    /// Add clocks fixed at zero, retaining all existing clock relations.
    pub fn append_zero_clocks(&self, count: usize) -> Self {
        let mut clocks: Vec<_> = (0..self.dim).collect();
        clocks.extend(std::iter::repeat_n(0, count));
        self.reindex(&clocks)
            .expect("the generated clock indices belong to this zone")
    }

    /// Translate selected clocks by one shared amount, preserving all
    /// difference relations exactly.
    pub fn translate_clocks(&mut self, clocks: &[usize], amount: &W) -> Result<(), ZoneError> {
        let mut selected = vec![false; self.dim];
        for &clock in clocks {
            self.check_clock(clock)?;
            if clock == 0 {
                return Err(ZoneError::ReassignReferenceClock);
            }
            selected[clock] = true;
        }
        let delta = amount.plus(amount);
        let negative_delta = delta.negated();
        let before = self.clone();
        for i in 0..self.dim {
            for j in 0..self.dim {
                let shift = match (selected[i], selected[j]) {
                    (true, false) => &delta,
                    (false, true) => &negative_delta,
                    _ => continue,
                };
                self.cells[i * self.dim + j] =
                    before.cell(i, j).as_ref().map(|bound| bound.plus(shift));
            }
        }
        Ok(())
    }

    /// Let selected clocks elapse together while all other clocks stay
    /// fixed, retaining their exact cross-clock correlation.
    pub fn up_clocks(&mut self, clocks: &[usize]) -> Result<(), ZoneError> {
        let mut selected = vec![false; self.dim];
        for &clock in clocks {
            self.check_clock(clock)?;
            if clock == 0 {
                return Err(ZoneError::SubtractReferenceClock);
            }
            selected[clock] = true;
        }
        for i in 0..self.dim {
            if !selected[i] {
                continue;
            }
            self.cells[i * self.dim] = None;
            for (j, is_selected) in selected.iter().enumerate() {
                if !is_selected {
                    self.cells[i * self.dim + j] = None;
                }
            }
        }
        self.close();
        Ok(())
    }

    /// The bound on `x_i - x_j` as `(c, strict)`, or `None` for `∞`.
    pub fn bound(&self, i: usize, j: usize) -> Result<Option<(W, bool)>, ZoneError> {
        self.check_clock(i)?;
        self.check_clock(j)?;
        Ok(self.cell(i, j).as_ref().map(|e| {
            let is_strict = e.even();
            let twice = if is_strict {
                e.clone()
            } else {
                e.minus(&W::of(1))
            };
            (twice.halved(), is_strict)
        }))
    }

    fn cell(&self, i: usize, j: usize) -> &Cell<W> {
        &self.cells[i * self.dim + j]
    }

    fn check_clock(&self, clock: usize) -> Result<(), ZoneError> {
        if clock < self.dim {
            Ok(())
        } else {
            Err(ZoneError::ClockOutOfRange {
                clock,
                dim: self.dim,
            })
        }
    }

    fn check_dim(&self, other: &Self) -> Result<(), ZoneError> {
        if self.dim == other.dim {
            Ok(())
        } else {
            Err(ZoneError::DimensionMismatch {
                left: self.dim,
                right: other.dim,
            })
        }
    }

    /// Replace the matrix by the one empty form: every entry `(0, <)`.
    fn make_empty(&mut self) {
        let empty = Some(strict(&W::of(0)));
        self.cells
            .iter_mut()
            .for_each(|cell| cell.clone_from(&empty));
    }

    /// Whether the zone holds no valuation: some diagonal entry of the
    /// canonical matrix is tighter than `(0, <=)`.
    pub fn is_empty(&self) -> bool {
        (0..self.dim).any(|k| tighter(self.cell(k, k), &zero_le()))
    }

    /// Canonical form by shortest-path closure; an empty zone takes the
    /// one empty form.
    pub fn close(&mut self) {
        let dim = self.dim;
        // `x_k - x_k` is 0: no diagonal entry is looser than `(0, <=)`.
        for k in 0..dim {
            if tighter(&zero_le(), self.cell(k, k)) {
                self.cells[k * dim + k] = zero_le();
            }
        }
        for k in 0..dim {
            for i in 0..dim {
                for j in 0..dim {
                    let via = plus(self.cell(i, k), self.cell(k, j));
                    if tighter(&via, self.cell(i, j)) {
                        self.cells[i * dim + j] = via;
                    }
                }
            }
        }
        if self.is_empty() {
            self.make_empty();
        }
    }

    /// Intersect a canonical zone with `x_i - x_j ≺ value` (`strict` for
    /// `<`), leaving it canonical.
    #[implements("FR-245-AC-4")]
    pub fn constrain(
        &mut self,
        i: usize,
        j: usize,
        value: &W,
        strict_bound: bool,
    ) -> Result<(), ZoneError> {
        self.constrain_with(
            i,
            j,
            value,
            strict_bound,
            |zone| Ok(zone.clone()),
            |error| error,
        )
    }

    /// The same intersection, requesting a copy only when closure needs one.
    /// Redundant or immediately inconsistent bounds do not copy the matrix.
    #[implements("FR-245-AC-4", "FR-204-AC-45")]
    pub(crate) fn constrain_with<E>(
        &mut self,
        i: usize,
        j: usize,
        value: &W,
        strict_bound: bool,
        mut fork: impl FnMut(&Self) -> Result<Self, E>,
        shape: impl Fn(ZoneError) -> E,
    ) -> Result<(), E> {
        self.check_clock(i).map_err(&shape)?;
        self.check_clock(j).map_err(&shape)?;
        let new = Some(if strict_bound {
            strict(value)
        } else {
            non_strict(value)
        });
        if self.is_empty() || !tighter(&new, self.cell(i, j)) {
            return Ok(());
        }
        if tighter(&plus(self.cell(j, i), &new), &zero_le()) {
            self.make_empty();
            return Ok(());
        }
        let dim = self.dim;
        let previous = fork(self)?;
        for a in 0..dim {
            for b in 0..dim {
                let via = plus(&plus(previous.cell(a, i), &new), previous.cell(j, b));
                if tighter(&via, previous.cell(a, b)) {
                    self.cells[a * dim + b] = via;
                }
            }
        }
        Ok(())
    }

    /// Reset `clock` to `value` in a canonical zone, leaving it canonical.
    pub fn reset(&mut self, clock: usize, value: &W) -> Result<(), ZoneError> {
        self.check_clock(clock)?;
        if clock == 0 {
            return Err(ZoneError::ResetReferenceClock);
        }
        if self.is_empty() {
            return Ok(());
        }
        let dim = self.dim;
        let to = Some(non_strict(value));
        let from = Some(non_strict(&value.negated()));
        for k in 0..dim {
            if k == clock {
                continue;
            }
            self.cells[clock * dim + k] = plus(&to, self.cell(0, k));
            self.cells[k * dim + clock] = plus(self.cell(k, 0), &from);
        }
        Ok(())
    }

    /// Apply simultaneous carried-clock copies and constant resets.
    /// `carries` contains `(target, source)` zone clock indices; `resets`
    /// contains `(target, value)` pairs. Unassigned clocks retain their
    /// value. All sources are read from the pre-update zone.
    pub fn assign_clocks(
        &mut self,
        carries: &[(usize, usize)],
        resets: &[(usize, W)],
    ) -> Result<(), ZoneError> {
        #[derive(Clone)]
        enum Value<W> {
            Clock(usize),
            Constant(W),
        }

        let mut values: Vec<Value<W>> = (0..self.dim).map(Value::Clock).collect();
        let mut assigned = vec![false; self.dim];
        for &(target, source) in carries {
            self.check_clock(target)?;
            self.check_clock(source)?;
            if target == 0 {
                return Err(ZoneError::ReassignReferenceClock);
            }
            if assigned[target] {
                return Err(ZoneError::DuplicateAssignment { clock: target });
            }
            assigned[target] = true;
            values[target] = Value::Clock(source);
        }
        for (target, value) in resets {
            self.check_clock(*target)?;
            if *target == 0 {
                return Err(ZoneError::ReassignReferenceClock);
            }
            if assigned[*target] {
                return Err(ZoneError::DuplicateAssignment { clock: *target });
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
                    (Value::Clock(a), Value::Clock(b)) => before.cell(*a, *b).clone(),
                    (Value::Clock(a), Value::Constant(b)) => {
                        plus(before.cell(*a, 0), &Some(non_strict(&b.negated())))
                    }
                    (Value::Constant(a), Value::Clock(b)) => {
                        plus(&Some(non_strict(a)), before.cell(0, *b))
                    }
                    (Value::Constant(a), Value::Constant(b)) => Some(non_strict(&a.minus(b))),
                };
                self.cells[i * self.dim + j] = bound;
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
        resets: &[(usize, W)],
    ) -> Result<Self, ZoneError> {
        #[derive(Clone)]
        enum Value<W> {
            Clock(usize),
            Constant(W),
        }

        let mut values: Vec<Value<W>> = (0..self.dim).map(Value::Clock).collect();
        let mut assigned = vec![false; self.dim];
        for &(target, source) in carries {
            self.check_clock(target)?;
            self.check_clock(source)?;
            if target == 0 {
                return Err(ZoneError::ReassignReferenceClock);
            }
            if assigned[target] {
                return Err(ZoneError::DuplicateAssignment { clock: target });
            }
            assigned[target] = true;
            values[target] = Value::Clock(source);
        }
        for (target, value) in resets {
            self.check_clock(*target)?;
            if *target == 0 {
                return Err(ZoneError::ReassignReferenceClock);
            }
            if assigned[*target] {
                return Err(ZoneError::DuplicateAssignment { clock: *target });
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
                let Some((bound, strict_bound)) = self.bound(i, j)? else {
                    continue;
                };
                match (&values[i], &values[j]) {
                    (Value::Clock(a), Value::Clock(b)) => {
                        preimage.constrain(*a, *b, &bound, strict_bound)?;
                    }
                    (Value::Clock(a), Value::Constant(b)) => {
                        let shifted = bound.plus(b);
                        preimage.constrain(*a, 0, &shifted, strict_bound)?;
                    }
                    (Value::Constant(a), Value::Clock(b)) => {
                        let shifted = bound.minus(a);
                        preimage.constrain(0, *b, &shifted, strict_bound)?;
                    }
                    (Value::Constant(a), Value::Constant(b)) => {
                        let actual = a.minus(b);
                        let satisfies = if strict_bound {
                            actual < bound
                        } else {
                            actual <= bound
                        };
                        if !satisfies {
                            preimage.make_empty();
                            return Ok(preimage);
                        }
                    }
                }
            }
        }
        Ok(preimage)
    }

    /// Free `clock` in a canonical zone: every constraint on it is dropped
    /// but `clock >= 0`, leaving it canonical. With the reset value
    /// constrained first, this is the inverse image of a reset.
    pub fn free(&mut self, clock: usize) -> Result<(), ZoneError> {
        self.check_clock(clock)?;
        if clock == 0 {
            return Err(ZoneError::ResetReferenceClock);
        }
        if self.is_empty() {
            return Ok(());
        }
        let dim = self.dim;
        for k in 0..dim {
            if k == clock {
                continue;
            }
            self.cells[clock * dim + k] = None;
            self.cells[k * dim + clock] = self.cell(k, 0).clone();
        }
        self.cells[clock] = zero_le();
        Ok(())
    }

    /// Let time elapse in a canonical zone: every clock's upper bound
    /// against the reference clock becomes `∞`.
    pub fn up(&mut self) {
        if self.is_empty() {
            return;
        }
        for k in 1..self.dim {
            self.cells[k * self.dim] = None;
        }
    }

    /// The valuations from which time elapsing reaches this canonical zone:
    /// every clock's lower bound against the reference clock is dropped to
    /// what the other clocks' differences imply, left canonical.
    pub fn down(&mut self) {
        if self.is_empty() {
            return;
        }
        let dim = self.dim;
        for i in 1..dim {
            let mut lower = zero_le();
            for j in 1..dim {
                if tighter(self.cell(j, i), &lower) {
                    lower.clone_from(self.cell(j, i));
                }
            }
            self.cells[i] = lower;
        }
        self.close();
    }

    /// This canonical zone without canonical `other`, as disjoint canonical
    /// zones: each the part outside one more of `other`'s bounds.
    ///
    /// # Errors
    ///
    /// [`ZoneError::DimensionMismatch`] for zones of different dimensions.
    pub fn minus(&self, other: &Self) -> Result<Vec<Self>, ZoneError> {
        self.check_dim(other)?;
        if other.is_empty() || self.is_empty() {
            return Ok(if self.is_empty() {
                Vec::new()
            } else {
                vec![self.clone()]
            });
        }
        let mut pieces = Vec::new();
        let mut rest = self.clone();
        for i in 0..self.dim {
            for j in (0..self.dim).filter(|&j| j != i) {
                let Some((value, is_strict)) = other.bound(i, j)? else {
                    continue;
                };
                // Not `x_i - x_j ≺ c`: `x_j - x_i ≺' -c`, `<` for `<=`.
                let mut outside = rest.clone();
                outside.constrain(j, i, &value.negated(), !is_strict)?;
                if !outside.is_empty() {
                    pieces.push(outside);
                }
                rest.constrain(i, j, &value, is_strict)?;
                if rest.is_empty() {
                    return Ok(pieces);
                }
            }
        }
        Ok(pieces)
    }

    /// Whether this canonical zone includes canonical `other`.
    pub fn includes(&self, other: &Self) -> Result<bool, ZoneError> {
        self.check_dim(other)?;
        if other.is_empty() {
            return Ok(true);
        }
        if self.is_empty() {
            return Ok(false);
        }
        Ok(self
            .cells
            .iter()
            .zip(&other.cells)
            .all(|(mine, theirs)| !tighter(mine, theirs)))
    }

    /// The classical `Extra_M` extrapolation (Behrmann, Bouyer, Larsen and
    /// Pelánek) of a canonical zone, left canonical: entry `k` of `max` is
    /// clock `k + 1`'s largest constant, `None` for a clock no constant is
    /// compared with. A bound `x_i - x_j ≺ c` with `c > M_i` becomes `∞`,
    /// and one with `c < -M_j` becomes `< -M_j`, so the zones a run reaches
    /// are finitely many (FR-237's fresh exploration).
    pub fn extrapolate(&mut self, max: &[Option<W>]) -> Result<(), ZoneError> {
        let clocks = self.dim.saturating_sub(1);
        if max.len() != clocks {
            return Err(ZoneError::ExtrapolationLength {
                max: max.len(),
                clocks,
            });
        }
        if self.is_empty() {
            return Ok(());
        }
        let ceiling = |k: usize| if k == 0 { None } else { max[k - 1].as_ref() };
        let dim = self.dim;
        for i in 0..dim {
            for j in (0..dim).filter(|&j| j != i) {
                let Some((value, _)) = self.bound(i, j)? else {
                    continue;
                };
                let above = match ceiling(i) {
                    Some(m) => &value > m,
                    None => i != 0,
                };
                let below = match ceiling(j) {
                    Some(m) => value < m.negated(),
                    None => j != 0 && value < W::of(0),
                };
                if above {
                    self.cells[i * dim + j] = None;
                } else if below {
                    let m = ceiling(j).cloned().unwrap_or_else(|| W::of(0));
                    self.cells[i * dim + j] = Some(strict(&m.negated()));
                }
            }
        }
        self.close();
        Ok(())
    }

    /// Whether this canonical zone is covered by canonical `target` under
    /// the aLU simulation: `self ⊆ aLU(target)` (Herbreteau, Srivathsan and
    /// Walukiewicz). It fails exactly when some clocks `x != y` have
    /// `self[0][x] >= (-U_x, <=)`, `target[y][x] < self[y][x]` and
    /// `target[y][x] + (-L_y, <) < self[0][x]`.
    pub fn alu_covered_by(&self, target: &Self, lu: &LuBounds<W>) -> Result<bool, ZoneError> {
        self.check_dim(target)?;
        let clocks = self.dim.saturating_sub(1);
        if lu.lower.len() != clocks || lu.upper.len() != clocks {
            return Err(ZoneError::LuLength {
                lower: lu.lower.len(),
                upper: lu.upper.len(),
                clocks,
            });
        }
        if self.is_empty() {
            return Ok(true);
        }
        if target.is_empty() {
            return Ok(false);
        }
        // `(-U_x, <=)` and `(-L_y, <)`; `-(-∞)` is `∞`.
        let bound_of = |bounds: &[Option<W>], k: usize, encode: fn(&W) -> W| {
            if k == 0 {
                Some(encode(&W::of(0)))
            } else {
                bounds[k - 1].as_ref().map(|c| encode(&c.negated()))
            }
        };
        for x in 0..self.dim {
            let minus_u = bound_of(&lu.upper, x, non_strict);
            if tighter(self.cell(0, x), &minus_u) {
                continue;
            }
            for y in (0..self.dim).filter(|&y| y != x) {
                let minus_l = bound_of(&lu.lower, y, strict);
                if tighter(target.cell(y, x), self.cell(y, x))
                    && tighter(&plus(target.cell(y, x), &minus_l), self.cell(0, x))
                {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }
}

/// A declared diagonal predicate `x_left - x_right ≺ value` (`<` when
/// `strict`) of the task product (FR-418): both sides are real clocks, and a
/// refined region keeps the predicate's truth value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DiagonalPredicate<W: Exact = Integer> {
    /// The clock `x_i` on the left of the difference.
    pub left: usize,
    /// The clock `x_j` on the right of the difference.
    pub right: usize,
    /// The constant `c`.
    pub value: W,
    /// Whether the comparison is `<` rather than `<=`.
    pub strict: bool,
}

/// Where one clock lies against its ceiling `M`: exactly the integer `k`,
/// strictly between `k` and `k + 1`, or above `M`.
#[derive(Clone)]
enum Place<W> {
    Whole,
    Open(W),
    Saturated,
}

/// The outcome of a region-coverage test.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Coverage {
    /// Every region the successor meets lies in the target.
    Covered,
    /// Some region the successor meets is not in the target.
    NotCovered,
    /// The work budget or a cancel ended the test first. Never covered.
    Exhausted,
}

/// What the caller knows of a coverage target.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TargetShape {
    /// Nothing: test each region the successor meets.
    Arbitrary,
    /// The target is a union of whole refined regions, so coverage is plain
    /// inclusion.
    UnionOfRegions,
}

/// A refined region in the making and the part of the zone inside it.
type Cut<W> = (Zone<W>, Zone<W>);

/// The task product's bounded subtraction, diagonal guard and finite refined
/// regions (FR-418 "refined regions"), checker-owned: none of it is read from
/// the engine's DBM.
impl<W: Exact> Zone<W> {
    /// Apply the bounded subtraction `clock := clock - amount` under the
    /// guard `amount <= clock <= ceiling` to a canonical zone, leaving it
    /// canonical. Valuations outside the guard have no successor, so the
    /// zone is first intersected with the guard (it may become empty); the
    /// clock's row then moves down by `amount` and its column up by it.
    ///
    /// # Errors
    ///
    /// [`ZoneError::ClockOutOfRange`] for a clock outside the zone,
    /// [`ZoneError::SubtractReferenceClock`] for the reference clock, and
    /// [`ZoneError::InvalidSubtractionRange`] for a negative `amount`, a
    /// non-positive `ceiling` or an `amount` above `ceiling`. The zone is
    /// unchanged on error.
    pub fn subtract_bounded(
        &mut self,
        clock: usize,
        amount: &W,
        ceiling: &W,
    ) -> Result<(), ZoneError> {
        self.check_clock(clock)?;
        if clock == 0 {
            return Err(ZoneError::SubtractReferenceClock);
        }
        let zero = W::of(0);
        if *amount < zero || *ceiling <= zero || amount > ceiling {
            return Err(ZoneError::InvalidSubtractionRange);
        }
        if self.is_empty() {
            return Ok(());
        }
        self.constrain(0, clock, &amount.negated(), false)?;
        self.constrain(clock, 0, ceiling, false)?;
        if self.is_empty() {
            return Ok(());
        }
        let down = Some(non_strict(&amount.negated()));
        let up = Some(non_strict(amount));
        let before = self.clone();
        let dim = self.dim;
        for k in (0..dim).filter(|&k| k != clock) {
            self.cells[clock * dim + k] = plus(before.cell(clock, k), &down);
            self.cells[k * dim + clock] = plus(before.cell(k, clock), &up);
        }
        Ok(())
    }

    /// Intersect a canonical zone with the diagonal guard
    /// `x_left - x_right ≺ value`, leaving it canonical. Unlike
    /// [`Zone::constrain`] both sides must be real clocks.
    ///
    /// # Errors
    ///
    /// [`ZoneError::NotDiagonal`] when a side is the reference clock or the
    /// two sides are one clock, and [`ZoneError::ClockOutOfRange`] for a
    /// clock outside the zone.
    pub fn constrain_diagonal(
        &mut self,
        left: usize,
        right: usize,
        value: &W,
        strict_bound: bool,
    ) -> Result<(), ZoneError> {
        self.check_clock(left)?;
        self.check_clock(right)?;
        if left == 0 || right == 0 || left == right {
            return Err(ZoneError::NotDiagonal { left, right });
        }
        self.constrain(left, right, value, strict_bound)
    }

    /// A region and the part of the zone inside it, both cut by each
    /// `(i, j, value, strict)` bound, or `None` when the zone part is empty.
    fn narrowed(
        (region, meet): &Cut<W>,
        bounds: &[(usize, usize, &W, bool)],
    ) -> Result<Option<Cut<W>>, ZoneError> {
        let (mut region, mut meet) = (region.clone(), meet.clone());
        for &(i, j, value, strict_bound) in bounds {
            meet.constrain(i, j, value, strict_bound)?;
            if meet.is_empty() {
                return Ok(None);
            }
            region.constrain(i, j, value, strict_bound)?;
        }
        Ok(Some((region, meet)))
    }

    /// The refined regions this canonical zone meets, each as a canonical
    /// zone, sorted and without repeats. A refined region (FR-418) keeps,
    /// for each clock up to its ceiling, the integer part, whether the
    /// fractional part is zero and the order of the fractional parts; keeps
    /// the truth of every declared diagonal predicate; and puts every value
    /// above a ceiling in one saturated class. `ceilings[k]` is clock
    /// `k + 1`'s ceiling.
    ///
    /// The union of the result is the zone closed under the refined-region
    /// relation. A region is its own and only normal form, so normalizing
    /// each result again returns it unchanged.
    ///
    /// The zone must hold only non-negative clock values, as every zone
    /// made by [`Zone::zero`], [`Zone::universe`] and the operations here
    /// does; a zone read by [`Zone::from_matrix`] that admits a negative
    /// clock is refused rather than silently cut at 0.
    ///
    /// The result can hold one zone per region, so its size is exponential
    /// in the clock count in the worst case; [`Zone::region_covers`] stops
    /// early and takes a work budget.
    ///
    /// # Errors
    ///
    /// [`ZoneError::ExtrapolationLength`] for ceilings not one per clock,
    /// [`ZoneError::NegativeCeiling`] for a negative ceiling,
    /// [`ZoneError::NotDiagonal`] or [`ZoneError::ClockOutOfRange`] for a
    /// predicate that is not over two distinct real clocks of the zone, and
    /// [`ZoneError::NegativeClockValue`] for a zone admitting a negative
    /// clock.
    pub fn region_normalize(
        &self,
        ceilings: &[W],
        diagonals: &[DiagonalPredicate<W>],
    ) -> Result<Vec<Self>, ZoneError> {
        let mut regions = Vec::new();
        self.walk_regions(ceilings, diagonals, &mut || true, &mut |region| {
            regions.push(region.clone());
            Ok(true)
        })?;
        regions.sort();
        regions.dedup();
        Ok(regions)
    }

    /// [`Zone::region_normalize`] under a work budget: `charge` is called
    /// once per elementary step, and `Ok(None)` means it answered `false`
    /// first, so the regions are not all known.
    ///
    /// # Errors
    ///
    /// Those of [`Zone::region_normalize`].
    pub fn region_normalize_charged(
        &self,
        ceilings: &[W],
        diagonals: &[DiagonalPredicate<W>],
        charge: &mut dyn FnMut() -> bool,
    ) -> Result<Option<Vec<Self>>, ZoneError> {
        let mut regions = Vec::new();
        let flow = self.walk_regions(ceilings, diagonals, charge, &mut |region| {
            regions.push(region.clone());
            Ok(true)
        })?;
        if matches!(flow, Flow::Exhausted) {
            return Ok(None);
        }
        regions.sort();
        regions.dedup();
        Ok(Some(regions))
    }

    /// Whether this canonical zone, closed under the refined-region
    /// relation, is included in canonical `target`: every refined region
    /// this zone meets lies wholly in `target` (FR-418's coverage of a
    /// successor by its target node).
    ///
    /// With `TargetShape::Arbitrary` the regions are walked one at a time
    /// and the walk stops at the first region `target` does not include.
    /// With `TargetShape::UnionOfRegions` the caller states that `target`
    /// is a union of whole regions (the checker establishes it for a
    /// certificate node's zone), and the answer is the plain inclusion of
    /// `self` in `target`, with no region walked. Stating it of a target
    /// that is not such a union can accept a successor whose closure is
    /// not covered.
    ///
    /// `charge` is called once per elementary step, before it; when it
    /// returns `false` the test stops with `Coverage::Exhausted`, which
    /// is never an acceptance. A work budget and a cancel flag both fit.
    ///
    /// # Errors
    ///
    /// [`ZoneError::DimensionMismatch`] for zones of different dimensions,
    /// and those of [`Zone::region_normalize`].
    pub fn region_covers(
        &self,
        target: &Self,
        ceilings: &[W],
        diagonals: &[DiagonalPredicate<W>],
        shape: TargetShape,
        charge: &mut dyn FnMut() -> bool,
    ) -> Result<Coverage, ZoneError> {
        self.check_dim(target)?;
        self.check_regions(ceilings, diagonals)?;
        if self.is_empty() {
            return Ok(Coverage::Covered);
        }
        if shape == TargetShape::UnionOfRegions {
            if !charge() {
                return Ok(Coverage::Exhausted);
            }
            return Ok(if target.includes(self)? {
                Coverage::Covered
            } else {
                Coverage::NotCovered
            });
        }
        let flow = self.walk_regions(ceilings, diagonals, charge, &mut |region| {
            target.includes(region)
        })?;
        Ok(match flow {
            Flow::Continue => Coverage::Covered,
            Flow::Stop => Coverage::NotCovered,
            Flow::Exhausted => Coverage::Exhausted,
        })
    }

    /// The checks `region_normalize` and `region_covers` share.
    fn check_regions(
        &self,
        ceilings: &[W],
        diagonals: &[DiagonalPredicate<W>],
    ) -> Result<(), ZoneError> {
        let clocks = self.dim.saturating_sub(1);
        if ceilings.len() != clocks {
            return Err(ZoneError::ExtrapolationLength {
                max: ceilings.len(),
                clocks,
            });
        }
        for (k, ceiling) in ceilings.iter().enumerate() {
            if *ceiling < W::of(0) {
                return Err(ZoneError::NegativeCeiling { clock: k + 1 });
            }
        }
        for predicate in diagonals {
            self.check_clock(predicate.left)?;
            self.check_clock(predicate.right)?;
            if predicate.left == 0 || predicate.right == 0 || predicate.left == predicate.right {
                return Err(ZoneError::NotDiagonal {
                    left: predicate.left,
                    right: predicate.right,
                });
            }
        }
        if !self.is_empty() {
            for clock in 1..self.dim {
                // `0 - x_k ≺ c` with `c > 0` or `(0, <=)` loosened admits a
                // negative `x_k`.
                if tighter(&zero_le(), self.cell(0, clock)) {
                    return Err(ZoneError::NegativeClockValue { clock });
                }
            }
        }
        Ok(())
    }

    /// Visit each refined region the zone meets, depth first, until the
    /// visitor answers `false` or `charge` does.
    fn walk_regions(
        &self,
        ceilings: &[W],
        diagonals: &[DiagonalPredicate<W>],
        charge: &mut dyn FnMut() -> bool,
        visit: &mut dyn FnMut(&Self) -> Result<bool, ZoneError>,
    ) -> Result<Flow, ZoneError> {
        self.check_regions(ceilings, diagonals)?;
        if self.is_empty() {
            return Ok(Flow::Continue);
        }
        let mut walker = Walker {
            dim: self.dim,
            ceilings,
            diagonals,
            charge,
            visit,
        };
        walker.clock(1, (Self::universe(self.dim), self.clone()), Vec::new())
    }
}

/// How a walk over regions ended.
enum Flow {
    /// Every region was visited.
    Continue,
    /// The visitor asked to stop.
    Stop,
    /// The work budget ran out.
    Exhausted,
}

/// A narrowing step's outcome.
enum Narrow<W: Exact> {
    /// The zone part became empty.
    Empty,
    /// The work budget ran out before the step.
    Spent,
    /// The narrowed region and zone part.
    Cut(Cut<W>),
}

/// A level of the walk over the classes of the clocks: the clock it chooses,
/// the cut so far and the places of the earlier clocks.
struct ClockLevel<W: Exact> {
    clock: usize,
    cut: Cut<W>,
    places: Vec<Place<W>>,
    ceiling: W,
    highest: Option<W>,
    k: W,
    step: ClockStep,
}

/// Which class of a clock a level tries next.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ClockStep {
    /// The clock at exactly `k`.
    Whole,
    /// Above the ceiling, else strictly between `k` and `k + 1`.
    Next,
    /// Move on to `k + 1`.
    Advance,
    /// The saturated class is the last; its result is the level's.
    Finish,
}

/// A level just opened, or the walk's result when no clock is left to choose.
enum Opened<W: Exact> {
    Done(Flow),
    Level(ClockLevel<W>),
}

/// The depth-first walk of the refined regions a zone meets: each clock's
/// class, then the fractional order of the open clocks, then each diagonal's
/// truth.
struct Walker<'a, W: Exact> {
    dim: usize,
    ceilings: &'a [W],
    diagonals: &'a [DiagonalPredicate<W>],
    charge: &'a mut dyn FnMut() -> bool,
    visit: &'a mut dyn FnMut(&Zone<W>) -> Result<bool, ZoneError>,
}

impl<W: Exact> Walker<'_, W> {
    fn narrow(
        &mut self,
        cut: &Cut<W>,
        bounds: &[(usize, usize, &W, bool)],
    ) -> Result<Narrow<W>, ZoneError> {
        if !(self.charge)() {
            return Ok(Narrow::Spent);
        }
        Ok(match Zone::narrowed(cut, bounds)? {
            Some(narrowed) => Narrow::Cut(narrowed),
            None => Narrow::Empty,
        })
    }

    /// Open the level of `clock`: the walk's result at once when every clock
    /// is chosen, or the level's frame.
    fn open_clock(
        &mut self,
        clock: usize,
        cut: Cut<W>,
        places: Vec<Place<W>>,
    ) -> Result<Opened<W>, ZoneError> {
        if clock == self.dim {
            return self.fractions(&places, cut).map(Opened::Done);
        }
        let ceiling = self.ceilings[clock - 1].clone();
        let meet = &cut.1;
        let lowest = match meet.bound(0, clock)? {
            Some((c, _)) if c.negated() > W::of(0) => c.negated(),
            _ => W::of(0),
        };
        let highest = meet.bound(clock, 0)?.map(|(c, _)| c);
        let k = if lowest < ceiling {
            lowest
        } else {
            ceiling.clone()
        };
        Ok(Opened::Level(ClockLevel {
            clock,
            cut,
            places,
            ceiling,
            highest,
            k,
            step: ClockStep::Whole,
        }))
    }

    /// Choose the class of `clock` and each later clock, depth first on a
    /// heap stack (FR-356-AC-5).
    #[implements("FR-356-AC-5")]
    fn clock(
        &mut self,
        clock: usize,
        cut: Cut<W>,
        places: Vec<Place<W>>,
    ) -> Result<Flow, ZoneError> {
        let mut stack: Vec<ClockLevel<W>> = Vec::new();
        let mut result = match self.open_clock(clock, cut, places)? {
            Opened::Done(flow) => Some(flow),
            Opened::Level(level) => {
                stack.push(level);
                None
            }
        };
        loop {
            if let Some(flow) = result.take() {
                let Some(level) = stack.last_mut() else {
                    return Ok(flow);
                };
                if level.step == ClockStep::Finish || !matches!(flow, Flow::Continue) {
                    stack.pop();
                    result = Some(flow);
                    continue;
                }
            }
            let Some(level) = stack.last_mut() else {
                return Ok(Flow::Continue);
            };
            let clock = level.clock;
            let minus = level.k.negated();
            let (narrowed, place) = match level.step {
                ClockStep::Whole => {
                    level.step = ClockStep::Next;
                    let bounds = [(clock, 0, &level.k, false), (0, clock, &minus, false)];
                    (self.narrow(&level.cut, &bounds)?, Place::Whole)
                }
                ClockStep::Next if level.k >= level.ceiling => {
                    level.step = ClockStep::Finish;
                    let below = level.ceiling.negated();
                    let bounds = [(0, clock, &below, true)];
                    (self.narrow(&level.cut, &bounds)?, Place::Saturated)
                }
                ClockStep::Next => {
                    level.step = ClockStep::Advance;
                    let upper = level.k.plus(&W::of(1));
                    let bounds = [(0, clock, &minus, true), (clock, 0, &upper, true)];
                    (
                        self.narrow(&level.cut, &bounds)?,
                        Place::Open(level.k.clone()),
                    )
                }
                ClockStep::Advance => {
                    if level.highest.as_ref().is_some_and(|u| level.k >= *u) {
                        stack.pop();
                        result = Some(Flow::Continue);
                    } else {
                        level.k = level.k.plus(&W::of(1));
                        level.step = ClockStep::Whole;
                    }
                    continue;
                }
                ClockStep::Finish => unreachable!("a finished level is popped with its result"),
            };
            match narrowed {
                Narrow::Empty => result = Some(Flow::Continue),
                Narrow::Spent => result = Some(Flow::Exhausted),
                Narrow::Cut(cut) => {
                    let mut places = level.places.clone();
                    places.push(place);
                    match self.open_clock(clock + 1, cut, places)? {
                        Opened::Done(flow) => result = Some(flow),
                        Opened::Level(next) => stack.push(next),
                    }
                }
            }
        }
    }

    /// The order of the fractional parts of the clocks strictly between two
    /// integers: `frac(x_a) ≺ frac(x_b)` is `x_a - x_b ≺ k_a - k_b`.
    fn fractions(&mut self, places: &[Place<W>], cut: Cut<W>) -> Result<Flow, ZoneError> {
        let open: Vec<(usize, &W)> = places
            .iter()
            .enumerate()
            .filter_map(|(k, place)| match place {
                Place::Open(base) => Some((k + 1, base)),
                _ => None,
            })
            .collect();
        let mut pairs = Vec::new();
        for (position, &(a, base_a)) in open.iter().enumerate() {
            for &(b, base_b) in &open[position + 1..] {
                pairs.push((a, b, base_a.minus(base_b)));
            }
        }
        self.pair(&pairs, cut)
    }

    /// The order of the fractional parts of the clocks decided, then each
    /// diagonal's truth: the choices of every pair and then of every
    /// diagonal, depth first, on a heap stack (FR-356-AC-5).
    #[implements("FR-356-AC-5")]
    fn pair(&mut self, pairs: &[(usize, usize, W)], cut: Cut<W>) -> Result<Flow, ZoneError> {
        self.choices(pairs, 0, cut)
    }

    /// Decide `pairs` and then the diagonals from `start` on, counting the
    /// pairs and diagonals as one run of levels.
    fn choices(
        &mut self,
        pairs: &[(usize, usize, W)],
        start: usize,
        cut: Cut<W>,
    ) -> Result<Flow, ZoneError> {
        /// A level's cut and how many of its choices were taken.
        struct Level<W: Exact> {
            index: usize,
            cut: Cut<W>,
            taken: usize,
        }
        let diagonals = self.diagonals;
        let total = pairs.len() + diagonals.len();
        let mut stack: Vec<Level<W>> = Vec::new();
        let mut entering = Some((start, cut));
        loop {
            if let Some((index, cut)) = entering.take() {
                if index >= total {
                    if !(self.visit)(&cut.0)? {
                        return Ok(Flow::Stop);
                    }
                } else {
                    stack.push(Level {
                        index,
                        cut,
                        taken: 0,
                    });
                }
            }
            let Some(level) = stack.last_mut() else {
                return Ok(Flow::Continue);
            };
            let choice = level.taken;
            let narrowed = if let Some((a, b, gap)) = pairs.get(level.index) {
                let minus = gap.negated();
                let bounds: &[(usize, usize, &W, bool)] = match choice {
                    0 => &[(*a, *b, gap, true)],
                    1 => &[(*a, *b, gap, false), (*b, *a, &minus, false)],
                    2 => &[(*b, *a, &minus, true)],
                    _ => {
                        stack.pop();
                        continue;
                    }
                };
                level.taken += 1;
                self.narrow(&level.cut, bounds)?
            } else {
                let predicate = &diagonals[level.index - pairs.len()];
                let (l, r) = (predicate.left, predicate.right);
                let (value, minus) = (&predicate.value, predicate.value.negated());
                let bounds: &[(usize, usize, &W, bool)] = match choice {
                    0 => &[(l, r, value, predicate.strict)],
                    1 => &[(r, l, &minus, !predicate.strict)],
                    _ => {
                        stack.pop();
                        continue;
                    }
                };
                level.taken += 1;
                self.narrow(&level.cut, bounds)?
            };
            match narrowed {
                Narrow::Empty => {}
                Narrow::Spent => return Ok(Flow::Exhausted),
                Narrow::Cut(next) => entering = Some((level.index + 1, next)),
            }
        }
    }
}

#[cfg(any(test, kani))]
mod reference;

// Append to the EXISTING independent Replay Zone owner, not a separate DBM.
impl Zone<Integer> {
    /// Produce an exact rational point in a nonempty integer DBM, retaining
    /// every strict edge. Reducing each strict edge by 1/(dim+1) preserves
    /// feasibility: a simple cycle has at most dim edges, and a positive
    /// integral cycle has slack at least one. Existing closure computes the
    /// resulting potentials; no second shortest-path kernel is introduced.
    #[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    #[cfg(test)]
    pub(crate) fn strict_witness<E>(
        &self,
        mut charge: impl FnMut(u64) -> Result<(), E>,
        mut scalar: impl FnMut(&Integer) -> Result<(), E>,
    ) -> Result<Option<Vec<filament_exact::Rational>>, E> {
        charge(1)?;
        if self.is_empty() {
            return Ok(None);
        }
        let Some(divisor) = self
            .dim
            .checked_add(1)
            .and_then(|value| u64::try_from(value).ok())
        else {
            return Ok(None);
        };
        let divisor = Integer::from(divisor);
        scalar(&divisor)?;
        let dim = u64::try_from(self.dim).unwrap_or(u64::MAX);
        charge(
            dim.saturating_mul(dim)
                .saturating_mul(dim)
                .saturating_add(dim.saturating_mul(dim)),
        )?;
        let mut cells = Vec::with_capacity(self.cells.len());
        for cell in &self.cells {
            cells.push(match cell {
                None => None,
                Some(encoded) => {
                    let is_strict = encoded.even();
                    let bound = if is_strict {
                        encoded.halved()
                    } else {
                        encoded.minus(&Integer::from(1_u64)).halved()
                    };
                    let value = bound
                        .mul(&divisor)
                        .sub(&Integer::from(u64::from(is_strict)));
                    scalar(&value)?;
                    Some(non_strict(&value))
                }
            });
        }
        let mut interior = Self {
            dim: self.dim,
            cells,
        };
        interior.close();
        if interior.is_empty() {
            return Ok(None);
        }
        let mut values = Vec::with_capacity(self.dim);
        for index in 0..self.dim {
            // The canonical nonnegative zone always has a finite 0-index
            // lower-bound row. Missing it cannot produce a witness.
            let Some(Some(encoded)) = interior.cells.get(index) else {
                return Ok(None);
            };
            let lower = encoded.minus(&Integer::from(1_u64)).halved().neg();
            scalar(&lower)?;
            let Ok(value) = filament_exact::Rational::new(lower, divisor.clone()) else {
                return Ok(None);
            };
            values.push(value);
        }
        Ok(Some(values))
    }
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod region_tests;

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod funded_bound_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-204-AC-45", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    #[test]
    fn signed_source_universe_preserves_ordinary_matrix_prefix_and_stop_order() {
        use crate::{ProbabilityDocumentError, ProbabilityDocumentLimit};
        use fsl_eval::simulation::model::ModelKeyError;
        let cancel = filament_exact::Cancel::new();
        let build = |signed: Option<usize>, ceiling| {
            let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0)
                .with_cancel(cancel.clone());
            let mut storage = 41;
            let mut admission =
                crate::ProbabilityKeyAdmission::new(&mut meter, &mut storage, ceiling, &cancel);
            let result = match signed {
                Some(end) => {
                    Zone::universe_with_signed_origins_with_budget(4, end, &mut admission, &cancel)
                }
                None => Zone::universe_with_budget(4, &mut admission, &cancel),
            }
            .map_err(|error| admission.refusal(error));
            drop(admission);
            (result, storage)
        };
        let (ordinary, spent) = build(None, 8_000_000);
        let ordinary = ordinary.unwrap();
        for end in [0, 1] {
            let (same, used) = build(Some(end), 8_000_000);
            assert_eq!(
                same.unwrap(),
                ordinary,
                "no signed origins preserves every original matrix cell"
            );
            assert_eq!(
                used, spent,
                "the original admitted allocation schedule remains identical"
            );
        }
        let (signed, used) = build(Some(3), spent);
        let mut signed = signed.unwrap();
        assert_eq!(used, spent);
        assert_eq!(signed.bound(0, 1).unwrap(), None);
        assert_eq!(signed.bound(0, 2).unwrap(), None);
        assert_eq!(
            signed.bound(0, 3).unwrap(),
            Some((Integer::from(0_u64), false))
        );
        signed
            .constrain(1, 0, &Integer::from(-1000_i64), false)
            .unwrap();
        assert!(
            !signed.is_empty(),
            "source origins may be negative without making proposals negative"
        );
        let mut ordinary = ordinary;
        ordinary
            .constrain(1, 0, &Integer::from(-1000_i64), false)
            .unwrap();
        assert!(
            ordinary.is_empty(),
            "the original universe still requires nonnegative clocks"
        );
        let (denied, retained) = build(Some(3), spent - 1);
        assert!(matches!(
            denied,
            Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes,
                ..
            })
        ));
        assert_eq!(
            retained, 41,
            "one original matrix reservation is refused before growth"
        );
        assert!(
            build(Some(5), 8_000_000).0.is_err(),
            "the signed domain cannot reach outside the native matrix"
        );
        cancel.cancel(filament_exact::CancelCause::Deadline);
        let (stopped, retained) = build(Some(3), 41);
        assert!(matches!(
            stopped,
            Err(ProbabilityDocumentError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        ));
        assert_eq!(retained, 41);
        cancel.cancel(filament_exact::CancelCause::Requested);
        let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0)
            .with_cancel(cancel.clone());
        let mut retained = 41;
        let mut admission =
            crate::ProbabilityKeyAdmission::new(&mut meter, &mut retained, 41, &cancel);
        assert!(matches!(
            Zone::universe_with_signed_origins_with_budget(4, 3, &mut admission, &cancel),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        ));
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn zone_bound_decode_keeps_large_strict_values_and_original_spent_prefix() {
        use crate::{ProbabilityDocumentError, ProbabilityDocumentLimit};
        use fsl_eval::simulation::model::ModelKeyError;
        for (strict, negative) in [(true, false), (false, false), (true, true), (false, true)] {
            let large = Integer::from_big(num_bigint::BigInt::from(1_u64) << 200_usize);
            let mut zone = Zone::universe(2);
            let (left, right, value) = if negative {
                (0, 1, large.neg())
            } else {
                (1, 0, large)
            };
            zone.constrain(left, right, &value, strict).unwrap();
            let cancel = filament_exact::Cancel::new();
            let mut meter = filament_exact::Meter::new(crate::AccountingLimits::default().0)
                .with_cancel(cancel.clone());
            let mut storage = 0;
            let copied = {
                let mut admission = crate::ProbabilityKeyAdmission::new(
                    &mut meter,
                    &mut storage,
                    8_000_000,
                    &cancel,
                );
                let copied = zone.clone_with_budget(&mut admission, &cancel).unwrap();
                assert_eq!(
                    copied
                        .bound_with_budget(left, right, &mut admission, &cancel)
                        .unwrap()
                        .unwrap(),
                    zone.bound(left, right).unwrap()
                );
                assert_eq!(
                    copied
                        .bound_with_budget(0, 1, &mut admission, &cancel)
                        .unwrap()
                        .unwrap(),
                    zone.bound(0, 1).unwrap()
                );
                assert!(copied
                    .bound_with_budget(2, 0, &mut admission, &cancel)
                    .unwrap()
                    .is_err());
                copied
            };
            let spent = storage;
            assert!(spent > 0);
            let mut denied =
                crate::ProbabilityKeyAdmission::new(&mut meter, &mut storage, spent, &cancel);
            let error = copied
                .bound_with_budget(left, right, &mut denied, &cancel)
                .unwrap_err();
            assert!(
                matches!(denied.refusal(error), ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
            } if bound == spent && actual > spent)
            );
            drop(denied);
            assert_eq!(
                storage, spent,
                "the native limb reservation stops before growth"
            );
            cancel.cancel(filament_exact::CancelCause::Deadline);
            let mut denied =
                crate::ProbabilityKeyAdmission::new(&mut meter, &mut storage, spent, &cancel);
            assert!(matches!(
                copied.bound_with_budget(left, right, &mut denied, &cancel),
                Err(ModelKeyError::Cancelled(
                    filament_exact::CancelCause::Deadline
                ))
            ));
            drop(denied);
            assert_eq!(storage, spent);
        }
    }
}

impl Zone<Integer> {
    /// Tighten one dense policy bound while reserving every exact scalar sum
    /// on the original model ledger before materializing it.
    pub(crate) fn constrain_integer_with_budget(
        &mut self,
        left: usize,
        right: usize,
        bound: &Integer,
        strict: bool,
        budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        self.check_clock(left).map_err(|_| ModelKeyError::SizeOverflow)?;
        self.check_clock(right).map_err(|_| ModelKeyError::SizeOverflow)?;
        budget.work(self.dim as u64)?;
        budget.integer(bound)?;
        let doubled = sum_integer(bound, bound, false, budget, cancel)?;
        let encoded = if strict {
            doubled
        } else {
            sum_integer(&doubled, &Integer::one(), false, budget, cancel)?
        };
        let new = Some(encoded);
        if self.is_empty() || !tighter_integer(&new, self.cell(left, right), budget)? {
            return Ok(());
        }
        let loop_bound = add_cell_integer(self.cell(right, left), &new, budget, cancel)?;
        if tighter_integer(&loop_bound, &zero_le(), budget)? {
            self.make_empty();
            return Ok(());
        }
        let prior = self.clone_with_budget(budget, cancel)?;
        for row in 0..self.dim {
            let through = add_cell_integer(prior.cell(row, left), &new, budget, cancel)?;
            for column in 0..self.dim {
                cancel.poll();
                if let Some(cause) = cancel.tripped() {
                    return Err(ModelKeyError::Cancelled(cause));
                }
                budget.work(1)?;
                let candidate = add_cell_integer(&through, prior.cell(right, column), budget, cancel)?;
                if tighter_integer(&candidate, prior.cell(row, column), budget)? {
                    self.cells[row * self.dim + column] = candidate;
                }
            }
        }
        Ok(())
    }
}
fn sum_integer(
    left: &Integer,
    right: &Integer,
    subtract: bool,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
    cancel: &filament_exact::Cancel,
) -> Result<Integer, fsl_eval::simulation::model::ModelKeyError> {
    use fsl_eval::simulation::model::ModelKeyError;
    cancel.poll();
    if let Some(cause) = cancel.tripped() {
        return Err(ModelKeyError::Cancelled(cause));
    }
    let next = if subtract {
        left.sub_reserved(right, budget)
    } else {
        left.add_reserved(right, budget)
    };
    let next = next.map_err(|original| match original {
        filament_exact::IntegerReserveError::Denied => ModelKeyError::Denied,
        filament_exact::IntegerReserveError::Allocation { requested } => {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested,
            })
        }
    })?;
    budget.integer(&next)?;
    Ok(next)
}

fn add_cell_integer(
    left: &Cell<Integer>,
    right: &Cell<Integer>,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
    cancel: &filament_exact::Cancel,
) -> Result<Cell<Integer>, fsl_eval::simulation::model::ModelKeyError> {
    let (Some(left), Some(right)) = (left, right) else {
        return Ok(None);
    };
    let combined = sum_integer(left, right, false, budget, cancel)?;
    let exact = if left.is_even() && right.is_even() {
        combined
    } else {
        sum_integer(&combined, &Integer::one(), true, budget, cancel)?
    };
    Ok(Some(exact))
}

#[implements("FR-226-AC-13")]
fn tighter_integer(
    left: &Cell<Integer>,
    right: &Cell<Integer>,
    budget: &mut dyn fsl_eval::simulation::model::ModelKeyBudget,
) -> Result<bool, fsl_eval::simulation::model::ModelKeyError> {
    use filament_exact::{IdentityCopyError, ValueFundingRequest};
    use fsl_eval::simulation::model::ModelKeyError;
    let (Some(left), Some(right)) = (left, right) else {
        budget.work(1)?;
        return Ok(left.is_some());
    };
    let order = left
        .compare_with_funding(right, &mut |event| match event {
            ValueFundingRequest::Work { units } => budget.work(units).map_err(ModelKeyError::from),
            ValueFundingRequest::Reserve { bytes } => {
                budget.reserve(bytes).map_err(ModelKeyError::from)
            }
            ValueFundingRequest::InitializePayload {
                retention,
                initialized_bytes,
            } => match retention {
                filament_exact::ValueRetention::Temporary => budget
                    .work(
                        u64::try_from(initialized_bytes)
                            .map_err(|_| ModelKeyError::SizeOverflow)?,
                    )
                    .map_err(ModelKeyError::from),
                filament_exact::ValueRetention::Kept => budget
                    .reserve(initialized_bytes)
                    .map_err(ModelKeyError::from),
            },
            ValueFundingRequest::InitializeInteger { .. } => Ok(()),
        })
        .map_err(|original| match original {
            IdentityCopyError::Policy(error) => error,
            IdentityCopyError::Capacity { .. } => ModelKeyError::SizeOverflow,
            IdentityCopyError::Allocation { requested } => {
                ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested,
                })
            }
        })?;
    Ok(order.is_lt())
}
