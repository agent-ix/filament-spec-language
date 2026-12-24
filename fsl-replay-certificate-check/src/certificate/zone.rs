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
use crate::certificate::exact_ops;
pub use crate::certificate::exact_ops::Route;
use filament_exact::{Integer, IntegerArithmetic, Stop};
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
///
/// Every operation that makes an integer or grows storage is admitted
/// against the caller's route and may stop; a stop is returned unchanged.
pub trait Exact: sealed::Sealed + Ord + core::fmt::Debug + Sized {
    /// The integer `value`.
    fn of(value: i64) -> Self;
    /// `self + other`.
    fn plus(&self, other: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;
    /// `self - other`.
    fn minus(&self, other: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;
    /// `-self`.
    fn negated(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;
    /// Whether `self` is even.
    fn even(&self) -> bool;
    /// `self / 2`, for an even `self`.
    fn halved(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;
    /// A copy of `self`.
    fn copy(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;
    /// Admit `extra` more entries of `values` before it grows.
    fn reserve<T>(
        values: &mut Vec<T>,
        extra: usize,
        route: &(impl Route + ?Sized),
    ) -> Result<(), Stop>;
}

impl Exact for Integer {
    fn of(value: i64) -> Self {
        Integer::from(value)
    }

    fn plus(&self, other: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        exact_ops::integer(IntegerArithmetic::Add(self, other), route)
    }

    fn minus(&self, other: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        exact_ops::integer(IntegerArithmetic::Subtract(self, other), route)
    }

    fn negated(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        exact_ops::integer(IntegerArithmetic::Negate(self), route)
    }

    fn even(&self) -> bool {
        self.is_even()
    }

    fn halved(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(exact_ops::floor_div_mod(self, &Integer::from(2_i64), route)?.0)
    }

    fn copy(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        exact_ops::copy_integer(self, route)
    }

    fn reserve<T>(
        values: &mut Vec<T>,
        extra: usize,
        route: &(impl Route + ?Sized),
    ) -> Result<(), Stop> {
        exact_ops::growth(values, extra, route)
    }
}

/// The machine integer the Kani harnesses run the matrix code over; `+`
/// and `-` are checked for overflow by Kani.
#[cfg(kani)]
impl Exact for i64 {
    fn of(value: i64) -> Self {
        value
    }

    fn plus(&self, other: &Self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(self + other)
    }

    fn minus(&self, other: &Self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(self - other)
    }

    fn negated(&self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(-self)
    }

    fn even(&self) -> bool {
        self % 2 == 0
    }

    fn halved(&self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(self / 2)
    }

    fn copy(&self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(*self)
    }

    fn reserve<T>(
        values: &mut Vec<T>,
        extra: usize,
        _: &(impl Route + ?Sized),
    ) -> Result<(), Stop> {
        values.reserve(extra);
        Ok(())
    }
}

/// One encoded bound: `Some(2c)` is `(c, <)`, `Some(2c + 1)` is `(c, <=)`,
/// `None` is `∞`.
type Cell<W> = Option<W>;

impl Zone<Integer> {
    /// The bytes of the cell array a new zone of this dimension keeps.
    pub(crate) fn retained_bytes(&self) -> usize {
        std::mem::size_of_val(self.cells.as_slice())
    }

    pub(crate) fn same_dense_zone(
        &self,
        other: &Self,
        exec: &(impl Route + ?Sized),
    ) -> Result<bool, fsl_eval::simulation::model::ModelKeyError> {
        exec.bounds().poll()?;
        if self.dim != other.dim {
            return Ok(false);
        }
        for (left, right) in self.cells.iter().zip(&other.cells) {
            exec.bounds().poll()?;
            if tighter_integer(left, right, exec)? || tighter_integer(right, left, exec)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Refine the integral scale by two, keeping strict inequalities strict.
    /// The original admission covers each scalar before its operation.
    pub(crate) fn double_scale(
        &mut self,
        exec: &(impl Route + ?Sized),
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        for cell in &mut self.cells {
            exec.bounds().poll()?;
            if let Some(encoded) = cell {
                let doubled = sum_integer(encoded, encoded, false, exec)?;
                *encoded = if encoded.is_even() {
                    doubled
                } else {
                    sum_integer(&doubled, &Integer::one(), true, exec)?
                };
            }
        }
        Ok(())
    }

    #[implements("FR-204-AC-45")]
    fn copy_bound(
        value: &Integer,
        exec: &(impl Route + ?Sized),
    ) -> Result<Integer, fsl_eval::simulation::model::ModelKeyError> {
        value
            .checked_copy(exec.bounds(), exec.storage())
            .map_err(|stop| key_stop(exec, stop))
    }

    /// Copy the existing encoded cells under the caller's original admission.
    /// Each copied integer is admitted against the route's value bounds and
    /// storage owner before the fallible copy. This does not fund zone
    /// arithmetic.
    #[implements("FR-204-AC-45")]
    pub(crate) fn clone_with_budget(
        &self,
        exec: &(impl Route + ?Sized),
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            exec.bounds(),
            exec.storage(),
        );
        scope.poll()?;
        let mut cells = scope.vector(self.cells.len())?;
        for cell in &self.cells {
            cells.push(match cell {
                None => None,
                Some(value) => Some(Self::copy_bound(value, exec)?),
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
        exec: &(impl Route + ?Sized),
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let dim = self.dim.checked_add(1).ok_or(ModelKeyError::SizeOverflow)?;
        let count = dim.checked_mul(dim).ok_or(ModelKeyError::SizeOverflow)?;
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            identity,
            exec.bounds(),
            exec.storage(),
        );
        scope.poll()?;
        let mut cells = scope.vector(count)?;
        for left in 0..self.dim {
            for right in 0..self.dim {
                cells.push(match self.cell(left, right) {
                    Some(value) => Some(Self::copy_bound(value, exec)?),
                    None => None,
                });
            }
            cells.push(match self.cell(left, 0) {
                Some(value) => Some(Self::copy_bound(value, exec)?),
                None => None,
            });
        }
        let last = count.checked_sub(1).ok_or(ModelKeyError::SizeOverflow)?;
        cells.resize_with(last, || None);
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
        exec: &(impl Route + ?Sized),
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        Self::universe_domains_with_budget(dim, 0, exec)
    }

    /// The same admitted universe, with only source origins `1..source_end`
    /// permitted to be signed. Proposals and the winner remain nonnegative.
    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    pub(crate) fn universe_with_signed_origins_with_budget(
        dim: usize,
        source_end: usize,
        exec: &(impl Route + ?Sized),
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        if source_end > dim {
            return Err(fsl_eval::simulation::model::ModelKeyError::Unsupported(
                "source origin domain",
            ));
        }
        Self::universe_domains_with_budget(dim, source_end, exec)
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn universe_domains_with_budget(
        dim: usize,
        source_end: usize,
        exec: &(impl Route + ?Sized),
    ) -> Result<Self, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let count = dim.checked_mul(dim).ok_or(ModelKeyError::SizeOverflow)?;
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            exec.bounds(),
            exec.storage(),
        );
        scope.poll()?;
        if dim != 0 {
            scope.integer(&Integer::one())?;
        }
        let mut cells = scope.vector(count)?;
        cells.resize_with(count, || None);
        Ok(Self::universe_in(dim, cells, source_end))
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    pub(crate) fn reindex_with_budget(
        &self,
        clocks: &[usize],
        exec: &(impl Route + ?Sized),
    ) -> Result<Result<Self, ZoneError>, fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            exec.bounds(),
            exec.storage(),
        );
        scope.integer(&Integer::one())?;
        scope.poll()?;
        for index in 0..self.dim {
            if let Some(value) = self.cell(index, index) {
                scope.integer(value)?;
            }
        }
        self.reindex_in(
            clocks,
            |dim| scope.vector(dim.checked_mul(dim).ok_or(ModelKeyError::SizeOverflow)?),
            |value| Self::copy_bound(value, exec),
            || exec.bounds().poll().map_err(ModelKeyError::from),
        )
    }

    /// Forget strictness in a nonempty canonical DBM. Its numerical bounds
    /// already satisfy every triangle inequality, which remains true after
    /// strictness is forgotten; another shortest-path closure is unnecessary.
    #[implements("FR-204-AC-45", "FR-921-AC-33", "FSpec-FR-725-AC-16")]
    pub(crate) fn nonempty_closed_hull(
        &self,
        exec: &(impl Route + ?Sized),
    ) -> Result<Option<Self>, fsl_eval::simulation::model::ModelKeyError> {
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            exec.bounds(),
            exec.storage(),
        );
        scope.poll()?;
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
            exec.bounds().poll()?;
            cells.push(match cell {
                None => None,
                Some(value) if value.is_even() => {
                    scope.integer(value)?;
                    let value = sum_integer(value, &one, false, exec)?;
                    scope.integer(&value)?;
                    Some(value)
                }
                Some(value) => Some(Self::copy_bound(value, exec)?),
            });
        }
        Ok(Some(Self {
            dim: self.dim,
            cells,
        }))
    }
    /// Decode the same encoded bound under an original model-key caller.
    /// Each integer operation is admitted by the route's value bounds and
    /// storage owner before it materializes.
    #[implements("FR-204-AC-45")]
    pub(crate) fn bound_with_budget(
        &self,
        i: usize,
        j: usize,
        exec: &(impl Route + ?Sized),
    ) -> Result<
        Result<Option<(Integer, bool)>, ZoneError>,
        fsl_eval::simulation::model::ModelKeyError,
    > {
        let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
        let scope = crate::product_action::key_scope::ModelKeyScope::new(
            identity,
            exec.bounds(),
            exec.storage(),
        );
        scope.poll()?;
        if let Err(error) = self.check_clock(i).and_then(|()| self.check_clock(j)) {
            return Ok(Err(error));
        }
        let Some(encoded) = self.cell(i, j) else {
            return Ok(Ok(None));
        };
        scope.integer(encoded)?;
        let is_strict = encoded.is_even();
        let adjusted = if is_strict {
            None
        } else {
            let minus_one = Integer::from(-1_i64);
            scope.integer(&minus_one)?;
            Some(sum_integer(encoded, &minus_one, false, exec)?)
        };
        let twice = adjusted.as_ref().unwrap_or(encoded);
        let two = Integer::from(2_u64);
        scope.integer(twice)?;
        scope.integer(&two)?;
        let value = halve_integer(twice, &two, exec)?;
        scope.integer(&value)?;
        scope.poll()?;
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
        reference_poll(resources)?;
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
            reference_poll(resources)?;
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
            reference_poll(resources)?;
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
                    reference_poll(resources)?;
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
            reference_poll(resources)?;
            if let Some(bound) = zone.cell(k, k) {
                if resources.resource_compare(bound, &Integer::one())?.is_lt() {
                    empty = true;
                    break;
                }
            }
        }
        if empty {
            for cell in &mut zone.cells {
                reference_poll(resources)?;
                *cell = Some(Integer::zero());
            }
        }
        Ok(zone)
    }
}

/// A zone: a conjunction of `x_i - x_j ≺ c` over the reference clock and
/// `dim - 1` clocks, as an encoded difference-bound matrix. Its order is an
/// arbitrary total one, for keying. A copy is admitted: [`Zone::copy`].
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Zone<W: Exact = Integer> {
    dim: usize,
    cells: Vec<Cell<W>>,
}

/// A zone operation named an index or shape the zone does not have, or the
/// kernel stopped it.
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
    /// The kernel stopped the operation on a value or storage bound, a
    /// cancellation or a physical failure. It establishes nothing.
    #[error("a kernel stop ended the zone operation")]
    Stopped(Stop),
}

impl From<Stop> for ZoneError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The stop of a size that cannot be represented.
fn size_stop() -> Stop {
    Stop::Physical(filament_exact::PhysicalStop::Capacity {
        requested: filament_exact::Needed::Unrepresentable,
    })
}

/// `dim * dim`, or the stop of an unrepresentable size.
fn squared(dim: usize) -> Result<usize, Stop> {
    dim.checked_mul(dim).ok_or_else(size_stop)
}

/// `count` admitted entries of `fill`.
fn filled<W: Exact, T, R: Route + ?Sized>(
    count: usize,
    mut fill: impl FnMut() -> T,
    route: &R,
) -> Result<Vec<T>, Stop> {
    let mut values = Vec::new();
    W::reserve(&mut values, count, route)?;
    values.resize_with(count, &mut fill);
    Ok(values)
}

/// `(c, <=)` encoded.
fn non_strict<W: Exact>(c: &W, route: &(impl Route + ?Sized)) -> Result<W, Stop> {
    c.plus(c, route)?.plus(&W::of(1), route)
}

/// `(c, <)` encoded.
fn strict<W: Exact>(c: &W, route: &(impl Route + ?Sized)) -> Result<W, Stop> {
    c.plus(c, route)
}

/// `(c, strict)` encoded.
fn encoded<W: Exact>(c: &W, is_strict: bool, route: &(impl Route + ?Sized)) -> Result<W, Stop> {
    if is_strict {
        strict(c, route)
    } else {
        non_strict(c, route)
    }
}

/// `(0, <=)`, the bound every diagonal entry of a non-empty zone holds.
fn zero_le<W: Exact>() -> Cell<W> {
    Some(W::of(1))
}

/// A copy of one encoded bound.
fn copy_cell<W: Exact>(cell: &Cell<W>, route: &(impl Route + ?Sized)) -> Result<Cell<W>, Stop> {
    cell.as_ref().map(|value| value.copy(route)).transpose()
}

/// The sum of two bounds: values add, and the sum is strict when either
/// is. With `e = 2c + n` (`n` 1 for `<=`), `e1 + e2 - (n1 | n2)`.
fn plus<W: Exact>(
    a: &Cell<W>,
    b: &Cell<W>,
    route: &(impl Route + ?Sized),
) -> Result<Cell<W>, Stop> {
    let (Some(a), Some(b)) = (a, b) else {
        return Ok(None);
    };
    let either_non_strict = !a.even() || !b.even();
    let sum = a.plus(b, route)?;
    Ok(Some(if either_non_strict {
        sum.minus(&W::of(1), route)?
    } else {
        sum
    }))
}

/// Whether `a` is strictly tighter than `b`.
fn tighter<W: Exact>(a: &Cell<W>, b: &Cell<W>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a < b,
        (Some(_), None) => true,
        (None, _) => false,
    }
}

/// One clock's value in a simultaneous update: a clock of the pre-state or
/// a constant.
enum Assigned<W> {
    Clock(usize),
    Constant(W),
}

impl<W: Exact> Zone<W> {
    /// The zone holding only the valuation with every clock 0.
    pub fn zero(dim: usize, route: &(impl Route + ?Sized)) -> Result<Self, ZoneError> {
        let cells = filled::<W, _, _>(squared(dim)?, zero_le, route)?;
        Ok(Self { dim, cells })
    }

    /// The zone of every valuation with every clock non-negative.
    #[implements("FSpec-FR-725-AC-16")]
    pub fn universe(dim: usize, route: &(impl Route + ?Sized)) -> Result<Self, ZoneError> {
        let cells = filled::<W, _, _>(squared(dim)?, || None, route)?;
        Ok(Self::universe_in(dim, cells, 0))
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

    /// The encoded cells of `bounds`, each admitted before it is stored.
    fn encoded_cells(
        dim: usize,
        bounds: impl IntoIterator<Item = Option<(W, bool)>>,
        route: &(impl Route + ?Sized),
    ) -> Result<Vec<Cell<W>>, ZoneError> {
        let mut cells = Vec::new();
        W::reserve(&mut cells, squared(dim)?, route)?;
        for bound in bounds {
            W::reserve(&mut cells, 1, route)?;
            cells.push(match bound {
                Some((value, is_strict)) => Some(encoded(&value, is_strict, route)?),
                None => None,
            });
        }
        if cells.len() != squared(dim)? {
            return Err(ZoneError::MatrixShape {
                cells: cells.len(),
                dim,
            });
        }
        Ok(cells)
    }

    /// The zone of the matrix `bounds`, row-major, each `x_i - x_j ≺ c` as
    /// `Some((c, strict))` or `None` for `∞`, closed to canonical form: how
    /// a certificate written by another DBM implementation is read.
    ///
    /// # Errors
    ///
    /// [`ZoneError::MatrixShape`] when there are not `dim * dim` bounds, and
    /// [`ZoneError::Stopped`] when the kernel stops.
    pub fn from_matrix(
        dim: usize,
        bounds: impl IntoIterator<Item = Option<(W, bool)>>,
        route: &(impl Route + ?Sized),
    ) -> Result<Self, ZoneError> {
        let cells = Self::encoded_cells(dim, bounds, route)?;
        let mut zone = Self { dim, cells };
        zone.close(route)?;
        Ok(zone)
    }

    /// A zone that stores `bounds` as given, `Some((c, strict))` or `None` for
    /// `∞`, in this type's `2c` and `2c + 1` encoding. Nothing is derived: no
    /// closure runs, so the matrix is canonical only when the caller supplied
    /// it closed (see [`Self::is_canonical`]).
    ///
    /// # Errors
    ///
    /// [`ZoneError::MatrixShape`] when there are not `dim * dim` bounds, and
    /// [`ZoneError::Stopped`] when the kernel stops.
    pub fn from_stored_bounds(
        dim: usize,
        bounds: impl IntoIterator<Item = Option<(W, bool)>>,
        route: &(impl Route + ?Sized),
    ) -> Result<Self, ZoneError> {
        let cells = Self::encoded_cells(dim, bounds, route)?;
        Ok(Self { dim, cells })
    }

    /// A copy of this zone, each bound admitted against the route.
    pub fn copy(&self, route: &(impl Route + ?Sized)) -> Result<Self, ZoneError> {
        let mut cells = Vec::new();
        W::reserve(&mut cells, self.cells.len(), route)?;
        for cell in &self.cells {
            cells.push(copy_cell(cell, route)?);
        }
        Ok(Self {
            dim: self.dim,
            cells,
        })
    }

    /// Whether the stored matrix has `dim * dim` cells and is its own
    /// shortest-path closure, as every zone made by this type's operations is.
    /// A certificate checker refuses a node zone that is not.
    pub fn is_canonical(&self, route: &(impl Route + ?Sized)) -> Result<bool, ZoneError> {
        if Some(self.cells.len()) != self.dim.checked_mul(self.dim) {
            return Ok(false);
        }
        let mut closed = self.copy(route)?;
        closed.close(route)?;
        Ok(closed == *self)
    }

    /// The dimension: the clock count plus the reference clock.
    pub fn dim(&self) -> usize {
        self.dim
    }

    /// Reindex a closed zone to a list of clocks in the old zone. The
    /// reference clock stays first; repeated indices intentionally alias
    /// one valuation in the resulting product.
    #[implements("FSpec-FR-725-AC-16")]
    pub fn reindex(
        &self,
        clocks: &[usize],
        route: &(impl Route + ?Sized),
    ) -> Result<Self, ZoneError> {
        self.reindex_in::<Stop>(
            clocks,
            |dim| {
                let mut cells = Vec::new();
                W::reserve(&mut cells, squared(dim)?, route)?;
                Ok(cells)
            },
            |value| value.copy(route),
            || Ok(()),
        )?
    }

    #[implements("FR-204-AC-45", "FSpec-FR-725-AC-16")]
    fn reindex_in<E>(
        &self,
        clocks: &[usize],
        mut vector: impl FnMut(usize) -> Result<Vec<Cell<W>>, E>,
        mut copy: impl FnMut(&W) -> Result<W, E>,
        mut step: impl FnMut() -> Result<(), E>,
    ) -> Result<Result<Self, ZoneError>, E> {
        step()?;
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
        step()?;
        let empty = self.is_empty();
        for &old_i in clocks {
            for &old_j in clocks {
                step()?;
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
    pub fn append_zero_clocks(
        &self,
        count: usize,
        route: &(impl Route + ?Sized),
    ) -> Result<Self, ZoneError> {
        let total = self.dim.checked_add(count).ok_or_else(size_stop)?;
        let mut clocks = Vec::new();
        W::reserve(&mut clocks, total, route)?;
        clocks.extend(0..self.dim);
        clocks.extend(std::iter::repeat_n(0, count));
        self.reindex(&clocks, route)
    }

    /// The flags of `clocks`, after checking each names a real clock.
    fn selected(
        &self,
        clocks: &[usize],
        reference: ZoneError,
        route: &(impl Route + ?Sized),
    ) -> Result<Vec<bool>, ZoneError> {
        let mut selected = filled::<W, _, _>(self.dim, || false, route)?;
        for &clock in clocks {
            self.check_clock(clock)?;
            if clock == 0 {
                return Err(reference);
            }
            selected[clock] = true;
        }
        Ok(selected)
    }

    /// Translate selected clocks by one shared amount, preserving all
    /// difference relations exactly.
    pub fn translate_clocks(
        &mut self,
        clocks: &[usize],
        amount: &W,
        route: &(impl Route + ?Sized),
    ) -> Result<(), ZoneError> {
        let selected = self.selected(clocks, ZoneError::ReassignReferenceClock, route)?;
        let delta = amount.plus(amount, route)?;
        let negative_delta = delta.negated(route)?;
        let before = self.copy(route)?;
        for i in 0..self.dim {
            for j in 0..self.dim {
                let shift = match (selected[i], selected[j]) {
                    (true, false) => &delta,
                    (false, true) => &negative_delta,
                    _ => continue,
                };
                self.cells[i * self.dim + j] = match before.cell(i, j) {
                    Some(bound) => Some(bound.plus(shift, route)?),
                    None => None,
                };
            }
        }
        Ok(())
    }

    /// Let selected clocks elapse together while all other clocks stay
    /// fixed, retaining their exact cross-clock correlation.
    pub fn up_clocks(
        &mut self,
        clocks: &[usize],
        route: &(impl Route + ?Sized),
    ) -> Result<(), ZoneError> {
        let selected = self.selected(clocks, ZoneError::SubtractReferenceClock, route)?;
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
        self.close(route)
    }

    /// The bound on `x_i - x_j` as `(c, strict)`, or `None` for `∞`.
    pub fn bound(
        &self,
        i: usize,
        j: usize,
        route: &(impl Route + ?Sized),
    ) -> Result<Option<(W, bool)>, ZoneError> {
        self.check_clock(i)?;
        self.check_clock(j)?;
        let Some(e) = self.cell(i, j) else {
            return Ok(None);
        };
        let is_strict = e.even();
        let value = if is_strict {
            e.halved(route)?
        } else {
            e.minus(&W::of(1), route)?.halved(route)?
        };
        Ok(Some((value, is_strict)))
    }

    /// Whether the bound on `x_i - x_j` is exactly `<= 0`.
    ///
    /// # Errors
    /// [`ZoneError`] when `i` or `j` is no clock of the zone.
    pub fn is_zero_bound(&self, i: usize, j: usize) -> Result<bool, ZoneError> {
        self.check_clock(i)?;
        self.check_clock(j)?;
        // `<= 0` is encoded `2 * 0 + 1`.
        Ok(self.cell(i, j).as_ref().is_some_and(|e| *e == W::of(1)))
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
        self.cells
            .iter_mut()
            .for_each(|cell| *cell = Some(W::of(0)));
    }

    /// Whether the zone holds no valuation: some diagonal entry of the
    /// canonical matrix is tighter than `(0, <=)`.
    pub fn is_empty(&self) -> bool {
        (0..self.dim).any(|k| tighter(self.cell(k, k), &zero_le()))
    }

    /// Canonical form by shortest-path closure; an empty zone takes the
    /// one empty form.
    pub fn close(&mut self, route: &(impl Route + ?Sized)) -> Result<(), ZoneError> {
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
                    let via = plus(self.cell(i, k), self.cell(k, j), route)?;
                    if tighter(&via, self.cell(i, j)) {
                        self.cells[i * dim + j] = via;
                    }
                }
            }
        }
        if self.is_empty() {
            self.make_empty();
        }
        Ok(())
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
        route: &(impl Route + ?Sized),
    ) -> Result<(), ZoneError> {
        self.constrain_with(
            i,
            j,
            (value, strict_bound),
            |zone| zone.copy(route),
            |error| error,
            route,
        )
    }

    /// The same intersection, requesting a copy only when closure needs one.
    /// Redundant or immediately inconsistent bounds do not copy the matrix.
    #[implements("FR-245-AC-4", "FR-204-AC-45")]
    pub(crate) fn constrain_with<E: From<Stop>>(
        &mut self,
        i: usize,
        j: usize,
        (value, strict_bound): (&W, bool),
        mut fork: impl FnMut(&Self) -> Result<Self, E>,
        shape: impl Fn(ZoneError) -> E,
        route: &(impl Route + ?Sized),
    ) -> Result<(), E> {
        self.check_clock(i).map_err(&shape)?;
        self.check_clock(j).map_err(&shape)?;
        let new = Some(encoded(value, strict_bound, route)?);
        if self.is_empty() || !tighter(&new, self.cell(i, j)) {
            return Ok(());
        }
        if tighter(&plus(self.cell(j, i), &new, route)?, &zero_le()) {
            self.make_empty();
            return Ok(());
        }
        let dim = self.dim;
        let previous = fork(self)?;
        for a in 0..dim {
            let through = plus(previous.cell(a, i), &new, route)?;
            for b in 0..dim {
                let via = plus(&through, previous.cell(j, b), route)?;
                if tighter(&via, previous.cell(a, b)) {
                    self.cells[a * dim + b] = via;
                }
            }
        }
        Ok(())
    }

    /// Reset `clock` to `value` in a canonical zone, leaving it canonical.
    pub fn reset(
        &mut self,
        clock: usize,
        value: &W,
        route: &(impl Route + ?Sized),
    ) -> Result<(), ZoneError> {
        self.check_clock(clock)?;
        if clock == 0 {
            return Err(ZoneError::ResetReferenceClock);
        }
        if self.is_empty() {
            return Ok(());
        }
        let dim = self.dim;
        let to = Some(non_strict(value, route)?);
        let from = Some(non_strict(&value.negated(route)?, route)?);
        for k in 0..dim {
            if k == clock {
                continue;
            }
            self.cells[clock * dim + k] = plus(&to, self.cell(0, k), route)?;
            self.cells[k * dim + clock] = plus(self.cell(k, 0), &from, route)?;
        }
        Ok(())
    }

    /// The value of each clock under simultaneous carried-clock copies and
    /// constant resets, after checking the update is well formed.
    fn assignment(
        &self,
        carries: &[(usize, usize)],
        resets: &[(usize, W)],
        route: &(impl Route + ?Sized),
    ) -> Result<Vec<Assigned<W>>, ZoneError> {
        let mut values = Vec::new();
        W::reserve(&mut values, self.dim, route)?;
        values.extend((0..self.dim).map(Assigned::Clock));
        let mut assigned = filled::<W, _, _>(self.dim, || false, route)?;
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
            values[target] = Assigned::Clock(source);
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
            values[*target] = Assigned::Constant(value.copy(route)?);
        }
        Ok(values)
    }

    /// Apply simultaneous carried-clock copies and constant resets.
    /// `carries` contains `(target, source)` zone clock indices; `resets`
    /// contains `(target, value)` pairs. Unassigned clocks retain their
    /// value. All sources are read from the pre-update zone.
    pub fn assign_clocks(
        &mut self,
        carries: &[(usize, usize)],
        resets: &[(usize, W)],
        route: &(impl Route + ?Sized),
    ) -> Result<(), ZoneError> {
        let values = self.assignment(carries, resets, route)?;
        if self.is_empty() {
            return Ok(());
        }
        let before = self.copy(route)?;
        for i in 0..self.dim {
            for j in 0..self.dim {
                let bound = match (&values[i], &values[j]) {
                    (Assigned::Clock(a), Assigned::Clock(b)) => {
                        copy_cell(before.cell(*a, *b), route)?
                    }
                    (Assigned::Clock(a), Assigned::Constant(b)) => plus(
                        before.cell(*a, 0),
                        &Some(non_strict(&b.negated(route)?, route)?),
                        route,
                    )?,
                    (Assigned::Constant(a), Assigned::Clock(b)) => {
                        plus(&Some(non_strict(a, route)?), before.cell(0, *b), route)?
                    }
                    (Assigned::Constant(a), Assigned::Constant(b)) => {
                        Some(non_strict(&a.minus(b, route)?, route)?)
                    }
                };
                self.cells[i * self.dim + j] = bound;
            }
        }
        self.close(route)
    }

    /// The preimage of this zone under simultaneous carried-clock copies and
    /// constant resets. Assignment sources are read from the pre-state;
    /// unassigned clocks retain their value.
    pub fn preimage_clocks(
        &self,
        carries: &[(usize, usize)],
        resets: &[(usize, W)],
        route: &(impl Route + ?Sized),
    ) -> Result<Self, ZoneError> {
        let values = self.assignment(carries, resets, route)?;
        if self.is_empty() {
            return self.copy(route);
        }
        let mut preimage = Self::universe(self.dim, route)?;
        for i in 0..self.dim {
            for j in 0..self.dim {
                let Some((bound, strict_bound)) = self.bound(i, j, route)? else {
                    continue;
                };
                match (&values[i], &values[j]) {
                    (Assigned::Clock(a), Assigned::Clock(b)) => {
                        preimage.constrain(*a, *b, &bound, strict_bound, route)?;
                    }
                    (Assigned::Clock(a), Assigned::Constant(b)) => {
                        let shifted = bound.plus(b, route)?;
                        preimage.constrain(*a, 0, &shifted, strict_bound, route)?;
                    }
                    (Assigned::Constant(a), Assigned::Clock(b)) => {
                        let shifted = bound.minus(a, route)?;
                        preimage.constrain(0, *b, &shifted, strict_bound, route)?;
                    }
                    (Assigned::Constant(a), Assigned::Constant(b)) => {
                        let actual = a.minus(b, route)?;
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
    pub fn free(&mut self, clock: usize, route: &(impl Route + ?Sized)) -> Result<(), ZoneError> {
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
            self.cells[k * dim + clock] = copy_cell(self.cell(k, 0), route)?;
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
    pub fn down(&mut self, route: &(impl Route + ?Sized)) -> Result<(), ZoneError> {
        if self.is_empty() {
            return Ok(());
        }
        let dim = self.dim;
        for i in 1..dim {
            let mut lower = zero_le();
            for j in 1..dim {
                if tighter(self.cell(j, i), &lower) {
                    lower = copy_cell(self.cell(j, i), route)?;
                }
            }
            self.cells[i] = lower;
        }
        self.close(route)
    }

    /// This canonical zone without canonical `other`, as disjoint canonical
    /// zones: each the part outside one more of `other`'s bounds.
    ///
    /// # Errors
    ///
    /// [`ZoneError::DimensionMismatch`] for zones of different dimensions,
    /// and [`ZoneError::Stopped`] when the kernel stops.
    pub fn minus(
        &self,
        other: &Self,
        route: &(impl Route + ?Sized),
    ) -> Result<Vec<Self>, ZoneError> {
        self.check_dim(other)?;
        let mut pieces = Vec::new();
        if self.is_empty() {
            return Ok(pieces);
        }
        if other.is_empty() {
            W::reserve(&mut pieces, 1, route)?;
            pieces.push(self.copy(route)?);
            return Ok(pieces);
        }
        let mut rest = self.copy(route)?;
        for i in 0..self.dim {
            for j in (0..self.dim).filter(|&j| j != i) {
                let Some((value, is_strict)) = other.bound(i, j, route)? else {
                    continue;
                };
                // Not `x_i - x_j ≺ c`: `x_j - x_i ≺' -c`, `<` for `<=`.
                let mut outside = rest.copy(route)?;
                outside.constrain(j, i, &value.negated(route)?, !is_strict, route)?;
                if !outside.is_empty() {
                    W::reserve(&mut pieces, 1, route)?;
                    pieces.push(outside);
                }
                rest.constrain(i, j, &value, is_strict, route)?;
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
    pub fn extrapolate(
        &mut self,
        max: &[Option<W>],
        route: &(impl Route + ?Sized),
    ) -> Result<(), ZoneError> {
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
                let Some((value, _)) = self.bound(i, j, route)? else {
                    continue;
                };
                let above = match ceiling(i) {
                    Some(m) => &value > m,
                    None => i != 0,
                };
                let negative_ceiling = match ceiling(j) {
                    Some(m) => m.negated(route)?,
                    None => W::of(0),
                };
                let below = match ceiling(j) {
                    Some(_) => value < negative_ceiling,
                    None => j != 0 && value < W::of(0),
                };
                if above {
                    self.cells[i * dim + j] = None;
                } else if below {
                    self.cells[i * dim + j] = Some(strict(&negative_ceiling, route)?);
                }
            }
        }
        self.close(route)
    }

    /// Whether this canonical zone is covered by canonical `target` under
    /// the aLU simulation: `self ⊆ aLU(target)` (Herbreteau, Srivathsan and
    /// Walukiewicz). It fails exactly when some clocks `x != y` have
    /// `self[0][x] >= (-U_x, <=)`, `target[y][x] < self[y][x]` and
    /// `target[y][x] + (-L_y, <) < self[0][x]`.
    pub fn alu_covered_by(
        &self,
        target: &Self,
        lu: &LuBounds<W>,
        route: &(impl Route + ?Sized),
    ) -> Result<bool, ZoneError> {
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
        let bound_of = |bounds: &[Option<W>], k: usize, is_strict: bool| -> Result<Cell<W>, Stop> {
            if k == 0 {
                Ok(Some(encoded(&W::of(0), is_strict, route)?))
            } else {
                match &bounds[k - 1] {
                    Some(c) => Ok(Some(encoded(&c.negated(route)?, is_strict, route)?)),
                    None => Ok(None),
                }
            }
        };
        for x in 0..self.dim {
            let minus_u = bound_of(&lu.upper, x, false)?;
            if tighter(self.cell(0, x), &minus_u) {
                continue;
            }
            for y in (0..self.dim).filter(|&y| y != x) {
                if !tighter(target.cell(y, x), self.cell(y, x)) {
                    continue;
                }
                let minus_l = bound_of(&lu.lower, y, true)?;
                if tighter(&plus(target.cell(y, x), &minus_l, route)?, self.cell(0, x)) {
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
#[derive(Debug, Eq, PartialEq)]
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

impl<W: Exact> DiagonalPredicate<W> {
    /// A copy of the predicate, its constant admitted against the route.
    pub fn copy(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(Self {
            left: self.left,
            right: self.right,
            value: self.value.copy(route)?,
            strict: self.strict,
        })
    }
}

/// Where one clock lies against its ceiling `M`: exactly the integer `k`,
/// strictly between `k` and `k + 1`, or above `M`.
enum Place<W> {
    Whole,
    Open(W),
    Saturated,
}

impl<W: Exact> Place<W> {
    fn copy(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(match self {
            Self::Whole => Self::Whole,
            Self::Open(base) => Self::Open(base.copy(route)?),
            Self::Saturated => Self::Saturated,
        })
    }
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
    /// unchanged on such an error; a [`ZoneError::Stopped`] leaves it
    /// partly updated and establishes nothing.
    pub fn subtract_bounded(
        &mut self,
        clock: usize,
        amount: &W,
        ceiling: &W,
        route: &(impl Route + ?Sized),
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
        let negative_amount = amount.negated(route)?;
        self.constrain(0, clock, &negative_amount, false, route)?;
        self.constrain(clock, 0, ceiling, false, route)?;
        if self.is_empty() {
            return Ok(());
        }
        let down = Some(non_strict(&negative_amount, route)?);
        let up = Some(non_strict(amount, route)?);
        let before = self.copy(route)?;
        let dim = self.dim;
        for k in (0..dim).filter(|&k| k != clock) {
            self.cells[clock * dim + k] = plus(before.cell(clock, k), &down, route)?;
            self.cells[k * dim + clock] = plus(before.cell(k, clock), &up, route)?;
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
        route: &(impl Route + ?Sized),
    ) -> Result<(), ZoneError> {
        self.check_clock(left)?;
        self.check_clock(right)?;
        if left == 0 || right == 0 || left == right {
            return Err(ZoneError::NotDiagonal { left, right });
        }
        self.constrain(left, right, value, strict_bound, route)
    }

    /// A region and the part of the zone inside it, both cut by each
    /// `(i, j, value, strict)` bound, or `None` when the zone part is empty.
    fn narrowed(
        (region, meet): &Cut<W>,
        bounds: &[(usize, usize, &W, bool)],
        route: &(impl Route + ?Sized),
    ) -> Result<Option<Cut<W>>, ZoneError> {
        let (mut region, mut meet) = (region.copy(route)?, meet.copy(route)?);
        for &(i, j, value, strict_bound) in bounds {
            meet.constrain(i, j, value, strict_bound, route)?;
            if meet.is_empty() {
                return Ok(None);
            }
            region.constrain(i, j, value, strict_bound, route)?;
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
    /// predicate that is not over two distinct real clocks of the zone,
    /// [`ZoneError::NegativeClockValue`] for a zone admitting a negative
    /// clock, and [`ZoneError::Stopped`] when the kernel stops.
    pub fn region_normalize(
        &self,
        ceilings: &[W],
        diagonals: &[DiagonalPredicate<W>],
        route: &(impl Route + ?Sized),
    ) -> Result<Vec<Self>, ZoneError> {
        let mut regions = Vec::new();
        self.walk_regions(
            ceilings,
            diagonals,
            &mut || true,
            &mut |region| {
                W::reserve(&mut regions, 1, route)?;
                regions.push(region.copy(route)?);
                Ok(true)
            },
            route,
        )?;
        regions.sort();
        regions.dedup();
        Ok(regions)
    }

    /// [`Zone::region_normalize`] under a work budget: `step` is called
    /// once per elementary step, and `Ok(None)` means it answered `false`
    /// first, so the regions are not all known.
    ///
    /// # Errors
    ///
    /// Those of [`Zone::region_normalize`].
    pub fn region_normalize_stepped(
        &self,
        ceilings: &[W],
        diagonals: &[DiagonalPredicate<W>],
        step: &mut dyn FnMut() -> bool,
        route: &(impl Route + ?Sized),
    ) -> Result<Option<Vec<Self>>, ZoneError> {
        let mut regions = Vec::new();
        let flow = self.walk_regions(
            ceilings,
            diagonals,
            step,
            &mut |region| {
                W::reserve(&mut regions, 1, route)?;
                regions.push(region.copy(route)?);
                Ok(true)
            },
            route,
        )?;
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
    /// `step` is called once per elementary step, before it; when it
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
        step: &mut dyn FnMut() -> bool,
        route: &(impl Route + ?Sized),
    ) -> Result<Coverage, ZoneError> {
        self.check_dim(target)?;
        self.check_regions(ceilings, diagonals)?;
        if self.is_empty() {
            return Ok(Coverage::Covered);
        }
        if shape == TargetShape::UnionOfRegions {
            if !step() {
                return Ok(Coverage::Exhausted);
            }
            return Ok(if target.includes(self)? {
                Coverage::Covered
            } else {
                Coverage::NotCovered
            });
        }
        let flow = self.walk_regions(
            ceilings,
            diagonals,
            step,
            &mut |region| target.includes(region),
            route,
        )?;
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
    /// visitor answers `false` or `step` does.
    fn walk_regions(
        &self,
        ceilings: &[W],
        diagonals: &[DiagonalPredicate<W>],
        step: &mut dyn FnMut() -> bool,
        visit: &mut dyn FnMut(&Self) -> Result<bool, ZoneError>,
        route: &(impl Route + ?Sized),
    ) -> Result<Flow, ZoneError> {
        self.check_regions(ceilings, diagonals)?;
        if self.is_empty() {
            return Ok(Flow::Continue);
        }
        let mut walker = Walker {
            dim: self.dim,
            ceilings,
            diagonals,
            step,
            visit,
            route,
        };
        let cut = (Self::universe(self.dim, route)?, self.copy(route)?);
        walker.clock(1, cut, Vec::new())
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
struct Walker<'a, W: Exact, R: Route + ?Sized> {
    dim: usize,
    ceilings: &'a [W],
    diagonals: &'a [DiagonalPredicate<W>],
    step: &'a mut dyn FnMut() -> bool,
    visit: &'a mut dyn FnMut(&Zone<W>) -> Result<bool, ZoneError>,
    route: &'a R,
}

impl<W: Exact, R: Route + ?Sized> Walker<'_, W, R> {
    fn narrow(
        &mut self,
        cut: &Cut<W>,
        bounds: &[(usize, usize, &W, bool)],
    ) -> Result<Narrow<W>, ZoneError> {
        if !(self.step)() {
            return Ok(Narrow::Spent);
        }
        Ok(match Zone::narrowed(cut, bounds, self.route)? {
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
        let route = self.route;
        let ceiling = self.ceilings[clock - 1].copy(route)?;
        let meet = &cut.1;
        let lowest = match meet.bound(0, clock, route)? {
            Some((c, _)) => {
                let negated = c.negated(route)?;
                if negated > W::of(0) {
                    negated
                } else {
                    W::of(0)
                }
            }
            None => W::of(0),
        };
        let highest = meet.bound(clock, 0, route)?.map(|(c, _)| c);
        let k = if lowest < ceiling {
            lowest
        } else {
            ceiling.copy(route)?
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
        let route = self.route;
        let mut stack: Vec<ClockLevel<W>> = Vec::new();
        let mut result = match self.open_clock(clock, cut, places)? {
            Opened::Done(flow) => Some(flow),
            Opened::Level(level) => {
                W::reserve(&mut stack, 1, route)?;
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
            let minus = level.k.negated(route)?;
            let (narrowed, place) = match level.step {
                ClockStep::Whole => {
                    level.step = ClockStep::Next;
                    let bounds = [(clock, 0, &level.k, false), (0, clock, &minus, false)];
                    (self.narrow(&level.cut, &bounds)?, Place::Whole)
                }
                ClockStep::Next if level.k >= level.ceiling => {
                    level.step = ClockStep::Finish;
                    let below = level.ceiling.negated(route)?;
                    let bounds = [(0, clock, &below, true)];
                    (self.narrow(&level.cut, &bounds)?, Place::Saturated)
                }
                ClockStep::Next => {
                    level.step = ClockStep::Advance;
                    let upper = level.k.plus(&W::of(1), route)?;
                    let bounds = [(0, clock, &minus, true), (clock, 0, &upper, true)];
                    (
                        self.narrow(&level.cut, &bounds)?,
                        Place::Open(level.k.copy(route)?),
                    )
                }
                ClockStep::Advance => {
                    if level.highest.as_ref().is_some_and(|u| level.k >= *u) {
                        stack.pop();
                        result = Some(Flow::Continue);
                    } else {
                        level.k = level.k.plus(&W::of(1), route)?;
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
                    let mut places = Vec::new();
                    W::reserve(&mut places, level.places.len().saturating_add(1), route)?;
                    for earlier in &level.places {
                        places.push(earlier.copy(route)?);
                    }
                    places.push(place);
                    match self.open_clock(clock + 1, cut, places)? {
                        Opened::Done(flow) => result = Some(flow),
                        Opened::Level(next) => {
                            W::reserve(&mut stack, 1, route)?;
                            stack.push(next);
                        }
                    }
                }
            }
        }
    }

    /// The order of the fractional parts of the clocks strictly between two
    /// integers: `frac(x_a) ≺ frac(x_b)` is `x_a - x_b ≺ k_a - k_b`.
    fn fractions(&mut self, places: &[Place<W>], cut: Cut<W>) -> Result<Flow, ZoneError> {
        let route = self.route;
        let mut open: Vec<(usize, &W)> = Vec::new();
        W::reserve(&mut open, places.len(), route)?;
        open.extend(
            places
                .iter()
                .enumerate()
                .filter_map(|(k, place)| match place {
                    Place::Open(base) => Some((k + 1, base)),
                    _ => None,
                }),
        );
        let mut pairs = Vec::new();
        for (position, &(a, base_a)) in open.iter().enumerate() {
            for &(b, base_b) in &open[position + 1..] {
                W::reserve(&mut pairs, 1, route)?;
                pairs.push((a, b, base_a.minus(base_b, route)?));
            }
        }
        self.choices(&pairs, 0, cut)
    }

    /// Decide `pairs` and then the diagonals from `start` on, counting the
    /// pairs and diagonals as one run of levels: the order of the fractional
    /// parts, then each diagonal's truth, depth first on a heap stack
    /// (FR-356-AC-5).
    #[implements("FR-356-AC-5")]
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
        let route = self.route;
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
                    W::reserve(&mut stack, 1, route)?;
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
                let minus = gap.negated(route)?;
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
                let (value, minus) = (&predicate.value, predicate.value.negated(route)?);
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

#[cfg(test)]
mod tests;

#[cfg(test)]
mod region_tests;

#[cfg(kani)]
mod proofs;

#[cfg(test)]
mod funded_bound_tests {
    use super::*;
    use crate::exec_fixture::Root;
    use filament_exact::{Cancel, CancelCause};
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_foundation::stop_record::StopCause;
    use fsl_replay_base::test_support::prelude::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn stopped_by(error: &ModelKeyError, cause: StopCause) -> bool {
        match (error, cause) {
            (ModelKeyError::Stopped(stop), StopCause::StorageLimit) => {
                stop.cause == StopCause::StorageLimit
            }
            (ModelKeyError::Stopped(stop), StopCause::Deadline) => {
                stop.cause == StopCause::Deadline
            }
            _ => false,
        }
    }

    #[trace("FR-204-AC-45", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
    #[test]
    fn signed_source_universe_preserves_ordinary_matrix_prefix() {
        let root = Root::new();
        let exec = root.exec();
        let ordinary = Zone::universe_with_budget(4, &exec).unwrap();
        for end in [0, 1] {
            assert_eq!(
                Zone::universe_with_signed_origins_with_budget(4, end, &exec).unwrap(),
                ordinary,
                "no signed origins preserves every original matrix cell"
            );
        }
        let mut signed = Zone::universe_with_signed_origins_with_budget(4, 3, &exec).unwrap();
        assert_eq!(signed.bound(0, 1, &exec).unwrap(), None);
        assert_eq!(signed.bound(0, 2, &exec).unwrap(), None);
        assert_eq!(
            signed.bound(0, 3, &exec).unwrap(),
            Some((fixture_integer_value(0), false))
        );
        signed
            .constrain(1, 0, &fixture_integer_value(-1000), false, &exec)
            .unwrap();
        assert!(
            !signed.is_empty(),
            "source origins may be negative without making proposals negative"
        );
        let mut ordinary = ordinary;
        ordinary
            .constrain(1, 0, &fixture_integer_value(-1000), false, &exec)
            .unwrap();
        assert!(
            ordinary.is_empty(),
            "the original universe still requires nonnegative clocks"
        );
        assert!(
            Zone::universe_with_signed_origins_with_budget(4, 5, &exec).is_err(),
            "the signed domain cannot reach outside the native matrix"
        );
    }

    #[trace("FR-204-AC-45", "FSpec-FR-725-AC-18")]
    #[test]
    fn a_storage_stop_while_building_a_universe_is_a_stop() {
        let root = Root::new().with_retained_bytes(1);
        let exec = root.exec();
        let error = Zone::universe_with_signed_origins_with_budget(4, 3, &exec)
            .expect_err("sixteen cells exceed one retained byte");
        assert!(stopped_by(&error, StopCause::StorageLimit), "{error:?}");
        assert_eq!(exec.storage().budget().live(), 0);
    }

    #[trace("FR-204-AC-45", "FSpec-FR-725-AC-18")]
    #[test]
    fn a_deadline_while_building_a_universe_is_a_stop() {
        let cancel = Cancel::new();
        let root = Root::with_cancel(&cancel);
        let exec = root.exec();
        assert!(Zone::universe_with_budget(4, &exec).is_ok());
        cancel.cancel(CancelCause::Deadline);
        let error = Zone::universe_with_signed_origins_with_budget(4, 3, &exec)
            .expect_err("a tripped handle stops the build");
        assert!(stopped_by(&error, StopCause::Deadline), "{error:?}");
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn zone_bound_decode_keeps_large_strict_values_and_stops_on_a_byte_bound() {
        for (strict, negative) in [(true, false), (false, false), (true, true), (false, true)] {
            let large =
                fixture_integer("1606938044258990275541962092341162602522202993782792835301376");
            let root = Root::new();
            let exec = root.exec();
            let mut zone = Zone::universe(2, &exec).unwrap();
            let (left, right, value) = if negative {
                (0, 1, fixture_integer_neg(&large))
            } else {
                (1, 0, large)
            };
            zone.constrain(left, right, &value, strict, &exec).unwrap();
            let copied = zone.clone_with_budget(&exec).unwrap();
            assert_eq!(
                copied
                    .bound_with_budget(left, right, &exec)
                    .unwrap()
                    .unwrap(),
                zone.bound(left, right, &exec).unwrap()
            );
            assert_eq!(
                copied.bound_with_budget(0, 1, &exec).unwrap().unwrap(),
                zone.bound(0, 1, &exec).unwrap()
            );
            assert!(copied.bound_with_budget(2, 0, &exec).unwrap().is_err());
            let starved = Root::new().with_retained_bytes(0);
            let starved = starved.exec();
            let error = copied
                .bound_with_budget(left, right, &starved)
                .expect_err("a large value cannot be decoded with no retained bytes");
            assert!(stopped_by(&error, StopCause::StorageLimit), "{error:?}");
        }
    }
}

impl Zone<Integer> {
    /// Tighten one dense policy bound, admitting every exact scalar sum
    /// against the route's bounds and storage before materializing it.
    pub(crate) fn constrain_integer_with_budget(
        &mut self,
        left: usize,
        right: usize,
        bound: &Integer,
        strict: bool,
        exec: &(impl Route + ?Sized),
    ) -> Result<(), fsl_eval::simulation::model::ModelKeyError> {
        use fsl_eval::simulation::model::ModelKeyError;
        self.check_clock(left)
            .map_err(|_| ModelKeyError::SizeOverflow)?;
        self.check_clock(right)
            .map_err(|_| ModelKeyError::SizeOverflow)?;
        exec.bounds().poll()?;
        let doubled = sum_integer(bound, bound, false, exec)?;
        let encoded = if strict {
            doubled
        } else {
            sum_integer(&doubled, &Integer::one(), false, exec)?
        };
        let new = Some(encoded);
        if self.is_empty() || !tighter_integer(&new, self.cell(left, right), exec)? {
            return Ok(());
        }
        let loop_bound = add_cell_integer(self.cell(right, left), &new, exec)?;
        if tighter_integer(&loop_bound, &zero_le(), exec)? {
            self.make_empty();
            return Ok(());
        }
        let prior = self.clone_with_budget(exec)?;
        for row in 0..self.dim {
            let through = add_cell_integer(prior.cell(row, left), &new, exec)?;
            for column in 0..self.dim {
                exec.bounds().poll()?;
                let candidate = add_cell_integer(&through, prior.cell(right, column), exec)?;
                if tighter_integer(&candidate, prior.cell(row, column), exec)? {
                    self.cells[row * self.dim + column] = candidate;
                }
            }
        }
        Ok(())
    }
}

/// The model-key error of a kernel stop: the stop itself, unchanged.
fn key_stop(
    _exec: &(impl Route + ?Sized),
    stop: filament_exact::Stop,
) -> fsl_eval::simulation::model::ModelKeyError {
    fsl_eval::simulation::model::ModelKeyError::from(stop)
}

fn sum_integer(
    left: &Integer,
    right: &Integer,
    subtract: bool,
    exec: &(impl Route + ?Sized),
) -> Result<Integer, fsl_eval::simulation::model::ModelKeyError> {
    use filament_exact::{IntegerArithmetic, Outcome};
    exec.bounds().poll()?;
    let operation = if subtract {
        IntegerArithmetic::Subtract(left, right)
    } else {
        IntegerArithmetic::Add(left, right)
    };
    match filament_exact::evaluate_integer_arithmetic(
        operation,
        None,
        exec.bounds(),
        exec.storage(),
    ) {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(key_stop(exec, stop)),
    }
}

/// `value` halved, rounding toward negative infinity, for an even `value`.
fn halve_integer(
    value: &Integer,
    two: &Integer,
    exec: &(impl Route + ?Sized),
) -> Result<Integer, fsl_eval::simulation::model::ModelKeyError> {
    use filament_exact::{DivisionMember, DivisionProfile, IntegerDomain, Outcome};
    exec.bounds().poll()?;
    match filament_exact::divide(
        DivisionProfile::Floor,
        DivisionMember::Quotient,
        value,
        two,
        &IntegerDomain::Mathematical,
        exec.bounds(),
        exec.storage(),
    ) {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(key_stop(exec, stop)),
    }
}

fn add_cell_integer(
    left: &Cell<Integer>,
    right: &Cell<Integer>,
    exec: &(impl Route + ?Sized),
) -> Result<Cell<Integer>, fsl_eval::simulation::model::ModelKeyError> {
    let (Some(left), Some(right)) = (left, right) else {
        return Ok(None);
    };
    let combined = sum_integer(left, right, false, exec)?;
    let exact = if left.is_even() && right.is_even() {
        combined
    } else {
        sum_integer(&combined, &Integer::one(), true, exec)?
    };
    Ok(Some(exact))
}

#[implements("FR-226-AC-13")]
fn tighter_integer(
    left: &Cell<Integer>,
    right: &Cell<Integer>,
    exec: &(impl Route + ?Sized),
) -> Result<bool, fsl_eval::simulation::model::ModelKeyError> {
    use filament_exact::{OrderedOperands, OrderingOperator, Outcome};
    let (Some(left), Some(right)) = (left, right) else {
        exec.bounds().poll()?;
        return Ok(left.is_some());
    };
    match filament_exact::order_numbers(
        OrderingOperator::Less,
        OrderedOperands::Integers(left, right),
        exec.bounds(),
        exec.storage(),
    ) {
        Outcome::Completed(less) => Ok(less),
        Outcome::Stopped(stop) => Err(key_stop(exec, stop)),
    }
}

/// One cancellation and deadline check of a reference scope's route.
fn reference_poll(
    resources: &mut crate::ReferenceScope<'_, '_, '_, '_>,
) -> Result<(), crate::ReferenceCodecError> {
    let (_, bounds, _) = resources.resource_identity();
    match bounds.poll() {
        Ok(()) => Ok(()),
        Err(stop) => {
            Err(resources
                .resource_key_error(fsl_eval::simulation::model::ModelKeyError::from(stop)))
        }
    }
}
