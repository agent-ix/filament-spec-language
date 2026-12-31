// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical packed rows for finite typed model products.

use filament_exact::Bounds;
use fsl_eval_kernel::model_rows::{ModelRowError, ModelRowId, ProductKey, SchemaRows};
use fsl_eval_kernel::row_view::{RowBuffer, RowRef};
use ix_trace_rs::implements;

use super::super::runtime_contract::RowLayout;
use super::super::runtime_contract::RowLayoutErrorCode;
use super::{ModelSimState, PackedLayout};

/// A product key and its owner-scoped canonical row storage.
#[derive(Debug)]
pub struct PackedProductDirectory {
    key: ProductKey,
}

impl PackedProductDirectory {
    /// Ordered identity of the rows retained by this directory.
    #[must_use]
    pub fn key(&self) -> &ProductKey {
        &self.key
    }

    /// Use one canonical product row while its arena remains borrowed.
    pub fn row<R: SchemaRows, T>(
        &self,
        rows: &R,
        id: ModelRowId,
        visit: impl FnOnce(RowRef<'_>) -> T,
    ) -> Result<T, ModelRowError> {
        rows.with_row_view(&id, visit)
    }

    /// Compare product identity with two request-owned row stores.
    pub fn structurally_eq<R: SchemaRows>(
        &self,
        rows: &R,
        other: &Self,
        other_rows: &R,
    ) -> Result<bool, ModelRowError> {
        self.key.structurally_eq(rows, &other.key, other_rows)
    }

    /// Compare products from independently prepared compatible layouts.
    pub fn structurally_eq_with_layouts<R: SchemaRows>(
        &self,
        layout: &PackedLayout,
        rows: &R,
        other: &Self,
        other_layout: &PackedLayout,
        other_rows: &R,
    ) -> Result<bool, ModelRowError> {
        if self.key.rows().len() != other.key.rows().len() {
            return Ok(false);
        }
        for (left, right) in self.key.rows().iter().zip(other.key.rows()) {
            let equal = rows.with_row_view(left, |left_row| {
                other_rows.with_row_view(right, |right_row| {
                    layout.equivalent_rows(left_row, other_layout, right_row)
                })
            })??;
            let equal = equal.map_err(|error| match error.code {
                RowLayoutErrorCode::UnsupportedDomain => ModelRowError::UnsupportedDomain,
                RowLayoutErrorCode::Allocation => ModelRowError::Allocation,
                RowLayoutErrorCode::InvalidSchema => ModelRowError::InvalidSchema,
                RowLayoutErrorCode::InvalidLength => ModelRowError::InvalidLength,
                RowLayoutErrorCode::NonCanonicalPadding => ModelRowError::NonCanonicalPadding,
                RowLayoutErrorCode::WrongSchema => ModelRowError::WrongSchema,
                RowLayoutErrorCode::UnknownField => ModelRowError::UnknownField,
                RowLayoutErrorCode::InvalidPath => ModelRowError::InvalidPath,
                RowLayoutErrorCode::DuplicateTarget => ModelRowError::DuplicateTarget,
                RowLayoutErrorCode::UnknownTarget => ModelRowError::UnknownTarget,
                RowLayoutErrorCode::Stopped => ModelRowError::Stopped,
            })?;
            if !equal {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl PackedLayout {
    /// Encode one finite product state into its owner-scoped canonical row.
    #[must_use]
    #[implements("FR-101-AC-21")]
    pub fn pack_product_directory<R: SchemaRows>(
        &self,
        state: &ModelSimState,
        rows: &mut R,
        bounds: &Bounds,
    ) -> Result<Option<PackedProductDirectory>, ModelRowError> {
        if rows.schema() != self.schema() {
            return Err(ModelRowError::WrongSchema);
        }
        let mut buffer = RowBuffer::new();
        if let Err(error) = self.encode_fields(state, &mut buffer, bounds) {
            return match error.code {
                RowLayoutErrorCode::UnsupportedDomain => Ok(None),
                RowLayoutErrorCode::Allocation => Err(ModelRowError::Allocation),
                RowLayoutErrorCode::InvalidSchema => Err(ModelRowError::InvalidSchema),
                RowLayoutErrorCode::InvalidLength => Err(ModelRowError::InvalidLength),
                RowLayoutErrorCode::NonCanonicalPadding => Err(ModelRowError::NonCanonicalPadding),
                RowLayoutErrorCode::WrongSchema => Err(ModelRowError::WrongSchema),
                RowLayoutErrorCode::UnknownField => Err(ModelRowError::UnknownField),
                RowLayoutErrorCode::InvalidPath => Err(ModelRowError::InvalidPath),
                RowLayoutErrorCode::DuplicateTarget => Err(ModelRowError::DuplicateTarget),
                RowLayoutErrorCode::UnknownTarget => Err(ModelRowError::UnknownTarget),
                RowLayoutErrorCode::Stopped => Err(ModelRowError::Stopped),
            };
        }
        let mut product_rows = Vec::new();
        product_rows
            .try_reserve_exact(1)
            .map_err(|_| ModelRowError::Allocation)?;
        let row = buffer.try_row(self.schema())?;
        let row_id = rows.intern_row(row)?;
        product_rows.push(row_id);
        let key = ProductKey::new(rows, product_rows)?;
        Ok(Some(PackedProductDirectory { key }))
    }
}

#[cfg(feature = "test-support")]
pub(super) mod test_support {
    use std::cell::RefCell;

    /// Ordinary checked product dispatch boundaries observed by traversal tests.
    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    pub enum ProductRouteBoundary {
        /// Entry to the checked product.
        Entered,
        /// The common C2 director selected the next FIFO parent.
        OrderedParent(usize),
        /// A discovered row is about to be expanded.
        BeforeExpansion(usize),
        /// The shared FIFO lent a retained row to the borrowed relation.
        BorrowedParent(usize),
        /// Partial-order reduction removed at least one enabled transition.
        ReductionPruned { before: usize, after: usize },
        /// Transition count immediately before an attempted edge.
        BeforeTransition(usize),
        /// Return from the checked product.
        Exited,
    }

    type BoundaryObserver = Box<dyn Fn(ProductRouteBoundary)>;

    thread_local! {
        static BOUNDARIES: RefCell<Option<BoundaryObserver>> = const { RefCell::new(None) };
    }

    /// Scope of one observed checked product.
    #[must_use]
    pub struct ProductObservation(());

    impl Drop for ProductObservation {
        fn drop(&mut self) {
            record_product_boundary(ProductRouteBoundary::Exited);
        }
    }

    /// Observe checked product dispatch boundaries.
    pub fn observe_product_boundaries<R>(
        observer: impl Fn(ProductRouteBoundary) + 'static,
        run: impl FnOnce() -> R,
    ) -> R {
        struct Restore(Option<BoundaryObserver>);
        impl Drop for Restore {
            fn drop(&mut self) {
                BOUNDARIES.with_borrow_mut(|observer| {
                    *observer = self.0.take();
                });
            }
        }

        let previous =
            BOUNDARIES.with_borrow_mut(|slot| std::mem::replace(slot, Some(Box::new(observer))));
        let _restore = Restore(previous);
        run()
    }

    /// Mark entry and exit of an ordinary checked product for a test.
    #[must_use]
    pub fn begin_product_observation() -> ProductObservation {
        record_product_boundary(ProductRouteBoundary::Entered);
        ProductObservation(())
    }

    /// Record an ordinary evaluation boundary for a test observer.
    pub fn record_product_boundary(boundary: ProductRouteBoundary) {
        BOUNDARIES.with_borrow(|observer| {
            if let Some(observer) = observer {
                observer(boundary);
            }
        });
    }
}
