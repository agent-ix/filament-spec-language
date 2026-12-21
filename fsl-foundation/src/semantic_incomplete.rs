// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain-data snapshot of a shared semantic incomplete cause.

use alloc::{boxed::Box, string::String, sync::Arc};
use core::{mem::size_of, ops::Deref, sync::atomic::AtomicUsize};
use filament_exact::{Bounds, Stop, StorageBudget, StorageLease};
use filament_semantic_value::catalog::projection::{ProjectedFields, ProjectionError};
use filament_semantic_value::incomplete::IncompleteCoded;
use filament_semantic_value::value_path::RuntimeValuePath;
use ix_trace_rs::implements;

/// Shared code, catalog fields, and occurrence identity retained by FSL.
#[derive(Debug)]
pub struct SemanticIncomplete {
    /// The shared catalog code.
    pub code: String,
    /// The shared catalog cause.
    pub cause: String,
    /// The shared catalog-defined cause fields.
    pub fields: IncompleteFields,
    /// The source occurrence index, when the cause exposes one.
    pub occurrence_index: Option<usize>,
    /// The exact typed path to the unavailable occurrence, when the cause owns one.
    pub value_path: Option<RuntimeValuePath>,
    /// Original typed cause retained while its owner-funded fields/path remain pending.
    pub source: Option<Box<dyn IncompleteCoded>>,
}

/// An immutable family outcome whose reservation follows every shared reader.
pub type SharedSemanticIncomplete = Arc<RetainedSemanticIncomplete>;

/// One retained semantic outcome and the lease covering its shared allocation.
#[derive(Debug)]
pub struct RetainedSemanticIncomplete {
    value: SemanticIncomplete,
    _lease: StorageLease,
}

#[repr(C)]
struct SharedAllocation {
    strong: AtomicUsize,
    weak: AtomicUsize,
    payload: RetainedSemanticIncomplete,
}

impl RetainedSemanticIncomplete {
    /// Share the original outcome after polling and reserving its live bytes.
    /// Allocations already owned by the payload move unchanged.
    ///
    /// # Errors
    /// A stop returns the original owned payload and the unchanged kernel stop.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn admit(
        value: Box<SemanticIncomplete>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SharedSemanticIncomplete, (Box<SemanticIncomplete>, Stop)> {
        if let Err(stop) = bounds.poll() {
            return Err((value, stop));
        }
        let bytes = size_of::<SharedAllocation>();
        match storage.reserve(filament_exact::length_amount(bytes)) {
            Ok(lease) => Ok(Arc::new(Self {
                value: *value,
                _lease: lease,
            })),
            Err(stop) => Err((value, stop)),
        }
    }
}

impl Deref for RetainedSemanticIncomplete {
    type Target = SemanticIncomplete;

    fn deref(&self) -> &Self::Target {
        &self.value
    }
}

/// Whether the owning family's catalog projection has run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IncompleteFields {
    /// The original cause still needs an owner-funded projection.
    Unprojected,
    /// Projection completed; `None` means the cause exposes no fields.
    Projected(Option<ProjectedFields>),
    /// The owning family has no controlled projection capability.
    Unavailable,
}

/// Why a snapshot cannot provide a projected field view.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IncompleteProjectionState {
    /// Owner-funded projection has not run.
    Pending,
    /// The original family has no controlled projection capability.
    Unavailable,
}

/// A semantic-incomplete projection did not complete.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum IncompleteProjectionFailure<E> {
    /// No original cause is retained to project.
    Pending,
    /// The family has no controlled projection hook.
    Unavailable,
    /// The original owner's admission refused, or the kernel stopped the
    /// projection.
    Projection(ProjectionError<E>),
}

impl SemanticIncomplete {
    /// Project fields under the caller's actual owner admission: `before`
    /// admits each retained byte count, `bounds` and `storage` bound the work.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn project_fields<E>(
        &mut self,
        bounds: &Bounds,
        storage: &StorageBudget,
        before: &mut impl FnMut(usize) -> Result<(), E>,
    ) -> Result<(), IncompleteProjectionFailure<E>> {
        if !matches!(&self.fields, IncompleteFields::Unprojected) {
            return match &self.fields {
                IncompleteFields::Projected(_) => Ok(()),
                IncompleteFields::Unavailable => Err(IncompleteProjectionFailure::Unavailable),
                IncompleteFields::Unprojected => Err(IncompleteProjectionFailure::Pending),
            };
        }
        let Some(source) = &self.source else {
            return Err(IncompleteProjectionFailure::Pending);
        };
        match filament_semantic_value::catalog::projection::incomplete_fields(
            source.as_ref(),
            bounds,
            storage,
            before,
        ) {
            Ok(Ok(fields)) => {
                self.fields = IncompleteFields::Projected(fields);
                Ok(())
            }
            Ok(Err(_unavailable)) => {
                self.fields = IncompleteFields::Unavailable;
                Err(IncompleteProjectionFailure::Unavailable)
            }
            Err(failure) => Err(IncompleteProjectionFailure::Projection(failure)),
        }
    }

    /// Borrow the original typed path without making an unfunded deep copy.
    #[implements("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn source_value_path(&self) -> Option<&RuntimeValuePath> {
        self.value_path
            .as_ref()
            .or_else(|| self.source.as_ref().and_then(|source| source.value_path()))
    }

    /// Borrow fields only after the owning incomplete hook has run.
    #[implements("FSpec-FR-331-AC-87")]
    pub fn projected_fields(&self) -> Result<Option<&ProjectedFields>, IncompleteProjectionState> {
        match &self.fields {
            IncompleteFields::Unprojected => Err(IncompleteProjectionState::Pending),
            IncompleteFields::Projected(fields) => Ok(fields.as_ref()),
            IncompleteFields::Unavailable => Err(IncompleteProjectionState::Unavailable),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{IncompleteFields, SemanticIncomplete};
    use alloc::boxed::Box;
    use core::convert::Infallible;
    use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
    use filament_semantic_value::catalog::CatalogCode;
    use filament_semantic_value::incomplete::IncompleteCoded;
    use ix_trace_rs::trace;

    #[derive(Debug)]
    struct Cause;

    impl IncompleteCoded for Cause {
        fn catalog_code(&self) -> CatalogCode {
            CatalogCode::new("incomplete_population", "unclosed-subtypes")
        }

        fn project_incomplete_fields(
            &self,
            output: &mut FieldFormatter<'_>,
        ) -> Result<Option<()>, ProjectionFailure> {
            output.text("type", "Vehicle")?;
            Ok(Some(()))
        }
    }

    /// FSpec FR-331-AC-87: the original cause remains available until its owner funds projection.
    #[test]
    #[trace("FSpec-FR-331-AC-87")]
    fn incomplete_fields_project_through_the_supplied_owner() {
        let mut cause = SemanticIncomplete {
            code: "incomplete_population".into(),
            cause: "unclosed-subtypes".into(),
            fields: IncompleteFields::Unprojected,
            occurrence_index: None,
            value_path: None,
            source: Some(Box::new(Cause)),
        };
        let mut requests = 0;
        let bounds = filament_exact::Bounds::new(
            filament_exact::ValueLimits {
                integer_bits: 64,
                decimal_digits: 64,
                scale_expansion: 64,
                text_input_bytes: 64,
                text_scalars: 64,
                normalized_scalars: 64,
                unit_edges: 64,
                value_occurrences: 64,
            },
            filament_exact::Cancel::new(),
        );
        let storage =
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 4096);
        cause
            .project_fields(&bounds, &storage, &mut |_| {
                requests += 1;
                Ok::<(), Infallible>(())
            })
            .expect("the controlled hook projects with owner admission");
        assert!(requests > 0);
        assert_eq!(
            cause
                .projected_fields()
                .expect("projection completed")
                .expect("hook supplied fields")
                .get("type"),
            Some("Vehicle")
        );
    }
}
