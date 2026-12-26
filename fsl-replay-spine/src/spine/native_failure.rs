// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay-owned records of the two native failures a clause refusal carries.
//!
//! The evaluator's own failure values never appear in a public item of this
//! module's crate; each is read once, at the boundary, into the record here
//! that keeps what the consumers use: the original physical allocation
//! failure with its checked expression point, and the identity encoding
//! refusal with its catalog fields and display text.

use filament_semantic_value::location::ExpressionLocation;
use fsl_foundation::diagnostic::LimitExceeded;

/// The original native construction failure of a clause evaluation.
///
/// Its `Debug` text is the evaluator outcome's, byte for byte.
#[derive(Clone, Eq, PartialEq)]
pub enum NativeConstructionFailure {
    /// An original native allocation failed at the evaluation's available
    /// checked location, without reaching a configured limit.
    Allocation {
        /// Bytes physically requested by the original native allocator.
        requested: usize,
        /// The evaluation's original point, absent when its reader has none.
        location: Option<ExpressionLocation>,
    },
    /// The original kernel stop when construction produces no portable record.
    KernelStop(filament_exact::Stop),
    /// Any other evaluator outcome, kept as its debug text; it names no
    /// allocation, so no consumer reads more than that it happened.
    Other(String),
}

/// Internal operations on [`NativeConstructionFailure`] used by higher replay layers.
#[doc(hidden)]
pub trait NativeConstructionFailureExt: Sized {
    /// Read the evaluator's outcome into this record.
    fn from_outcome(outcome: crate::spine_eval_api::ClauseOutcome) -> Self;
}

impl NativeConstructionFailureExt for NativeConstructionFailure {
    fn from_outcome(outcome: fsl_eval::simulation::model::ClauseOutcome) -> Self {
        match outcome {
            fsl_eval::simulation::model::ClauseOutcome::Allocation {
                requested,
                location,
            } => Self::Allocation {
                requested,
                location,
            },
            other => Self::Other(format!("{other:?}")),
        }
    }
}

impl core::fmt::Debug for NativeConstructionFailure {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Allocation {
                requested,
                location,
            } => f
                .debug_struct("Allocation")
                .field("requested", requested)
                .field("location", location)
                .finish(),
            Self::KernelStop(stop) => f.debug_tuple("KernelStop").field(stop).finish(),
            Self::Other(text) => f.write_str(text),
        }
    }
}

/// Why canonical identity encoding of a value was refused.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum IdentityEncodingRefusal {
    /// No RFC 8785 encoding exists for the value.
    #[error("no RFC 8785 encoding: {0}")]
    NoEncoding(String),
    /// The value's canonical bytes would exceed `identity.input_bytes`.
    #[error("{0}")]
    Limit(LimitExceeded),
    /// A heap reservation for the value's canonical bytes failed.
    #[error("resource_exhausted/allocation-failed: {requested} bytes")]
    Allocation {
        /// The size in bytes of the reservation that failed.
        requested: usize,
    },
}

impl IdentityEncodingRefusal {
    /// Read the evaluator's refusal into this record.
    pub(crate) fn from_refusal(refusal: fsl_foundation::diagnostic::EncodingRefusal) -> Self {
        match refusal {
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding(reason) => {
                Self::NoEncoding(reason)
            }
            fsl_foundation::diagnostic::EncodingRefusal::Limit(limit) => Self::Limit(limit),
            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested } => {
                Self::Allocation { requested }
            }
        }
    }

    /// The catalog code of this refusal.
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        use filament_semantic_value::catalog::{CatalogCode, CatalogCoded};
        match self {
            Self::Limit(limit) => limit.catalog_code(),
            Self::Allocation { .. } => CatalogCode::new("resource_exhausted", "allocation-failed"),
            Self::NoEncoding(_) => CatalogCode::new("invalid_runtime_input", "invalid-value"),
        }
    }
}
