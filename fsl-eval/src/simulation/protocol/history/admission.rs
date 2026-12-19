// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed admission for the diagnostic history relation's native projections.

use ix_trace_rs::implements;

use filament_eval::StorageLimits;
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_semantics::model::object_environment::ReferenceOriginProjectionError;

use crate::context::{EvalContext, StorageSettings};
use crate::simulation::model::ModelKeyError;

#[cfg(test)]
mod key_tests;

/// The original diagnostic owner, never a second set of storage counters.
pub(super) struct Admission<'a> {
    owner: &'a DiagnosticBudget,
}

/// The execution context of one native diagnostic operation: the owner's own
/// value bounds and cancellation handle, with its retained-byte grant bounding
/// both storage owners.
pub(super) fn diagnostic_context(owner: &DiagnosticBudget) -> EvalContext<'_> {
    let retained = owner.retained_bound();
    let setting = fsl_foundation::Setting::AnalysisRetainedBytes.name();
    EvalContext::route_root(
        owner.bounds(),
        StorageLimits {
            pending_bytes: retained,
            builder_bytes: retained,
        },
        StorageSettings {
            builder: setting,
            pending: setting,
        },
    )
}

pub(super) enum ProjectionStop {
    Owned(BudgetStop),
    /// Original native Vec reservation failure. The actual argument is an
    /// additional element count, not bytes or a classified allocator reason.
    VecReservation {
        additional: usize,
        original: std::collections::TryReserveError,
    },
    Native(ModelKeyError),
    Origins(ReferenceOriginProjectionError),
    ObservationPreparation(fsl_semantics::model::observation::ObservationPreparationError),
    Environment(filament_semantic_value::declaration::EnvironmentFailure),
    ClockIdentity(
        fsl_semantics::model::clock_reference::identity::IdentityError<core::convert::Infallible>,
    ),
    IdentityCopy(filament_exact::IdentityCopyError<core::convert::Infallible>),
    NonCanonicalInteger(filament_exact::NonCanonicalInteger),
    IntegerDecimal(filament_exact::IntegerDecimalError),
    UniverseIdentity(fsl_semantics::model::normalize::UniverseIdentityError),
    EmptyObjectIdentity(filament_exact::EmptyObjectIdentity),
    Fault(filament_semantic_value::catalog::InternalFault),
}

impl core::fmt::Debug for ProjectionStop {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Owned(original) => formatter.debug_tuple("Owned").field(original).finish(),
            Self::VecReservation {
                additional,
                original,
            } => formatter
                .debug_struct("VecReservation")
                .field("additional", additional)
                .field("original", original)
                .finish(),
            Self::Native(original) => formatter.debug_tuple("Native").field(original).finish(),
            Self::Origins(original) => formatter.debug_tuple("Origins").field(original).finish(),
            Self::ObservationPreparation(original) => formatter
                .debug_tuple("ObservationPreparation")
                .field(original)
                .finish(),
            Self::Environment(original) => formatter
                .debug_tuple("Environment")
                .field(original)
                .finish(),
            Self::ClockIdentity(original) => formatter
                .debug_tuple("ClockIdentity")
                .field(original)
                .finish(),
            Self::IdentityCopy(original) => formatter
                .debug_tuple("IdentityCopy")
                .field(original)
                .finish(),
            Self::NonCanonicalInteger(original) => formatter
                .debug_tuple("NonCanonicalInteger")
                .field(original)
                .finish(),
            Self::IntegerDecimal(original) => formatter
                .debug_tuple("IntegerDecimal")
                .field(original)
                .finish(),
            Self::UniverseIdentity(original) => formatter
                .debug_tuple("UniverseIdentity")
                .field(original)
                .finish(),
            Self::EmptyObjectIdentity(original) => formatter
                .debug_tuple("EmptyObjectIdentity")
                .field(original)
                .finish(),
            Self::Fault(original) => formatter.debug_tuple("Fault").field(original).finish(),
        }
    }
}

/// The text of the marker a diagnostic construction unwinds with after its
/// owner has recorded the original cause.
pub(super) const UNWOUND: &str = "diagnostic construction unwound";

/// The error a native construction returns to unwind to its owner, which
/// holds the original cause.
pub(super) fn unwound() -> ModelKeyError {
    ModelKeyError::Unsupported(UNWOUND)
}

impl<'a> Admission<'a> {
    pub(super) fn new(owner: &'a DiagnosticBudget) -> Self {
        Self { owner }
    }

    /// The context a native key construction runs under.
    pub(super) fn context(&self) -> EvalContext<'a> {
        diagnostic_context(self.owner)
    }

    /// The construction's result with its kernel stop as the owner's own.
    #[implements("FR-226-AC-13")]
    pub(super) fn finish<T>(
        &mut self,
        result: Result<T, ModelKeyError>,
    ) -> Result<T, ProjectionStop> {
        result.map_err(|error| match error {
            ModelKeyError::Stopped(stop) => ProjectionStop::Owned(BudgetStop::from(stop)),
            other => ProjectionStop::Native(other),
        })
    }

    /// Compare two byte strings, observing cancellation at every byte.
    pub(super) fn compare(&mut self, left: &[u8], right: &[u8]) -> Result<bool, ProjectionStop> {
        let mut left = left.iter();
        let mut right = right.iter();
        loop {
            self.owner
                .bounds()
                .poll()
                .map_err(|stop| ProjectionStop::Owned(BudgetStop::from(stop)))?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
}
