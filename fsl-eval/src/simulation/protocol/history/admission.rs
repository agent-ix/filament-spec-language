// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed admission for the diagnostic history relation's native projections.

use ix_trace_rs::implements;

use filament_exact::{
    Charge, ChargePoint, Integer, IntegerDecimalBudget, LimitKind, Reservation, ReservationDenied,
};
use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
use fsl_semantics::model::object_environment::ReferenceOriginProjectionError;

use crate::simulation::model::{ModelKeyBudget, ModelKeyError};

#[cfg(test)]
mod key_tests;

/// The original diagnostic owner, never a second set of work/storage counters.
/// The first denied operation is retained before the encoder's generic denial.
pub(super) struct Admission<'a> {
    owner: &'a DiagnosticBudget,
    denied: Option<ProjectionStop>,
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

impl<'a> Admission<'a> {
    pub(super) fn new(owner: &'a DiagnosticBudget) -> Self {
        Self {
            owner,
            denied: None,
        }
    }

    fn admit(&mut self, result: Result<(), BudgetStop>) -> Result<(), ReservationDenied> {
        match result {
            Ok(()) => Ok(()),
            Err(stop) => {
                if self.denied.is_none() {
                    self.denied = Some(ProjectionStop::Owned(stop));
                }
                Err(ReservationDenied)
            }
        }
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn finish<T>(
        &mut self,
        result: Result<T, ModelKeyError>,
    ) -> Result<T, ProjectionStop> {
        // An owner denial takes precedence over a later observation of the
        // shared cancellation token. No denied charge becomes consumption.
        if let Some(stop) = self.denied.take() {
            return Err(stop);
        }
        result.map_err(ProjectionStop::Native)
    }

    pub(super) fn compare(&mut self, left: &[u8], right: &[u8]) -> Result<bool, ProjectionStop> {
        let mut left = left.iter();
        let mut right = right.iter();
        loop {
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(1u64)))
                .map_err(ProjectionStop::Owned)?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
}

impl Reservation for Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let bytes = match u64::try_from(bytes) {
            Ok(bytes) => bytes,
            Err(_) => {
                if self.denied.is_none() {
                    self.denied = Some(ProjectionStop::Native(ModelKeyError::SizeOverflow));
                }
                return Err(ReservationDenied);
            }
        };
        self.admit(self.owner.retain(bytes))
    }
}

impl IntegerDecimalBudget for Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.admit(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
        )
    }
}

impl ModelKeyBudget for Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn preserve_key_failure(&mut self, original: ModelKeyError) -> ModelKeyError {
        if self.denied.is_none() {
            self.denied = Some(ProjectionStop::Native(original));
        }
        ModelKeyError::Denied
    }

    #[implements("FR-226-AC-13")]
    fn permit_key_allocation(&mut self, _requested: usize) -> Result<(), ReservationDenied> {
        if self.denied.is_some() {
            return Err(ReservationDenied);
        }
        // Physical permission observes this SAME owner's cancellation without
        // charging allocator capacity as initialized retained data.
        self.admit(
            self.owner
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::zero())),
        )
    }

    #[implements("FR-226-AC-13")]
    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), ReservationDenied> {
        Reservation::reserve(self, initialized_bytes)
    }

    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.admit(
            self.owner.charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .size(LimitKind::IntegerBits, value.magnitude_bits()),
            ),
        )
    }
}
