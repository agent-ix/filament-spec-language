// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free interfaces used by probabilistic identity encoders.

use filament_canonical::{Error, Sink, Writer};
use filament_exact::{Integer, ObjectReference};
use ix_trace_rs::implements;

/// The model-owned admission and reference projection required by a
/// probabilistic product-key encoder.
///
/// The implementation stays with `simulation::model`, where the caller's
/// existing work and storage budget and reference identity rules are owned.
pub trait ProbabilisticKeyBudget {
    /// Admit and render one integer through the caller's existing budget.
    ///
    /// # Errors
    /// The existing caller's budget denial or canonical writer limit.
    #[implements("FR-196-AC-6", "FR-196-AC-9")]
    fn write_integer<S: Sink + ?Sized>(
        &mut self,
        value: &Integer,
        max_bytes: u64,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error>;

    /// Write the reference using the model owner's established projection.
    ///
    /// # Errors
    /// The canonical writer's encoding refusal.
    #[implements("FR-196-AC-6")]
    fn write_reference<S: Sink + ?Sized>(
        &mut self,
        reference: &ObjectReference,
        writer: &mut Writer<'_, S>,
    ) -> Result<(), Error>;
}
