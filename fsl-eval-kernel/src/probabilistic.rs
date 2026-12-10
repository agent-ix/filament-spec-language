// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free interfaces used by probabilistic identity encoders.

use filament_canonical::Error;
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
    fn integer_text(&mut self, value: &Integer, max_bytes: u64) -> Result<String, Error>;

    /// Project the reference with the model owner's established identity form.
    #[implements("FR-196-AC-6")]
    fn reference_value(&mut self, reference: &ObjectReference) -> crate::Enc;
}
