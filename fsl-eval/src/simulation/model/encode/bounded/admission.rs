// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared native admission failure order and funded identity comparisons.

use super::*;
use ix_trace_rs::implements;

#[derive(Clone, Copy)]
pub(super) enum OutputPurpose {
    Temporary,
    Final,
}

impl Scope<'_> {
    #[implements("FR-120-AC-42")]
    pub(super) fn encoding_result<T>(
        &self,
        result: Result<T, Error>,
        ordered: bool,
    ) -> Result<T, ModelKeyError> {
        let native_allocation =
            self.refused.borrow().is_none() && matches!(&result, Err(Error::Allocation { .. }));
        let result = result.map_err(|error| {
            let original = match error {
                Error::Limit(_) | Error::Allocation { .. } => {
                    ModelKeyError::Encoding(EncodingRefusal::of(&error, self.identity))
                }
                Error::ReservationDenied { .. } => ModelKeyError::Denied,
                _ => ModelKeyError::Unsupported("canonical value"),
            };
            self.preserve_key_failure(original)
        });
        if ordered {
            // The diagnostic envelope keeps its original first failed operation.
            if let Some(error) = self.refused.borrow_mut().take() {
                return Err(error);
            }
        }
        // Admission and physical failures retain precedence over later polling.
        // Ordinary semantic refusals retain their post-action cancellation order.
        if !self.has_admission_or_allocation_refusal() && !native_allocation {
            self.poll()?;
        }
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        result
    }

    #[implements("FR-120-AC-42")]
    pub(super) fn text_equal(&self, left: &str, right: &str) -> Result<bool, ModelKeyError> {
        if self.admission.is_none() {
            return Ok(left == right);
        }
        self.work(1)?;
        if left.len() != right.len() {
            return Ok(false);
        }
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.work(1)?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }
}
