// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared native admission failure order and bounded identity comparisons.

use super::*;
use ix_trace_rs::implements;

impl Scope<'_> {
    #[implements("FR-120-AC-42")]
    pub(super) fn encoding_result<T>(
        &self,
        result: Result<T, Error>,
        ordered: bool,
    ) -> Result<T, ModelKeyError> {
        let native_allocation =
            self.refused.borrow().is_none() && matches!(&result, Err(Error::Allocation { .. }));
        let latched_allocation = matches!(
            self.refused.borrow().as_ref(),
            Some(ModelKeyError::Encoding(EncodingRefusal::Allocation { .. }))
        );
        if latched_allocation {
            return Err(self.refused.borrow_mut().take().expect("latched allocation"));
        }
        if native_allocation {
            return result.map_err(|error| match error {
                Error::Allocation { .. } => {
                    ModelKeyError::Encoding(EncodingRefusal::of(&error, self.identity))
                }
                Error::Limit(_) => {
                    ModelKeyError::Encoding(EncodingRefusal::of(&error, self.identity))
                }
                _ => ModelKeyError::Unsupported("canonical value"),
            });
        }
        let result = result.map_err(|error| match error {
            Error::Limit(_) | Error::Allocation { .. } => {
                ModelKeyError::Encoding(EncodingRefusal::of(&error, self.identity))
            }
            _ => ModelKeyError::Unsupported("canonical value"),
        });
        if ordered {
            // The diagnostic envelope keeps its original first failed operation.
            if let Some(error) = self.refused.borrow_mut().take() {
                return Err(error);
            }
        }
        // A stop or a physical failure retains precedence over later polling.
        // Ordinary semantic refusals retain their post-action cancellation order.
        if !native_allocation {
            self.poll()?;
        }
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        result
    }

    #[implements("FR-120-AC-42")]
    pub(super) fn text_equal(&self, left: &str, right: &str) -> Result<bool, ModelKeyError> {
        self.poll()?;
        Ok(left == right)
    }
}
