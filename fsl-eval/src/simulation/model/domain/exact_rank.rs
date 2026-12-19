// SPDX-License-Identifier: AGPL-3.0-or-later
//! Domain counts and ranks wider than the machine iteration index.

use filament_exact::{Integer, Value};
use ix_trace_rs::implements;

use super::values::{admit_text_value, Values};
use super::{
    choosing, chosen, text_domain_count_selected, text_unrank_selected, Domain, TextCache,
};
use crate::context::EvalContext;
use crate::simulation::model::ModelKeyExpansionError;

impl Domain {
    /// The exact number of values when this domain supports an exact count;
    /// `Ok(None)` when it does not.
    ///
    /// # Errors
    ///
    /// The stop of a count that exceeded the route's bounds.
    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(in crate::simulation::model) fn exact_len_with_cache(
        &self,
        cache: &mut TextCache,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Integer>, ModelKeyExpansionError> {
        match self {
            Self::Text(text_type) => Ok(choosing(ctx, false, |origins| {
                text_domain_count_selected(text_type, cache, origins)
            })?
            .map(|(count, _)| count)),
            Self::CarriedQuantity(domain) => {
                let mut values = Values::new(ctx);
                let copied = values.integer_copy(domain.count());
                Ok(Some(values.required(copied)?))
            }
            _ => {
                let length = self.len_with_cache(cache, ctx)?;
                let mut values = Values::new(ctx);
                let index = values.index_integer(length);
                Ok(Some(values.required(index)?))
            }
        }
    }

    /// The value at an exact integer index; `Ok(None)` past the end.
    ///
    /// # Errors
    ///
    /// The stop of a construction that exceeded the route's bounds.
    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(in crate::simulation::model) fn nth_exact_with_cache(
        &self,
        index: &Integer,
        cache: &mut TextCache,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<Value>, ModelKeyExpansionError> {
        match self {
            Self::Text(text_type) => {
                let text = choosing(ctx, false, |origins| {
                    text_unrank_selected(text_type, index, cache, origins)
                })?;
                let Some((text, _)) = text else {
                    return Ok(None);
                };
                Ok(admit_text_value(
                    text_type,
                    &text,
                    ctx.bounds(),
                    ctx.builder(),
                )?)
            }
            Self::CarriedQuantity(domain) => {
                let mut values = Values::new(ctx);
                let value = domain.nth_exact(index, &mut values);
                match values.stopped.take() {
                    Some(error) => Err(error),
                    None => Ok(value),
                }
            }
            _ => {
                let mut values = Values::new(ctx);
                let text = values.integer_text(index);
                let text = values.required(text)?;
                let Ok(index) = text.parse::<u128>() else {
                    return Ok(None);
                };
                self.nth_with_cache(index, cache, ctx)
            }
        }
    }
}
