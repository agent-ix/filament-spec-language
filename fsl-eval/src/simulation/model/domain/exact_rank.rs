// SPDX-License-Identifier: AGPL-3.0-or-later
//! Domain counts and ranks wider than the machine iteration index.

use std::str::FromStr;

use filament_exact::{Integer, Value};
use ix_trace_rs::implements;

use super::{admitted_text_value, text_domain_count, text_unrank, Domain, TextCache};

impl Domain {
    /// The exact number of values when this domain supports an exact count.
    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(in crate::simulation::model) fn exact_len_with_cache(
        &self,
        cache: &mut TextCache,
    ) -> Option<Integer> {
        match self {
            Self::Text { enumeration, .. } => text_domain_count(enumeration, cache),
            Self::CarriedQuantity(domain) => Some(domain.count().clone()),
            _ => Integer::from_str(&self.len_with_cache(cache).to_string()).ok(),
        }
    }

    /// The value at an exact integer index.
    #[implements("FR-752-AC-9", "FR-752-AC-10")]
    pub(in crate::simulation::model) fn nth_exact_with_cache(
        &self,
        index: &Integer,
        cache: &mut TextCache,
    ) -> Option<Value> {
        match self {
            Self::Text {
                declared,
                enumeration,
            } => text_unrank(enumeration, index, cache)
                .and_then(|text| admitted_text_value(declared, &text)),
            Self::CarriedQuantity(domain) => domain.nth_exact(index, None),
            _ => self.nth_with_cache(index.to_string().parse().ok()?, cache),
        }
    }
}
