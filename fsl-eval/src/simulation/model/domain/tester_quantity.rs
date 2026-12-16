// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact singleton quantity domains for state-model generation.

use filament_exact::{BoundedQuantityType, Value, ValueType};
use filament_semantic_value::declaration::TypeEnvironment;
use ix_trace_rs::implements;

use super::{Domain, NoDomain, RecordOrders, ReferenceDomains};

impl ReferenceDomains<'_> {
    pub(in crate::simulation::model) fn with_tester_quantities(mut self, admit: bool) -> Self {
        self.tester_quantities = admit;
        self
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn singleton_quantity(
        &self,
        bounds: &BoundedQuantityType,
    ) -> Result<Domain, NoDomain> {
        if !self.tester_quantities {
            return Err(NoDomain);
        }
        let (lower, upper) = bounds.min().zip(bounds.max()).ok_or(NoDomain)?;
        if let Some(values) = self.values.borrow_mut().as_mut() {
            values
                .same_quantity_comparison_work(lower, upper)
                .ok_or(NoDomain)?;
        }
        if lower != upper {
            return Err(NoDomain);
        }
        let mut domain = self.capacity(1).ok_or(NoDomain)?;
        let value = match self.values.borrow_mut().as_mut() {
            Some(values) => values.copied_quantity(lower).ok_or(NoDomain)?,
            None => lower.clone(),
        };
        self.push(&mut domain, Value::Quantity(value))
            .ok_or(NoDomain)?;
        Ok(Domain::Listed(domain))
    }
}

pub(in crate::simulation::model) fn finite_tester_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
) -> bool {
    let references = ReferenceDomains::plain(&[], &[]).with_tester_quantities(true);
    Domain::of_references(value_type, &references, types, &RecordOrders::new()).is_some()
}
