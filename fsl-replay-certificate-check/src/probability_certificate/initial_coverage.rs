// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only coverage of a checked exact-probability certificate.
use super::*;

/// Settlement reads the bindings the checker admitted, in initial-state order.
#[doc(hidden)]
pub trait InitialCoverage {
    fn initial_values(&self) -> Option<&[(u32, Option<Rational>)]>;
    fn initial_bindings(&self) -> Option<&[Option<ObjectReference>]>;
    fn initial_instances(&self) -> Option<&[Option<ObjectReference>]>;
    /// Whether the checker retained one value for every unconditional initial root.
    fn covers_every_root(&self) -> bool;
    fn initial_entries_match(&self, entries: &[crate::ExactEntry]) -> bool;
}

impl InitialCoverage for ExactProbabilityAcceptance {
    fn initial_values(&self) -> Option<&[(u32, Option<Rational>)]> {
        self.initial_values
            .as_ref()
            .map(|coverage| coverage.values.as_slice())
    }

    fn initial_bindings(&self) -> Option<&[Option<ObjectReference>]> {
        self.initial_values
            .as_ref()
            .map(|coverage| coverage.bindings.as_slice())
    }

    #[implements("FR-203-AC-12", "FR-203-AC-24")]
    fn initial_instances(&self) -> Option<&[Option<ObjectReference>]> {
        self.initial_values
            .as_ref()
            .and_then(|coverage| coverage.instances.as_deref())
    }

    #[implements("FR-1042-AC-36", "FR-203-AC-24")]
    fn covers_every_root(&self) -> bool {
        self.initial_values
            .as_ref()
            .is_some_and(|coverage| coverage.instances.is_none())
    }

    #[implements("FR-203-AC-12", "FR-203-AC-24")]
    fn initial_entries_match(&self, entries: &[crate::ExactEntry]) -> bool {
        let Some(coverage) = &self.initial_values else {
            return true;
        };
        let mut offered = entries.iter();
        let instances = coverage.instances.as_deref();
        for (position, ((initial, value), binding)) in
            coverage.values.iter().zip(&coverage.bindings).enumerate()
        {
            let instance = instances.and_then(|instances| instances.get(position));
            let Some(value) = value else {
                continue;
            };
            let Some(entry) = offered.next() else {
                return false;
            };
            if entry.initial != *initial
                || entry.binding != *binding
                || entry.instance != instance.cloned().flatten()
                || (entry.extremum.is_some() && instances.is_some())
                || !matches!(&entry.value, crate::ExactOrBounds::Exact { value: offered } if offered.value() == value)
            {
                return false;
            }
        }
        offered.next().is_none()
    }
}
