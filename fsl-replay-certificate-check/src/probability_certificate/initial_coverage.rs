// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only coverage of a checked exact-probability certificate.
use super::*;

/// Settlement reads the bindings the checker admitted, in initial-state order.
#[doc(hidden)]
pub trait InitialCoverage {
    fn initial_values(&self) -> Option<&[(u32, Option<Rational>)]>;
    fn initial_bindings(&self) -> Option<&[Option<ObjectReference>]>;
    fn initial_instances(&self) -> Option<&[Option<ObjectReference>]>;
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

    fn initial_instances(&self) -> Option<&[Option<ObjectReference>]> {
        self.initial_values
            .as_ref()
            .map(|coverage| coverage.instances.as_slice())
    }

    fn initial_entries_match(&self, entries: &[crate::ExactEntry]) -> bool {
        let Some(coverage) = &self.initial_values else {
            return true;
        };
        let mut offered = entries.iter();
        for (((initial, value), binding), instance) in coverage
            .values
            .iter()
            .zip(&coverage.bindings)
            .zip(&coverage.instances)
        {
            let Some(value) = value else {
                continue;
            };
            let Some(entry) = offered.next() else {
                return false;
            };
            if entry.initial != *initial
                || entry.binding != *binding
                || entry.instance != *instance
                || entry.extremum.is_some()
                || !matches!(&entry.value, crate::ExactOrBounds::Exact { value: offered } if offered.value() == value)
            {
                return false;
            }
        }
        offered.next().is_none()
    }
}

/// The FR-203 mixed-initial fixture shared by checker and settlement tests.
#[cfg(any(test, feature = "test-support"))]
pub fn mixed_initial_acceptance() -> Option<ExactProbabilityAcceptance> {
    let value = Rational::new(Integer::from(3_i64), Integer::from(4_i64)).ok()?;
    Some(ExactProbabilityAcceptance {
        value: value.clone(),
        side: ProbabilityBoundSide::AtMost,
        certificate: ExactProbabilityCertificate { values: Vec::new() },
        document: None,
        bound: None,
        policy: Vec::new(),
        initial_values: Some(CheckedInitialValues {
            values: vec![(0, None), (1, Some(value.clone()))],
            bindings: vec![None, None],
            instances: vec![None, None],
        }),
    })
}
