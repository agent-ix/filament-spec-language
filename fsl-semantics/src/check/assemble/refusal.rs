// SPDX-License-Identifier: AGPL-3.0-or-later
//! Nonempty assembler refusals.

use fsl_foundation::NonEmptyVec;
use ix_trace_rs::implements;

use super::AssemblyError;

/// The assembler's refusal: every error found in the unit, in the order
/// found (ADR-011 §2.3 E3).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AssemblyRefusal {
    /// Every error, never empty.
    errors: NonEmptyVec<AssemblyError>,
}

impl AssemblyRefusal {
    /// Builds a refusal from one or more assembly errors.
    #[implements("FR-091-AC-14")]
    pub fn new(errors: NonEmptyVec<AssemblyError>) -> Self {
        Self { errors }
    }

    /// Builds a refusal containing one assembly error.
    #[implements("FR-091-AC-14")]
    pub fn single(error: AssemblyError) -> Self {
        Self::new(NonEmptyVec::new(error, []))
    }

    pub(super) fn from_errors(errors: Vec<AssemblyError>) -> Self {
        Self::new(NonEmptyVec::try_from_vec(errors).expect("assembly refusal contains errors"))
    }

    pub(super) fn one(error: AssemblyError) -> Self {
        Self::single(error)
    }

    /// Returns the refusal errors in assembly order.
    pub fn errors(&self) -> &[AssemblyError] {
        self.errors.as_slice()
    }

    /// Consumes the refusal and returns its errors.
    pub fn into_errors(self) -> NonEmptyVec<AssemblyError> {
        self.errors
    }
}
