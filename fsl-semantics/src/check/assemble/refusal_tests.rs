// SPDX-License-Identifier: AGPL-3.0-or-later
//! Invariants for nonempty assembly refusals.

use ix_trace_rs::trace;

use super::AssemblyError;

/// FR-091-AC-14: a refusal always contains one or more assembly errors.
#[trace("FR-091-AC-14", "TC-400")]
#[test]
fn an_assembly_refusal_cannot_be_empty() {
    assert!(fsl_foundation::NonEmptyVec::<AssemblyError>::try_from_vec(Vec::new()).is_err());
}
