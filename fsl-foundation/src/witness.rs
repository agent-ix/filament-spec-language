// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-031 SW-13: FR-268's separation-check steps.

/// FR-268's separation-check steps (ADR-031 SW-13).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SeparationStep {
    /// Step 1: the deciding quantifier is a `forall` or `exists`
    /// occurrence on the clause's claim.
    Quantifier,
    /// Step 2: the quantifier's domain evaluates.
    Domain,
    /// Step 3: the element at the index is at the value path and equals
    /// the deciding element.
    Element,
    /// Step 4: the body, bound to the element, separates.
    Body,
}
