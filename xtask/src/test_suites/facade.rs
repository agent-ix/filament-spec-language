// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `fsl-semantics` facade holds named re-exports only (ADR-041), so its
//! own library has no unit test and no doc example.

use super::{EmptySuite, SuiteKind, NO_DOC_EXAMPLE};

pub(super) const TESTS: EmptySuite = EmptySuite {
    source: "fsl-semantics/src/lib.rs",
    kind: SuiteKind::Tests,
    reason: "the facade holds named re-exports only; its tests are the tests/ targets",
};

pub(super) const DOCTESTS: EmptySuite = EmptySuite {
    source: "fsl-semantics/src/lib.rs",
    kind: SuiteKind::Doctests,
    reason: NO_DOC_EXAMPLE,
};
