// SPDX-License-Identifier: AGPL-3.0-or-later
//! Manifest values that one engine's descriptor or the tie rule reads from
//! another's (ADR-040 D-6).

use std::num::NonZeroU64;

/// FSpec FR-508: the `operation-contract` check arm's provider identity.
pub(crate) const CONTRACT_BACKEND_ID: &str = "contract-checker";

/// FSpec FR-483 "Bounds": the published `check.limits.max_cases` default.
pub(crate) const CONTRACT_DEFAULT_MAX_CASES: NonZeroU64 = NonZeroU64::new(65_536).unwrap();

/// The manifest member that names an engine's method.
pub(crate) const METHOD: &str = "method";
