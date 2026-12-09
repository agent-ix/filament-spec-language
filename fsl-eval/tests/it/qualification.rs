// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-eval`'s integration tests of the qualification vectors and the checked
//! type surface they qualify: type invariants, machine contexts and the
//! business-meaning runtime.

#[allow(
    dead_code,
    unused_imports,
    reason = "this binary uses part of the shared support"
)]
pub(crate) mod support;

#[path = "../../../fsl-semantics/tests/support/tc235_k2.rs"]
#[allow(dead_code)]
mod tc235_k2;

#[path = "../support/quantity_limits.rs"]
mod quantity_literals;

mod application_observation;
mod machine_contexts;
mod qualification_enum_rows;
mod qualification_vectors_from_packages;
mod qualification_vectors_from_source;
mod tc235_business_meaning_runtime;
mod type_invariants;
