// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plan readers and settlement of premise results, above replay outcomes.

#![forbid(unsafe_code)]

pub mod plan_certificate;
pub mod planner;

#[cfg(test)]
#[allow(
    dead_code,
    reason = "the private native-refutation fixture uses part of the shared counter inputs"
)]
#[path = "../../fsl-analyze/tests/support/counter.rs"]
mod counter;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/letters.rs"]
mod letters;
#[cfg(test)]
#[path = "../../fsl-replay-settle/tests/support/native_refutation.rs"]
mod native_refutation_fixture;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/world.rs"]
mod shared_world;
