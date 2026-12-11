// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! The exact probabilistic producer engine (EN-5, ADR-040 D-2).
#![forbid(unsafe_code)]

use fsl_engine_kernel::{engine_kernel, model_check, zone_check};

macro_rules! test_support_public {
    ($fallback:vis, $(#[$attr:meta])* enum $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub enum $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback enum $($item)*
    };
}

#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/world.rs"]
mod shared_world;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/claims.rs"]
mod test_claims;
#[cfg(test)]
#[path = "../../fsl-analyze/src/test_ids.rs"]
mod test_ids;
#[cfg(test)]
#[path = "../../fsl-analyze/src/test_support.rs"]
mod test_support;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/timed_hand_models.rs"]
mod timed_hand_models;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/timed_world.rs"]
mod timed_world;

#[doc(hidden)]
pub mod exact_probabilistic;
