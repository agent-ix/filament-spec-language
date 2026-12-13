// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! `fsl-engine-explicit`: ADR-040 layer A2's explicit-state engine.
//!
//! A producer cannot manufacture a refutation without replay.
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! use fsl_foundation::{BackendId, RequestIndex};
//! #[trace("FR-289-AC-3")]
//! fn mint_refutation() {
//!     let _ = fsl_replay_base::proof_result::settling::refuted_record(
//!         RequestIndex::new(0), BackendId::new("engine"), None,
//!     );
//! }
//! # mint_refutation();
//! ```
//!
//! A producer cannot assemble a model record or install a cancellation snapshot.
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-289-AC-3")]
//! fn mint_model_record() {
//!     use fsl_replay_base::model_check::settle::record::model_record_from_parts;
//! }
//! ```
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-226-AC-13")]
//! fn change_verdict_authority() {
//!     use fsl_replay_base::model_check::settle::record::store_model_record_cancellation;
//! }
//! ```
#![forbid(unsafe_code)]

macro_rules! test_support_public {
    ($fallback:vis, $(#[$attr:meta])* fn $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub fn $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback fn $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* enum $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub enum $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback enum $($item)*
    };
    ($fallback:vis, $(#[$attr:meta])* trait $($item:tt)*) => {
        #[cfg(feature = "test-support")]
        $(#[$attr])*
        pub trait $($item)*

        #[cfg(not(feature = "test-support"))]
        $(#[$attr])*
        $fallback trait $($item)*
    };
}

pub mod model_check;

#[cfg(test)]
#[allow(
    dead_code,
    reason = "shared analyzer fixtures serve only a subset of engine unit tests"
)]
#[path = "../../fsl-analyze/tests/support/counter.rs"]
mod counter;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/letters.rs"]
mod letters;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/world.rs"]
mod shared_world;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/timed_world.rs"]
mod timed_world;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/units.rs"]
mod units;

#[cfg(test)]
use fsl_replay_base::limits::spine_limits::default_accounting as units_default_accounting;
