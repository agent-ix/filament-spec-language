// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! `fsl-engine-explicit`: ADR-040 layer A2's explicit-state engine.
//!
//! # Compile contracts
//!
//! A consumed record cannot be reassembled with a different verdict.
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! use fsl_foundation::{BackendId, RequestIndex};
//! use fsl_replay_base::proof_result::{TerminalRecord, TerminalValue};
//! #[trace("FR-289-AC-3")]
//! fn replace_verdict() {
//!     let _: TerminalRecord = TerminalRecord::failed(RequestIndex::new(0), BackendId::new("engine"))
//!         .into_parts().0.with_value(TerminalValue::Refuted);
//! }
//! ```
//!
//! Producers cannot manufacture retained evidence or bypass the accounting owner.
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn charged_reference() {
//!     use fsl_replay_base::reference_codec::ReferenceScopeExt;
//!     fn skip<S: ReferenceScopeExt>(s: &mut S) { let _ = s.retain_charged_value(todo!()); }
//! }
//! ```
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn physical_only() {
//!     use fsl_replay_base::reference_budget::*;
//!     let _ = NormalizationReferenceBudget::physical();
//! }
//! ```
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn agreement() {
//!     use fsl_replay_base::proof_result::scalar_agreement::*;
//!     fn fabricate(x: impl AgreedScalar) { let _ = ScalarAgreement::retaining(x); }
//! }
//! ```
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-059-AC-25")]
//! fn unaccounted() {
//!     use fsl_replay_base::limits::spine_limits::ExternalPackageBytes;
//!     let _ = ExternalPackageBytes { spent: 0, bound: 1 };
//! }
//! ```
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! #[trace("FR-289-AC-3")]
//! fn fake_authority() {
//!     use fsl_replay_base::proof_result::{TerminalRecord, TerminalValue, settling::SettlementWrite};
//!     fn write(r: &mut TerminalRecord) {
//!         r.write_settlement((), SettlementWrite::Verdict(TerminalValue::Refuted, None, None, None, None));
//!     }
//! }
//! ```
//!
//! ```compile_fail,E0432
//! # use ix_trace_rs::trace;
//! #[trace("FR-289-AC-3")]
//! fn cannot_use_settled_record() {
//!     use fsl_replay_base::proof_result::settling::settled_record;
//! }
//! ```
//!
//! ```compile_fail,E0432
//! # use ix_trace_rs::trace;
//! #[trace("FR-289-AC-3")]
//! fn cannot_use_trusted_proof() {
//!     use fsl_replay_base::proof_result::settling::trusted_proof;
//! }
//! ```
//!
//! ```compile_fail,E0432
//! # use ix_trace_rs::trace;
//! #[trace("FR-290-AC-16")]
//! fn cannot_use_set_cross_check() {
//!     use fsl_replay_base::proof_result::settling::set_cross_check;
//! }
//! ```
//!
//! ```compile_fail,E0432
//! # use ix_trace_rs::trace;
//! #[trace("FR-226-AC-13")]
//! fn cannot_use_record_provenance() {
//!     use fsl_replay_base::proof_result::settling::record_provenance;
//! }
//! ```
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
