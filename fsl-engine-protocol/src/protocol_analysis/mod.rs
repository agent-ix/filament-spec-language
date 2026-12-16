// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol analysis engine implementation, exposed through the
//! `fsl-analyze::protocol_analysis` facade.

pub mod finite_replay;
pub mod manifest;
#[cfg(feature = "test-support")]
pub mod native_prefix;
#[cfg(not(feature = "test-support"))]
#[allow(
    unreachable_pub,
    reason = "native prefix is crate-visible outside test-support builds"
)]
pub(crate) mod native_prefix;
#[cfg(feature = "test-support")]
pub use native_prefix::{with_producer_native_protocol_prefix, ProducerNativeProtocolPrefixView};
#[cfg(not(feature = "test-support"))]
pub(crate) use native_prefix::{
    with_producer_native_protocol_prefix, ProducerNativeProtocolPrefixView,
};
pub mod obligation_order;
pub mod profile;
pub mod project;
pub mod realize;
pub mod recording;
pub mod recording_input;
pub mod recording_request;
pub mod recording_workflow_bindings;
mod required_clause;
pub mod step_view;
pub mod subject;
