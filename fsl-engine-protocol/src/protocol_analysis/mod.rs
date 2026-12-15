// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol analysis engine implementation, exposed through the
//! `fsl-analyze::protocol_analysis` facade.

pub mod finite_replay;
pub mod manifest;
#[cfg(feature = "test-support")]
pub use fsl_replay_engine::protocol_analysis::native_prefix;
#[cfg(not(feature = "test-support"))]
#[allow(
    unreachable_pub,
    reason = "native prefix is crate-visible outside test-support builds"
)]
pub(crate) use fsl_replay_engine::protocol_analysis::native_prefix;
pub use fsl_replay_engine::protocol_analysis::obligation_order;
#[cfg(feature = "test-support")]
pub use native_prefix::{with_producer_native_protocol_prefix, ProducerNativeProtocolPrefixView};
#[cfg(not(feature = "test-support"))]
pub(crate) use native_prefix::{
    with_producer_native_protocol_prefix, ProducerNativeProtocolPrefixView,
};
pub mod profile;
pub mod project;
pub mod realize;
pub use fsl_replay_engine::protocol_analysis::{
    recording, recording_input, recording_request, recording_workflow_bindings,
};
pub mod step_view;
pub mod subject;
