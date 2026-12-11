// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol analysis engine implementation, exposed through the
//! `fsl-analyze::protocol_analysis` facade.

pub mod finite_replay;
pub mod manifest;
pub mod native_prefix;
pub use native_prefix::{with_producer_native_protocol_prefix, ProducerNativeProtocolPrefixView};
pub mod obligation_order;
pub mod profile;
pub mod project;
pub mod realize;
pub mod recording;
pub mod recording_input;
pub mod recording_request;
pub mod recording_workflow_bindings;
pub mod step_view;
pub mod subject;
