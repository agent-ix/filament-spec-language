// SPDX-License-Identifier: AGPL-3.0-or-later
//! Analyzer facade for protocol recording services.

pub use fsl_engine_protocol::protocol_analysis::recording::*;

#[cfg(feature = "test-support")]
pub use super::recording_workflow_bindings::{
    recording_assessment_native, recording_assessment_native_prefixes,
};
