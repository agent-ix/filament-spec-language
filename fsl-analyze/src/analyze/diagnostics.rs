// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native route applicability and explicit request diagnostic admission.

use ix_trace_rs::implements;

use super::{AnalyzeItem, AnalyzeRefusal, Engines};
use filament_semantic_value::memory::MemoryModelName;
use fsl_eval::simulation::model::ModelCheckInput;
use fsl_eval::simulation::protocol::{MemorySelection, ResolvedMemory};
use fsl_foundation::budget::DiagnosticGrant;

/// Successful native memory resolution, including protocol defaults.
#[implements("FSpec-FR-520-AC-11")]
pub(crate) fn uses_ra(memory: &ResolvedMemory) -> bool {
    memory
        .parallels()
        .iter()
        .any(|parallel| parallel.model == MemoryModelName::Ra)
}

/// Whether the selected protocol's effective request memory needs diagnostics.
#[implements("FSpec-FR-520-AC-11")]
pub(crate) fn protocol_requires_grant(protocol: &super::request::ProtocolBinding) -> bool {
    protocol
        .memory
        .iter()
        .any(|selection| selection.model == MemoryModelName::Ra)
        || protocol
            .effective
            .iter()
            .any(|(_, model)| *model == MemoryModelName::Ra)
}

/// Resolve a protocol's default or explicit memory over the selected route.
#[implements("FSpec-FR-520-AC-11")]
pub(crate) fn requires_grant(
    input: &ModelCheckInput<'_>,
    protocol: &str,
    selected: &[MemorySelection],
) -> bool {
    input
        .protocol_definition(protocol)
        .and_then(|definition| ResolvedMemory::resolve_definition(&definition, selected).ok())
        .is_some_and(|memory| uses_ra(&memory))
}

/// Refuse a missing grant before any applicable native item dispatches.
/// Dispositions, unmatched engines and non-diagnostic work owe no diagnostic grant.
#[implements("FSpec-FR-520-AC-11")]
pub(super) fn admit_request(
    engines: &Engines,
    items: &[AnalyzeItem<'_>],
    grant: Option<&DiagnosticGrant>,
) -> Result<(), AnalyzeRefusal> {
    if grant.is_some() {
        return Ok(());
    }
    match required_grant_at(engines, items) {
        Some(request_index) => Err(AnalyzeRefusal::DiagnosticGrantRequired { request_index }),
        None => Ok(()),
    }
}

/// The first actually dispatchable item owing an explicit diagnostic policy.
#[implements("FSpec-FR-520-AC-11")]
pub(super) fn required_grant_at(
    engines: &Engines,
    items: &[AnalyzeItem<'_>],
) -> Option<fsl_foundation::RequestIndex> {
    items
        .iter()
        .find(|item| item.diagnostic_applicable(engines))
        .map(|item| item.index)
}

mod native_protocol_record;

pub(super) use native_protocol_record::{
    consume_model_prepared_protocol, consume_protocol_preparation, consume_protocol_system,
    consume_unprepared_protocol, finish_native_protocol_record,
};

#[cfg_attr(not(any(test, feature = "test-support")), allow(unreachable_pub))]
pub use native_protocol_record::NativeProtocolRecord;

#[cfg(any(test, feature = "test-support"))]
#[cfg_attr(not(any(test, feature = "test-support")), allow(unreachable_pub))]
pub use native_protocol_record::{
    try_project_native_protocol_record, try_record_native_protocol_record,
    NativeCauseProtocolRecord, RecordedProtocolRecord,
};
