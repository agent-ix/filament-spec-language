// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-039 rank 4: settlement from engine and checker outcomes.
//!
//! A settled zone decision cannot be overwritten by a consumer.
//!
//! ```compile_fail
//! # use ix_trace_rs::trace;
//! use fsl_replay_settle::settle::zone_check::ZoneCheckRecord;
//! use fsl_replay_base::proof_result::TerminalValue;
//! #[trace("FR-235-AC-1")]
//! fn substitute(mut record: ZoneCheckRecord) { record.value = TerminalValue::Refuted; }
//! ```

#![forbid(unsafe_code)]

pub mod call_replay_context;
pub mod model_check;
pub mod recording_accounting;
pub mod result;
pub mod settle;
mod settling;
pub use settling::hybrid_plugin_proof_record;
pub use settling::tool_launch;
/// A terminal record whose privileged writes belong to settlement.
///
/// Callback-based relabeling cannot change a native record's standing,
/// including when test support is enabled.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn relabel(record: TerminalRecord) {
///     let _ = record.map_value(|_| TerminalValue::Refuted);
/// }
/// ```
///
/// Raw fixture values cannot mint the native owner, including with test support.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::TerminalRecord;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn change_backend(mut record: TerminalRecord) { record.set_fixture_backend(None); }
/// ```
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use fsl_foundation::RequestIndex;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn raw() { let _ = TerminalRecord::from_value(RequestIndex::new(0), TerminalValue::Refuted); }
/// ```
///
/// A raw protocol value and absent key/root cannot construct native standing.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn raw_protocol() {
///     let _ = TerminalRecord::of_protocol_analysis(
///         RequestIndex::new(0), BackendId::new("protocol-analysis"),
///         TerminalValue::Refuted, None, None,
///     );
/// }
/// ```
///
/// Consuming parts expose observations without a public value-restoring writer.
///
/// ```compile_fail,E0624
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn replace(record: TerminalRecord) {
///     let (parts, _) = record.into_parts();
///     let _ = parts.with_value(TerminalValue::Refuted);
/// }
/// ```
///
/// ```
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observe_parts(record: TerminalRecord) -> TerminalValue {
///     let (_parts, observed) = record.into_parts();
///     observed
/// }
/// ```
///
/// A backend name alone cannot issue a declaration mismatch or component refutation.
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn mismatch() { let _ = TerminalRecord::refuted_by_interface_mismatch(RequestIndex::new(0), BackendId::new("caller")); }
/// ```
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn component() { let _ = TerminalRecord::refuted_by_component(RequestIndex::new(0), BackendId::new("caller")); }
/// ```
///
/// Raw observations have a different, non-promotable owner.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::RecordingObservationStorage;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn promote(record: &mut TerminalRecord, prepared: RecordingObservationStorage) {
///     let _: TerminalRecord = record.clone_recording_observation(prepared).unwrap();
/// }
/// ```
///
/// ```
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::RecordingObservationStorage;
/// use fsl_replay_base::proof_result::native_prefix_refusal::NativeProtocolPrefixRefusal;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observe(record: &mut TerminalRecord, prepared: RecordingObservationStorage)
///     -> Result<fsl_replay_base::proof_result::TerminalRecord, NativeProtocolPrefixRefusal> {
///     record.clone_recording_observation(prepared)
/// }
/// ```
///
/// Direct and shared raw refutations are refused by the provider's
/// nonrefuting transport; genuine nonrefuting values retain their backend.
///
/// ```
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::proof_result::{Certification, ProofBasis, TerminalRecordRefusal, TerminalValue};
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn nonrefuting_contract() {
/// #   let bounds = fsl_replay_spine::route::route_bounds(
/// #       fsl_replay_base::limits::default_value_limits(),
/// #       &filament_exact::Cancel::new(),
/// #   );
/// #   let storage = filament_exact::StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 20);
///     let shared = fsl_replay_base::proof_result::RetainedOutput::admit(TerminalValue::Refuted, &bounds, &storage)
///         .ok()
///         .unwrap();
///     for value in [TerminalValue::Refuted, TerminalValue::Shared(shared)] {
///         assert!(matches!(TerminalRecord::from_nonrefuting_value(RequestIndex::new(0), BackendId::new("provider"), value),
///             Err(TerminalRecordRefusal::RefutedWithoutCounterexample)));
///     }
///     let record = TerminalRecord::from_nonrefuting_value(RequestIndex::new(0), BackendId::new("provider"),
///         TerminalValue::Proved { basis: ProofBasis::Exhaustive, certification: Certification::Uncertified }).unwrap();
///     assert_eq!(record.backend().map(BackendId::as_str), Some("provider"));
/// }
/// nonrefuting_contract();
/// ```
///
/// ```compile_fail,E0599
/// use fsl_replay_settle::TerminalRecord;
/// use fsl_replay_base::result::ReplayResult;
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn supplied(replay: ReplayResult) {
///     let _ = TerminalRecord::new(RequestIndex::new(0), BackendId::new("caller"), replay);
/// }
/// ```
///
/// ```
/// use fsl_replay_base::proof_result::{TerminalRecord, TerminalValue};
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn observation() {
///     let _ = TerminalRecord::decoded_observation(RequestIndex::new(0), BackendId::new("reader"), TerminalValue::Refuted);
/// }
/// ```
pub type TerminalRecord<D = fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream> =
    fsl_replay_base::proof_result::TerminalStorage<settling::Authority, D>;
/// Non-value fields preserving the settlement authority.
pub type TerminalRecordParts<
    D = fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream,
> = fsl_replay_base::proof_result::TerminalStorageParts<settling::Authority, D>;
/// A rejected solver report with its original record.
pub type CrossCheckRefused = fsl_replay_base::proof_result::CrossCheckRefused<settling::Authority>;
/// Settled records retained by a backend.
pub type BackendProviderSource =
    fsl_replay_base::proof_result::BackendProviderSource<settling::Authority>;
/// Envelope retaining the exact settled record owner.
pub type ProofResultEnvelope<'a> =
    fsl_replay_base::proof_result::ProofResultEnvelope<'a, settling::Authority>;
pub use settling::{
    settle_linked_proof, LinkedInvocation, LinkedMemberLaunch, LinkedMemberObservation,
    LinkedMemberReport, LinkedRecheck,
};
pub mod statistical;

#[cfg(test)]
#[path = "../../fsl-replay-spine/src/spine/composition_fixture.rs"]
mod composition_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_config_version.rs"]
mod config_version_fixture;
#[cfg(test)]
#[path = "../../tests/support/replay_packages.rs"]
mod replay_packages;
#[cfg(test)]
#[path = "../../fsl-replay-certificate-check/src/request/stage_limit_fixture.rs"]
mod request_fixture;

#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/counter.rs"]
mod counter;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/letters.rs"]
mod letters;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/world.rs"]
mod shared_world;

#[cfg(test)]
#[path = "../../tests/support/refinement_cas.rs"]
mod refinement_fixture;
#[cfg(test)]
#[path = "../../tests/support/refinement_smt_proofs.rs"]
mod refinement_proofs;
