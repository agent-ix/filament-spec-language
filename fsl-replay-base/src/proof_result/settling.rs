// SPDX-License-Identifier: AGPL-3.0-or-later
//! The settling kit: the free functions the settlement crates call to build a
//! [`TerminalRecord`] or to change one (ADR-039 criterion 3).
//!
//! They are free functions, not inherent members of `TerminalRecord`, because
//! the facade re-exports the type and an inherent member would travel with it.
//! The facade never re-exports this module, so `fsl_replay::TerminalRecord`
//! offers no way to set a record's private evidence.
//!
//! `settled_record` refuses `refuted`. `refuted_record` is the only kit
//! function that makes a `refuted` record, so a caller that settles one is
//! named by that function in the widened-item rows.
//!
//! Neither `TerminalRecord::with_backend` nor the kit is reachable through
//! `fsl_replay`. A record with its backend is a compiling control:
//!
//! ```
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn control() {
//! use fsl_foundation::BackendId;
//! use fsl_replay::{RequestIndex, TerminalRecord};
//!
//! let _ = TerminalRecord::failed(RequestIndex::new(0), BackendId::new("backend"));
//! # }
//! # control();
//! ```
//!
//! The record constructor is private to the crate:
//!
//! ```compile_fail,E0624
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn constructor_is_private() {
//! use fsl_foundation::BackendId;
//! use fsl_replay::{RequestIndex, TerminalRecord, TerminalValue};
//!
//! let _ = TerminalRecord::with_backend(
//!     RequestIndex::new(0),
//!     BackendId::new("backend"),
//!     TerminalValue::Refuted,
//! );
//! # }
//! # constructor_is_private();
//! ```
//!
//! The kit is not at the facade's settle module:
//!
//! ```compile_fail,E0425
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn kit_is_not_at_settle() {
//! use fsl_foundation::BackendId;
//! use fsl_replay::RequestIndex;
//!
//! let _ = fsl_replay::settle::refuted_record(RequestIndex::new(0), BackendId::new("backend"), None);
//! # }
//! # kit_is_not_at_settle();
//! ```
//!
//! and its module is private:
//!
//! ```compile_fail,E0603
//! # use ix_trace_rs::trace;
//! # #[trace("FR-289-AC-3")]
//! # fn kit_module_is_private() {
//! use fsl_foundation::BackendId;
//! use fsl_replay::RequestIndex;
//!
//! let _ = fsl_replay::proof_result::settling::refuted_record(
//!     RequestIndex::new(0),
//!     BackendId::new("backend"),
//!     None,
//! );
//! # }
//! # kit_module_is_private();
//! ```

use super::{
    warning_retention, CatalogCode, CrossCheckRun, InconclusiveCause, RecordWarnings,
    RetainedWarningSource, TerminalRecord, TerminalValue,
};
use crate::exact_probabilistic::ExactProbabilityCertificate;
use crate::result::ReplayResult;
use crate::shared_wire::diagnostic::RecordedDiagnosticStream;
use fsl_foundation::budget::VerdictCancellation;
use fsl_foundation::{BackendId, RequestIndex};
use ix_trace_rs::implements;

/// The evidence a first-party proof carries beside its value: the accepted
/// certificate and the documents the checker accepted.
#[derive(Debug, Default)]
#[doc(hidden)]
pub struct SettledEvidence {
    /// The certificate accepted for an exact probabilistic proof.
    #[doc(hidden)]
    pub exact_certificate: Option<Box<ExactProbabilityCertificate>>,
    /// The accepted canonical document of the claim's side.
    #[doc(hidden)]
    pub exact_certificate_document: Option<Box<[u8]>>,
    /// The other side's accepted document of a `ValueBounds` proof.
    #[doc(hidden)]
    pub exact_counterpart_document: Option<Box<[u8]>>,
}

/// What a settlement retains beside its terminal value: the warnings source,
/// the cancellation authority captured at the verdict and the diagnostic
/// stream. Each absent member leaves the record's own member as it was.
#[derive(Debug, Default)]
#[doc(hidden)]
pub struct RetainedProvenance {
    /// The admitted load-buffering warning source.
    #[doc(hidden)]
    pub warnings: Option<RetainedWarningSource>,
    /// The cancellation authority of the verdict phase.
    #[doc(hidden)]
    pub verdict_cancellation: Option<VerdictCancellation>,
    /// The original completion and cause stream.
    #[doc(hidden)]
    pub load_buffering_diagnostics: Option<RecordedDiagnosticStream>,
}

/// The record of `value` produced by `backend`, with `evidence`. A `refuted`
/// value is not settled here: the record settles `failed` with the
/// `runtime_invariant` diagnostic, the way an invalid not-Markov cause does.
/// [`refuted_record`] is the only way to a `refuted` record.
#[doc(hidden)]
pub fn settled_record(
    request_index: RequestIndex,
    backend: BackendId,
    value: TerminalValue,
    evidence: SettledEvidence,
) -> TerminalRecord {
    if matches!(value.native_value(), TerminalValue::Refuted) {
        return TerminalRecord::failed(request_index, backend).with_diagnostic(Some(
            CatalogCode::new("runtime_invariant", "established-invariant-broken"),
        ));
    }
    let mut record = TerminalRecord::with_backend(request_index, backend, value);
    record.exact_certificate = evidence.exact_certificate;
    record.exact_certificate_document = evidence.exact_certificate_document;
    record.exact_counterpart_document = evidence.exact_counterpart_document;
    record
}

/// The `refuted` record of an item produced by `backend`, with the replay
/// result that reproduced it, when the settlement keeps one. The caller holds
/// the evidence that earns the verdict (FSpec FR-483-AC-3, FR-289-AC-3): a
/// reproduced token, the replay of a plugin's counterexample, or a settlement
/// whose counterexample the replay reproduced.
#[doc(hidden)]
pub fn refuted_record(
    request_index: RequestIndex,
    backend: BackendId,
    replay: Option<ReplayResult>,
) -> TerminalRecord {
    let mut record = TerminalRecord::with_backend(request_index, backend, TerminalValue::Refuted);
    record.replay = replay;
    record
}

/// `record` with the members `provenance` names.
#[implements(
    "FR-226-AC-6",
    "FR-226-AC-13",
    "FSpec-FR-331-AC-79",
    "FSpec-FR-331-AC-82",
    "FSpec-FR-331-AC-87"
)]
#[doc(hidden)]
pub fn record_provenance(
    mut record: TerminalRecord,
    provenance: RetainedProvenance,
) -> TerminalRecord {
    if let Some(source) = provenance.warnings {
        record.warnings = warning_retention::TerminalWarnings::Retained(source);
    }
    if let Some(snapshot) = provenance.verdict_cancellation {
        record.verdict_cancellation = Some(snapshot);
    }
    if let Some(stream) = provenance.load_buffering_diagnostics {
        record.load_buffering_diagnostics = Some(stream);
    }
    record
}

/// Set what the SMT backend reported of its independent cross-check.
#[implements("FR-290-AC-16")]
#[doc(hidden)]
pub fn set_cross_check(record: &mut TerminalRecord, run: CrossCheckRun) {
    record.cross_check = Some(run);
}

/// The record of an `inconclusive` cross-check disagreement: `cause` as the
/// value, with the backend, warnings, diagnostic stream and cancellation
/// authority of `record`, and none of its evidence. A cause cannot be
/// `refuted`.
#[implements("FR-290-AC-16", "FR-226-AC-6", "FR-226-AC-13")]
#[doc(hidden)]
pub fn cross_check_disagreement(
    record: TerminalRecord,
    cause: InconclusiveCause,
) -> TerminalRecord {
    let mut disagreement =
        TerminalRecord::from_value(record.request_index, TerminalValue::Inconclusive(cause));
    disagreement.backend = record.backend;
    disagreement.warnings = record.warnings;
    disagreement.load_buffering_diagnostics = record.load_buffering_diagnostics;
    disagreement.verdict_cancellation = record.verdict_cancellation;
    disagreement
}

/// A plugin's `proved` result with a basis the plugin may claim, trusted.
///
/// # Errors
///
/// [`super::PluginResultRefusal::CoreOnlyBasis`] for a basis the core checks.
#[doc(hidden)]
pub fn trusted_proof(
    request_index: RequestIndex,
    plugin: BackendId,
    basis: super::ProofBasis,
) -> Result<TerminalRecord, super::PluginResultRefusal> {
    TerminalRecord::trusted_proof(request_index, plugin, basis)
}

/// The storage value of `record`: the handle the shared-source tests compare.
#[cfg(any(test, feature = "test-support"))]
pub fn storage_value(record: &TerminalRecord) -> &TerminalValue {
    record.storage_value()
}

/// The admitted proof source `record` retains, when its proof stands on a
/// shared source.
#[doc(hidden)]
pub fn proof_source(record: &TerminalRecord) -> Option<&std::sync::Arc<TerminalValue>> {
    record.storage_value().proof_source()
}

/// `terminal` with the warnings `warnings` retained: an owned list moves, an
/// admitted source is forwarded.
#[doc(hidden)]
pub fn attach_warnings(
    warnings: RecordWarnings,
    terminal: TerminalRecord,
) -> TerminalRecord {
    warnings.attach_to_terminal(terminal)
}

/// Move the original diagnostic field of `record` into its final holder.
#[doc(hidden)]
pub fn take_load_buffering_diagnostics<D>(record: &mut TerminalRecord<D>) -> Option<D> {
    record.take_load_buffering_diagnostics()
}

/// The number of borrowed warning views the outcome projection materializes.
pub(crate) fn retained_warning_count(record: &TerminalRecord) -> usize {
    record.retained_warning_count()
}

/// Whether `value` is an `unsupported` not-Markov settlement that fails the
/// record invariants, which a record of it settles `failed`.
#[doc(hidden)]
pub fn invalid_not_markov(value: &TerminalValue) -> bool {
    value.invalid_not_markov()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::result::WitnessArmResult;
    use ix_trace_rs::trace;
    use std::sync::Arc;

    fn violating_replay() -> ReplayResult {
        ReplayResult::Witness(WitnessArmResult::settle_range_violation(
            None,
            Vec::new(),
            crate::limits::spine_limits::default_accounting(0),
        ))
    }

    fn refused(value: TerminalValue) {
        let record = settled_record(
            RequestIndex::new(4),
            BackendId::new("kit-backend"),
            value,
            SettledEvidence::default(),
        );
        assert!(matches!(record.value(), TerminalValue::Failed));
        assert_eq!(
            record.diagnostic(),
            Some(CatalogCode::new(
                "runtime_invariant",
                "established-invariant-broken"
            ))
        );
        assert!(record.replay_result().is_none());
    }

    /// The kit's `settled_record` is not a way to a `refuted` record.
    #[trace("TC-773", "FR-289-AC-3")]
    #[test]
    fn settled_record_refuses_a_plain_refuted_value() {
        refused(TerminalValue::Refuted);
    }

    /// A shared handle to `refuted` is refused the same way as the plain value.
    #[trace("TC-773", "FR-289-AC-3")]
    #[test]
    fn settled_record_refuses_a_shared_refuted_value() {
        refused(TerminalValue::Shared(Arc::new(TerminalValue::Refuted)));
    }

    /// `refuted_record` keeps the replay result it is given.
    #[trace("TC-773", "FR-289-AC-3")]
    #[test]
    fn refuted_record_retains_the_replay_it_receives() {
        let replay = violating_replay();
        let charges = replay.charges();
        let record = refuted_record(
            RequestIndex::new(4),
            BackendId::new("kit-backend"),
            Some(replay),
        );
        assert!(matches!(record.value(), TerminalValue::Refuted));
        assert_eq!(record.backend().map(BackendId::as_str), Some("kit-backend"));
        let Some(ReplayResult::Witness(kept)) = record.replay_result() else {
            panic!("the replay result must be retained");
        };
        assert_eq!(kept.charges(), charges);
    }
}
