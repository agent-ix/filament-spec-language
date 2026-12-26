// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only projections and storage for the settlement owner.
//!
//! Provider records use the uninhabited authority. Settlement uses a distinct
//! authority with a private constructor. The storage is invariant in that type
//! and never returns a key, including when splitting or mapping a record.
use super::InconclusiveCause;
use ix_trace_rs::implements;

use super::{
    warning_retention, CrossCheckRun, RecordWarnings, RetainedWarningSource, TerminalStorage,
    TerminalValue,
};
use crate::probability_certificate_data::ExactProbabilityCertificate;
use crate::result::ReplayResult;
use crate::shared_wire::diagnostic::RecordedDiagnosticStream;
use fsl_foundation::budget::VerdictCancellation;

/// Fields which can only be installed by the owner of this storage.
#[doc(hidden)]
pub enum SettlementWrite {
    /// Original verdict, replay and proof documents.
    Verdict(
        TerminalValue,
        Option<Box<ReplayResult>>,
        Option<Box<ExactProbabilityCertificate>>,
        Option<Box<[u8]>>,
        Option<Box<[u8]>>,
    ),
    /// Source owners, transferred without copying.
    Provenance(
        Option<RetainedWarningSource>,
        Option<VerdictCancellation>,
        Option<RecordedDiagnosticStream>,
    ),
    /// A disagreement drops the previous evidence.
    Disagreement(InconclusiveCause),
    /// The admitted warnings of the checked model.
    Warnings(RecordWarnings),
    /// A solver report.
    CrossCheck(CrossCheckRun),
    /// The completed native protocol's shared structural key and decisive root.
    ProtocolMetadata(
        super::SharedOutput<super::protocol_key::ProtocolAnalysisKey>,
        Option<(
            filament_semantic_value::value_path::RuntimeValuePath,
            filament_exact::StorageLease,
        )>,
    ),
    /// Original checked transfer premise and its unchanged settlement value.
    TransferContext(std::sync::Arc<super::transfer_context::TransferContextInput>),
}

impl<A> TerminalStorage<A> {
    /// Write settlement fields using the exact authority for this storage.
    #[doc(hidden)]
    #[implements("FR-289-AC-3")]
    pub fn write_settlement(&mut self, _authority: A, write: SettlementWrite) {
        match write {
            SettlementWrite::Verdict(value, replay, certificate, document, counterpart) => {
                *self = Self::with_optional_backend(self.request_index, self.backend.take(), value);
                self.replay = replay.map(|replay| *replay);
                self.exact_certificate = certificate;
                self.exact_certificate_document = document;
                self.exact_counterpart_document = counterpart;
            }
            SettlementWrite::Provenance(warnings, cancellation, diagnostics) => {
                if let Some(source) = warnings {
                    self.warnings = warning_retention::TerminalWarnings::Retained(source);
                }
                if let Some(snapshot) = cancellation {
                    self.verdict_cancellation = Some(snapshot);
                }
                if let Some(stream) = diagnostics {
                    self.load_buffering_diagnostics = Some(stream);
                }
            }
            SettlementWrite::Warnings(warnings) => {
                self.warnings = warnings.into_terminal_warnings()
            }
            SettlementWrite::Disagreement(cause) => {
                let mut disagreement =
                    Self::without_backend(self.request_index, TerminalValue::Inconclusive(cause));
                disagreement.backend = self.backend.take();
                disagreement.warnings = std::mem::replace(&mut self.warnings, Vec::new().into());
                disagreement.load_buffering_diagnostics = self.load_buffering_diagnostics.take();
                disagreement.verdict_cancellation = self.verdict_cancellation.take();
                *self = disagreement;
            }
            SettlementWrite::CrossCheck(run) => self.cross_check = Some(run),
            SettlementWrite::ProtocolMetadata(key, root) => {
                self.protocol_analysis_key = Some(key);
                self.protocol_analysis_root = root;
            }
            SettlementWrite::TransferContext(context) => {
                let context = super::transfer_context::TransferContext::new(context);
                self.transfer_context =
                    Some(super::transfer_context::TransferCustody::native(context));
            }
        }
    }
}

/// The storage value of `record`: the handle the shared-source tests compare.
#[cfg(any(test, feature = "test-support"))]
pub fn storage_value<A>(record: &TerminalStorage<A>) -> &TerminalValue {
    record.storage_value()
}

/// The admitted proof source `record` retains, when its proof stands on a
/// shared source.
#[doc(hidden)]
pub fn proof_source<A>(record: &TerminalStorage<A>) -> Option<&super::SharedOutput<TerminalValue>> {
    record.storage_value().proof_source()
}

/// Move the original diagnostic field of `record` into its final holder.
#[doc(hidden)]
pub fn take_load_buffering_diagnostics<A, D>(record: &mut TerminalStorage<A, D>) -> Option<D> {
    record.take_load_buffering_diagnostics()
}

/// The number of borrowed warning views the outcome projection materializes.
pub(crate) fn retained_warning_count<A>(record: &TerminalStorage<A>) -> usize {
    record.retained_warning_count()
}

/// Whether `value` is an `unsupported` not-Markov settlement that fails the
/// record invariants, which a record of it settles `failed`.
#[doc(hidden)]
pub fn invalid_not_markov(value: &TerminalValue) -> bool {
    value.invalid_not_markov()
}
