// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read-only native statistical settlements and funded retention.

use filament_semantic_value::catalog::{CatalogCode, Category};
#[cfg(any(test, feature = "test-support"))]
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
use fsl_replay_base::proof_result::TerminalValue;
use fsl_replay_base::statistical::Decision;
use ix_trace_rs::implements;

/// One EN-4 item's native FR-192 settlement.
///
/// Raw values cannot construct or overwrite a statistical settlement.
///
/// ```compile_fail,E0451
/// use fsl_replay_settle::statistical::settle::StatisticalRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn raw() {
///     let _ = StatisticalRecord { value: TerminalValue::Refuted, diagnostic: None };
/// }
/// ```
///
/// Sharing a raw verdict does not grant construction authority.
///
/// ```compile_fail,E0451
/// use fsl_replay_settle::statistical::settle::StatisticalRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn shared() {
///     let _ = StatisticalRecord {
///         value: TerminalValue::Shared(std::sync::Arc::new(TerminalValue::Refuted)),
///         diagnostic: None,
///     };
/// }
/// ```
///
/// ```compile_fail,E0616
/// use fsl_replay_settle::statistical::settle::StatisticalRecord;
/// use fsl_replay_base::proof_result::TerminalValue;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3")]
/// fn overwrite(mut record: StatisticalRecord) { record.value = TerminalValue::Refuted; }
/// ```
///
/// The native outcome map remains the public constructor and its result can
/// be read and converted to a terminal record.
///
/// ```
/// use fsl_replay_settle::statistical::settle::{
///     settle_statistical, statistical_terminal_record, SubjectLimits,
/// };
/// use fsl_replay_base::statistical::vocabulary::StatisticalOutcome;
/// use fsl_foundation::{BackendId, RequestIndex};
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-192-AC-1")]
/// fn native(outcome: StatisticalOutcome, limits: SubjectLimits<'_>) {
///     if let Ok(record) = settle_statistical(outcome, limits) {
///         let _ = (record.value(), record.diagnostic(), record.measured());
///         let _ = statistical_terminal_record(record, RequestIndex::new(0), BackendId::new("en-4"));
///     }
/// }
/// ```
#[derive(Debug)]
pub struct StatisticalRecord {
    pub(super) value: TerminalValue,
    pub(super) diagnostic: Option<CatalogCode>,
}

impl StatisticalRecord {
    /// The unchanged native value, without a verdict setter.
    #[implements("FR-289-AC-3")]
    pub fn value(&self) -> &TerminalValue {
        &self.value
    }

    /// The original failed-result diagnostic, when present.
    pub fn diagnostic(&self) -> Option<CatalogCode> {
        self.diagnostic
    }

    /// The record's FSpec FR-409 measured decision.
    #[implements("FR-192-AC-1")]
    pub fn measured(&self) -> Option<Decision> {
        match self.value.native_value() {
            TerminalValue::Shared(_) => unreachable!("native_value resolves shared storage"),
            TerminalValue::Measured(verdict) => Some(verdict.decision),
            TerminalValue::Proved { .. }
            | TerminalValue::ProofView(_)
            | TerminalValue::Tested
            | TerminalValue::Refuted
            | TerminalValue::Declined { .. }
            | TerminalValue::Unsupported(_)
            | TerminalValue::Incomplete(_)
            | TerminalValue::IncompleteShared(_)
            | TerminalValue::Inconclusive(_)
            | TerminalValue::Failed
            | TerminalValue::SpillStorageFailed(_)
            | TerminalValue::ToolFailed(_) => None,
        }
    }

    /// The record's ADR-013 O-16 category.
    pub fn category(&self) -> Category {
        self.value.category()
    }

    /// Retain the same native value under its original output owner.
    ///
    /// # Errors
    /// Returns the untouched record and original typed owner refusal.
    #[cfg(any(test, feature = "test-support"))]
    #[implements("FSpec-FR-331-AC-87")]
    pub fn try_split_for_retention(
        mut self,
        owner: &mut OutputAdmission,
    ) -> Result<(Self, TerminalValue), (Self, OutputAdmissionFailure)> {
        match self.value.try_split_for_retention(owner) {
            Ok((native, observed)) => {
                self.value = native;
                Ok((self, observed))
            }
            Err((original, failure)) => {
                self.value = original;
                Err((self, failure))
            }
        }
    }
}
