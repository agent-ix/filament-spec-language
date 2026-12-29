// SPDX-License-Identifier: AGPL-3.0-or-later
//! The outcome vocabulary lower layers share with the document: the
//! operation, an item's result label, the limits and the format names.

pub use crate::shared_wire::diagnostic::{kernel_undefined_reason, undefined_reason};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use crate::outcome::call_record::CallIncomplete;
use crate::proof_result::{ProofBasis, StationarySettlement, TerminalValue};

/// Why a value-validity evaluation stopped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Stop {
    /// A setting's configured bound was exceeded.
    Limit(fsl_foundation::diagnostic::LimitExceeded),
    /// A value, storage or search bound stopped the evaluation.
    Stopped(Box<fsl_foundation::stop_record::StopRecord>),
    /// The caller cancelled, or its deadline ended the run.
    Cancelled(filament_exact::CancelCause),
}

/// The document's `format` member.
pub const OUTCOME_FORMAT: &str = fsl_foundation::wire_format::WireFormat::Outcome.as_str();
/// FR-286's published draft 2020-12 schema for `filament-outcome/1`.
pub const OUTCOME_SCHEMA_1: &str =
    include_str!("../../../fsl-replay/schemas/filament-outcome-1.schema.json");

/// The library operation that produced the document (ADR-029 LC-1).
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Operation {
    /// `parse`.
    Parse,
    /// `format`.
    Format,
    /// `select`.
    Select,
    /// `check`.
    Check,
    /// `check_fences`.
    CheckFences,
    /// `package`.
    Package,
    /// `execute`.
    Execute,
    /// `monitor`.
    Monitor,
    /// `analyze`.
    Analyze,
    /// `lower`.
    Lower,
    /// `generate`.
    Generate,
    /// `prove`.
    Prove,
    /// `replay`.
    Replay,
    /// `inspect`.
    Inspect,
    /// `render`.
    Render,
    /// `export`.
    Export,
}

/// An item's result label. The FR-331 terminal labels come from a terminal
/// record ([`ItemLabel::of`]) and never include `undefined`: an undefined
/// claim evaluation is `refuted` with the `undefined-evaluation` cause
/// (`ItemCause::undefined_evaluation`). `pending`, `indeterminate` and
/// `undefined` are the catalog's category labels (FR-286 "Monitor documents
/// from clause runs"), written only on an item whose category is that
/// category, which only a clause run gives
/// (`OutcomeItem::from_clause_run`).
#[derive(
    Clone, Copy, Debug, Eq, PartialEq, Serialize, serde::Deserialize, filament_canonical::FixedShape,
)]
#[serde(rename_all = "snake_case")]
pub enum ItemLabel {
    /// The claim was proved.
    Proved,
    /// The claim was tested, never promoted to proved.
    Tested,
    /// The claim does not hold.
    Refuted,
    /// The request was declined.
    Declined,
    /// No engine or backend supplies the claim.
    Unsupported,
    /// The run did not complete.
    Incomplete,
    /// Neither proved nor refuted, a vacuous proof included.
    Inconclusive,
    /// The tool failed.
    Failed,
    /// A completed statistical run's measurement (FR-192), never proof
    /// evidence.
    Measured,
    /// An exact solver's verdict without independent verification.
    Computed,
    /// A clause still pending when its supplied trace ends (category
    /// pending).
    Pending,
    /// A clause whose finite-window evidence cannot decide it (category
    /// indeterminate).
    Indeterminate,
    /// A clause with insufficient data (category undefined, FR-283).
    Undefined,
}

impl ItemLabel {
    /// The result label `value` settles. A vacuous proof is `inconclusive`,
    /// never `proved`.
    #[implements("FR-069-AC-1")]
    #[implements("FR-529-AC-12", "FSpec-FR-492-AC-8")]
    pub fn of(value: &TerminalValue) -> Self {
        match value {
            TerminalValue::Shared(original) => Self::of(original.native_value()),
            TerminalValue::ProofView(view) => Self::of(view.original_value()),
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                ..
            }
            | TerminalValue::Inconclusive(_) => Self::Inconclusive,
            TerminalValue::Proved { .. } => Self::Proved,
            TerminalValue::Tested => Self::Tested,
            TerminalValue::Refuted => Self::Refuted,
            TerminalValue::Declined { .. } => Self::Declined,
            TerminalValue::Unsupported(_) => Self::Unsupported,
            TerminalValue::Incomplete(_) | TerminalValue::IncompleteShared(_) => Self::Incomplete,
            TerminalValue::Failed
            | TerminalValue::SpillStorageFailed(_)
            | TerminalValue::ToolFailed(_) => Self::Failed,
            TerminalValue::Measured(_) => Self::Measured,
            TerminalValue::Computed(_) => Self::Computed,
            TerminalValue::CheckedStationary { settlement, .. } => match settlement {
                StationarySettlement::Proved { .. } => Self::Proved,
                StationarySettlement::Refuted => Self::Refuted,
                StationarySettlement::Rejected(_) => Self::Inconclusive,
                StationarySettlement::Incomplete => Self::Incomplete,
            },
        }
    }
}

/// The exhausted limit of an incomplete `execute` result (FR-277): bound and
/// counter (FR-277's counter at the failed charge) are
/// ASCII decimal strings.
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct ResultLimit {
    kind: &'static str,
    bound: String,
    counter: String,
    field: &'static str,
    setting: &'static str,
}

impl From<&CallIncomplete> for ResultLimit {
    fn from(incomplete: &CallIncomplete) -> Self {
        use filament_exact::Needed;
        let stop = &incomplete.stop;
        let counter = match stop.needed.map(|needed| needed.amount) {
            Some(Needed::Exact(amount) | Needed::AtLeast(amount)) => amount.to_string(),
            Some(Needed::Unrepresentable) => "unrepresentable".to_owned(),
            None => String::new(),
        };
        let setting = stop.setting.unwrap_or("");
        Self {
            kind: stop.cause.as_str(),
            bound: stop
                .bound
                .map(|bound| bound.to_string())
                .unwrap_or_default(),
            counter,
            field: setting,
            setting,
        }
    }
}
