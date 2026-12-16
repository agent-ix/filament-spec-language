// SPDX-License-Identifier: AGPL-3.0-or-later
//! Effective premise decisions keep their original record owners outside checks.

use fsl_foundation::RequestIndex;
use fsl_replay_base::outcome::label::ItemLabel;
use fsl_replay_base::proof_result::transfer_context::TransferContextInput;
use fsl_replay_base::proof_result::{Certification, TerminalValue};
use ix_trace_rs::implements;

/// The result value and certification of an already admitted premise slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransferPremiseValue {
    /// A proof retains its in-process or byte-reader certification.
    Proved(Certification),
    /// Every nonproof result keeps its effective result label.
    Other(ItemLabel),
}

impl TransferPremiseValue {
    #[implements("FSpec-FR-820-AC-1", "FR-1030-AC-13", "FSpec-FR-820-AC-4")]
    fn of(value: &TerminalValue) -> Self {
        let raw = value.native_value();
        match (ItemLabel::of(raw), raw.certification()) {
            (ItemLabel::Proved, Some(certification)) => Self::Proved(certification),
            (label, _) => Self::Other(label),
        }
    }
}

/// A closed projection of one actual record's effective decision and custody.
/// It holds no replay result, terminal value, or original refusal. Their
/// issuing owner retains them for unchanged indexed output outside the check.
///
/// Raw metadata and a caller-selected label cannot construct this projection.
///
/// ```compile_fail,E0451
/// use fsl_replay_settle::settle::premise::{PremiseDecision, TransferPremiseValue};
/// use fsl_replay_base::proof_result::transfer_context::TransferContextInput;
/// use fsl_replay_base::outcome::label::ItemLabel;
/// use fsl_foundation::RequestIndex;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-1030-AC-13")]
/// fn forge(context: &TransferContextInput) {
///     let _ = PremiseDecision {
///         value: TransferPremiseValue::Other(ItemLabel::Refuted),
///         context: Some(context), matches_original: true,
///         request_index: RequestIndex::new(0),
///     };
/// }
/// ```
///
/// Caller-owned storage authority cannot acquire native premise custody.
///
/// ```compile_fail,E0308
/// use fsl_replay_settle::settle::premise::PremiseDecision;
/// use fsl_replay_base::proof_result::TerminalStorage;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-1030-AC-13")]
/// fn forge(record: &TerminalStorage<()>) {
///     let _ = PremiseDecision::native(record);
/// }
/// ```
///
/// Native records expose only the held decision and its original request.
///
/// ```
/// use fsl_replay_settle::{TerminalRecord, settle::premise::PremiseDecision};
/// use fsl_foundation::RequestIndex;
/// use ix_trace_rs::trace;
/// #[trace("FR-289-AC-3", "FR-1030-AC-13")]
/// fn observe(record: &TerminalRecord) {
///     let decision = PremiseDecision::native(record);
///     let _: RequestIndex = decision.request_index();
///     let _ = (decision.value(), decision.transfer_context(), decision.matches_original());
/// }
/// ```
#[derive(Clone, Copy)]
pub struct PremiseDecision<'a> {
    value: TransferPremiseValue,
    context: Option<&'a TransferContextInput>,
    matches_original: bool,
    request_index: RequestIndex,
}

impl<'a> PremiseDecision<'a> {
    /// Project the actual immutable native record. Public caller metadata is
    /// never accepted as a replacement for its original checked custody.
    #[implements("FR-289-AC-3", "FR-1030-AC-13")]
    pub fn native(record: &'a crate::TerminalRecord) -> Self {
        Self {
            value: TransferPremiseValue::of(record.value()),
            context: record.transfer_context().map(|context| &***context),
            matches_original: record
                .transfer_context()
                .is_some_and(|context| context.matches_value(record.value())),
            request_index: record.request_index(),
        }
    }

    /// Supplied or extracted observations retain their effective label but
    /// cannot obtain native custody, even if their metadata is identical.
    #[implements("FR-289-AC-3", "FR-1030-AC-13")]
    pub fn observed(record: &'a fsl_replay_base::proof_result::TerminalRecord) -> Self {
        Self {
            value: TransferPremiseValue::of(record.value()),
            context: None,
            matches_original: false,
            request_index: record.request_index(),
        }
    }

    /// The effective result and certification read from this original record.
    pub fn value(self) -> TransferPremiseValue {
        self.value
    }

    /// The exact original immutable checked obligation, when genuinely native.
    pub fn transfer_context(self) -> Option<&'a TransferContextInput> {
        self.context
    }

    /// Whether that custody still describes the actual effective record value.
    pub fn matches_original(self) -> bool {
        self.matches_original
    }

    /// The original record's position, never a separately supplied selector.
    pub fn request_index(self) -> RequestIndex {
        self.request_index
    }
}
