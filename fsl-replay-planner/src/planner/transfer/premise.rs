// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original native records and strictly admitted supplied transfer pairs.

use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::implements;
use serde_json::Value;

use super::super::{
    read_premise_item, read_result_entry, Fault, ItemKey, ProviderParty, RequestRefusal,
};

/// One native record selector or one immutable supplied-pair admission.
#[derive(Clone, Copy)]
pub struct TransferPremise<'a> {
    key: &'a ItemKey,
    decision: PremiseDecision<'a>,
    supplied: bool,
}

#[derive(Clone, Copy)]
pub(super) struct PremiseDecision<'a> {
    pub(super) value: super::TransferPremiseValue,
    context: Option<&'a fsl_replay_base::proof_result::transfer_context::TransferContextInput>,
    pub(super) matches_original: bool,
}

impl<'a> PremiseDecision<'a> {
    pub(super) fn transfer_context(self) -> Option<&'a fsl_replay_base::proof_result::transfer_context::TransferContextInput> {
        self.context
    }
}

impl<'a> TransferPremise<'a> {
    /// Select an original native record. This grants no custody: settlement
    /// checks the record's retained origin and complete selected key.
    #[implements("FR-1030-AC-13", "FR-289-AC-3")]
    pub fn native(key: &'a ItemKey, record: &'a TerminalRecord) -> Self {
        Self {
            key,
            decision: PremiseDecision {
                value: super::TransferPremiseValue::of(record.value()),
                context: record.transfer_context().map(|context| &***context),
                matches_original: record.transfer_context()
                    .is_some_and(|context| context.matches_value(record.value())),
            },
            supplied: false,
        }
    }

    pub(super) fn parts(self) -> (&'a ItemKey, PremiseDecision<'a>) {
        (self.key, self.decision)
    }

    pub(super) fn is_supplied(self) -> bool {
        self.supplied
    }
}

/// A complete first-party request/result pair, bound to its actual parsed
/// key and capped record. Neither member can be replaced after admission.
///
/// ```compile_fail
/// use fsl_replay_planner::planner::SuppliedTransferPremise;
/// use ix_trace_rs::trace;
/// #[trace("FR-1030-AC-3", "FR-1030-AC-13")]
/// fn forge(pair: &mut SuppliedTransferPremise, key: fsl_replay_planner::planner::ItemKey) {
///     pair.key = key;
/// }
/// ```
#[derive(Debug)]
pub struct SuppliedTransferPremise {
    key: ItemKey,
    record: fsl_replay_base::proof_result::TerminalRecord,
}

impl SuppliedTransferPremise {
    /// The immutable identity actually read from the paired request.
    #[implements("FR-1030-AC-3")]
    pub fn key(&self) -> &ItemKey {
        &self.key
    }

    /// Borrow the original admitted pair without exposing a record setter.
    #[implements("FR-1030-AC-3", "FR-1030-AC-13", "FR-289-AC-3")]
    pub fn as_premise(&self) -> TransferPremise<'_> {
        TransferPremise {
            key: &self.key,
            decision: PremiseDecision {
                value: super::TransferPremiseValue::of(self.record.value()),
                context: None,
                matches_original: false,
            },
            supplied: true,
        }
    }
}

/// Strictly read an AC-3 supplied request/result pair before granting its
/// distinct supplied origin. Native records cannot acquire this origin.
///
/// # Errors
/// Retains the request or first-party entry refusal, or refuses either
/// request/result join mismatch before capping and retaining the record.
#[implements("FR-1030-AC-3", "FR-1030-AC-13", "FR-529-AC-13")]
#[ix_trace_rs::string_edge]
pub fn read_supplied_transfer_premise(
    value: &Value,
) -> Result<SuppliedTransferPremise, RequestRefusal> {
    let members = super::super::json::object(value, "")?;
    super::super::json::check_members(members, "", &["request", "result"], &["counterexamples"])?;
    if let Some(counterexamples) = members.get("counterexamples") {
        super::super::json::object(counterexamples, "/counterexamples")?;
    }
    let request = super::super::json::require(members, "request", "")?;
    let item = read_premise_item(request).map_err(|fault| fault.under("/request"))?;
    let result = super::super::json::require(members, "result", "")?;
    let entry = read_result_entry(result, 0, ProviderParty::FirstParty).map_err(|refusal| {
        RequestRefusal::Entry {
            pointer: "/result".to_owned(),
            refusal: Box::new(refusal),
        }
    })?;
    if entry.request_index != item.request_index {
        return Err(Fault::invalid("/result/request_index".to_owned()).into());
    }
    if entry.kind != item.key.kind {
        return Err(Fault::invalid("/result/kind".to_owned()).into());
    }
    let entry = entry.read_from_bytes();
    Ok(SuppliedTransferPremise {
        key: item.key,
        record: entry.record,
    })
}
