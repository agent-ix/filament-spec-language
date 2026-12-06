// SPDX-License-Identifier: AGPL-3.0-or-later
//! The QSL-owned `quire.planner-result/v1` envelope: the exact complete
//! settlement request paired with its unchanged FSpec planner result.

use ix_trace_rs::implements;
use serde_json::{Map, Value};
use std::collections::BTreeSet;

use fsl_foundation::canonical_json::{encode_value, CanonicalJsonError};
use fsl_package::CheckedPackage;

use super::{
    read_settlement_request_with_budget, settle, Budget, DependencyGraphs, ReadLimits,
    RequestRefusal, SettleRefusal, SettlementRequest,
};
use crate::proof_result::CertificationPolicy;

/// The QSL planner result envelope format.
pub const PAIR_FORMAT: &str = "quire.planner-result/v1";

/// Why an envelope could not be read or emitted.
#[derive(Debug, thiserror::Error)]
pub enum PlannerResultPairError {
    /// The envelope or one of its cross-document references is invalid.
    #[error("invalid planner result pair at `{0}`")]
    Invalid(&'static str),
    /// The request or result could not be written as canonical JSON.
    #[error(transparent)]
    Canonical(#[from] CanonicalJsonError),
    /// The paired request did not pass FSpec FR-492 admission.
    #[error(transparent)]
    Request(#[from] RequestRefusal),
    /// The admitted request could not be settled.
    #[error(transparent)]
    Settlement(#[from] SettleRefusal),
    /// The existing planner result could not be serialized.
    #[error(transparent)]
    Result(#[from] super::KeyWireError),
}

/// A complete original request and its existing planner result.
#[derive(Clone, Debug, PartialEq)]
pub struct PlannerResultPair {
    request: Value,
    result: Value,
}

/// The relation of the stored request to the producer's current request.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PairFreshness {
    /// The producer supplied a current request with the same canonical value.
    Current,
    /// The producer supplied a different current request; retained evidence
    /// is stale/invalidated and its result remains unchanged.
    Stale,
    /// The producer supplied no current request to compare.
    Unavailable,
}

impl PlannerResultPair {
    /// Emit the request and result produced by the public planner path.
    ///
    /// The bytes are first admitted by FR-492, then the admitted request is
    /// settled and its existing FR-492 result is retained verbatim.
    #[implements("FR-530-AC-14", "FR-530-AC-18")]
    pub fn settle_pair(
        package: &CheckedPackage,
        dependencies: &DependencyGraphs,
        request_bytes: &[u8],
        limits: &ReadLimits,
        budget: Budget,
        policy: CertificationPolicy,
    ) -> Result<Self, PlannerResultPairError> {
        let request = read_settlement_request_with_budget(
            package,
            dependencies,
            request_bytes,
            limits,
            budget,
        )?;
        let result = settle(package, &request, budget, policy)?.to_wire()?;
        // The strict FR-492 reader above rejected duplicate members. Parsing
        // again retains the exact complete JSON value supplied by the caller.
        let request: Value = serde_json::from_slice(request_bytes)
            .map_err(|_| PlannerResultPairError::Invalid("/request"))?;
        Self::from_documents(request, result)
    }

    /// Admit an envelope's shape and its result-to-request guarantee links.
    #[implements("FR-530-AC-15", "FR-530-AC-16")]
    pub fn read(document: Value) -> Result<Self, PlannerResultPairError> {
        let top = object(&document, "")?;
        exact_members(top, &["format", "request", "result"], "")?;
        if top.get("format").and_then(Value::as_str) != Some(PAIR_FORMAT) {
            return Err(PlannerResultPairError::Invalid("/format"));
        }
        let request = top
            .get("request")
            .filter(|value| value.is_object())
            .cloned()
            .ok_or(PlannerResultPairError::Invalid("/request"))?;
        let result = top
            .get("result")
            .filter(|value| value.is_object())
            .cloned()
            .ok_or(PlannerResultPairError::Invalid("/result"))?;
        Self::from_documents(request, result)
    }

    /// The complete admitted FSpec request value.
    pub fn request(&self) -> &Value {
        &self.request
    }

    /// The unchanged FSpec planner result value.
    pub fn result(&self) -> &Value {
        &self.result
    }

    /// The three-member QSL envelope.
    #[implements("FR-530-AC-14", "FR-530-AC-18")]
    pub fn to_wire(&self) -> Value {
        serde_json::json!({
            "format": PAIR_FORMAT,
            "request": self.request,
            "result": self.result,
        })
    }

    /// Compare complete request values by RFC 8785 canonical JSON bytes.
    #[implements("FR-530-AC-15")]
    pub fn same_request(&self, current_request: &Value) -> Result<bool, PlannerResultPairError> {
        Ok(encode_value(&self.request)? == encode_value(current_request)?)
    }

    /// Classify retained evidence against an optional producer-supplied
    /// current request. This comparison never changes the stored result.
    #[implements("FR-530-AC-17")]
    pub fn freshness(
        &self,
        current_request: Option<&Value>,
    ) -> Result<PairFreshness, PlannerResultPairError> {
        match current_request {
            Some(request) if self.same_request(request)? => Ok(PairFreshness::Current),
            Some(_) => Ok(PairFreshness::Stale),
            None => Ok(PairFreshness::Unavailable),
        }
    }

    /// Re-admit the stored request with the public FR-492 reader. This checks
    /// request structure and premise records, but does not settle or re-check
    /// any theorem.
    #[implements("FR-530-AC-16")]
    pub fn admit_request(
        &self,
        package: &CheckedPackage,
        dependencies: &DependencyGraphs,
        limits: &ReadLimits,
        budget: Budget,
    ) -> Result<SettlementRequest, PlannerResultPairError> {
        let bytes = encode_value(&self.request)?;
        Ok(read_settlement_request_with_budget(
            package,
            dependencies,
            &bytes,
            limits,
            budget,
        )?)
    }

    #[implements("FR-530-AC-15", "FR-530-AC-16")]
    fn from_documents(request: Value, result: Value) -> Result<Self, PlannerResultPairError> {
        if request.get("format").and_then(Value::as_str) != Some("filament.planner-settlement/v1") {
            return Err(PlannerResultPairError::Invalid("/request/format"));
        }
        if result.get("format").and_then(Value::as_str) != Some("filament.planner-result/v1") {
            return Err(PlannerResultPairError::Invalid("/result/format"));
        }
        validate_guarantee_links(&request, &result)?;
        // Reject values that cannot participate in the FR-259 canonical
        // identity comparison at the boundary where the pair is admitted.
        encode_value(&request)?;
        Ok(Self { request, result })
    }
}

#[implements("FR-530-AC-16")]
fn validate_guarantee_links(request: &Value, result: &Value) -> Result<(), PlannerResultPairError> {
    let Some(discharge) = result.get("discharge") else {
        return Ok(());
    };
    let discharge = object(discharge, "/result/discharge")?;
    let result_entries = discharge
        .get("discharges")
        .and_then(Value::as_array)
        .ok_or(PlannerResultPairError::Invalid(
            "/result/discharge/discharges",
        ))?;
    let request_entries = match request.get("discharges") {
        None => &[][..],
        Some(Value::Array(entries)) => entries.as_slice(),
        Some(_) => return Err(PlannerResultPairError::Invalid("/request/discharges")),
    };
    let guarantees = match request.get("guarantees") {
        None => &[][..],
        Some(Value::Array(entries)) => entries.as_slice(),
        Some(_) => return Err(PlannerResultPairError::Invalid("/request/guarantees")),
    };
    let mut seen_result_slots = BTreeSet::new();
    for entry in result_entries {
        let pointer = "/result/discharge/discharges";
        let entry = object(entry, pointer)?;
        let slot = entry
            .get("slot")
            .and_then(Value::as_u64)
            .ok_or(PlannerResultPairError::Invalid(pointer))?;
        if !seen_result_slots.insert(slot) {
            return Err(PlannerResultPairError::Invalid(pointer));
        }
        let Some(by) = entry.get("by") else {
            return Err(PlannerResultPairError::Invalid(pointer));
        };
        let by = object(by, pointer)?;
        if let Some(guarantee) = by.get("guarantee") {
            exact_members(by, &["guarantee"], pointer)?;
            let guarantee = guarantee
                .as_u64()
                .and_then(|value| usize::try_from(value).ok())
                .ok_or(PlannerResultPairError::Invalid(pointer))?;
            if guarantees.get(guarantee).is_none() {
                return Err(PlannerResultPairError::Invalid(pointer));
            }
            let mut slot_links = request_entries
                .iter()
                .filter(|candidate| candidate.get("slot").and_then(Value::as_u64) == Some(slot));
            let Some(link) = slot_links.next() else {
                return Err(PlannerResultPairError::Invalid(pointer));
            };
            if slot_links.next().is_some()
                || link.get("guarantee").and_then(Value::as_u64) != u64::try_from(guarantee).ok()
            {
                return Err(PlannerResultPairError::Invalid(pointer));
            }
        }
    }
    Ok(())
}

fn object<'a>(
    value: &'a Value,
    pointer: &'static str,
) -> Result<&'a Map<String, Value>, PlannerResultPairError> {
    value
        .as_object()
        .ok_or(PlannerResultPairError::Invalid(pointer))
}

#[implements("FR-530-AC-15")]
fn exact_members(
    value: &Map<String, Value>,
    expected: &[&str],
    pointer: &'static str,
) -> Result<(), PlannerResultPairError> {
    if value.len() != expected.len() || expected.iter().any(|name| !value.contains_key(*name)) {
        return Err(PlannerResultPairError::Invalid(pointer));
    }
    Ok(())
}
