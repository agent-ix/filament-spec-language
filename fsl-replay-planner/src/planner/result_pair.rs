// SPDX-License-Identifier: AGPL-3.0-or-later
//! The QSL-owned `quire.planner-result/v1` envelope: the exact complete
//! settlement request paired with its unchanged FSpec planner result.

use fsl_foundation::exec::Exec;
use fsl_foundation::wire_format::WireFormat;
use ix_trace_rs::implements;
use serde_json::{Map, Value};
use std::collections::BTreeSet;

use fsl_foundation::canonical_json::{encode_value, CanonicalJsonError};
use fsl_package::CheckedPackage;

use super::{
    read_result_entry, read_settlement_request_with_budget, settle, Budget, DependencyGraphs,
    ProviderParty, ReadLimits, RequestRefusal, SettleRefusal, SettlementRequest, SlotValue,
};
use fsl_replay_base::outcome::label::ItemLabel;
use fsl_replay_base::proof_result::CertificationPolicy;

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
    Request(Box<RequestRefusal>),
    /// The admitted request could not be settled.
    #[error(transparent)]
    Settlement(Box<SettleRefusal>),
    /// The existing planner result could not be serialized.
    #[error(transparent)]
    Result(#[from] super::KeyWireError),
}

impl From<RequestRefusal> for PlannerResultPairError {
    fn from(refusal: RequestRefusal) -> Self {
        Self::Request(Box::new(refusal))
    }
}

impl From<SettleRefusal> for PlannerResultPairError {
    fn from(refusal: SettleRefusal) -> Self {
        Self::Settlement(Box::new(refusal))
    }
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

impl SettlementRequest {
    /// Retain the complete request document as supplied to admission.
    pub(super) fn with_original(mut self, document: Value) -> Self {
        self.original_request = document;
        self
    }

    /// The complete request for a result's `request` member, charged to the
    /// settlement's accounting context like the other request copies.
    pub(super) fn result_request(&self) -> Result<Value, SettleRefusal> {
        self.account_json(&self.original_request, "planner_result_request_copy")?;
        Ok(self.original_request.clone())
    }
}

/// Copy the admitted request object for retention, charged to the admission
/// context. A caller that replaces it afterwards (`with_original`) gets `Null`
/// instead of a copy that would be dropped.
pub(super) fn retain_original(
    top: &Map<String, Value>,
    replaced: bool,
    context: Option<&super::accounting::AccountingContext>,
) -> Result<Value, RequestRefusal> {
    if replaced {
        return Ok(Value::Null);
    }
    if let Some(context) = context {
        context.json(top, "planner_request_copy")?;
    }
    Ok(Value::Object(top.clone()))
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
        exec: &Exec<'_>,
    ) -> Result<Self, PlannerResultPairError> {
        let request = read_settlement_request_with_budget(
            package,
            dependencies,
            request_bytes,
            limits,
            budget,
            exec,
        )?;
        let result = settle(package, &request, budget, policy)?.to_wire()?;
        // The strict FR-492 reader above rejected duplicate members. Parsing
        // again retains the exact complete JSON value supplied by the caller.
        let request: Value = serde_json::from_slice(request_bytes)
            .map_err(|_| PlannerResultPairError::Invalid("/request"))?;
        Self::from_documents(request, result, exec)
    }

    /// Read the envelope's structural shape and direct guarantee references.
    /// Call [`Self::admit_request`] with the owning package before treating a
    /// result as admitted evidence or persisting it.
    #[implements("FR-530-AC-15", "FR-530-AC-16")]
    pub fn read(document: Value, exec: &Exec<'_>) -> Result<Self, PlannerResultPairError> {
        exec.bounds()
            .poll()
            .map_err(|stop| RequestRefusal::stopped(stop, None))?;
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
        Self::from_documents(request, result, exec)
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
    #[implements("FSpec-FR-492-AC-20", "FSpec-FR-492-AC-22")]
    pub fn same_request(&self, current_request: &Value) -> Result<bool, PlannerResultPairError> {
        Ok(encode_value(&self.request)? == encode_value(current_request)?)
    }

    /// Classify retained evidence against an optional producer-supplied
    /// current request. This comparison never changes the stored result.
    #[implements("FR-530-AC-17", "FSpec-FR-492-AC-22")]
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

    /// Re-admit the stored request and verify discharge selections using the
    /// existing FR-489 matching rule, without settling the request again.
    #[implements("FR-530-AC-16", "FSpec-FR-492-AC-20", "FSpec-FR-492-AC-21")]
    pub fn admit_request(
        &self,
        package: &CheckedPackage,
        dependencies: &DependencyGraphs,
        limits: &ReadLimits,
        budget: Budget,
        exec: &Exec<'_>,
    ) -> Result<SettlementRequest, PlannerResultPairError> {
        let bytes = encode_value(&self.request)?;
        let request = read_settlement_request_with_budget(
            package,
            dependencies,
            &bytes,
            limits,
            budget,
            exec,
        )?;
        validate_selected_guarantee_links(&request, &self.result)?;
        Ok(request)
    }

    #[implements("FR-530-AC-15", "FR-530-AC-16", "FSpec-FR-492-AC-20")]
    fn from_documents(
        request: Value,
        result: Value,
        exec: &Exec<'_>,
    ) -> Result<Self, PlannerResultPairError> {
        if request.get("format").and_then(Value::as_str) != Some("filament.planner-settlement/v1") {
            return Err(PlannerResultPairError::Invalid("/request/format"));
        }
        if result.get("format").and_then(Value::as_str) != Some(WireFormat::PlannerResult.as_str())
        {
            return Err(PlannerResultPairError::Invalid("/result/format"));
        }
        validate_result_shape(&request, &result, exec)?;
        validate_guarantee_links(&request, &result)?;
        // Reject values that cannot participate in the FR-259 canonical
        // identity comparison at the boundary where the pair is admitted.
        encode_value(&request)?;
        Ok(Self { request, result })
    }
}

#[implements("FR-530-AC-15", "FR-530-AC-16", "FSpec-FR-492-AC-20")]
fn validate_result_shape(
    request: &Value,
    result: &Value,
    exec: &Exec<'_>,
) -> Result<(), PlannerResultPairError> {
    let result_request = result
        .get("request")
        .filter(|request| request.is_object())
        .ok_or(PlannerResultPairError::Invalid("/result/request"))?;
    if encode_value(request)? != encode_value(result_request)? {
        return Err(PlannerResultPairError::Invalid("/result/request"));
    }
    let request_item = object(
        request
            .get("item")
            .ok_or(PlannerResultPairError::Invalid("/request/item"))?,
        "/request/item",
    )?;
    exact_members(request_item, &["role", "node"], "/request/item")?;
    if !request_item.get("role").is_some_and(Value::is_string)
        || !request_item.get("node").is_some_and(Value::is_object)
        || !request.get("package").is_some_and(Value::is_string)
    {
        return Err(PlannerResultPairError::Invalid("/request/item"));
    }
    if request_item.get("role").and_then(Value::as_str) == Some("composition")
        && !result.get("discharge").is_some_and(Value::is_object)
    {
        return Err(PlannerResultPairError::Invalid("/result/discharge"));
    }
    let request_slots = request
        .get("slots")
        .and_then(Value::as_array)
        .ok_or(PlannerResultPairError::Invalid("/request/slots"))?;
    let result_item = object(
        result
            .get("item")
            .ok_or(PlannerResultPairError::Invalid("/result/item"))?,
        "/result/item",
    )?;
    exact_members(result_item, &["role", "node"], "/result/item")?;
    if result.get("item") != request.get("item") {
        return Err(PlannerResultPairError::Invalid("/result/item"));
    }
    let value = result
        .get("value")
        .and_then(Value::as_str)
        .ok_or(PlannerResultPairError::Invalid("/result/value"))?;
    let basis = result
        .get("basis")
        .and_then(Value::as_str)
        .ok_or(PlannerResultPairError::Invalid("/result/basis"))?;
    let expected_basis = match value {
        "proved" => "decisive-witness",
        "inconclusive" => "unsettled",
        "unsupported" | "incomplete" => "unavailable",
        "refuted" => "decisive-counterexample",
        _ => return Err(PlannerResultPairError::Invalid("/result/value")),
    };
    if basis != expected_basis {
        return Err(PlannerResultPairError::Invalid("/result"));
    }
    validate_outcome_shape(result, value, exec)?;
    let result_slots = result
        .get("slots")
        .and_then(Value::as_array)
        .ok_or(PlannerResultPairError::Invalid("/result/slots"))?;
    if (value != "incomplete" && result_slots.len() != request_slots.len())
        || result_slots.len() > request_slots.len()
    {
        return Err(PlannerResultPairError::Invalid("/result/slots"));
    }
    for (index, result_slot) in result_slots.iter().enumerate() {
        let result_slot = object(result_slot, "/result/slots")?;
        if result_slot.get("slot").and_then(Value::as_u64) != u64::try_from(index).ok() {
            return Err(PlannerResultPairError::Invalid("/result/slots"));
        }
        let slot_value = result_slot
            .get("value")
            .and_then(Value::as_str)
            .ok_or(PlannerResultPairError::Invalid("/result/slots"))?;
        if !is_slot_value(slot_value) {
            return Err(PlannerResultPairError::Invalid("/result/slots"));
        }
    }
    Ok(())
}

#[implements("FR-530-AC-16")]
fn validate_outcome_shape(
    result: &Value,
    value: &str,
    exec: &Exec<'_>,
) -> Result<(), PlannerResultPairError> {
    let has = |member: &str| result.get(member).is_some();
    for member in ["cause", "diagnostic", "mismatch"] {
        if has(member) && !result.get(member).is_some_and(Value::is_object) {
            return Err(PlannerResultPairError::Invalid(match member {
                "cause" => "/result/cause",
                "diagnostic" => "/result/diagnostic",
                _ => "/result/mismatch",
            }));
        }
    }
    let certification_is_valid = result.get("certification").is_none_or(|certification| {
        matches!(
            certification.as_str(),
            Some("certified" | "uncertified" | "trusted")
        )
    });
    if !certification_is_valid {
        return Err(PlannerResultPairError::Invalid("/result/certification"));
    }
    if let Some(cause) = result.get("cause") {
        if !validate_outcome_payload(value, "cause", cause, exec)? {
            return Err(PlannerResultPairError::Invalid("/result/cause"));
        }
    }
    if let Some(diagnostic) = result.get("diagnostic") {
        if !validate_outcome_payload(value, "diagnostic", diagnostic, exec)? {
            return Err(PlannerResultPairError::Invalid("/result/diagnostic"));
        }
    }
    // FSpec FR-492 "Planner result": a `refuted` composition carries either
    // the declared interface `mismatch` or the deciding component
    // refutation's `counterexamples` entry, never both.
    if value == "refuted" && !has("counterexamples") {
        validate_mismatch(
            result
                .get("mismatch")
                .ok_or(PlannerResultPairError::Invalid("/result/mismatch"))?,
        )?;
    }
    if has("counterexamples")
        && (value != "refuted"
            || has("mismatch")
            || !result.get("counterexamples").is_some_and(Value::is_object))
    {
        return Err(PlannerResultPairError::Invalid("/result/counterexamples"));
    }
    if value != "proved" && (has("certification") || has("conclusion")) {
        return Err(PlannerResultPairError::Invalid("/result"));
    }
    let valid = match value {
        "proved" => !has("cause") && !has("diagnostic") && !has("mismatch"),
        "refuted" => !has("cause") && !has("diagnostic"),
        "incomplete" => has("cause") && !has("diagnostic") && !has("mismatch"),
        "unsupported" => (has("cause") ^ has("diagnostic")) && !has("mismatch"),
        "inconclusive" => has("cause") && !has("diagnostic") && !has("mismatch"),
        _ => false,
    };
    if !valid {
        return Err(PlannerResultPairError::Invalid("/result"));
    }
    Ok(())
}

fn is_slot_value(value: &str) -> bool {
    serde_json::from_value::<ItemLabel>(Value::String(value.to_owned()))
        .ok()
        .is_some_and(|label| SlotValue::Label(label).as_str() == value)
        || [
            SlotValue::Supplied,
            SlotValue::Absent,
            SlotValue::Assumption,
        ]
        .into_iter()
        .any(|slot_value| slot_value.as_str() == value)
}

fn validate_outcome_payload(
    outcome: &str,
    member: &str,
    payload: &Value,
    exec: &Exec<'_>,
) -> Result<bool, PlannerResultPairError> {
    if member == "cause" {
        if let Some("premise-unproved" | "transfer-not-preserving" | "proof-not-certified") =
            payload.get("type").and_then(Value::as_str)
        {
            return Ok(validate_planner_only_cause(outcome, payload));
        }
        // The planner's own search bound is no model-check limit, which is
        // all the shared result-entry reader admits.
        if payload.get("setting").and_then(Value::as_str) == Some("planner.max_steps") {
            return Ok(validate_planner_only_cause(outcome, payload));
        }
    }
    let mut entry = serde_json::json!({
        "backend": "qsl-planner",
        "kind": "composition",
        "request_index": 0,
        "result": outcome,
    });
    let Some(object) = entry.as_object_mut() else {
        return Ok(false);
    };
    let _previous = object.insert(member.to_owned(), payload.clone());
    let read = read_result_entry(&entry, 0, ProviderParty::FirstParty, exec)
        .map_err(|stop| RequestRefusal::stopped(stop, None))?;
    Ok(read.is_ok())
}

fn validate_planner_only_cause(outcome: &str, cause: &Value) -> bool {
    let Some(cause_type) = cause.get("type").and_then(Value::as_str) else {
        return false;
    };
    match (outcome, cause_type) {
        ("incomplete", "limit-reached") => {
            let Some(members) = cause.as_object() else {
                return false;
            };
            exact_members(
                members,
                &["type", "limit", "value", "setting"],
                "/result/cause",
            )
            .is_ok()
                && cause.get("limit").and_then(Value::as_str) == Some("max_steps")
                && cause.get("value").is_some_and(Value::is_u64)
                && cause.get("setting").and_then(Value::as_str) == Some("planner.max_steps")
        }
        ("inconclusive", "premise-unproved") => {
            let Some(members) = cause.as_object() else {
                return false;
            };
            exact_members(members, &["type", "premise", "result"], "/result/cause").is_ok()
                && cause.get("premise").is_some_and(Value::is_u64)
                && cause
                    .get("result")
                    .and_then(Value::as_str)
                    .is_some_and(|value| {
                        value == "absent"
                            || value == "assumption"
                            || serde_json::from_value::<ItemLabel>(Value::String(value.to_owned()))
                                .is_ok()
                    })
        }
        ("inconclusive", "transfer-not-preserving") => {
            let Some(reason) = cause.get("reason").and_then(Value::as_str) else {
                return false;
            };
            let Some(members) = cause.as_object() else {
                return false;
            };
            match reason {
                "fragment" => {
                    exact_members(members, &["type", "reason", "operator"], "/result/cause").is_ok()
                        && cause
                            .get("operator")
                            .and_then(Value::as_str)
                            .is_some_and(|operator| !operator.is_empty())
                }
                "fairness" => {
                    let Some(constraint) = cause.get("constraint") else {
                        return false;
                    };
                    let Some(constraint) = constraint.as_object() else {
                        return false;
                    };
                    exact_members(members, &["type", "reason", "constraint"], "/result/cause")
                        .is_ok()
                        && exact_members(
                            constraint,
                            &["kind", "granularity", "operation"],
                            "/result/cause/constraint",
                        )
                        .is_ok()
                        && matches!(
                            constraint.get("kind").and_then(Value::as_str),
                            Some("weak" | "strong")
                        )
                        && matches!(
                            constraint.get("granularity").and_then(Value::as_str),
                            Some("whole" | "each")
                        )
                        && constraint
                            .get("operation")
                            .is_some_and(valid_fairness_operation)
                }
                "stutter-closure" => {
                    exact_members(members, &["type", "reason"], "/result/cause").is_ok()
                }
                _ => false,
            }
        }
        ("inconclusive", "proof-not-certified") => {
            let Some(members) = cause.as_object() else {
                return false;
            };
            (if cause.get("basis").is_some() {
                exact_members(
                    members,
                    &["type", "basis", "certification"],
                    "/result/cause",
                )
            } else {
                exact_members(members, &["type", "certification"], "/result/cause")
            })
            .is_ok()
                && cause.get("basis").is_none_or(valid_proof_basis)
                && cause
                    .get("certification")
                    .and_then(Value::as_str)
                    .is_some_and(|certification| matches!(certification, "uncertified" | "trusted"))
        }
        _ => false,
    }
}

fn valid_fairness_operation(operation: &Value) -> bool {
    let Some(operation) = operation.as_object() else {
        return false;
    };
    exact_members(
        operation,
        &["declaring_type", "name"],
        "/result/cause/constraint/operation",
    )
    .is_ok()
        && operation
            .get("name")
            .and_then(Value::as_str)
            .is_some_and(|name| !name.is_empty())
        && operation
            .get("declaring_type")
            .is_some_and(valid_effective_type)
}

fn valid_effective_type(identity: &Value) -> bool {
    let Some(identity) = identity.as_object() else {
        return false;
    };
    exact_members(
        identity,
        &["original", "owner_effective_type"],
        "/result/cause/constraint/operation/declaring_type",
    )
    .is_ok()
        && identity.get("original").is_some_and(|original| {
            let Some(original) = original.as_object() else {
                return false;
            };
            exact_members(
                original,
                &["package", "node"],
                "/result/cause/constraint/operation/declaring_type/original",
            )
            .is_ok()
                && original
                    .get("package")
                    .and_then(Value::as_str)
                    .is_some_and(|value| !value.is_empty())
                && original
                    .get("node")
                    .and_then(Value::as_str)
                    .is_some_and(|value| !value.is_empty())
        })
        && identity
            .get("owner_effective_type")
            .is_some_and(|owner| owner.is_null() || valid_effective_type(owner))
}

#[implements("FR-530-AC-18")]
fn valid_proof_basis(basis: &Value) -> bool {
    if let Some(admitted) = super::json::plugin_basis_admits(basis) {
        return admitted;
    }
    let Some(basis) = basis.as_object() else {
        return false;
    };
    match basis.get("type").and_then(Value::as_str) {
        Some("bounded-proof") => {
            exact_members(basis, &["type", "checks"], "/result/cause/basis").is_ok()
                && basis
                    .get("checks")
                    .and_then(Value::as_u64)
                    .is_some_and(|checks| u32::try_from(checks).is_ok())
        }
        Some("zone-certified") => exact_members(basis, &["type"], "/result/cause/basis").is_ok(),
        Some("closed-form") => {
            exact_members(basis, &["type", "analysis"], "/result/cause/basis").is_ok()
                && matches!(
                    basis.get("analysis").and_then(Value::as_str),
                    Some("fixed-priority" | "edf" | "amc-rtb")
                )
        }
        Some("witnessed") => {
            exact_members(basis, &["type", "sources"], "/result/cause/basis").is_ok()
                && basis
                    .get("sources")
                    .and_then(Value::as_array)
                    .is_some_and(|sources| {
                        sources.iter().all(|source| {
                            match serde_json::from_value::<
                                fsl_replay_base::model_check::state_graph::WitnessSourceWire,
                            >(source.clone())
                            {
                                Ok(
                                    fsl_replay_base::model_check::state_graph::WitnessSourceWire::Unrolled {
                                        depth,
                                    },
                                ) => canonical_u64_text(&depth),
                                Ok(
                                    fsl_replay_base::model_check::state_graph::WitnessSourceWire::Sampled {
                                        seed,
                                        trace_index,
                                    },
                                ) => canonical_u64_text(&seed) && canonical_u64_text(&trace_index),
                                Ok(
                                    fsl_replay_base::model_check::state_graph::WitnessSourceWire::Explored,
                                ) => true,
                                Err(_) => false,
                            }
                        })
                    })
        }
        Some("reduced") => {
            exact_members(basis, &["type", "reductions"], "/result/cause/basis").is_ok()
                && basis
                    .get("reductions")
                    .and_then(Value::as_array)
                    .is_some_and(|reductions| reductions.iter().all(valid_applied_reduction))
        }
        Some("exact-value") => {
            exact_members(
                basis,
                &["type", "value", "entries", "reductions"],
                "/result/cause/basis",
            )
            .is_ok()
                && basis.get("value").is_some_and(valid_exact_rational)
                && basis
                    .get("entries")
                    .and_then(Value::as_array)
                    .is_some_and(|entries| entries.iter().all(valid_exact_entry))
                && basis
                    .get("reductions")
                    .and_then(Value::as_array)
                    .is_some_and(|reductions| reductions.iter().all(valid_applied_reduction))
        }
        Some("value-bounds") => {
            exact_members(
                basis,
                &[
                    "type",
                    "lower",
                    "upper",
                    "method",
                    "exploration",
                    "entries",
                    "reductions",
                ],
                "/result/cause/basis",
            )
            .is_ok()
                && basis.get("lower").is_some_and(valid_exact_rational)
                && basis.get("upper").is_some_and(valid_exact_bound)
                && basis.get("method").is_some_and(valid_bounds_method)
                && matches!(
                    basis.get("exploration").and_then(Value::as_str),
                    Some("complete" | "partial")
                )
                && basis
                    .get("entries")
                    .and_then(Value::as_array)
                    .is_some_and(|entries| entries.iter().all(valid_exact_entry))
                && basis
                    .get("reductions")
                    .and_then(Value::as_array)
                    .is_some_and(|reductions| reductions.iter().all(valid_applied_reduction))
        }
        _ => false,
    }
}

fn valid_exact_rational(value: &Value) -> bool {
    let Some(value) = value.as_object() else {
        return false;
    };
    if exact_members(value, &["numerator", "denominator"], "/result/cause/basis").is_err() {
        return false;
    }
    let Some(numerator_text) = value.get("numerator").and_then(Value::as_str) else {
        return false;
    };
    let Some(denominator_text) = value.get("denominator").and_then(Value::as_str) else {
        return false;
    };
    // Read under the fixed wire limits every context-free reader shares; a
    // value those limits cannot hold is not a valid stored member.
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    let canonical = || -> Result<bool, filament_exact::Stop> {
        let numerator = filament_exact::Integer::parse_canonical(numerator_text, bounds, storage)?;
        let denominator =
            filament_exact::Integer::parse_canonical(denominator_text, bounds, storage)?;
        let rational =
            filament_exact::Rational::from_parts(&numerator, &denominator, bounds, storage)?;
        Ok(rational
            .numerator()
            .to_decimal_text(bounds, storage)?
            .as_str()
            == numerator_text
            && rational
                .denominator()
                .to_decimal_text(bounds, storage)?
                .as_str()
                == denominator_text)
    };
    canonical().unwrap_or(false)
}

fn valid_exact_bound(value: &Value) -> bool {
    value.as_str() == Some("infinity") || valid_exact_rational(value)
}

fn valid_bounds_method(value: &Value) -> bool {
    let Some(method) = value.as_object() else {
        return false;
    };
    match method.get("type").and_then(Value::as_str) {
        Some("backward-induction") => {
            exact_members(
                method,
                &["type", "precision_bits"],
                "/result/cause/basis/method",
            )
            .is_ok()
                && method
                    .get("precision_bits")
                    .and_then(Value::as_u64)
                    .is_some_and(|bits| u32::try_from(bits).is_ok())
        }
        Some("interval-iteration") => {
            exact_members(
                method,
                &["type", "precision_bits", "sweeps"],
                "/result/cause/basis/method",
            )
            .is_ok()
                && method
                    .get("precision_bits")
                    .and_then(Value::as_u64)
                    .is_some_and(|bits| u32::try_from(bits).is_ok())
                && method.get("sweeps").and_then(Value::as_u64).is_some()
        }
        _ => false,
    }
}

#[implements("FR-530-AC-18")]
fn valid_exact_entry(value: &Value) -> bool {
    let Some(entry) = value.as_object() else {
        return false;
    };
    exact_members(
        entry,
        &["initial", "binding", "instance", "value", "extremum"],
        "/result/cause/basis/entries",
    )
    .is_ok()
        && entry
            .get("initial")
            .and_then(Value::as_u64)
            .is_some_and(|initial| u32::try_from(initial).is_ok())
        && ["binding", "instance"].iter().all(|member| {
            entry
                .get(*member)
                .is_some_and(|value| value.is_null() || valid_object_reference(value))
        })
        && entry.get("value").is_some_and(valid_exact_or_bounds)
        && entry.get("extremum").is_some_and(|extremum| {
            extremum.is_null() || matches!(extremum.as_str(), Some("min" | "max"))
        })
}

#[implements("FR-530-AC-18")]
fn valid_object_reference(value: &Value) -> bool {
    let Some(reference) = value.as_object() else {
        return false;
    };
    exact_members(
        reference,
        &["type", "universe", "object_type", "identity"],
        "/result/cause/basis/entries/reference",
    )
    .is_ok()
        && reference.get("type").and_then(Value::as_str) == Some("reference")
        && reference.get("universe").is_some_and(valid_node_key)
        && reference
            .get("object_type")
            .is_some_and(valid_effective_type)
        && reference
            .get("identity")
            .and_then(Value::as_str)
            .is_some_and(valid_utf8_hex_identity)
}

/// Whether `value` reads as a structural node key under the fixed wire
/// limits every context-free reader shares; a key those limits cannot hold
/// is not a valid stored member.
#[implements("FR-530-AC-18")]
fn valid_node_key(value: &Value) -> bool {
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    fsl_foundation::node_wire::node_key_from_json(value, bounds, storage).is_ok()
}

#[implements("FR-530-AC-18")]
fn valid_utf8_hex_identity(identity: &str) -> bool {
    let (pairs, remainder) = identity.as_bytes().as_chunks::<2>();
    if identity.is_empty() || !remainder.is_empty() {
        return false;
    }
    let mut decoded = Vec::new();
    if decoded.try_reserve_exact(pairs.len()).is_err() {
        return false;
    }
    for &[high_byte, low_byte] in pairs {
        let (Some(high), Some(low)) = (hex_nibble(high_byte), hex_nibble(low_byte)) else {
            return false;
        };
        let Some(value) = high
            .checked_mul(16)
            .and_then(|value| value.checked_add(low))
        else {
            return false;
        };
        decoded.push(value);
    }
    std::str::from_utf8(&decoded).is_ok()
}

fn hex_nibble(byte: u8) -> Option<u8> {
    match byte {
        b'0'..=b'9' => byte.checked_sub(b'0'),
        b'a'..=b'f' => byte
            .checked_sub(b'a')
            .and_then(|offset| offset.checked_add(10)),
        _ => None,
    }
}

fn canonical_u64_text(value: &str) -> bool {
    value
        .parse::<u64>()
        .is_ok_and(|number| number.to_string() == value)
}

fn valid_exact_or_bounds(value: &Value) -> bool {
    let Some(value) = value.as_object() else {
        return false;
    };
    match value.get("type").and_then(Value::as_str) {
        Some("exact") => {
            exact_members(
                value,
                &["type", "value"],
                "/result/cause/basis/entries/value",
            )
            .is_ok()
                && value.get("value").is_some_and(valid_exact_rational)
        }
        Some("bounds") => {
            exact_members(
                value,
                &["type", "lower", "upper"],
                "/result/cause/basis/entries/value",
            )
            .is_ok()
                && value.get("lower").is_some_and(valid_exact_rational)
                && value.get("upper").is_some_and(valid_exact_bound)
        }
        _ => false,
    }
}

#[implements("FR-530-AC-18")]
fn valid_applied_reduction(value: &Value) -> bool {
    let Some(reduction) = value.as_object() else {
        return false;
    };
    match reduction.get("type").and_then(Value::as_str) {
        Some("symmetry") => {
            exact_members(
                reduction,
                &["type", "groups", "orbit", "stabiliser"],
                "/result/cause/basis/reductions",
            )
            .is_ok()
                && reduction
                    .get("groups")
                    .and_then(Value::as_array)
                    .is_some_and(|groups| groups.iter().all(valid_symmetry_class))
                && reduction
                    .get("orbit")
                    .and_then(Value::as_array)
                    .is_some_and(|orbit| orbit.iter().all(Value::is_string))
                && reduction
                    .get("stabiliser")
                    .and_then(Value::as_array)
                    .is_some_and(|classes| classes.iter().all(valid_symmetry_class))
        }
        Some("partial-order") => {
            exact_members(
                reduction,
                &["type", "proviso"],
                "/result/cause/basis/reductions",
            )
            .is_ok()
                && reduction.get("proviso").and_then(Value::as_str) == Some("breadth-first-revisit")
        }
        Some("copy-swap") => {
            exact_members(
                reduction,
                &["type", "classes"],
                "/result/cause/basis/reductions",
            )
            .is_ok()
                && reduction
                    .get("classes")
                    .and_then(Value::as_array)
                    .is_some_and(|classes| {
                        classes.iter().all(|class| {
                            class
                                .as_array()
                                .is_some_and(|members| members.iter().all(Value::is_string))
                        })
                    })
        }
        _ => false,
    }
}

#[implements("FR-530-AC-18")]
fn valid_symmetry_class(value: &Value) -> bool {
    let Some(class) = value.as_object() else {
        return false;
    };
    exact_members(
        class,
        &["population", "keys"],
        "/result/cause/basis/reductions/symmetry",
    )
    .is_ok()
        && class
            .get("population")
            .and_then(Value::as_str)
            .is_some_and(|population| !population.is_empty())
        && class
            .get("keys")
            .and_then(Value::as_array)
            .is_some_and(|keys| {
                keys.len() >= 2
                    && keys
                        .iter()
                        .all(|key| key.as_str().is_some_and(|key| !key.is_empty()))
                    && keys.windows(2).all(|pair| match pair {
                        [left, right] => left
                            .as_str()
                            .zip(right.as_str())
                            .is_some_and(|(left, right)| left < right),
                        _ => false,
                    })
            })
}

#[implements("FR-530-AC-16")]
fn validate_mismatch(mismatch: &Value) -> Result<(), PlannerResultPairError> {
    let mismatch = object(mismatch, "/result/mismatch")?;
    exact_members(
        mismatch,
        &["component", "interface", "premise", "reason"],
        "/result/mismatch",
    )?;
    if !mismatch
        .get("component")
        .and_then(Value::as_str)
        .is_some_and(|component| !component.is_empty())
        || !mismatch.get("interface").is_some_and(valid_node_key)
        || !mismatch.get("premise").is_some_and(Value::is_u64)
        || !matches!(
            mismatch.get("reason").and_then(Value::as_str),
            Some("absent" | "weaker")
        )
    {
        return Err(PlannerResultPairError::Invalid("/result/mismatch"));
    }
    Ok(())
}

#[implements("FR-530-AC-16", "FSpec-FR-492-AC-21")]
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
    let guarantees = match request.get("guarantees") {
        None => &[][..],
        Some(Value::Array(entries)) => entries.as_slice(),
        Some(_) => return Err(PlannerResultPairError::Invalid("/request/guarantees")),
    };
    let slots = request
        .get("slots")
        .and_then(Value::as_array)
        .ok_or(PlannerResultPairError::Invalid("/request/slots"))?;
    let mut seen_result_slots = BTreeSet::new();
    let emitted_slots = result
        .get("slots")
        .and_then(Value::as_array)
        .ok_or(PlannerResultPairError::Invalid("/result/slots"))?
        .iter()
        .filter_map(|entry| entry.get("slot").and_then(Value::as_u64))
        .collect::<BTreeSet<_>>();
    for entry in result_entries {
        let pointer = "/result/discharge/discharges";
        let entry = object(entry, pointer)?;
        let slot = entry
            .get("slot")
            .and_then(Value::as_u64)
            .ok_or(PlannerResultPairError::Invalid(pointer))?;
        if !seen_result_slots.insert(slot) || !emitted_slots.contains(&slot) {
            return Err(PlannerResultPairError::Invalid(pointer));
        }
        let Some(by) = entry.get("by") else {
            return Err(PlannerResultPairError::Invalid(pointer));
        };
        let by = object(by, pointer)?;
        if let Some(guarantee) = by.get("guarantee") {
            // AG-1 names the peer slot whose own result the entry is.
            if by.contains_key("slot") {
                exact_members(by, &["guarantee", "slot"], pointer)?;
            } else {
                exact_members(by, &["guarantee"], pointer)?;
            }
            let guarantee = guarantee
                .as_u64()
                .and_then(|value| usize::try_from(value).ok())
                .ok_or(PlannerResultPairError::Invalid(pointer))?;
            let slot_index =
                usize::try_from(slot).map_err(|_| PlannerResultPairError::Invalid(pointer))?;
            let Some(request_slot) = slots.get(slot_index) else {
                return Err(PlannerResultPairError::Invalid(pointer));
            };
            let request_role = request_slot.get("role").and_then(Value::as_str);
            if guarantees.get(guarantee).is_none()
                || !matches!(request_role, Some("rely" | "liveness-dependency"))
                || entry.get("role").and_then(Value::as_str) != request_role
            {
                return Err(PlannerResultPairError::Invalid(pointer));
            }
        }
    }
    // A proved rely or liveness-dependency slot was discharged by a row.
    for slot in result_slots(result)? {
        let proved = slot.get("value").and_then(Value::as_str) == Some("proved");
        let index = slot.get("slot").and_then(Value::as_u64);
        let role = index
            .and_then(|index| usize::try_from(index).ok())
            .and_then(|index| slots.get(index))
            .and_then(|request_slot| request_slot.get("role"))
            .and_then(Value::as_str);
        if proved
            && matches!(role, Some("rely" | "liveness-dependency"))
            && !index.is_some_and(|index| seen_result_slots.contains(&index))
        {
            return Err(PlannerResultPairError::Invalid(
                "/result/discharge/discharges",
            ));
        }
    }
    Ok(())
}

fn result_slots(result: &Value) -> Result<&[Value], PlannerResultPairError> {
    result
        .get("slots")
        .and_then(Value::as_array)
        .map(Vec::as_slice)
        .ok_or(PlannerResultPairError::Invalid("/result/slots"))
}

#[implements("FR-530-AC-16", "FSpec-FR-492-AC-21")]
fn validate_selected_guarantee_links(
    request: &SettlementRequest,
    result: &Value,
) -> Result<(), PlannerResultPairError> {
    let Some(discharge) = result.get("discharge") else {
        return Ok(());
    };
    let entries = discharge
        .get("discharges")
        .and_then(Value::as_array)
        .ok_or(PlannerResultPairError::Invalid(
            "/result/discharge/discharges",
        ))?;
    for entry in entries {
        let Some(guarantee) = entry
            .get("by")
            .and_then(|by| by.get("guarantee"))
            .and_then(Value::as_u64)
        else {
            continue;
        };
        let slot = entry
            .get("slot")
            .and_then(Value::as_u64)
            .and_then(|value| usize::try_from(value).ok())
            .ok_or(PlannerResultPairError::Invalid(
                "/result/discharge/discharges/slot",
            ))?;
        let selected = super::compose::selected_guarantee(request, slot)?;
        if selected.and_then(|index| u64::try_from(index).ok()) != Some(guarantee) {
            return Err(PlannerResultPairError::Invalid(
                "/result/discharge/discharges/by/guarantee",
            ));
        }
    }
    // The other direction, over the emitted slots only: a slot the planner's
    // discharge rule selects a pool entry for carries a row naming it.
    for emitted in result_slots(result)? {
        let Some(slot) = emitted
            .get("slot")
            .and_then(Value::as_u64)
            .and_then(|value| usize::try_from(value).ok())
        else {
            continue;
        };
        let Some(selected) = super::compose::selected_guarantee(request, slot)? else {
            continue;
        };
        let named = entries.iter().any(|entry| {
            entry.get("slot").and_then(Value::as_u64) == u64::try_from(slot).ok()
                && entry
                    .get("by")
                    .and_then(|by| by.get("guarantee"))
                    .and_then(Value::as_u64)
                    == u64::try_from(selected).ok()
        });
        if !named {
            return Err(PlannerResultPairError::Invalid(
                "/result/discharge/discharges",
            ));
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
