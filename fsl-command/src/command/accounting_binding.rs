// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed accounting identity validation for the versioned native requests.

use fsl_foundation::wire_format::WireFormat;
use serde::Deserialize;
use serde_json::{value::RawValue, Value};

use super::{Result, RunCause};

const IDENTITY: &str = "filament.value.accounting/v2";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
/// Request binding refusal before execution admission.
pub enum AccountingRequestRefusal {
    /// The fixed identity or request shape is malformed.
    Malformed,
    /// The execution route has not joined the accounting scheduler cohort.
    Unsupported,
}

impl AccountingRequestRefusal {
    pub(super) fn cause(self) -> &'static str {
        match self {
            Self::Malformed => "malformed-accounting-binding",
            Self::Unsupported => "unsupported-requested-capability",
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct RequestEnvelope<'a> {
    format: String,
    #[serde(rename = "accounting_policy")]
    _accounting_policy: String,
    #[serde(borrow)]
    request: &'a RawValue,
}

pub(super) struct BoundEnvelope<'a> {
    pub format: String,
    pub request: &'a RawValue,
}

pub(super) fn format(bytes: &[u8]) -> Option<WireFormat> {
    #[derive(Deserialize)]
    struct Header {
        format: String,
    }
    serde_json::from_slice::<Header>(bytes)
        .ok()
        .and_then(|header| WireFormat::from_label(&header.format))
}

pub(super) fn malformed(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::AccountingRequest {
        kind: super::AccountingRequestRefusal::Malformed,
        member: member.to_owned(),
        reason: reason.into(),
    }
}

/// Reject a well-formed request whose execution route has not joined the
/// accounting cohort yet. This is a route capability refusal, not a policy
/// negotiation result.
pub(super) fn unsupported_route(reason: &'static str) -> RunCause {
    RunCause::AccountingRequest {
        kind: super::AccountingRequestRefusal::Unsupported,
        member: "/format".to_owned(),
        reason: reason.to_owned(),
    }
}

pub(super) fn refuse_unimplemented(
    bytes: &[u8],
    expected: WireFormat,
    caller_work: bool,
    reason: &'static str,
) -> Result<()> {
    if format(bytes) == Some(expected) {
        let envelope = read(bytes)?;
        if expected == WireFormat::ReplayRequest {
            crate::replay_request::validate(envelope.request.get().as_bytes()).map_err(
                |defect| malformed(&format!("/request{}", defect.pointer()), defect.message()),
            )?;
        }
        explicit_work(envelope.request, expected, caller_work)?;
        return Err(unsupported_route(reason));
    }
    Ok(())
}

/// Read the single in-place version of a request carrier and validate its
/// fixed accounting identity before any associated input is examined.
pub(super) fn read(bytes: &[u8]) -> Result<BoundEnvelope<'_>> {
    let value = fsl_foundation::unique_json::read(bytes)
        .map_err(|error| malformed("", error.to_string()))?;
    let identity = value
        .get("accounting_policy")
        .and_then(Value::as_str)
        .ok_or_else(|| malformed("/accounting_policy", "expected a required string"))?;
    if identity != IDENTITY {
        return Err(malformed(
            "/accounting_policy",
            format!("expected fixed identity {IDENTITY}, found {identity:?}"),
        ));
    }
    let envelope: RequestEnvelope<'_> =
        serde_json::from_slice(bytes).map_err(|error| malformed("", error.to_string()))?;
    if WireFormat::from_label(&envelope.format).is_none() {
        return Err(malformed("/format", "unknown native request format"));
    }
    Ok(BoundEnvelope {
        format: envelope.format,
        request: envelope.request,
    })
}

/// Validate a retained frame's fixed identity copies before reconstructing
/// its nested replay request.
pub fn validate_request_accounting_binding(bytes: &[u8]) -> std::result::Result<(), RunCause> {
    let value = fsl_foundation::unique_json::read(bytes)
        .map_err(|error| malformed("", error.to_string()))?;
    let format = value
        .get("format")
        .and_then(Value::as_str)
        .unwrap_or_default();
    if format == WireFormat::FrameReplayRequest.as_str() {
        for member in [
            "/accounting_policy",
            "/request/accounting_policy",
            "/envelope/accounting_policy",
        ] {
            let identity = value
                .pointer(member)
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    malformed(member, "expected a required fixed accounting identity")
                })?;
            if identity != IDENTITY {
                return Err(malformed(
                    member,
                    format!("expected fixed identity {IDENTITY}"),
                ));
            }
        }
        return Ok(());
    }
    let envelope = read(bytes)?;
    if !matches!(
        WireFormat::from_label(&envelope.format),
        Some(
            WireFormat::RunRequest
                | WireFormat::AnalyzeRequest
                | WireFormat::ProveRequest
                | WireFormat::GenerateRequest
                | WireFormat::CompileRequest
                | WireFormat::MonitorRequest
                | WireFormat::ReplayRequest
        )
    ) {
        return Err(malformed("/format", "unknown native request format"));
    }
    Ok(())
}

pub(super) fn explicit_work(request: &RawValue, format: WireFormat, caller: bool) -> Result<()> {
    let value = fsl_foundation::unique_json::read(request.get().as_bytes())
        .map_err(|error| malformed("/request", error.to_string()))?;
    let field = match format {
        WireFormat::RunRequest => ["call", "clause", "synthesis"]
            .into_iter()
            .find(|name| value.get(name).is_some())
            .map(|name| format!("/{name}/accounting/work_units")),
        WireFormat::AnalyzeRequest | WireFormat::ProveRequest => {
            Some("/limits/accounting/work_units".to_owned())
        }
        WireFormat::GenerateRequest => Some("/limits/accounting/work_units".to_owned()),
        WireFormat::ReplayRequest => Some("/accounting_limits/work_units".to_owned()),
        _ => None,
    };
    let Some(field) = field else { return Ok(()) };
    let present = check_work_bound(&value, &field, format == WireFormat::ReplayRequest)?;
    let stage = format == WireFormat::ReplayRequest
        && check_work_bound(&value, "/stage_limits/accounting.work_units", true)?;
    if !(present || stage || caller) {
        return Err(malformed(
            &format!("/request{field}"),
            "accounting work_units must be explicit",
        ));
    }
    Ok(())
}

fn check_work_bound(value: &Value, field: &str, decimal: bool) -> Result<bool> {
    let (parent, name) = field.rsplit_once('/').expect("work bound has an owner");
    let Some(parent_value) = value.pointer(parent) else {
        return Ok(false);
    };
    let Some(members) = parent_value.as_object() else {
        return Err(malformed(
            &format!("/request{parent}"),
            "expected a work limit object",
        ));
    };
    let Some(bound) = members.get(name) else {
        return Ok(false);
    };
    let member = format!("/request{field}");
    if decimal {
        crate::replay_request::unsigned(bound, &member)
            .map_err(|defect| malformed(&member, defect.message()))?;
    } else if bound.as_u64().is_none() {
        return Err(malformed(
            &member,
            "expected a JSON integer from 0 to u64::MAX",
        ));
    }
    Ok(true)
}
