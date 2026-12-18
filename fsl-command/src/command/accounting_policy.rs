// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request envelope binding and explicit successor accounting selection.

use fsl_foundation::budget::AccountingPolicy;
use fsl_foundation::wire_format::WireFormat;
use serde::Deserialize;
use serde_json::{value::RawValue, Value};

use super::{wire, Result, RunCause};

const V1: &str = "filament.value.accounting/v1";
const V2: &str = "filament.value.accounting/v2";

/// The exact accounting binding that prevented a command from proceeding.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AccountingRequestRefusal {
    /// A declared member is missing, malformed, or internally contradictory.
    Malformed,
    /// The policy is not available at this entry.
    Unsupported,
    /// Two separately valid policy bindings disagree.
    Mismatch,
}

impl AccountingRequestRefusal {
    pub(super) fn cause(self) -> &'static str {
        match self {
            Self::Malformed => "malformed-accounting-binding",
            Self::Unsupported => "unsupported-accounting-policy",
            Self::Mismatch => "accounting-policy-mismatch",
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct SuccessorEnvelope<'a> {
    format: String,
    accounting_policy: String,
    #[serde(borrow)]
    request: &'a RawValue,
}

fn refused(
    kind: AccountingRequestRefusal,
    member: &str,
    reason: impl Into<String>,
    policy: Option<AccountingPolicy>,
) -> RunCause {
    RunCause::AccountingRequest {
        kind,
        member: member.to_owned(),
        reason: reason.into(),
        policy,
    }
}

pub(super) fn malformed(member: &str, reason: impl Into<String>) -> RunCause {
    refused(AccountingRequestRefusal::Malformed, member, reason, None)
}

pub(super) fn unsupported_route(reason: &'static str) -> RunCause {
    refused(
        AccountingRequestRefusal::Unsupported,
        "/accounting_policy",
        reason,
        Some(AccountingPolicy::V2),
    )
}

pub(super) fn refuse_unimplemented(
    bytes: &[u8],
    legacy_format: WireFormat,
    caller_work: bool,
    reason: &'static str,
) -> Result<()> {
    if format(bytes).and_then(WireFormat::legacy_request) == Some(legacy_format) {
        let envelope = read(bytes)?;
        explicit_work(envelope.request, legacy_format, caller_work)?;
        return Err(unsupported_route(reason));
    }
    Ok(())
}

pub(super) fn require_v2_identity(identity: &str, member: &str) -> Result<()> {
    match identity {
        V2 => Ok(()),
        V1 => Err(refused(
            AccountingRequestRefusal::Malformed,
            member,
            format!("a successor format requires {V2}, found {V1}"),
            None,
        )),
        "" => Err(malformed(member, "accounting identity must be nonempty")),
        other => Err(refused(
            AccountingRequestRefusal::Unsupported,
            member,
            format!("accounting identity {other:?} is unsupported; offered {V1}, {V2}"),
            None,
        )),
    }
}

pub(super) fn check_association(
    expected: AccountingPolicy,
    found: AccountingPolicy,
    member: &str,
) -> Result<()> {
    if expected != found {
        return Err(refused(
            AccountingRequestRefusal::Mismatch,
            member,
            format!(
                "{} does not match {}",
                found.identity(),
                expected.identity()
            ),
            Some(expected),
        ));
    }
    Ok(())
}

pub(super) struct BoundEnvelope<'a> {
    pub format: String,
    pub request: &'a RawValue,
    pub policy: AccountingPolicy,
}

pub(super) fn format(bytes: &[u8]) -> Option<WireFormat> {
    #[derive(Deserialize)]
    struct Header {
        format: String,
    }
    let header: Header = serde_json::from_slice(bytes).ok()?;
    WireFormat::from_label(&header.format)
}

pub(super) fn read(bytes: &[u8]) -> Result<BoundEnvelope<'_>> {
    if format(bytes).and_then(WireFormat::legacy_request).is_none() {
        let super::Object(envelope): super::Object<wire::Envelope<'_>> =
            serde_json::from_slice(bytes)?;
        return Ok(BoundEnvelope {
            format: envelope.format,
            request: envelope.request,
            policy: AccountingPolicy::V1,
        });
    }
    let checked = fsl_foundation::unique_json::read(bytes)
        .map_err(|error| malformed("", error.to_string()))?;
    let identity = checked
        .get("accounting_policy")
        .and_then(Value::as_str)
        .ok_or_else(|| malformed("/accounting_policy", "expected a required string"))?;
    let envelope: SuccessorEnvelope<'_> =
        serde_json::from_slice(bytes).map_err(|error| malformed("", error.to_string()))?;
    debug_assert_eq!(identity, envelope.accounting_policy);
    require_v2_identity(identity, "/accounting_policy")?;
    Ok(BoundEnvelope {
        format: envelope.format,
        request: envelope.request,
        policy: AccountingPolicy::V2,
    })
}

/// Resolve the policy from a closed native request document's discriminator.
///
/// # Errors
///
/// Refuses malformed bindings, unknown request formats and unsupported policies.
pub fn request_accounting_policy(bytes: &[u8]) -> std::result::Result<AccountingPolicy, RunCause> {
    if matches!(
        format(bytes),
        Some(WireFormat::FrameReplayRequest | WireFormat::FrameReplayRequestV2)
    ) {
        return frame_request_policy(bytes);
    }
    let envelope = read(bytes)?;
    let format = WireFormat::from_label(&envelope.format);
    if !matches!(
        format.map(|format| format.legacy_request().unwrap_or(format)),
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
    Ok(envelope.policy)
}

// The retained frame carrier's additional `envelope` member belongs to the
// Driver decoder. Keep policy selection independent of numeric run limits.
fn frame_request_policy(bytes: &[u8]) -> Result<AccountingPolicy> {
    let document = fsl_foundation::unique_json::read(bytes)
        .map_err(|error| malformed("", error.to_string()))?;
    let object = document
        .as_object()
        .ok_or_else(|| malformed("", "expected an object"))?;
    let successor = format(bytes) == Some(WireFormat::FrameReplayRequestV2);
    for member in object.keys() {
        if !matches!(member.as_str(), "format" | "request" | "envelope")
            && !(successor && member == "accounting_policy")
        {
            return Err(malformed(
                &format!("/{member}"),
                "unknown retained frame member",
            ));
        }
    }
    for member in ["request", "envelope"] {
        if !object.get(member).is_some_and(Value::is_object) {
            return Err(malformed(
                &format!("/{member}"),
                "expected a required object",
            ));
        }
    }
    if !successor {
        return Ok(AccountingPolicy::V1);
    }
    for member in [
        "/accounting_policy",
        "/request/accounting_policy",
        "/envelope/accounting_policy",
    ] {
        let identity = document
            .pointer(member)
            .and_then(Value::as_str)
            .ok_or_else(|| malformed(member, "expected a required string"))?;
        require_v2_identity(identity, member)?;
    }
    Ok(AccountingPolicy::V2)
}

pub(super) fn explicit_work(request: &RawValue, format: WireFormat, caller: bool) -> Result<()> {
    let value = fsl_foundation::unique_json::read(request.get().as_bytes())
        .map_err(|error| malformed("/request", error.to_string()))?;
    if caller {
        return Ok(());
    }
    let field = match format {
        WireFormat::RunRequest => ["call", "clause", "synthesis"]
            .into_iter()
            .find(|name| value.get(name).is_some())
            .map(|name| format!("/{name}/accounting/work_units")),
        WireFormat::AnalyzeRequest | WireFormat::ProveRequest | WireFormat::GenerateRequest => {
            Some("/limits/accounting/work_units".to_owned())
        }
        WireFormat::ReplayRequest
            if value
                .pointer("/stage_limits/accounting.work_units")
                .is_some() =>
        {
            Some("/stage_limits/accounting.work_units".to_owned())
        }
        WireFormat::ReplayRequest => Some("/accounting_limits/work_units".to_owned()),
        _ => None,
    };
    if let Some(field) = field {
        if value.pointer(&field).is_none() {
            return Err(malformed(
                &format!("/request{field}"),
                "successor accounting requires an explicit work_units bound",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FR-287-AC-15", "FR-862-AC-2")]
    #[test]
    fn accounting_policy_is_bound_by_the_closed_request_discriminator() {
        for (old, new) in [
            ("native-run/1", "native-run/2"),
            ("native-compile/1", "native-compile/2"),
            ("native-analyze/1", "native-analyze/2"),
            ("native-prove/1", "native-prove/2"),
            ("native-generate/1", "native-generate/2"),
            ("native-monitor/1", "native-monitor/2"),
            ("native-replay/1", "native-replay/2"),
        ] {
            let old_document = json!({"format": old, "request": {}});
            let new_document = json!({"format": new, "request": {}, "accounting_policy": V2});
            assert_eq!(
                request_accounting_policy(&old_document.to_string().into_bytes()).unwrap(),
                AccountingPolicy::V1,
            );
            assert_eq!(
                request_accounting_policy(&new_document.to_string().into_bytes()).unwrap(),
                AccountingPolicy::V2,
            );
            let invalid = json!({"format": old, "request": {}, "accounting_policy": V2});
            assert!(matches!(
                request_accounting_policy(&invalid.to_string().into_bytes()),
                Err(RunCause::Json(_)),
            ));
        }
    }

    #[trace("FR-287-AC-15")]
    #[test]
    fn accounting_policy_refuses_absent_unknown_and_conflicting_identities() {
        let missing = br#"{"format":"native-run/2","request":{}}"#;
        assert!(matches!(
            request_accounting_policy(missing),
            Err(RunCause::AccountingRequest {
                kind: AccountingRequestRefusal::Malformed, member, ..
            }) if member == "/accounting_policy"
        ));
        let unknown = br#"{"format":"native-run/2","request":{},"accounting_policy":"filament.value.accounting/v99"}"#;
        assert!(matches!(
            request_accounting_policy(unknown),
            Err(RunCause::AccountingRequest {
                kind: AccountingRequestRefusal::Unsupported, member, ..
            }) if member == "/accounting_policy"
        ));
        let duplicate = br#"{"format":"native-run/2","request":{},"accounting_policy":"filament.value.accounting/v2","accounting_policy":"filament.value.accounting/v2"}"#;
        assert!(matches!(
            request_accounting_policy(duplicate),
            Err(RunCause::AccountingRequest {
                kind: AccountingRequestRefusal::Malformed,
                ..
            })
        ));
        assert!(matches!(
            check_association(AccountingPolicy::V2, AccountingPolicy::V1, "--accounting-policy"),
            Err(RunCause::AccountingRequest {
                kind: AccountingRequestRefusal::Mismatch, member, ..
            }) if member == "--accounting-policy"
        ));
    }

    #[trace("FR-255-AC-8", "FR-862-AC-2")]
    #[test]
    fn accounting_policy_requires_explicit_work_and_counts_zero_as_present() {
        let call = |request: &str| {
            let request = RawValue::from_string(request.to_owned()).unwrap();
            explicit_work(&request, WireFormat::RunRequest, false)
        };
        assert!(matches!(
            call(r#"{"call": {"accounting": {}}}"#),
            Err(RunCause::AccountingRequest { member, .. })
                if member == "/request/call/accounting/work_units"
        ));
        call(r#"{"call": {"accounting": {"work_units": 0}}}"#).unwrap();
        let replay = RawValue::from_string(
            r#"{"accounting_limits": {}, "stage_limits": {"accounting.work_units": "0"}}"#
                .to_owned(),
        )
        .unwrap();
        explicit_work(&replay, WireFormat::ReplayRequest, false).unwrap();
    }

    #[trace("FSpec-FR-323-AC-54")]
    #[test]
    fn accounting_policy_is_checked_on_each_retained_frame_member() {
        let legacy = br#"{"format":"native-frame-replay/1","request":{},"envelope":{}}"#;
        assert_eq!(
            request_accounting_policy(legacy).unwrap(),
            AccountingPolicy::V1
        );
        let current = json!({
            "format": "native-frame-replay/2",
            "accounting_policy": V2,
            "request": {"accounting_policy": V2},
            "envelope": {"accounting_policy": V2}
        });
        assert_eq!(
            request_accounting_policy(current.to_string().as_bytes()).unwrap(),
            AccountingPolicy::V2,
        );
        let mut mixed = current;
        mixed["envelope"]["accounting_policy"] = json!(V1);
        assert!(matches!(
            request_accounting_policy(mixed.to_string().as_bytes()),
            Err(RunCause::AccountingRequest { member, .. })
                if member == "/envelope/accounting_policy"
        ));
    }
}
