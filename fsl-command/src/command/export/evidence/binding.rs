// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1022 "Binding by re-derivation": an `export_evidence` request names an
//! export's `package` as a staleness assertion. FSL re-derives the export
//! from the request's own program, never from caller text, then checks the
//! obligation's record and the package, in that order. No tool is probed and
//! no artifact is read here.

use super::super::request;
use super::super::{assemble_for_evidence, Disposition, Rederived};
use super::refuse;
use crate::command::{CommandRunLimits, RequestOverrides, Result, RunCause, RunResult};
use fsl_export::evidence::Assembled;
use fsl_export::{Floor, Target};
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};
use std::path::Path;

/// What binding the evidence to its export decided.
pub(super) enum Binding {
    /// The re-derived export holds the obligation's record and equals the
    /// caller's `package`.
    Bound(Box<Assembled>),
    /// The re-derivation did not assemble: its own outcome, unchanged.
    Unchanged(Box<RunResult>),
}

/// The output-mapping profile `tool` fixes (FR-1022): Lean states its
/// propositions in `lean4`, every other tool checks the TLA+ text.
pub(super) fn profile_of(tool: &str) -> &'static str {
    if tool == "lean" {
        Target::Lean.profile()
    } else {
        Target::Tla.profile()
    }
}

/// The export reader names the member it read `/request/export`; an evidence
/// request carries it at `/export_evidence/export`, so say so.
fn nested_pointer(cause: RunCause) -> RunCause {
    const READ: &str = "/request/export";
    const HELD: &str = "/export_evidence/export";
    let moved = |path: String| match path.strip_prefix(READ) {
        Some(rest) => format!("{HELD}{rest}"),
        None => path,
    };
    match cause {
        RunCause::ExportRequest {
            path,
            cause,
            reason,
        } => RunCause::ExportRequest {
            path: moved(path),
            cause,
            reason,
        },
        RunCause::ExportProtocolRequest { path, reason } => RunCause::ExportProtocolRequest {
            path: moved(path),
            reason,
        },
        RunCause::ClauseRequest { member, reason } => RunCause::ClauseRequest {
            member: moved(member),
            reason,
        },
        other => other,
    }
}

/// The text of an admitted string member.
fn member<'a>(body: &'a Map<String, Value>, name: &str) -> &'a str {
    body.get(name).and_then(Value::as_str).unwrap_or_default()
}

/// Re-derive the export of `bytes`, then check the obligation's record and
/// the `package` (FR-1022, in that order).
///
/// # Errors
///
/// `invalid-value` at `/export_evidence/export/<member>`, at
/// `/export_evidence/obligation` or at `/export_evidence/package`, or the
/// refusal of the request, the program or the mapper.
#[implements(
    "FR-1022-AC-5",
    "FR-1022-AC-6",
    "FR-1022-AC-7",
    "FR-1022-AC-8",
    "FR-1022-AC-9"
)]
pub(super) fn bind(
    directory: &Path,
    bytes: &[u8],
    body: &Map<String, Value>,
    limits: CommandRunLimits,
    overrides: &RequestOverrides<'_>,
) -> Result<Binding> {
    let obligation = member(body, "obligation");
    let profile = profile_of(member(body, "tool"));
    let given = overrides.spine_limits().export;
    // The one reader of an export request reads the nested member too, so the
    // two cannot differ; the evidence refuses only what it cannot run.
    let nested = body.get("export").cloned().unwrap_or_else(
        || json!({"profile": profile, "obligations": [obligation], "minimum_fidelity": "any"}),
    );
    let mut export = request::read(&nested, &given).map_err(nested_pointer)?;
    if export.output.is_some() {
        return Err(refuse(
            "/export/output",
            "invalid-value",
            "an evidence export writes no file; remove output",
        ));
    }
    if export.observer.is_some() {
        return Err(refuse(
            "/export/observer",
            "invalid-value",
            "an evidence export runs no observer; remove observer",
        ));
    }
    if !export.obligations.iter().any(|name| name == obligation) {
        return Err(refuse(
            "/export/obligations",
            "invalid-value",
            format!("the obligations must name the evidence obligation `{obligation}`"),
        ));
    }
    if export.target.profile() != profile {
        return Err(refuse(
            "/export/profile",
            "invalid-value",
            format!("the tool fixes the profile `{profile}`"),
        ));
    }
    // The floor of a re-derivation is `any`, whatever the nested request says.
    export.floor = Floor::Any;
    let assembled = match assemble_for_evidence(directory, bytes, &export, limits, overrides)? {
        Rederived::Outcome(result) => return Ok(Binding::Unchanged(result)),
        Rederived::Assembled(assembled) => *assembled,
    };
    let record = assembled
        .records
        .iter()
        .find(|record| record.obligation == obligation);
    match record.map(|record| record.disposition) {
        Some(Disposition::Preserved | Disposition::Conditional) => {}
        Some(other) => {
            return Err(refuse(
                "/obligation",
                "invalid-value",
                format!(
                    "the export records `{obligation}` as {}, which no target result can support",
                    other.name()
                ),
            ));
        }
        None => {
            return Err(refuse(
                "/obligation",
                "invalid-value",
                format!("the export holds no record of `{obligation}`"),
            ));
        }
    }
    let canonical = |value: &Value| fsl_foundation::canonical_json::encode(value).ok();
    let derived = canonical(&assembled.export["package"]);
    if derived.is_none() || derived != body.get("package").and_then(canonical) {
        return Err(refuse(
            "/package",
            "invalid-value",
            "the package is not the package this request's export assembles; export again and pass its package member",
        ));
    }
    Ok(Binding::Bound(Box::new(assembled)))
}
