// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded TLC execution for an already mapped TLA+ module.

use super::{
    probe, run_with_cancel, HostTools, Probed, RunBounds, RunEnd, Sandbox, Tool, ToolUnavailable,
};
use ix_trace_rs::implements;
use serde_json::{json, Value};
use std::ffi::OsString;

/// Probe the host's TLC before an export that asks for it as its observer.
/// A missing or unusable tool is the export's `tool-unavailable` refusal
/// (FR-1015), never a package without its observer.
#[implements("FR-1015-AC-20")]
pub(crate) fn probe_tlc(cancel: &filament_exact::Cancel) -> Result<Probed, ToolUnavailable> {
    probe(Tool::Tlc, &HostTools::from_env(), cancel)
}

/// Run the probed TLC as the observer of a successfully mapped TLA+ module.
#[implements("FR-1018-AC-2")]
#[ix_trace_rs::string_edge]
pub(crate) fn observe_tlc(
    probed: &Probed,
    text: &str,
    obligations: &[String],
    cancel: &filament_exact::Cancel,
) -> Value {
    let Some(module_line) = text.lines().next() else {
        return json!({"outcome": "tool-error", "reason": "the mapped module is empty"});
    };
    let Some(module) = module_line
        .strip_prefix("---- MODULE ")
        .and_then(|line| line.strip_suffix(" ----"))
        .filter(|name| {
            !name.is_empty()
                && name
                    .bytes()
                    .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
        })
    else {
        return json!({"outcome": "tool-error", "reason": "the mapped module has no safe module name"});
    };
    let Ok(sandbox) = Sandbox::new() else {
        return json!({"outcome": "tool-error", "reason": "could not create an observer sandbox"});
    };
    let module_path = sandbox.path().join(format!("{module}.tla"));
    let config_path = sandbox.path().join(format!("{module}.cfg"));
    let invariants = obligations
        .iter()
        .map(|name| format!("INVARIANT {}", crate::mangle("c_", name)))
        .collect::<Vec<_>>()
        .join("\n");
    let config = if invariants.is_empty() {
        "SPECIFICATION Spec\n".to_owned()
    } else {
        format!("SPECIFICATION Spec\n{invariants}\n")
    };
    if std::fs::write(&module_path, text).is_err() || std::fs::write(&config_path, config).is_err()
    {
        return json!({"outcome": "tool-error", "reason": "could not write the TLC inputs"});
    }
    let args = [
        OsString::from("-workers"),
        OsString::from("1"),
        OsString::from("-config"),
        config_path.file_name().unwrap_or_default().to_os_string(),
        module_path.file_name().unwrap_or_default().to_os_string(),
    ];
    let output = run_with_cancel(
        probed,
        &args,
        &sandbox,
        RunBounds {
            wall: std::time::Duration::from_secs(120),
            rss_bytes: 2 * 1024 * 1024 * 1024,
            output_bytes: 4 * 1024 * 1024,
        },
        cancel,
    );
    let (code, stdout, stderr) = match output {
        RunEnd::Exited {
            code,
            stdout,
            stderr,
        } => (code, stdout, stderr),
        RunEnd::WallExceeded => {
            return json!({"outcome": "tool-error", "reason": "TLC wall-time limit exceeded"});
        }
        RunEnd::MemoryExceeded => {
            return json!({"outcome": "tool-error", "reason": "TLC RSS limit exceeded"});
        }
        RunEnd::OutputExceeded => {
            return json!({"outcome": "tool-error", "reason": "TLC output limit exceeded"});
        }
        RunEnd::Cancelled(_) => {
            return json!({"outcome": "tool-error", "reason": "route cancelled"});
        }
    };
    let stdout = String::from_utf8_lossy(&stdout);
    let stderr = String::from_utf8_lossy(&stderr);
    let report = format!("{stdout}\n{stderr}");
    let states = tlc_distinct_states(&report);
    let invariant_violation = report.lines().any(|line| {
        let line = line.trim();
        (line.starts_with("Error: Invariant ") || line.starts_with("Error: The invariant "))
            && line.ends_with(" is violated.")
    });
    if invariant_violation {
        if let Some(states) = states {
            return json!({"outcome": "completed", "reachable_states": states, "verdict": "violated",
                "tool_version": probed.version});
        }
        return json!({"outcome": "tool-error", "reason": report.trim()});
    }
    if code == Some(0) && !report.contains("Error:") {
        if let Some(states) = states {
            json!({"outcome": "completed", "reachable_states": states, "verdict": "holds",
                "tool_version": probed.version})
        } else {
            json!({"outcome": "tool-error", "reason": "TLC output has no recognized state-count summary"})
        }
    } else {
        json!({"outcome": "tool-error", "reason": report.trim()})
    }
}

/// Parse TLC's standard generated/distinct state summary and its older spelling.
#[implements("FR-1018-AC-2")]
pub(crate) fn tlc_distinct_states(report: &str) -> Option<u64> {
    report.lines().find_map(|line| {
        let line = line.trim();
        if let Some((_, suffix)) = line.split_once(" states generated, ") {
            if let Some((count, _)) = suffix.split_once(" distinct states found") {
                return count.trim().parse().ok();
            }
        }
        line.split_once("Distinct states:")
            .and_then(|(_, count)| count.trim().parse().ok())
    })
}
