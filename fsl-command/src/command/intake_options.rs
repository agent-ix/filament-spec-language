// SPDX-License-Identifier: AGPL-3.0-or-later
//! Intake-limit options offered by each command route.

use super::{IntakeLimitKind, RunCause};
use fsl_replay::Operation;
use ix_trace_rs::implements;

/// The command option that raises the reached intake limit: `None` for a
/// limit the caller did not configure, and on a verb that has no intake
/// option (FR-026).
#[implements("FR-026-AC-9")]
pub(super) fn for_stop(operation: Operation, cause: &RunCause) -> Option<&'static str> {
    if matches!(
        operation,
        Operation::Analyze
            | Operation::Prove
            | Operation::Replay
            | Operation::Generate
            | Operation::Export
    ) {
        return None;
    }
    match cause {
        RunCause::Limit(IntakeLimitKind::RequestBytes { .. }) => Some("--request-bytes"),
        RunCause::Limit(IntakeLimitKind::DependentBytes { .. }) => Some("--dependent-bytes"),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::super::{CheckInputs, IntakeLimitKind, RunCause, RunError, RunLimits};
    use fsl_replay::Operation;
    use ix_trace_rs::trace;

    /// FR-026-AC-9: only a verb that has an intake option names one.
    #[trace("FR-026-AC-9")]
    #[test]
    fn an_intake_stop_names_an_option_only_on_a_verb_that_has_it() {
        assert_eq!(RunLimits::default().dependent_bytes, 268_435_456);
        assert_eq!(CheckInputs::default().dependent_bytes, 268_435_456);
        for (kind, setting, option) in [
            (
                IntakeLimitKind::RequestBytes { maximum: 7 },
                "request_bytes",
                "--request-bytes",
            ),
            (
                IntakeLimitKind::DependentBytes { maximum: 7 },
                "dependent_bytes",
                "--dependent-bytes",
            ),
        ] {
            for (operation, offered) in [
                (Operation::Execute, true),
                (Operation::Check, true),
                (Operation::Package, true),
                (Operation::Analyze, false),
                (Operation::Prove, false),
                (Operation::Replay, false),
                (Operation::Generate, false),
                (Operation::Export, false),
            ] {
                let error = RunError::unlocated(operation, RunCause::Limit(kind));
                let message = error.outcome_message();
                let details = error.value().expect("the envelope serializes")["details"].clone();
                assert_eq!(details["limit"], setting, "{operation:?}: {details}");
                assert_eq!(details["maximum"], 7, "{operation:?}: {details}");
                if offered {
                    assert_eq!(
                        message,
                        format!("{setting} limit 7 exceeded; raise {option}")
                    );
                    assert_eq!(details["option"], option, "{operation:?}: {details}");
                } else {
                    assert_eq!(message, format!("{setting} limit 7 exceeded"));
                    assert!(details.get("option").is_none(), "{operation:?}: {details}");
                }
            }
        }
    }
}
