// SPDX-License-Identifier: AGPL-3.0-or-later

use crate::result::terminal_data::ModelCheckLimit;
use fsl_foundation::stop_record::{StopNeeded, StopRecord, StopUnit};
use ix_trace_rs::implements;

/// Raw terminal status of a temporal SMT solver invocation.
///
/// This FSL-owned type carries Codegen's observed status across the handoff;
/// it does not itself assert a terminal result. FSL maps `Unknown` and
/// `StoppedAtMemoryLimit` to `SolverInconclusive`, and requires a matching
/// replayed AnalyzeRun record before accepting `Sat` as a refutation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SolverStatus {
    /// The solver answered `sat`; FSL must reproduce a refutation.
    Sat,
    /// The solver answered `unsat` for one query.
    Unsat,
    /// The solver could not decide the query.
    Unknown,
    /// The selected solver executable was unavailable.
    MissingTool,
    /// The execution host could not enforce the required process-memory limit.
    MemoryEnforcementUnavailable,
    /// The generated SMT-LIB input exceeded its byte limit.
    StoppedAtInputLimit,
    /// The solver exceeded the configured process-memory limit.
    StoppedAtMemoryLimit,
    /// The solver exceeded its wall-clock limit.
    StoppedAtWallClockLimit,
    /// cvc5 confirmed exhaustion of the item's deterministic step budget.
    StoppedAtStepLimit {
        /// The requested limit in cvc5 resource steps.
        bound: u64,
        /// The required step count when the solver measured it.
        needed: Option<u64>,
    },
    /// The item's per-query wall-clock setting expired first.
    StoppedAtQueryTimeLimit {
        /// The requested query duration in seconds.
        bound: u64,
    },
    /// Captured solver output exceeded its byte limit.
    StoppedAtOutputLimit,
    /// The process output did not contain one well-formed result.
    MalformedResponse,
    /// The process failed independently of a reached resource limit.
    ProcessFailed,
    /// Caller cancellation stopped the query before a complete response.
    Cancelled,
}

impl SolverStatus {
    /// The existing typed stop record for an authenticated named request
    /// limit. The backend wall-clock limit and cancellation stay separate.
    #[implements("FR-315-AC-41")]
    pub fn request_limit_stop(self) -> Option<StopRecord> {
        match self {
            Self::StoppedAtStepLimit { bound, needed } => {
                Some(ModelCheckLimit::SmtMaxSolverSteps.stop_record(
                    bound,
                    needed.map(|amount| StopNeeded {
                        amount: filament_exact::Needed::Exact(amount),
                        unit: StopUnit::Count,
                    }),
                ))
            }
            Self::StoppedAtQueryTimeLimit { bound } => {
                Some(ModelCheckLimit::SmtMaxSolverTime.stop_record(bound, None))
            }
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-315-AC-41")]
    fn named_solver_stops_retain_their_observed_counts() {
        let measured = SolverStatus::StoppedAtStepLimit {
            bound: 1,
            needed: Some(2),
        }
        .request_limit_stop()
        .unwrap();
        assert_eq!(measured.setting, Some("smt.max_solver_steps"));
        assert_eq!(measured.bound, Some(1));
        assert_eq!(
            measured.needed.unwrap().amount,
            filament_exact::Needed::Exact(2)
        );
        let unmeasured = SolverStatus::StoppedAtStepLimit {
            bound: 1,
            needed: None,
        }
        .request_limit_stop()
        .unwrap();
        assert_eq!(unmeasured.setting, measured.setting);
        assert_eq!(unmeasured.bound, measured.bound);
        assert_eq!(unmeasured.needed, None);
        let timed = SolverStatus::StoppedAtQueryTimeLimit { bound: 5 }
            .request_limit_stop()
            .unwrap();
        assert_eq!(timed.setting, Some("smt.max_solver_time"));
        assert_eq!(timed.bound, Some(5));
        assert_eq!(timed.needed, None);
        assert!(SolverStatus::StoppedAtWallClockLimit
            .request_limit_stop()
            .is_none());
        assert!(SolverStatus::Unknown.request_limit_stop().is_none());
    }
}
