// SPDX-License-Identifier: AGPL-3.0-or-later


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
    /// The generated SMT-LIB input exceeded its byte limit.
    StoppedAtInputLimit,
    /// The solver exceeded the configured process-memory limit.
    StoppedAtMemoryLimit,
    /// The solver exceeded its wall-clock limit.
    StoppedAtWallClockLimit,
    /// Captured solver output exceeded its byte limit.
    StoppedAtOutputLimit,
    /// The process output did not contain one well-formed result.
    MalformedResponse,
    /// The process failed independently of a reached resource limit.
    ProcessFailed,
    /// Caller cancellation stopped the query before a complete response.
    Cancelled,
}
