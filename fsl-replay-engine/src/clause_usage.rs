// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original admission usage snapshot of a clause run.

/// FR-109 Outputs' usage: the admission work and the discrete positions a
/// clause run visited.
///
/// Admission work is tracked by `ObservationLimits`' own four document-shape
/// ceilings: `admission_consumed` is
/// `fsl_semantics::model::observation::AdmissionUsage`, the amount those four
/// ceilings actually consumed across every document admission read. Evaluation
/// records no per-charge or per-counter totals: value limits are maxima, not
/// consumption, and the evaluator's step count is diagnostic only.
#[derive(Clone, Debug, Default)]
pub struct ClauseRunUsage {
    /// The admission work consumed.
    pub admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    /// Visits made by finite-window temporal evaluation.
    pub temporal_visits: u64,
    /// FR-820: the trace positions the run admitted into its finite-window
    /// trace: every position for a batch run, the new ones for a carried
    /// clause state.
    pub trace_positions: u64,
    /// FR-820: the trace positions the run checked and added to the progress
    /// ledger: every position for a batch run, the new ones for a carried
    /// clause state.
    pub ledger_positions: u64,
}

impl ClauseRunUsage {
    /// The usage of a run that admitted `admission_consumed`.
    pub fn new(admission_consumed: fsl_semantics::model::observation::AdmissionUsage) -> Self {
        Self {
            admission_consumed,
            temporal_visits: 0,
            trace_positions: 0,
            ledger_positions: 0,
        }
    }
}
