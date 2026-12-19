// SPDX-License-Identifier: AGPL-3.0-or-later
//! The admission and trace-position usage of a clause run.

/// FR-109 Outputs' usage: the admission work and the trace positions a clause
/// run read. Evaluation work is bounded by the run's execution context, not
/// reported per charge.
///
/// Admission work is tracked by `ObservationLimits`' own four
/// document-shape ceilings: `admission_consumed` is
/// `fsl_semantics::model::observation::AdmissionUsage`, the amount those four
/// ceilings actually consumed across every document admission read.
#[derive(Clone, Debug, Default)]
pub struct ClauseRunUsage {
    /// The admission work consumed.
    pub admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    /// `temporal.visit` visits made by finite-window temporal evaluation.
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
