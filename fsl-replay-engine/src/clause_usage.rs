// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original admission usage snapshot of a clause run.

/// FR-109 Outputs' usage of a clause run.
///
/// Admission work is tracked by `ObservationLimits`' own four document-shape
/// ceilings: `admission_consumed` is
/// `fsl_semantics::model::observation::AdmissionUsage`, the amount those four
/// ceilings actually consumed across every document admission read. The
/// evaluation keeps no work counters: a value, storage or search bound or an
/// interruption is reported as the run's stop record, never as a count.
#[derive(Clone, Debug, Default)]
pub struct ClauseRunUsage {
    /// The admission work consumed.
    pub admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    /// `temporal.visit` charges made by finite-window temporal evaluation.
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
    /// The usage of a run whose document admission consumed
    /// `admission_consumed`.
    #[must_use]
    pub fn from_admission(
        admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    ) -> Self {
        Self {
            admission_consumed,
            ..Self::default()
        }
    }
}
