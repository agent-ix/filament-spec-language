// SPDX-License-Identifier: AGPL-3.0-or-later
//! The original admission and evaluation usage snapshot of a clause run.

use filament_exact::Meter;

/// FR-109 Outputs' usage: "the admission work and the evaluation meter
/// charges, separately" (`FR-109-run-a-state-clause-through-the-spine.
/// md:85`).
///
/// **Production-safe by construction.** `filament_exact::Meter`
/// deliberately keeps no per-charge log outside `test-support`
/// (`filament_exact::Meter`'s own doc: "a production meter holds only
/// fixed-size state... the meter never grows with the charge count"), and
/// `test-support` may only be a dev-dependency. `evaluation_charges` below is
/// therefore the meter's own fixed-size, always-available surface --
/// `admission_count()` and one `consumed(kind)` per `LimitKind::ALL` -- never
/// `Meter::admitted_charges()`'s per-event log. This still gives every
/// property AC-5 needs (equal reports on a repeated run) without adding
/// growing state to a production report.
///
/// Admission work is tracked by `ObservationLimits`' own four
/// document-shape ceilings, not `filament_exact`'s `LimitKind` (admission has
/// no analogue of `integer_bits`/`work_units`): `admission_consumed` is
/// `fsl_semantics::model::observation::AdmissionUsage`, the amount those
/// four ceilings actually consumed across every document admission read
/// (SR-751 FND-002 round 2), never pretended complete by reusing a
/// `LimitKind` that would misreport zeroes for kinds admission never
/// touches.
#[derive(Clone, Debug, Default)]
pub struct ClauseRunUsage {
    /// The admission work consumed.
    pub admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    /// How many charges the evaluation meter admitted in total.
    pub evaluation_admissions: u64,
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
    /// The evaluation meter's consumed total, one pair per `LimitKind::ALL`.
    pub evaluation_consumed: Vec<(filament_exact::LimitKind, u64)>,
}

impl ClauseRunUsage {
    /// The usage of a run whose meter was read as `evaluation`, or none when
    /// the run never reached evaluation.
    pub fn from_evaluation(
        evaluation: Option<&fsl_replay_spine::spine::EvaluationUsage>,
        admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    ) -> Self {
        Self {
            admission_consumed,
            evaluation_admissions: evaluation.map_or(0, |usage| usage.admissions),
            temporal_visits: 0,
            trace_positions: 0,
            ledger_positions: 0,
            evaluation_consumed: evaluation.map_or_else(
                || {
                    filament_exact::LimitKind::ALL
                        .iter()
                        .map(|kind| (*kind, 0))
                        .collect()
                },
                |usage| usage.consumed.clone(),
            ),
        }
    }

    pub fn from_meter(
        meter: &Meter,
        admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    ) -> Self {
        Self {
            admission_consumed,
            evaluation_admissions: meter.admission_count(),
            temporal_visits: 0,
            trace_positions: 0,
            ledger_positions: 0,
            evaluation_consumed: filament_exact::LimitKind::ALL
                .iter()
                .map(|kind| (*kind, meter.consumed(*kind)))
                .collect(),
        }
    }
}
