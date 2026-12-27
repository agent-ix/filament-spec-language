// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-504: a finite event-position or fixed-sample trace with a progress
//! assertion, read through the finite-window evaluator.
//!
//! Position `i` of such a trace has coordinate `i`: under event-position the
//! sequence index, under fixed-sample the sample index. The positions are the
//! trace's observations; under fixed-sample the samples after the last
//! observation, up to the seen horizon, are silent samples that carry no
//! observation and read every `holds` atom false. The request's progress is
//! translated once, here, into the progress the evaluator reads, and the
//! request's own assertion is kept for the report and the result identity.

use crate::context::EvalContext;
use crate::temporal::facts::ClauseFacts;
use filament_checked::model::temporal::TemporalProfile;
use fsl_foundation::stop_record::StopRecord;

use super::cover::ClockCover;
use super::run::reaches;
use super::trace::{
    LowerBoundary, TimestampedObservation, TimestampedTrace, Watermark, WindowClock, WindowProgress,
};
use crate::temporal::ledger::{ProgressClosure, ProgressCompleteness};
use crate::temporal::outcome::TemporalRefusal;
use crate::temporal::plan::fault;

/// The progress a finite trace of event-position or fixed-sample positions
/// asserts (FR-504 Inputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SampleProgress {
    /// The watermark `W`.
    pub watermark: u64,
    /// The completeness assertion.
    pub completeness: ProgressCompleteness,
    /// The decision scope's closure.
    pub scope: ProgressClosure,
    /// The surrounding execution's closure.
    pub execution: ProgressClosure,
    /// The lower-boundary kind.
    pub lower_boundary: LowerBoundary,
}

/// An assertion that contradicts the trace it accompanies (FR-504
/// "Consistency"): the evaluator refuses it and never shortens it.
#[derive(Clone, Debug, PartialEq)]
pub enum ProgressedRefusal {
    /// A fixed-sample watermark below the last position's coordinate.
    WatermarkBelowLastPosition,
    /// A `Complete { through }` below the last position's coordinate.
    CompletenessBelowLastPosition,
    /// The silent samples were stopped by a storage bound or an interruption
    /// before they were all materialized: no truth value.
    Incomplete(Box<StopRecord>),
    /// The clause is not under the event-position or fixed-sample profile.
    NotSampleProfile {
        /// The clause's profile.
        profile: TemporalProfile,
    },
}

impl TimestampedTrace {
    /// Admit the `observations` of an event-position or fixed-sample trace,
    /// in order, with the `progress` it asserts (FR-504).
    ///
    /// The seen horizon `S` is, under fixed-sample, `min(W, through)` for a
    /// `Complete { through }` and the last position for `Incomplete`; under
    /// event-position it is the last position, because the watermark does
    /// not advance the clock in silence. Fixed-sample positions after the
    /// last observation up to `S` are silent samples, kept only as far as the
    /// clause's reach can read them. The silent samples are reserved against the
    /// pending byte owner of `ctx` before the first is allocated, and each
    /// begins one dispatch, so a reach the bound cannot hold ends `Incomplete`
    /// with nothing allocated.
    ///
    /// # Errors
    ///
    /// A [`TemporalRefusal`] for an empty trace or a fault; a
    /// [`ProgressedRefusal`] for an assertion the trace contradicts.
    pub fn admit_progressed(
        clause: &ClauseFacts,
        observations: Vec<String>,
        progress: SampleProgress,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Self, ProgressedRefusal>, TemporalRefusal> {
        let mut trace = Self::open_progressed(clause);
        Ok(trace
            .extend_progressed(clause, observations, progress, ctx)?
            .map(|()| trace))
    }

    /// FR-820: a progressed trace of `clause` with no observation yet, which
    /// [`Self::extend_progressed`] grows as a carried state admits its
    /// positions. It is no admitted trace until it holds one.
    pub fn open_progressed(clause: &ClauseFacts) -> Self {
        Self::open(
            clause.name(),
            WindowClock {
                name: clause.clock().to_owned(),
                profile: clause.profile().identity().to_string(),
                unit: clause.clock().to_owned(),
                cover: ClockCover::Exact,
            },
            WindowProgress {
                watermark: Watermark::Inclusive(0),
                completeness: ProgressCompleteness::Incomplete,
                scope: ProgressClosure::Open,
                execution: ProgressClosure::Open,
                lower_boundary: LowerBoundary::AuthoritativeOrigin,
            },
        )
    }

    /// Admit the empty open prefix of an authenticated event-position root.
    /// No observation or closed-trace truth is implied by the assertion.
    pub fn empty_observed_prefix(clause: &ClauseFacts, assertion: SampleProgress) -> Self {
        let mut trace = Self::open_progressed(clause);
        trace.asserted = WindowProgress {
            watermark: Watermark::Inclusive(assertion.watermark),
            completeness: assertion.completeness,
            scope: assertion.scope,
            execution: assertion.execution,
            lower_boundary: assertion.lower_boundary,
        };
        trace
    }

    /// FR-504, FR-820: admit the `observations` that follow the trace's own,
    /// in order, with the `progress` the whole trace now asserts. The result
    /// equals [`Self::admit_progressed`] over every observation: the checks,
    /// the seen horizon and the silent samples read only the last position
    /// and the assertion, so the work is proportional to the new observations
    /// and the silent samples. A refusal leaves the trace unchanged.
    ///
    /// # Errors
    ///
    /// As [`Self::admit_progressed`].
    pub fn extend_progressed(
        &mut self,
        clause: &ClauseFacts,
        observations: Vec<String>,
        progress: SampleProgress,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<(), ProgressedRefusal>, TemporalRefusal> {
        let profile = clause.profile();
        let fixed = match profile {
            TemporalProfile::FixedSampleFalseExtension => true,
            TemporalProfile::EventPositionFalseExtension => false,
            TemporalProfile::TimestampedEventFiniteWindow
            | TemporalProfile::InfiniteTrace
            | TemporalProfile::Timed => {
                return Ok(Err(ProgressedRefusal::NotSampleProfile { profile }))
            }
        };
        let observed = self
            .observed
            .checked_add(observations.len())
            .ok_or(TemporalRefusal::TraceTooLong)?;
        let Some(last) = observed.checked_sub(1) else {
            return Err(TemporalRefusal::EmptyTrace);
        };
        let last = u64::try_from(last).map_err(|_| TemporalRefusal::TraceTooLong)?;
        if fixed && progress.watermark < last {
            return Ok(Err(ProgressedRefusal::WatermarkBelowLastPosition));
        }
        if matches!(progress.completeness, ProgressCompleteness::Complete { through } if through < last)
        {
            return Ok(Err(ProgressedRefusal::CompletenessBelowLastPosition));
        }
        let closed = progress.scope == ProgressClosure::Closed;
        let seen = match (fixed, progress.completeness) {
            (true, ProgressCompleteness::Complete { through }) => progress.watermark.min(through),
            (true, ProgressCompleteness::Incomplete) | (false, _) => last,
        };
        // The evaluator establishes a window by the watermark and the
        // completeness it reads. Under fixed-sample they are the assertion's;
        // the completeness covers the seen horizon only. Under event-position
        // the watermark advances nothing: an open scope reaches the last
        // position, and a closed scope has no later observation, which a
        // complete input reads by false extension.
        let (watermark, completeness) = if fixed {
            (
                progress.watermark,
                ProgressCompleteness::Complete { through: seen },
            )
        } else if closed {
            (
                u64::MAX,
                match progress.completeness {
                    ProgressCompleteness::Complete { .. } => {
                        ProgressCompleteness::Complete { through: u64::MAX }
                    }
                    ProgressCompleteness::Incomplete => {
                        ProgressCompleteness::Complete { through: seen }
                    }
                },
            )
        } else {
            (seen, ProgressCompleteness::Complete { through: seen })
        };
        let silent = if fixed {
            let plan = clause.formula().plan().map_err(TemporalRefusal::Fault)?;
            let reach = *reaches(plan)
                .map_err(TemporalRefusal::Fault)?
                .get(plan.root)
                .ok_or_else(|| TemporalRefusal::Fault(fault("plan-index-in-arena")))?;
            let readable = i128::from(last).saturating_add(reach);
            let horizon = i128::from(seen).min(readable);
            u64::try_from(horizon.saturating_sub(i128::from(last))).unwrap_or(0)
        } else {
            0
        };
        // The silent samples are admitted against the pending byte owner
        // before the first is materialized.
        let silent_bytes = silent.saturating_mul(std::mem::size_of::<u64>() as u64);
        let _silent_lease = match ctx.pending().reserve(silent_bytes) {
            Ok(lease) => lease,
            Err(stop) => {
                return match crate::temporal::visit::portable(ctx, stop) {
                    Ok(record) => Ok(Err(ProgressedRefusal::Incomplete(record))),
                    Err(_) => Err(TemporalRefusal::Fault(fault(
                        "silent-samples-storage-refusal-is-a-bound",
                    ))),
                };
            }
        };
        let mut stamps = Vec::new();
        for offset in 1..=silent {
            if let Err(record) = crate::temporal::visit::visit(ctx) {
                return Ok(Err(ProgressedRefusal::Incomplete(record)));
            }
            stamps.push(
                last.checked_add(offset)
                    .ok_or(TemporalRefusal::TraceTooLong)?,
            );
        }
        let mut positions = Vec::with_capacity(observations.len().saturating_add(stamps.len()));
        for (index, observation) in observations.into_iter().enumerate() {
            let index = self
                .observed
                .checked_add(index)
                .and_then(|index| u64::try_from(index).ok())
                .ok_or(TemporalRefusal::TraceTooLong)?;
            positions.push(TimestampedObservation {
                stamp: index,
                order_key: None,
                observation,
            });
        }
        positions.extend(stamps.into_iter().map(|stamp| TimestampedObservation {
            stamp,
            order_key: None,
            observation: format!("silent:{stamp}"),
        }));
        let asserted = WindowProgress {
            watermark: Watermark::Inclusive(progress.watermark),
            completeness: progress.completeness,
            scope: progress.scope,
            execution: progress.execution,
            lower_boundary: progress.lower_boundary,
        };
        // The earlier silent samples are read again from this assertion.
        self.truncate(self.observed);
        self.extend(
            positions,
            WindowProgress {
                watermark: Watermark::Inclusive(watermark),
                completeness,
                ..asserted
            },
        );
        self.asserted = asserted;
        self.observed = observed;
        Ok(Ok(()))
    }
}
