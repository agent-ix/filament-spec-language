// SPDX-License-Identifier: AGPL-3.0-or-later
//! Progress reporting for an origin root whose only domain is admitted observations.

use filament_checked::model::temporal::{CheckedTemporalClause, FormulaNodeId};
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::temporal::engine::Stop;
use crate::temporal::ledger::{ProgressClosure, ProgressCompleteness};
use crate::temporal::plan::fault;
use crate::temporal::stream::{self, ClauseStream};
use crate::temporal::{TemporalLetters, TemporalOutcome, TemporalPosition, TemporalRefusal};

use super::identity::{Block, IdentityStream};
use super::lift::Cell;
use super::{
    Assessment, Basis, IndeterminateReason, LowerBoundary, Premises, SupportPair, TimestampedTrace,
    WindowEvaluation, WindowVerdict,
};

#[derive(Clone, Debug)]
pub(in crate::temporal) struct ObservedRootProgress {
    stream: ClauseStream,
    identity: IdentityStream,
}

impl ObservedRootProgress {
    pub(in crate::temporal) fn position_base(&self) -> Option<usize> {
        usize::try_from(self.stream.stopped().unwrap_or_else(|| self.stream.len())).ok()
    }

    pub(in crate::temporal) fn checkpoint(&self) -> Option<(super::WindowProgressState, Vec<u8>)> {
        let base = usize::try_from(self.stream.len()).ok()?;
        let last = self.stream.len().checked_sub(1)?;
        let summary = super::WindowProgressState::observed_root(base, last, self.identity.clone());
        Some((summary, self.stream.to_state()?))
    }

    pub(in crate::temporal) fn resume(
        summary: super::WindowProgressState,
        stream: ClauseStream,
        positions: usize,
    ) -> Option<Self> {
        if !stream.tracks_breaches() || usize::try_from(stream.len()).ok() != Some(positions) {
            return None;
        }
        let identity = summary.observed_identity(positions)?;
        Some(Self { stream, identity })
    }

    pub(in crate::temporal) fn open(
        clause: &CheckedTemporalClause,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, TemporalRefusal> {
        let mut stream = ClauseStream::open(clause, ctx)?
            .map_err(|_| TemporalRefusal::Fault(fault("observed-root-opens-without-history")))?;
        stream.track_breaches();
        Ok(Self {
            stream,
            identity: IdentityStream::default(),
        })
    }

    #[implements("FR-504-AC-10")]
    pub(in crate::temporal) fn evaluate<L: TemporalLetters>(
        &mut self,
        clause: &CheckedTemporalClause,
        atom: FormulaNodeId,
        trace: &TimestampedTrace,
        letters: &mut L,
        monitor: bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(WindowEvaluation, Vec<u64>), TemporalRefusal> {
        let end = u64::try_from(trace.observed())
            .map_err(|_| TemporalRefusal::Fault(fault("observed-root-position-count")))?;
        if end < self.stream.len() {
            return Err(TemporalRefusal::Fault(fault(
                "observed-root-carry-fits-prefix",
            )));
        }
        let origin = TemporalPosition::new(0);
        let mut visits = 0_u64;
        let mut breached = Vec::new();
        let mut terminal = None;
        for index in self.stream.len()..end {
            let primary_open = self.stream.violated().is_none() && self.stream.stopped().is_none();
            let reading = if terminal.is_none() && (primary_open || monitor) {
                let at = TemporalPosition::new(index);
                visits += 1;
                let evaluated = match self.stream.advance(clause, letters, at, ctx) {
                    Ok(()) => true,
                    Err(Stop::FamilyIncomplete(cause)) => {
                        terminal = Some(TemporalOutcome::FamilyIncomplete(cause));
                        false
                    }
                    Err(Stop::WindowLimit(limit)) => {
                        terminal = Some(TemporalOutcome::WindowLimitReached(limit));
                        false
                    }
                    Err(stop) => return Err(stop_refusal(stop)),
                };
                let found = self.stream.take_breaches();
                let rejected = found.contains(&index);
                if monitor {
                    breached.extend(found);
                }
                (evaluated && primary_open && self.stream.stopped().is_none()).then_some((
                    0,
                    None,
                    if rejected { Cell::False } else { Cell::True },
                ))
            } else {
                None
            };
            let slot = usize::try_from(index)
                .map_err(|_| TemporalRefusal::Fault(fault("observed-root-position-index")))?;
            let observation = trace.position_at(slot).ok_or_else(|| {
                TemporalRefusal::Fault(fault("observed-root-observation-retained"))
            })?;
            self.identity
                .freeze(&Block {
                    observation,
                    interval: None,
                    arrival: None,
                    readings: reading.as_slice(),
                })
                .map_err(TemporalRefusal::Fault)?;
        }
        let progress = trace.asserted();
        let closed = progress.scope == ProgressClosure::Closed;
        let complete = matches!(progress.completeness,
            ProgressCompleteness::Complete { through } if through >= end.saturating_sub(1));
        let outcome = match terminal {
            Some(outcome) => outcome,
            None if end == 0 && !closed => TemporalOutcome::Pending,
            None => self.stream.reading_outcome(ctx).map_err(stop_refusal)??,
        };
        let pair = |at| SupportPair {
            position: TemporalPosition::new(at),
            atom,
        };
        let has_origin = progress.lower_boundary == LowerBoundary::AuthoritativeOrigin;
        let completed =
            matches!(outcome, TemporalOutcome::Holds) && closed && complete && has_origin;
        let support_bytes = end.saturating_mul(std::mem::size_of::<SupportPair>() as u64);
        let _support_lease = if completed {
            Some(
                ctx.pending()
                    .reserve(support_bytes)
                    .map_err(|stop| crate::temporal::visit::refusal(ctx, stop))?,
            )
        } else {
            None
        };
        let (verdict, basis, support, undefined_atom) = match outcome {
            TemporalOutcome::Violated { .. } => (
                WindowVerdict::Violated { at: origin },
                if closed && complete {
                    Basis::ClosedScope
                } else {
                    Basis::DecisiveCounterexample
                },
                self.stream.violated().map(pair).into_iter().collect(),
                None,
            ),
            TemporalOutcome::Undefined(reading) => {
                let position = reading.at.index();
                (
                    WindowVerdict::Undefined(reading),
                    Basis::Unavailable,
                    vec![pair(position)],
                    Some(atom),
                )
            }
            TemporalOutcome::Holds if completed => {
                let mut support = Vec::new();
                support.try_reserve_exact(trace.observed()).map_err(|_| {
                    TemporalRefusal::Encoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                            requested: usize::try_from(support_bytes).unwrap_or(usize::MAX),
                        },
                    )
                })?;
                support.extend((0..end).map(pair));
                (WindowVerdict::Holds, Basis::ClosedScope, support, None)
            }
            TemporalOutcome::Holds | TemporalOutcome::Pending if closed => (
                WindowVerdict::Indeterminate {
                    at: origin,
                    reason: if complete && !has_origin {
                        IndeterminateReason::MissingHistory
                    } else {
                        IndeterminateReason::IncompleteInput
                    },
                },
                Basis::Unavailable,
                Vec::new(),
                None,
            ),
            TemporalOutcome::Holds | TemporalOutcome::Pending => (
                WindowVerdict::PendingNextEvent { at: origin },
                Basis::Unsettled,
                Vec::new(),
                None,
            ),
            TemporalOutcome::FamilyIncomplete(cause) => (
                WindowVerdict::FamilyIncomplete(cause),
                Basis::Unavailable,
                Vec::new(),
                None,
            ),
            TemporalOutcome::WindowLimitReached(limit) => (
                WindowVerdict::WindowLimitReached(limit),
                Basis::Unavailable,
                Vec::new(),
                None,
            ),
            _ => {
                return Err(TemporalRefusal::Fault(fault(
                    "observed-root-reads-only-its-atom",
                )))
            }
        };
        let identity = self
            .identity
            .identity(
                trace.clause_identity(),
                clause.profile().identity(),
                trace.clock(),
                &[],
                (progress, &trace.lateness),
                ctx.bounds().limits(),
            )
            .map_err(TemporalRefusal::Fault)?;
        let assessment = if matches!(
            verdict,
            WindowVerdict::FamilyIncomplete(_) | WindowVerdict::WindowLimitReached(_)
        ) {
            Assessment::Failed
        } else {
            Assessment::Completed
        };
        Ok((
            WindowEvaluation {
                verdict,
                undefined_atom,
                basis,
                support,
                premises: Premises {
                    scope: progress.scope,
                    execution: progress.execution,
                    assessment,
                    completeness: progress.completeness,
                    watermark: progress.watermark.inclusive(),
                    lower_boundary: progress.lower_boundary,
                    cover: trace.clock().cover,
                    unit: trace.clock().unit.clone(),
                },
                identity,
                visits,
            },
            breached,
        ))
    }
}

fn stop_refusal(stop: Stop) -> TemporalRefusal {
    match stop {
        Stop::Incomplete(record) => TemporalRefusal::Stopped(record),
        other => stream::refusal(other),
    }
}
