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
    Assessment, Basis, IndeterminateReason, Premises, SupportPair, TimestampedTrace,
    WindowEvaluation, WindowVerdict,
};

#[derive(Clone, Debug)]
pub(in crate::temporal) struct ObservedRootProgress {
    stream: ClauseStream,
    identity: IdentityStream,
}

impl ObservedRootProgress {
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
        let origin = TemporalPosition::new(0);
        let mut visits = 0_u64;
        let mut breached = Vec::new();
        for index in self.stream.len()..end {
            let primary_open = self.stream.violated().is_none() && self.stream.stopped().is_none();
            let reading = if primary_open || monitor {
                let at = TemporalPosition::new(index);
                self.stream
                    .advance(clause, letters, at, ctx)
                    .map_err(stop_refusal)?;
                visits += 1;
                let found = self.stream.take_breaches();
                let rejected = found.contains(&index);
                if monitor {
                    breached.extend(found);
                }
                (primary_open && self.stream.stopped().is_none()).then_some((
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
        let outcome = self.stream.reading_outcome(ctx).map_err(stop_refusal)??;
        let pair = |at| SupportPair {
            position: TemporalPosition::new(at),
            atom,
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
            TemporalOutcome::Holds if closed && complete => (
                WindowVerdict::Holds,
                Basis::ClosedScope,
                (0..end).map(pair).collect(),
                None,
            ),
            TemporalOutcome::Holds | TemporalOutcome::Pending if closed => (
                WindowVerdict::Indeterminate {
                    at: origin,
                    reason: IndeterminateReason::IncompleteInput,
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
        Ok((
            WindowEvaluation {
                verdict,
                undefined_atom,
                basis,
                support,
                premises: Premises {
                    scope: progress.scope,
                    execution: progress.execution,
                    assessment: Assessment::Completed,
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
