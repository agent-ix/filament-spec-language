// SPDX-License-Identifier: AGPL-3.0-or-later
//! Executable, replayable traces of one sampled path, and replaying one
//! against a `TransitionSystem` (FR-101, ADR-014 TR-1, TR-6, TR-7).

use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::implements;

use crate::context::EvalContext;
use crate::simulation::explore::TransitionSystem;
use crate::simulation::key::StateKey;
use crate::simulation::order::{expand, sort_initial, Expanded};
use crate::simulation::NotSimulated;
use crate::simulation::{ExpansionFailure, StateFindings};
use core::convert::Infallible;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::diagnostic::EncodingRefusal;

/// One executed transition and the ordinal of the chosen matching successor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SimulationTraceStep<T> {
    /// The transition taken.
    pub transition: T,
    /// The zero-based position of the chosen successor among the current
    /// state's successors that share `transition`, in canonical order.
    pub ordinal: usize,
    /// The complete canonical key of the successor.
    pub key: StateKey,
}

/// Why a sampled run stopped.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum StopReason {
    /// `max_steps` was reached. The current state may or may not have had
    /// further successors; the run never asked.
    StepLimit,
    /// The current state had no successors to draw from.
    NoSuccessors,
    /// The system returned an `ExpansionFailure` with this cause at the
    /// trace's last state (FR-101-AC-14).
    Stopped(CatalogCode),
    /// The caller's end condition held at the trace's last state, which the
    /// run did not expand (`sample_request_until`, FR-166).
    Reached,
}

/// How a sampled trace was drawn (FR-101, ADR-014 TR-1: replaces
/// `sampler_version: String`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SampleProvenance {
    /// The run's `u64` seed.
    pub seed: u64,
    /// The trace's 0-based index within the run.
    pub trace: u64,
    /// The sampler's `DefinitionRef`, as supplied to `sample_request`.
    pub sampler: DefinitionRef,
    /// Why the run stopped.
    pub stopped: StopReason,
}

/// One executable path: the starting state's complete canonical key, the
/// ordered transitions taken from it and the findings of each expanded state,
/// plus findings evaluated alone at its stopped final state when available.
#[derive(Clone, Debug)]
pub struct Trace<T, F> {
    /// The complete canonical key of the state the path starts from.
    pub initial: StateKey,
    /// The transitions taken, each with its matching-successor ordinal, in
    /// order.
    pub steps: Vec<SimulationTraceStep<T>>,
    /// One entry per state on the trace with at least one finding, in step
    /// order; each entry's `depth` is the state's step index, 0 for the
    /// initial state.
    pub findings: Vec<StateFindings<F>>,
    /// Set for a trace `sample` drew; `None` for a trace built by hand, such
    /// as a fixture a test constructs directly.
    pub provenance: Option<SampleProvenance>,
}

/// Why a trace refused to replay.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReplayError<T: std::fmt::Debug> {
    /// The original initial-state constructor did not produce its domain.
    #[error(transparent)]
    Initial(#[from] NotSimulated),
    /// No state returned by `TransitionSystem::initial` has this key.
    #[error("no initial state has key {expected:?}")]
    UnknownInitial {
        /// The trace.s recorded starting key.
        expected: StateKey,
    },
    /// At `step`, the current state offers no successor with this
    /// transition identity at the step's ordinal.
    #[error("step {step}: no successor offers transition {transition:?}")]
    MissingTransition {
        /// The zero-based index into `Trace::steps`.
        step: usize,
        /// The transition the trace expected to be available.
        transition: T,
    },
    /// The state at step index `step` (0 for the initial state) expanded to
    /// findings other than the recorded ones.
    #[error("step {step}: recomputed findings differ from the recorded ones")]
    FindingMismatch {
        /// The state's step index.
        step: usize,
    },
    /// The state at step index `step` stopped when the trace did not stop
    /// there, did not stop when the trace did, or stopped with a different
    /// cause.
    #[error("step {step}: trace recorded stop {recorded:?}, replay stopped with {replayed:?}")]
    Stopped {
        /// The state's step index.
        step: usize,
        /// The stop cause the trace recorded at this state, if any.
        recorded: Option<CatalogCode>,
        /// The stop cause the recomputed expansion returned, if any.
        replayed: Option<CatalogCode>,
    },
    /// A state or transition identity reached during replay has no RFC
    /// 8785 encoding.
    #[error(transparent)]
    KeyEncoding(#[from] EncodingRefusal),
}

/// Replay failure including a caller-funded finding-comparison refusal.
#[derive(Debug)]
pub enum ReplayWithError<T: std::fmt::Debug, E> {
    /// Replay itself differed or could not reconstruct the trace.
    Replay(ReplayError<T>),
    /// Exact finding comparison could not complete under its caller's owner.
    FindingComparison(E),
}

impl<T: std::fmt::Debug, E> From<ReplayError<T>> for ReplayWithError<T, E> {
    fn from(error: ReplayError<T>) -> Self {
        Self::Replay(error)
    }
}

impl<T: std::fmt::Debug, E> From<NotSimulated> for ReplayWithError<T, E> {
    fn from(error: NotSimulated) -> Self {
        Self::Replay(ReplayError::Initial(error))
    }
}

/// Re-run `trace` against `system`, refusing at the first state whose
/// expansion or successor differs from what the trace recorded.
///
/// A trace that replays to completion is executable by `system` exactly as
/// recorded; nothing in the replay path depends on the simulator. Replay
/// expands every state on the trace again, the last included, and requires
/// the same findings and the same stop: a stop with the recorded cause at
/// the last state exactly when the trace ended `StopReason::Stopped`, and no
/// stop anywhere else (FR-101-AC-14). It recomputes each candidate initial
/// state's key to find the recorded initial state (FR-101-AC-5).
///
/// A step matches by transition identity, then by ordinal: replay takes the
/// successor at the step's `ordinal` among the current state's successors
/// whose transition equals the step's, in canonical order (the same order
/// `explore` and `sample` themselves walk). An ordinal past the last such
/// successor refuses `MissingTransition`. It compares no recorded step key.
///
/// # Errors
///
/// The first [`ReplayError`] reached, in step order.
#[implements("FR-101-AC-11")]
pub fn replay<S: TransitionSystem>(
    system: &S,
    trace: &Trace<S::TransitionId, S::Finding>,
    identity: IdentityLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayError<S::TransitionId>>
where
    S::Finding: PartialEq,
{
    match replay_with(
        system,
        trace,
        identity,
        |actual, recorded| Ok::<_, Infallible>(actual == recorded),
        ctx,
    ) {
        Ok(()) => Ok(()),
        Err(ReplayWithError::Replay(error)) => Err(error),
        Err(ReplayWithError::FindingComparison(never)) => match never {},
    }
}

/// Re-run a trace using a caller-owned exact findings comparator.
///
/// The comparator receives recomputed and recorded findings in order. Its
/// refusal remains distinct from a finding mismatch.
#[implements("FR-101-AC-11")]
pub fn replay_with<S, E>(
    system: &S,
    trace: &Trace<S::TransitionId, S::Finding>,
    identity: IdentityLimits,
    compare: impl FnMut(&[S::Finding], &[S::Finding]) -> Result<bool, E>,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ReplayWithError<S::TransitionId, E>>
where
    S: TransitionSystem,
{
    let initial = system
        .try_initial(ctx)
        .map_err(|refusal| NotSimulated::initial(refusal.into()))?;
    // An initial key with no RFC 8785 encoding is replay's own key refusal
    // (FR-101-AC-11), not a failure of initial construction.
    let mut current = sort_initial(system, identity, initial, ctx)
        .map_err(|error| match error {
            crate::simulation::StateKeyError::Encoding(refusal) => {
                ReplayError::KeyEncoding(refusal)
            }
            crate::simulation::StateKeyError::Stopped(stop) => {
                ReplayError::Initial(NotSimulated::Stopped(stop))
            }
            crate::simulation::StateKeyError::NotAStop(stop) => {
                ReplayError::Initial(NotSimulated::KernelFailure(
                    crate::simulation::ExpansionFailure::from_stop(stop.0),
                ))
            }
        })?
        .into_iter()
        .find(|item| item.key == trace.initial)
        .map(|item| item.state)
        .ok_or(ReplayError::UnknownInitial {
            expected: trace.initial.clone(),
        })?;
    let recorded_stop = match trace.provenance.as_ref().map(|p| p.stopped) {
        Some(StopReason::Stopped(cause)) => Some(cause),
        Some(StopReason::StepLimit | StopReason::NoSuccessors | StopReason::Reached) | None => None,
    };
    let reached = trace
        .provenance
        .as_ref()
        .is_some_and(|provenance| provenance.stopped == StopReason::Reached);
    let last = trace.steps.len();
    let mut check = FindingsCheck::new(&trace.findings, compare);

    for index in 0..=last {
        // A trace its end condition ended never expanded its last state.
        if reached && index == last {
            break;
        }
        let recorded = if index == last { recorded_stop } else { None };
        let (successors, findings) = match expand(system, &current, identity, ctx)
            .map_err(ReplayError::KeyEncoding)?
        {
            Expanded::Successors {
                successors,
                findings,
            } => (successors, findings),
            Expanded::Stopped(ExpansionFailure::Allocation {
                requested_bytes: requested,
            }) => {
                return Err(
                    ReplayError::KeyEncoding(EncodingRefusal::Allocation { requested }).into(),
                );
            }
            Expanded::Stopped(stop) if recorded == Some(stop.catalog_code()) => {
                let findings = match system.findings_at_stop(&current, ctx) {
                    Ok(findings) => findings,
                    Err(ExpansionFailure::Allocation {
                        requested_bytes: requested,
                    }) => {
                        return Err(ReplayError::KeyEncoding(EncodingRefusal::Allocation {
                            requested,
                        })
                        .into());
                    }
                    // Reading the recorded stop's findings stopped in turn.
                    Err(later) => {
                        return Err(ReplayError::Stopped {
                            step: index,
                            recorded,
                            replayed: Some(later.catalog_code()),
                        }
                        .into());
                    }
                };
                check.expanded(index, findings)?;
                break;
            }
            Expanded::Stopped(stop) => {
                return Err(ReplayError::Stopped {
                    step: index,
                    recorded,
                    replayed: Some(stop.catalog_code()),
                }
                .into());
            }
        };
        if recorded.is_some() {
            return Err(ReplayError::Stopped {
                step: index,
                recorded,
                replayed: None,
            }
            .into());
        }
        check.expanded(index, findings)?;
        let Some(step) = trace.steps.get(index) else {
            break;
        };
        current = successors
            .into_iter()
            .filter(|successor| successor.transition == step.transition)
            .nth(step.ordinal)
            .map(|successor| successor.state)
            .ok_or_else(|| ReplayError::MissingTransition {
                step: index,
                transition: step.transition.clone(),
            })?;
    }
    check.finish()
}

/// Compares the findings replay recomputes with the trace's recorded
/// `findings`, entry by entry in step order: depth and findings must match
/// (the recorded state key is not compared), and the recorded list must hold no other entry.
struct FindingsCheck<'a, F, C, E> {
    recorded: &'a [StateFindings<F>],
    /// How many recorded entries have matched a recomputed one.
    matched: usize,
    compare: C,
    error: core::marker::PhantomData<fn() -> E>,
}

impl<'a, F, C, E> FindingsCheck<'a, F, C, E>
where
    C: FnMut(&[F], &[F]) -> Result<bool, E>,
{
    fn new(recorded: &'a [StateFindings<F>], compare: C) -> Self {
        Self {
            recorded,
            matched: 0,
            compare,
            error: core::marker::PhantomData,
        }
    }

    /// The state at step index `depth` expanded to `findings`. Refuses at the first recorded entry, at or before
    /// `depth`, that differs from the recomputed entries.
    fn expanded<T: std::fmt::Debug>(
        &mut self,
        depth: usize,
        findings: Vec<F>,
    ) -> Result<(), ReplayWithError<T, E>> {
        let next = self.recorded.get(self.matched);
        if !findings.is_empty() {
            return match next {
                Some(entry) if entry.depth == depth => {
                    if (self.compare)(&findings, &entry.findings)
                        .map_err(ReplayWithError::FindingComparison)?
                    {
                        self.matched += 1;
                        Ok(())
                    } else {
                        Err(ReplayError::FindingMismatch {
                            step: entry.depth.min(depth),
                        }
                        .into())
                    }
                }
                Some(entry) => Err(ReplayError::FindingMismatch {
                    step: entry.depth.min(depth),
                }
                .into()),
                None => Err(ReplayError::FindingMismatch { step: depth }.into()),
            };
        }
        match next {
            // A recorded entry at or before this state that matches no
            // recomputed one: extra, duplicate or out of order.
            Some(entry) if entry.depth <= depth => {
                Err(ReplayError::FindingMismatch { step: entry.depth }.into())
            }
            Some(_) | None => Ok(()),
        }
    }

    /// Replay reached the trace's end: any recorded entry left over matches
    /// no expanded state.
    fn finish<T: std::fmt::Debug>(self) -> Result<(), ReplayWithError<T, E>> {
        match self.recorded.get(self.matched) {
            Some(entry) => Err(ReplayError::FindingMismatch { step: entry.depth }.into()),
            None => Ok(()),
        }
    }
}
