// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private preparation and window staging for the guided coverage comparison.

use std::mem::size_of;

use filament_exact::{Bounds, Cancel, CancelCause};

use super::*;
use crate::simulation::model::ModelTrace;
use crate::simulation::StateKey;

/// Independent host limits for an opt-in walk comparison.
#[derive(Clone, Copy, Debug)]
pub struct GuidedWalkProbeLimits {
    /// Most cases in one device tile. The checked walk ABI also caps this width.
    pub tile_cases: NonZeroU64,
    /// Private preparation builder bytes.
    pub builder_bytes: u64,
    /// Private preparation pending bytes.
    pub pending_bytes: u64,
    /// Private cache bytes for the reconstructed checked subject.
    pub cache_bytes: u64,
    /// Retained table and canonical state keys in bytes.
    pub retained_bytes: usize,
    /// Simultaneous window paths, choice tapes and transfer words in host bytes.
    pub window_bytes: usize,
    /// Maximum case steps in one speculative logical window.
    pub window_steps: u64,
}

/// Why an admitted comparison window could not be released.
#[derive(Debug, thiserror::Error)]
pub enum GuidedWalkProbeFailure<E: std::error::Error> {
    /// The caller supplied the native cancellation handle for the probe too.
    #[error("guided walk comparison requires independent cancellation")]
    SharedCancel,
    /// The independent comparison handle was cancelled.
    #[error("guided walk comparison cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// A later chunk declined after the backend had already returned paths.
    #[error("guided walk backend declined after completing part of the window")]
    Declined,
    /// An operational, malformed-path or native path agreement failure.
    #[error(transparent)]
    Candidate(#[from] SampledWalkError<E>),
}

pub(in crate::simulation::model) struct GuidedPlan {
    layout: WalkLayout,
    keys: [Option<StateKey>; WALK_STATES],
}

impl GuidedPlan {
    pub(in crate::simulation::model) fn prepare(
        system: &ModelSystem<'_>,
        position_limit: u64,
        sampler: &DefinitionRef,
        runs: SampledRuns,
        limits: GuidedWalkProbeLimits,
        native: &EvalContext<'_>,
        cancel: &Cancel,
    ) -> Option<Self> {
        WalkCases::admit(0, runs.samples, limits.tile_cases)?;
        if !is_pinned_sampler(sampler) || !(1..=MAX_STEPS).contains(&runs.max_steps) {
            return None;
        }
        let original = native.bounds().cancel();
        mirror_cancel(original, cancel);
        let bounds = Bounds::new(*native.bounds().limits(), cancel.clone());
        let mut preparation = EvalContext::route_root(
            &bounds,
            StorageLimits {
                builder_bytes: limits.builder_bytes,
                pending_bytes: limits.pending_bytes,
            },
            ROUTE_STORAGE_SETTINGS,
        )
        .with_live_occurrences(native.live_occurrences());
        let WalkPlan { layout, states } =
            prepare_plan_with_cache(system, position_limit, limits.cache_bytes, &mut preparation)?;
        let mut keys = [const { None }; WALK_STATES];
        for (rank, item) in states {
            keys[rank].get_or_insert(item.key);
        }
        let bytes = keys
            .iter()
            .flatten()
            .try_fold(size_of::<Self>(), |used, key| {
                used.checked_add(StateKey::storage_layout().size())?
                    .checked_add(key.as_bytes().len())
            })?;
        mirror_cancel(original, cancel);
        (bytes <= limits.retained_bytes && cancel.cause().is_none())
            .then_some(Self { layout, keys })
    }

    pub(in crate::simulation::model) fn stage<B: SampledWalkBackend + ?Sized>(
        &self,
        runs: SampledRuns,
        range: Range<u64>,
        limits: GuidedWalkProbeLimits,
        native: &EvalContext<'_>,
        cancel: &Cancel,
        backend: &mut B,
    ) -> Result<Option<GuidedPaths>, GuidedWalkProbeFailure<B::Error>> {
        let original = native.bounds().cancel();
        mirror_cancel(original, cancel);
        check_cancel(cancel)?;
        let Some(cases) = admit_window(runs, range, limits) else {
            return Ok(None);
        };
        let bounds = Bounds::new(*native.bounds().limits(), cancel.clone());
        let ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                builder_bytes: limits.builder_bytes,
                pending_bytes: limits.pending_bytes,
            },
            ROUTE_STORAGE_SETTINGS,
        );
        let first = cases.absolute.start;
        let count = usize::try_from(cases.absolute.end - first).expect("admitted case count");
        let Some(mut paths) = reserve_exact(count) else {
            return Ok(None);
        };
        let mut provider = WindowBackend {
            backend,
            original,
            completed: false,
        };
        let mut next = first;
        while let Some(tile) = cases.tile_starting_at(next) {
            next = tile.end;
            let dispatched = self.layout.dispatch(runs, tile, &ctx, &mut provider);
            mirror_cancel(original, cancel);
            check_cancel(cancel)?;
            let Some(proposed) = dispatched? else {
                return if provider.completed {
                    Err(GuidedWalkProbeFailure::Declined)
                } else {
                    Ok(None)
                };
            };
            paths.extend(proposed);
        }
        Ok(Some(GuidedPaths {
            tile: WalkTile { first, paths },
            horizon: runs.max_steps,
        }))
    }

    pub(in crate::simulation::model) fn check<E: std::error::Error>(
        &self,
        paths: &GuidedPaths,
        ordinal: u64,
        sample: &ModelTrace,
    ) -> Result<(), GuidedWalkProbeFailure<E>> {
        let disagree = |step| SampledWalkError::Disagreement {
            trace: ordinal,
            step,
        };
        let path = paths.tile.path(ordinal).ok_or_else(|| disagree(0))?;
        let trace = &sample.trace;
        if trace.steps.len() > paths.horizon {
            return Err(disagree(paths.horizon).into());
        }
        for (step, key) in std::iter::once(&trace.initial)
            .chain(trace.steps.iter().map(|step| &step.key))
            .enumerate()
        {
            let rank = self.layout.rank_at(ordinal, step, path);
            if self.keys[rank].as_ref() != Some(key) {
                return Err(disagree(step).into());
            }
        }
        // A terminal row repeats its last rank for the rest of the tape. The
        // native replay supplies the typed steps and determines termination.
        if trace
            .provenance
            .as_ref()
            .is_some_and(|p| p.stopped == StopReason::NoSuccessors)
        {
            let end = trace.steps.len();
            let terminal = self.layout.rank_at(ordinal, end, path);
            for step in end + 1..=paths.horizon {
                if self.layout.rank_at(ordinal, step, path) != terminal {
                    return Err(disagree(step).into());
                }
            }
        }
        Ok(())
    }
}

pub(in crate::simulation::model) struct GuidedPaths {
    tile: WalkTile,
    horizon: usize,
}

fn admit_window(
    runs: SampledRuns,
    range: Range<u64>,
    limits: GuidedWalkProbeLimits,
) -> Option<WalkCases> {
    let count = range.end.checked_sub(range.start)?;
    let cases = WalkCases::admit(range.start, count, limits.tile_cases)?;
    let steps = u64::try_from(runs.max_steps).ok()?;
    let tile = usize::try_from(count.min(limits.tile_cases.get())).ok()?;
    let simultaneous = usize::try_from(count)
        .ok()?
        .checked_mul(size_of::<Path>())?
        .checked_add(
            tile.checked_mul(size_of::<Path>() + size_of::<u128>() + 2 * size_of::<u32>())?,
        )?;
    (range.end <= runs.samples
        && count.checked_mul(steps)? <= limits.window_steps
        && simultaneous <= limits.window_bytes)
        .then_some(cases)
}

pub(in crate::simulation::model) fn check_cancel<E: std::error::Error>(
    cancel: &Cancel,
) -> Result<(), GuidedWalkProbeFailure<E>> {
    cancel.cause().map_or(Ok(()), |cause| {
        Err(GuidedWalkProbeFailure::Cancelled(cause))
    })
}

fn mirror_cancel(original: &Cancel, probe: &Cancel) {
    if let Some(cause) = original.cause() {
        probe.cancel(cause);
    }
}

struct WindowBackend<'a, B: ?Sized> {
    backend: &'a mut B,
    original: &'a Cancel,
    completed: bool,
}

impl<B: SampledWalkBackend + ?Sized> SampledWalkBackend for WindowBackend<'_, B> {
    type Error = B::Error;

    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, B::Error> {
        mirror_cancel(self.original, cancel);
        if cancel.cause().is_some() {
            return Ok(None);
        }
        let output = self.backend.execute(chunk, cancel);
        mirror_cancel(self.original, cancel);
        if matches!(&output, Ok(Some(words)) if words.len() == chunk.input().len() && words.capacity() > words.len()) {
            return Ok(None);
        }
        self.completed |= matches!(&output, Ok(Some(_)));
        output
    }
}
