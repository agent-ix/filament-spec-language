// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded sampled-walk qualification against the native simulator.

use filament_eval::StorageLimits;
use filament_exact::{StorageBudget, StorageClass};
use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::implements;
use std::num::NonZeroU64;
use std::ops::Range;

use crate::context::{EvalContext, ROUTE_STORAGE_SETTINGS};
use crate::execution::walk::{
    SampledWalkBackend, WalkChunk, WalkTable, RANK_MASK, WALK_RANK_BITS, WALK_STATES,
    WALK_WORD_STEPS,
};
use crate::simulation::order::{sort_initial, InitialState};
use crate::simulation::sample::{is_pinned_sampler, PinnedSampler, Sampler};

use super::{
    check_model_bounds, expand, identity_limits, sample_model_runs_observed, Expanded,
    InitialStream, ModelSampleObservation, ModelSimState, ModelSystem, NotSimulated, SampledDraw,
    SampledRunObserver, SampledRuns, StopReason, TransitionSystem,
};

const MAX_SAMPLES: u64 = 8_192;
const BATCH_SAMPLES: NonZeroU64 = NonZeroU64::new(256).unwrap();
const MAX_STEPS: usize = 128;
const MAX_PAYLOADS: usize = 16;
const WORDS_PER_PATH: usize = MAX_STEPS.div_ceil(WALK_WORD_STEPS);
type Path = [u32; WORDS_PER_PATH];

pub(super) mod guided;

struct WalkCases {
    absolute: Range<u64>,
    tile_cases: NonZeroU64,
}

impl WalkCases {
    fn admit(first: u64, count: u64, tile_cases: NonZeroU64) -> Option<Self> {
        if !(1..=MAX_SAMPLES).contains(&count) || tile_cases > BATCH_SAMPLES {
            return None;
        }
        Some(Self {
            absolute: first..first.checked_add(count)?,
            tile_cases,
        })
    }

    fn tile_starting_at(&self, trace: u64) -> Option<Range<u64>> {
        let width = self.tile_cases.get();
        if !self.absolute.contains(&trace) || !(trace - self.absolute.start).is_multiple_of(width) {
            return None;
        }
        let count = (self.absolute.end - trace).min(width);
        Some(trace..trace.checked_add(count)?)
    }
}

struct WalkTile {
    first: u64,
    paths: Vec<Path>,
}

impl WalkTile {
    fn path(&self, trace: u64) -> Option<&Path> {
        let lane = usize::try_from(trace.checked_sub(self.first)?).ok()?;
        self.paths.get(lane)
    }
}

/// Settled simulator output and whether its paths also ran on a supplied backend.
pub struct SampledWalkResult {
    /// The ordinary trace, coverage and stop records from native settlement.
    pub draw: SampledDraw,
    /// The backend supplied complete candidate batches for native settlement.
    pub used_backend: bool,
}

/// Failure of a supplied walk backend or the native simulation.
#[derive(Debug, thiserror::Error)]
pub enum SampledWalkError<E: std::error::Error> {
    /// The ordinary sampled run refused the request.
    #[error(transparent)]
    Native(#[from] NotSimulated),
    /// The backend failed an admitted dispatch.
    #[error("sampled-walk backend failed: {0}")]
    Backend(E),
    /// The backend returned the wrong number of path words or out-of-range bits.
    #[error("sampled-walk backend returned malformed path words")]
    MalformedPaths,
    /// A released path would differ from the native sampler.
    #[error("sampled-walk backend disagreed at trace {trace} step {step}")]
    Disagreement {
        /// Trace index within the request.
        trace: u64,
        /// Position on the trace, including position zero.
        step: usize,
    },
}

/// Run an explicitly supplied sampled-walk backend for a small closed checked
/// graph. Native settlement retains the supplied context and polls at the same
/// positions as ordinary sampling. Its observer checks each candidate rank
/// against the corresponding native state and payload. Only native settlement
/// supplies findings, transitions, provenance, coverage, and stop records.
///
/// Preparation uses an independent model instance and storage ledger. A
/// preparation refusal, out-of-profile model or declined dispatch uses the
/// ordinary native route with its original context. Dispatch starts only
/// after the native poll admits the first trace of a bounded batch. Native
/// refusals and stopped prefixes take precedence over speculative failures.
///
/// # Errors
///
/// A typed operational backend failure, malformed or differing path, or
/// refusal from the ordinary sampler.
#[implements("FR-1072-AC-2", "FR-1072-AC-3")]
pub fn sample_model_runs_with_walk_backend<B: SampledWalkBackend + ?Sized>(
    system: &ModelSystem<'_>,
    position_limit: u64,
    sampler: &DefinitionRef,
    runs: SampledRuns,
    poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
    backend: &mut B,
) -> Result<SampledWalkResult, SampledWalkError<B::Error>> {
    let cases = WalkCases::admit(0, runs.samples, BATCH_SAMPLES).filter(|_| {
        is_pinned_sampler(sampler)
            && (1..=MAX_STEPS).contains(&runs.max_steps)
            && system.worker_other_populations.is_none()
    });
    let mut candidates = Candidates {
        system,
        position_limit,
        runs,
        backend,
        state: if cases.is_some() {
            CandidateState::Unprepared
        } else {
            CandidateState::Native
        },
        cases,
    };
    let draw = sample_model_runs_observed(
        system,
        position_limit,
        sampler,
        runs,
        poll,
        &mut candidates,
        ctx,
    )?;
    let stopped = draw.stopped.is_some()
        || u64::try_from(draw.traces.len()).ok() != Some(runs.samples)
        || draw.traces.iter().any(|trace| {
            trace.provenance.as_ref().is_some_and(|provenance| {
                matches!(
                    provenance.stopped,
                    StopReason::Reached | StopReason::Stopped(_)
                )
            })
        });
    let used_backend = if stopped {
        false
    } else {
        match candidates.state {
            CandidateState::Failed(error) => return Err(error),
            CandidateState::Ready { .. } => true,
            CandidateState::Unprepared | CandidateState::Native => false,
        }
    };
    Ok(SampledWalkResult { draw, used_backend })
}

enum CandidateState<E: std::error::Error> {
    Unprepared,
    Native,
    Ready { plan: WalkPlan, tile: Option<WalkTile> },
    Failed(SampledWalkError<E>),
}

struct Candidates<'route, 'model, B: SampledWalkBackend + ?Sized> {
    system: &'route ModelSystem<'model>,
    position_limit: u64,
    runs: SampledRuns,
    backend: &'route mut B,
    cases: Option<WalkCases>,
    state: CandidateState<B::Error>,
}

impl<B: SampledWalkBackend + ?Sized> SampledRunObserver for Candidates<'_, '_, B> {
    fn start_trace(&mut self, trace: u64, ctx: &EvalContext<'_>) {
        let Some(traces) = self
            .cases
            .as_ref()
            .and_then(|cases| cases.tile_starting_at(trace))
        else {
            return;
        };
        if ctx.bounds().poll().is_err() {
            return;
        }
        if matches!(self.state, CandidateState::Unprepared) {
            let mut preparation = isolated_context(ctx);
            self.state = prepare_plan(self.system, self.position_limit, &mut preparation).map_or(
                CandidateState::Native,
                |plan| CandidateState::Ready {
                    plan,
                    tile: None,
                },
            );
        }
        let CandidateState::Ready { plan, tile } = &mut self.state else {
            return;
        };
        match plan.layout.dispatch(
            self.runs,
            traces,
            &isolated_context(ctx),
            self.backend,
        ) {
            Ok(Some(paths)) => {
                *tile = Some(WalkTile {
                    first: trace,
                    paths,
                });
            }
            Ok(None) => self.state = CandidateState::Native,
            Err(error) => self.state = CandidateState::Failed(error),
        }
    }

    fn visit(&mut self, trace: u64, observation: &ModelSampleObservation<'_>) {
        let CandidateState::Ready { plan, tile } = &self.state else {
            return;
        };
        let Some(path) = tile.as_ref().and_then(|tile| tile.path(trace)) else {
            return;
        };
        let rank = plan.layout.rank_at(trace, observation.step, path);
        if !plan.states.iter().any(|(state_rank, expected)| {
            *state_rank == rank
                && expected.key == *observation.key
                && self
                    .system
                    .same_successor_payload(&expected.state, observation.state)
        }) {
            self.state = CandidateState::Failed(SampledWalkError::Disagreement {
                trace,
                step: observation.step,
            });
        }
    }
}

fn isolated_context<'b>(ctx: &EvalContext<'b>) -> EvalContext<'b> {
    EvalContext::route_root(
        ctx.bounds(),
        StorageLimits {
            builder_bytes: ctx.builder().bound(),
            pending_bytes: ctx.pending().bound(),
        },
        ROUTE_STORAGE_SETTINGS,
    )
    .with_live_occurrences(ctx.live_occurrences())
}

fn prepare_plan(
    system: &ModelSystem<'_>,
    position_limit: u64,
    preparation: &mut EvalContext<'_>,
) -> Option<WalkPlan> {
    prepare_plan_with_cache(system, position_limit, preparation.builder().bound(), preparation)
}

fn prepare_plan_with_cache(
    system: &ModelSystem<'_>,
    position_limit: u64,
    cache_bytes: u64,
    preparation: &mut EvalContext<'_>,
) -> Option<WalkPlan> {
    let mut request = system.worker_request.clone();
    let cache_bytes = request
        .input
        .cache_owner()
        .bound()
        .min(cache_bytes);
    request.input = request
        .input
        .with_cache_owner(StorageBudget::new(StorageClass::Cache, cache_bytes));
    let selections = fsl_semantics::model::observation::ModelSelections::new(
        &system.worker_selections,
        request.input.source_packages,
    );
    let prepared_model = ModelSystem::over_with_initial_set(
        request,
        selections,
        None,
        system.worker_initial_set,
        preparation,
    )
    .ok()?;
    check_model_bounds(&prepared_model, position_limit, preparation).ok()?;
    WalkPlan::build(&prepared_model, preparation)
}

#[cfg(test)]
mod range_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1072-AC-3", "FR-1074-AC-2")]
    fn absolute_tiles_keep_their_own_case_lanes() {
        let width = NonZeroU64::new(4).unwrap();
        let cases = WalkCases::admit(13, 6, width).unwrap();
        assert_eq!(cases.tile_starting_at(12), None);
        assert_eq!(cases.tile_starting_at(13), Some(13..17));
        assert_eq!(cases.tile_starting_at(16), None);
        assert_eq!(cases.tile_starting_at(17), Some(17..19));
        assert_eq!(cases.tile_starting_at(19), None);
        assert!(WalkCases::admit(u64::MAX - 2, 3, width).is_none());
        assert!(WalkCases::admit(0, MAX_SAMPLES + 1, width).is_none());
        assert!(WalkCases::admit(0, 1, NonZeroU64::new(257).unwrap()).is_none());

        let tile = WalkTile {
            first: 17,
            paths: vec![[7; WORDS_PER_PATH], [11; WORDS_PER_PATH]],
        };
        assert_eq!(tile.path(16), None);
        assert_eq!(tile.path(17), Some(&[7; WORDS_PER_PATH]));
        assert_eq!(tile.path(18), Some(&[11; WORDS_PER_PATH]));
        assert_eq!(tile.path(19), None);
    }

    #[test]
    #[trace("FR-1074-AC-3")]
    fn three_lane_choice_tapes_retain_only_the_admitted_capacity() {
        let bounds = filament_exact::Bounds::new(
            filament_exact::ValueLimits {
                integer_bits: 512,
                decimal_digits: 64,
                scale_expansion: 64,
                text_input_bytes: 64,
                text_scalars: 64,
                normalized_scalars: 64,
                unit_edges: 64,
                value_occurrences: 64,
            },
            filament_exact::Cancel::new(),
        );
        let ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                builder_bytes: 4096,
                pending_bytes: 4096,
            },
            ROUTE_STORAGE_SETTINGS,
        );
        let tapes = choice_tapes(
            SampledRuns {
                seed: 719,
                samples: 6,
                max_steps: 2,
            },
            3..6,
            &ctx,
        )
        .unwrap();
        assert_eq!(tapes.len(), 3);
        assert_eq!(tapes.capacity(), 3);
    }
}

fn choice_tapes(runs: SampledRuns, traces: Range<u64>, ctx: &EvalContext<'_>) -> Option<Vec<u128>> {
    let lanes = usize::try_from(traces.end.checked_sub(traces.start)?).ok()?;
    let mut tapes = reserve_exact(lanes)?;
    for trace in traces {
        let mut sampler = PinnedSampler::new(runs.seed, trace);
        let mut tape = 0;
        for step in 0..runs.max_steps {
            let choice = sampler.next_index(2, ctx).ok()?;
            tape |= (choice as u128) << step;
        }
        tapes.push(tape);
    }
    Some(tapes)
}

fn reserve_exact<T>(count: usize) -> Option<Vec<T>> {
    let mut buffer = Vec::new();
    buffer.try_reserve_exact(count).ok()?;
    (buffer.capacity() == count).then_some(buffer)
}

struct WalkPlan {
    states: Vec<(usize, InitialState<ModelSimState>)>,
    layout: WalkLayout,
}

struct WalkLayout {
    initial_count: usize,
    rank_count: usize,
    table: WalkTable,
}

impl WalkLayout {
    fn dispatch<B: SampledWalkBackend + ?Sized>(
        &self,
        runs: SampledRuns,
        traces: Range<u64>,
        ctx: &EvalContext<'_>,
        backend: &mut B,
    ) -> Result<Option<Vec<Path>>, SampledWalkError<B::Error>> {
        let Some(tapes) = choice_tapes(runs, traces.clone(), ctx) else {
            return Ok(None);
        };
        let (Some(mut paths), Some(mut input)) =
            (reserve_exact(tapes.len()), reserve_exact(tapes.len()))
        else {
            return Ok(None);
        };
        paths.resize(tapes.len(), [0; WORDS_PER_PATH]);
        input.resize(tapes.len(), 0);
        for (chunk, start) in (0..runs.max_steps).step_by(WALK_WORD_STEPS).enumerate() {
            if ctx.bounds().poll().is_err() {
                return Ok(None);
            }
            let steps = (runs.max_steps - start).min(WALK_WORD_STEPS);
            for ((trace, (input, path)), &choices) in
                traces.clone().zip(input.iter_mut().zip(&paths)).zip(&tapes)
            {
                let rank = self.rank_at(trace, start, path) as u32;
                let bits = (choices >> start) & u128::from(u16::MAX);
                *input = ((bits as u32) << WALK_RANK_BITS) | rank;
            }
            let launch = WalkChunk::new(self.table, &input, steps as u32);
            let reply = backend.execute(launch, ctx.bounds().cancel());
            if ctx.bounds().poll().is_err() {
                return Ok(None);
            }
            let Some(output) = reply.map_err(SampledWalkError::Backend)? else {
                return Ok(None);
            };
            if output.len() != paths.len()
                || output.iter().any(|word| {
                    word.checked_shr((steps * WALK_RANK_BITS) as u32)
                        .unwrap_or(0)
                        != 0
                        || (0..steps).any(|step| {
                            ((word >> (step * WALK_RANK_BITS)) & RANK_MASK) as usize
                                >= self.rank_count
                        })
                })
            {
                return Err(SampledWalkError::MalformedPaths);
            }
            for (path, word) in paths.iter_mut().zip(output) {
                path[chunk] = word;
            }
        }
        Ok(Some(paths))
    }

    fn rank_at(&self, trace: u64, step: usize, path: &Path) -> usize {
        let Some(edge) = step.checked_sub(1) else {
            return (trace % self.initial_count as u64) as usize;
        };
        let lane = (edge % WALK_WORD_STEPS) * WALK_RANK_BITS;
        ((path[edge / WALK_WORD_STEPS] >> lane) & RANK_MASK) as usize
    }
}

impl WalkPlan {
    fn build(system: &ModelSystem<'_>, ctx: &mut EvalContext<'_>) -> Option<Self> {
        let identity = identity_limits();
        let mut initial = system.initial_iter();
        let mut roots = Vec::with_capacity(WALK_STATES);
        while let Some(state) = initial.next_with(ctx) {
            if roots.len() == WALK_STATES {
                return None;
            }
            roots.push(state.ok()?);
        }
        let starts = sort_initial(system, identity, roots, ctx).ok()?;
        let initial_count = starts.len();
        if initial_count == 0 {
            return None;
        }
        let mut state_keys: Vec<_> = starts.iter().map(|state| state.key.clone()).collect();
        let mut states: Vec<_> = starts.into_iter().enumerate().collect();
        let mut rows = [None; WALK_STATES];
        let mut cursor = 0;
        while let Some((rank, state)) = states.get(cursor) {
            let rank = *rank;
            cursor += 1;
            let Expanded::Successors { successors, .. } =
                expand(system, &state.state, identity, ctx).ok()?
            else {
                return None;
            };
            if successors.len() > 2 {
                return None;
            }
            let mut row = [rank as u32; 2];
            for (choice, next) in successors.into_iter().enumerate() {
                let target = match state_keys.iter().position(|key| *key == next.key) {
                    Some(target) => target,
                    None if state_keys.len() == WALK_STATES => return None,
                    None => {
                        state_keys.push(next.key.clone());
                        state_keys.len() - 1
                    }
                };
                if !states.iter().any(|(held_rank, held)| {
                    *held_rank == target && system.same_successor_payload(&held.state, &next.state)
                }) {
                    if states.len() == MAX_PAYLOADS {
                        return None;
                    }
                    states.push((
                        target,
                        InitialState {
                            state: next.state,
                            key: next.key,
                        },
                    ));
                }
                row[choice] = target as u32;
                if choice == 0 {
                    row[1] = row[0];
                }
            }
            // Equal canonical keys can carry distinct anchors and effects.
            // Only share a device row after comparing every concrete payload.
            if *rows[rank].get_or_insert(row) != row {
                return None;
            }
        }
        Some(Self {
            states,
            layout: WalkLayout {
                initial_count,
                rank_count: state_keys.len(),
                table: WalkTable::new(rows.map(|row| row.unwrap_or_default())),
            },
        })
    }
}
