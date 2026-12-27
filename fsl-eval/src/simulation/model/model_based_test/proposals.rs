// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scratch-only CPU proposals for the native seeded tester (FR-1074).

use std::collections::VecDeque;
use std::mem::size_of;
use std::num::NonZeroUsize;
use std::sync::Mutex;

use filament_eval::StorageLimits;
use filament_exact::{
    Bounds, Cancel, NodeKey, StorageBudget, StorageClass, ValueLimits, ValueType,
};
use filament_semantic_value::{model_transition::ModelTransition, selection::DefinitionRef};
use ix_trace_rs::implements;

use super::super::{
    draw_model_sample, InitialSet, ModelFinding, ModelSimulationRequest, ModelSystem,
};
use crate::context::{EvalContext, ROUTE_STORAGE_SETTINGS};
use crate::simulation::{
    key::StateKey,
    trace::{SampleProvenance, SimulationTraceStep, StopReason, Trace},
};

pub(super) fn supports_explicit_snapshots(system: &ModelSystem<'_>) -> bool {
    let request = &system.worker_request;
    let covered = system.worker_initial_set == InitialSet::Snapshots
        && !system.initial_domain
        && !system.probability_worker
        && system.shared_expansions.is_none()
        && system.worker_other_populations.is_none()
        && system.worker_selections.len() == 1
        && request.input.source_package().is_some()
        && request.input.reference_budget().is_none()
        && request.input.source_read.is_none()
        && request.input.claim_expansions.is_none()
        && request.input.timed_models.is_empty()
        && request.input.probabilistic.random_parameters().is_empty()
        && request.input.probabilistic.rewards().is_empty()
        && request.input.probabilistic.read_rewards().is_empty()
        && request.input.probabilistic.workloads().is_empty()
        && request.input.probabilistic.delays().is_empty();
    #[cfg(feature = "engine-probe")]
    let covered = covered && request.input.work_observer.is_none();
    covered
}

/// Separate host allowances for the optional CPU proposal run.
#[derive(Clone, Copy, Debug)]
pub struct SeededProposalLimits {
    /// Maximum native workers, also capped by host parallelism.
    pub workers: NonZeroUsize,
    /// Number of case slots in each logical window, independent of worker width.
    pub window_cases: NonZeroUsize,
    /// Builder, pending and cache allowances for one entire window.
    pub scratch_bytes: u64,
    /// Maximum retained proposal bytes for one entire window.
    pub return_bytes: usize,
    /// Upper bound on reserved candidate visits in one window.
    pub candidate_visits: u64,
}

/// Diagnostics for the optional proposer, separate from the native test record.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SeededProposalStats {
    /// Windows accepted by the structural gate.
    pub validated_windows: u64,
    /// Scratch windows discarded before settlement.
    pub discarded_windows: u64,
    /// Canonical cases whose proposal exactly matched native sampling.
    pub matching_cases: u64,
    /// Canonical cases whose proposal did not match native sampling.
    pub mismatched_cases: u64,
}

pub(in crate::simulation::model) struct ProposalRun {
    limits: SeededProposalLimits,
    stats: Mutex<SeededProposalStats>,
    #[cfg(feature = "test-support")]
    observer: Option<std::sync::Arc<dyn Fn(u64) + Send + Sync>>,
}

impl ProposalRun {
    pub(super) fn new(limits: SeededProposalLimits) -> Self {
        Self {
            limits,
            stats: Mutex::new(SeededProposalStats::default()),
            #[cfg(feature = "test-support")]
            observer: None,
        }
    }

    #[cfg(feature = "test-support")]
    pub(super) fn with_observer(
        mut self,
        observer: std::sync::Arc<dyn Fn(u64) + Send + Sync>,
    ) -> Self {
        self.observer = Some(observer);
        self
    }

    pub(super) fn stats(&self) -> SeededProposalStats {
        *self
            .stats
            .lock()
            .expect("the tester alone records proposal diagnostics")
    }

    fn record(&self, update: impl FnOnce(&mut SeededProposalStats)) {
        update(
            &mut self
                .stats
                .lock()
                .expect("the tester alone records proposal diagnostics"),
        );
    }

    fn draw(
        &self,
        request: ModelSimulationRequest<'_>,
        draw: Draw<'_>,
        ordinal: u64,
        scratch: Scratch,
        cancel: &Cancel,
    ) -> Option<Proposal> {
        let proposal = draw_proposal(request, draw, ordinal, scratch, cancel)?;
        #[cfg(feature = "test-support")]
        if let Some(observer) = &self.observer {
            observer(ordinal);
        }
        Some(proposal)
    }
}

pub(super) struct Proposal {
    initial: StateKey,
    steps: Vec<SimulationTraceStep<ModelTransition>>,
    provenance: SampleProvenance,
}

impl Proposal {
    fn size(&self) -> Option<usize> {
        let keys = self.initial.as_bytes().len().checked_add(
            self.steps
                .capacity()
                .checked_mul(size_of::<SimulationTraceStep<ModelTransition>>())?,
        )?;
        self.steps
            .iter()
            .try_fold(keys.checked_add(size_of::<Self>())?, |bytes, step| {
                bytes
                    .checked_add(step.key.as_bytes().len())?
                    .checked_add(step.transition.retained_bytes())
            })
    }

    #[implements("FR-1074-AC-1", "FR-1074-AC-3")]
    fn matches(&self, native: &Trace<ModelTransition, ModelFinding>) -> bool {
        self.initial == native.initial
            && self.steps == native.steps
            && Some(&self.provenance) == native.provenance.as_ref()
    }
}

#[derive(Clone, Copy)]
struct Draw<'a> {
    sampler: &'a DefinitionRef,
    seed: u64,
    position_limit: u64,
    max_steps: usize,
    omitted: Option<&'a NodeKey>,
}

#[implements("FR-1074-AC-1", "FR-1074-AC-3")]
fn validate_window(
    mut proposals: Vec<Proposal>,
    expected: std::ops::Range<u64>,
    draw: Draw<'_>,
    return_bytes: usize,
) -> Option<VecDeque<Proposal>> {
    if u64::try_from(proposals.len()).ok()? != expected.end.checked_sub(expected.start)? {
        return None;
    }
    proposals.sort_unstable_by_key(|row| row.provenance.trace);
    let mut bytes = 0usize;
    for (row, ordinal) in proposals.iter().zip(expected) {
        if row.provenance.trace != ordinal
            || row.provenance.seed != draw.seed
            || &row.provenance.sampler != draw.sampler
            || row.provenance.stopped == StopReason::Reached
            || row.steps.len() > draw.max_steps
            || row
                .steps
                .iter()
                .any(|step| u64::try_from(step.ordinal).is_err())
        {
            return None;
        }
        bytes = bytes.checked_add(row.size()?)?;
        if bytes > return_bytes {
            return None;
        }
    }
    Some(proposals.into())
}

#[derive(Clone, Copy)]
struct Scratch {
    values: ValueLimits,
    bytes: u64,
    return_bytes: usize,
    live_occurrences: u64,
}

fn draw_proposal(
    mut request: ModelSimulationRequest<'_>,
    draw: Draw<'_>,
    ordinal: u64,
    scratch: Scratch,
    original_cancel: &Cancel,
) -> Option<Proposal> {
    if original_cancel.cause().is_some() {
        return None;
    }
    let cancel = Cancel::new();
    let bounds = Bounds::new(scratch.values, cancel);
    let cache_bytes = crate::simulation::model::identity_limits().input_bytes;
    let runtime = scratch.bytes.checked_sub(cache_bytes)? / 3;
    if runtime == 0 {
        return None;
    }
    let mut context = EvalContext::route_root(
        &bounds,
        StorageLimits {
            pending_bytes: runtime,
            builder_bytes: runtime,
        },
        ROUTE_STORAGE_SETTINGS,
    )
    .with_live_occurrences(scratch.live_occurrences);
    // The original input carries a live cache owner. Replace it even though
    // all declaration and snapshot provisions are immutable.
    request.input = request
        .input
        .with_cache_owner(StorageBudget::new(StorageClass::Cache, runtime));
    let worker = ModelSystem::new(request, &mut context).ok()?;
    let scalar =
        |value_type: &ValueType| matches!(value_type, ValueType::Boolean | ValueType::Int(_));
    let granted = worker.granted(context.bounds(), context.builder()).ok()?;
    if worker
        .fields
        .values()
        .flat_map(|fields| fields.iter())
        .any(|field| granted.contains(&field.key) && (field.optional || !scalar(&field.value_type)))
        || worker
            .generation_domains(&context)
            .ok()?
            .iter()
            .any(|(_, path, ty)| matches!(path.first(), Some(1 | 2)) && !scalar(ty))
    {
        return None;
    }
    let (_, trace) = draw_model_sample(
        &worker,
        draw.position_limit,
        draw.sampler,
        (draw.seed, ordinal),
        draw.max_steps,
        draw.omitted.cloned(),
        &mut context,
    )
    .ok()?;
    if original_cancel.cause().is_some() {
        return None;
    }
    let proposal = Proposal {
        initial: trace.initial,
        steps: trace.steps,
        provenance: trace.provenance?,
    };
    (proposal.size()? <= scratch.return_bytes).then_some(proposal)
}

fn generate_window(
    run: &ProposalRun,
    request: &ModelSimulationRequest<'_>,
    draw: Draw<'_>,
    expected: std::ops::Range<u64>,
    scratch: Scratch,
    workers: NonZeroUsize,
    cancel: &Cancel,
) -> Option<Vec<Proposal>> {
    if workers == NonZeroUsize::MIN {
        return expected
            .map(|ordinal| run.draw(request.clone(), draw, ordinal, scratch, cancel))
            .collect();
    }
    let mut cases = expected;
    let mut proposals = Vec::new();
    while !cases.is_empty() {
        std::thread::scope(|scope| {
            let mut handles = Vec::new();
            for ordinal in cases.by_ref().take(workers.get()) {
                let worker_request = request.clone();
                handles.push(
                    std::thread::Builder::new()
                        .spawn_scoped(scope, move || {
                            run.draw(worker_request, draw, ordinal, scratch, cancel)
                        })
                        .ok()?,
                );
            }
            for handle in handles {
                proposals.push(handle.join().ok()??);
            }
            Some(())
        })?;
    }
    Some(proposals)
}

pub(super) struct ProposalCursor<'s, 'a> {
    system: &'s ModelSystem<'a>,
    draw: Draw<'s>,
    run: Option<&'s ProposalRun>,
    buffered: VecDeque<Proposal>,
    next_window: u64,
}

impl<'s, 'a> ProposalCursor<'s, 'a> {
    pub(super) fn new(
        system: &'s ModelSystem<'a>,
        sampler: &'s DefinitionRef,
        seed: u64,
        position_limit: u64,
        max_steps: usize,
        omitted: Option<&'s NodeKey>,
    ) -> Self {
        Self::with_run(
            system,
            sampler,
            seed,
            position_limit,
            max_steps,
            omitted,
            system.seeded_proposals.as_deref(),
        )
    }

    pub(super) fn with_run(
        system: &'s ModelSystem<'a>,
        sampler: &'s DefinitionRef,
        seed: u64,
        position_limit: u64,
        max_steps: usize,
        omitted: Option<&'s NodeKey>,
        run: Option<&'s ProposalRun>,
    ) -> Self {
        Self {
            system,
            draw: Draw {
                sampler,
                seed,
                position_limit,
                max_steps,
                omitted,
            },
            run: run.filter(|_| supports_explicit_snapshots(system)),
            buffered: VecDeque::new(),
            next_window: 0,
        }
    }

    pub(super) fn next(
        &mut self,
        case: u64,
        max_cases: u64,
        ctx: &EvalContext<'_>,
    ) -> Option<Proposal> {
        let run = self.run?;
        let original = ctx.bounds().cancel();
        if case < self.next_window {
            if original.cause().is_some() {
                self.buffered.clear();
            }
            return self.buffered.pop_front();
        }
        let window_cases = u64::try_from(run.limits.window_cases.get()).ok()?;
        let end = case.saturating_add(window_cases).min(max_cases);
        self.next_window = end;
        let expected = case..end;
        let result = self
            .window(expected, run, ctx)
            .filter(|_| original.cause().is_none());
        match result {
            Some(rows) => {
                self.buffered = rows;
                run.record(|stats| stats.validated_windows += 1);
                self.buffered.pop_front()
            }
            None => {
                run.record(|stats| stats.discarded_windows += 1);
                None
            }
        }
    }

    fn window(
        &self,
        expected: std::ops::Range<u64>,
        run: &ProposalRun,
        ctx: &EvalContext<'_>,
    ) -> Option<VecDeque<Proposal>> {
        let limits = run.limits;
        let windows = u64::try_from(limits.window_cases.get()).ok()?;
        let visits = u64::try_from(self.draw.max_steps)
            .ok()?
            .checked_add(1)?
            .checked_mul(windows)?
            .checked_mul(self.system.limits.max_candidates)?;
        if visits > limits.candidate_visits || ctx.bounds().cancel().cause().is_some() {
            return None;
        }
        let scratch = Scratch {
            values: *ctx.bounds().limits(),
            bytes: limits.scratch_bytes / windows,
            return_bytes: limits.return_bytes / limits.window_cases.get(),
            live_occurrences: ctx.live_occurrences(),
        };
        let workers = limits
            .workers
            .min(std::thread::available_parallelism().unwrap_or(NonZeroUsize::MIN));
        let rows = generate_window(
            run,
            &self.system.worker_request,
            self.draw,
            expected.clone(),
            scratch,
            workers,
            ctx.bounds().cancel(),
        )?;
        validate_window(rows, expected, self.draw, limits.return_bytes)
    }

    #[implements("FR-1074-AC-1", "FR-1074-AC-3")]
    pub(super) fn confirm(
        &mut self,
        proposal: Option<Proposal>,
        trace: &Trace<ModelTransition, ModelFinding>,
    ) {
        let (Some(run), Some(proposal)) = (self.run, proposal) else {
            return;
        };
        if proposal.matches(trace) {
            run.record(|stats| stats.matching_cases += 1);
        } else {
            self.buffered.clear();
            run.record(|stats| stats.mismatched_cases += 1);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn sampler() -> DefinitionRef {
        DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").unwrap()
    }

    fn key(label: &str) -> StateKey {
        StateKey::from_canonical_bytes(format!("\"{label}\"").into_bytes())
    }

    fn native_case(provenance: SampleProvenance) -> Trace<ModelTransition, ModelFinding> {
        let transition = ModelTransition::new(
            "\"step\"".to_owned(),
            None,
            Vec::new(),
            filament_canonical::Limits::new(256),
        )
        .unwrap();
        Trace {
            initial: key("0"),
            steps: vec![
                SimulationTraceStep {
                    transition: transition.clone(),
                    ordinal: 0,
                    key: key("1"),
                },
                SimulationTraceStep {
                    transition,
                    ordinal: 1,
                    key: key("2"),
                },
            ],
            findings: Vec::new(),
            provenance: Some(provenance),
        }
    }

    fn proposal(native: &Trace<ModelTransition, ModelFinding>) -> Proposal {
        Proposal {
            initial: native.initial.clone(),
            steps: native.steps.clone(),
            provenance: native.provenance.clone().unwrap(),
        }
    }

    #[test]
    #[trace("FR-1074-AC-1", "FR-1074-AC-3")]
    fn seeded_proposals_reject_forged_terminal_root_ordinal_and_key() {
        let native = native_case(SampleProvenance {
            seed: 51,
            trace: 23,
            sampler: sampler(),
            stopped: StopReason::StepLimit,
        });
        assert!(proposal(&native).matches(&native));
        for terminal in [StopReason::NoSuccessors, StopReason::StepLimit] {
            let mut claimed = proposal(&native);
            claimed.steps.truncate(1);
            claimed.provenance.stopped = terminal;
            assert!(!claimed.matches(&native));
        }

        let mut claimed = proposal(&native);
        claimed.initial = key("other-prescribed-root");
        assert!(!claimed.matches(&native));
        let mut claimed = proposal(&native);
        claimed.steps[1].ordinal = 0;
        assert!(!claimed.matches(&native));
        let mut claimed = proposal(&native);
        claimed.steps[1].key = key("other-successor");
        assert!(!claimed.matches(&native));

        let mut terminal = proposal(&native);
        terminal.provenance.stopped = StopReason::NoSuccessors;
        assert!(!terminal.matches(&native));
    }

    #[test]
    #[trace("FR-1074-AC-1", "FR-1074-AC-3")]
    fn seeded_proposals_validate_the_whole_window_or_return_nothing() {
        let sampler = sampler();
        let draw = Draw {
            sampler: &sampler,
            seed: 9,
            position_limit: 3,
            max_steps: 2,
            omitted: None,
        };
        let make = |trace| {
            proposal(&native_case(SampleProvenance {
                seed: draw.seed,
                trace,
                sampler: sampler.clone(),
                stopped: StopReason::StepLimit,
            }))
        };
        let expected = 5..7;
        let admitted =
            validate_window(vec![make(6), make(5)], expected.clone(), draw, 4096).unwrap();
        assert_eq!(
            admitted
                .iter()
                .map(|row| row.provenance.trace)
                .collect::<Vec<_>>(),
            [5, 6]
        );
        assert!(validate_window(vec![make(7), make(7)], 7..9, draw, 4096).is_none());
        assert!(validate_window(vec![make(7)], 7..9, draw, 4096).is_none());
        assert!(validate_window(vec![make(7), make(9)], 7..9, draw, 4096).is_none());
        assert!(validate_window(vec![make(7), make(8)], 7..9, draw, 1).is_none());
        let mut suffix = make(8);
        suffix.steps.push(suffix.steps[0].clone());
        assert!(validate_window(vec![make(7), suffix], 7..9, draw, 4096).is_none());
    }
}
