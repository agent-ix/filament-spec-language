// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed-sample bounded event proposals and native audit (FR-1073).

use filament_exact::Cancel;
use fsl_eval::automaton::StateId;
use fsl_eval::execution::walk::{WalkChunk, WALK_RANK_BITS, WALK_STATES, WALK_WORD_STEPS};
use ix_trace_rs::implements;

use super::{
    compile, false_extension_rejects, read_letter, Drawn, FormulaState, ModelSampler,
    MonitorVerdict, Reading, Sample, SampleHalt, Shared, TestSubject,
};

pub(super) const MAX_EVENT_LANES: usize = 256;

type Dispatch<'a> = dyn FnMut(WalkChunk<'_>, &Cancel) -> Result<Option<Vec<u32>>, ()> + 'a;
type Receiver<'a> = dyn FnMut(u64, Result<Drawn, SampleHalt>) -> bool + 'a;

/// Each bit is the one atom's exact native reading. A sample may end before
/// the formula horizon; only the native read knows the length to settle.
#[derive(Clone, Copy, Default)]
pub(super) struct EventLetters {
    bits: u32,
    len: usize,
    outside: bool,
}

impl EventLetters {
    pub(super) fn push(&mut self, truths: &[bool]) {
        if let [atom] = truths {
            if self.len < WALK_WORD_STEPS {
                self.bits |= u32::from(*atom) << self.len;
                self.len += 1;
                return;
            }
        }
        self.outside = true;
    }
}

struct EventPlan {
    rows: [[u32; 2]; WALK_STATES],
    settled: [bool; WALK_STATES],
    ranks: usize,
}

impl EventPlan {
    #[implements("FR-1073-AC-3")]
    fn prepare(shared: &Shared<'_, '_, '_>, cancel: &Cancel) -> Option<Self> {
        let Reading::Formula {
            formula,
            profile,
            horizon,
            timed_horizon: None,
            ..
        } = &shared.reading
        else {
            return None;
        };
        if shared.timed_system.is_some() || *horizon >= WALK_WORD_STEPS as u64 {
            return None;
        }
        let mut compiled = compile(formula, *profile, cancel.clone()).ok()?;
        if compiled.reads.len() != 1 {
            return None;
        }
        let monitor = &mut compiled.monitor;
        let initial = monitor.initial().ok()?;
        let mut states = Vec::with_capacity(WALK_STATES);
        states.push(initial);
        let mut successors = [[FormulaState::Running(initial); 2]; WALK_STATES];
        let mut rank = 0;
        while let Some(&from) = states.get(rank) {
            for (target, atom) in successors[rank].iter_mut().zip([false, true]) {
                *target = read_letter(monitor, from, &[atom]).ok()?;
                if let FormulaState::Running(next) = *target {
                    if !states.contains(&next) {
                        if states.len() == WALK_STATES {
                            return None;
                        }
                        states.push(next);
                    }
                }
            }
            rank += 1;
        }
        let mut rows = [[0; 2]; WALK_STATES];
        let mut settled = [false; WALK_STATES];
        for (slot, &from) in settled.iter_mut().zip(&states) {
            *slot = !false_extension_rejects(monitor, from).ok()?;
        }
        let mut ranks = states.len();
        for (row, next) in rows.iter_mut().zip(successors).take(states.len()) {
            for (target, successor) in row.iter_mut().zip(next) {
                *target = next_rank(successor, &states, &mut ranks, &mut settled)?;
            }
        }
        Some(Self {
            rows,
            settled,
            ranks,
        })
    }

    #[implements("FR-1073-AC-3")]
    fn audit(
        &self,
        lanes: &mut [ObservedEvent],
        cancel: &Cancel,
        dispatch: &mut Dispatch<'_>,
    ) -> Result<bool, ()> {
        let mut steps = 0;
        let mut input = Vec::new();
        input.try_reserve_exact(lanes.len()).map_err(|_| ())?;
        for (_, draw, letters) in lanes.iter() {
            let (
                Ok(Drawn {
                    sample: Sample::Event(_),
                    ..
                }),
                Some(letters),
            ) = (draw, letters)
            else {
                // The native event did not produce a complete Boolean sample.
                // Preserve that typed result and its existing ordered stop.
                return Ok(false);
            };
            if letters.len == 0 || letters.outside {
                return Ok(false);
            }
            steps = steps.max(letters.len);
            // Rank zero is the checked monitor's initial state.
            input.push(letters.bits << WALK_RANK_BITS);
        }
        let steps = u32::try_from(steps).map_err(|_| ())?;
        let chunk = WalkChunk::from_rows(self.rows, &input, steps).ok_or(())?;
        let reply = dispatch(chunk, cancel);
        if cancel.poll() {
            return Ok(false);
        }
        let Some(output) = reply? else {
            return Ok(false);
        };
        if !chunk.valid_output(&output, self.ranks) {
            return Err(());
        }
        for ((_, draw, letters), word) in lanes.iter_mut().zip(output) {
            let (
                Ok(Drawn {
                    sample: Sample::Event(expected),
                    ..
                }),
                Some(letters),
            ) = (draw, letters)
            else {
                return Err(());
            };
            let rank = chunk.output_rank(word, letters.len - 1).ok_or(())?;
            let proposed = self.settled[rank];
            if proposed != *expected {
                return Err(());
            }
            *expected = proposed;
        }
        Ok(true)
    }
}

type ObservedEvent = (u64, Result<Drawn, SampleHalt>, Option<EventLetters>);

fn next_rank(
    state: FormulaState,
    live: &[StateId],
    ranks: &mut usize,
    settled: &mut [bool; WALK_STATES],
) -> Option<u32> {
    let rank = match state {
        FormulaState::Running(next) => live.iter().position(|&state| state == next)?,
        FormulaState::Decided(verdict) => {
            let holds = verdict == MonitorVerdict::Accept;
            // EN-4 ends the sample at the first decided letter. At that last
            // position a verdict can share a rank with an equal false-tail
            // result. No proposal is read beyond its native sample length.
            if let Some(rank) = settled[..*ranks].iter().position(|&value| value == holds) {
                rank
            } else {
                let rank = *ranks;
                *settled.get_mut(rank)? = holds;
                *ranks += 1;
                rank
            }
        }
    };
    u32::try_from(rank).ok()
}

/// An in-process provider associated with one EN-4 run. Preparation is lazy
/// so a method or budget preflight refusal draws and dispatches nothing.
pub(super) struct EventProbe<'a> {
    dispatch: &'a mut Dispatch<'a>,
    plan: Option<EventPlan>,
}

impl<'a> EventProbe<'a> {
    pub(super) fn new(dispatch: &'a mut Dispatch<'a>) -> Self {
        Self {
            dispatch,
            plan: None,
        }
    }

    /// Return whether to keep the provider for the next batch.
    #[implements("FR-1073-AC-1", "FR-1073-AC-3")]
    pub(super) fn sample_batch(
        &mut self,
        model: &mut ModelSampler<'_, '_, '_, '_>,
        test: &TestSubject,
        seed: u64,
        traces: &[u64],
        cancel: &Cancel,
        receive: &mut Receiver<'_>,
    ) -> bool {
        if traces.is_empty() || cancel.poll() {
            return false;
        }
        if self.plan.is_none() {
            // The monitor is independently prepared from the same checked
            // formula. The sampler still interprets that formula as usual.
            self.plan = EventPlan::prepare(&model.shared.borrow(), cancel);
        }
        let mut lanes = Vec::new();
        let Some(plan) = self
            .plan
            .as_ref()
            .filter(|_| lanes.try_reserve_exact(traces.len()).is_ok())
        else {
            model.sample_native_batch(
                test,
                seed,
                traces,
                cancel,
                false,
                &mut |trace, result, _| receive(trace, result),
            );
            return false;
        };
        model.sample_native_batch(
            test,
            seed,
            traces,
            cancel,
            true,
            &mut |trace, draw, letters| {
                lanes.push((trace, draw, letters));
                true
            },
        );
        if traces.windows(2).any(|pair| pair[0] >= pair[1])
            || lanes
                .iter()
                .map(|(trace, _, _)| *trace)
                .ne(traces.iter().copied().take(lanes.len()))
        {
            return false;
        }
        let keep = if lanes.len() == traces.len() && !cancel.poll() {
            match plan.audit(&mut lanes, cancel, self.dispatch) {
                Ok(used) => used,
                Err(()) => return false,
            }
        } else {
            false
        };
        // The existing ordered callback owns the acknowledged prefix.
        for (trace, draw, _) in lanes {
            if !receive(trace, draw) {
                break;
            }
        }
        keep
    }
}
