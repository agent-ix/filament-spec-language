// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-4's reading of one timed run (FR-254): the run is `fsl-eval`'s sampled
//! run, and each formula and measure is read from its positions by the
//! reference evaluator (ADR-038 RL-1).

use filament_checked::model::probabilistic::CheckedPredicate;
use filament_checked::model::probabilistic::CheckedTemporalFormula;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNode;
use filament_checked::model::temporal::FormulaNodeId as EvaluatorFormulaNodeId;
use filament_checked::model::temporal::FormulaNodeId;
use filament_checked::model::temporal::UnaryTemporal;
use filament_exact::{Cancel, Integer, Meter, ObjectReference, Rational};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::simulation::model::{
    sample_timed_from, ClockValuation, ModelSystem, PredicateReading, TimedRaceStop, TimedReading,
    TimedSample, TimedSampleStop, TimedState, TimedStop, TimedSystem, WindowStart,
};
use fsl_eval::simulation::{
    replay_timed_record, ChoicePoint, ExpansionStop, SampleEnd, SampledDisagreement,
    SampledReplayRefusal, SampledStep, TimedRecord, TimedReplay,
};
use fsl_eval::temporal::{
    evaluate_timed_formula_at, idle_tail_fraction, idle_tail_stutters, timed_accumulate,
    timed_delay_fraction, timed_elapsed, timed_fraction, timed_steps, timed_weighted_fraction,
    AtomReading, LetterStop, MeasureReading, TemporalLetters, TemporalOutcome, TemporalPosition,
    TimedTrace, UndefinedCause,
};
use fsl_foundation::walk::{fold, Entered, Flow, Fold, Kids};
use fsl_replay_base::model_check::counterexample::{
    ClaimPredicate, UndefinedEvaluation, UndefinedLocus, UndefinedSite,
};
use fsl_replay_base::result::terminal_data::{IdleTailReason, IdleTailUndecided};
use fsl_replay_base::statistical::claim::MeasureValue;
use ix_trace_rs::implements;

use super::idle_clock::{activated_reading, monotone, settled_over, Monotone};
use super::{broken, compares, judged, magnitude, undecided, Ended, Reading, Shared, Truths};
use crate::statistical::{Drawn, Sample, SampleHalt, TestSubject, UnitFraction};

/// The halt of a refused timed sample, or `None` where a tick subject's step
/// has an undecided successor, which ends a sample as a sample.
fn sample_halt(
    stop: TimedSampleStop,
    max_sample_steps: u64,
) -> Result<Option<TimedSample>, SampleHalt> {
    Err(match stop {
        TimedSampleStop::Race(TimedRaceStop::NoGridDelay) => return Ok(None),
        TimedSampleStop::Race(TimedRaceStop::NotStochastic { state, identity }) => {
            SampleHalt::NotStochastic { state, identity }
        }
        TimedSampleStop::Race(TimedRaceStop::Timed(TimedStop::Expansion(stop))) => {
            SampleHalt::Expansion(stop)
        }
        TimedSampleStop::MaxSampleSteps => SampleHalt::MaxSampleSteps {
            value: max_sample_steps,
        },
        TimedSampleStop::Step(stop) => match Ended::from(*stop) {
            Ended::Halt(halt) => halt,
            // Timed windows keep an undefined guard undecided (QSL-3546).
            Ended::Undecided | Ended::Contract(_) => return Ok(None),
        },
        // Only an unbounded walk meets a time-lock, and it counts it as 0.
        TimedSampleStop::TimeLockedSample { .. } | TimedSampleStop::Race(_) => broken(),
    })
}

/// `sample` read as `reading`, with the steps the run took and its end.
fn drawn(run: TimedSample, reading: Sample) -> Drawn {
    Drawn {
        sample: reading,
        steps: run.steps,
        end: Some(run.end),
    }
}

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

/// The atoms of a claim formula, each read by `read`.
struct FormulaLetters<F>(F);

impl<F: FnMut(EvaluatorFormulaNodeId, usize) -> AtomReading> TemporalLetters for FormulaLetters<F> {
    fn atom(
        &mut self,
        atom: EvaluatorFormulaNodeId,
        position: TemporalPosition,
        _meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        // An index past `usize` names no position of the run.
        let position = usize::try_from(position.index()).unwrap_or(usize::MAX);
        Ok((self.0)(atom, position))
    }

    fn activation(
        &mut self,
        _position: TemporalPosition,
        _meter: &mut Meter,
    ) -> Result<AtomReading, LetterStop> {
        // A claim's formula carries no activation of its own.
        Err(LetterStop::Fault(InternalFault::new(
            "statistical",
            "claim-formula-has-no-activation",
        )))
    }
}

/// The window a timed claim reads: its length, and the predicate whose first
/// position starts it, or `None` where it starts at the first position.
pub(super) struct TimedWindow<'c> {
    pub(super) within: Rational,
    pub(super) starts: Option<&'c CheckedPredicate>,
}

/// A timed claim's window start (FSpec FR-420 "Windows on an idle tail"):
/// its start predicate under its `over` binding, read at each position's
/// clocks, and the first stop a reading met, which ends the sample.
struct ClaimStart<'r, 's, 'a> {
    system: &'r ModelSystem<'s>,
    timed: &'r TimedSystem<'s, 'a>,
    predicate: Option<&'r CheckedPredicate>,
    over: Option<&'r ObjectReference>,
    stopped: Option<ExpansionStop>,
}

impl ClaimStart<'_, '_, '_> {
    #[implements("FR-191-AC-8")]
    fn reading(
        &mut self,
        predicate: &CheckedPredicate,
        state: &TimedState,
    ) -> Option<TimedReading> {
        match self.system.with_probability_admission(|| {
            self.timed.claim_readings(state, &[(predicate, self.over)])
        }) {
            Ok(Ok(mut readings)) => readings.pop(),
            Ok(Err(stop)) | Err(stop) => {
                self.stopped.get_or_insert(stop);
                None
            }
        }
    }
}

impl WindowStart for ClaimStart<'_, '_, '_> {
    /// A position where the predicate has no truth value starts the window:
    /// the reading stops there.
    fn starts(&mut self, state: &TimedState) -> bool {
        let Some(predicate) = self.predicate else {
            return true;
        };
        self.reading(predicate, state)
            .is_none_or(|reading| !matches!(reading.at(state.clocks()), PredicateReading::False))
    }

    fn can_start_on_idle_tail(&mut self, state: &TimedState) -> bool {
        let Some(predicate) = self.predicate else {
            return true;
        };
        if !predicate.reads_clock() {
            return false;
        }
        self.reading(predicate, state)
            .and_then(|reading| reading.holds_after(state.clocks()))
            .is_some_and(|delays| !delays.is_empty())
    }
}

/// What replaying a recorded timed run gives: the claim read on the replayed
/// run, or where the record disagrees with it.
pub(super) enum Replayed {
    Read(Box<Drawn>),
    Disagrees(SampledDisagreement),
}

/// Why a recorded timed run could not be replayed and read.
pub(super) enum ReplayHalt {
    /// The record is one the subject does not admit, or the subject stopped.
    Refused(SampledReplayRefusal),
    /// The claim could not be read on the replayed run.
    Halt(SampleHalt),
}

impl From<SampleHalt> for ReplayHalt {
    fn from(halt: SampleHalt) -> Self {
        Self::Halt(halt)
    }
}

impl<'c> Shared<'_, '_, 'c> {
    /// The window of a timed claim, or `None` for an untimed claim.
    pub(super) fn timed_window(&self) -> Option<TimedWindow<'c>> {
        match &self.reading {
            Reading::Formula {
                timed_horizon: Some(horizon),
                ..
            } => Some(TimedWindow {
                within: horizon.clone(),
                starts: None,
            }),
            Reading::Measure { measure, .. } => {
                measure.timed_within.as_ref().map(|within| TimedWindow {
                    within: within.clone(),
                    starts: measure.elapsed.then_some(measure.from),
                })
            }
            Reading::Fraction { fraction, .. } => {
                fraction.timed_window().map(|within| TimedWindow {
                    within: within.clone(),
                    starts: None,
                })
            }
            Reading::Formula { .. } | Reading::LongRun { .. } => None,
        }
    }
}

impl Shared<'_, '_, '_> {
    /// `test`'s initial timed state.
    fn timed_initial(&self, test: &TestSubject) -> Result<TimedState, SampleHalt> {
        let timed = self.timed_system.as_ref().ok_or_else(broken)?;
        timed
            .initial()
            .map_err(SampleHalt::Expansion)?
            .into_iter()
            .nth(usize::try_from(test.initial).unwrap_or(usize::MAX))
            .ok_or_else(broken)
    }

    /// Run `run` with the rule that starts `window` at the first position
    /// where its predicate holds under `binding`, at that position's clocks,
    /// or has no truth value, or at the first position where there is no
    /// predicate; on an idle tail reached before the window started, a
    /// predicate that reads a clock can still start it where it holds after
    /// some delay. The writer and the replayer of a timed run share this one
    /// rule.
    #[implements("FR-191-AC-8")]
    fn with_window_start<R>(
        &self,
        binding: usize,
        window: &TimedWindow<'_>,
        run: impl FnOnce(&mut dyn WindowStart) -> R,
    ) -> Result<R, SampleHalt> {
        let timed = self.timed_system.as_ref().ok_or_else(broken)?;
        let mut start = ClaimStart {
            system: self.system,
            timed,
            predicate: window.starts,
            over: self.over(binding),
            stopped: None,
        };
        let ran = run(&mut start);
        match start.stopped {
            Some(stop) => Err(SampleHalt::Expansion(stop)),
            None => Ok(ran),
        }
    }

    /// The `over` binding of `binding`, `None` for a claim with no `over`.
    fn over(&self, binding: usize) -> Option<&ObjectReference> {
        self.bindings
            .get(binding)
            .and_then(|(_, over)| over.as_ref())
    }

    /// Each of `predicates` at `state`, at its own clocks.
    #[implements("FR-191-AC-8")]
    fn readings_at(
        &self,
        state: &TimedState,
        binding: usize,
        predicates: &[&CheckedPredicate],
    ) -> Result<Vec<TimedReading>, SampleHalt> {
        let timed = self.timed_system.as_ref().ok_or_else(broken)?;
        let over = self.over(binding);
        let predicates: Vec<_> = predicates
            .iter()
            .map(|predicate| (*predicate, over))
            .collect();
        self.system
            .with_probability_admission(|| timed.claim_readings(state, &predicates))
            .map_err(SampleHalt::Expansion)?
            .map_err(SampleHalt::Expansion)
    }

    /// Sample `test`'s timed run at `trace` through `window`. `None` where a
    /// tick subject's step has an undecided successor.
    #[implements("FR-254-AC-3")]
    #[implements("FR-254-AC-9")]
    fn timed_run(
        &self,
        test: &TestSubject,
        binding: usize,
        seed: u64,
        trace: u64,
        window: &TimedWindow<'_>,
    ) -> Result<Option<TimedSample>, SampleHalt> {
        let timed = self.timed_system.as_ref().ok_or_else(broken)?;
        let initial = self.timed_initial(test)?;
        if let Some(cause) = self.cancel.cause() {
            return Err(SampleHalt::Cancelled(cause));
        }
        let budget = self.timed_sampling.max_sample_steps;
        let run = self.with_window_start(binding, window, |starts_here| {
            sample_timed_from(
                timed,
                &initial,
                self.workload,
                ChoicePoint {
                    seed,
                    trace,
                    step: 0,
                    choice: 0,
                },
                self.timed_sampling.q,
                &window.within,
                starts_here,
                budget,
            )
        })?;
        match run {
            Ok(run) => Ok(Some(run)),
            Err(stop) => sample_halt(stop, budget),
        }
    }

    /// Draw `test`'s timed run at `trace` and read the claim on it.
    pub(super) fn timed_sample(
        &self,
        test: &TestSubject,
        binding: usize,
        seed: u64,
        trace: u64,
        window: &TimedWindow<'_>,
    ) -> Result<Drawn, SampleHalt> {
        match self.timed_run(test, binding, seed, trace, window)? {
            Some(run) => self.read_timed(binding, run, &window.within),
            None => Ok(undecided()),
        }
    }

    /// FSpec FR-410 "Witness replay": replay `test`'s recorded timed run at
    /// `trace` under `seed` and the grid `q` through `window`, with no
    /// sampler, and read the claim on the replayed run.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn replay_timed(
        &self,
        test: &TestSubject,
        binding: usize,
        seed: u64,
        trace: u64,
        q: u32,
        record: TimedRecord<'_>,
        window: &TimedWindow<'_>,
    ) -> Result<Replayed, ReplayHalt> {
        let timed = self.timed_system.as_ref().ok_or_else(broken)?;
        let initial = self.timed_initial(test)?;
        if let Some(cause) = self.cancel.cause() {
            return Err(SampleHalt::Cancelled(cause).into());
        }
        let replayed = self.with_window_start(binding, window, |starts_here| {
            replay_timed_record(
                timed,
                &initial,
                self.workload,
                ChoicePoint {
                    seed,
                    trace,
                    step: 0,
                    choice: 0,
                },
                q,
                record,
                &window.within,
                starts_here,
                self.cancel,
            )
        })?;
        match replayed.map_err(ReplayHalt::Refused)? {
            TimedReplay::Reproduced(run) => Ok(Replayed::Read(Box::new(self.read_timed(
                binding,
                *run,
                &window.within,
            )?))),
            TimedReplay::Disagrees(disagreement) => Ok(Replayed::Disagrees(disagreement)),
        }
    }

    /// The claim read on `run`, a timed run through a window of length
    /// `horizon`.
    fn read_timed(
        &self,
        binding: usize,
        run: TimedSample,
        horizon: &Rational,
    ) -> Result<Drawn, SampleHalt> {
        match &self.reading {
            Reading::Formula { formula, .. } => self.timed_formula(run, binding, formula),
            Reading::Measure { .. } => self.timed_measure(run, binding, horizon),
            Reading::Fraction { .. } => self.timed_fraction(run, binding, horizon),
            Reading::LongRun { .. } => Err(broken()),
        }
    }

    /// The meter of a reading: the run's length is bounded by its
    /// `max_sample_steps`, so the work of one reading is not.
    fn reading_meter(&self) -> Meter {
        let mut limits = self.system.meter_limits();
        limits.work_units = u64::MAX;
        limits.result_units = u64::MAX;
        Meter::new(limits)
    }

    /// The site of `run`'s position `position`, stamped `stamp`.
    fn site(
        &self,
        run: &TimedSample,
        position: usize,
        stamp: &Rational,
        locus: UndefinedLocus,
    ) -> Result<UndefinedSite, SampleHalt> {
        // A dense idle tail's stutter positions repeat the last state.
        let state = run
            .run
            .positions()
            .get(position)
            .unwrap_or_else(|| run.run.last())
            .state();
        Ok(UndefinedSite {
            position: u64::try_from(position).map_err(|_| broken())?,
            state_key: self
                .system
                .state_key(
                    state.discrete(),
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                )
                .map_err(|_| broken())?
                .1,
            locus,
            transition: None,
            time: Some(Box::new(
                fsl_replay_base::model_check::counterexample::TimedPoint {
                    stamp: stamp.clone(),
                    clocks: state.clocks().values().to_vec(),
                },
            )),
        })
    }

    /// The predicates `reads` names at `run`'s position `position`.
    fn truths_at(
        &self,
        run: &TimedSample,
        position: usize,
        binding: usize,
        reads: &[(UndefinedLocus, &CheckedPredicate)],
    ) -> Result<Truths, SampleHalt> {
        let at = run.run.positions().get(position).ok_or_else(broken)?;
        let (state, stamp) = (at.state(), at.stamp());
        let predicates: Vec<_> = reads.iter().map(|(_, read)| *read).collect();
        let readings = self.readings_at(state, binding, &predicates)?;
        let mut truths = Vec::with_capacity(readings.len());
        for ((locus, _), reading) in reads.iter().zip(readings) {
            match reading.at(state.clocks()) {
                PredicateReading::True => truths.push(true),
                PredicateReading::False => truths.push(false),
                PredicateReading::Undefined { cause, .. } => {
                    return Ok(Err(Box::new(UndefinedEvaluation {
                        site: self.site(run, position, stamp, locus.clone())?,
                        cause,
                    })));
                }
                PredicateReading::Refused(outcome) => {
                    return Err(SampleHalt::PredicateShared(outcome));
                }
            }
        }
        Ok(Ok(truths))
    }

    /// An `accumulate`, `steps` or `elapsed` measure within a time horizon
    /// (FSpec FR-407 "Time windows" and "Elapsed"). A stutter position has
    /// reward 0 and changes no predicate over the discrete state, so with
    /// such predicates every completion of a dense idle tail gives the same
    /// reading; one that reads a clock is read over every completion by
    /// [`Self::clock_tail_measure`]. A measure a time-lock leaves uncompleted
    /// is censored.
    #[implements("FR-254-AC-3")]
    #[implements("FR-254-AC-4")]
    #[implements("FR-254-AC-7")]
    #[implements("FR-254-AC-9")]
    fn timed_measure(
        &self,
        run: TimedSample,
        binding: usize,
        horizon: &Rational,
    ) -> Result<Drawn, SampleHalt> {
        let Reading::Measure { measure, judge } = &self.reading else {
            return Err(broken());
        };
        let reads = [
            (
                UndefinedLocus::ClaimPredicate(ClaimPredicate::From),
                measure.from,
            ),
            (
                UndefinedLocus::ClaimPredicate(ClaimPredicate::Until),
                measure.until,
            ),
        ];
        let (mut from, mut until) = (Vec::new(), Vec::new());
        let mut undefined = None;
        for position in 0..run.run.positions().len() {
            let truths = match self.truths_at(&run, position, binding, &reads)? {
                Ok(truths) => truths,
                Err(evaluation) => {
                    undefined = Some(*evaluation);
                    break;
                }
            };
            let [a, b] = truths[..] else {
                return Err(broken());
            };
            from.push(a);
            until.push(b);
        }
        // An undefined predicate leaves the positions before it, a prefix
        // that may still decide the measure.
        let timed = match &undefined {
            Some(_) if from.is_empty() => None,
            Some(_) => Some(TimedTrace::new(
                run.run
                    .positions()
                    .get(..from.len())
                    .ok_or_else(broken)?
                    .iter()
                    .map(|position| position.stamp().clone())
                    .collect(),
            )),
            None => Some(run.timed_trace()),
        };
        let origin = TemporalPosition::new(0);
        let mut meter = self.reading_meter();
        let reading = match timed {
            None => MeasureReading::Pending,
            Some(timed) => {
                let timed = timed.map_err(|_| broken())?;
                let read = match (measure.elapsed, measure.reward) {
                    (true, _) => timed_elapsed(&timed, origin, &from, &until, horizon, &mut meter),
                    (false, None) => {
                        timed_steps(&timed, origin, &from, &until, horizon, &mut meter)
                    }
                    (false, Some(name)) => {
                        // The reward of the step into each position; none
                        // leads into the first or into a stutter position.
                        let mut rewards = vec![zero()];
                        for step in &run.steps {
                            rewards.push(magnitude(step, name)?);
                        }
                        rewards.resize(run.run.positions().len(), zero());
                        timed_accumulate(
                            &timed, origin, &from, &until, &rewards, horizon, &mut meter,
                        )
                    }
                };
                read.map_err(|_| broken())?
            }
        };
        if undefined.is_none()
            && run.end == SampleEnd::DenseIdleTail
            && (measure.from.reads_clock() || measure.until.reads_clock())
            && !matches!(reading, MeasureReading::Value(_))
        {
            if let Some(sample) =
                self.clock_tail_measure(&run, binding, horizon, from.contains(&true))?
            {
                return Ok(drawn(run, sample));
            }
        }
        let sample = match (reading, undefined) {
            (MeasureReading::Value(value), _) => judged(
                judge,
                Some(MeasureValue::Value(value)),
                true,
                self.measure_horizon(measure),
            ),
            (_, Some(evaluation)) => Sample::Undefined(evaluation),
            (MeasureReading::Censored, None) => {
                judged(judge, None, true, self.measure_horizon(measure))
            }
            (MeasureReading::NotActivated, None) => {
                judged(judge, None, false, self.measure_horizon(measure))
            }
            // A finished run in which `A` never holds starts no `elapsed`
            // clock and gains no further position.
            (MeasureReading::Pending, None) if !from.contains(&true) => {
                judged(judge, None, false, self.measure_horizon(measure))
            }
            (
                MeasureReading::Pending | MeasureReading::NoWeight | MeasureReading::Incomplete(_),
                None,
            ) => return Err(broken()),
        };
        Ok(drawn(run, sample))
    }

    /// FSpec FR-420 "Windows on an idle tail" for a measure whose `A` or
    /// `B` reads a clock and that the sampled positions leave unfinished:
    /// its reading over every completion of the dense idle tail, or `None`
    /// where every completion reads as the sampled positions do. `started`
    /// is whether `A` held at a sampled position.
    ///
    /// With `A` not yet held, a completion activates at its first stutter
    /// position where `A` holds, a delay of `D`: `A`'s delays from the
    /// tail's first position, within the window's end for a `steps` or
    /// `accumulate` measure, whose window starts at the first position. An
    /// empty `D` is not activated on every completion. Otherwise, with `B`
    /// over the discrete state, `B` is constant on the tail, so every
    /// activated completion reads the same: the value 0 where `B` holds (no
    /// time passes, no step is taken and a stutter has reward 0), censored
    /// where it does not. That reading and the empty completion's,
    /// not activated, decide the sample, or differ and the run is not
    /// stochastic on its idle tail.
    ///
    /// With `B` reading a clock and holding after no delay of the window,
    /// every completion is censored as the sampled positions read it; where
    /// it holds after some, the reading is not decided yet (FR-254
    /// "Undecided completions").
    #[implements("FSpec-FR-410-AC-7")]
    fn clock_tail_measure(
        &self,
        run: &TimedSample,
        binding: usize,
        horizon: &Rational,
        started: bool,
    ) -> Result<Option<Sample>, SampleHalt> {
        let Reading::Measure { measure, judge } = &self.reading else {
            return Err(broken());
        };
        let last = run.run.last();
        let (tail, clocks) = (last.state(), last.state().clocks());
        let readings = self.readings_at(tail, binding, &[measure.from, measure.until])?;
        let [from, until] = &readings[..] else {
            return Err(broken());
        };
        let measure_horizon = self.measure_horizon(measure);
        // The delays from the tail's first position the window still holds.
        let window = match (&run.window_end, measure.elapsed) {
            (Some(end), _) => Some(end.sub(last.stamp())),
            (None, false) => Some(horizon.sub(last.stamp())),
            (None, true) => None,
        };
        let undecided = || {
            Ok(SampleHalt::IdleTailUndecided(IdleTailUndecided {
                state: self.tail_state(run)?,
                reason: IdleTailReason::ClockPredicate,
            }))
        };
        if started {
            if !measure.until.reads_clock() {
                return Ok(None);
            }
            let meets = until
                .holds_after(clocks)
                .ok_or_else(broken)?
                .up_to(window.as_ref());
            if meets.is_empty() {
                return Ok(None);
            }
            return Err(undecided()?);
        }
        let activates = from
            .holds_after(clocks)
            .ok_or_else(broken)?
            .up_to(window.as_ref());
        if activates.is_empty() {
            return Ok(Some(judged(
                judge,
                None,
                false,
                self.measure_horizon(measure),
            )));
        }
        if measure.until.reads_clock() {
            return Err(undecided()?);
        }
        let activated = match until.at(clocks) {
            PredicateReading::True => activated_reading(judge, true, measure_horizon.clone()),
            PredicateReading::False => activated_reading(judge, false, measure_horizon.clone()),
            // An activated completion reads `B` undefined where the empty
            // one reads nothing: the two differ.
            PredicateReading::Undefined { .. } => {
                return Err(SampleHalt::NotStochasticIdleTail {
                    state: self.tail_state(run)?,
                });
            }
            PredicateReading::Refused(outcome) => {
                return Err(SampleHalt::PredicateShared(outcome));
            }
        };
        match settled_over(judge, activated, measure_horizon) {
            Some(sample) => Ok(Some(sample)),
            None => Err(SampleHalt::NotStochasticIdleTail {
                state: self.tail_state(run)?,
            }),
        }
    }

    /// A fraction over the positions of a time window (FSpec FR-407
    /// "Fraction", "Time windows"). A run that ends in a time-lock counts 0,
    /// the value the exact route gives (FSpec FR-420-AC-19, FR-421-AC-14).
    #[implements("FR-254-AC-4")]
    #[implements("FR-254-AC-5")]
    #[implements("FR-254-AC-7")]
    #[implements("FR-254-AC-8")]
    #[implements("FSpec-FR-420-AC-19")]
    fn timed_fraction(
        &self,
        run: TimedSample,
        binding: usize,
        horizon: &Rational,
    ) -> Result<Drawn, SampleHalt> {
        let Reading::Fraction { fraction, event } = &self.reading else {
            return Err(broken());
        };
        let locked = matches!(run.end, SampleEnd::TimeLock { .. });
        let reads = [(
            UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
            fraction.predicate(),
        )];
        let mut holds = Vec::with_capacity(run.run.positions().len());
        for position in 0..run.run.positions().len() {
            match self.truths_at(&run, position, binding, &reads)? {
                Ok(truths) => holds.push(truths.first().copied().ok_or_else(broken)?),
                Err(undefined) => return Ok(drawn(run, Sample::Undefined(*undefined))),
            }
        }
        let timed = run.timed_trace().map_err(|_| broken())?;
        let origin = TemporalPosition::new(0);
        let mut meter = self.reading_meter();
        // The predicate's one truth on the stutter positions of a dense idle
        // tail inside the window: its truth at the tail's first position for
        // a predicate over the discrete state, its truth after every delay
        // of the window for one that reads a clock, `None` where that
        // changes over the window.
        let tail = match (run.end == SampleEnd::DenseIdleTail, locked) {
            (true, false) => self.tail_truth(&run, binding, horizon, &holds)?,
            _ => None,
        };
        let undecided = || {
            Ok(SampleHalt::IdleTailUndecided(IdleTailUndecided {
                state: self.tail_state(&run)?,
                reason: IdleTailReason::ClockPredicate,
            }))
        };
        let clocked = fraction.predicate().reads_clock() && run.end == SampleEnd::DenseIdleTail;
        let reading = match &fraction.weight() {
            // A locked run counts 0 in numerator and denominator under every
            // weighting (FR-420-AC-19).
            _ if locked => Ok(MeasureReading::Value(zero())),
            // A stutter weighs its delay: with a clock-reading predicate
            // the reading is decided only where the predicate is one truth
            // from the tail's first position on.
            Some(Weighting::Delay) if clocked && tail != holds.last().copied() => {
                return Err(undecided()?);
            }
            None if run.end == SampleEnd::DenseIdleTail => {
                let held = holds.iter().filter(|held| **held).count();
                let held = u64::try_from(held).map_err(|_| broken())?;
                let positions = u64::try_from(holds.len()).map_err(|_| broken())?;
                let Some(tail) = tail else {
                    return Err(undecided()?);
                };
                match idle_tail_fraction(held, positions, tail, event.as_ref()) {
                    Some(value) => Ok(MeasureReading::Value(value)),
                    None => {
                        return Err(SampleHalt::NotStochasticIdleTail {
                            state: self.tail_state(&run)?,
                        });
                    }
                }
            }
            None => timed_fraction(&timed, origin, &holds, horizon, &mut meter),
            // The step that leaves a position weighs it, even when it lands
            // after the window; a stutter weighs 0, so every completion of a
            // dense idle tail gives one value.
            Some(Weighting::Reward(name)) => {
                let crossing = match &run.end {
                    SampleEnd::Crossing(step) => Some(step.as_ref()),
                    SampleEnd::DenseIdleTail | SampleEnd::Complete | SampleEnd::TimeLock { .. } => {
                        None
                    }
                };
                let leaving: Vec<&SampledStep> = run.steps.iter().chain(crossing).collect();
                let mut weights = Vec::with_capacity(run.run.positions().len());
                for step in leaving {
                    weights.push(magnitude(step, name)?);
                }
                weights.resize(run.run.positions().len(), zero());
                timed_weighted_fraction(&timed, origin, &holds, &weights, horizon, &mut meter)
            }
            Some(Weighting::Delay) => {
                timed_delay_fraction(&timed, origin, &holds, horizon, &mut meter)
            }
        };
        let sample = match reading.map_err(|_| broken())? {
            MeasureReading::Value(value) => match event {
                Some(bound) => Sample::Event(compares(bound, &MeasureValue::Value(value))),
                None => Sample::Fraction(UnitFraction::try_from(value).map_err(|_| broken())?),
            },
            MeasureReading::NoWeight => {
                let position = run
                    .run
                    .positions()
                    .len()
                    .checked_sub(1)
                    .ok_or_else(broken)?;
                Sample::Undefined(UndefinedEvaluation {
                    site: self.site(
                        &run,
                        position,
                        run.run.last().stamp(),
                        UndefinedLocus::ClaimPredicate(ClaimPredicate::Target),
                    )?,
                    cause: UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
                })
            }
            MeasureReading::NotActivated
            | MeasureReading::Censored
            | MeasureReading::Pending
            | MeasureReading::Incomplete(_) => return Err(broken()),
        };
        Ok(drawn(run, sample))
    }

    /// The truth of the fraction's predicate at every stutter position of
    /// `run`'s dense idle tail inside the window `[0, horizon]`: the last
    /// sampled position's, `holds`' last, for a predicate over the discrete
    /// state; for one that reads a clock, its one truth after every delay
    /// of `(0, horizon - t0]`, `t0` the tail's first stamp, or `None` where
    /// a clock bound cuts that interval. The tail's first position itself is
    /// a sampled position, read at its own clocks.
    fn tail_truth(
        &self,
        run: &TimedSample,
        binding: usize,
        horizon: &Rational,
        holds: &[bool],
    ) -> Result<Option<bool>, SampleHalt> {
        let Reading::Fraction { fraction, .. } = &self.reading else {
            return Err(broken());
        };
        if !fraction.predicate().reads_clock() {
            return holds.last().copied().map(Some).ok_or_else(broken);
        }
        let last = run.run.last();
        let window = horizon.sub(last.stamp());
        let readings = self.readings_at(last.state(), binding, &[fraction.predicate()])?;
        Ok(readings
            .first()
            .ok_or_else(broken)?
            .constant_after(last.state().clocks(), Some(&window)))
    }

    /// The timed state at the first position of `run`'s idle tail.
    fn tail_state(&self, run: &TimedSample) -> Result<fsl_eval::simulation::StateKey, SampleHalt> {
        let timed = self.timed_system.as_ref().ok_or_else(broken)?;
        timed
            .state_key(run.run.last().state())
            .map_err(|_| broken())
    }

    /// A timed formula over the positions of its window. A delay is not a
    /// position (FSpec FR-421, FR-416), so only a stutter position can follow
    /// the sampled ones; on a dense idle tail the sample is read over every
    /// completion of the tail (FSpec FR-420 "Windows on an idle tail"). A
    /// formula with a `holds` atom that reads a clock is decided on the tail
    /// only where the sampled positions fix it: a formula whose temporal
    /// operators are all `eventually` under `and` and `or` that holds on
    /// them, or all `always` that fails on them, since a later position
    /// only adds a witness, or a counterexample. Otherwise it is not decided
    /// yet (FR-254 "Undecided completions"). A run that ends time-locked is
    /// read over the positions it has.
    #[implements("FR-254-AC-4")]
    #[implements("FR-254-AC-7")]
    #[implements("FR-254-AC-8")]
    fn timed_formula(
        &self,
        run: TimedSample,
        binding: usize,
        formula: &CheckedTemporalFormula,
    ) -> Result<Drawn, SampleHalt> {
        if run.end != SampleEnd::DenseIdleTail {
            let sample = self.completion(&run, binding, formula, &[])?;
            return Ok(drawn(run, sample));
        }
        let reads_clock = formula
            .formula()
            .nodes()
            .iter()
            .enumerate()
            .filter_map(|(node, _)| formula.condition(node))
            .any(CheckedPredicate::reads_clock);
        if reads_clock {
            let sample = self.completion(&run, binding, formula, &[])?;
            let fixed = matches!(
                (monotone(formula.formula()), &sample),
                (Some(Monotone::Rising), Sample::Event(true))
                    | (Some(Monotone::Falling), Sample::Event(false))
            );
            if fixed {
                return Ok(drawn(run, sample));
            }
            return Err(SampleHalt::IdleTailUndecided(IdleTailUndecided {
                state: self.tail_state(&run)?,
                reason: IdleTailReason::ClockPredicate,
            }));
        }
        // With no temporal operator inside another, a completion reads as the
        // choice of which interval pieces hold a stutter position.
        let end = run.window_end.as_ref().ok_or_else(broken)?;
        let Some(pieces) = idle_tail_stutters(formula.formula(), run.run.last().stamp(), end)
        else {
            if self
                .invariant_dense_tail_value(&run, binding, formula)?
                .is_some()
            {
                let sample = self.completion(&run, binding, formula, &[])?;
                if matches!(sample, Sample::Event(_)) {
                    if let Some(cause) = self.cancel.cause() {
                        return Err(SampleHalt::Cancelled(cause));
                    }
                    return Ok(drawn(run, sample));
                }
            }
            return Err(SampleHalt::IdleTailUndecided(IdleTailUndecided {
                state: self.tail_state(&run)?,
                reason: IdleTailReason::TimedFormula,
            }));
        };
        let mut agreed = self.completion(&run, binding, formula, &[])?;
        for choice in 1u32..(1u32 << pieces.len()) {
            if let Some(cause) = self.cancel.cause() {
                return Err(SampleHalt::Cancelled(cause));
            }
            let stutters: Vec<&Rational> = pieces
                .iter()
                .enumerate()
                .filter(|(piece, _)| choice & (1 << piece) != 0)
                .map(|(_, stamp)| stamp)
                .collect();
            let read = self.completion(&run, binding, formula, &stutters)?;
            match (&agreed, read) {
                (Sample::Event(first), Sample::Event(other)) if *first == other => {}
                (Sample::Undefined(_), Sample::Undefined(evaluation)) => {
                    agreed = Sample::Undefined(evaluation);
                }
                _ => {
                    return Err(SampleHalt::NotStochasticIdleTail {
                        state: self.tail_state(&run)?,
                    });
                }
            }
        }
        Ok(drawn(run, agreed))
    }

    /// Prove that adding any number of dense-tail stutters leaves a flat
    /// bounded formula unchanged. Always operands must be true in the idle
    /// state, and Eventually operands false; other operators are not proven.
    fn invariant_dense_tail_value(
        &self,
        run: &TimedSample,
        binding: usize,
        formula: &CheckedTemporalFormula,
    ) -> Result<Option<bool>, SampleHalt> {
        let over = self
            .bindings
            .get(binding)
            .and_then(|(_, over)| over.as_ref());
        // A `holds` atom's reading in the idle state; `None` where it is
        // undefined or refused.
        let holds = |id: FormulaNodeId| {
            let Some(predicate) = formula.condition(id.index()) else {
                return Err(broken());
            };
            let readings = match self.system.state_predicates_with_cancel(
                run.run.last().state().discrete(),
                &[(predicate, over)],
                self.cancel,
            ) {
                Ok(readings) => readings,
                Err(stop) => {
                    return Err(self
                        .cancel
                        .cause()
                        .map_or(SampleHalt::Expansion(stop), SampleHalt::Cancelled));
                }
            };
            Ok(match readings.first() {
                Some(PredicateReading::True) => Some(true),
                Some(PredicateReading::False) => Some(false),
                Some(PredicateReading::Undefined { .. } | PredicateReading::Refused(_)) | None => {
                    None
                }
            })
        };
        let mut tail = TailInvariant {
            idle: IdleState {
                nodes: formula.formula().nodes(),
                cancel: self.cancel,
                holds: &holds,
            },
            saw_temporal: false,
        };
        let invariant = fold(&mut tail, formula.formula().root())?;
        Ok((invariant && tail.saw_temporal).then_some(true))
    }

    /// `formula` over `run`'s positions followed by stutter positions at
    /// `stutters`, in ascending order, read by the reference evaluator as a
    /// trace complete through the window's end. Each position's atoms are
    /// read at its own clocks; a stutter position's are the idle tail's
    /// first clocks advanced to its stamp.
    fn completion(
        &self,
        run: &TimedSample,
        binding: usize,
        formula: &CheckedTemporalFormula,
        stutters: &[&Rational],
    ) -> Result<Sample, SampleHalt> {
        if run.window_end.is_none() {
            return Err(broken());
        }
        let timed = run.completion(stutters).map_err(|_| broken())?;
        let mut failure = None;
        let mut first_undefined = None;
        // A reading that fails stops the sample below, whatever it returns
        // here.
        let unread = || {
            AtomReading::Undefined(UndefinedCause::Kernel(
                filament_exact::Undefined::DivisionByZero,
            ))
        };
        let last = run.run.last();
        let mut letters = FormulaLetters(|atom: EvaluatorFormulaNodeId, position: usize| {
            let (state, clocks) = match run.run.positions().get(position) {
                Some(at) => (at.state(), None),
                None => {
                    let Some(stamp) = timed.stamps().get(position) else {
                        failure = Some(broken());
                        return unread();
                    };
                    (
                        last.state(),
                        Some(last.state().clocks().delayed(&stamp.sub(last.stamp()))),
                    )
                }
            };
            let Some(predicate) = formula.condition(atom.index()) else {
                failure = Some(broken());
                return unread();
            };
            let readings = match self.readings_at(state, binding, &[predicate]) {
                Ok(readings) => readings,
                Err(halt) => {
                    failure = Some(halt);
                    return unread();
                }
            };
            let clocks: &ClockValuation = clocks.as_ref().unwrap_or_else(|| state.clocks());
            let reading = readings
                .into_iter()
                .next()
                .map(|reading| reading.at(clocks));
            match reading {
                Some(PredicateReading::True) => AtomReading::True,
                Some(PredicateReading::False) => AtomReading::False,
                Some(PredicateReading::Undefined { cause, .. }) => {
                    first_undefined
                        .get_or_insert((position, FormulaNodeId::from_arena_index(atom.index())));
                    AtomReading::Undefined(cause)
                }
                Some(PredicateReading::Refused(outcome)) => {
                    failure = Some(SampleHalt::PredicateShared(outcome));
                    unread()
                }
                None => {
                    failure = Some(broken());
                    unread()
                }
            }
        });
        let evaluator_formula = formula.formula();
        let outcome = evaluate_timed_formula_at(
            evaluator_formula,
            &timed,
            TemporalPosition::new(0),
            &mut letters,
            &mut self.reading_meter(),
        );
        if let Some(failure) = failure {
            return Err(failure);
        }
        Ok(match outcome.map_err(|_| broken())? {
            TemporalOutcome::Holds => Sample::Event(true),
            TemporalOutcome::Violated { .. } => Sample::Event(false),
            TemporalOutcome::Undefined(undefined) => {
                let (position, atom) = first_undefined.ok_or_else(broken)?;
                let stamp = timed.stamps().get(position).ok_or_else(broken)?;
                Sample::Undefined(UndefinedEvaluation {
                    site: self.site(run, position, stamp, UndefinedLocus::Atom(atom))?,
                    cause: undefined.cause,
                })
            }
            TemporalOutcome::Pending
            | TemporalOutcome::InsufficientData(_)
            | TemporalOutcome::MissingFairnessPremise { .. }
            | TemporalOutcome::Incomplete(_)
            | TemporalOutcome::WindowLimitReached(_) => return Err(broken()),
            TemporalOutcome::FamilyIncomplete(cause) => {
                return Err(SampleHalt::FamilyIncomplete(cause));
            }
            TemporalOutcome::FamilyIncompleteShared(cause) => {
                return Err(SampleHalt::FamilyIncompleteShared(cause))
            }
        })
    }
}

/// A flat formula read in the idle state of a dense tail: its arena, the
/// cancel polled before each node, and the reading of each `holds` atom
/// (`None` where it is undefined or refused).
struct IdleState<'f> {
    nodes: &'f [FormulaNode],
    cancel: &'f Cancel,
    holds: &'f dyn Fn(FormulaNodeId) -> Result<Option<bool>, SampleHalt>,
}

impl IdleState<'_> {
    /// The node `id`, after polling for a cancel.
    fn node(&self, id: FormulaNodeId) -> Result<&FormulaNode, SampleHalt> {
        if let Some(cause) = self.cancel.cause() {
            return Err(SampleHalt::Cancelled(cause));
        }
        self.nodes.get(id.index()).ok_or_else(broken)
    }

    /// The truth of the state formula at `id` in the idle state: `None` when
    /// an atom below it is undefined or refused, or it holds a temporal or
    /// aggregate operator. Every operand is read, left before right, and the
    /// first `None` ends the read.
    fn value(&self, id: FormulaNodeId) -> Result<Option<bool>, SampleHalt> {
        match fold(&mut IdleValue(self), id) {
            Ok(value) => Ok(Some(value)),
            Err(IdleStop::Undecided) => Ok(None),
            Err(IdleStop::Halt(halt)) => Err(halt),
        }
    }
}

/// Why [`IdleValue`] stopped before a value.
enum IdleStop {
    /// An atom is undefined or refused, or an operator is not a state one.
    Undecided,
    Halt(SampleHalt),
}

/// A Boolean operator of a state formula.
#[derive(Clone, Copy)]
enum Connective {
    Not,
    And,
    Or,
    Implies,
}

/// [`IdleState::value`] on an explicit heap stack, so a state formula of
/// any depth is read on a small fixed native stack.
struct IdleValue<'s, 'f>(&'s IdleState<'f>);

impl Fold for IdleValue<'_, '_> {
    type Node = FormulaNodeId;
    type Frame = Connective;
    type Out = bool;
    type Err = IdleStop;

    fn enter(
        &mut self,
        id: FormulaNodeId,
        kids: &mut Kids<'_, '_, FormulaNodeId>,
    ) -> Result<Entered<Connective, bool>, IdleStop> {
        let node = self.0.node(id).map_err(IdleStop::Halt)?;
        let (connective, operands) = match node {
            FormulaNode::Constant(value) => return Ok(Entered::Done(*value)),
            FormulaNode::Holds => {
                return match (self.0.holds)(id) {
                    Ok(Some(value)) => Ok(Entered::Done(value)),
                    Ok(None) => Err(IdleStop::Undecided),
                    Err(halt) => Err(IdleStop::Halt(halt)),
                }
            }
            FormulaNode::Not(operand) => (Connective::Not, [Some(*operand), None]),
            FormulaNode::And(left, right) => (Connective::And, [Some(*left), Some(*right)]),
            FormulaNode::Or(left, right) => (Connective::Or, [Some(*left), Some(*right)]),
            FormulaNode::Implies(left, right) => (Connective::Implies, [Some(*left), Some(*right)]),
            FormulaNode::Aggregate | FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => {
                return Err(IdleStop::Undecided)
            }
        };
        kids.extend(operands.into_iter().flatten());
        Ok(Entered::Open(connective))
    }

    fn exit(&mut self, connective: Connective, kids: &mut [bool]) -> Result<bool, IdleStop> {
        match (connective, kids) {
            (Connective::Not, [operand]) => Ok(!*operand),
            (Connective::And, [left, right]) => Ok(*left && *right),
            (Connective::Or, [left, right]) => Ok(*left || *right),
            (Connective::Implies, [left, right]) => Ok(!*left || *right),
            _ => Err(IdleStop::Halt(broken())),
        }
    }
}

/// Whether a flat bounded formula is invariant under dense-tail stutters:
/// each timed `always` operand true in the idle state, each timed
/// `eventually` operand false, and every connective an `and` of its operands
/// (a `not` passes its operand's answer on). `saw_temporal` records whether
/// any timed operator was proven. An operand is not read once a left one
/// answers `false`; the formula is walked on an explicit heap stack, so a
/// formula of any depth is read on a small fixed native stack.
struct TailInvariant<'f> {
    idle: IdleState<'f>,
    saw_temporal: bool,
}

/// How [`TailInvariant`] combines a node's operands.
#[derive(Clone, Copy)]
enum Passes {
    /// A `not`: its operand's answer.
    Through,
    /// `and`, `or` and `implies`: both operands, the right one only when the
    /// left answered `true`.
    Both,
}

impl Fold for TailInvariant<'_> {
    type Node = FormulaNodeId;
    type Frame = Passes;
    type Out = bool;
    type Err = SampleHalt;

    fn enter(
        &mut self,
        id: FormulaNodeId,
        kids: &mut Kids<'_, '_, FormulaNodeId>,
    ) -> Result<Entered<Passes, bool>, SampleHalt> {
        let node = self.idle.node(id)?;
        Ok(match node {
            FormulaNode::Constant(_) | FormulaNode::Holds => Entered::Done(true),
            FormulaNode::Not(operand) => {
                kids.push(*operand);
                Entered::Open(Passes::Through)
            }
            FormulaNode::And(left, right)
            | FormulaNode::Or(left, right)
            | FormulaNode::Implies(left, right) => {
                kids.extend([*left, *right]);
                Entered::Open(Passes::Both)
            }
            FormulaNode::Unary {
                operator: operator @ (UnaryTemporal::Always | UnaryTemporal::Eventually),
                interval: Some(CheckedInterval::Timed(_)),
                operand,
            } => {
                let operator = *operator;
                let Some(tail) = self.idle.value(*operand)? else {
                    return Ok(Entered::Done(false));
                };
                self.saw_temporal = true;
                Entered::Done(match operator {
                    UnaryTemporal::Always => tail,
                    _ => !tail,
                })
            }
            FormulaNode::Aggregate | FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => {
                Entered::Done(false)
            }
        })
    }

    fn after_child(&mut self, _: &mut Passes, answer: &bool) -> Result<Flow, SampleHalt> {
        Ok(if *answer { Flow::Continue } else { Flow::Skip })
    }

    fn exit(&mut self, _: Passes, kids: &mut [bool]) -> Result<bool, SampleHalt> {
        Ok(kids.iter().all(|answer| *answer))
    }
}

#[cfg(test)]
mod idle_tail_tests {
    use std::cell::RefCell;

    use filament_exact::CancelCause;
    use filament_semantic_value::bound::TimedInterval;
    use fsl_foundation::source::Span;
    use ix_trace_rs::trace;

    use super::*;

    const SPAN: Span = Span { start: 0, end: 0 };

    /// The recursive state read [`IdleState::value`] replaces, kept as its
    /// oracle.
    fn value_recursive(
        idle: &IdleState<'_>,
        id: FormulaNodeId,
    ) -> Result<Option<bool>, SampleHalt> {
        if let Some(cause) = idle.cancel.cause() {
            return Err(SampleHalt::Cancelled(cause));
        }
        let Some(node) = idle.nodes.get(id.index()) else {
            return Err(broken());
        };
        let value = match node {
            FormulaNode::Constant(value) => *value,
            FormulaNode::Holds { .. } => match (idle.holds)(id)? {
                Some(value) => value,
                None => return Ok(None),
            },
            FormulaNode::Not(operand) => {
                let Some(value) = value_recursive(idle, *operand)? else {
                    return Ok(None);
                };
                !value
            }
            FormulaNode::And(left, right) => {
                let Some(left) = value_recursive(idle, *left)? else {
                    return Ok(None);
                };
                let Some(right) = value_recursive(idle, *right)? else {
                    return Ok(None);
                };
                left && right
            }
            FormulaNode::Or(left, right) => {
                let Some(left) = value_recursive(idle, *left)? else {
                    return Ok(None);
                };
                let Some(right) = value_recursive(idle, *right)? else {
                    return Ok(None);
                };
                left || right
            }
            FormulaNode::Implies(left, right) => {
                let Some(left) = value_recursive(idle, *left)? else {
                    return Ok(None);
                };
                let Some(right) = value_recursive(idle, *right)? else {
                    return Ok(None);
                };
                !left || right
            }
            FormulaNode::Aggregate { .. }
            | FormulaNode::Unary { .. }
            | FormulaNode::Binary { .. } => return Ok(None),
        };
        Ok(Some(value))
    }

    /// The recursive invariance read [`TailInvariant`] replaces, kept as its
    /// oracle.
    fn invariant_recursive(
        idle: &IdleState<'_>,
        id: FormulaNodeId,
        saw_temporal: &mut bool,
    ) -> Result<bool, SampleHalt> {
        if let Some(cause) = idle.cancel.cause() {
            return Err(SampleHalt::Cancelled(cause));
        }
        let Some(node) = idle.nodes.get(id.index()) else {
            return Err(broken());
        };
        match node {
            FormulaNode::Constant(_) | FormulaNode::Holds { .. } => Ok(true),
            FormulaNode::Not(operand) => invariant_recursive(idle, *operand, saw_temporal),
            FormulaNode::And(left, right)
            | FormulaNode::Or(left, right)
            | FormulaNode::Implies(left, right) => {
                Ok(invariant_recursive(idle, *left, saw_temporal)?
                    && invariant_recursive(idle, *right, saw_temporal)?)
            }
            FormulaNode::Unary {
                operator: UnaryTemporal::Always | UnaryTemporal::Eventually,
                interval: Some(CheckedInterval::Timed(_)),
                operand,
            } => {
                let Some(tail) = value_recursive(idle, *operand)? else {
                    return Ok(false);
                };
                *saw_temporal = true;
                Ok(match node {
                    FormulaNode::Unary {
                        operator: UnaryTemporal::Always,
                        ..
                    } => tail,
                    _ => !tail,
                })
            }
            FormulaNode::Aggregate { .. }
            | FormulaNode::Unary { .. }
            | FormulaNode::Binary { .. } => Ok(false),
        }
    }

    fn id(index: usize) -> FormulaNodeId {
        FormulaNodeId::from_arena_index(index)
    }

    fn timed(operator: UnaryTemporal, operand: usize) -> FormulaNode {
        FormulaNode::Unary {
            operator,
            interval: Some(CheckedInterval::Timed(
                TimedInterval::unbounded(Rational::from_integer(Integer::zero()), true)
                    .expect("a zero lower bound is admitted"),
            )),
            operand: id(operand),
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    /// A random formula of at most `depth` levels, children before their
    /// parent; one reference in about fifty names no node.
    fn random(rng: &mut Rng, nodes: &mut Vec<FormulaNode>, depth: usize) -> usize {
        let child = |rng: &mut Rng, nodes: &mut Vec<FormulaNode>| {
            if rng.below(50) == 0 {
                usize::MAX
            } else {
                random(rng, nodes, depth - 1)
            }
        };
        let choice = if depth == 0 {
            rng.below(4)
        } else {
            rng.below(13)
        };
        let node = match choice {
            0 => FormulaNode::Constant(rng.below(2) == 0),
            1 | 2 => FormulaNode::Holds,
            3 => FormulaNode::Aggregate,
            4 => FormulaNode::Not(id(child(rng, nodes))),
            5 => FormulaNode::Implies(id(child(rng, nodes)), id(child(rng, nodes))),
            6 | 7 => FormulaNode::And(id(child(rng, nodes)), id(child(rng, nodes))),
            8 => FormulaNode::Or(id(child(rng, nodes)), id(child(rng, nodes))),
            9 | 10 => {
                let operator = [UnaryTemporal::Always, UnaryTemporal::Eventually][rng.below(2)];
                timed(operator, child(rng, nodes))
            }
            11 => FormulaNode::Unary {
                operator: UnaryTemporal::Once,
                interval: None,
                operand: id(child(rng, nodes)),
            },
            _ => timed(UnaryTemporal::Historically, child(rng, nodes)),
        };
        nodes.push(node);
        nodes.len() - 1
    }

    /// What reading an atom gives in a random case.
    #[derive(Clone)]
    enum Atom {
        Reads(Option<bool>),
        Halts,
        /// Reads `true` and cancels the run.
        Cancels,
    }

    /// One read of `formula` from `root` by `read`, with the atoms it read in
    /// order: the result, `saw_temporal` and the read order.
    fn read<T>(
        nodes: &[FormulaNode],
        atoms: &[Atom],
        read: impl FnOnce(&IdleState<'_>) -> T,
    ) -> (T, Vec<usize>) {
        let cancel = Cancel::new();
        let order = RefCell::new(Vec::new());
        let holds = |at: FormulaNodeId| {
            order.borrow_mut().push(at.index());
            match &atoms[at.index() % atoms.len()] {
                Atom::Reads(reading) => Ok(*reading),
                Atom::Halts => Err(SampleHalt::Cancelled(CancelCause::Deadline)),
                Atom::Cancels => {
                    cancel.cancel(CancelCause::Requested);
                    Ok(Some(true))
                }
            }
        };
        let idle = IdleState {
            nodes,
            cancel: &cancel,
            holds: &holds,
        };
        let result = read(&idle);
        (result, order.into_inner())
    }

    fn assert_read_result<T: std::fmt::Debug + PartialEq>(
        actual: &Result<T, SampleHalt>,
        expected: &Result<T, SampleHalt>,
    ) {
        match (actual, expected) {
            (Ok(actual), Ok(expected)) => assert_eq!(actual, expected),
            (Err(SampleHalt::Cancelled(actual)), Err(SampleHalt::Cancelled(expected))) => {
                assert_eq!(actual, expected);
            }
            (Err(SampleHalt::Expansion(actual)), Err(SampleHalt::Expansion(expected))) => {
                let fsl_eval::simulation::ExpansionStop {
                    cause: actual_cause,
                    limit: actual_limit,
                    allocation_requested: actual_allocation,
                } = actual;
                let fsl_eval::simulation::ExpansionStop {
                    cause: expected_cause,
                    limit: expected_limit,
                    allocation_requested: expected_allocation,
                } = expected;
                assert_eq!(actual_cause.code(), expected_cause.code());
                assert_eq!(actual_cause.cause(), expected_cause.cause());
                assert_eq!(actual_cause.prefix(), expected_cause.prefix());
                assert_eq!(actual_limit, expected_limit);
                assert_eq!(actual_allocation, expected_allocation);
            }
            _ => panic!("the original reading and complete native halt must agree: {actual:?}, {expected:?}"),
        }
    }

    /// The heap-stack reads equal the recursive ones on random formulas and
    /// atom readings: the same value, `saw_temporal`, halt or cancel, and
    /// the same atoms read in the same order, so a short-circuited operand
    /// stays unread and an undecided atom ends the state read where it did.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn idle_tail_reads_match_the_recursive_reads() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let (mut undecided, mut halted, mut proven) = (0, 0, 0);
        for _ in 0..4000 {
            let mut nodes = Vec::new();
            let depth = 1 + rng.below(6);
            let root = random(&mut rng, &mut nodes, depth);
            let atoms: Vec<Atom> = (0..1 + rng.below(5))
                .map(|_| match rng.below(12) {
                    0 => Atom::Halts,
                    1 => Atom::Cancels,
                    2 | 3 => Atom::Reads(None),
                    4..=7 => Atom::Reads(Some(true)),
                    _ => Atom::Reads(Some(false)),
                })
                .collect();
            let expected_value = read(&nodes, &atoms, |idle| value_recursive(idle, id(root)));
            let actual_value = read(&nodes, &atoms, |idle| idle.value(id(root)));
            assert_read_result(&actual_value.0, &expected_value.0);
            assert_eq!(actual_value.1, expected_value.1);
            undecided += usize::from(matches!(expected_value.0, Ok(None)));
            halted += usize::from(expected_value.0.is_err());
            let expected = read(&nodes, &atoms, |idle| {
                let mut saw = false;
                invariant_recursive(idle, id(root), &mut saw).map(|value| (value, saw))
            });
            let actual = read(&nodes, &atoms, |idle| {
                let mut tail = TailInvariant {
                    idle: IdleState {
                        nodes: idle.nodes,
                        cancel: idle.cancel,
                        holds: idle.holds,
                    },
                    saw_temporal: false,
                };
                fold(&mut tail, id(root)).map(|value| (value, tail.saw_temporal))
            });
            assert_read_result(&actual.0, &expected.0);
            assert_eq!(actual.1, expected.1);
            proven += usize::from(matches!(expected.0, Ok((true, true))));
        }
        assert!(undecided > 100, "undecided state reads: {undecided}");
        assert!(halted > 100, "halted reads: {halted}");
        assert!(proven > 100, "proven invariants: {proven}");
    }

    /// A state formula and an invariance formula nested 100,000 deep are
    /// read on a 512 KiB stack: `not`/`and`/`or`/`implies` over one `holds`
    /// atom, under a timed `always`, and an `and` chain over that `always`
    /// and an `always` of the atom.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn deep_idle_tail_formulas_are_read_on_a_small_stack() {
        const DEPTH: usize = 100_000;
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                // Node 0 reads `true`; each level wraps the previous one so
                // the value stays `true`: `not not`, `and true`, `or`,
                // `implies`.
                let mut nodes = vec![FormulaNode::Holds];
                for level in 0..DEPTH {
                    let previous = nodes.len() - 1;
                    match level % 4 {
                        0 => {
                            nodes.push(FormulaNode::Not(id(previous)));
                            nodes.push(FormulaNode::Not(id(previous + 1)));
                        }
                        1 => nodes.push(FormulaNode::And(id(0), id(previous))),
                        2 => nodes.push(FormulaNode::Or(id(previous), id(0))),
                        _ => nodes.push(FormulaNode::Implies(id(0), id(previous))),
                    }
                }
                let state = nodes.len() - 1;
                nodes.push(timed(UnaryTemporal::Always, state));
                // An `and` chain DEPTH deep over that deep `always` and an
                // `always` over the atom: each `and` reads its right operand
                // afresh, so a deep right operand would make the read quadratic.
                nodes.push(timed(UnaryTemporal::Always, 0));
                let shallow = nodes.len() - 1;
                nodes.push(FormulaNode::And(id(shallow - 1), id(shallow)));
                for _ in 1..DEPTH {
                    let previous = nodes.len() - 1;
                    nodes.push(FormulaNode::And(id(previous), id(shallow)));
                }
                let root = nodes.len() - 1;
                let cancel = Cancel::new();
                let holds = |_: FormulaNodeId| Ok(Some(true));
                let idle = IdleState {
                    nodes: &nodes,
                    cancel: &cancel,
                    holds: &holds,
                };
                assert!(matches!(idle.value(id(state)), Ok(Some(true))));
                let mut tail = TailInvariant {
                    idle,
                    saw_temporal: false,
                };
                assert!(matches!(fold(&mut tail, id(root)), Ok(true)));
                assert!(tail.saw_temporal);
            })
            .expect("the thread starts")
            .join()
            .expect("no overflow or panic on a 512 KiB stack");
    }
}
