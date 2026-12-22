// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1019 "Method": the flowpipe and inductive-enclosure construction.
//!
//! Data flow: the model's initial entries give start boxes (one per mode, the
//! hull of the mode's entries, since a certificate holds one initial dwell per
//! mode; each entry keeps its own hull as the root box of a refutation); a
//! start box is a dwell's first box; a dwell is a list of Picard steps (time,
//! box `X`, a-priori box `B`, `h`) until it reaches the horizon, empties or
//! closes; every transition that can fire from a dwell's `B` boxes gives one
//! jump dwell; the dwells are written as a FSpec FR-652 certificate that the
//! core's checker reads; the checker's verdict on the claim names the
//! violating step, from which `refute` builds a candidate trace. The solver
//! never certifies itself: `proved` is returned only when `check_certificate`
//! accepts the certificate it wrote.

use ix_trace_rs::implements;
use std::collections::{BTreeSet, VecDeque};
use std::time::{Duration, Instant};

use filament_exact::{Cancel, CancelCause, Integer, Rational};
use fsl_foundation::timeout::{ClippedTimeout, Timeout};
use fsl_foundation::Setting;
use fsl_replay::{
    check_hybrid_certificate_for, read_hybrid_certificate, BoundDimension, HybridAnswer, HybridBox,
    HybridCertificateExpect, HybridCertificateOutcome, HybridCertificateRule, HybridCheckBounds,
    HybridCheckLimits, HybridProofCoverage, HybridSolveRequest, SolverCoverage, SolverHorizon,
    SolverMethod, SolverOutcome, SolverResult, SolverStop,
};
use fsl_semantics::check::{HybridActivation, HybridClock, HybridHorizon};
use serde_json::Value;

use crate::arith::{bounded, box_round, widen};
use crate::box_arithmetic::{box_hull, box_tube, box_within};
use crate::model_kernel::{Reader, Stop};
use crate::options::Settings;
use crate::wire::{self, HybridReferenceWireStep};

/// The bounds of the solver's own certificate checks: no count limit, only
/// the request's cancellation handle.
pub(crate) fn check_bounds(cancel: &Cancel) -> HybridCheckBounds {
    HybridCheckBounds::new(
        HybridCheckLimits {
            max_boxes: u64::MAX,
            max_constraints: u64::MAX,
            max_witnesses: u64::MAX,
            max_coefficient_bits: u64::MAX,
        },
        cancel.clone(),
    )
}

#[cfg(test)]
mod timeout_tests {
    use super::*;

    #[test]
    fn hybrid_solver_time_is_clipped_to_the_root_deadline() {
        let clipped = clip_budget(Some(60), Some(1_500))
            .expect("the solver row and the root deadline are finite");
        assert_eq!(clipped.limit(), Duration::from_millis(1_500));
        assert!(clipped.deadline_stop().is_some());
    }
}

/// Why a run ended without an answer of its own.
#[derive(Debug)]
pub(crate) enum Halt {
    /// A budget stopped it.
    Stop(SolverStop),
    /// The original request token denied a read or solver step.
    Cancelled(CancelCause),
    /// It cannot decide: the answer is `solver-inconclusive`.
    Give,
}

impl From<Stop> for Halt {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Native(_) => Self::Give,
            Stop::Cancelled(cause) => Self::Cancelled(cause),
            Stop::Deadline => Self::Stop(SolverStop::Time),
            Stop::Bounded(_) => Self::Give,
        }
    }
}

impl From<filament_exact::Stop> for Halt {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::from(Stop::from(stop))
    }
}

/// What bounds a flowpipe: seconds under `model-time`, positions under
/// `model-steps`.
#[derive(Debug)]
pub(crate) enum Cap {
    /// The claim's horizon in seconds.
    Time(Rational),
    /// The claim's horizon in positions.
    Steps(usize),
}

/// One dwell as built.
#[derive(Clone, Debug)]
pub(crate) struct Dwell {
    pub(crate) first: usize,
    pub(crate) last: usize,
    pub(crate) depth: usize,
    /// The start the chain began from.
    pub(crate) root: usize,
    /// The dwell and transition a jump dwell leaves.
    pub(crate) from: Option<(usize, usize)>,
}

/// The start box of one initial mode.
#[derive(Debug)]
pub(crate) struct Start {
    pub(crate) mode: usize,
    /// The hull of the mode's entries, rounded outward: the dwell's first box.
    pub(crate) bx: HybridBox,
    /// Each entry's own hull, the root box of a refutation.
    pub(crate) entries: Vec<(usize, HybridBox)>,
}

/// The dwells of a flowpipe.
pub(crate) struct Pipe {
    pub(crate) steps: Vec<HybridReferenceWireStep>,
    pub(crate) dwells: Vec<Dwell>,
    pub(crate) starts: Vec<Start>,
    /// The covered duration the proof reports.
    pub(crate) horizon: Rational,
    pub(crate) jumps: usize,
}

struct Pending {
    mode: usize,
    bx: HybridBox,
    starts: (Rational, Rational),
    stored: Option<(Rational, Rational)>,
    from: Option<(usize, usize)>,
    depth: usize,
    root: usize,
}

/// One run of the solver over one request.
pub(crate) struct Run<'a, 'w> {
    pub(crate) req: &'a HybridSolveRequest<'a>,
    pub(crate) reader: Reader<'a, 'w>,
    pub(crate) set: Settings,
    steps_max: u64,
    used: u64,
    pub(crate) deadline: Option<Instant>,
    pub(crate) cancel: &'a Cancel,
}

pub(crate) fn half(
    value: &Rational,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<Rational, Stop> {
    let numbers = resources.numbers();
    let half = numbers.ratio(&Integer::one(), &Integer::from(2_i64))?;
    Ok(numbers.mul(value, &half)?)
}

fn zero(resources: &crate::model_kernel::Resources<'_>) -> Result<Rational, Stop> {
    Ok(resources.numbers().from_integer(&Integer::zero())?)
}

fn copy_pair(
    pair: &(Rational, Rational),
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<(Rational, Rational), Stop> {
    Ok((
        resources.numbers().copy(&pair.0)?,
        resources.numbers().copy(&pair.1)?,
    ))
}

pub(crate) fn unknown() -> HybridAnswer {
    HybridAnswer::solved(SolverResult {
        method: SolverMethod::Unclassified,
        outcome: SolverOutcome::Unknown(None),
        coverage: SolverCoverage::Inductive,
    })
}

pub(crate) fn stopped(stop: SolverStop) -> HybridAnswer {
    HybridAnswer::solved(SolverResult {
        method: SolverMethod::Unclassified,
        outcome: SolverOutcome::Stopped(stop),
        coverage: SolverCoverage::Inductive,
    })
}

/// The request budget's `hybrid.max_solver_time`, clipped to the time the
/// route's root deadline has left (`None` when the request has no row bound
/// and no deadline).
fn clip(request: &HybridSolveRequest<'_>) -> Option<ClippedTimeout> {
    clip_budget(request.budget.time_seconds(), request.deadline_ms)
}

fn clip_budget(time_seconds: Option<u64>, deadline_ms: Option<u64>) -> Option<ClippedTimeout> {
    let remaining = deadline_ms.map(Duration::from_millis);
    Timeout::clip_optional(
        Setting::HybridMaxSolverTime,
        time_seconds,
        remaining,
    )
}

/// The existing request budget produces one absolute solver deadline.
#[implements("FSpec-FR-193-AC-8")]
fn deadline(clip: Option<ClippedTimeout>) -> Option<Instant> {
    // A limit too large for the clock to represent is no deadline.
    clip.and_then(|clip| Instant::now().checked_add(clip.limit()))
}

/// A wall-clock expiry: the row's own `Time` stop when the row was the
/// earlier bound, the route's deadline stop when the root deadline was.
fn expired(clip: Option<ClippedTimeout>, cancel: &Cancel) -> HybridAnswer {
    if clip.is_some_and(|clip| clip.deadline_stop().is_some()) {
        cancel.cancel(CancelCause::Deadline);
        cancel.poll();
        if let Some(cause) = cancel.tripped() {
            return cancelled(cause, cancel);
        }
    }
    stopped(SolverStop::Time)
}

/// The lifecycle's existing post-engine guard (analyze.rs's verdict_cancel)
/// settles this same token's exact cause before inspecting the carrier answer.
pub(crate) fn cancelled(cause: CancelCause, cancel: &Cancel) -> HybridAnswer {
    debug_assert_eq!(cancel.tripped(), Some(cause));
    unknown()
}

/// Solve `request`, starting its original wall-clock window after preparation.
#[implements("FR-1019-AC-1", "FR-1019-AC-2", "FR-1019-AC-6")]
pub(crate) fn solve(request: &HybridSolveRequest<'_>, cancel: &Cancel) -> HybridAnswer {
    let mut reader = match Reader::with_functions(
        request.input.functions(),
        request.input.model(),
        cancel,
        None,
    ) {
        Ok(reader) => reader,
        Err(Stop::Cancelled(cause)) => return cancelled(cause, cancel),
        Err(Stop::Deadline) => return stopped(SolverStop::Time),
        Err(Stop::Native(_) | Stop::Bounded(_)) => return unknown(),
    };
    let clip = clip(request);
    let deadline = deadline(clip);
    reader.set_deadline(deadline);
    let set = match Settings::read(&request.options, reader.resources()) {
        Ok(set) => set,
        Err(Stop::Cancelled(cause)) => return cancelled(cause, cancel),
        Err(Stop::Deadline) => return expired(clip, cancel),
        Err(Stop::Native(_) | Stop::Bounded(_)) => return unknown(),
    };
    let mut run = Run {
        req: request,
        reader,
        set,
        steps_max: request.budget.steps().unwrap_or(u64::MAX),
        used: 0,
        deadline,
        cancel,
    };
    match run.decide() {
        Ok(answer) => answer,
        Err(Halt::Stop(SolverStop::Time)) => expired(clip, cancel),
        Err(Halt::Stop(stop)) => stopped(stop),
        Err(Halt::Cancelled(cause)) => cancelled(cause, cancel),
        Err(Halt::Give) => unknown(),
    }
}

impl<'a> Run<'a, '_> {
    /// Stop on cancellation or the wall-clock budget, charging no step.
    #[implements("FSpec-FR-193-AC-8", "FR-276-AC-7")]
    pub(crate) fn tick(&self) -> Result<(), Halt> {
        if self.cancel.poll() {
            return Err(Halt::Cancelled(
                self.cancel
                    .tripped()
                    .expect("denied poll records its cause"),
            ));
        }
        if self.deadline.is_some_and(|limit| Instant::now() >= limit) {
            return Err(Halt::Stop(SolverStop::Time));
        }
        Ok(())
    }

    /// One Picard attempt: the unit the step and time budgets count.
    pub(crate) fn attempt(&mut self) -> Result<(), Halt> {
        self.tick()?;
        if self.used >= self.steps_max {
            return Err(Halt::Stop(SolverStop::Steps(self.steps_max)));
        }
        self.used += 1;
        Ok(())
    }

    /// The a-priori box of one step from `bx` over `h` (FR-1019 "Dwells"),
    /// or `None` when eight widenings do not satisfy the Picard condition.
    /// `witness` reads the uncontracted inclusion FSpec FR-652
    /// `witness-picard` states, `uncontracted` leaves `B` unclipped by the
    /// invariant.
    #[implements("FR-1019-AC-1", "FSpec-FR-652-AC-10")]
    pub(crate) fn picard(
        &mut self,
        mode: usize,
        bx: &HybridBox,
        h: &Rational,
        witness: bool,
        uncontracted: bool,
    ) -> Result<Option<HybridBox>, Halt> {
        let bits = self.set.bits;
        let mut grown = self.reader.resources().numbers().copy_box(bx)?;
        for _ in 0..8 {
            self.attempt()?;
            let mut cand = widen(&grown, bits, self.reader.resources())?;
            if !uncontracted {
                match self.reader.contract_invariant(mode, cand)? {
                    Some(clipped) => cand = clipped,
                    None => return Ok(None),
                }
            }
            if !bounded(&cand, self.reader.resources())? {
                return Ok(None);
            }
            let rates = self.reader.rates(mode, &cand)?;
            let region = box_tube(bx, h, &rates, self.reader.resources())?;
            let (fits, next) = if witness {
                (
                    box_within(&region, &cand, self.reader.resources())?,
                    box_hull(&cand, &region, self.reader.resources())?,
                )
            } else {
                match self.reader.contract_invariant(mode, region)? {
                    None => (true, self.reader.resources().numbers().copy_box(&cand)?),
                    Some(clipped) => (
                        box_within(&clipped, &cand, self.reader.resources())?,
                        box_hull(&cand, &clipped, self.reader.resources())?,
                    ),
                }
            };
            if fits {
                let holds = witness || self.reader.picard_holds(mode, bx, &cand, h)?;
                return Ok(holds.then_some(cand));
            }
            grown = box_round(&next, bits, self.reader.resources())?;
        }
        Ok(None)
    }

    /// The step length and a-priori box of the next step: the option `step`,
    /// halved at most `refine_depth` times.
    fn step_for(
        &mut self,
        mode: usize,
        bx: &HybridBox,
    ) -> Result<Option<(Rational, HybridBox)>, Halt> {
        let mut h = self.reader.resources().numbers().copy(&self.set.step)?;
        for _ in 0..=self.set.refine_depth {
            if let Some(ap) = self.picard(mode, bx, &h, false, false)? {
                return Ok(Some((h, ap)));
            }
            h = half(&h, self.reader.resources())?;
        }
        Ok(None)
    }

    fn decide(&mut self) -> Result<HybridAnswer, Halt> {
        let bits = self.set.bits;
        let mut starts: Vec<Start> = Vec::new();
        for entry in 0..self.reader.initial_entries() {
            self.tick()?;
            let Some(initial) = self.reader.initial_hull(entry)? else {
                continue;
            };
            if !initial.defined || !bounded(&initial.hull, self.reader.resources())? {
                return Err(Halt::Give);
            }
            let hull = box_round(&initial.hull, bits, self.reader.resources())?;
            let mode = self.reader.initial_mode(entry);
            let mut matching = None;
            for (index, start) in starts.iter().enumerate() {
                self.tick()?;
                if start.mode == mode {
                    matching = Some(index);
                    break;
                }
            }
            match matching {
                Some(index) => {
                    let start = &mut starts[index];
                    start.bx = box_round(
                        &box_hull(&start.bx, &hull, self.reader.resources())?,
                        bits,
                        self.reader.resources(),
                    )?;
                    start.entries.push((entry, initial.hull));
                }
                None => starts.push(Start {
                    mode,
                    bx: hull,
                    entries: vec![(entry, initial.hull)],
                }),
            }
        }
        if starts.is_empty() {
            return Ok(HybridAnswer::solved(SolverResult {
                method: SolverMethod::Unclassified,
                outcome: SolverOutcome::NoInitialState,
                coverage: SolverCoverage::Inductive,
            }));
        }
        let claim = self.req.input.claim();
        match (&claim.activation, claim.clock, &claim.horizon) {
            (HybridActivation::Each { .. }, _, _) | (_, _, None) => self.inductive(&starts),
            (HybridActivation::Origin, HybridClock::ModelTime, Some(HybridHorizon::Seconds(h))) => {
                self.bounded(
                    &starts,
                    Cap::Time(self.reader.resources().numbers().copy(h)?),
                )
            }
            (
                HybridActivation::Origin,
                HybridClock::ModelSteps,
                Some(HybridHorizon::Positions(count)),
            ) => match usize::try_from(*count) {
                Ok(count) => self.bounded(&starts, Cap::Steps(count)),
                Err(_) => Err(Halt::Give),
            },
            _ => Err(Halt::Give),
        }
    }

    /// Check `value` as `expect`'s form against the claim under the solver's
    /// own bounds; `None` when the reader refuses it.
    pub(crate) fn check(
        &self,
        expect: HybridCertificateExpect<'_>,
        value: &Value,
        coverage: Option<&HybridProofCoverage>,
    ) -> Option<HybridCertificateOutcome> {
        let certificate = read_hybrid_certificate(self.req.input.model(), expect, value)
            .ok()?
            .ok()?;
        let bounds = check_bounds(self.cancel);
        check_hybrid_certificate_for(self.req.input, &certificate, coverage, None, &bounds).ok()
    }

    /// The claim rule of `flowpipe` for a sub-box of the initial states:
    /// every rule but the first box covering the initial states.
    #[implements("FSpec-FR-652-AC-14")]
    pub(crate) fn probe(
        &mut self,
        value: &Value,
        coverage: &HybridProofCoverage,
    ) -> Result<Option<fsl_replay::HybridProbeOutcome>, Halt> {
        let Ok(Ok(certificate)) = read_hybrid_certificate(
            self.req.input.model(),
            HybridCertificateExpect::Bounded,
            value,
        ) else {
            return Ok(None);
        };
        match self
            .reader
            .probe(self.req.input.claim(), &certificate, coverage)
        {
            Ok(outcome) => Ok(Some(outcome)),
            Err(Stop::Native(_)) => Ok(None),
            Err(stop) => Err(stop.into()),
        }
    }

    /// The flowpipe from `starts` under `cap` (FR-1019 "Dwells", "Guards and
    /// boundary invariants" and "Bounds").
    ///
    /// Under `model-time` every dwell runs to the horizon, empties or closes.
    /// Under `model-steps` with `n` positions only dwells of depth below `n`
    /// follow transitions; they run until they empty or close on a last step
    /// that fires nothing; the horizon is then the greatest upper end of the
    /// covered instants of a step that can fire, or the greatest time
    /// reached, and the dwells of depth `n` run until they reach it.
    pub(crate) fn pipe(&mut self, starts: &[Start], cap: &Cap) -> Result<Pipe, Halt> {
        let bits = self.set.bits;
        let mut steps: Vec<HybridReferenceWireStep> = Vec::new();
        let mut starts_of: Vec<(Rational, Rational)> = Vec::new();
        let mut dwells: Vec<Dwell> = Vec::new();
        let mut horizon: Option<Rational> = match cap {
            Cap::Time(h) => Some(self.reader.resources().numbers().copy(h)?),
            Cap::Steps(_) => None,
        };
        let mut fire_upper: Option<Rational> = None;
        let mut reached = zero(self.reader.resources())?;
        let window = match cap {
            Cap::Time(h) => self.reader.resources().numbers().copy(h)?,
            Cap::Steps(_) => self
                .reader
                .resources()
                .numbers()
                .from_integer(&self.reader.resources().numbers().power_of_two(62)?)?,
        };
        let mut pending = VecDeque::new();
        for (root, start) in starts.iter().enumerate() {
            self.tick()?;
            let zero = zero(self.reader.resources())?;
            pending.push_back(Pending {
                mode: start.mode,
                bx: self.reader.resources().numbers().copy_box(&start.bx)?,
                starts: (self.reader.resources().numbers().copy(&zero)?, zero),
                stored: None,
                from: None,
                depth: 0,
                root,
            });
        }
        while let Some(p) = pending.pop_front() {
            self.tick()?;
            let index = dwells.len();
            let first = steps.len();
            if let Cap::Steps(n) = cap {
                if p.depth >= *n && horizon.is_none() {
                    horizon = Some(match fire_upper.as_ref() {
                        Some(value) => self.reader.resources().numbers().copy(value)?,
                        None => self.reader.resources().numbers().copy(&reached)?,
                    });
                }
            }
            let mut bx = self.reader.resources().numbers().copy_box(&p.bx)?;
            let mut s = copy_pair(&p.starts, self.reader.resources())?;
            let mut stored = p
                .stored
                .as_ref()
                .map(|pair| copy_pair(pair, self.reader.resources()))
                .transpose()?;
            let closes = loop {
                let Some((h, ap)) = self.step_for(p.mode, &bx)? else {
                    return Err(Halt::Give);
                };
                let time = match stored.take() {
                    Some(time) => time,
                    None => (
                        self.reader.resources().numbers().copy(&s.0)?,
                        self.reader.resources().numbers().add(&s.1, &h)?,
                    ),
                };
                let next = self.reader.next_box(p.mode, &bx, &ap, &h)?;
                steps.push(HybridReferenceWireStep {
                    mode: p.mode,
                    time,
                    bx: self.reader.resources().numbers().copy_box(&bx)?,
                    ap,
                    h: self.reader.resources().numbers().copy(&h)?,
                    from: if steps.len() == first { p.from } else { None },
                });
                starts_of.push(copy_pair(&s, self.reader.resources())?);
                let end = self.reader.resources().numbers().add(&s.1, &h)?;
                if self.reader.resources().numbers().compare(
                    &end,
                    &reached,
                    filament_exact::OrderingOperator::Greater,
                )? {
                    reached = end;
                }
                let reaches = match (&horizon, cap) {
                    (Some(limit), Cap::Time(_)) => self.reader.resources().numbers().compare(
                        &self.reader.resources().numbers().add(&s.0, &h)?,
                        limit,
                        filament_exact::OrderingOperator::GreaterOrEqual,
                    )?,
                    (Some(limit), Cap::Steps(n)) => {
                        p.depth >= *n
                            && self.reader.resources().numbers().compare(
                                &self.reader.resources().numbers().add(&s.0, &h)?,
                                limit,
                                filament_exact::OrderingOperator::GreaterOrEqual,
                            )?
                    }
                    (None, _) => false,
                };
                let (empties, closes) = match &next {
                    None => (true, false),
                    Some(next) => (false, box_within(next, &bx, self.reader.resources())?),
                };
                if reaches || empties || closes {
                    break closes;
                }
                let Some(next) = next else {
                    unreachable!("empty next box stops this dwell")
                };
                bx = box_round(&next, bits, self.reader.resources())?;
                s = (
                    self.reader.resources().numbers().add(&s.0, &h)?,
                    self.reader.resources().numbers().add(&s.1, &h)?,
                );
            };
            let last = steps.len() - 1;
            dwells.push(Dwell {
                first,
                last,
                depth: p.depth,
                root: p.root,
                from: p.from,
            });
            if let Cap::Steps(n) = cap {
                if p.depth >= *n {
                    continue;
                }
            }
            for t in 0..self.reader.transitions(p.mode) {
                self.tick()?;
                let mut posts: Vec<HybridBox> = Vec::new();
                let mut low: Option<Rational> = None;
                let mut high: Option<Rational> = Some(zero(self.reader.resources())?);
                for k in first..=last {
                    self.tick()?;
                    if let Cap::Time(limit) = cap {
                        if self.reader.resources().numbers().compare(
                            &starts_of[k].0,
                            limit,
                            filament_exact::OrderingOperator::Greater,
                        )? {
                            continue;
                        }
                    }
                    let Some(fired) = self.reader.fire(p.mode, t, &steps[k].ap)? else {
                        continue;
                    };
                    posts.push(fired.post);
                    let lo = self.reader.resources().numbers().copy(&starts_of[k].0)?;
                    low = Some(match low.as_ref() {
                        Some(current)
                            if self.reader.resources().numbers().compare(
                                current,
                                &lo,
                                filament_exact::OrderingOperator::LessOrEqual,
                            )? =>
                        {
                            self.reader.resources().numbers().copy(current)?
                        }
                        _ => lo,
                    });
                    let covered_end = self
                        .reader
                        .resources()
                        .numbers()
                        .add(&starts_of[k].1, &steps[k].h)?;
                    if closes && k == last {
                        high = None;
                    } else {
                        high = Some(match high.as_ref() {
                            Some(current)
                                if self.reader.resources().numbers().compare(
                                    current,
                                    &covered_end,
                                    filament_exact::OrderingOperator::GreaterOrEqual,
                                )? =>
                            {
                                self.reader.resources().numbers().copy(current)?
                            }
                            _ => self.reader.resources().numbers().copy(&covered_end)?,
                        });
                        if matches!(cap, Cap::Steps(_))
                            && match fire_upper.as_ref() {
                                Some(u) => self.reader.resources().numbers().compare(
                                    &covered_end,
                                    u,
                                    filament_exact::OrderingOperator::Greater,
                                )?,
                                None => true,
                            }
                        {
                            fire_upper = Some(covered_end);
                        }
                    }
                }
                let Some(seed) = posts.first() else {
                    continue;
                };
                if matches!(cap, Cap::Steps(_)) && high.is_none() {
                    // A closing dwell whose last step can fire covers every
                    // later instant: no finite horizon shows the jumps.
                    return Err(Halt::Give);
                }
                let mut hull = self.reader.resources().numbers().copy_box(seed)?;
                for post in posts.iter().skip(1) {
                    self.tick()?;
                    hull = box_hull(&hull, post, self.reader.resources())?;
                }
                let hull = box_round(&hull, bits, self.reader.resources())?;
                let narrowed = self
                    .reader
                    .narrowed_time(p.mode, t, &p.bx, &p.starts, &window)?;
                let fallback = (
                    match low.as_ref() {
                        Some(low) => self.reader.resources().numbers().copy(low)?,
                        None => zero(self.reader.resources())?,
                    },
                    match high.as_ref() {
                        Some(high)
                            if self.reader.resources().numbers().compare(
                                high,
                                &window,
                                filament_exact::OrderingOperator::LessOrEqual,
                            )? =>
                        {
                            self.reader.resources().numbers().copy(high)?
                        }
                        _ => self.reader.resources().numbers().copy(&window)?,
                    },
                );
                let time = match narrowed {
                    Some(Some(found)) => match (found.lower, found.upper) {
                        (Some(l), Some(u)) => (l, u),
                        _ => fallback,
                    },
                    _ => fallback,
                };
                pending.push_back(Pending {
                    mode: self.reader.target(p.mode, t),
                    bx: hull,
                    starts: copy_pair(&time, self.reader.resources())?,
                    stored: Some(time),
                    from: Some((index, t)),
                    depth: p.depth + 1,
                    root: p.root,
                });
            }
        }
        let jumps = match cap {
            Cap::Time(_) => dwells.iter().map(|d| d.depth).max().unwrap_or(0),
            Cap::Steps(n) => *n,
        };
        let horizon = match horizon.or(fire_upper) {
            Some(horizon) => horizon,
            None => reached,
        };
        Ok(Pipe {
            steps,
            dwells,
            starts: starts
                .iter()
                .map(|start| {
                    Ok(Start {
                        mode: start.mode,
                        bx: self.reader.resources().numbers().copy_box(&start.bx)?,
                        entries: start
                            .entries
                            .iter()
                            .map(|(entry, bx)| {
                                Ok((*entry, self.reader.resources().numbers().copy_box(bx)?))
                            })
                            .collect::<Result<Vec<_>, Stop>>()?,
                    })
                })
                .collect::<Result<Vec<_>, Stop>>()?,
            horizon,
            jumps,
        })
    }

    /// The proof coverage a pipe reports.
    pub(crate) fn coverage(
        pipe: &Pipe,
        cap: &Cap,
        resources: &crate::model_kernel::Resources<'_>,
    ) -> Result<HybridProofCoverage, Stop> {
        Ok(HybridProofCoverage {
            horizon: resources.numbers().copy(&pipe.horizon)?,
            jumps: pipe.jumps as u64,
            exhaustive: match cap {
                Cap::Time(_) => BTreeSet::from([BoundDimension::Time]),
                Cap::Steps(_) => BTreeSet::from([BoundDimension::Jumps]),
            },
        })
    }

    #[ix_trace_rs::string_edge]
    fn bounded(&mut self, starts: &[Start], cap: Cap) -> Result<HybridAnswer, Halt> {
        let pipe = self.pipe(starts, &cap)?;
        let coverage = Self::coverage(&pipe, &cap, self.reader.resources())?;
        let value = wire::flowpipe(self.req.input.model(), &pipe.steps, self.reader.resources())?;
        let Some(outcome) = self.check(HybridCertificateExpect::Bounded, &value, Some(&coverage))
        else {
            return Err(Halt::Give);
        };
        match outcome {
            HybridCertificateOutcome::Accepted(_) => {
                let horizon = self.reader.resources().numbers().copy(&coverage.horizon)?;
                let horizon = match SolverHorizon::new(
                    horizon,
                    self.reader.resources().bounds(),
                    self.reader.resources().storage(),
                ) {
                    Ok(horizon) => horizon,
                    Err(fsl_replay::NegativeHorizon::Stopped(stop)) => {
                        return Err(Halt::from(stop))
                    }
                    Err(fsl_replay::NegativeHorizon::Negative) => return Err(Halt::Give),
                };
                Ok(HybridAnswer {
                    verdict: fsl_replay::HybridVerdict::Solved(SolverResult {
                        method: SolverMethod::FlowpipeOutwardRounded,
                        outcome: SolverOutcome::EnclosureDisjoint,
                        coverage: SolverCoverage::Bounded {
                            horizon,
                            jumps: coverage.jumps,
                            exhaustive: coverage.exhaustive,
                        },
                    }),
                    certificate: Some(value),
                })
            }
            HybridCertificateOutcome::Rejected(rejection)
                if rejection.rule == HybridCertificateRule::Claim =>
            {
                let step = rejection
                    .at
                    .strip_prefix("/certificate/steps/")
                    .and_then(|k| k.parse::<usize>().ok());
                match step {
                    Some(step) if step < pipe.steps.len() => self.refute(&pipe, &cap, step),
                    _ => Err(Halt::Give),
                }
            }
            HybridCertificateOutcome::Rejected(_) => Err(Halt::Give),
        }
    }

    /// FR-1019 "Claims with no horizon": one box per mode, the hull of the
    /// mode's step boxes, explored until a step adds nothing to its hull.
    fn inductive(&mut self, starts: &[Start]) -> Result<HybridAnswer, Halt> {
        let bits = self.set.bits;
        let modes = self.reader.modes();
        let mut boxes: Vec<Option<HybridBox>> = (0..modes).map(|_| None).collect();
        for start in starts {
            self.tick()?;
            boxes[start.mode] = Some(self.reader.resources().numbers().copy_box(&start.bx)?);
        }
        loop {
            let mut changed = false;
            for mode in 0..modes {
                self.tick()?;
                let Some(current) = boxes[mode]
                    .as_ref()
                    .map(|bx| self.reader.resources().numbers().copy_box(bx))
                    .transpose()?
                else {
                    continue;
                };
                let Some((h, ap)) = self.step_for(mode, &current)? else {
                    return Err(Halt::Give);
                };
                let rates = self.reader.rates(mode, &ap)?;
                let region = box_tube(&current, &h, &rates, self.reader.resources())?;
                if let Some(clipped) = self.reader.contract_invariant(mode, region)? {
                    let grown = box_round(
                        &box_hull(&current, &clipped, self.reader.resources())?,
                        bits,
                        self.reader.resources(),
                    )?;
                    if grown != current {
                        boxes[mode] = Some(grown);
                        changed = true;
                    }
                }
                let current = match boxes[mode].as_ref() {
                    Some(boxes) => self.reader.resources().numbers().copy_box(boxes)?,
                    None => Vec::new(),
                };
                for t in 0..self.reader.transitions(mode) {
                    self.tick()?;
                    let Some(fired) = self.reader.fire(mode, t, &current)? else {
                        continue;
                    };
                    let target = self.reader.target(mode, t);
                    let post = box_round(&fired.post, bits, self.reader.resources())?;
                    let merged = match &boxes[target] {
                        None => post,
                        Some(known) => box_round(
                            &box_hull(known, &post, self.reader.resources())?,
                            bits,
                            self.reader.resources(),
                        )?,
                    };
                    if boxes[target].as_ref() != Some(&merged) {
                        boxes[target] = Some(merged);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut all = Vec::with_capacity(modes);
        for (mode, known) in boxes.into_iter().enumerate() {
            self.tick()?;
            let bx = match known {
                Some(bx) => bx,
                None => {
                    let whole = (0..self.reader.variables())
                        .map(|_| fsl_replay::HybridInterval {
                            lower: None,
                            upper: None,
                        })
                        .collect();
                    match self.reader.contract_invariant(mode, whole)? {
                        Some(hull) if bounded(&hull, self.reader.resources())? => {
                            box_round(&hull, bits, self.reader.resources())?
                        }
                        _ => return Err(Halt::Give),
                    }
                }
            };
            all.push(bx);
        }
        let value = wire::inductive(self.req.input.model(), &all, self.reader.resources())?;
        match self.check(HybridCertificateExpect::Inductive, &value, None) {
            Some(HybridCertificateOutcome::Accepted(_)) => Ok(HybridAnswer {
                verdict: fsl_replay::HybridVerdict::Solved(SolverResult {
                    method: SolverMethod::InductiveEnclosure,
                    outcome: SolverOutcome::EnclosureDisjoint,
                    coverage: SolverCoverage::Inductive,
                }),
                certificate: Some(value),
            }),
            _ => Err(Halt::Give),
        }
    }
}
