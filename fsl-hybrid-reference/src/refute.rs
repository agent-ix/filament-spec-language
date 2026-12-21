// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1019 "Refutations": candidate traces from the violating dwell's root
//! box. A trace refutes only through FR-450 exact replay (the core settles
//! it again) or a FSpec FR-652 validated witness the solver's own check
//! accepted; an unknown reading never refutes. A candidate crosses jumps: it
//! leaves a mode at the least rational instant a guard holds, applies the
//! reset exactly and continues in the target mode.

use filament_exact::{Integer, OrderingOperator, Rational};
use fsl_replay::{
    check_hybrid_certificate_for, exact_replay_for, read_hybrid_certificate, ExactCheck,
    ExactInterval, ExactReplay, HybridAnswer, HybridBox, HybridCertificateAcceptance,
    HybridCertificateExpect, HybridCertificateOutcome, HybridCertificateRule, HybridCounterexample,
    HybridReplayBounds, HybridTrace, HybridTri, HybridVerdict, SolverCoverage, SolverMethod,
    SolverOutcome, SolverResult, TraceBefore, TraceJump, TraceState,
};
use fsl_semantics::check::ModeIndex;
use ix_trace_rs::implements;
use serde_json::Value;

use crate::arith::{bounded, box_round, corner, grid_count, grid_point, mid, midpoint};
use crate::solver::{check_bounds, half, Cap, Halt, Pipe, Run, Start};
use crate::wire::{self, HybridReferenceWireStep};

enum Class {
    Reproduced(Box<HybridCounterexample>),
    Early,
    Far,
}

struct Found {
    counterexample: HybridCounterexample,
    certificate: Option<Value>,
}

/// What a refutation searches within.
struct Ctx<'a> {
    cap: &'a Cap,
    /// The covered time: candidate instants lie at or before it.
    horizon: Rational,
    /// The most jumps a candidate may take.
    jumps: usize,
}

/// The earliest instant a transition of a dwell can be taken.
enum Next {
    /// None within the horizon.
    Never,
    /// At `at`, over transition `transition`.
    Take { at: Rational, transition: usize },
    /// A guard holds from an instant that is not a rational: no candidate.
    Irrational,
}

fn point_box(
    point: &[Rational],
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<HybridBox, crate::model_kernel::Stop> {
    let mut result = Vec::with_capacity(point.len());
    for value in point {
        resources.poll()?;
        result.push(fsl_replay::HybridInterval {
            lower: Some(resources.numbers().copy(value)?),
            upper: Some(resources.numbers().copy(value)?),
        });
    }
    Ok(result)
}

fn exact(
    point: &[Rational],
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<Vec<ExactInterval>, crate::model_kernel::Stop> {
    let mut result = Vec::with_capacity(point.len());
    for value in point {
        resources.poll()?;
        result.push(ExactInterval::point(
            resources.numbers().copy(value)?,
            resources.bounds(),
            resources.storage(),
        )?);
    }
    Ok(result)
}

fn exact_box(
    bx: &HybridBox,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<Vec<ExactInterval>, crate::model_kernel::Stop> {
    let mut result = Vec::with_capacity(bx.len());
    for x in bx {
        resources.poll()?;
        let lower = match &x.lower {
            Some(value) => resources.numbers().copy(value)?,
            None => zero(resources)?,
        };
        let upper = match &x.upper {
            Some(value) => resources.numbers().copy(value)?,
            None => zero(resources)?,
        };
        result.push(ExactInterval::new(lower, upper));
    }
    Ok(result)
}

fn exact_copy(
    value: &ExactInterval,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<ExactInterval, crate::model_kernel::Stop> {
    Ok(ExactInterval::new(
        resources.numbers().copy(&value.lower)?,
        resources.numbers().copy(&value.upper)?,
    ))
}

fn before_copy(
    value: &TraceBefore,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<TraceBefore, crate::model_kernel::Stop> {
    Ok(TraceBefore {
        time: exact_copy(&value.time, resources)?,
        enclosure: value
            .enclosure
            .iter()
            .map(|item| {
                resources.poll()?;
                exact_copy(item, resources)
            })
            .collect::<Result<_, _>>()?,
    })
}

fn jump_copy(
    value: &TraceJump,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<TraceJump, crate::model_kernel::Stop> {
    Ok(TraceJump {
        transition: value.transition,
        before: value
            .before
            .as_ref()
            .map(|before| before_copy(before, resources))
            .transpose()?,
        state: TraceState {
            mode: value.state.mode,
            time: exact_copy(&value.state.time, resources)?,
            enclosure: value
                .state
                .enclosure
                .iter()
                .map(|item| {
                    resources.poll()?;
                    exact_copy(item, resources)
                })
                .collect::<Result<_, _>>()?,
        },
    })
}

fn evaluate(
    coefficients: &[Rational],
    at: &Rational,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<Rational, crate::model_kernel::Stop> {
    let mut acc = zero(resources)?;
    for coefficient in coefficients.iter().rev() {
        resources.poll()?;
        let product = resources.numbers().mul(&acc, at)?;
        acc = resources.numbers().add(&product, coefficient)?;
    }
    Ok(acc)
}

fn state_at(
    solution: &[Vec<Rational>],
    at: &Rational,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<Vec<Rational>, crate::model_kernel::Stop> {
    solution
        .iter()
        .map(|coefficients| evaluate(coefficients, at, resources))
        .collect()
}

fn zero(
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<Rational, crate::model_kernel::Stop> {
    Ok(resources.numbers().from_integer(&Integer::zero())?)
}

fn trace_of(
    mode: usize,
    point: &[Rational],
    jumps: &[TraceJump],
    end: Option<&TraceBefore>,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<HybridTrace, crate::model_kernel::Stop> {
    Ok(HybridTrace {
        start: TraceState {
            mode: ModeIndex::new(mode),
            time: ExactInterval::point(zero(resources)?, resources.bounds(), resources.storage())?,
            enclosure: exact(point, resources)?,
        },
        jumps: jumps
            .iter()
            .map(|jump| jump_copy(jump, resources))
            .collect::<Result<_, _>>()?,
        delta: None,
        loop_to: None,
        end: end.map(|value| before_copy(value, resources)).transpose()?,
    })
}

fn jump_to(
    transition: usize,
    target: usize,
    at: &Rational,
    before: Vec<ExactInterval>,
    after: Vec<ExactInterval>,
    resources: &crate::model_kernel::Resources<'_>,
) -> Result<TraceJump, crate::model_kernel::Stop> {
    let time = ExactInterval::point(
        resources.numbers().copy(at)?,
        resources.bounds(),
        resources.storage(),
    )?;
    Ok(TraceJump {
        transition: transition as u64,
        before: Some(TraceBefore {
            time: ExactInterval::point(
                resources.numbers().copy(at)?,
                resources.bounds(),
                resources.storage(),
            )?,
            enclosure: before,
        }),
        state: TraceState {
            mode: ModeIndex::new(target),
            time,
            enclosure: after,
        },
    })
}

impl Run<'_, '_> {
    /// The answer for a flowpipe whose claim check rejected at step `step`:
    /// a refutation from the chain's root box, else the chain as an
    /// inconclusive trace.
    pub(crate) fn refute(
        &mut self,
        pipe: &Pipe,
        cap: &Cap,
        step: usize,
    ) -> Result<HybridAnswer, Halt> {
        let Some(violating) = pipe
            .dwells
            .iter()
            .position(|dwell| dwell.first <= step && step <= dwell.last)
        else {
            return Err(Halt::Give);
        };
        let ctx = Ctx {
            cap,
            horizon: self.reader.resources().numbers().copy(&pipe.horizon)?,
            jumps: pipe.jumps,
        };
        let root = &pipe.starts[pipe.dwells[violating].root];
        for (entry, bx) in &root.entries {
            if let Some(found) = self.search(*entry, root.mode, bx, self.set.refine_depth, &ctx)? {
                return Ok(HybridAnswer {
                    verdict: HybridVerdict::Refuted(Box::new(found.counterexample)),
                    certificate: found.certificate,
                });
            }
        }
        Ok(Self::chain_trace(
            pipe,
            violating,
            step,
            root,
            self.reader.resources(),
        )?)
    }

    /// FR-1019 "Refutations" step 5: the root box, the chain's jump steps
    /// and an `end` at the violating step.
    fn chain_trace(
        pipe: &Pipe,
        violating: usize,
        step: usize,
        root: &Start,
        resources: &crate::model_kernel::Resources<'_>,
    ) -> Result<HybridAnswer, crate::model_kernel::Stop> {
        let mut chain = vec![violating];
        while let Some((from, _)) = pipe.dwells[*chain.last().unwrap_or(&violating)].from {
            chain.push(from);
        }
        chain.reverse();
        let interval =
            |time: &(Rational, Rational)| -> Result<ExactInterval, crate::model_kernel::Stop> {
                Ok(ExactInterval::new(
                    resources.numbers().copy(&time.0)?,
                    resources.numbers().copy(&time.1)?,
                ))
            };
        let mut jumps = Vec::new();
        for &d in chain.iter().skip(1) {
            let first = &pipe.steps[pipe.dwells[d].first];
            let Some((_, transition)) = pipe.dwells[d].from else {
                continue;
            };
            jumps.push(TraceJump {
                transition: transition as u64,
                before: None,
                state: TraceState {
                    mode: ModeIndex::new(first.mode),
                    time: interval(&first.time)?,
                    enclosure: exact_box(&first.bx, resources)?,
                },
            });
        }
        let at = &pipe.steps[step];
        let trace = HybridTrace {
            start: TraceState {
                mode: ModeIndex::new(root.mode),
                time: ExactInterval::point(
                    zero(resources)?,
                    resources.bounds(),
                    resources.storage(),
                )?,
                enclosure: exact_box(&root.bx, resources)?,
            },
            jumps,
            delta: None,
            loop_to: None,
            end: Some(TraceBefore {
                time: interval(&at.time)?,
                enclosure: exact_box(&at.ap, resources)?,
            }),
        };
        Ok(HybridAnswer::solved(SolverResult {
            method: SolverMethod::Unclassified,
            outcome: SolverOutcome::Unknown(Some(Box::new(trace))),
            coverage: SolverCoverage::Inductive,
        }))
    }

    /// Whether the flowpipe of `bx` alone still gets a claim rejection.
    #[implements("FR-1019-AC-2")]
    fn still_rejects(&mut self, mode: usize, bx: &HybridBox, cap: &Cap) -> Result<bool, Halt> {
        let start = Start {
            mode,
            bx: box_round(bx, self.set.bits, self.reader.resources())?,
            entries: Vec::new(),
        };
        let pipe = match self.pipe(std::slice::from_ref(&start), cap) {
            Ok(pipe) => pipe,
            Err(Halt::Give) => return Ok(false),
            Err(stop) => return Err(stop),
        };
        let coverage = Self::coverage(&pipe, cap, self.reader.resources())?;
        let value = wire::flowpipe(self.req.input.model(), &pipe.steps, self.reader.resources())?;
        Ok(self.probe(&value, &coverage)? == Some(fsl_replay::HybridProbeOutcome::ClaimRejected))
    }

    /// Candidate points of `bx`, then the halves whose flowpipe still gets a
    /// claim rejection, to `depth` levels.
    fn search(
        &mut self,
        entry: usize,
        mode: usize,
        bx: &HybridBox,
        depth: u32,
        ctx: &Ctx<'_>,
    ) -> Result<Option<Found>, Halt> {
        self.tick()?;
        if !bounded(bx, self.reader.resources())? {
            return Ok(None);
        }
        let mut points: Vec<Vec<Rational>> = Vec::new();
        for point in [
            corner(bx, false, self.reader.resources())?,
            midpoint(bx, self.reader.resources())?,
            corner(bx, true, self.reader.resources())?,
        ]
        .into_iter()
        .flatten()
        {
            points.push(point);
        }
        for point in points {
            self.tick()?;
            if let Some(found) = self.try_point(entry, mode, &point, ctx)? {
                return Ok(Some(found));
            }
        }
        if depth == 0 {
            return Ok(None);
        }
        let mut widest: Option<(usize, Rational)> = None;
        for (i, x) in bx.iter().enumerate() {
            self.tick()?;
            if let (Some(l), Some(u)) = (&x.lower, &x.upper) {
                let width = self.reader.resources().numbers().sub(u, l)?;
                let is_wider = match widest.as_ref() {
                    Some((_, current)) => self.reader.resources().numbers().compare(
                        &width,
                        current,
                        OrderingOperator::Greater,
                    )?,
                    None => true,
                };
                if is_wider {
                    widest = Some((i, width));
                }
            }
        }
        let Some((i, width)) = widest else {
            return Ok(None);
        };
        if self.reader.resources().numbers().compare(
            &width,
            &zero(self.reader.resources())?,
            OrderingOperator::LessOrEqual,
        )? {
            return Ok(None);
        }
        let Some(lower) = bx[i].lower.as_ref() else {
            return Ok(None);
        };
        let middle = self
            .reader
            .resources()
            .numbers()
            .add(lower, &half(&width, self.reader.resources())?)?;
        let mut low = self.reader.resources().numbers().copy_box(bx)?;
        low[i].upper = Some(self.reader.resources().numbers().copy(&middle)?);
        let mut high = self.reader.resources().numbers().copy_box(bx)?;
        high[i].lower = Some(middle);
        for part in [low, high] {
            self.tick()?;
            if self.still_rejects(mode, &part, &ctx.cap)? {
                if let Some(found) = self.search(entry, mode, &part, depth - 1, ctx)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    /// One candidate point, tested only against the entry that owns the box.
    #[implements("FR-1019-AC-2", "FR-1019-AC-10")]
    fn try_point(
        &mut self,
        entry: usize,
        mode: usize,
        point: &[Rational],
        ctx: &Ctx<'_>,
    ) -> Result<Option<Found>, Halt> {
        self.tick()?;
        if !self.reader.satisfies_initial(entry, point)? {
            return Ok(None);
        }
        match self.reader.polynomial_solution(mode, point)? {
            Some(_) => self.by_replay(mode, point, ctx),
            None => self.by_witness(mode, point, ctx),
        }
    }

    fn classify(&self, trace: &HybridTrace) -> Class {
        let bounds = HybridReplayBounds::new(u64::MAX, self.cancel.clone());
        match exact_replay_for(self.req.input, trace, &bounds) {
            Ok(ExactReplay::Reproduced(found)) => Class::Reproduced(found),
            Ok(ExactReplay::NotReproduced {
                check: ExactCheck::Claim,
                ..
            }) => Class::Early,
            _ => Class::Far,
        }
    }

    /// The earliest rational instant, at or after `now` and no later than the
    /// horizon, at which some transition of `mode` can be taken along
    /// `solution`. The guard's truth changes only at the zeros of its
    /// comparisons, so the instants tested are those, the points between
    /// them and one point after the last.
    #[implements("FR-1019-AC-2")]
    fn next_jump(
        &mut self,
        mode: usize,
        solution: &[Vec<Rational>],
        now: &Rational,
        horizon: &Rational,
    ) -> Result<Next, Halt> {
        let mut best: Option<(Rational, usize)> = None;
        let mut doubtful: Option<Rational> = None;
        for t in 0..self.reader.transitions(mode) {
            self.tick()?;
            let Some(mut instants) = self.reader.guard_instants(mode, t, solution)? else {
                return Ok(Next::Irrational);
            };
            let starts_zero = match instants.first() {
                Some(first) => first.is_zero(),
                None => false,
            };
            if !starts_zero {
                instants.insert(0, zero(self.reader.resources())?);
            }
            let mut tests: Vec<(Rational, bool)> = Vec::new();
            for (i, c) in instants.iter().enumerate() {
                self.tick()?;
                tests.push((self.reader.resources().numbers().copy(c)?, true));
                let after = match instants.get(i + 1) {
                    Some(next) => {
                        let sum = self.reader.resources().numbers().add(c, next)?;
                        let half = crate::solver::half(&sum, self.reader.resources())?;
                        half
                    }
                    None => self.reader.resources().numbers().add(
                        c,
                        &self
                            .reader
                            .resources()
                            .numbers()
                            .from_integer(&Integer::one())?,
                    )?,
                };
                tests.push((after, false));
            }
            for (local, exact_instant) in tests {
                self.tick()?;
                let at = self.reader.resources().numbers().add(now, &local)?;
                if self.reader.resources().numbers().compare(
                    &at,
                    horizon,
                    OrderingOperator::Greater,
                )? {
                    break;
                }
                let point = state_at(solution, &local, self.reader.resources())?;
                let pre = point_box(&point, self.reader.resources())?;
                if self.reader.fire(mode, t, &pre)?.is_none() {
                    continue;
                }
                if exact_instant {
                    let earlier = match best.as_ref() {
                        Some((current, _)) => self.reader.resources().numbers().compare(
                            &at,
                            current,
                            OrderingOperator::Less,
                        )?,
                        None => true,
                    };
                    if earlier {
                        best = Some((at, t));
                    }
                } else {
                    let earlier = match doubtful.as_ref() {
                        Some(current) => self.reader.resources().numbers().compare(
                            &at,
                            current,
                            OrderingOperator::Less,
                        )?,
                        None => true,
                    };
                    if earlier {
                        doubtful = Some(at);
                    }
                }
                break;
            }
        }
        let open_before = match (&best, &doubtful) {
            (Some((at, _)), Some(open)) => {
                self.reader
                    .resources()
                    .numbers()
                    .compare(open, at, OrderingOperator::Less)?
            }
            _ => false,
        };
        Ok(match (best, doubtful, open_before) {
            (Some(_), Some(_), true) => Next::Irrational,
            (None, Some(_), _) => Next::Irrational,
            (Some((at, transition)), _, _) => Next::Take { at, transition },
            (None, None, _) => Next::Never,
        })
    }

    /// Every dwell polynomial in time: the start-only prefix, then the least
    /// multiple of `2^-precision_bits` at which the prefix is a bad prefix,
    /// each decided by exact replay; when none is, the dwell ends at the
    /// least instant a guard holds, the reset is applied exactly, and the
    /// search continues in the target mode.
    #[implements("FR-1019-AC-2", "FR-1019-AC-10")]
    fn by_replay(
        &mut self,
        mode: usize,
        point: &[Rational],
        ctx: &Ctx<'_>,
    ) -> Result<Option<Found>, Halt> {
        let bits = self.set.bits;
        let mut current = mode;
        let mut state = point
            .iter()
            .map(|value| self.reader.resources().numbers().copy(value))
            .collect::<Result<Vec<_>, _>>()?;
        let mut now = zero(self.reader.resources())?;
        let mut jumps: Vec<TraceJump> = Vec::new();
        loop {
            let Some(solution) = self.reader.polynomial_solution(current, &state)? else {
                return Ok(None);
            };
            let next = if jumps.len() < ctx.jumps {
                self.next_jump(current, &solution, &now, &ctx.horizon)?
            } else {
                Next::Never
            };
            let limit = match &next {
                Next::Take { at, .. } => self.reader.resources().numbers().copy(at)?,
                Next::Never => self.reader.resources().numbers().copy(&ctx.horizon)?,
                Next::Irrational => return Ok(None),
            };
            if let Class::Reproduced(found) = self.classify(&trace_of(
                mode,
                point,
                &jumps,
                None,
                self.reader.resources(),
            )?) {
                return Ok(Some(Found {
                    counterexample: *found,
                    certificate: None,
                }));
            }
            let mut low = grid_count(&now, bits, self.reader.resources().numbers())?;
            let mut high = grid_count(&limit, bits, self.reader.resources().numbers())?;
            if self.reader.resources().numbers().compare(
                &grid_point(&high, bits, self.reader.resources().numbers())?,
                &limit,
                OrderingOperator::Greater,
            )? {
                if high.is_zero() {
                    high = Integer::from(-1_i64);
                } else {
                    high = self.reader.resources().numbers().integer(
                        filament_exact::IntegerArithmetic::Subtract(&high, &Integer::one()),
                    )?;
                }
            }
            let mut best: Option<HybridCounterexample> = None;
            while self.reader.resources().numbers().compare_integer(
                &low,
                &high,
                OrderingOperator::LessOrEqual,
            )? {
                self.tick()?;
                let n = mid(&low, &high, self.reader.resources().numbers())?;
                let tau = grid_point(&n, bits, self.reader.resources().numbers())?;
                let elapsed = self.reader.resources().numbers().sub(&tau, &now)?;
                let end = TraceBefore {
                    time: ExactInterval::point(
                        self.reader.resources().numbers().copy(&tau)?,
                        self.reader.resources().bounds(),
                        self.reader.resources().storage(),
                    )?,
                    enclosure: exact(
                        &state_at(&solution, &elapsed, self.reader.resources())?,
                        self.reader.resources(),
                    )?,
                };
                match self.classify(&trace_of(
                    mode,
                    point,
                    &jumps,
                    Some(&end),
                    self.reader.resources(),
                )?) {
                    Class::Reproduced(found) => {
                        best = Some(*found);
                        if n.is_zero() {
                            break;
                        }
                        high = self.reader.resources().numbers().integer(
                            filament_exact::IntegerArithmetic::Subtract(&n, &Integer::one()),
                        )?;
                    }
                    Class::Early => {
                        low =
                            self.reader.resources().numbers().integer(
                                filament_exact::IntegerArithmetic::Add(&n, &Integer::one()),
                            )?
                    }
                    Class::Far => {
                        if n.is_zero() {
                            break;
                        }
                        high = self.reader.resources().numbers().integer(
                            filament_exact::IntegerArithmetic::Subtract(&n, &Integer::one()),
                        )?;
                    }
                }
            }
            if best.is_none() {
                let end = TraceBefore {
                    time: ExactInterval::point(
                        self.reader.resources().numbers().copy(&limit)?,
                        self.reader.resources().bounds(),
                        self.reader.resources().storage(),
                    )?,
                    enclosure: exact(
                        &state_at(
                            &solution,
                            &self.reader.resources().numbers().sub(&limit, &now)?,
                            self.reader.resources(),
                        )?,
                        self.reader.resources(),
                    )?,
                };
                if let Class::Reproduced(found) = self.classify(&trace_of(
                    mode,
                    point,
                    &jumps,
                    Some(&end),
                    self.reader.resources(),
                )?) {
                    best = Some(*found);
                }
            }
            if let Some(counterexample) = best {
                return Ok(Some(Found {
                    counterexample,
                    certificate: None,
                }));
            }
            let Next::Take { at, transition } = next else {
                return Ok(None);
            };
            let pre = state_at(
                &solution,
                &self.reader.resources().numbers().sub(&at, &now)?,
                self.reader.resources(),
            )?;
            let Some(post) = self.reader.reset_point(current, transition, &pre)? else {
                return Ok(None);
            };
            let target = self.reader.target(current, transition);
            jumps.push(jump_to(
                transition,
                target,
                &at,
                exact(&pre, self.reader.resources())?,
                exact(&post, self.reader.resources())?,
                self.reader.resources(),
            )?);
            current = target;
            state = post;
            now = self.reader.resources().numbers().copy(&at)?;
        }
    }

    /// A flow whose rates depend on one another cyclically: Picard steps
    /// from the point until a step has a decisive box FSpec FR-652's
    /// `validated-witness` check accepts. First within the start's dwell,
    /// then following jumps whose guard is definitely true over the box
    /// reached.
    fn by_witness(
        &mut self,
        mode: usize,
        point: &[Rational],
        ctx: &Ctx<'_>,
    ) -> Result<Option<Found>, Halt> {
        for allowed in [0, ctx.jumps] {
            self.tick()?;
            if allowed == 0 || ctx.jumps > 0 {
                if let Some(found) = self.witness_run(mode, point, ctx, allowed)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    fn witness_run(
        &mut self,
        mode: usize,
        point: &[Rational],
        ctx: &Ctx,
        allowed: usize,
    ) -> Result<Option<Found>, Halt> {
        let bits = self.set.bits;
        let mut current = mode;
        let mut bx = point_box(point, self.reader.resources())?;
        let mut now = zero(self.reader.resources())?;
        let mut dwells: Vec<Vec<HybridReferenceWireStep>> = vec![Vec::new()];
        let mut jumps: Vec<TraceJump> = Vec::new();
        while self.reader.resources().numbers().compare(
            &now,
            &ctx.horizon,
            OrderingOperator::LessOrEqual,
        )? {
            self.tick()?;
            let mut chosen: Option<(Rational, HybridBox, bool)> = None;
            let mut h = self.reader.resources().numbers().copy(&self.set.step)?;
            'shrink: for _ in 0..=self.set.refine_depth {
                for uncontracted in [false, true] {
                    if let Some(ap) = self.picard(current, &bx, &h, true, uncontracted)? {
                        chosen = Some((
                            self.reader.resources().numbers().copy(&h)?,
                            ap,
                            uncontracted,
                        ));
                        break 'shrink;
                    }
                }
                h = half(&h, self.reader.resources())?;
            }
            let Some((h, ap, last)) = chosen else {
                return Ok(None);
            };
            let next_time = self.reader.resources().numbers().add(&now, &h)?;
            if let Some(open) = dwells.last_mut() {
                open.push(HybridReferenceWireStep {
                    mode: current,
                    time: (
                        self.reader.resources().numbers().copy(&now)?,
                        self.reader.resources().numbers().copy(&next_time)?,
                    ),
                    bx: self.reader.resources().numbers().copy_box(&bx)?,
                    ap: self.reader.resources().numbers().copy_box(&ap)?,
                    h: self.reader.resources().numbers().copy(&h)?,
                    from: None,
                });
            }
            let value = wire::witness(self.req.input.model(), &dwells, self.reader.resources())?;
            let bare = trace_of(mode, point, &jumps, None, self.reader.resources())?;
            match self.check_witness(&bare, &value) {
                Some(HybridCertificateOutcome::Accepted(HybridCertificateAcceptance::Witness(
                    decisive,
                ))) => {
                    let end = TraceBefore {
                        time: exact_copy(&decisive.time, self.reader.resources())?,
                        enclosure: decisive
                            .enclosure
                            .iter()
                            .map(|item| exact_copy(item, self.reader.resources()))
                            .collect::<Result<_, _>>()?,
                    };
                    let trace = trace_of(mode, point, &jumps, Some(&end), self.reader.resources())?;
                    return Ok(match self.check_witness(&trace, &value) {
                        Some(HybridCertificateOutcome::Accepted(_)) => Some(Found {
                            counterexample: HybridCounterexample {
                                kind: decisive.kind,
                                trace,
                            },
                            certificate: Some(value),
                        }),
                        _ => None,
                    });
                }
                Some(HybridCertificateOutcome::Rejected(rejection))
                    if rejection.rule == HybridCertificateRule::WitnessViolation && !last => {}
                _ => return Ok(None),
            }
            let rates = self.reader.rates(current, &ap)?;
            let advanced = box_round(
                &crate::box_arithmetic::box_advance(&bx, &h, &rates, self.reader.resources())?,
                bits,
                self.reader.resources(),
            )?;
            let mut taken = false;
            if jumps.len() < allowed {
                for t in 0..self.reader.transitions(current) {
                    self.tick()?;
                    if !self.reader.guard_defined(current, t, &advanced)?
                        || self.reader.guard_reading(current, t, &advanced)? != HybridTri::True
                        || !self.reader.resets_defined(current, t, &advanced)?
                    {
                        continue;
                    }
                    let Some(after) = self.reader.reset_box(current, t, &advanced)? else {
                        continue;
                    };
                    let after = box_round(&after, bits, self.reader.resources())?;
                    let target = self.reader.target(current, t);
                    if let Some(open) = dwells.last_mut() {
                        open.push(HybridReferenceWireStep {
                            mode: current,
                            time: (
                                self.reader.resources().numbers().copy(&next_time)?,
                                self.reader.resources().numbers().copy(&next_time)?,
                            ),
                            bx: self.reader.resources().numbers().copy_box(&advanced)?,
                            ap: self.reader.resources().numbers().copy_box(&advanced)?,
                            h: zero(self.reader.resources())?,
                            from: None,
                        });
                    }
                    jumps.push(jump_to(
                        t,
                        target,
                        &next_time,
                        exact_box(&advanced, self.reader.resources())?,
                        exact_box(&after, self.reader.resources())?,
                        self.reader.resources(),
                    )?);
                    dwells.push(Vec::new());
                    current = target;
                    bx = after;
                    taken = true;
                    break;
                }
            }
            if !taken {
                bx = advanced;
            }
            now = next_time;
        }
        Ok(None)
    }

    fn check_witness(
        &self,
        trace: &HybridTrace,
        value: &Value,
    ) -> Option<HybridCertificateOutcome> {
        let certificate = read_hybrid_certificate(
            self.req.input.model(),
            HybridCertificateExpect::Witness(trace),
            value,
        )
        .ok()?
        .ok()?;
        let bounds = check_bounds(self.cancel);
        check_hybrid_certificate_for(self.req.input, &certificate, None, Some(trace), &bounds).ok()
    }
}
