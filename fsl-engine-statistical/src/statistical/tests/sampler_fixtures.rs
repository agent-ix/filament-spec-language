// SPDX-License-Identifier: AGPL-3.0-or-later
// Shared test-only Service, Coin and Avail sampler fixtures.

/// The one-sample batch of a sampler that draws serially.
fn serial_sample_batch<S: BehaviourSampler>(
    sampler: &mut S,
    test: &TestSubject,
    seed: u64,
    traces: &[u64],
) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
    traces
        .first()
        .copied()
        .map(|trace| (trace, sampler.sample(test, seed, trace)))
        .into_iter()
        .collect()
}

/// A `tick` with no argument and no post-state.
fn not_markov() -> NotMarkov {
    let transition = fsl_eval::simulation::model::ScheduledIdentity {
        operation: r#""tick""#.to_owned(),
        receiver: filament_exact::ObjectReference::construct(
            test_ids::universe_id([1]),
            test_ids::effective_id([2]),
            filament_exact::ObjectId::construct(
                "n".to_owned(),
                run_context().bounds(),
                run_context().storage(),
            )
            .expect("a key"),
            run_context().bounds(),
            run_context().storage(),
        )
        .expect("a receiver reference"),
        arguments: Vec::new(),
    };
    let drawn_transition = filament_semantic_value::model_transition::ModelTransition::new(
        transition.operation.clone(),
        Some(
            fsl_eval::simulation::model::reference_canonical_text(&transition.receiver)
                .expect("a receiver"),
        ),
        Vec::new(),
        filament_canonical::Limits::new(u64::MAX),
    )
    .expect("a transition");
    NotMarkov {
        state: fsl_eval::simulation::StateKey::from_canonical_bytes(b"\"healthy\"".to_vec()),
        transition,
        drawn_transition,
        random: Vec::new(),
        post_states: 0,
        post_state_examples: Vec::new(),
    }
}

fn weights(values: &[i64]) -> Vec<Rational> {
    values.iter().map(|value| int(*value)).collect()
}

fn draw(seed: u64, trace: u64, step: u64, choice: u32, weights: &[Rational]) -> usize {
    weighted_choice(
        ChoicePoint {
            seed,
            trace,
            step,
            choice,
        },
        weights,
        run_context().bounds(),
        run_context().storage(),
    )
    .expect("positive weights within the draw range")
}

fn sampler_ref() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("sampler reference")
}

fn confidence(iota: Rational) -> StatisticalConfidence {
    StatisticalConfidence::new(ratio(1, 100), ratio(1, 100), iota).expect("confidence")
}

fn claim(
    form: ClaimForm,
    comparison: Comparison,
    threshold: Rational,
    iota: Rational,
) -> StatisticalClaim {
    StatisticalClaim::new(
        form,
        ClaimBound {
            comparison,
            threshold: boxed(threshold),
        },
        confidence(iota),
        &num(),
    )
    .expect("claim")
}

fn one_test() -> Vec<TestSubject> {
    vec![TestSubject {
        initial: 0,
        binding: None,
        reference: None,
    }]
}

fn request<'a>(
    claim: &'a StatisticalClaim,
    tests: &'a [TestSubject],
    method: StatisticalMethod,
    sampler: &'a DefinitionRef,
) -> SampledRequest<'a> {
    SampledRequest {
        workers: 1,
        claim,
        tests,
        method,
        seed: 7,
        sampler,
        limits: StatisticalLimits::default(),
        max_witnesses: DEFAULT_MAX_WITNESSES,
        timed_sampling: TimedSampling::default(),
    }
}

fn run<S: BehaviourSampler>(request: SampledRequest<'_>, sampler: &mut S) -> StatisticalOutcome {
    check_sampled(request, sampler, &num()).expect("a statistical outcome")
}

/// No walk: the Bernoulli samplers never run the regenerative method.
struct NoWalk;

impl RegenerationWalk for NoWalk {
    fn step(&mut self) -> Result<WalkStep, SampleHalt> {
        Err(SampleHalt::NotMarkov(Box::new(not_markov())))
    }

    fn start_recurs(&mut self, _max_states: u64) -> Result<bool, SampleHalt> {
        Ok(true)
    }
}

/// ADR-024 §7.2's `Service` latency: per attempt `d ~ {1: 90, 3: 7, 12: 3}`
/// ms at choice 0 and `outcome ~ {Ok: 98, Fail: 2}` at choice 1; a failed
/// first attempt is followed by a second, and `M` is the summed `d`. With
/// `activation`, `request` first sets `phase = Busy` with probability 1/2
/// (FR-189-AC-4's variant), otherwise the sample is not activated.
struct Service {
    threshold: i64,
    activation: bool,
    durations: Vec<Rational>,
    outcomes: Vec<Rational>,
    coin: Vec<Rational>,
    /// Each drawn sample's (initial state, trace index) in draw order.
    drawn: Vec<(u32, u64)>,
    /// Each activated sample's `M`, by trace index.
    latencies: BTreeMap<u64, i64>,
    /// Each activated sample's attempts, by trace index: the index of `d`
    /// drawn and whether the attempt failed.
    attempts: BTreeMap<u64, Vec<(usize, bool)>>,
}

impl Service {
    fn new(threshold: i64) -> Self {
        Self {
            threshold,
            activation: false,
            durations: weights(&[90, 7, 3]),
            outcomes: weights(&[98, 2]),
            coin: weights(&[1, 1]),
            drawn: Vec::new(),
            latencies: BTreeMap::new(),
            attempts: BTreeMap::new(),
        }
    }

    fn activated(threshold: i64) -> Self {
        Self {
            activation: true,
            ..Self::new(threshold)
        }
    }
}

const MILLISECONDS: [i64; 3] = [1, 3, 12];

impl Service {
    fn read(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Result<Sample, SampleHalt> {
        self.drawn.push((test.initial, trace));
        let mut step = 0;
        if self.activation {
            if draw(seed, trace, step, 0, &self.coin) == 1 {
                return Ok(Sample::NotActivated);
            }
            step += 1;
        }
        let mut latency = 0;
        let mut attempts = Vec::new();
        for _attempt in 0..2 {
            let duration = draw(seed, trace, step, 0, &self.durations);
            latency += MILLISECONDS[duration];
            let failed = draw(seed, trace, step, 1, &self.outcomes) == 1;
            attempts.push((duration, failed));
            step += 1;
            if !failed {
                break;
            }
        }
        self.latencies.insert(trace, latency);
        self.attempts.insert(trace, attempts);
        let (event, _) = reduce_quantile(
            boxed(ratio(95, 100)),
            QuantileComparison::AtMost,
            boxed(int(self.threshold)),
        );
        let value = MeasureValue::Value(int(latency));
        Ok(Sample::Measured {
            holds: event.holds(&value, &num())?,
            value,
        })
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

/// FR-189-AC-6's `Coin`: `v` starts 0 and each `flip` draws `b ~ {0: 1,
/// 1: 1}` at choice 0; `1 / (1 − c.v)` is undefined at the first position
/// with `v = 1`.
struct Coin {
    bit: Vec<Rational>,
    calls: u64,
}

fn coin_position(seed: u64, trace: u64, bit: &[Rational]) -> Option<u64> {
    (0_u64..3)
        .find(|step| draw(seed, trace, *step, 0, bit) == 1)
        .map(|step| step + 1)
}

impl Coin {
    fn read(&mut self, _test: &TestSubject, seed: u64, trace: u64) -> Result<Sample, SampleHalt> {
        self.calls += 1;
        Ok(match coin_position(seed, trace, &self.bit) {
            Some(position) => Sample::Undefined(UndefinedEvaluation {
                site: UndefinedSite {
                    position,
                    state_key: fsl_eval::simulation::StateKey::from_canonical_bytes(
                        b"\"v = 1\"".to_vec(),
                    ),
                    locus: UndefinedLocus::Contract("holds(1 / (1 - c.v) = 1)".to_owned()),
                    transition: None,
                    time: None,
                },
                cause: UndefinedCause::Kernel(filament_exact::Undefined::DivisionByZero),
            }),
            None => Sample::Event(true),
        })
    }

    fn walk(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> NoWalk {
        NoWalk
    }
}

/// Each closed cycle's `(Y, L)`, as a walk recorded it.
type CycleLog = Rc<RefCell<Vec<(Rational, Rational)>>>;

/// ADR-024 §7.3's `Avail`: at `up`, `tick` draws `fail ~ {true: 1, false:
/// 1999}`; at `down`, `repair` draws `ok ~ {true: 9, false: 1}`; each at
/// choice 0, the one random parameter of the one enabled operation. With
/// `transient`, the walk starts at a start state no step re-enters; with
/// `duration`, an up position weighs 1 (`tick`) and a down position 3
/// (`repair`).
#[derive(Default)]
struct Avail {
    transient: bool,
    duration: bool,
    cycles: CycleLog,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Node {
    Start,
    Up,
    Down,
}

struct AvailWalk {
    seed: u64,
    trace: u64,
    step: u64,
    node: Node,
    initial: Node,
    duration: bool,
    fail: Vec<Rational>,
    repair: Vec<Rational>,
    open: (Rational, Rational),
    cycles: CycleLog,
}

impl RegenerationWalk for AvailWalk {
    fn step(&mut self) -> Result<WalkStep, SampleHalt> {
        let (holds, weight, next) = match self.node {
            Node::Start => (false, 1, Node::Up),
            Node::Up => {
                let failed = draw(self.seed, self.trace, self.step, 0, &self.fail) == 0;
                (true, 1, if failed { Node::Down } else { Node::Up })
            }
            Node::Down => {
                let repaired = draw(self.seed, self.trace, self.step, 0, &self.repair) == 0;
                let weight = if self.duration { 3 } else { 1 };
                (false, weight, if repaired { Node::Up } else { Node::Down })
            }
        };
        self.step += 1;
        self.node = next;
        let weight = int(weight);
        if holds {
            self.open.0 = add(&self.open.0, &weight);
        }
        self.open.1 = add(&self.open.1, &weight);
        let returned = next == self.initial;
        if returned {
            let cycle = std::mem::replace(&mut self.open, (int(0), int(0)));
            self.cycles.borrow_mut().push(cycle);
        }
        Ok(WalkStep::Position {
            holds,
            weight: Weight::new(weight, &num()).expect("a non-negative weight"),
            returned,
        })
    }

    fn start_recurs(&mut self, _max_states: u64) -> Result<bool, SampleHalt> {
        Ok(true)
    }
}

impl Avail {
    fn read(&mut self, _test: &TestSubject, _seed: u64, _trace: u64) -> Result<Sample, SampleHalt> {
        Err(SampleHalt::NotMarkov(Box::new(not_markov())))
    }

    fn walk(&mut self, _test: &TestSubject, seed: u64, trace: u64) -> AvailWalk {
        let initial = if self.transient {
            Node::Start
        } else {
            Node::Up
        };
        AvailWalk {
            seed,
            trace,
            step: 0,
            node: initial,
            initial,
            duration: self.duration,
            fail: weights(&[1, 1999]),
            repair: weights(&[9, 1]),
            open: (int(0), int(0)),
            cycles: Rc::clone(&self.cycles),
        }
    }
}

/// ADR-024 §7.3's `LongRun`: `long-run fraction holds(v.up) >= 0.999` at
/// `ι = 1/5000`, or `<= 0.9995` with the same confidence.
fn long_run(comparison: Comparison, threshold: Rational) -> StatisticalClaim {
    claim(
        ClaimForm::LongRunFraction,
        comparison,
        threshold,
        ratio(1, 5000),
    )
}

macro_rules! sampled_fixture {
    ($fixture:ty, $walk:ty) => {
        impl BehaviourSampler for $fixture {
            type Walk = $walk;

            fn sample_batch_width(&self) -> usize {
                1
            }

            fn sample(
                &mut self,
                test: &TestSubject,
                seed: u64,
                trace: u64,
            ) -> Result<Drawn, SampleHalt> {
                self.read(test, seed, trace).map(|sample| Drawn {
                    sample,
                    steps: Vec::new(),
                    end: None,
                })
            }

            fn sample_batch(
                &mut self,
                test: &TestSubject,
                seed: u64,
                traces: &[u64],
            ) -> Vec<(u64, Result<Drawn, SampleHalt>)> {
                serial_sample_batch(self, test, seed, traces)
            }

            fn walk(&mut self, test: &TestSubject, seed: u64, trace: u64) -> Self::Walk {
                <$fixture>::walk(self, test, seed, trace)
            }
        }
    };
}

sampled_fixture!(Service, NoWalk);
sampled_fixture!(Coin, NoWalk);
sampled_fixture!(Avail, AvailWalk);

/// ADR-024 §7.2's `P95` at `c` milliseconds: `quantile 0.95 of M <= c`,
/// reduced to `Pr(M <= c) >= 0.95` at `ι = 1/100`.
fn p95() -> StatisticalClaim {
    p95_at(5)
}

/// `quantile 0.95 of M <= milliseconds` at `ι = 1/100`.
fn p95_at(milliseconds: i64) -> StatisticalClaim {
    StatisticalClaim::quantile(
        boxed(ratio(95, 100)),
        QuantileComparison::AtMost,
        boxed(int(milliseconds)),
        confidence(ratio(1, 100)),
        &num(),
    )
    .expect("P95")
}

fn completed(outcome: StatisticalOutcome) -> StatisticalVerdict {
    match outcome {
        StatisticalOutcome::Completed(verdict) => *verdict,
        other => panic!("expected a completed run, got {other:?}"),
    }
}

/// ADR-024 §7.1's `NoFault`: `probability >= 0.999` at `ι = 1/2000`.
fn no_fault() -> StatisticalClaim {
    claim(
        ClaimForm::Probability,
        Comparison::AtLeast,
        ratio(999, 1000),
        ratio(1, 2000),
    )
}
