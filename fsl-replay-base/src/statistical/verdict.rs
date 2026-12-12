// SPDX-License-Identifier: AGPL-3.0-or-later
//! The completed statistical verdict, its basis, provenance and sampled
//! witness (FR-191 to FR-193): the values a result envelope carries.

use filament_exact::{CancelCause, Integer, Rational};
use filament_semantic_value::selection::DefinitionRef;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::{Draw, SampleEnd, SampledStep};
use ix_trace_rs::implements;

use super::claim::{Coverage, MeasureValue, StatisticalMethod, VerdictBound};
use crate::model_check::counterexample::UndefinedEvaluation;
use crate::shared_wire::bound::verdict::{Decision, SampledUndefined};

/// A claim's confidence parameters (ADR-024 PF-10): the error bounds `α`
/// and `β` and the indifference half-width `ι`, each in `(0, 1)`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StatisticalConfidence {
    alpha: Rational,
    beta: Rational,
    indifference: Rational,
}

impl StatisticalConfidence {
    /// The parameters `α`, `β` and `ι`.
    ///
    /// # Errors
    ///
    /// The first parameter, in that order, that is not in `(0, 1)`.
    pub fn new(
        alpha: Rational,
        beta: Rational,
        indifference: Rational,
    ) -> Result<Self, ConfidenceRefusal> {
        if !in_unit_open(&alpha) {
            return Err(ConfidenceRefusal::Alpha);
        }
        if !in_unit_open(&beta) {
            return Err(ConfidenceRefusal::Beta);
        }
        if !in_unit_open(&indifference) {
            return Err(ConfidenceRefusal::Indifference);
        }
        Ok(Self {
            alpha,
            beta,
            indifference,
        })
    }

    /// `α`, the bound on wrongly rejecting.
    pub fn alpha(&self) -> &Rational {
        &self.alpha
    }

    /// `β`, the bound on wrongly accepting.
    pub fn beta(&self) -> &Rational {
        &self.beta
    }

    /// `ι`, the indifference half-width.
    pub fn indifference(&self) -> &Rational {
        &self.indifference
    }
}

/// One statistical test's result (FR-189 `TestResult`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TestResult {
    /// The test's index `j`, in subject order.
    pub index: u32,
    /// The test's initial state, as its index in the subject's ordered
    /// initial states.
    pub initial: u32,
    /// The `over` binding, when the claim has one.
    pub binding: Option<ModelInstance>,
    /// The reference `binding` names, which the wire spells (FR-410).
    pub reference: Option<filament_exact::ObjectReference>,
    /// The test's decision.
    pub decision: Decision,
    /// The exact point estimate; `None` while the test has counted no
    /// sample, or for the regenerative method no cycle of positive weight.
    pub estimate: Option<Rational>,
    /// The interval, for Okamoto and the regenerative method; `None` for
    /// SPRT and for a test that ended before its method decided.
    pub interval: Option<(Rational, Rational)>,
    /// A quantile claim's empirical nearest-rank `q`-quantile of the
    /// measures of the activated samples counted (FR-192 "estimate"), the
    /// `⌈q · n⌉`-th smallest of the `n` counted; censored when that rank
    /// lies among the censored samples, which exceed every value. `None`
    /// for any other form and for a test that counted no sample.
    pub quantile: Option<MeasureValue>,
    /// Samples counted, or cycles closed.
    pub samples: u64,
    /// Samples drawn, or steps taken.
    pub draws: u64,
    /// The undefined evaluation that rejected the test, if one did.
    pub undefined: Option<SampledUndefined>,
}

/// What a statistical result rests on (FR-192 `StatisticalBasis`; ADR-024
/// SV-2).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StatisticalBasis {
    /// The request's method.
    pub method: StatisticalMethod,
    /// The base-2 grid exponent for timed delay sampling; `None` for an
    /// untimed run (FR-254).
    pub delay_grid_bits: Option<u32>,
    /// The claim's `α`, `β` and `ι`.
    pub confidence: StatisticalConfidence,
    /// Samples counted, or cycles closed, over every test.
    pub samples: u64,
    /// Samples drawn, or steps taken, over every test.
    pub draws: u64,
    /// The test count `m`.
    pub tests: u32,
    /// `α' = α / m`.
    pub alpha_per_test: Rational,
    /// `β' = β / m`.
    pub beta_per_test: Rational,
    /// The method's coverage.
    pub coverage: Coverage,
}

/// The trace indices one test used (FR-191; ADR-024 RP-1): `count` indices
/// `first`, `first + step`, … — `i · m + j` for sample `i` of test `j`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TraceRange {
    /// The first trace index, `j`.
    pub first: u64,
    /// The stride, `m`.
    pub step: u64,
    /// How many indices the test used.
    pub count: u64,
}

/// One test's provenance (FR-191).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TestProvenance {
    /// The test's index.
    pub index: u32,
    /// The test's initial state index.
    pub initial: u32,
    /// The `over` binding.
    pub binding: Option<ModelInstance>,
    /// The reference `binding` names, which the wire spells (FR-410).
    pub reference: Option<filament_exact::ObjectReference>,
    /// `reference` as the verdict writes it, spelled where the subject's
    /// declarations are held; `None` when nothing spelled it.
    pub binding_wire: Option<serde_json::Value>,
    /// The trace indices the test used.
    pub traces: TraceRange,
}

/// What a statistical run reproduces from (FR-191; ADR-024 RP-1).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StatisticalProvenance {
    /// The run's seed.
    pub seed: u64,
    /// The sampler's identity.
    pub sampler: DefinitionRef,
    /// The timed claim horizon, if one was sampled.
    pub timed_horizon: Option<Rational>,
    /// The base-2 timed delay grid exponent.
    pub delay_grid_bits: Option<u32>,
    /// Per-trace timed sample step budget.
    pub max_sample_steps: Option<u64>,
    /// Each test run, in order.
    pub tests: Vec<TestProvenance>,
}

/// What a sampled witness's claim evaluated to (FR-193): the sampled value
/// on the violating side of the claim's bound, or the undefined evaluation
/// that rejected its test.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum WitnessValue {
    /// The event's value (a quantile claim's reduced event among them):
    /// `false` against a `>= θ` bound, `true` against a `<= θ` bound.
    Event(bool),
    /// A mean-of-fraction sample's fraction, below `θ` against a `>= θ`
    /// bound or above it against a `<= θ` bound.
    Fraction(Rational),
    /// A quantile claim's activated sample whose measure is on the violating
    /// side of its PF-4 event: the measure's value, or censored.
    Measure(MeasureValue),
    /// The claim evaluated undefined on the sample (ADR-024 SV-11).
    Undefined(UndefinedEvaluation),
}

/// One sampled witness (FR-193; ADR-024 SV-6): a sample on the violating
/// side of the claim's bound, or one on which the claim evaluated
/// undefined, with the steps it took and their exact path probability.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SampledWitness {
    /// The test's index.
    pub test: u32,
    /// The sample's trace index.
    pub trace: u64,
    /// The sample's steps (FR-188), one per position after the first.
    pub steps: Vec<SampledStep>,
    /// How the timed run ended after its last position (FSpec FR-410
    /// "Sampled witness"); `None` for an untimed sample.
    pub end: Option<SampleEnd>,
    /// The product of the steps' probabilities.
    pub path_probability: Rational,
    /// What the claim evaluated to on the sample.
    pub value: WitnessValue,
    /// The sample's FSpec FR-410 spelling, or the first member with none,
    /// written by [`crate::outcome::counterexample::sampled_witness_wire`] while the sampled
    /// subject's declarations are at hand. `None` on a witness no run over
    /// a model subject spelled.
    pub wire: Option<Result<serde_json::Value, crate::outcome::UnspelledMember>>,
}

/// A completed run's verdict (FR-192 `StatisticalVerdict`).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StatisticalVerdict {
    /// Accepted when every test accepts, Rejected when any rejects,
    /// Undecided otherwise.
    pub decision: Decision,
    /// The bound the claim was judged against.
    pub bound: VerdictBound,
    /// The least favourable test's estimate.
    pub estimate: Option<Rational>,
    /// The least favourable test's interval.
    pub interval: Option<(Rational, Rational)>,
    /// The least favourable test's empirical quantile (FR-192).
    pub quantile: Option<MeasureValue>,
    /// What the verdict rests on.
    pub basis: StatisticalBasis,
    /// What it reproduces from.
    pub provenance: StatisticalProvenance,
    /// Each test's result, in order.
    pub tests: Vec<TestResult>,
    /// The sampled witnesses kept (FR-193): every undefined one, and up to
    /// `max_witnesses` others, the first in trace-index order across tests.
    pub witnesses: Vec<SampledWitness>,
    /// The number of violating witnesses sampled, including those dropped by
    /// the `max_witnesses` limit.
    pub witnesses_found: u64,
}

impl StatisticalVerdict {
    /// Bytes the verdict adds to an encoded record beyond its fixed size:
    /// its tests, its provenance's tests and each witness with its steps,
    /// draws, drawn values and rewards, and the spelled JSON each witness
    /// and test binding holds (FR-069-AC-4).
    #[implements("FR-069-AC-4")]
    pub(crate) fn measured_bytes(&self) -> usize {
        let step = |step: &SampledStep| {
            size_of::<SampledStep>()
                .saturating_add(step.draws.len().saturating_mul(size_of::<Draw>()))
                .saturating_add(
                    step.random
                        .len()
                        .saturating_add(step.rewards.len())
                        .saturating_mul(size_of::<filament_exact::Value>()),
                )
        };
        let witnesses = self.witnesses.iter().fold(0_usize, |bytes, witness| {
            // A crossing end holds one more step, drawn for its rewards.
            let crossing = match &witness.end {
                Some(SampleEnd::Crossing(crossing)) => Some(crossing.as_ref()),
                _ => None,
            };
            let steps = witness
                .steps
                .iter()
                .chain(crossing)
                .fold(0_usize, |sum, each| sum.saturating_add(step(each)));
            let spelled = match &witness.wire {
                Some(Ok(wire)) => encoded_bytes(wire),
                Some(Err(unspelled)) => unspelled.at.len(),
                None => 0,
            };
            bytes
                .saturating_add(size_of::<SampledWitness>())
                .saturating_add(steps)
                .saturating_add(spelled)
        });
        let bindings = self
            .provenance
            .tests
            .iter()
            .filter_map(|test| test.binding_wire.as_ref())
            .fold(0_usize, |sum, wire| sum.saturating_add(encoded_bytes(wire)));
        self.tests
            .len()
            .saturating_mul(size_of::<TestResult>())
            .saturating_add(
                self.provenance
                    .tests
                    .len()
                    .saturating_mul(size_of::<TestProvenance>()),
            )
            .saturating_add(witnesses)
            .saturating_add(bindings)
    }
}

fn in_unit_open(value: &Rational) -> bool {
    let zero = Rational::from_integer(Integer::zero());
    let one = Rational::from_integer(Integer::one());
    *value > zero && *value < one
}

/// The length of `value`'s JSON encoding, counted without building it.
fn encoded_bytes(value: &serde_json::Value) -> usize {
    struct Count(usize);
    impl std::io::Write for Count {
        fn write(&mut self, bytes: &[u8]) -> std::io::Result<usize> {
            self.0 = self.0.saturating_add(bytes.len());
            Ok(bytes.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }
    let mut count = Count(0);
    // The sink admits every write and a `Value`'s keys are strings.
    serde_json::to_writer(&mut count, value).map_or(usize::MAX, |()| count.0)
}

/// Why three rationals are not a claim's confidence parameters: the one
/// that lies outside `(0, 1)`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ConfidenceRefusal {
    /// `α` is not in `(0, 1)`.
    #[error("alpha is not in (0, 1)")]
    Alpha,
    /// `β` is not in `(0, 1)`.
    #[error("beta is not in (0, 1)")]
    Beta,
    /// `ι` is not in `(0, 1)`.
    #[error("indifference is not in (0, 1)")]
    Indifference,
}
