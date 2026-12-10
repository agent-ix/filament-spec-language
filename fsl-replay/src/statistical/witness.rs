// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-193 "Replay" and "The qualitative claim" (ADR-024 SV-7, SV-8): the
//! replay of one sampled witness, and its conversion to an ADR-018
//! counterexample.
//!
//! A witness replays from its recorded draws, never by trusting them: the
//! record checkers [`fsl_eval::simulation::replay_record`] and
//! [`fsl_eval::simulation::replay_timed_record`] re-derive each recorded draw
//! at its choice index and replay each step without running the sampler
//! (each drawn value in its support, each draw re-derived from the seed, the
//! trace index, the step, the choice index and, for a delay, `q`, the path
//! probability recomputed exactly). The value check reads the claim again on
//! the replayed sample. The layer-A engine owns that reading (ADR-011
//! layering: `fsl-replay` is layer 6 and does not depend on `fsl-analyze`),
//! so it reaches this module through the [`WitnessReader`] seam, as FR-128's
//! replay reaches its `holds` atoms through `ModelLetters`.

use filament_checked::model::task::Workload;
use filament_exact::Cancel;
use filament_exact::{Integer, Rational};
use filament_semantic_value::catalog::CatalogCode;
use fsl_eval::simulation::model::{ClauseOutcome, ModelSystem, TimedSystem, TransitionId};
use fsl_eval::simulation::{
    replay_record, SampleEnd, SampleStop, SampledDisagreement, SampledPosition, SampledRecord,
    SampledReplay, SampledReplayRefusal, SampledStep, TransitionSystem,
};
use fsl_semantics::check::NegotiationOutcome;
use ix_trace_rs::implements;

use super::{SampledWitness, StatisticalProvenance, TestProvenance, WitnessValue};
use crate::model_check::counterexample::{CounterexampleKind, ModelStep, TemporalCounterexample};

/// What the claim reads on one recomputed sample (FR-193 "Replay"): the
/// value it would keep as a witness, and the sample's steps.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WitnessReading {
    /// The value of a sample on the violating side of the claim's bound, or
    /// the undefined evaluation of the claim; `None` for a sample that is
    /// neither.
    pub value: Option<WitnessValue>,
    /// The recomputed sample's steps.
    pub steps: Vec<SampledStep>,
    /// How the timed run ended after its last position; `None` for an
    /// untimed sample.
    pub end: Option<SampleEnd>,
}

/// What the claim reads on a recorded timed run replayed from its draws
/// (FSpec FR-410 "Witness replay").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RecordedReading {
    /// The record replays: the claim's reading on the replayed run.
    Reproduced(Box<WitnessReading>),
    /// A re-derived draw, a replayed step or the run end disagrees with the
    /// record.
    Disagrees(SampledDisagreement),
}

/// Why the claim could not be read on a recomputed sample.
#[derive(Debug)]
pub enum WitnessReadStop {
    /// The sampler stopped.
    Sample(Box<SampleStop>),
    /// A semantic family stopped while reading the recomputed claim.
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original shared semantic-family stop, retained without copying its cause.
    FamilyIncompleteShared(std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The bounded event's automaton would exceed its state limit, at the
    /// value it was set to (FR-126 `ResourceExhausted`).
    AutomatonStates {
        /// The limit's value.
        value: u64,
    },
    /// A claim predicate's read was refused with no value undefined.
    PredicateRefused(Box<ClauseOutcome>),
    /// The original shared predicate read stopped without a value.
    PredicateShared(std::sync::Arc<ClauseOutcome>),
    /// The recorded timed run is one the subject does not admit, or the
    /// subject stopped while it replayed.
    Record(Box<SampledReplayRefusal>),
    /// The witness reader does not implement this timed claim reading: a
    /// reader with no timed readings, or a timed long-run fraction, whose
    /// windowless walk the timed record checker does not replay.
    TimedUnsupported,
}

/// The seam to the layer-A engine that read the claim when the witness was
/// kept (FR-189 "Per sample").
pub trait WitnessReader {
    /// Read the claim on `positions`, the positions the replay of
    /// `witness`, an untimed sample of `test`, reaches (the start first),
    /// with no sampler (FSpec FR-410 "Witness replay"). The reading takes
    /// each step from the record; one that needs a step past it disagrees
    /// with [`SampledDisagreement::End`]. A long-run fraction, whose only
    /// witness is an undefined one, is read at the record's last position.
    ///
    /// # Errors
    ///
    /// A [`WitnessReadStop`] when the claim cannot be read.
    fn read_replayed(
        &mut self,
        test: &TestProvenance,
        witness: &SampledWitness,
        positions: &[SampledPosition],
    ) -> Result<RecordedReading, WitnessReadStop>;

    /// Replay `witness`, a timed sample of `test` at `trace` under `seed`
    /// with the delay grid `q`, from its recorded draws with the window rule
    /// of the claim and no sampler, and read the claim on the replayed run
    /// (FR-254 "Replay of draws", FSpec FR-410 "Witness replay").
    /// Implementations that do not read timed claims keep the default
    /// refusal.
    fn read_recorded(
        &mut self,
        _test: &TestProvenance,
        _seed: u64,
        _trace: u64,
        _q: u32,
        _witness: &SampledWitness,
    ) -> Result<RecordedReading, WitnessReadStop> {
        Err(WitnessReadStop::TimedUnsupported)
    }
}

/// The subject a witness replays over: the admitted system, the workload
/// the claim runs under, and what the verdict recorded (FR-191).
#[derive(Clone, Copy)]
pub struct WitnessReplay<'a> {
    /// The admitted model system.
    pub system: &'a ModelSystem<'a>,
    /// The timed subject for FR-254 witnesses, when the claim was timed.
    pub timed: Option<&'a TimedSystem<'a, 'a>>,
    /// The workload the claim runs under.
    pub workload: &'a Workload,
    /// The verdict's provenance: the seed, the sampler and each test's
    /// initial state and binding.
    pub provenance: &'a StatisticalProvenance,
    /// The cancellation handle (FR-276).
    pub cancel: &'a Cancel,
}

/// Where a replayed witness disagrees with its record (FR-193 "Replay").
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SampledParity {
    /// A re-derived draw, a replayed step, the run end or the path
    /// probability differs.
    Draw(SampledDisagreement),
    /// The recomputed sample takes a different number of steps.
    Length {
        /// The recorded step count.
        recorded: u64,
        /// The recomputed step count.
        replayed: u64,
    },
    /// The claim reads another value on the recomputed sample.
    Value {
        /// The recorded value.
        recorded: Box<WitnessValue>,
        /// The recomputed value, `None` when the sample is not a witness.
        replayed: Option<Box<WitnessValue>>,
    },
}

/// A sampled witness's replay (FR-193 "Outputs"). It never changes the
/// item's `measured` record, which the caller holds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SampledWitnessReplay {
    /// Every check agrees.
    Reproduced,
    /// `Inconclusive(ReplayParity)`: a check disagrees.
    Inconclusive(SampledParity),
}

/// Why a witness is refused before it settles (FR-193 "Replay").
#[derive(Debug, thiserror::Error)]
pub enum SampledWitnessRefusal {
    /// The original native initial-domain construction failed physically.
    #[error("{0:?}")]
    NativeConstruction(fsl_eval::simulation::ExpansionStop),
    /// The provenance records no test of the witness's index.
    #[error("the provenance records no test {test}")]
    UnknownTest {
        /// The witness's test index.
        test: u32,
    },
    /// The test's initial state is not one of the subject's.
    #[error("test {test} starts at initial state {initial}, which the subject does not have")]
    UnknownInitial {
        /// The test's index.
        test: u32,
        /// The initial-state index.
        initial: u32,
    },
    /// A recorded value lies outside its support, or the recomputation
    /// stopped.
    #[error(transparent)]
    Draw(#[from] SampledReplayRefusal),
    /// The claim could not be read on the recomputed sample.
    #[error("the claim could not be read on the recomputed sample: {0:?}")]
    Read(WitnessReadStop),
}

/// `invalid_runtime_input`/`invalid-value`: a witness no subject has.
const INVALID_VALUE: CatalogCode = CatalogCode::new("invalid_runtime_input", "invalid-value");

/// `cancelled`/`caller-cancelled`: the caller's `Cancel` handle fired.
const CANCELLED: CatalogCode = CatalogCode::new("cancelled", "caller-cancelled");

/// `unsupported_projection`/`unsupported-requested-capability`: the witness
/// names a sampler this one is not (FR-192).
const UNSUPPORTED: CatalogCode = NegotiationOutcome::UnsupportedRequestedCapability.code();

/// `unsupported_projection`/`not-markov`: the sample took a step that is not
/// Markov (ADR-024 PM-3).
const NOT_MARKOV: CatalogCode = CatalogCode::new("unsupported_projection", "not-markov");

/// `resource_exhausted`/`max-automaton-states`: FR-126's limit on the bounded
/// event's automaton, not the evaluation meter's.
const AUTOMATON_STATES: CatalogCode =
    CatalogCode::new("resource_exhausted", "max-automaton-states");

/// `runtime_invariant`/`established-invariant-broken`: a stop with no code
/// of FR-193's own.
const BROKEN: CatalogCode = CatalogCode::new("runtime_invariant", "established-invariant-broken");

impl SampledWitnessRefusal {
    /// The catalog code of the refusal. A witness the provenance or subject
    /// does not place, a record the subject does not admit (a value or delay
    /// outside its support, a race no sample takes, a malformed reward list,
    /// a timed witness with no run end) and a `TotalAboveDrawRange` are
    /// `invalid_runtime_input`/`invalid-value` (FR-193 "Replay", FSpec FR-410
    /// "Witness replay"); an expansion stop keeps its own code; a cancelled
    /// replay, another sampler, a non-Markov step and the automaton limit
    /// each have their own; only an undecided successor, a refused predicate
    /// or another stop of the timed subject is a broken invariant.
    /// Shared predicate stops retain their typed source without a static code.
    #[implements("FR-090-AC-27")]
    pub fn catalog_code(&self) -> Option<CatalogCode> {
        Some(match self {
            Self::NativeConstruction(stop) => stop.cause,
            Self::UnknownTest { .. } | Self::UnknownInitial { .. } => INVALID_VALUE,
            Self::Draw(refusal) => refusal_code(refusal),
            Self::Read(WitnessReadStop::Record(refusal)) => refusal_code(refusal),
            Self::Read(WitnessReadStop::Sample(stop)) => stop_code(stop),
            // This cause can carry a dynamic catalog code and fields. Callers
            // must preserve the typed stop instead of narrowing it to a code.
            Self::Read(WitnessReadStop::FamilyIncomplete(_))
            | Self::Read(WitnessReadStop::FamilyIncompleteShared(_)) => return None,
            // The source may carry native fields or a physical allocation point.
            Self::Read(WitnessReadStop::PredicateShared(_)) => return None,
            Self::Read(WitnessReadStop::AutomatonStates { .. }) => AUTOMATON_STATES,
            Self::Read(WitnessReadStop::PredicateRefused(_)) => BROKEN,
            Self::Read(WitnessReadStop::TimedUnsupported) => UNSUPPORTED,
        })
    }
}

fn refusal_code(refusal: &SampledReplayRefusal) -> CatalogCode {
    refusal.catalog_code().unwrap_or_else(|| match refusal {
        SampledReplayRefusal::Sample(stop) => stop_code(stop),
        SampledReplayRefusal::Timed(fsl_eval::simulation::model::TimedStop::Expansion(stop)) => {
            stop.cause
        }
        SampledReplayRefusal::Timed(_) => BROKEN,
        SampledReplayRefusal::OutsideSupport { .. }
        | SampledReplayRefusal::DelayOutsideSupport { .. }
        | SampledReplayRefusal::NotAdmitted { .. }
        | SampledReplayRefusal::Rewards { .. }
        | SampledReplayRefusal::MissingEnd => INVALID_VALUE,
    })
}

fn stop_code(stop: &SampleStop) -> CatalogCode {
    match stop {
        SampleStop::TotalAboveDrawRange(_) => INVALID_VALUE,
        SampleStop::Expansion(stop) => stop.cause,
        SampleStop::GeneratorMismatch { .. } => UNSUPPORTED,
        SampleStop::NotMarkov(_) => NOT_MARKOV,
        SampleStop::Cancelled(_) => CANCELLED,
        // A replayed step is one the sampler already took, so an undecided
        // successor there is a broken invariant.
        SampleStop::UndecidedSuccessor | SampleStop::UndefinedContract(_) => BROKEN,
    }
}

/// FR-193 "Replay": replay `witness` over `replay`. The draw checks run
/// first, from the recorded draws and without the sampler, and refuse a
/// recorded value outside its support; `reader` then reads the claim on the
/// replayed sample, whose length and value must be the record's. Over a
/// timed subject the reader replays the record itself, through the claim's
/// window rule. The witness and the verdict it came from are not changed.
///
/// # Errors
///
/// [`SampledWitnessRefusal`] for a witness the provenance does not place,
/// a value outside its support, a recomputation that stops, or a claim that
/// cannot be read.
pub fn replay_sampled_witness(
    replay: &WitnessReplay<'_>,
    witness: &SampledWitness,
    reader: &mut dyn WitnessReader,
) -> Result<SampledWitnessReplay, SampledWitnessRefusal> {
    let test = test_of(replay.provenance, witness)?;
    // A timed claim's reader owns the rule that starts and ends a sample's
    // window (an `elapsed` window starts at the first `A`), so the record is
    // replayed through the reader, which checks it draw by draw.
    // A long-run fraction over a timed subject has no window, and the timed
    // record checker replays windowed runs only.
    if replay.provenance.timed_horizon.is_none() && witness.end.is_some() {
        return Err(SampledWitnessRefusal::Read(
            WitnessReadStop::TimedUnsupported,
        ));
    }
    if replay.provenance.timed_horizon.is_some() {
        let timed = replay.timed.ok_or(SampledWitnessRefusal::Read(
            WitnessReadStop::TimedUnsupported,
        ))?;
        let initial_count = timed
            .initial()
            .map_err(SampledWitnessRefusal::NativeConstruction)?
            .len();
        if usize::try_from(test.initial)
            .ok()
            .is_none_or(|initial| initial >= initial_count)
        {
            return Err(SampledWitnessRefusal::UnknownInitial {
                test: test.index,
                initial: test.initial,
            });
        }
        let q = replay
            .provenance
            .delay_grid_bits
            .ok_or_else(|| SampledWitnessRefusal::Read(WitnessReadStop::TimedUnsupported))?;
        let reading = match reader
            .read_recorded(test, replay.provenance.seed, witness.trace, q, witness)
            .map_err(SampledWitnessRefusal::Read)?
        {
            RecordedReading::Reproduced(reading) => *reading,
            RecordedReading::Disagrees(disagreement) => {
                return Ok(SampledWitnessReplay::Inconclusive(SampledParity::Draw(
                    disagreement,
                )));
            }
        };
        let recomputed = reading
            .steps
            .iter()
            .fold(Rational::from_integer(Integer::one()), |product, step| {
                product.mul(&step.probability)
            });
        if recomputed != witness.path_probability {
            return Ok(SampledWitnessReplay::Inconclusive(SampledParity::Draw(
                SampledDisagreement::PathProbability { recomputed },
            )));
        }
        if reading.value.as_ref() != Some(&witness.value) {
            return Ok(SampledWitnessReplay::Inconclusive(SampledParity::Value {
                recorded: Box::new(witness.value.clone()),
                replayed: reading.value.map(Box::new),
            }));
        }
        return Ok(SampledWitnessReplay::Reproduced);
    }
    let initials = replay
        .system
        .try_initial()
        .map_err(SampledWitnessRefusal::NativeConstruction)?;
    let start = usize::try_from(test.initial)
        .ok()
        .and_then(|index| initials.into_iter().nth(index))
        .ok_or(SampledWitnessRefusal::UnknownInitial {
            test: test.index,
            initial: test.initial,
        })?;
    let drawn = replay_record(
        replay.system,
        replay.workload,
        &start,
        &replay.provenance.sampler,
        replay.provenance.seed,
        SampledRecord {
            trace: witness.trace,
            steps: &witness.steps,
            path_probability: &witness.path_probability,
        },
        replay.cancel,
    )?;
    let positions = match drawn {
        SampledReplay::Reproduced(positions) => positions,
        SampledReplay::Disagrees(disagreement) => {
            return Ok(SampledWitnessReplay::Inconclusive(SampledParity::Draw(
                disagreement,
            )));
        }
    };
    let recorded = u64::try_from(witness.steps.len()).unwrap_or(u64::MAX);
    let reading = match reader
        .read_replayed(test, witness, &positions)
        .map_err(SampledWitnessRefusal::Read)?
    {
        RecordedReading::Reproduced(reading) => *reading,
        RecordedReading::Disagrees(disagreement) => {
            return Ok(SampledWitnessReplay::Inconclusive(SampledParity::Draw(
                disagreement,
            )));
        }
    };
    let replayed = u64::try_from(reading.steps.len()).unwrap_or(u64::MAX);
    if replayed != recorded {
        return Ok(SampledWitnessReplay::Inconclusive(SampledParity::Length {
            recorded,
            replayed,
        }));
    }
    if reading.value.as_ref() != Some(&witness.value) {
        return Ok(SampledWitnessReplay::Inconclusive(SampledParity::Value {
            recorded: Box::new(witness.value.clone()),
            replayed: reading.value.map(Box::new),
        }));
    }
    Ok(SampledWitnessReplay::Reproduced)
}

fn test_of<'p>(
    provenance: &'p StatisticalProvenance,
    witness: &SampledWitness,
) -> Result<&'p TestProvenance, SampledWitnessRefusal> {
    provenance
        .tests
        .iter()
        .find(|test| test.index == witness.test)
        .ok_or(SampledWitnessRefusal::UnknownTest { test: witness.test })
}

impl SampledWitness {
    /// FR-193 "The qualitative claim" (ADR-024 SV-7): the ADR-018
    /// counterexample over the same subject that this witness is: the
    /// initial state and binding the provenance records for its test, and
    /// its steps up to a terminal stutter. An undefined witness is the
    /// undefined-evaluation counterexample of its evaluation (UE-5); any
    /// other refutes the formula.
    ///
    /// # Errors
    ///
    /// [`SampledWitnessRefusal::UnknownTest`] when the provenance records no
    /// test of the witness's index.
    pub fn counterexample(
        &self,
        provenance: &StatisticalProvenance,
    ) -> Result<TemporalCounterexample, SampledWitnessRefusal> {
        let test = test_of(provenance, self)?;
        let initial_state =
            usize::try_from(test.initial).map_err(|_| SampledWitnessRefusal::UnknownInitial {
                test: test.index,
                initial: test.initial,
            })?;
        let prefix = self
            .steps
            .iter()
            .map_while(|step| match &step.transition {
                TransitionId::Operation(transition) => Some(ModelStep {
                    transition: transition.clone(),
                    post_state: step.post_state.clone(),
                    delay: None,
                }),
                TransitionId::Stutter => None,
            })
            .collect();
        let kind = match &self.value {
            WitnessValue::Undefined(evaluation) => {
                CounterexampleKind::UndefinedEvaluation(evaluation.clone())
            }
            WitnessValue::Event(_) | WitnessValue::Fraction(_) | WitnessValue::Measure(_) => {
                CounterexampleKind::Formula
            }
        };
        Ok(TemporalCounterexample {
            initial_state,
            prefix,
            over_binding: test.binding.clone(),
            fairness: Vec::new(),
            kind,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        })
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{CancelCause, ObjectId, ObjectReference};
    use filament_semantic_value::selection::DefinitionRef;
    use fsl_eval::simulation::model::{NotMarkov, ScheduledIdentity};
    use ix_trace_rs::trace;

    use super::*;

    fn code(stop: SampleStop) -> CatalogCode {
        SampledWitnessRefusal::Draw(SampledReplayRefusal::Sample(Box::new(stop)))
            .catalog_code()
            .expect("ordinary sample stops have a static catalog code")
    }

    #[trace("FR-090-AC-27", "FSpec-FR-331-AC-74")]
    #[test]
    fn shared_predicate_stop_keeps_native_source_instead_of_a_static_code() {
        use std::sync::Arc;
        let source = Arc::new(ClauseOutcome::Allocation {
            requested: 37,
            location: None,
        });
        let refusal =
            SampledWitnessRefusal::Read(WitnessReadStop::PredicateShared(Arc::clone(&source)));
        assert_eq!(refusal.catalog_code(), None);
        let SampledWitnessRefusal::Read(WitnessReadStop::PredicateShared(actual)) = refusal else {
            unreachable!("the original shared stop is retained");
        };
        assert!(Arc::ptr_eq(&actual, &source));
    }

    #[trace("FR-090-AC-27", "FSpec-FR-331-AC-87")]
    #[test]
    fn shared_family_stop_keeps_original_source_instead_of_static_code() {
        use std::sync::Arc;
        let source = Arc::new(fsl_foundation::semantic_incomplete::SemanticIncomplete {
            code: "unavailable_observation".into(),
            cause: "missing-required-valuation".into(),
            fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
            occurrence_index: Some(3),
            value_path: None,
            source: None,
        });
        let refusal = SampledWitnessRefusal::Read(WitnessReadStop::FamilyIncompleteShared(
            Arc::clone(&source),
        ));
        assert_eq!(refusal.catalog_code(), None);
        let SampledWitnessRefusal::Read(WitnessReadStop::FamilyIncompleteShared(actual)) = refusal
        else {
            panic!("the original shared family stop must remain typed");
        };
        assert!(Arc::ptr_eq(&actual, &source));
    }

    /// FR-193 "Replay": each stop of a replay settles under its own code,
    /// and only a true invariant break is `runtime_invariant`.
    #[test]
    fn each_stop_has_its_own_catalog_code() {
        assert_eq!(
            code(SampleStop::Cancelled(CancelCause::Requested)),
            CANCELLED
        );
        let other = DefinitionRef::new("agent-ix", "filament.simulation.other/v1").expect("valid");
        assert_eq!(
            code(SampleStop::GeneratorMismatch { supplied: other }),
            UNSUPPORTED
        );
        let transition = ScheduledIdentity {
            operation: r#""tick""#.to_owned(),
            receiver: ObjectReference::new(
                crate::fixture_universe(1),
                crate::fixture_effective(2),
                ObjectId::new("n").expect("a key"),
            ),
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
        let not_markov = NotMarkov {
            state: fsl_eval::simulation::StateKey::from_canonical_bytes(b"\"s\"".to_vec()),
            transition,
            drawn_transition,
            random: Vec::new(),
            post_states: 0,
            post_state_examples: Vec::new(),
        };
        assert_eq!(code(SampleStop::NotMarkov(not_markov)), NOT_MARKOV);
        assert_eq!(code(SampleStop::UndecidedSuccessor), BROKEN);
        assert_eq!(
            SampledWitnessRefusal::Read(WitnessReadStop::Record(Box::new(
                SampledReplayRefusal::NotAdmitted { step: 0 }
            )))
            .catalog_code(),
            Some(INVALID_VALUE)
        );
        assert_eq!(
            SampledWitnessRefusal::Read(WitnessReadStop::AutomatonStates { value: 1 })
                .catalog_code(),
            Some(AUTOMATON_STATES)
        );
        assert_eq!(
            SampledWitnessRefusal::Read(WitnessReadStop::FamilyIncomplete(Box::new(
                fsl_foundation::semantic_incomplete::SemanticIncomplete {
                    code: "unavailable_observation".to_owned(),
                    cause: "missing-required-valuation".to_owned(),
                    fields: fsl_foundation::semantic_incomplete::IncompleteFields::Projected(None),
                    occurrence_index: Some(2),
                    value_path: None,
                    source: None,
                },
            )))
            .catalog_code(),
            None,
            "dynamic family causes stay typed instead of narrowing to CatalogCode"
        );
    }
}
