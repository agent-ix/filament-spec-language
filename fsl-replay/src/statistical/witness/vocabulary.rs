// SPDX-License-Identifier: AGPL-3.0-or-later
//! The witness reader interface and its responses (ADR-039 rank 0).
//! Replay and claim evaluation stay with their owning implementations.

use fsl_eval::simulation::model::ClauseOutcome;
use fsl_eval::simulation::{
    SampleEnd, SampleStop, SampledDisagreement, SampledPosition, SampledReplayRefusal, SampledStep,
};

use crate::statistical::verdict::{SampledWitness, TestProvenance, WitnessValue};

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
