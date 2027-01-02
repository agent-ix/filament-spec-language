// SPDX-License-Identifier: AGPL-3.0-or-later
//! The sample-only execution boundary beside the scalar entry backends.
//!
//! The evaluator supplies ranks and choices from its checked model or event
//! monitor. A backend proposes packed paths for native settlement and checking
//! in trace order under the original request's bounds.

use filament_exact::Cancel;

pub use crate::simulation::model::{
    sample_model_runs_with_walk_backend, SampledWalkError, SampledWalkResult,
};

/// The number of ranks representable by the bounded walk layout.
pub const WALK_STATES: usize = 4;
/// Bits in a packed state rank.
pub const WALK_RANK_BITS: usize = 2;
/// Number of post-state ranks in one output word.
pub const WALK_WORD_STEPS: usize = u32::BITS as usize / WALK_RANK_BITS;
pub(crate) const RANK_MASK: u32 = (1 << WALK_RANK_BITS) - 1;

/// A packed row table for up to four checked states with at most two successors.
///
/// A terminal row repeats its own rank. A one-successor row repeats its sole
/// target. The native simulator decides where each trace ends.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct WalkTable(u32);

impl WalkTable {
    /// Each row contains two adjacent two-bit ranks in canonical choice order.
    pub(crate) fn new(rows: [[u32; 2]; WALK_STATES]) -> Self {
        Self(
            rows.iter()
                .flatten()
                .rev()
                .fold(0, |bits, &rank| (bits << WALK_RANK_BITS) | rank),
        )
    }
}

/// One admitted dispatch. An input word starts with its two-bit state rank,
/// followed by one canonical choice bit per step. Each output word contains
/// the corresponding post-state ranks, earliest in the low bits.
#[derive(Clone, Copy, Debug)]
pub struct WalkChunk<'a> {
    table: WalkTable,
    input: &'a [u32],
    steps: u32,
}

impl<'a> WalkChunk<'a> {
    pub(crate) fn new(table: WalkTable, input: &'a [u32], steps: u32) -> Self {
        Self {
            table,
            input,
            steps,
        }
    }

    /// Admit a checked four-rank table and a bounded number of choices per
    /// lane. All destinations must be valid packed ranks.
    #[must_use]
    pub fn from_rows(rows: [[u32; 2]; WALK_STATES], input: &'a [u32], steps: u32) -> Option<Self> {
        if !(1..=WALK_WORD_STEPS as u32).contains(&steps)
            || rows.iter().flatten().any(|&rank| rank > RANK_MASK)
        {
            return None;
        }
        Some(Self::new(WalkTable::new(rows), input, steps))
    }

    /// The input words in trace-index order.
    pub fn input(self) -> &'a [u32] {
        self.input
    }

    /// The number of active steps, at most [`WALK_WORD_STEPS`].
    pub fn steps(self) -> u32 {
        self.steps
    }

    /// The low-to-high packed row destinations.
    pub fn packed_rows(self) -> u32 {
        self.table.0
    }

    /// Read the rank at the given zero-based output position.
    #[must_use]
    pub fn output_rank(self, word: u32, position: usize) -> Option<usize> {
        (position < self.steps as usize).then(|| {
            let offset = position * WALK_RANK_BITS;
            ((word >> offset) & RANK_MASK) as usize
        })
    }

    /// Check the full reply against the lane count, word widths and used ranks.
    #[must_use]
    pub fn valid_output(self, output: &[u32], ranks: usize) -> bool {
        let steps = self.steps as usize;
        output.len() == self.input.len()
            && output.iter().all(|&word| {
                word.checked_shr((steps * WALK_RANK_BITS) as u32)
                    .unwrap_or(0)
                    == 0
                    && (0..steps).all(|position| {
                        self.output_rank(word, position)
                            .is_some_and(|rank| rank < ranks)
                    })
            })
    }

    /// Execute a lane on the CPU. All lanes are independent.
    pub fn cpu_word(self, word: u32) -> u32 {
        let mut rank = word & RANK_MASK;
        let mut choices = word >> WALK_RANK_BITS;
        let mut path = 0;
        for step in 0..self.steps {
            let selected = (rank * 2 + (choices & 1)) * WALK_RANK_BITS as u32;
            rank = (self.packed_rows() >> selected) & RANK_MASK;
            path |= rank << (step * WALK_RANK_BITS as u32);
            choices >>= 1;
        }
        path
    }
}

/// In-process execution backend for bounded sample batches.
pub trait SampledWalkBackend {
    /// An operational failure in this backend.
    type Error: std::error::Error;

    /// Return one packed path word per input lane, in input order. Return
    /// `Ok(None)` when the backend cannot admit the dispatch. Partial output
    /// must not be returned after an interruption or failure.
    ///
    /// # Errors
    ///
    /// The backend's typed operational failure, if any.
    fn execute(
        &mut self,
        chunk: WalkChunk<'_>,
        cancel: &Cancel,
    ) -> Result<Option<Vec<u32>>, Self::Error>;
}
