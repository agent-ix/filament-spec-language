// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer reading of the native candidate clock-block layout.

/// The number of physical clock blocks retained by a candidate position.
pub(crate) fn physical_clock_block_count(position: &fsl_replay::RefinementPosition) -> usize {
    position
        .candidate_clock_blocks
        .iter()
        .copied()
        .max()
        .map_or(0, |last| last + 1)
}
