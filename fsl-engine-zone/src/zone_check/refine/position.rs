// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer reading of the native candidate clock-block layout.

/// The number of physical clock blocks retained by a candidate position.
pub(super) fn physical_clock_block_count(
    position: &fsl_replay_base::refinement::step::vocabulary::RefinementPosition,
) -> usize {
    position
        .candidate_clock_blocks
        .iter()
        .copied()
        .max()
        .map_or(0, |last| last + 1)
}
