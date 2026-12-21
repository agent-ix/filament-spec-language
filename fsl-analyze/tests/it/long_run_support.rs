// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared long-run certificate limits.

pub(crate) fn limits() -> fsl_replay::ProbabilityDocumentLimits {
    fsl_replay::ProbabilityDocumentLimits {
        bytes: 1_000_000,
        storage_bytes: 16_000_000,
        states: 128,
        edges: 1024,
        scalar_bits: 128,
        state_edge_visits: fsl_analyze::exact_probabilistic::ExactProbLimits::default()
            .max_state_edge_visits,
    }
}
