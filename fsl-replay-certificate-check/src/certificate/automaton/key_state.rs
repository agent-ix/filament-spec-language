// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native certificate-state data, without producer derivation.
pub(super) use fsl_eval::automaton::{
    Configuration, DistanceBucket, HistoryOperand, Obligation, Occurrence, PastMemory,
    PastOperator, Polarity, Window,
};
