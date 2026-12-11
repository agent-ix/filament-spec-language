// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free property evaluation kernels and shared encoding data.

pub mod automaton;
mod encoding;
pub mod fairness;
mod key;
pub mod policy_budget;
pub mod probabilistic;
pub(crate) mod timed;

pub use encoding::{
    encode_node_identity, sort_admitted, take_children, Canonicalizer, DeclarationRecord, Enc,
    EncCompareBudget, EncodeAdmission, SharedEnc,
};
pub use key::{
    canonical_bytes, canonical_state_key, plain_digest, state_key, EncodingRefusal, IdentityMap,
    IdentitySet, StateKey, StateKeyMap, StateKeySet,
};
pub use timed::{ClockOp, ClockValues, PlaceConstraint};
