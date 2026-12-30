// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free property evaluation kernels and shared encoding data.

pub mod automaton;
pub mod collections;
mod encoding;
pub mod fairness;
mod key;
pub mod model_rows;
mod order;
pub mod policy_budget;
pub mod probabilistic;
pub mod quantity_conversion;
pub mod row_view;
#[cfg(any(test, feature = "test-support"))]
mod state_key_index;
pub mod temporal_subject;
pub mod text_conversion;
pub(crate) mod timed;
pub mod value_stop;

pub use encoding::{
    encode_node_identity, sort_admitted, take_children, Canonicalizer, DeclarationRecord, Enc,
    EncCompareBudget, EncodeAdmission, SharedEnc,
};
pub use key::{
    canonical_bytes, canonical_state_key, plain_digest, state_key, IdentityMap, IdentitySet,
    StateKey, StateKeyError, StateKeyMap, StateKeySet,
};
pub use order::{rational_compare, try_sort_by};
pub use row_view::{FieldId, RowBuffer, RowReadError, RowRef, ValueRef};
pub use timed::{ClockValues, PlaceConstraint};
