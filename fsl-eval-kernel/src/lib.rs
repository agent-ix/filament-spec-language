// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free property evaluation kernels and shared encoding data.

mod encoding;

pub use encoding::{
    encode_node_identity, sort_admitted, take_children, Canonicalizer, DeclarationRecord, Enc,
    EncCompareBudget, EncodeAdmission, SharedEnc,
};
