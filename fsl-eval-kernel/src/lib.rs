// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source-free property evaluation kernels and shared encoding data.

mod encoding;

pub use encoding::{
    Canonicalizer, DeclarationRecord, Enc, EncCompareBudget, EncodeAdmission, SharedEnc,
};
