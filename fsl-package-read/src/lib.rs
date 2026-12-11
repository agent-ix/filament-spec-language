// SPDX-License-Identifier: AGPL-3.0-or-later
#![deny(unreachable_pub)]
//! ADR-043 rank 1: byte-only readers for admitted checked-package/v2 values.

mod abstraction_bindings;
pub use abstraction_bindings::{AbstractionBindingRefusal, PackageAbstractionBindings};

mod semantic_reference;
pub use semantic_reference::{
    consume_semantic_reference, SemanticReferenceError, SemanticReferenceErrorCode,
    SemanticReferenceSupport,
};

pub use fsl_package_base::V2ReadLimits;
