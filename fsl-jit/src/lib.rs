// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! Cranelift JIT backend adapted to the execution seam. Its published
//! FR-560 coverage includes Boolean and integer operations; Rational, Decimal,
//! and Text values and operations; record, tuple, collection, and reference
//! values; and the listed field, query, collection, and fold operations. The
//! exact supported cases are published by [`coverage`]. Checked entries
//! outside those forms, value types, or operations are listed unsupported.
//!
//! The backend translates the checked representation of a function
//! (`filament_checked::CheckedNode`) and nothing else: a [`Jit`] prepares
//! entries of a `CheckedPackage`. An entry with a construct outside
//! [`coverage`] is listed unsupported with FR-294's `Untranslatable` cause
//! and the interpreter runs it; the JIT never runs it and `execute` never
//! falls back (FR-296).
//!
//! Generated code reaches the kernel only through the shims of `exec`.
//! The crate denies unsafe code outside the isolated executable-memory module.

mod emit_plan;
#[allow(unsafe_code)]
mod exec;
mod kernel;
mod native_model;
mod operand_pool;
mod population_column;
mod prepared;
mod shim;

use ix_trace_rs::implements;

pub use fsl_plan::coverage;
pub use native_model::{
    NativeModelCompiler, NativeModelProviderError, NativeModelVerifier, PreparedNativeModel,
};
pub use population_column::verify_scalar_population_sum;
#[cfg(feature = "test-support")]
pub use prepared::CallCheckpoint;
pub use prepared::{CallableEntry, Jit, PreparedJit};

/// Native execution and an independent proof of the selected integer sum.
pub struct PopulationColumnAssessment {
    /// Original clause result, including any stop and its evidence.
    pub native: Result<fsl_eval::value::ClauseEvaluation, filament_eval::CallFailure>,
    /// Projected total, when the parallel proof was available.
    pub projected: Option<i64>,
    /// Whether the projection and the same native occurrence agreed.
    /// Set only when the entire clause completed and the probe is still live.
    pub verified: Option<bool>,
}

/// Observe the selected checked clause sum with a private CPU column proof.
/// The native evaluator executes every field read and fold operation.
///
/// The probe cancellation handle is read without polling or changing it.
#[implements("FR-1077-AC-1", "FR-1077-AC-2")]
pub fn evaluate_clause_with_population_columns(
    package: &fsl_package::CheckedPackage,
    clause: &fsl_foundation::QualifiedName,
    observations: &fsl_semantics::model::observation::AdmittedObservations,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
    site: fsl_eval::value::NamedSumSite<'_>,
    probe_cancel: &filament_exact::Cancel,
) -> PopulationColumnAssessment {
    let probe = population_column::CpuSumObserver::new(probe_cancel);
    let native = fsl_eval::value::evaluate_clause_observing_named_sum(
        package,
        clause,
        observations,
        ctx,
        site,
        &probe,
    );
    probe.finish(native)
}

#[cfg(all(feature = "test-support", target_arch = "x86_64"))]
pub use emit_plan::take_call_audit_counts_for_test;
#[cfg(feature = "test-support")]
pub use kernel::take_integer_arithmetic_calls_for_test;
