// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-296: running a function call on a caller-supplied execution backend.
//!
//! `fsl_replay::spine`'s public surface names no `fsl_eval` path
//! (FR-100-AC-8), so the one entry that takes `fsl_eval`'s backend types
//! lives here, beside the spine rather than in it.

use filament_exact::Cancel;
use fsl_eval::execution::{PrepareLimits, SuppliedBackends};
use fsl_foundation::SourceIdentity;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::implements;

use crate::spine::{
    Call, CallEmissionPolicy, CallOutcome, DependencyInput, ProfileCatalogInput, RunRefusal,
    SpineLimits,
};

/// [`crate::spine::run`] with the execution backends the caller supplies
/// (FR-296) and the `prepare` limits the chosen backend's `prepare` runs
/// under (FR-279, FR-294): `call.backend` names which backend runs the call.
/// A backend that is not supplied refuses before any stage as
/// [`RunRefusal::Unsupported`].
#[implements("FR-296-AC-4")]
#[allow(
    clippy::too_many_arguments,
    reason = "run's signature (FR-100) plus the caller's backends and prepare limits"
)]
pub fn run_with_backends(
    source: SourceIdentity,
    package_name: String,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    call: &Call,
    objects: &ObjectEnvironment,
    backends: &SuppliedBackends<'_>,
    prepare: &PrepareLimits,
    profile_catalog: Option<ProfileCatalogInput<'_>>,
    integer_division: Option<crate::AdmittedIntegerDivision>,
    cancel: &Cancel,
) -> Result<CallOutcome, Box<RunRefusal>> {
    crate::spine::run_reading_with_integer_division(
        source,
        package_name,
        path,
        bytes,
        packages,
        dependencies,
        limits,
        call,
        objects,
        backends,
        prepare,
        profile_catalog,
        integer_division,
        CallEmissionPolicy::Complete,
        cancel,
        |_, _, _, _| Ok(()),
    )
    .map(|(outcome, ())| outcome)
}
