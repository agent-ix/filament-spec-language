// SPDX-License-Identifier: AGPL-3.0-or-later
//! The compile entries: [`compile_package`], [`compile_admitted`] and the
//! checked-closure acquisition, each over the one spine recompile replay runs.

use fsl_replay_spine::spine::DependencyInputExt as _;
use fsl_replay_spine::spine::lifecycle::EmittedUnitExt as _;
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::FaultEnvelope;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;

use crate::admitted::{classify, context_of, AdmittedContext, AdmittedRefusal, AdmittedResource};
use crate::application::{retain_compiled_closure, CheckedClosureCompilation};
use crate::bounds::ReplayLimits;
use crate::spine::compile::{CompileRequest, CompileUnit};
use crate::execute::{
    request_limits, run_spine_with_temporal_selections_and_execution_points, Recompiled,
    ReplayRefusal, SpineUnit,
};
use crate::limits::spine_limits::StageLimits;
use crate::spine::{self, CompileRefusal, DependencyInput, EmittedUnit};

/// Compile the request's unit through the spine's parse, select, check and
/// emit stages that [`crate::replay`](fn@crate::replay) recompiles through,
/// and return the emitted package.
///
/// # Errors
///
/// The replay recompile's: [`ReplayRefusal::Recompile`] with the stage's
/// catalog code for a source that does not compile,
/// [`ReplayRefusal::DependencyInput`] for a library that shares the unit's
/// owner, and [`ReplayRefusal::LimitAboveReader`] for an S1 limit above the
/// reader limit.
pub fn compile_package(request: CompileRequest<'_>) -> Result<EmittedUnit, ReplayRefusal> {
    Ok(recompile_request(request)?.emitted)
}

/// The one compile [`compile_package`] and [`crate::compile_admitted`] both
/// run: the spine over the unit's bytes, keeping the checked unit.
fn recompile_request(request: CompileRequest<'_>) -> Result<Recompiled, ReplayRefusal> {
    let CompileRequest {
        unit:
            CompileUnit {
                source,
                package_name,
                path,
                bytes,
            },
        packages,
        dependencies,
        execution_points,
        temporal_selections,
        integer_division,
        limits,
        replay_limits,
    } = request;
    let limits = request_limits(
        &limits,
        crate::limits::AccountingLimits::default().0,
        replay_limits,
    )?;
    dependencies
        .check_unit_owner(&source)
        .map_err(ReplayRefusal::DependencyInput)?;
    let package = LibraryName::new(package_name).map_err(ReplayRefusal::InvalidPackageName)?;
    let no_points = spine::StateClauseExecutionPoints::new();
    run_spine_with_temporal_selections_and_execution_points(
        SpineUnit {
            identity: &source,
            package: &package,
            path,
            bytes,
        },
        packages,
        dependencies,
        execution_points.unwrap_or(&no_points),
        temporal_selections,
        integer_division.copied(),
        None,
        limits.spine,
    )
}

/// Compile the request as [`compile_package`] does and return the
/// emitted package together with the [`AdmittedContext`] its check admitted,
/// the package-bound enum key table a contract generator looks keys up in
/// instead of building them (FR-394).
///
/// # Errors
///
/// [`AdmittedRefusal::Package`] for a unit, library or dependency input that
/// does not compile, [`AdmittedRefusal::Resource`] for a stage limit reached
/// or an S1 limit above the reader limit, and [`AdmittedRefusal::Fault`] for
/// a broken FSL invariant.
pub fn compile_admitted(
    request: CompileRequest<'_>,
) -> Result<EmittedUnit<AdmittedContext>, AdmittedRefusal> {
    let compiled = recompile_request(request)?;
    let context = context_of(
        compiled.checked.package(),
        &compiled.package,
        compiled.emitted.package(),
    )
    .map_err(AdmittedRefusal::Fault)?;
    Ok(compiled.emitted.with_context(context))
}

/// Acquire and retain the checked closure from the one shared compilation path.
pub fn acquire_checked_closure(
    unit: CompileUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    limits: StageLimits,
    replay_limits: ReplayLimits,
) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
    let compiled = recompile_request(CompileRequest::new(
        unit,
        packages,
        dependencies,
        limits,
        replay_limits,
    ))?;
    retain_compiled_closure(&compiled.checked, compiled.emitted, compiled.package)
}

/// Acquire a source-backed checked closure with its owner-admitted division law.
/// The same selection reaches checking, emission, and the retained executable
/// body; this does not create a bytes-only execution entry.
pub fn acquire_checked_closure_with_integer_division(
    unit: CompileUnit<'_>,
    packages: &ModelPackageInput,
    dependencies: &DependencyInput,
    integer_division: &filament_checked::integer_division::AdmittedIntegerDivision,
    limits: StageLimits,
    replay_limits: ReplayLimits,
) -> Result<CheckedClosureCompilation, AdmittedRefusal> {
    let compiled = recompile_request(CompileRequest {
        integer_division: Some(integer_division),
        ..CompileRequest::new(unit, packages, dependencies, limits, replay_limits)
    })?;
    retain_compiled_closure(&compiled.checked, compiled.emitted, compiled.package)
}

impl From<ReplayRefusal> for AdmittedRefusal {
    fn from(refusal: ReplayRefusal) -> Self {
        match refusal {
            ReplayRefusal::Recompile { refusal, .. } => classify(*refusal),
            ReplayRefusal::RecompileWithProtocolResults { refusal, .. }
            | ReplayRefusal::RefinementInternals { refusal, .. } => classify(*refusal),
            ReplayRefusal::DependencyInput(refusal) => {
                classify(CompileRefusal::DependencyInput(refusal))
            }
            ReplayRefusal::LimitAboveReader(limit) => {
                Self::Resource(AdmittedResource::AboveReader(limit))
            }
            ReplayRefusal::Fault(fault) => Self::Fault(FaultEnvelope::new(fault)),
            // The compile path raises no replay-only refusal; one here is a
            // broken invariant, not a caller error. Each is named so that a
            // new variant forces a decision.
            ReplayRefusal::ConsumingUse { .. }
            | ReplayRefusal::RuntimeValuePathComparison(_)
            | ReplayRefusal::ValueMaterialization(_)
            | ReplayRefusal::WitnessCodec(_)
            | ReplayRefusal::CertificateRetention { .. }
            | ReplayRefusal::OutputAdmission(_)
            | ReplayRefusal::ReplayMaterializationHostAllocationFailed { .. }
            | ReplayRefusal::ReplayMaterializationReservationSizeOverflow
            | ReplayRefusal::FamilyIncomplete(_)
            | ReplayRefusal::Request(_)
            | ReplayRefusal::Package(_)
            | ReplayRefusal::PackageWithIdentity { .. }
            | ReplayRefusal::PackageEvidence(_)
            | ReplayRefusal::DomainPackages(_)
            | ReplayRefusal::SourceCount(_)
            | ReplayRefusal::PackageSources(_)
            | ReplayRefusal::PackageRead(_)
            | ReplayRefusal::CatalogPackage(_)
            | ReplayRefusal::CatalogUnavailable(_)
            | ReplayRefusal::HostAllocationFailed(_)
            | ReplayRefusal::DependencySources { .. }
            | ReplayRefusal::DependencySelections(_)
            | ReplayRefusal::InvalidPackageName(_)
            | ReplayRefusal::UnknownFunction { .. }
            | ReplayRefusal::UnknownOwner { .. }
            | ReplayRefusal::NotImportable { .. }
            | ReplayRefusal::ImportedFunctionTarget { .. }
            | ReplayRefusal::ClaimOccurrence { .. }
            | ReplayRefusal::UnknownParameter(_)
            | ReplayRefusal::DuplicateArgument(_)
            | ReplayRefusal::UnboundParameter(_)
            | ReplayRefusal::Witness { .. }
            | ReplayRefusal::Input(_)
            | ReplayRefusal::NativePayload { .. }
            | ReplayRefusal::Storage { .. }
            | ReplayRefusal::Supplied(_)
            | ReplayRefusal::UnsupportedHelper(_)
            | ReplayRefusal::Cancelled(_)
            | ReplayRefusal::NotAPredicate { .. }
            | ReplayRefusal::NotAValueFunction { .. }
            | ReplayRefusal::ScalarIdentity(_)
            | ReplayRefusal::ParityBound(_)
            | ReplayRefusal::UnknownOperation { .. }
            | ReplayRefusal::WrongReplayTarget { .. }
            | ReplayRefusal::WrongObservedTemporalTarget { .. }
            | ReplayRefusal::WrongObservedTemporalSource
            | ReplayRefusal::WrongModelGraphEntry
            | ReplayRefusal::ModelGraphMismatch { .. }
            | ReplayRefusal::ModelGraphEvidence { .. }
            | ReplayRefusal::WrongModelGraphSource
            | ReplayRefusal::WrongProtocolAnalysisEntry
            | ReplayRefusal::TargetMismatch { .. }
            | ReplayRefusal::MalformedOperationTarget { .. }
            | ReplayRefusal::AmbiguousOperation { .. }
            | ReplayRefusal::FrameIdentity(_)
            | ReplayRefusal::UnknownClause { .. }
            | ReplayRefusal::UnknownRefinement { .. }
            | ReplayRefusal::RefinementSubject(_)
            | ReplayRefusal::MissingFairnessPremise { .. }
            | ReplayRefusal::ObservedTemporalMismatch { .. }
            | ReplayRefusal::ObservedTemporalInput(_)
            | ReplayRefusal::ObservedTemporalRefusal(_)
            | ReplayRefusal::ClauseIdentity(_)
            | ReplayRefusal::WrongObservation { .. }
            | ReplayRefusal::Admission(_)
            | ReplayRefusal::UnusedObjectEnvironment
            | ReplayRefusal::UnusedProfileSelections { .. }
            | ReplayRefusal::ForeignReference { .. }
            | ReplayRefusal::UnitBound { .. }
            | ReplayRefusal::ObjectEnvironment(_)
            | ReplayRefusal::ModelTrace(_)
            | ReplayRefusal::HybridTrace(_)
            | ReplayRefusal::HybridCertificate(_)
            | ReplayRefusal::UnfairLasso { .. } => Self::Fault(FaultEnvelope::new(
                InternalFault::new("replay", "compile-refuses-only-compile-refusals"),
            )),
        }
    }
}
