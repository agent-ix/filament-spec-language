// SPDX-License-Identifier: AGPL-3.0-or-later
//! The facade's compile entry: FSL source to the checked-package bytes FSL
//! emits (FR-060 T12-A). A consumer that reaches FSL only through this crate
//! compiles through [`compile_package`] and never names [`crate::spine`].

use fsl_foundation::SourceIdentity;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use ix_trace_rs::implements;

use crate::bounds::ReplayLimits;
use crate::execute::{
    request_limits, run_spine_with_temporal_selections_and_execution_points, Recompiled,
    ReplayRefusal, SpineUnit,
};
use crate::request::StageLimits;
use crate::spine::{self, DependencyInput};

/// The one source unit a compile reads: its source identity, the package
/// manifest's top-level name its nodes are keyed under (it has no default),
/// the path it is displayed as, and its bytes.
#[derive(Clone)]
pub struct CompileUnit<'a> {
    /// The unit's source identity.
    pub source: SourceIdentity,
    /// The package manifest's top-level name.
    pub package_name: String,
    /// The path the unit is displayed as.
    pub path: &'a str,
    /// The unit's bytes.
    pub bytes: &'a [u8],
}

/// One source unit compiled and emitted: its `filament.checked-package/v2`
/// bytes.
#[derive(Clone, Debug)]
pub struct CompiledPackage {
    emitted: spine::EmittedUnit,
}

impl CompiledPackage {
    pub(crate) fn new(emitted: spine::EmittedUnit) -> Self {
        Self { emitted }
    }

    /// The emitted `filament.checked-package/v2` bytes.
    pub fn bytes(&self) -> &[u8] {
        self.emitted.package().bytes()
    }

    /// The checked package's identity and document-type contract version.
    #[implements("FR-404-AC-1")]
    pub fn package_id(&self) -> crate::PackageId {
        crate::PackageId::from_identity(self.emitted.package().name())
    }
}

/// What one compile reads: the source unit, I1's package input, the
/// dependency input, the caller's selections and the limits.
///
/// `packages` holds each domain package document keyed by its own package
/// identity, as [`crate::call_site`] and [`crate::replay`](fn@crate::replay)
/// key theirs.
///
/// `limits` are read as a replay request's stage limits are: each setting
/// at its entry or its published default, with the default reader limit
/// bounding the source bytes. `replay_limits` carries `replay.input_bytes`
/// as a replay's does, so a caller can raise it.
pub struct CompileRequest<'a> {
    /// The source unit.
    pub unit: CompileUnit<'a>,
    /// The domain packages a unit's `model` selections name.
    pub packages: &'a ModelPackageInput,
    /// The supplied libraries.
    pub dependencies: &'a DependencyInput,
    /// Accepted state-clause execution points keyed by exact authored state
    /// clause name (FR-104-AC-15), so the emitted clauses carry them. A point
    /// for no authored clause, or one the clause kind does not accept, is the
    /// checker's refusal and no package is emitted. `None` supplies none.
    pub execution_points: Option<&'a spine::StateClauseExecutionPoints>,
    /// Explicit per-declaration temporal clock selections.
    pub temporal_selections: &'a [fsl_package::TemporalClockSelection],
    /// The exact owner-admitted `div`/`rem` law, admitted by
    /// [`crate::admit_integer_division`], retained by checking and emitted on
    /// this unit's division applications. It does not substitute a law for
    /// separately owned imported libraries, and never changes `mod`'s
    /// Euclidean semantics. A demanded law that is absent is the checker's
    /// typed missing-selection refusal.
    pub integer_division: Option<&'a filament_checked::integer_division::AdmittedIntegerDivision>,
    /// The stage limits.
    pub limits: StageLimits,
    /// The replay limits.
    pub replay_limits: ReplayLimits,
}

impl<'a> CompileRequest<'a> {
    /// A compile with no execution points, clock selections or division law.
    pub fn new(
        unit: CompileUnit<'a>,
        packages: &'a ModelPackageInput,
        dependencies: &'a DependencyInput,
        limits: StageLimits,
        replay_limits: ReplayLimits,
    ) -> Self {
        Self {
            unit,
            packages,
            dependencies,
            execution_points: None,
            temporal_selections: &[],
            integer_division: None,
            limits,
            replay_limits,
        }
    }
}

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
pub fn compile_package(request: CompileRequest<'_>) -> Result<CompiledPackage, ReplayRefusal> {
    Ok(CompiledPackage::new(recompile_request(request)?.emitted))
}

/// The one compile [`compile_package`] and [`crate::compile_admitted`] both
/// run: the spine over the unit's bytes, keeping the checked unit.
pub(crate) fn recompile_request(request: CompileRequest<'_>) -> Result<Recompiled, ReplayRefusal> {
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
