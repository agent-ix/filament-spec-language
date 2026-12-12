// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the facade's compile entry reads: FSL source to the checked-package
//! bytes FSL emits (FR-060 T12-A). A consumer that reaches FSL only through
//! this crate compiles through [`crate::compile_package`] and never names
//! [`crate::spine`].

use crate::bounds::ReplayLimits;
use crate::limits::spine_limits::StageLimits;
use crate::spine::{self, DependencyInput};
use fsl_foundation::SourceIdentity;
use fsl_semantics::model::intake::ModelPackageInput;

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
    pub temporal_selections: &'a [fsl_package_base::TemporalClockSelection],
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
