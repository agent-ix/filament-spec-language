// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source replay keeps the evidence together across the compilation boundary.

use fsl_replay_certificate_check::execute::{recompile::Recompiled, ReplayRefusal};

/// The request and its checked stage limits travel as one immutable input.
pub(crate) type Compilation = (
    fsl_replay_certificate_check::request::ReplayRequest,
    fsl_replay_base::limits::CallerLimits,
);

/// A checker receives either the original evidence or the sealed compilation
/// it requested. Only the second case can produce a successful verdict.
pub enum SourcePhase<I, C> {
    /// First admission, before any compilation charge.
    Input(I),
    /// Resume with the original evidence and its compilation result.
    Compiled(C),
}

/// A checker-decoded request awaiting the producer's real source compilation.
/// The checker retains the exact subject, limits and selections in this value.
pub struct SourceRequest<'a, T> {
    pub(crate) packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    pub(crate) selections: &'a [fsl_package_base::TemporalClockSelection],
    pub(crate) subject: T,
    /// The checker route's bounds. Compilation inherits their cancellation
    /// handle and uses the published compile-time value limits.
    pub(crate) bounds: &'a filament_exact::Bounds,
}

/// The result of that compilation, still paired with its original request.
/// No caller can substitute a different package, subject or allowance.
pub struct SourceResult<T> {
    pub(crate) compiled: Result<Recompiled, ReplayRefusal>,
    pub(crate) subject: T,
}
