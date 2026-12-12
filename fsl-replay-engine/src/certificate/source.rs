// SPDX-License-Identifier: AGPL-3.0-or-later
//! Source replay keeps the evidence together across the compilation boundary.

use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::limits::CallerLimits;
use fsl_replay_base::request::ReplayRequest;
use fsl_replay_certificate_check::execute::{recompile::Recompiled, ReplayRefusal};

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
    pub(crate) request: Result<ReplayRequest, ReplayRefusal>,
    pub(crate) packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    pub(crate) selections: &'a [fsl_package_base::TemporalClockSelection],
    pub(crate) limits: ReplayLimits,
    pub(crate) subject: T,
}

/// The result of that compilation, still paired with its original request.
/// No caller can substitute a different package, subject or allowance.
pub struct SourceResult<T> {
    pub(crate) compiled: Result<(ReplayRequest, CallerLimits, Recompiled), ReplayRefusal>,
    pub(crate) subject: T,
}

impl<'a, T> SourceRequest<'a, T> {
    pub(crate) fn new(
        request: Result<ReplayRequest, ReplayRefusal>,
        packages: &'a fsl_semantics::model::intake::ModelPackageInput,
        selections: &'a [fsl_package_base::TemporalClockSelection],
        limits: ReplayLimits,
        subject: T,
    ) -> Self {
        Self {
            request,
            packages,
            selections,
            limits,
            subject,
        }
    }
}
