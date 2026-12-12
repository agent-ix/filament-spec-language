// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain request data for finite-hyperproperty replay.

use filament_exact::Cancel;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_semantics::model::observation::DocumentRef;

use crate::certificate::subject::SubjectBinding;

/// Original inputs of one finite hyper claim. Semantic readings come only
/// from the selected occurrence in this checked owner.
pub struct FiniteHyperReplayRequest<'p, 'r> {
    /// Original checked source owner.
    pub source: &'p fsl_package_base::CheckedPackage,
    /// Complete authored claim occurrence.
    pub claim: OccurrenceKey,
    /// Original native document provision and bindings.
    pub binding: SubjectBinding<'p>,
    /// Original population document selection.
    pub traces: DocumentRef,
    /// Original scalar limits for the cumulative replay-stage meter.
    pub accounting: filament_exact::ScalarLimits,
    /// Original invocation cancellation handle.
    pub cancel: &'r Cancel,
}
