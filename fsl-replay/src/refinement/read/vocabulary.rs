// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed views of the original mapping rows (ADR-039 rank 0). The read
//! interfaces that return them stay in the parent module.

use filament_checked::model::refinement::{CheckedObjectRow, CheckedRow, CheckedStepRow};
use fsl_semantics::source::SourceRefinement;

use crate::refinement::package::vocabulary::{
    Expression, Object, PackageRefinement, RefinementPackageStep,
};

/// A borrowed original row expression, without evaluating or projecting it.
pub enum MappingExpressionView<'a> {
    /// The checked source row.
    Source(&'a CheckedRow),
    /// The admitted package row and its stored evaluation bindings.
    Package(&'a Expression<'a>),
}

/// A borrowed object association and its visible and hidden fields.
pub enum ObjectMappingView<'a> {
    /// The original checked source object row.
    Source(&'a CheckedObjectRow),
    /// The original admitted package object row.
    Package(&'a Object<'a>),
}

/// One borrowed concrete class and its original abstract target.
pub enum StepMappingView<'a> {
    /// The original checked source step row.
    Source(&'a CheckedStepRow),
    /// The original admitted package step row.
    Package(&'a RefinementPackageStep<'a>),
}

/// The one rule read interface used by mapping, step decisions and replay.
pub enum RefinementMemberView<'a> {
    /// The original checked source declaration.
    Source(&'a SourceRefinement<'a>),
    /// The original admitted package declaration.
    Package(&'a PackageRefinement<'a>),
}
