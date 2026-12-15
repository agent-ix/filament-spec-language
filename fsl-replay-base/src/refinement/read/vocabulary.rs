// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sealed native refinement data and stored projections (ADR-039 rank 0).

use crate::refinement::package::vocabulary::{
    Expression, Field, Object, PackageRefinement, Population, RefinementPackageStep, Target,
};
use filament_checked::key::DeclarationKey;
use filament_checked::model::refinement::CheckedFieldRow;
use filament_checked::model::refinement::CheckedObjectRow;
use filament_checked::model::refinement::CheckedPopulationRow;
use filament_checked::model::refinement::CheckedRow;
use filament_checked::model::refinement::CheckedStepClass;
use filament_checked::model::refinement::CheckedStepRow;
use filament_checked::model::refinement::CheckedStepTarget;
use filament_exact::NodeKey;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package_base::CheckedPackage;
use fsl_semantics::check::{AbstractSide, AbstractStepClass};
use fsl_semantics::source::SourceRefinement;
use ix_trace_rs::implements;

mod history;
mod package;
mod source;

pub use history::{HistoryRow, HistoryUpdate};

mod sealed {
    pub trait Sealed {}
}

/// The already constructed subject input used by both sides of a refinement.
pub trait RefinementWorld: sealed::Sealed {
    /// Borrow the original owner without assembling evaluator input.
    fn member_view(&self) -> RefinementWorldView<'_>;
    /// The original source package, only for existing source protocol execution.
    fn source_package(&self) -> Option<&CheckedPackage>;
    /// The original admitted package model owner, when this is the package route.
    fn package_model_input(&self) -> Option<&PackageModelInput<'_>>;
}

/// The original owner of a refinement's evaluator input.
pub enum RefinementWorldView<'a> {
    /// The already checked source package.
    Source(&'a CheckedPackage),
    /// The already admitted package model owner.
    Package(&'a PackageModelInput<'a>),
}
/// An authenticated mapping expression, read under its model system's meter.
pub trait MappingExpression: sealed::Sealed {
    /// Borrow this expression's original data in its native representation.
    fn member_view(&self) -> MappingExpressionView<'_>;
}
/// One original population association, without manufacturing a source row.
pub trait PopulationMapping: sealed::Sealed {
    /// The abstract population's original declaration key.
    fn abstract_population(&self) -> &DeclarationKey;
    /// The concrete population's original declaration key.
    fn concrete_population(&self) -> &DeclarationKey;
    /// The authentic abstract population's canonical ordering key.
    fn order_key(&self) -> &NodeKey;
}
/// An abstract field and its original mapping expression.
pub trait FieldMapping: sealed::Sealed {
    /// The actual abstract field declaration.
    fn field(&self) -> &DeclarationKey;
    /// Its source or admitted package expression.
    fn expression(&self) -> &dyn MappingExpression;
}
/// Borrowed members of an original object mapping.
pub trait ObjectMapping: sealed::Sealed {
    /// Borrow the original native row without assembling its fields.
    fn member_view(&self) -> ObjectMappingView<'_>;
    /// The original abstract object declaration.
    fn abstract_type(&self) -> &DeclarationKey;
    /// The original concrete object declaration.
    fn concrete_type(&self) -> &DeclarationKey;
    /// Each original visible field mapping in its stored order.
    fn fields(&self) -> Box<dyn Iterator<Item = &dyn FieldMapping> + '_>;
    /// The abstract fields left open by the original declaration.
    fn hidden(&self) -> &[DeclarationKey];
}
/// The original target of one mapping step, with borrowed expressions.
pub enum MappingTarget<'a> {
    /// A concrete operation maps to this abstract operation application.
    Abstract {
        /// The actual abstract operation declaration.
        operation: &'a DeclarationKey,
        /// The abstract object type the row names for the receiver; `None` when
        /// the row carries none, which falls back to the declaring type.
        target_type: Option<&'a DeclarationKey>,
        /// The receiver expression evaluated before the step.
        receiver: &'a dyn MappingExpression,
        /// Parameter expressions; an absent expression is an authored open slot.
        arguments: Vec<Option<&'a dyn MappingExpression>>,
        /// Whether the original application binds the operation result.
        binds_result: bool,
    },
    /// An original protocol node target, retained for existing source execution.
    Node {
        /// The original abstract protocol spelling.
        protocol: &'a str,
        /// The original protocol node spelling.
        node: &'a str,
        /// Original parameter expressions.
        arguments: Vec<Option<&'a dyn MappingExpression>>,
    },
    /// An authored stuttering step.
    Stutter,
    /// An authored unrestricted abstract step.
    Any,
}

/// Borrowed members of an original step mapping.
pub trait StepMapping: sealed::Sealed {
    /// Borrow the original native row without assembling its target.
    fn member_view(&self) -> StepMappingView<'_>;
    /// The exact declared concrete class.
    fn class(&self) -> Option<&CheckedStepClass>;
    /// The actual target, without converting package data into checked source.
    fn target(&self) -> MappingTarget<'_>;
}
/// Borrowed members of an original refinement declaration.
pub trait RefinementRead: sealed::Sealed {
    /// Borrow the original native declaration without deriving any member.
    fn member_view(&self) -> RefinementMemberView<'_>;
    /// The original declared identifier.
    fn name(&self) -> &str;
    /// The abstract source alias or authenticated package model identity.
    fn abstract_model(&self) -> &str;
    /// The concrete source alias or authenticated package model identity.
    fn concrete_model(&self) -> &str;
    /// Canonical package identities selected for the concrete and abstract models.
    #[implements("FR-480-AC-22")]
    fn selected_model_packages(&self) -> Option<(&str, &str)>;
    /// The original abstract subject kind.
    fn abstract_side(&self) -> &AbstractSide;
    /// The original selected concrete protocol, if any.
    fn concrete_protocol(&self) -> Option<&NodeKey>;
    /// Original population mappings in their stored order.
    fn populations(&self) -> Box<dyn Iterator<Item = &dyn PopulationMapping> + '_>;
    /// Original object mappings in their stored order.
    fn objects(&self) -> Box<dyn Iterator<Item = &dyn ObjectMapping> + '_>;
    /// Original step mappings in their stored order.
    fn steps(&self) -> Box<dyn Iterator<Item = &dyn StepMapping> + '_>;
    /// Actual generated step-simulation occurrences in their stored order.
    fn step_simulation_occurrences(&self) -> Box<dyn Iterator<Item = (&str, u64)> + '_>;
    /// Original history rows in the canonical evaluation order.
    fn history_rows(&self) -> Box<dyn Iterator<Item = HistoryRow<'_>> + '_>;
    /// The original abstract internal classes.
    fn abstract_internal(&self) -> &[AbstractStepClass];
    /// Original internal class names from the selected native representation.
    #[implements("FR-630-AC-13")]
    fn abstract_internal_names(&self) -> Box<dyn Iterator<Item = &str> + '_> {
        Box::new(
            self.abstract_internal()
                .iter()
                .map(AbstractStepClass::spelling),
        )
    }
    /// Original concrete operation fairness constraints.
    fn concrete_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_>;
    /// Original abstract operation fairness constraints.
    fn abstract_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_>;
}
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
