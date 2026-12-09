// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed refinement rules shared by production, certification and replay.

use filament_checked::key::DeclarationKey;
use filament_exact::{NodeKey, Value};
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_eval::simulation::model::{
    ModelCheckInput, ModelSystem, PackageModelInput, RowReading, StateObservation,
    TimedSubjectRefusal,
};
use fsl_eval::simulation::ExpansionStop;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{AbstractSide, AbstractStepClass};
use filament_checked::model::refinement::CheckedRefinement;
use fsl_semantics::source::RefinementFacts;
use filament_checked::model::refinement::CheckedRow;
use filament_checked::model::refinement::CheckedFieldRow;
use filament_checked::model::refinement::CheckedHistoryRow;
use filament_checked::model::refinement::CheckedObjectRow;
use filament_checked::model::refinement::CheckedPopulationRow;
use filament_checked::model::refinement::CheckedStepClass;
use filament_checked::model::refinement::CheckedStepRow;
use filament_checked::model::refinement::CheckedStepTarget;
use ix_trace_rs::implements;

pub(crate) mod sealed {
    pub trait Sealed {}
}

impl sealed::Sealed for CheckedPackage {}
impl sealed::Sealed for PackageModelInput<'_> {}
impl sealed::Sealed for SourceRefinement<'_> {}
impl sealed::Sealed for CheckedRow {}
impl sealed::Sealed for CheckedPopulationRow {}
impl sealed::Sealed for CheckedFieldRow {}
impl sealed::Sealed for CheckedObjectRow {}
impl sealed::Sealed for CheckedStepRow {}

/// A checked source refinement with the facts the checker keeps beside it.
#[derive(Clone, Copy)]
pub struct SourceRefinement<'a> {
    refinement: &'a CheckedRefinement,
    facts: &'a RefinementFacts,
}

impl<'a> SourceRefinement<'a> {
    /// Pair a refinement of a graph with its facts (same index in the graph).
    #[must_use]
    pub const fn new(refinement: &'a CheckedRefinement, facts: &'a RefinementFacts) -> Self {
        Self { refinement, facts }
    }
    /// The provider refinement.
    #[must_use]
    pub const fn refinement(&self) -> &'a CheckedRefinement {
        self.refinement
    }
    /// The facts beside the refinement.
    #[must_use]
    pub const fn facts(&self) -> &'a RefinementFacts {
        self.facts
    }
}

/// The already constructed subject input used by both sides of a refinement.
pub trait RefinementWorld: sealed::Sealed {
    /// Borrow the existing compiled or admitted model input without building a world.
    fn refinement_input(&self) -> ModelCheckInput<'_>;
    /// The original source package, only for existing source protocol execution.
    fn source_package(&self) -> Option<&CheckedPackage>;
    /// The original admitted package model owner, when this is the package route.
    fn package_model_input(&self) -> Option<&PackageModelInput<'_>>;
}

impl RefinementWorld for CheckedPackage {
    fn refinement_input(&self) -> ModelCheckInput<'_> {
        ModelCheckInput::source(self)
    }
    fn source_package(&self) -> Option<&CheckedPackage> {
        Some(self)
    }
    fn package_model_input(&self) -> Option<&PackageModelInput<'_>> {
        None
    }
}

impl RefinementWorld for PackageModelInput<'_> {
    fn refinement_input(&self) -> ModelCheckInput<'_> {
        self.input()
    }
    fn source_package(&self) -> Option<&CheckedPackage> {
        None
    }
    fn package_model_input(&self) -> Option<&PackageModelInput<'_>> {
        Some(self)
    }
}

/// A borrowed original row expression, without evaluating or projecting it.
pub enum MappingExpressionView<'a> {
    /// The checked source row.
    Source(&'a CheckedRow),
    /// The admitted package row and its stored evaluation bindings.
    Package(&'a super::package::Expression<'a>),
}

/// An authenticated mapping expression, read under its model system's meter.
pub trait MappingExpression: sealed::Sealed {
    /// Borrow this expression's original data in its native representation.
    fn member_view(&self) -> MappingExpressionView<'_>;
    /// Evaluate the actual expression against the generated current observation.
    ///
    /// # Errors
    /// An evaluator invariant fault, with no invented value or partial mapping.
    fn read(
        &self,
        system: &ModelSystem<'_>,
        observed: &StateObservation,
        bindings: Vec<Value>,
    ) -> Result<RowReading, ExpansionStop>;
}

impl MappingExpression for CheckedRow {
    fn member_view(&self) -> MappingExpressionView<'_> {
        MappingExpressionView::Source(self)
    }
    fn read(
        &self,
        system: &ModelSystem<'_>,
        observed: &StateObservation,
        bindings: Vec<Value>,
    ) -> Result<RowReading, ExpansionStop> {
        system.read_row(self, observed, bindings)
    }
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

impl PopulationMapping for CheckedPopulationRow {
    fn abstract_population(&self) -> &DeclarationKey {
        &self.abstract_population()
    }
    fn concrete_population(&self) -> &DeclarationKey {
        &self.concrete_population()
    }
    fn order_key(&self) -> &NodeKey {
        &self.order_key()
    }
}

/// An abstract field and its original mapping expression.
pub trait FieldMapping: sealed::Sealed {
    /// The actual abstract field declaration.
    fn field(&self) -> &DeclarationKey;
    /// Its source or admitted package expression.
    fn expression(&self) -> &dyn MappingExpression;
}

impl FieldMapping for CheckedFieldRow {
    fn field(&self) -> &DeclarationKey {
        self.field()
    }
    fn expression(&self) -> &dyn MappingExpression {
        self.expression()
    }
}

/// A borrowed object association and its visible and hidden fields.
pub enum ObjectMappingView<'a> {
    /// The original checked source object row.
    Source(&'a CheckedObjectRow),
    /// The original admitted package object row.
    Package(&'a super::package::Object<'a>),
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

impl ObjectMapping for CheckedObjectRow {
    fn member_view(&self) -> ObjectMappingView<'_> {
        ObjectMappingView::Source(self)
    }
    fn abstract_type(&self) -> &DeclarationKey {
        &self.abstract_type()
    }
    fn concrete_type(&self) -> &DeclarationKey {
        &self.concrete_type()
    }
    fn fields(&self) -> Box<dyn Iterator<Item = &dyn FieldMapping> + '_> {
        Box::new(self.fields().iter().map(|row| row as &dyn FieldMapping))
    }
    fn hidden(&self) -> &[DeclarationKey] {
        &self.hidden()
    }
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

/// One borrowed concrete class and its original abstract target.
pub enum StepMappingView<'a> {
    /// The original checked source step row.
    Source(&'a CheckedStepRow),
    /// The original admitted package step row.
    Package(&'a super::package::RefinementPackageStep<'a>),
}

/// Borrowed members of an original step mapping.
pub trait StepMapping: sealed::Sealed {
    /// Borrow the original native row without assembling its target.
    fn member_view(&self) -> StepMappingView<'_>;
    /// The exact declared concrete class.
    fn class(&self) -> &CheckedStepClass;
    /// The actual target, without converting package data into checked source.
    fn target(&self) -> MappingTarget<'_>;
}

impl StepMapping for CheckedStepRow {
    fn member_view(&self) -> StepMappingView<'_> {
        StepMappingView::Source(self)
    }
    fn class(&self) -> &CheckedStepClass {
        &self.class()
    }
    fn target(&self) -> MappingTarget<'_> {
        match &self.target() {
            CheckedStepTarget::Abstract {
                operation,
                target_type,
                receiver,
                arguments,
                binds_result,
            } => MappingTarget::Abstract {
                operation,
                target_type: Some(target_type),
                receiver: receiver.as_ref(),
                arguments: arguments
                    .iter()
                    .map(|row| row.as_ref().map(|row| row as &dyn MappingExpression))
                    .collect(),
                binds_result: *binds_result,
            },
            CheckedStepTarget::Node {
                protocol,
                node,
                arguments,
            } => MappingTarget::Node {
                protocol,
                node,
                arguments: arguments
                    .iter()
                    .map(|row| row.as_ref().map(|row| row as &dyn MappingExpression))
                    .collect(),
            },
            CheckedStepTarget::Stutter => MappingTarget::Stutter,
            CheckedStepTarget::Any => MappingTarget::Any,
        }
    }
}

/// The one rule read interface used by mapping, step decisions and replay.
pub enum RefinementMemberView<'a> {
    /// The original checked source declaration.
    Source(&'a SourceRefinement<'a>),
    /// The original admitted package declaration.
    Package(&'a super::package::PackageRefinement<'a>),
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
    /// Canonical concrete and abstract model identities, when the rows name them.
    fn subject_models(&self) -> Option<(&str, &str)>;
    /// Canonical package identities selected for the concrete and abstract models.
    #[implements("FR-480-AC-22")]
    fn selected_model_packages(&self) -> Option<(&str, &str)> {
        self.subject_models()
    }
    /// The abstract side's timed model, selected by its alias and package
    /// identity on the source route, or by unique package identity on the
    /// package route.
    #[implements("FR-480-AC-22")]
    fn abstract_timed_model<'a>(
        &self,
        input: &ModelCheckInput<'a>,
    ) -> Option<&'a filament_checked::model::timed::CheckedTimedModel> {
        let (_, package) = self.selected_model_packages()?;
        refinement_timed_model(input, self.abstract_model(), package)
    }
    /// The concrete side's timed model, selected by its alias and package
    /// identity on the source route, or by unique package identity on the
    /// package route.
    #[implements("FR-480-AC-22")]
    fn concrete_timed_model<'a>(
        &self,
        input: &ModelCheckInput<'a>,
    ) -> Option<&'a filament_checked::model::timed::CheckedTimedModel> {
        let (package, _) = self.selected_model_packages()?;
        refinement_timed_model(input, self.concrete_model(), package)
    }
    /// The concrete timed model selected by this refinement, or the normal
    /// timed-subject refusal when that package has no timed root.
    #[implements("FR-480-AC-22")]
    fn required_concrete_timed_model<'a>(
        &self,
        input: &ModelCheckInput<'a>,
    ) -> Result<&'a filament_checked::model::timed::CheckedTimedModel, TimedSubjectRefusal> {
        let Some((package, _)) = self.selected_model_packages() else {
            return Err(TimedSubjectRefusal::NoTimedModel {
                model: self.concrete_model().to_owned(),
            });
        };
        required_refinement_timed_model(input, self.concrete_model(), package)
    }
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
    /// Original history rows; unsupported package histories are refused at admission.
    fn history(&self) -> &[CheckedHistoryRow];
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

impl RefinementRead for SourceRefinement<'_> {
    fn member_view(&self) -> RefinementMemberView<'_> {
        RefinementMemberView::Source(self)
    }
    fn name(&self) -> &str {
        self.refinement.name()
    }
    fn abstract_model(&self) -> &str {
        self.refinement.abstract_model()
    }
    fn concrete_model(&self) -> &str {
        self.refinement.concrete_model()
    }
    fn subject_models(&self) -> Option<(&str, &str)> {
        self.refinement
            .populations()
            .first()
            .map(|row| {
                (
                    &*row.concrete_population().package,
                    &*row.abstract_population().package,
                )
            })
            .or_else(|| {
                self.refinement
                    .objects()
                    .first()
                    .map(|row| (&*row.concrete_type().package, &*row.abstract_type().package))
            })
    }
    fn selected_model_packages(&self) -> Option<(&str, &str)> {
        Some((
            &self.facts.concrete_model_selection().identity,
            &self.facts.abstract_model_selection().identity,
        ))
    }
    fn abstract_side(&self) -> &AbstractSide {
        self.facts.abstract_side()
    }
    fn concrete_protocol(&self) -> Option<&NodeKey> {
        self.refinement.concrete_protocol()
    }
    fn populations(&self) -> Box<dyn Iterator<Item = &dyn PopulationMapping> + '_> {
        Box::new(
            self.refinement
                .populations()
                .iter()
                .map(|row| row as &dyn PopulationMapping),
        )
    }
    fn objects(&self) -> Box<dyn Iterator<Item = &dyn ObjectMapping> + '_> {
        Box::new(
            self.refinement
                .objects()
                .iter()
                .map(|row| row as &dyn ObjectMapping),
        )
    }
    fn steps(&self) -> Box<dyn Iterator<Item = &dyn StepMapping> + '_> {
        Box::new(
            self.refinement
                .steps()
                .iter()
                .map(|row| row as &dyn StepMapping),
        )
    }
    fn step_simulation_occurrences(&self) -> Box<dyn Iterator<Item = (&str, u64)> + '_> {
        Box::new(self.facts.step_simulations().iter().map(|entry| {
            let origin = entry.occurrence().origin();
            (origin.role().as_str(), origin.ordinal())
        }))
    }
    fn history(&self) -> &[CheckedHistoryRow] {
        self.refinement.history()
    }
    fn abstract_internal(&self) -> &[AbstractStepClass] {
        self.facts.abstract_internal()
    }
    fn concrete_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
        Box::new(self.facts.concrete_operation_fairness())
    }
    fn abstract_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
        Box::new(self.facts.abstract_operation_fairness())
    }
}

/// Resolve a timed model when a refinement retains an alias, or when the
/// package route's identity selects exactly one root.
#[implements("FR-480-AC-22")]
fn refinement_timed_model<'a>(
    input: &ModelCheckInput<'a>,
    alias: &str,
    package: &str,
) -> Option<&'a filament_checked::model::timed::CheckedTimedModel> {
    if let Some(model) = input.timed_model_in(alias, package) {
        return Some(model);
    }
    if alias != package {
        return None;
    }
    let mut models = input
        .timed_models
        .iter()
        .filter(|model| model.model_node().package() == package);
    let model = models.next()?;
    models.next().is_none().then_some(model)
}

/// Resolve the timed model for the refinement's selected package, preserving
/// the reader's ordinary `NoTimedModel` refusal when that package has none.
pub(crate) fn required_refinement_timed_model<'a>(
    input: &ModelCheckInput<'a>,
    alias: &str,
    package: &str,
) -> Result<&'a filament_checked::model::timed::CheckedTimedModel, TimedSubjectRefusal> {
    refinement_timed_model(input, alias, package).ok_or_else(|| TimedSubjectRefusal::NoTimedModel {
        model: alias.to_owned(),
    })
}

#[cfg(test)]
use crate::refinement_cas as refinement_fixture;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model_check::counterexample::{CounterexampleKind, TemporalCounterexample};
    use crate::model_check::refinement_replay::replay_timed_refinement_trace;
    use crate::model_check::replay::ModelTraceRefusal;
    use crate::{
        acquire_checked_closure, CompileUnit, DependencyInput, ReplayLimits, SourceIdentity,
        StageLimits,
    };
    use fsl_eval::simulation::model::ModelCheckInput;
    use fsl_eval::simulation::ExplorationLimits;
    use ix_trace_rs::trace;

    use super::refinement_fixture::{cas_refines_counter, documents, Variant, World, CAS};

    /// FR-480-AC-22: a timed root under another package's same alias cannot
    /// satisfy replay's concrete model selection.
    #[trace("FR-480-AC-22")]
    #[test]
    fn timed_replay_refuses_when_only_another_package_has_the_shared_alias_root() {
        const OTHER: &str = "example/other-counter-cas";
        let world = World::new(&cas_refines_counter());
        let mut other = documents(Variant::CAS).remove(1);
        other = String::from_utf8(other)
            .expect("the fixture document is UTF-8")
            .replace(CAS, OTHER)
            .into_bytes();
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile t = \"filament.temporal.complete/v1\";\n\
             model Impl = {OTHER:?};\n\
             dimension Time;\n\
             unit ms : Time = rational(1, 1);\n\
             time Impl dense unit ms;\n"
        );
        let compiled = acquire_checked_closure(
            CompileUnit {
                source: SourceIdentity::new("agent-ix", "timed-other-package"),
                package_name: "timed-other-package".to_owned(),
                path: "timed-other.native",
                bytes: source.as_bytes(),
            },
            &fsl_model_intake::package_input([other.as_slice()]).unwrap(),
            &DependencyInput::default(),
            StageLimits::default(),
            ReplayLimits::default(),
        )
        .expect("the other package has a timed model");
        let other_input = ModelCheckInput::source(compiled.handle().checked_package());
        let mut input = ModelCheckInput::source(world.package());
        input.timed_models = other_input.timed_models;

        assert!(input.timed_model_in("Impl", OTHER).is_some());
        assert!(input.timed_model_in("Impl", CAS).is_none());
        let mut concrete_request = world.concrete_request(refinement_fixture::UNLIMITED);
        concrete_request.input = input;
        let payload = TemporalCounterexample {
            initial_state: 0,
            prefix: Vec::new(),
            over_binding: None,
            fairness: Vec::new(),
            kind: CounterexampleKind::TimeLock,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        };
        let replay = replay_timed_refinement_trace(
            &crate::RefinementReplayRequest {
                cancel: &filament_exact::Cancel::new(),
                subject: crate::SimulationCertificateRequest {
                    concrete: crate::checked_subject(&concrete_request, Vec::new())
                        .expect("the original checked owner is retained"),
                    refinement: world.refinement().name().to_owned(),
                    abstract_initial: crate::AbstractInitial::Snapshots(vec![
                        world.abstract_initial()
                    ]),
                },
                abstract_protocol_binding: None,
                limits: crate::ModelCheckLimits {
                    limits: ExplorationLimits::default(),
                    ..crate::ModelCheckLimits::default()
                },
                retained: None,
            },
            &payload,
        );
        assert!(matches!(
            replay,
            Err(crate::execute::ReplayRefusal::ModelTrace(refusal))
                if matches!(
                    refusal.as_ref(),
                    ModelTraceRefusal::TimedSubject(
                        TimedSubjectRefusal::NoTimedModel { model }
                    ) if model == "Impl"
                )
        ));
    }
}

impl std::ops::Deref for SourceRefinement<'_> {
    type Target = filament_checked::model::refinement::CheckedRefinement;
    fn deref(&self) -> &Self::Target {
        self.refinement
    }
}
