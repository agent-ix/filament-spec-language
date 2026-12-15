// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native checked-source stored projections.
use super::*;
impl sealed::Sealed for CheckedPackage {}
impl sealed::Sealed for PackageModelInput<'_> {}
impl sealed::Sealed for SourceRefinement<'_> {}
impl sealed::Sealed for CheckedRow {}
impl sealed::Sealed for CheckedPopulationRow {}
impl sealed::Sealed for CheckedFieldRow {}
impl sealed::Sealed for CheckedObjectRow {}
impl sealed::Sealed for CheckedStepRow {}
impl RefinementWorld for CheckedPackage {
    fn member_view(&self) -> RefinementWorldView<'_> {
        RefinementWorldView::Source(self)
    }
    fn source_package(&self) -> Option<&CheckedPackage> {
        Some(self)
    }
    fn package_model_input(&self) -> Option<&PackageModelInput<'_>> {
        None
    }
}

impl RefinementWorld for PackageModelInput<'_> {
    fn member_view(&self) -> RefinementWorldView<'_> {
        RefinementWorldView::Package(self)
    }
    fn source_package(&self) -> Option<&CheckedPackage> {
        None
    }
    fn package_model_input(&self) -> Option<&PackageModelInput<'_>> {
        Some(self)
    }
}
impl MappingExpression for CheckedRow {
    fn member_view(&self) -> MappingExpressionView<'_> {
        MappingExpressionView::Source(self)
    }
}
impl PopulationMapping for CheckedPopulationRow {
    fn abstract_population(&self) -> &DeclarationKey {
        self.abstract_population()
    }
    fn concrete_population(&self) -> &DeclarationKey {
        self.concrete_population()
    }
    fn order_key(&self) -> &NodeKey {
        self.order_key()
    }
}
impl FieldMapping for CheckedFieldRow {
    fn field(&self) -> &DeclarationKey {
        self.field()
    }
    fn expression(&self) -> &dyn MappingExpression {
        self.expression()
    }
}
impl ObjectMapping for CheckedObjectRow {
    fn member_view(&self) -> ObjectMappingView<'_> {
        ObjectMappingView::Source(self)
    }
    fn abstract_type(&self) -> &DeclarationKey {
        self.abstract_type()
    }
    fn concrete_type(&self) -> &DeclarationKey {
        self.concrete_type()
    }
    fn fields(&self) -> Box<dyn Iterator<Item = &dyn FieldMapping> + '_> {
        Box::new(self.fields().iter().map(|row| row as &dyn FieldMapping))
    }
    fn hidden(&self) -> &[DeclarationKey] {
        self.hidden()
    }
}
impl StepMapping for CheckedStepRow {
    fn member_view(&self) -> StepMappingView<'_> {
        StepMappingView::Source(self)
    }
    fn class(&self) -> Option<&CheckedStepClass> {
        Some(self.class())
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
impl RefinementRead for SourceRefinement<'_> {
    fn member_view(&self) -> RefinementMemberView<'_> {
        RefinementMemberView::Source(self)
    }
    fn name(&self) -> &str {
        self.refinement().name()
    }
    fn abstract_model(&self) -> &str {
        self.refinement().abstract_model()
    }
    fn concrete_model(&self) -> &str {
        self.refinement().concrete_model()
    }
    fn selected_model_packages(&self) -> Option<(&str, &str)> {
        Some((
            &self.facts().concrete_model_selection().identity,
            &self.facts().abstract_model_selection().identity,
        ))
    }
    fn abstract_side(&self) -> &AbstractSide {
        self.facts().abstract_side()
    }
    fn concrete_protocol(&self) -> Option<&NodeKey> {
        self.refinement().concrete_protocol()
    }
    fn populations(&self) -> Box<dyn Iterator<Item = &dyn PopulationMapping> + '_> {
        Box::new(
            self.refinement()
                .populations()
                .iter()
                .map(|row| row as &dyn PopulationMapping),
        )
    }
    fn objects(&self) -> Box<dyn Iterator<Item = &dyn ObjectMapping> + '_> {
        Box::new(
            self.refinement()
                .objects()
                .iter()
                .map(|row| row as &dyn ObjectMapping),
        )
    }
    fn steps(&self) -> Box<dyn Iterator<Item = &dyn StepMapping> + '_> {
        Box::new(
            self.refinement()
                .steps()
                .iter()
                .map(|row| row as &dyn StepMapping),
        )
    }
    fn step_simulation_occurrences(&self) -> Box<dyn Iterator<Item = (&str, u64)> + '_> {
        Box::new(self.facts().step_simulations().iter().map(|entry| {
            let origin = entry.occurrence().origin();
            (origin.role().as_str(), origin.ordinal())
        }))
    }
    fn history_rows(&self) -> Box<dyn Iterator<Item = HistoryRow<'_>> + '_> {
        Box::new(self.history_in_read_order().map(HistoryRow::Source))
    }
    fn abstract_internal(&self) -> &[AbstractStepClass] {
        self.facts().abstract_internal()
    }
    fn concrete_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
        Box::new(self.facts().concrete_operation_fairness())
    }
    fn abstract_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
        Box::new(self.facts().abstract_operation_fairness())
    }
}
