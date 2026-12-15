// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admitted-package stored projections.
use super::*;
impl sealed::Sealed for Expression<'_> {}
impl MappingExpression for Expression<'_> {
    fn member_view(&self) -> MappingExpressionView<'_> {
        MappingExpressionView::Package(self)
    }
}

impl sealed::Sealed for Population {}
impl PopulationMapping for Population {
    fn abstract_population(&self) -> &DeclarationKey {
        &self.abstract_population
    }
    fn concrete_population(&self) -> &DeclarationKey {
        &self.concrete_population
    }
    fn order_key(&self) -> &NodeKey {
        &self.order_key
    }
}

impl sealed::Sealed for Field<'_> {}
impl FieldMapping for Field<'_> {
    fn field(&self) -> &DeclarationKey {
        &self.key
    }
    fn expression(&self) -> &dyn MappingExpression {
        &self.expression
    }
}

impl sealed::Sealed for Object<'_> {}
impl ObjectMapping for Object<'_> {
    fn member_view(&self) -> ObjectMappingView<'_> {
        ObjectMappingView::Package(self)
    }
    fn abstract_type(&self) -> &DeclarationKey {
        &self.abstract_type
    }
    fn concrete_type(&self) -> &DeclarationKey {
        &self.concrete_type
    }
    fn fields(&self) -> Box<dyn Iterator<Item = &dyn FieldMapping> + '_> {
        Box::new(self.fields.iter().map(|field| field as &dyn FieldMapping))
    }
    fn hidden(&self) -> &[DeclarationKey] {
        &self.hidden
    }
}

impl sealed::Sealed for RefinementPackageStep<'_> {}
impl StepMapping for RefinementPackageStep<'_> {
    fn member_view(&self) -> StepMappingView<'_> {
        StepMappingView::Package(self)
    }
    fn class(&self) -> Option<&CheckedStepClass> {
        self.class.as_ref()
    }
    #[implements("FR-940-AC-54")]
    fn target(&self) -> MappingTarget<'_> {
        match &self.target {
            Target::Operation(operation) => MappingTarget::Abstract {
                operation: &operation.key,
                target_type: Some(&operation.target_type),
                receiver: &operation.receiver,
                arguments: operation
                    .arguments
                    .iter()
                    .map(|argument| {
                        argument
                            .as_ref()
                            .map(|argument| argument as &dyn MappingExpression)
                    })
                    .collect(),
                binds_result: operation.binds_result,
            },
            Target::Stutter => MappingTarget::Stutter,
            Target::Any => MappingTarget::Any,
            Target::ProtocolNode {
                protocol,
                node,
                arguments,
            } => MappingTarget::Node {
                protocol,
                node,
                arguments: arguments
                    .iter()
                    .map(|argument| {
                        argument
                            .as_ref()
                            .map(|argument| argument as &dyn MappingExpression)
                    })
                    .collect(),
            },
        }
    }
}
impl sealed::Sealed for PackageRefinement<'_> {}
impl RefinementRead for PackageRefinement<'_> {
    fn member_view(&self) -> RefinementMemberView<'_> {
        RefinementMemberView::Package(self)
    }
    fn name(&self) -> &str {
        self.name
    }
    fn concrete_model(&self) -> &str {
        &self.concrete_model
    }
    fn abstract_model(&self) -> &str {
        &self.abstract_model
    }
    fn selected_model_packages(&self) -> Option<(&str, &str)> {
        Some((&self.concrete_model, &self.abstract_model))
    }
    fn abstract_side(&self) -> &AbstractSide {
        &self.abstract_side
    }
    fn concrete_protocol(&self) -> Option<&NodeKey> {
        self.concrete_protocol.as_ref()
    }
    fn populations(&self) -> Box<dyn Iterator<Item = &dyn PopulationMapping> + '_> {
        Box::new(
            self.populations
                .iter()
                .map(|row| row as &dyn PopulationMapping),
        )
    }
    fn objects(&self) -> Box<dyn Iterator<Item = &dyn ObjectMapping> + '_> {
        Box::new(self.objects.iter().map(|row| row as &dyn ObjectMapping))
    }
    fn steps(&self) -> Box<dyn Iterator<Item = &dyn StepMapping> + '_> {
        Box::new(self.steps.iter().map(|row| row as &dyn StepMapping))
    }
    fn step_simulation_occurrences(&self) -> Box<dyn Iterator<Item = (&str, u64)> + '_> {
        Box::new(self.occurrences.iter().filter_map(|occurrence| {
            (occurrence.role == filament_contract_model::CheckedOccurrenceRole::Generated)
                .then_some(("generated", occurrence.ordinal))
        }))
    }
    fn history_rows(&self) -> Box<dyn Iterator<Item = HistoryRow<'_>> + '_> {
        Box::new(self.histories.iter().map(HistoryRow::Package))
    }
    fn abstract_internal(&self) -> &[AbstractStepClass] {
        &[]
    }
    #[implements("FR-630-AC-13")]
    fn abstract_internal_names(&self) -> Box<dyn Iterator<Item = &str> + '_> {
        Box::new(self.internal_classes.iter().map(AsRef::as_ref))
    }
    fn concrete_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
        Box::new(self.concrete_fairness.iter())
    }
    fn abstract_operation_fairness(&self) -> Box<dyn Iterator<Item = &FairnessConstraint> + '_> {
        Box::new(self.abstract_fairness.iter())
    }
}
