// SPDX-License-Identifier: AGPL-3.0-or-later
//! The source-free projection of a checked model relation (FR-400).

use super::*;

impl CheckedModelRelation {
    /// Project the relation's source-free body and identity for evaluators.
    #[implements("FR-400-AC-2")]
    pub(crate) fn evaluator_view(&self) -> filament_checked::model::hyper::CheckedModelRelation {
        let executions = self
            .executions
            .iter()
            .map(|(alias, operation)| {
                filament_checked::construct::relation_execution(
                    alias.clone(),
                    filament_checked::model::operation::OperationKey {
                        declaring: operation.declaring.clone(),
                        operation: operation.operation.clone(),
                    },
                )
            })
            .collect();
        filament_checked::construct::checked_model_relation(
            self.name.clone(),
            executions,
            self.aliases.clone(),
            self.typed_body.evaluator_view().clone(),
            self.body_parameters.clone(),
            self.component_reads
                .iter()
                .map(|(location, (execution, observation))| {
                    use filament_checked::model::observation::Observation as Instant;
                    let observation = match observation {
                        Observation::Current => Instant::Current,
                        Observation::Pre => Instant::Pre,
                        Observation::Post => Instant::Post,
                    };
                    (location.clone(), (*execution, observation))
                })
                .collect(),
            self.claim.evaluator_view(),
            self.identity.clone(),
            self.occurrence.as_ref().map(|occurrence| {
                filament_semantic_value::provenance::OccurrenceKey::new(
                    occurrence.node().clone(),
                    occurrence.origin().clone(),
                )
            }),
        )
    }
}
