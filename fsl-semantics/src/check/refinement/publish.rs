// SPDX-License-Identifier: AGPL-3.0-or-later
//! Publication of a checked refinement (FR-400): the provider's
//! `CheckedRefinement` and the FSL-only [`RefinementFacts`] that go with it,
//! built once from the checker's [`RefinementDraft`].

use filament_checked::construct;
use filament_checked::model::refinement::{
    CheckedFieldRow, CheckedHistoryRow, CheckedHistoryUpdate, CheckedObjectRow,
    CheckedPopulationUse, CheckedRefinement, CheckedRow, CheckedStepRow, CheckedStepTarget,
    RefinementEmissionFailure,
};
use fsl_foundation::Span;

use super::{
    HistoryRowDraft, ObjectRowDraft, RefinementDraft, RefinementV2EncodingError, RowDraft,
    StepRowDraft, StepTargetDraft, UseDraft,
};
use crate::check::source_facts::{RefinementFacts, RowFacts, StepFacts};

/// Row expressions as publication meets them, in the order of
/// [`crate::check::source_facts::refinement_rows`].
#[derive(Default)]
struct Rows {
    facts: Vec<RowFacts>,
}

impl Rows {
    fn row(&mut self, row: RowDraft) -> CheckedRow {
        let RowDraft {
            parameters,
            body,
            slots,
            uses,
            observations,
            slot_names,
            name,
            site,
            spans,
        } = row;
        let (uses, use_spans): (Vec<CheckedPopulationUse>, Vec<Span>) = uses
            .into_iter()
            .map(|used| {
                let UseDraft {
                    row,
                    span,
                    population,
                    key,
                    member,
                    value,
                    required,
                } = used;
                (
                    construct::checked_population_use(
                        row, population, key, member, value, required,
                    ),
                    span,
                )
            })
            .unzip();
        self.facts.push(RowFacts {
            site,
            spans,
            use_spans,
        });
        construct::checked_row(
            name,
            parameters,
            body,
            slots,
            uses,
            observations,
            slot_names,
        )
    }

    fn object(&mut self, object: ObjectRowDraft) -> CheckedObjectRow {
        let fields = object
            .fields
            .into_iter()
            .map(|field| {
                let expression = self.row(field.expression);
                construct::checked_refinement_field(field.field, expression)
            })
            .collect::<Vec<CheckedFieldRow>>();
        construct::checked_refinement_object(
            object.abstract_type,
            object.concrete_type,
            fields,
            object.hidden,
        )
    }

    fn target(&mut self, target: StepTargetDraft) -> CheckedStepTarget {
        match target {
            StepTargetDraft::Abstract {
                operation,
                target_type,
                receiver,
                arguments,
                binds_result,
            } => {
                let receiver = Box::new(self.row(*receiver));
                let arguments = arguments
                    .into_iter()
                    .map(|argument| argument.map(|row| self.row(row)))
                    .collect();
                CheckedStepTarget::Abstract {
                    operation,
                    target_type,
                    receiver,
                    arguments,
                    binds_result,
                }
            }
            StepTargetDraft::Node {
                protocol,
                node,
                arguments,
            } => {
                let arguments = arguments
                    .into_iter()
                    .map(|argument| argument.map(|row| self.row(row)))
                    .collect();
                CheckedStepTarget::Node {
                    protocol,
                    node,
                    arguments,
                }
            }
            StepTargetDraft::Stutter => CheckedStepTarget::Stutter,
            StepTargetDraft::Any => CheckedStepTarget::Any,
        }
    }

    fn history(&mut self, history: HistoryRowDraft) -> CheckedHistoryRow {
        let updates = history
            .updates
            .into_iter()
            .map(|update| {
                let expression = self.row(update.expression);
                construct::checked_refinement_history_update(update.operation, expression)
            })
            .collect::<Vec<CheckedHistoryUpdate>>();
        construct::checked_refinement_history(
            history.object_type,
            history.field,
            history.declared,
            history.initial,
            updates,
        )
    }
}

impl RefinementDraft {
    /// The provider refinement and its facts. Every stage that builds a
    /// refinement has run: the draft is consumed.
    pub(crate) fn publish(self) -> (CheckedRefinement, RefinementFacts) {
        let v2_emission = self.v2_emission();
        let v2_emittable = self.v2_emittable();
        let proof_eligible = self.proof_eligible();
        let Self {
            name,
            profile,
            abstract_model,
            abstract_model_selection,
            abstract_model_version,
            abstract_side,
            abstract_internal,
            concrete_model,
            concrete_model_selection,
            concrete_model_version,
            populations,
            objects,
            steps,
            step_sources,
            history,
            concrete_fairness,
            abstract_fairness,
            concrete_object_types,
            class_catalog,
            class_catalog_keys,
            row_keys,
            concrete_protocol,
            abstract_protocol,
            abstract_subject_node,
            abstract_external_subject_node,
            concrete_subject_node,
            package_name,
            declaration_span,
            requirement,
            simulation,
            simulations,
        } = self;
        let mut rows = Rows::default();
        let objects = objects
            .into_iter()
            .map(|object| rows.object(object))
            .collect();
        let mut step_facts = Vec::with_capacity(steps.len());
        let steps = steps
            .into_iter()
            .map(|step| {
                let StepRowDraft {
                    class,
                    target,
                    spelling,
                    roots,
                } = step;
                step_facts.push(StepFacts { roots });
                let target = rows.target(target);
                construct::checked_refinement_step(class, target, spelling)
            })
            .collect::<Vec<CheckedStepRow>>();
        let history = history.into_iter().map(|row| rows.history(row)).collect();
        let (identity, emission_proof, failure) = match &v2_emission {
            Ok(emission) => (
                Some(emission.identity.clone()),
                emission.proof_eligible,
                None,
            ),
            Err(RefinementV2EncodingError::MissingSubject) => (
                None,
                proof_eligible,
                Some(RefinementEmissionFailure::MissingSubject),
            ),
            Err(RefinementV2EncodingError::MissingRows) => (
                None,
                proof_eligible,
                Some(RefinementEmissionFailure::MissingRows),
            ),
            Err(_) => (
                None,
                proof_eligible,
                Some(RefinementEmissionFailure::Encoding),
            ),
        };
        let refinement = construct::checked_refinement(
            name,
            abstract_model,
            concrete_model,
            populations,
            objects,
            steps,
            history,
            identity,
            abstract_protocol,
            concrete_protocol,
            abstract_subject_node,
            concrete_subject_node,
            emission_proof,
            failure,
            concrete_object_types,
        );
        let facts = RefinementFacts {
            profile,
            abstract_model_selection,
            abstract_model_version,
            abstract_side,
            abstract_internal,
            concrete_model_selection,
            concrete_model_version,
            step_sources,
            concrete_fairness,
            abstract_fairness,
            class_catalog,
            class_catalog_keys,
            row_keys,
            abstract_external_subject_node,
            package_name,
            declaration_span,
            requirement,
            simulation,
            simulations,
            rows: rows.facts,
            steps: step_facts,
            v2_emission,
            v2_emittable,
            proof_eligible,
        };
        (refinement, facts)
    }
}
