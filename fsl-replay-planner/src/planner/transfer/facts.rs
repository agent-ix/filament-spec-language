// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked declaration facts for refinement transfer settlement.

use filament_checked::model::refinement::{CheckedStepClass, CheckedStepTarget};
use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::NodeKey;
use filament_semantic_value::fairness::{FairnessConstraint, PropertyForm};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_package::CheckedPackage;
use fsl_semantics::check::{AbstractSide, SourceRefinement};
use ix_trace_rs::implements;
use serde_json::Value;

use super::super::{strength_implies, KeyWireError, StepArm, StepForStep, StepRow};
use super::TransferFacts;

impl TransferFacts {
    /// Read the declaration facts from their owning checked package. Subject
    /// and slot identities are the admitted request's display metadata; they
    /// never supply step, fragment, fairness or liveness decisions.
    ///
    /// # Errors
    /// Refuses a refinement or clause absent from the package, including an
    /// ambiguous structural clause node selected without its occurrence.
    #[implements("FR-1030-AC-1", "FR-1030-AC-2", "FR-1030-AC-11", "FR-1030-AC-13")]
    pub(crate) fn from_package(
        package: &CheckedPackage,
        refinement: &NodeKey,
        clause: &OccurrenceKey,
        subject: Value,
        identities: [Value; 2],
    ) -> Result<Self, KeyWireError> {
        let graph = package.checker_record();
        let (declaration, source_facts) =
            graph.refinement_emitting(refinement).ok_or(KeyWireError)?;
        let source = SourceRefinement::new(declaration, source_facts);
        let node = graph
            .checked()
            .temporal_clauses()
            .iter()
            .find(|node| node.identity() == clause.node() && node.claim() == clause.origin())
            .ok_or(KeyWireError)?;
        let temporal = graph.temporal_clause_facts_of(node).ok_or(KeyWireError)?;
        if !matches!(source_facts.abstract_side(), AbstractSide::Model)
            || node.clause().profile()
                != filament_checked::model::temporal::TemporalProfile::InfiniteTrace
            || !matches!(&node.clause().over().1,
                filament_exact::ValueType::Reference(object)
                    if object.original().package() == source_facts.abstract_model_selection().identity)
        {
            return Err(KeyWireError);
        }
        let dense = graph.time_sources().iter().any(|time| {
            time.model == declaration.concrete_model()
                && matches!(time.source, TimeSourceKind::Dense)
        });
        let unimplied = node
            .clause()
            .fairness()
            .iter()
            .find(|needed| !fairness_implies(source, needed))
            .cloned();
        let [refinement_identity, abstract_claim_identity] = identities;
        Ok(Self {
            refinement: refinement.clone(),
            clause: node.identity().clone(),
            subject,
            refinement_identity,
            abstract_claim_identity,
            step_for_step: step_for_step(source, dense),
            fragment_operator: fsl_semantics::check::position_counting_operator(temporal),
            fairness_implied: unimplied.is_none(),
            unimplied_constraint: unimplied,
            liveness: matches!(node.clause().property_form(), Some(PropertyForm::Liveness)),
        })
    }
}

#[implements("FR-1030-AC-2")]
fn step_for_step(source: SourceRefinement<'_>, dense: bool) -> StepForStep {
    if dense {
        return StepForStep::dense();
    }
    let refinement = source.refinement();
    match refinement.steps().iter().enumerate().find(|(_, row)| {
        !matches!(row.class(), CheckedStepClass::Operation(_))
            || !matches!(row.target(), CheckedStepTarget::Abstract { .. })
    }) {
        None => StepForStep::holding(),
        Some((index, row)) => {
            let operation = source.facts().step(index).and_then(|step| {
                step.concrete_operation().map(|(ty, name)| {
                    let node = ty.original().node();
                    format!(
                        "{}::{}::{name}",
                        refinement.concrete_model(),
                        node.rsplit('/').next().unwrap_or(node)
                    )
                })
            });
            let arm = match row.target() {
                CheckedStepTarget::Stutter => StepArm::Stutter,
                CheckedStepTarget::Any => StepArm::Any,
                CheckedStepTarget::Node { .. } => StepArm::Node,
                CheckedStepTarget::Abstract { .. } => StepArm::Abstract,
            };
            StepForStep::row(StepRow { operation, arm })
        }
    }
}

#[implements("FR-1030-AC-13", "FSpec-FR-380-AC-3")]
fn fairness_implies(source: SourceRefinement<'_>, needed: &FairnessConstraint) -> bool {
    source
        .facts()
        .abstract_operation_fairness()
        .any(|supplied| {
            supplied.operation() == needed.operation()
                && strength_implies(
                    (supplied.kind(), supplied.granularity()),
                    (needed.kind(), needed.granularity()),
                )
        })
}
