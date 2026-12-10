// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-owned checked source and region metadata consumed by later layers.
//!
//! Evaluator model values live in `filament_checked`; this module exposes the
//! source identities and retained source-analysis data that remain owned by
//! FSL.

pub use crate::check::footprint;
pub use crate::check::{named_populations, ClaimRef, SourceRefinement};
pub use crate::check::node_walk::{dispatch_callees, NodeWalk};
pub use crate::check::operation_text;
pub use crate::check::recording_terms::{
    package_deadline, package_recording_terms, recording_fifo_binder, PackageRecordingBinder,
    PackageRecordingControl, PackageRecordingEdge, PackageRecordingFacts, PackageRecordingTerms,
};
pub use crate::check::source_facts::SourceFactsCell;
pub use crate::check::source_facts::{
    admit_universes, admitted_population_type, claim_predicates, form_predicates,
    guard_constraints, invariant_bounds, is_step_for_step, part_constraints, refinement_rows,
    ClaimFacts, ClaimPredicateFacts, ClockFieldFacts, ClockPartFacts, GuardFacts, HyperClauseFacts,
    InvariantFacts, MatchConjunctFacts, PartFacts, PlanFacts, PredicateFacts,
    ProbabilisticModelFacts, ProtocolFacts, RefinementFacts, RelationFacts, ResetFacts,
    ResetsFacts, RowFacts, SelectionFacts, StateGraphClaimFacts, StepFacts, TaskSetFacts,
    TemporalClauseFacts, TimedModelFacts, TimedSite, UrgencyFacts,
};
pub use crate::check::state_clause_named_reads;
pub use crate::check::step_read::identity_declaration as step_identity_declaration;
pub use crate::check::step_read::identity_of_key as step_identity_kind;
pub use crate::check::step_read::identity_value_type as step_identity_value_type;
pub use crate::check::timed_by;
pub use crate::check::AbstractionKey;
pub use crate::check::NodeTag;
pub use crate::check::{
    argument_read_type, has_existential_match, has_universal_match, hyper_universals,
    package_hyper_clause, CheckedFiniteHyperClause, CheckedFiniteTraceQuantifier, MatchPart,
    OperationContractClaim, PackageAlignSkip, PackageHyperForm, PackageHyperParameter,
    PackageHyperQuantifier, PackageMatchConjunct,
};
pub use crate::check::{
    claim_domain_kinds, claim_requirements, claim_requirements_over, clause_step_reads,
    duration_window_model_nodes, duration_window_units, interval_key, model_time_binding,
    package_clause, package_model_time_clause, package_run_clause, position_counting_operator,
    reads_at_activation, timed_interval_key, CheckedOperator, ClauseCheck,
};
pub use crate::check::{
    guard_covered, package_alternative, package_constraint, package_guard, package_invariant,
    package_part, package_predicate, package_reset, package_resets, written_of_pre_state,
    AlternativeEntry, ClockConstraintDraft, ClockFieldDraft, ConstraintEntry, GuardEntry,
    InvariantEntry, PartEntry, PredicateEntry, ResetEntry, ResetsEntry, TimedModelDraft,
};
pub use crate::check::{node_predicates, package_state_graph_claim, state_graph_requirements};
pub use crate::check::{operation_clause_member, operation_clause_origin};
pub use crate::check::{
    package_probabilistic_model, PackageClauseRefusal, PackageProbabilistic,
    PackageProbabilisticRefusal,
};
pub use crate::check::{schedule_claim_occurrence, schedule_claim_requirements, task_fixed_work};
pub use crate::check::{
    AggregateComparison, ApplicationTerm, AssemblyRefusal, BodyTerm, ClauseStepReads, EnumBinding,
    ExpressionRecord, ModelTimeSource, Operator, PackageStateGraphForm, PredicateRole,
    RefinementV2EncodingError, Scope, TerminalKeys, TimeUnitCause, VariantTypeDeclaration,
};
use filament_checked::CheckedNode;
pub use filament_semantic_value::protocol::ProtocolNodeKind;
pub use filament_semantic_value::temporal::StateClauseKind;

/// Source-owned metadata paired with a provider hyper clause.
#[derive(Clone, Debug)]
pub struct HyperClauseMetadata {
    occurrence: Option<filament_semantic_value::provenance::OccurrenceKey>,
    subject_models: Option<std::collections::BTreeMap<String, std::sync::Arc<str>>>,
    requirements: Result<
        crate::family::requirements::Requirements,
        filament_semantic_value::catalog::InternalFault,
    >,
}

impl HyperClauseMetadata {
    /// The checked claim occurrence, when the clause has been assembled.
    pub fn occurrence(&self) -> Option<&filament_semantic_value::provenance::OccurrenceKey> {
        self.occurrence.as_ref()
    }

    /// Authenticated model identities for package-form subject aliases.
    pub fn subject_models(
        &self,
    ) -> Option<&std::collections::BTreeMap<String, std::sync::Arc<str>>> {
        self.subject_models.as_ref()
    }

    /// The routed claim requirements derived from the source-owned clause.
    pub fn requirements(
        &self,
    ) -> &Result<
        crate::family::requirements::Requirements,
        filament_semantic_value::catalog::InternalFault,
    > {
        &self.requirements
    }
}

/// Retain source-owned identity, subject mapping and requirements beside the
/// provider hyper clause.
pub fn hyper_clause_metadata(
    clause: &filament_checked::model::hyper::CheckedHyperClause,
    facts: &crate::check::source_facts::HyperClauseFacts,
    node: &filament_exact::NodeKey,
) -> HyperClauseMetadata {
    HyperClauseMetadata {
        occurrence: clause.occurrence().cloned(),
        subject_models: facts.package_subject_models().cloned(),
        requirements: crate::check::claim_requirements(
            clause.claim(),
            None,
            node.clone(),
            &[],
            &[],
            &[],
        ),
    }
}

/// Resolve a step relation by its admitted claim occurrence, with its facts.
pub fn step_relation<'a>(
    graph: &'a crate::check::SourceCheckedGraph,
    occurrence: &filament_semantic_value::provenance::OccurrenceKey,
) -> Option<(
    &'a filament_checked::model::hyper::CheckedModelRelation,
    &'a crate::check::source_facts::RelationFacts,
)> {
    graph
        .step_relations()
        .iter()
        .zip(graph.step_relation_facts())
        .find(|(relation, _)| relation.occurrence() == Some(occurrence))
}

/// Resolve one source hyper atom's condition.
pub fn hyper_condition<'a>(
    graph: &'a crate::check::SourceCheckedGraph,
    clause_name: &str,
    formula_index: usize,
) -> Option<(CheckedNode<'a>, usize)> {
    let clause = graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)?;
    clause
        .condition(
            filament_checked::model::temporal::FormulaNodeId::from_arena_index(formula_index),
        )
        .map(|condition| (condition.body().root(), condition.slots()))
}

/// Source-bearing formula nodes for a hyper clause, used only to retain its
/// location and region table alongside the provider evaluator view.
pub fn hyper_formula_nodes<'a>(
    graph: &'a crate::check::SourceCheckedGraph,
    clause_name: &str,
) -> Option<&'a [filament_checked::model::temporal::FormulaNode]> {
    graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)
        .map(|clause| clause.formula().nodes())
}

/// Whether the source-checked hyper formula belongs to the safety fragment.
pub fn hyper_is_safety(
    graph: &crate::check::SourceCheckedGraph,
    clause_name: &str,
) -> Option<bool> {
    graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)
        .map(|clause| clause.formula().is_safety())
}

/// The source location label for a checked universal match conjunct.
pub fn hyper_match_site(
    graph: &crate::check::SourceCheckedGraph,
    clause_name: &str,
    conjunct: usize,
) -> Option<String> {
    let predicate = graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)?
        .mu_universal()
        .get(conjunct)?;
    Some(match &predicate.condition().0.root().location().origin {
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration { name } => {
            name.clone()
        }
        _ => format!("hyper match {conjunct}"),
    })
}

pub use crate::check::observation::admit_location_match_with_work;
