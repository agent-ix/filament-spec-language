// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-owned checked source and region metadata consumed by later layers.
//!
//! Evaluator model values live in `filament_checked`; this module exposes the
//! source identities and retained source-analysis data that remain owned by
//! FSL.

pub use crate::check::node_walk::NodeWalk;
pub use crate::check::operation_clause_origin;
pub use crate::check::recording_terms::{
    package_deadline, package_recording_terms, recording_fifo_binder, PackageRecordingBinder,
    PackageRecordingControl, PackageRecordingEdge, PackageRecordingFacts, PackageRecordingTerms,
};
pub use crate::check::source_facts::SourceFactsCell;
pub use crate::check::source_facts::{
    admit_universes, admitted_population_type, claim_predicates, guard_constraints,
    invariant_bounds, is_step_for_step, part_constraints, refinement_rows, ClaimFacts,
    ClaimPredicateFacts, ClockFieldFacts, ClockPartFacts, GuardFacts, HyperClauseFacts,
    InvariantFacts, MatchConjunctFacts, PartFacts, PlanFacts, PredicateFacts,
    ProbabilisticModelFacts, ProtocolFacts, RefinementFacts, RelationFacts, ResetFacts,
    ResetsFacts, RowFacts, SelectionFacts, StateGraphClaimFacts, TaskSetFacts, TemporalClauseFacts,
    TimedModelFacts, TimedSite, UrgencyFacts,
};
pub use crate::check::state_clause_named_reads;
pub use crate::check::step_read::identity_declaration as step_identity_declaration;
pub use crate::check::step_read::identity_of_key as step_identity_kind;
pub use crate::check::step_read::identity_value_type as step_identity_value_type;
pub use crate::check::{
    claim_domain_kinds, claim_requirements, claim_requirements_over, duration_window_model_nodes,
    duration_window_units, interval_key, model_time_binding, package_clause,
    package_model_time_clause, package_run_clause, position_counting_operator, reads_at_activation,
    timed_interval_key, CheckedOperator, ClauseCheck,
};
pub use crate::check::{
    has_existential_match, has_universal_match, hyper_universals, package_argument_read,
    package_hyper_clause, CheckedFiniteHyperClause, CheckedFiniteTraceQuantifier, MatchPart,
    OperationContractClaim, PackageAlignSkip, PackageHyperForm, PackageHyperParameter,
    PackageHyperQuantifier, PackageMatchConjunct,
};
pub use crate::check::{named_populations, ClaimRef, SourceRefinement};
pub use crate::check::{node_predicates, package_state_graph_claim, state_graph_requirements};
pub use crate::check::{
    package_alternative, package_clock_element_binding, package_constraint, package_family_part,
    package_guard, package_invariant, package_parameter_constraint, package_parameter_reset,
    package_part, package_predicate, package_reset, package_resets, package_urgency_operation,
    package_urgency_when, written_of_pre_state, AlternativeEntry, ClockConstraintDraft,
    ClockFieldDraft, ConstraintEntry, GuardEntry, InvariantEntry, PartEntry, PredicateEntry,
    ResetEntry, ResetsEntry, TimedModelDraft,
};
pub use crate::check::{
    package_declared_task_operation, package_probabilistic_model, package_probabilistic_operation,
    PackageClauseRefusal, PackageProbabilistic, PackageProbabilisticRefusal,
};
pub use crate::check::{package_of_source_rows_with_funding, SourceRowFunding};
pub use crate::check::{
    package_schedule_claim, package_schedule_claim_with, package_task_mode_switch,
    package_task_release, package_task_set, package_task_set_with, package_task_sets,
    package_task_time_type_with, PackageTaskFunding, PackageTaskRefusal,
};
pub use crate::check::{schedule_claim_occurrence, schedule_claim_requirements, task_fixed_work};
pub use crate::check::{AggregateComparison, AssemblyRefusal, PackageStateGraphForm};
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
    _facts: &crate::check::source_facts::HyperClauseFacts,
    node: &filament_exact::NodeKey,
) -> HyperClauseMetadata {
    HyperClauseMetadata {
        occurrence: clause.occurrence().cloned(),
        subject_models: clause.package_subject_models().cloned(),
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
