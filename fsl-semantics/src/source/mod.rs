// SPDX-License-Identifier: AGPL-3.0-or-later
//! Explicit facade for ADR-041 rank-3 `source` paths.

pub use fsl_semantics_check::source::{
    admit_universes, admitted_population_type, claim_domain_kinds, claim_predicates,
    claim_requirements, claim_requirements_over, duration_window_model_nodes,
    duration_window_units, guard_constraints, has_existential_match, has_universal_match,
    hyper_clause_metadata, hyper_universals, interval_key, invariant_bounds, is_step_for_step,
    model_time_binding, named_populations, node_predicates, operation_clause_origin,
    package_alternative, package_argument_read, package_clause, package_clock_element_binding,
    package_constraint, package_deadline, package_family_part, package_guard, package_hyper_clause,
    package_invariant, package_model_time_clause, package_parameter_constraint,
    package_parameter_reset, package_part, package_predicate, package_probabilistic_model,
    package_probabilistic_operation, package_recording_terms, package_reset, package_resets,
    package_run_clause, package_state_graph_claim, package_urgency_operation, package_urgency_when,
    part_constraints, position_counting_operator, reads_at_activation, recording_fifo_binder,
    refinement_rows, schedule_claim_occurrence, schedule_claim_requirements,
    state_clause_named_reads, state_graph_requirements, step_identity_declaration,
    step_identity_kind, step_identity_value_type, task_fixed_work, timed_interval_key,
    written_of_pre_state, AggregateComparison, AlternativeEntry, AssemblyRefusal,
    CheckedFiniteHyperClause, CheckedFiniteTraceQuantifier, CheckedOperator, ClaimFacts,
    ClaimPredicateFacts, ClaimRef, ClauseCheck, ClockConstraintDraft, ClockFieldDraft,
    ClockFieldFacts, ClockPartFacts, ConstraintEntry, GuardEntry, GuardFacts, HyperClauseFacts,
    HyperClauseMetadata, InvariantEntry, InvariantFacts, MatchConjunctFacts, MatchPart, NodeWalk,
    OperationContractClaim, PackageAlignSkip, PackageClauseRefusal, PackageHyperForm,
    PackageHyperParameter, PackageHyperQuantifier, PackageMatchConjunct, PackageProbabilistic,
    PackageProbabilisticRefusal, PackageRecordingBinder, PackageRecordingControl,
    PackageRecordingEdge, PackageRecordingFacts, PackageRecordingTerms, PackageStateGraphForm,
    PartEntry, PartFacts, PlanFacts, PredicateEntry, PredicateFacts, ProbabilisticModelFacts,
    ProtocolFacts, ProtocolNodeKind, RefinementFacts, RelationFacts, ResetEntry, ResetFacts,
    ResetsEntry, ResetsFacts, RowFacts, SelectionFacts, SourceFactsCell, SourceRefinement,
    StateClauseKind, StateGraphClaimFacts, TaskSetFacts, TemporalClauseFacts, TimedModelDraft,
    TimedModelFacts, TimedSite, UrgencyFacts,
};
pub use fsl_semantics_check::source::{
    package_schedule_claim, package_task_mode_switch, package_task_release, package_task_set,
    package_task_sets, PackageTaskRefusal,
};

pub use fsl_semantics_check::source::{
    package_declared_task_operation, package_of_source_rows_with_funding,
    package_schedule_claim_with, package_task_set_with, package_task_time_type_with,
    PackageTaskFunding, SourceRowFunding,
};
