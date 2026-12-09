// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL-owned checked source and region metadata consumed by later layers.
//!
//! Evaluator model values live in `filament_checked`; this module exposes the
//! source identities and retained source-analysis data that remain owned by
//! FSL.

pub use crate::check::footprint;
pub use crate::check::node_walk::{dispatch_callees, NodeWalk};
pub use crate::check::operation_text;
pub use crate::check::source_facts::SourceFactsCell;
pub use crate::check::source_facts::{
    guard_constraints, invariant_bounds, part_constraints, ClockFieldFacts, GuardFacts,
    InvariantFacts, PartFacts, PredicateFacts, ResetFacts, ResetsFacts, SelectionFacts,
    TaskSetFacts, TimedModelFacts, TimedSite, UrgencyFacts,
};
pub use crate::check::{
    guard_covered, package_alternative, package_constraint, package_guard, package_invariant,
    package_part, package_predicate, package_reset, package_resets, written_of_pre_state,
    AlternativeEntry, ClockConstraintDraft, ClockFieldDraft, ConstraintEntry, GuardEntry,
    InvariantEntry, PartEntry, PredicateEntry, ResetEntry, ResetsEntry, TimedModelDraft,
};
pub use crate::check::state_clause_named_reads;
pub use crate::check::{schedule_claim_occurrence, schedule_claim_requirements, task_fixed_work};
pub use crate::check::step_read::identity_declaration as step_identity_declaration;
pub use crate::check::step_read::identity_of_key as step_identity_kind;
pub use crate::check::step_read::identity_value_type as step_identity_value_type;
pub use crate::check::AbstractionKey;
pub use crate::check::{operation_clause_member, operation_clause_origin};
pub use crate::check::{
    AggregateComparison, AggregateWindow, ApplicationTerm, AssemblyRefusal, BodyTerm, Bound,
    CheckedActivation, CheckedAggregate, CheckedAggregateConditionsRef, CheckedCommit,
    CheckedFormula, CheckedHyperClause, CheckedJoinPolicy, CheckedLifetime, CheckedLoopProof,
    CheckedModelRelation, CheckedOrdering, CheckedOutstanding, CheckedPlan, CheckedPredicateBody,
    CheckedProbabilisticModel, CheckedProtocol, CheckedProtocolNodeKeys, CheckedRefinement,
    CheckedRow, CheckedScheduling, CheckedStateGraphClaim, CheckedStatePredicate,
    CheckedTemporalClause, CheckedTerminalMember, ClauseStepReads,
    ControlStep, EdgeKind, EnumBinding, ExpressionRecord, FormulaNode, ModelTimeBinding, ModelTimeSource, Operator,
    PackageStateGraphForm, Port, PredicateRole, ProbForm, ReachTarget,
    ReadReward, RefinementV2EncodingError, Reward, Scope, StateGraphForm, StatePredicate, StepClass, StepRow, StepTarget, TemporalClauseNode,
    TerminalKeys, TimeSourceKind, TimeUnitCause, UnaryTemporal, VariantTypeDeclaration, };
pub use crate::check::{CheckedPredicate, ModelSubjectRef, NodeTag};
pub use crate::check::{PackageClauseRefusal, PackageProbabilisticRefusal};
use filament_checked::CheckedNode;
pub use filament_semantic_value::protocol::ProtocolNodeKind;
pub use filament_semantic_value::temporal::StateClauseKind;

/// Source-owned metadata paired with a provider hyper-clause projection.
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
/// span-free evaluator hyper-clause.
pub fn hyper_clause_metadata(
    clause: &crate::check::CheckedHyperClause,
    node: &filament_exact::NodeKey,
) -> HyperClauseMetadata {
    HyperClauseMetadata {
        occurrence: clause.assembled_occurrence().cloned(),
        subject_models: clause.package_subject_models().cloned(),
        requirements: clause.claim().requirements(node.clone(), &[], &[], &[]),
    }
}

/// Resolve a source-owned relation record by its admitted claim occurrence.
pub fn step_relation<'a>(
    graph: &'a crate::check::FslCheckedGraph,
    occurrence: &filament_semantic_value::provenance::OccurrenceKey,
) -> Option<&'a CheckedModelRelation> {
    graph
        .step_relations()
        .iter()
        .find(|relation| relation.occurrence() == Some(occurrence))
}

/// Resolve a temporal condition by its arena index while keeping FSL's
/// source-bearing node and region map on the graph side of the boundary.
pub fn temporal_condition(
    clause: &TemporalClauseNode,
    formula_index: usize,
) -> Option<(CheckedNode<'_>, usize)> {
    clause.condition(
        filament_checked::model::temporal::FormulaNodeId::from_arena_index(formula_index),
    )
}

/// Resolve one temporal aggregate's checked source expressions by the
/// provider formula arena index.
pub fn temporal_aggregate_conditions(
    clause: &TemporalClauseNode,
    formula_index: usize,
) -> Option<CheckedAggregateConditionsRef<'_>> {
    clause.aggregate_conditions(
        filament_checked::model::temporal::FormulaNodeId::from_arena_index(formula_index),
    )
}

/// Resolve the source-owned aggregate window for a provider formula index.
pub fn temporal_aggregate(
    clause: &TemporalClauseNode,
    formula_index: usize,
) -> Option<&CheckedAggregate> {
    clause.clause().aggregates().get(&formula_index)
}

/// Whether a source atom reads one of the clause's captures.
pub fn temporal_atom_reads_captures(clause: &TemporalClauseNode, formula_index: usize) -> bool {
    clause.atom_reads_captures(
        filament_checked::model::temporal::FormulaNodeId::from_arena_index(formula_index),
    )
}

/// The source-owned property classification paired with a temporal clause's
/// provider evaluator value.
pub fn temporal_property_form(
    clause: &TemporalClauseNode,
) -> Option<filament_semantic_value::fairness::PropertyForm> {
    clause.clause().property_form()
}

/// Resolve one source hyper atom's condition without moving its component
/// routing map into the source-free evaluator value.
pub fn hyper_condition<'a>(
    graph: &'a crate::check::FslCheckedGraph,
    clause_name: &str,
    formula_index: usize,
) -> Option<(CheckedNode<'a>, usize)> {
    let clause = graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)?;
    clause.condition(
        filament_checked::model::temporal::FormulaNodeId::from_arena_index(formula_index),
    )
}

/// The source-owned component selection for a hyper atom, keyed by checked
/// expression location.
pub fn hyper_component_reads<'a>(
    graph: &'a crate::check::FslCheckedGraph,
    clause_name: &str,
    formula_index: usize,
) -> Option<
    &'a std::collections::BTreeMap<filament_semantic_value::location::ExpressionLocation, usize>,
> {
    let clause = graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)?;
    clause.component_reads(
        filament_checked::model::temporal::FormulaNodeId::from_arena_index(formula_index),
    )
}

/// The source-owned component routing for one checked hyper atom.
pub fn hyper_node_component_reads(
    clause: &crate::check::CheckedHyperClause,
    formula_index: usize,
) -> Option<&std::collections::BTreeMap<filament_semantic_value::location::ExpressionLocation, usize>>
{
    clause.component_reads(
        filament_checked::model::temporal::FormulaNodeId::from_arena_index(formula_index),
    )
}

/// Source-bearing formula nodes for a hyper clause, used only to retain its
/// location and region table alongside the provider evaluator view.
pub fn hyper_formula_nodes<'a>(
    graph: &'a crate::check::FslCheckedGraph,
    clause_name: &str,
) -> Option<&'a [crate::check::FormulaNode]> {
    graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)
        .map(|clause| clause.body().nodes())
}

/// Source-owned hyper parameter aliases, aligned to the provider's parameter
/// order.
pub fn hyper_parameter_aliases(
    graph: &crate::check::FslCheckedGraph,
    clause_name: &str,
) -> Option<Vec<String>> {
    graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)
        .map(|clause| {
            clause
                .parameters()
                .iter()
                .map(|parameter| parameter.alias.as_str().to_owned())
                .collect()
        })
}

/// Whether the source-checked hyper formula belongs to the safety fragment.
pub fn hyper_is_safety(graph: &crate::check::FslCheckedGraph, clause_name: &str) -> Option<bool> {
    graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)
        .map(|clause| clause.body().is_safety())
}

/// The source location label for a checked universal match conjunct.
pub fn hyper_match_site(
    graph: &crate::check::FslCheckedGraph,
    clause_name: &str,
    conjunct: usize,
) -> Option<String> {
    let predicate = graph
        .hyper_clauses()
        .iter()
        .find(|clause| clause.name() == clause_name)?
        .mu_universal()
        .get(conjunct)?;
    Some(match &predicate.condition().0.location().origin {
        filament_semantic_value::location::ExpressionOwner::TypeDeclaration { name } => {
            name.clone()
        }
        _ => format!("hyper match {conjunct}"),
    })
}

pub use crate::check::observation::admit_location_match_with_work;
