// SPDX-License-Identifier: AGPL-3.0-or-later
//! The carried state of `PackageDeclarations::check_retaining_protocols`
//! (QSL-4184): every local that crosses a stage boundary, one field each.
//! A stage takes the fields it reads out of the state, runs the original
//! statements on them as locals, and puts back the ones a later stage reads.

use super::super::*;
use super::clauses::Clauses;
use super::environment::{Declarations, Environment, ModelRoots, ModelTables, Remaining, Spans};
use super::functions::Functions;
use super::{Budget, CheckRun, ProtocolRefusals};
use crate::check::abstraction::ModelNames;
use crate::library::extension::HeldExtensions;
use crate::model::accounting::NormalizationMeter;
use crate::model::domain_package::DomainPackage;
use crate::model::intake::SelectedModel;
use crate::model::normalize::EffectiveView;
use crate::value::definition::DefinitionReference;
use crate::value::layer::HeaderLayer;
use filament_checked::key::DeclarationKey;
use filament_checked::model::dispatch::DispatchTable;
use filament_exact::EffectiveId;
use filament_exact::{Meter, NodeKey};
use filament_semantic_value::declaration::PendingTypeEnvironment;
use filament_semantic_value::selection::DefinitionRef;
use filament_semantic_value::unit::UnitGraph;
use fsl_forms::{
    AbstractionDeclarationForm, CompositionDeclarationForm, ExpressionSpans, ExtensionForm,
    GuaranteeDeclarationForm, ProtocolDeclarationForm, SynthesisForm, VerificationPlanForm,
};
use fsl_foundation::selection::AuthoredProfileSelection;
use fsl_foundation::source::provenance::RawSourceRef;
use fsl_foundation::source_map::SourceMap;
use fsl_foundation::Span;
use std::sync::Arc;

/// A field that a stage sets before any later stage reads it.
pub(in crate::check) struct Late<T>(Option<T>);

impl<T> Default for Late<T> {
    fn default() -> Self {
        Self(None)
    }
}

impl<T> Late<T> {
    pub(in crate::check) fn new(value: T) -> Self {
        Self(Some(value))
    }

    /// The value, for a field no stage moves or changes.
    pub(in crate::check) fn get(&self) -> &T {
        self.0
            .as_ref()
            .expect("a stage field is read once it is set and before it is moved on")
    }

    pub(in crate::check) fn take(&mut self) -> T {
        self.0
            .take()
            .expect("a stage field is read once it is set and before it is moved on")
    }
}

/// The selected models, their spellings and the normalization meter.
type ModelInputs = Option<(
    Vec<SelectedModel>,
    BTreeMap<String, String>,
    NormalizationMeter,
)>;

/// A probabilistic claim's node, its over-node and its statement.
type LoweredProbabilisticClaim = (NodeKey, Option<NodeKey>, probabilistic::Statement);

/// A lowered terminal: its index, its model and package, and its node.
type LoweredTerminal = (usize, (String, String), NodeKey);

#[derive(Default)]
pub(in crate::check) struct Cx<'a> {
    pub(in crate::check) limits: Late<CheckingLimits>,
    pub(in crate::check) cancel: Late<Cancel>,
    pub(in crate::check) reward_evaluator: Late<&'a dyn RewardEvaluator>,
    pub(in crate::check) policy: Late<ProtocolRefusals>,
    pub(in crate::check) protocol_check_refusals: Late<&'a mut Vec<ProtocolCheckRefusal>>,
    pub(in crate::check) checked_task_sets: Late<super::super::task_set::TaskSetsDraft>,
    pub(in crate::check) contract_meter: Late<Meter>,
    pub(in crate::check) package_unit_ids: Late<Vec<filament_exact::UnitId>>,
    pub(in crate::check) refusals: Late<Vec<SemanticCheckRefusal>>,
    pub(in crate::check) regions: Late<DeclarationRegions>,
    pub(in crate::check) scope: Late<Scope>,
    pub(in crate::check) self_abstractions: Late<Vec<AbstractionDeclarationForm>>,
    pub(in crate::check) self_alias_names: Late<BTreeMap<String, AliasKind>>,
    pub(in crate::check) self_clock_reading: Late<Vec<ClockReadingDeclaration>>,
    pub(in crate::check) self_clock_units: Late<Vec<ClockUnitSelection>>,
    pub(in crate::check) self_compositions: Late<Vec<CompositionDeclarationForm>>,
    pub(in crate::check) self_dimension_equivalences: Late<Vec<DimensionEquivalence>>,
    pub(in crate::check) self_emit_unwritten_protocols: Late<bool>,
    pub(in crate::check) self_emit_unwritten_refinements: Late<bool>,
    pub(in crate::check) self_emit_unwritten_timed_members: Late<bool>,
    pub(in crate::check) self_extension_forms: Late<Vec<ExtensionForm>>,
    pub(in crate::check) self_function_sources: Late<BTreeMap<usize, Option<RawSourceRef>>>,
    pub(in crate::check) self_guarantees: Late<Vec<GuaranteeDeclarationForm>>,
    pub(in crate::check) self_inductions: Late<Vec<fsl_forms::InductionDeclarationForm>>,
    pub(in crate::check) self_held_extensions: Late<HeldExtensions>,
    pub(in crate::check) self_hybrid_claims: Late<Vec<HybridClaimDeclaration>>,
    pub(in crate::check) self_hybrids: Late<Vec<HybridDeclaration>>,
    pub(in crate::check) self_hyper_clauses: Late<Vec<HyperDeclaration>>,
    pub(in crate::check) self_native_names: Late<BTreeSet<String>>,
    pub(in crate::check) self_nominal_spans: Late<BTreeMap<NodeKey, Span>>,
    pub(in crate::check) self_probabilistic: Late<Vec<ProbabilisticDeclaration>>,
    pub(in crate::check) self_profile_selections: Late<Vec<AuthoredProfileSelection>>,
    pub(in crate::check) self_protocol_attempts: Late<Vec<Vec<AttemptDeclaration>>>,
    pub(in crate::check) self_protocols: Late<Vec<ProtocolDeclarationForm>>,
    pub(in crate::check) self_refinement_internals: Late<Option<serde_json::Value>>,
    pub(in crate::check) self_refinement_support: Late<RefinementSupport>,
    pub(in crate::check) self_refinements: Late<Vec<RefinementDeclaration>>,
    pub(in crate::check) self_selected_rows: Late<crate::model::intake::SelectedExactRows>,
    pub(in crate::check) self_selected_views: Late<BTreeMap<String, EffectiveView>>,
    pub(in crate::check) self_source_owners: Late<BTreeMap<String, RawSourceRef>>,
    pub(in crate::check) self_sources: Late<Vec<RawSourceRef>>,
    pub(in crate::check) self_state_graph_claims: Late<Vec<StateGraphDeclaration>>,
    pub(in crate::check) self_synthesis_forms: Late<Vec<SynthesisForm>>,
    pub(in crate::check) self_task_set_forms: Late<Vec<TaskSetDeclaration>>,
    pub(in crate::check) self_temporal_clauses: Late<Vec<TemporalDeclaration>>,
    pub(in crate::check) self_temporal_selections: Late<Vec<TemporalSelection>>,
    pub(in crate::check) self_terminals: Late<Vec<TerminalClauseDeclaration>>,
    pub(in crate::check) self_time_sources: Late<Vec<ModelTimeSource>>,
    pub(in crate::check) self_unit_alias_names: Late<BTreeSet<String>>,
    pub(in crate::check) self_units: Late<UnitGraph>,
    pub(in crate::check) self_verification_plans: Late<Vec<VerificationPlanForm>>,
    pub(in crate::check) task_sets_admitted: Late<bool>,
    pub(in crate::check) unit_refusals: Late<Vec<SemanticCheckRefusal>>,
    pub(in crate::check) checked_syntheses: Late<Vec<CheckedSynthesis>>,
    pub(in crate::check) clause_declaration_spans:
        Late<BTreeMap<usize, (Span, Option<RawSourceRef>)>>,
    pub(in crate::check) declaration_keys: Late<BTreeSet<DeclarationKey>>,
    pub(in crate::check) dispatch_tables: Late<Vec<DispatchTable>>,
    pub(in crate::check) drafts: Late<
        Vec<(
            Signature,
            family::CheckedDeclarationBody,
            fsl_forms::DeclarationKind,
        )>,
    >,
    pub(in crate::check) embedding: Late<Option<Arc<SourceMap>>>,
    pub(in crate::check) extension_definitions:
        Late<crate::library::extension::SelectedDefinitions>,
    pub(in crate::check) extension_selections: Late<Vec<DefinitionRef>>,
    pub(in crate::check) form_spans: Late<Vec<Option<fsl_forms::DeclarationSpans>>>,
    pub(in crate::check) function_parameter_spans: Late<Vec<Option<Vec<Span>>>>,
    pub(in crate::check) header_layers: Late<Vec<HeaderLayer>>,
    pub(in crate::check) model_clauses: Late<BTreeMap<usize, ModelClause>>,
    pub(in crate::check) model_inputs: Late<ModelInputs>,
    pub(in crate::check) model_names: Late<PackageTable<ModelNames>>,
    pub(in crate::check) model_non_owners: Late<PackageTable<BTreeSet<Identifier>>>,
    pub(in crate::check) model_objects: Late<ModelTypeTable>,
    pub(in crate::check) model_owners: Late<ModelTypeTable>,
    pub(in crate::check) model_populations:
        Late<PackageTable<BTreeMap<Identifier, PopulationDomain>>>,
    pub(in crate::check) model_root_locations: Late<Vec<Location>>,
    pub(in crate::check) model_roots: Late<Vec<NodeKey>>,
    pub(in crate::check) model_selections: Late<Vec<DomainPackageRef>>,
    pub(in crate::check) model_versions: Late<BTreeMap<String, String>>,
    pub(in crate::check) models: Late<Vec<AdmittedModel>>,
    pub(in crate::check) object_nodes: Late<BTreeMap<DeclarationKey, NodeKey>>,
    pub(in crate::check) object_types: Late<BTreeMap<DeclarationKey, EffectiveId>>,
    pub(in crate::check) operation_bodies: Late<Option<Vec<CheckedOperationBody>>>,
    pub(in crate::check) operation_effects: Late<Option<Vec<OperationFrameFact>>>,
    pub(in crate::check) owner: Late<SourceOwner>,
    pub(in crate::check) owner_types: Late<BTreeMap<DeclarationKey, EffectiveId>>,
    pub(in crate::check) package_name: Late<String>,
    pub(in crate::check) pending_types:
        Late<Option<std::cell::RefCell<PendingTypeEnvironment<'static>>>>,
    pub(in crate::check) population_bounds: Late<Vec<CheckedPopulationBound>>,
    pub(in crate::check) population_keys: Late<BTreeMap<DeclarationKey, PopulationDomain>>,
    pub(in crate::check) population_targets: Late<Vec<Vec<Option<EffectiveId>>>>,
    pub(in crate::check) predicate_names: Late<BTreeSet<String>>,
    pub(in crate::check) protocol_population_types:
        Late<BTreeMap<NodeKey, (DeclarationKey, Vec<EffectiveId>)>>,
    pub(in crate::check) protocol_profile: Late<Option<DefinitionReference>>,
    pub(in crate::check) result_population_targets: Late<Vec<Option<EffectiveId>>>,
    pub(in crate::check) signatures: Late<Signatures>,
    pub(in crate::check) site_spans: Late<BTreeMap<String, ExpressionSpans>>,
    pub(in crate::check) source: Late<RawSourceRef>,
    pub(in crate::check) source_object_identity_fields: Late<BTreeMap<DeclarationKey, Vec<String>>>,
    pub(in crate::check) source_owners: Late<BTreeMap<String, SourceOwner>>,
    pub(in crate::check) source_packages: Late<Vec<DomainPackage>>,
    pub(in crate::check) synthesized_spans: Late<BTreeMap<usize, Span>>,
    pub(in crate::check) temporal_subject_aliases: Late<BTreeMap<String, String>>,
    pub(in crate::check) type_spans: Late<BTreeMap<String, Span>>,
    pub(in crate::check) claims: Late<Vec<claims::ValueClaim>>,
    pub(in crate::check) time_units: Late<crate::check::time_units::TimeUnits>,
    pub(in crate::check) hybrid_claim_sites: Late<Vec<crate::check::ClauseSite>>,
    pub(in crate::check) clause_populations:
        Late<BTreeMap<NodeKey, std::collections::BTreeSet<PopulationDomain>>>,
    pub(in crate::check) contract_populations: Late<
        BTreeMap<
            (filament_exact::EffectiveId, String),
            std::collections::BTreeSet<PopulationDomain>,
        >,
    >,
    pub(in crate::check) finite_hyper_nodes:
        Late<Vec<crate::check::hyper_clause::CheckedFiniteHyperClause>>,
    pub(in crate::check) hyper_nodes: Late<Vec<filament_checked::model::hyper::CheckedHyperClause>>,
    pub(in crate::check) hyper_clause_facts:
        Late<Vec<crate::check::source_facts::HyperClauseFacts>>,
    pub(in crate::check) requirements: Late<
        std::collections::HashMap<
            filament_semantic_value::provenance::OccurrenceKey,
            crate::check::claims::RequirementRecord,
        >,
    >,
    pub(in crate::check) state_clauses: Late<Vec<crate::check::CheckedStateClause>>,
    pub(in crate::check) state_graph_nodes:
        Late<Vec<filament_checked::model::state_graph::CheckedStateGraphClaim>>,
    pub(in crate::check) state_graph_claim_facts:
        Late<Vec<crate::check::source_facts::StateGraphClaimFacts>>,
    pub(in crate::check) temporal_clauses:
        Late<Vec<filament_checked::model::temporal::CheckedTemporalClauseNode>>,
    pub(in crate::check) temporal_clause_facts:
        Late<Vec<crate::check::source_facts::TemporalClauseFacts>>,
    pub(in crate::check) settled_clause_keys: Late<Option<Vec<NodeKey>>>,
    pub(in crate::check) temporal_positions: Late<BTreeMap<usize, usize>>,
    pub(in crate::check) settled_temporal_keys: Late<Option<Vec<NodeKey>>>,
    pub(in crate::check) binders: Late<BTreeMap<claims::BinderSite, NodeKey>>,
    pub(in crate::check) checked_node_keys:
        Late<BTreeMap<filament_checked::BodyLookupKey, lowering::CheckedNodeKeys>>,
    pub(in crate::check) dispatch_producer_decisions:
        Late<BTreeMap<(NodeKey, Location), ir::DispatchProducerDecision>>,
    pub(in crate::check) equality_producer_data:
        Late<BTreeMap<(NodeKey, Location), ir::EqualityProducerData>>,
    pub(in crate::check) equality_producer_identities:
        Late<BTreeMap<(NodeKey, Location), ir::EqualityProducerIdentity>>,
    pub(in crate::check) identities: Late<Vec<Option<NodeKey>>>,
    pub(in crate::check) lowered_clause_keys: Late<Vec<NodeKey>>,
    pub(in crate::check) lowered_protocol_members:
        Late<BTreeMap<String, lowering::AdmittedProtocolMembers>>,
    pub(in crate::check) model_correspondence:
        Late<filament_checked::model::correspondence::ModelCorrespondence>,
    pub(in crate::check) operation_frames: Late<Vec<CheckedOperationFrame>>,
    pub(in crate::check) parameter_spans: Late<BTreeMap<(NodeKey, filament_exact::Origin), Span>>,
    pub(in crate::check) semantic_graph: Late<SemanticGraph>,
    pub(in crate::check) settled_attempts: Late<Vec<Vec<lowering::LoweredAttempt>>>,
    pub(in crate::check) settled_clauses: Late<Vec<lowering::LoweredClause>>,
    pub(in crate::check) settled_templates: Late<Vec<Vec<lowering::LoweredAttempt>>>,
    pub(in crate::check) source_parameter_nodes: Late<BTreeMap<(NodeKey, String, String), NodeKey>>,
    pub(in crate::check) use_captures: Late<lowering::use_capture::Captures>,
    pub(in crate::check) lowered_finite_hyper: Late<Vec<lowering::LoweredFiniteHyperClause>>,
    pub(in crate::check) lowered_hybrid_claims: Late<Vec<(usize, lowering::LoweredHybridClaim)>>,
    pub(in crate::check) lowered_hyper: Late<Vec<lowering::LoweredHyperClause>>,
    pub(in crate::check) lowered_probabilistic: Late<Option<Vec<LoweredProbabilisticClaim>>>,
    pub(in crate::check) lowered_rewards: Late<Vec<Option<lowering::LoweredReward>>>,
    pub(in crate::check) lowered_state_graph: Late<Vec<lowering::LoweredStateGraphClaim>>,
    pub(in crate::check) lowered_syntheses: Late<Vec<NodeKey>>,
    pub(in crate::check) lowered_terminals: Late<Vec<LoweredTerminal>>,
    pub(in crate::check) refinement_booleans: Late<BTreeMap<String, NodeKey>>,
    pub(in crate::check) attempt_locations: Late<Vec<Vec<Location>>>,
    pub(in crate::check) clause_locations: Late<Vec<Location>>,
    pub(in crate::check) hyper_align: Late<Vec<Vec<NodeKey>>>,
    pub(in crate::check) lowered_attempts: Late<Vec<Vec<Option<lowering::LoweredAttempt>>>>,
    pub(in crate::check) lowered_clauses: Late<Vec<Option<lowering::LoweredClause>>>,
    pub(in crate::check) lowered_relations: Late<Vec<lowering::LoweredStepRelation>>,
    pub(in crate::check) lowered_templates: Late<Vec<Vec<Option<lowering::LoweredAttempt>>>>,
    pub(in crate::check) template_locations: Late<Vec<Vec<Location>>>,
    pub(in crate::check) deferred_protocol_fairness: Late<BTreeSet<usize>>,
    pub(in crate::check) lowered_temporal: Late<Vec<Option<lowering::LoweredTemporalClause>>>,
    pub(in crate::check) evaluation_units: Late<FormedUnits>,
    pub(in crate::check) function_edges: Late<Vec<(Vec<usize>, Vec<usize>)>>,
    pub(in crate::check) function_formed: Late<Vec<FormedUnits>>,
    pub(in crate::check) locations: Late<Vec<Location>>,
    pub(in crate::check) occurrences: Late<family::DeclarationOccurrences<Location>>,
    pub(in crate::check) units: Late<filament_semantic_value::quantity::UnitTable>,
    pub(in crate::check) checked_extension_forms:
        Late<Vec<Option<extension::CheckedExtensionForm>>>,
    pub(in crate::check) checked_finite_hyper: Late<Vec<hyper_clause::CheckedFiniteHyperClause>>,
    pub(in crate::check) checked_hybrid_claim_list: Late<Vec<hybrid::CheckedHybridClaim>>,
    pub(in crate::check) checked_hybrid_models: Late<Vec<hybrid::CheckedHybridModel>>,
    pub(in crate::check) checked_hybrid_syntheses:
        Late<Vec<hybrid_synthesis::CheckedHybridSynthesis>>,
    pub(in crate::check) checked_hyper: Late<Vec<hyper_clause::HyperClauseDraft>>,
    pub(in crate::check) checked_relations: Late<Vec<hyper_clause::RelationDraft>>,
    pub(in crate::check) checked_state_graph_claims:
        Late<Vec<crate::check::state_graph_claim::StateGraphClaimDraft>>,
    pub(in crate::check) checked_temporal: Late<
        Vec<(
            usize,
            temporal_clause::ClauseCheck,
            temporal_clause::condition::TypedConditions,
        )>,
    >,
    pub(in crate::check) probabilistic_formed_units:
        Late<filament_semantic_value::quantity::UnitTable>,
    pub(in crate::check) probabilistic_model: Late<probabilistic::ProbabilisticModelDraft>,
    pub(in crate::check) access_views: Late<Option<Vec<crate::model::normalize::EffectiveView>>>,
    pub(in crate::check) checked_protocols: Late<Vec<protocol_clause::ProtocolDraft>>,
    pub(in crate::check) protocol_bindings: Late<Vec<Vec<protocol_clause::BoundAttempt>>>,
    pub(in crate::check) protocol_places: Late<Vec<Option<usize>>>,
    pub(in crate::check) refinements: Late<Vec<RefinementDraft>>,
    pub(in crate::check) selected_protocols: Late<Vec<Option<refinement::SelectedProtocol>>>,
    pub(in crate::check) timed_models: Late<Vec<super::super::timed_model::TimedModelDraft>>,
    pub(in crate::check) operation_clauses:
        Late<Vec<filament_checked::model::operation_clause::CheckedOperationClause>>,
    pub(in crate::check) precondition_reads: Late<Vec<probabilistic::PreconditionRead>>,
    pub(in crate::check) state_clause_forms: Late<Vec<StateClauseDeclaration>>,
    pub(in crate::check) state_clause_names: Late<Vec<(String, Span)>>,
    pub(in crate::check) terminals: Late<Vec<terminal::TerminalDraft>>,
    pub(in crate::check) type_invariant_carried: Late<Vec<bool>>,
    pub(in crate::check) type_invariants: Late<Vec<type_invariant::TypeInvariantDraft>>,
    pub(in crate::check) typed_clauses: Late<Vec<state_clause::TypedStateClause>>,
    pub(in crate::check) contract_diagnostics: Late<crate::family::DiagnosticSink>,
    pub(in crate::check) contract_limits: Late<crate::family::FamilyContractStageLimits>,
    pub(in crate::check) contract_scopes: Late<crate::family::ScopeStack>,
    pub(in crate::check) function_check_modes: Late<BTreeMap<usize, CheckMode>>,
    pub(in crate::check) function_kinds: Late<Vec<(String, fsl_forms::DeclarationKind)>>,
    pub(in crate::check) hybrid_bodies: Late<Vec<fsl_forms::Expression>>,
    pub(in crate::check) nodes_used: Late<u64>,
    pub(in crate::check) type_nodes: Late<Vec<(NodeKey, CheckedTypeNode)>>,
}

impl<'a> Cx<'a> {
    pub(in crate::check) fn new(
        remaining: Remaining,
        run: CheckRun<'a>,
        protocol_check_refusals: &'a mut Vec<ProtocolCheckRefusal>,
    ) -> Self {
        let CheckRun {
            mode: _,
            limits,
            cancel,
            reward_evaluator,
            policy,
        } = run;
        let Remaining {
            declarations,
            regions,
            checked_task_sets,
            task_sets_admitted,
        } = remaining;
        let Declarations {
            abstractions: self_abstractions,
            alias_names: self_alias_names,
            clock_reading: self_clock_reading,
            clock_units: self_clock_units,
            compositions: self_compositions,
            dimension_equivalences: self_dimension_equivalences,
            emit_unwritten_protocols: self_emit_unwritten_protocols,
            emit_unwritten_refinements: self_emit_unwritten_refinements,
            emit_unwritten_timed_members: self_emit_unwritten_timed_members,
            extension_forms: self_extension_forms,
            function_sources: self_function_sources,
            guarantees: self_guarantees,
            inductions: self_inductions,
            held_extensions: self_held_extensions,
            hybrid_claims: self_hybrid_claims,
            hybrids: self_hybrids,
            hyper_clauses: self_hyper_clauses,
            native_names: self_native_names,
            nominal_spans: self_nominal_spans,
            probabilistic: self_probabilistic,
            profile_selections: self_profile_selections,
            protocol_attempts: self_protocol_attempts,
            protocols: self_protocols,
            refinement_internals: self_refinement_internals,
            refinement_support: self_refinement_support,
            refinements: self_refinements,
            selected_rows: self_selected_rows,
            selected_views: self_selected_views,
            source_owners: self_source_owners,
            sources: self_sources,
            state_graph_claims: self_state_graph_claims,
            synthesis_forms: self_synthesis_forms,
            task_set_forms: self_task_set_forms,
            temporal_clauses: self_temporal_clauses,
            temporal_selections: self_temporal_selections,
            terminals: self_terminals,
            time_sources: self_time_sources,
            unit_alias_names: self_unit_alias_names,
            units: self_units,
            verification_plans: self_verification_plans,
        } = declarations;
        Self {
            limits: Late::new(limits),
            cancel: Late::new(cancel),
            reward_evaluator: Late::new(reward_evaluator),
            policy: Late::new(policy),
            protocol_check_refusals: Late::new(protocol_check_refusals),
            self_abstractions: Late::new(self_abstractions),
            self_alias_names: Late::new(self_alias_names),
            self_clock_reading: Late::new(self_clock_reading),
            self_clock_units: Late::new(self_clock_units),
            self_compositions: Late::new(self_compositions),
            self_dimension_equivalences: Late::new(self_dimension_equivalences),
            self_emit_unwritten_protocols: Late::new(self_emit_unwritten_protocols),
            self_emit_unwritten_refinements: Late::new(self_emit_unwritten_refinements),
            self_emit_unwritten_timed_members: Late::new(self_emit_unwritten_timed_members),
            self_extension_forms: Late::new(self_extension_forms),
            self_function_sources: Late::new(self_function_sources),
            self_guarantees: Late::new(self_guarantees),
            self_inductions: Late::new(self_inductions),
            self_held_extensions: Late::new(self_held_extensions),
            self_hybrid_claims: Late::new(self_hybrid_claims),
            self_hybrids: Late::new(self_hybrids),
            self_hyper_clauses: Late::new(self_hyper_clauses),
            self_native_names: Late::new(self_native_names),
            self_nominal_spans: Late::new(self_nominal_spans),
            self_probabilistic: Late::new(self_probabilistic),
            self_profile_selections: Late::new(self_profile_selections),
            self_protocol_attempts: Late::new(self_protocol_attempts),
            self_protocols: Late::new(self_protocols),
            self_refinement_internals: Late::new(self_refinement_internals),
            self_refinement_support: Late::new(self_refinement_support),
            self_refinements: Late::new(self_refinements),
            self_selected_rows: Late::new(self_selected_rows),
            self_selected_views: Late::new(self_selected_views),
            self_source_owners: Late::new(self_source_owners),
            self_sources: Late::new(self_sources),
            self_state_graph_claims: Late::new(self_state_graph_claims),
            self_synthesis_forms: Late::new(self_synthesis_forms),
            self_task_set_forms: Late::new(self_task_set_forms),
            self_temporal_clauses: Late::new(self_temporal_clauses),
            self_temporal_selections: Late::new(self_temporal_selections),
            self_terminals: Late::new(self_terminals),
            self_time_sources: Late::new(self_time_sources),
            self_unit_alias_names: Late::new(self_unit_alias_names),
            self_units: Late::new(self_units),
            self_verification_plans: Late::new(self_verification_plans),
            regions: Late::new(regions),
            checked_task_sets: Late::new(checked_task_sets),
            task_sets_admitted: Late::new(task_sets_admitted),
            // Admission ends the check on any refusal, so the list starts
            // empty.
            unit_refusals: Late::new(Vec::new()),
            ..Self::default()
        }
    }

    /// Move the Environment stage's output into the fields the later stages
    /// read.
    pub(in crate::check) fn take_environment(&mut self, environment: Environment, spans: Spans) {
        let Environment {
            scope,
            signatures,
            model_function_bodies: _,
            package_unit_ids,
            models,
            model_clauses,
            model_inputs,
            model_versions,
            dispatch_tables,
            pending_types,
            checked_syntheses,
            synthesis_nodes: _,
            operation_bodies,
            operation_effects,
            population_targets,
            result_population_targets,
            predicate_names,
            temporal_subject_aliases,
            source,
            owner,
            source_owners,
            source_packages,
            source_object_identity_fields,
            package_name,
            embedding,
            form_spans,
            function_parameter_spans,
            synthesized_spans,
            clause_declaration_spans,
            protocol_profile,
            header_layers,
            extension_selections,
            extension_definitions,
            model_tables,
            model_roots: roots,
        } = environment;
        let ModelTables {
            model_objects,
            object_types,
            model_owners,
            owner_types,
            model_non_owners,
            model_names,
            model_populations,
            population_bounds,
            population_keys,
            protocol_population_types,
            declaration_keys,
            object_nodes,
        } = model_tables;
        let ModelRoots {
            model_selections,
            model_roots,
            model_root_locations,
        } = roots;
        let Spans {
            site_spans,
            type_spans,
        } = spans;
        self.scope = Late::new(scope);
        self.signatures = Late::new(signatures);
        self.package_unit_ids = Late::new(package_unit_ids);
        self.models = Late::new(models);
        self.model_clauses = Late::new(model_clauses);
        self.model_inputs = Late::new(model_inputs);
        self.model_versions = Late::new(model_versions);
        self.dispatch_tables = Late::new(dispatch_tables);
        self.pending_types = Late::new(pending_types);
        self.checked_syntheses = Late::new(checked_syntheses);
        self.operation_bodies = Late::new(operation_bodies);
        self.operation_effects = Late::new(operation_effects);
        self.population_targets = Late::new(population_targets);
        self.result_population_targets = Late::new(result_population_targets);
        self.predicate_names = Late::new(predicate_names);
        self.temporal_subject_aliases = Late::new(temporal_subject_aliases);
        self.source = Late::new(source);
        self.owner = Late::new(owner);
        self.source_owners = Late::new(source_owners);
        self.source_packages = Late::new(source_packages);
        self.source_object_identity_fields = Late::new(source_object_identity_fields);
        self.package_name = Late::new(package_name);
        self.embedding = Late::new(embedding);
        self.form_spans = Late::new(form_spans);
        self.function_parameter_spans = Late::new(function_parameter_spans);
        self.synthesized_spans = Late::new(synthesized_spans);
        self.clause_declaration_spans = Late::new(clause_declaration_spans);
        self.protocol_profile = Late::new(protocol_profile);
        self.header_layers = Late::new(header_layers);
        self.extension_selections = Late::new(extension_selections);
        self.extension_definitions = Late::new(extension_definitions);
        self.model_objects = Late::new(model_objects);
        self.object_types = Late::new(object_types);
        self.model_owners = Late::new(model_owners);
        self.owner_types = Late::new(owner_types);
        self.model_non_owners = Late::new(model_non_owners);
        self.model_names = Late::new(model_names);
        self.model_populations = Late::new(model_populations);
        self.population_bounds = Late::new(population_bounds);
        self.population_keys = Late::new(population_keys);
        self.protocol_population_types = Late::new(protocol_population_types);
        self.declaration_keys = Late::new(declaration_keys);
        self.object_nodes = Late::new(object_nodes);
        self.model_selections = Late::new(model_selections);
        self.model_roots = Late::new(model_roots);
        self.model_root_locations = Late::new(model_root_locations);
        self.site_spans = Late::new(site_spans);
        self.type_spans = Late::new(type_spans);
    }

    /// Move the Functions stage's output and the budget it opened into the
    /// fields the later stages read.
    pub(in crate::check) fn take_functions(&mut self, functions: Functions, budget: Budget) {
        let Functions {
            drafts,
            function_kinds,
            function_check_modes,
            hybrid_bodies,
            type_nodes,
            claims,
        } = functions;
        let Budget {
            contract_meter,
            contract_limits,
            contract_diagnostics,
            contract_scopes,
            nodes_used,
        } = budget;
        self.drafts = Late::new(drafts);
        self.function_kinds = Late::new(function_kinds);
        self.function_check_modes = Late::new(function_check_modes);
        self.hybrid_bodies = Late::new(hybrid_bodies);
        self.type_nodes = Late::new(type_nodes);
        self.claims = Late::new(claims);
        self.contract_meter = Late::new(contract_meter);
        self.contract_limits = Late::new(contract_limits);
        self.contract_diagnostics = Late::new(contract_diagnostics);
        self.contract_scopes = Late::new(contract_scopes);
        self.nodes_used = Late::new(nodes_used);
    }

    /// Move the Clauses stage's output into the fields the later stages read,
    /// with the refusals the check goes on with.
    pub(in crate::check) fn take_clauses(
        &mut self,
        clauses: Clauses,
        refusals: Vec<SemanticCheckRefusal>,
    ) {
        let Clauses {
            typed_clauses,
            state_clause_forms,
            state_clause_names,
            operation_clauses,
            type_invariants,
            type_invariant_carried,
            terminals,
            precondition_reads,
            timed_models,
        } = clauses;
        self.typed_clauses = Late::new(typed_clauses);
        self.state_clause_forms = Late::new(state_clause_forms);
        self.state_clause_names = Late::new(state_clause_names);
        self.operation_clauses = Late::new(operation_clauses);
        self.type_invariants = Late::new(type_invariants);
        self.type_invariant_carried = Late::new(type_invariant_carried);
        self.terminals = Late::new(terminals);
        self.precondition_reads = Late::new(precondition_reads);
        self.timed_models = Late::new(timed_models);
        self.refusals = Late::new(refusals);
    }
}
